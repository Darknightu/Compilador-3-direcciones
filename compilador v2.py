"""Compilador didáctico de 7 fases para un subconjunto de C#. Ejecutar: python compilador.py"""
import re
import tkinter as tk
from tkinter import ttk, filedialog, simpledialog

TIPOS = ("int", "double", "bool", "var", "string", "void", "Stack", "Dictionary")
MUTAN = ("set", "push", "add")
PRINT = "Console.WriteLine"
MODIF = ("static", "public", "private", "internal")
CLAVES = {*MODIF, "using", "namespace", "class", "if", "else", "while", "do", "for", "new", "return", "true", "false", *TIPOS}
ARIT = {"+": "ADD", "-": "SUB", "*": "MUL", "/": "DIV", "%": "MOD"}
REL = {"==": "CEQ", "!=": "CNE", "<": "CLT", "<=": "CLE", ">": "CGT", ">=": "CGE"}
MNEM = {**ARIT, **REL, "&&": "AND", "||": "OR", "!": "NOT", "neg": "NEG", "double": "ITOD"}


def fmt(v):
    return str(v).lower() if isinstance(v, bool) else "" if v is None else str(v)


class Lit:
    """Literal que no debe confundirse con el nombre de una variable."""
    def __init__(self, v): self.v = v
    def __str__(self): return f'"{self.v}"' if isinstance(self.v, str) else str(self.v)


def cs(v):
    return str(int(v) if isinstance(v, float) and v.is_integer() else v)


def error(errores, fase, tipo, linea, col, desc, nota):
    errores.append((fase, tipo, linea, col, desc, nota))


def calcular(op, a, b=None):
    """Operaciones compartidas por el optimizador y la máquina virtual."""
    if op == "+" and (isinstance(a, str) or isinstance(b, str)): return cs(a) + cs(b)
    if op == "neg": return -a
    if op == "!": return not a
    if op == "double": return float(a)
    if op == "&&": return a and b
    if op == "||": return a or b
    if op in ("/", "%"):
        if b == 0: raise ZeroDivisionError("división entre cero")
        if isinstance(a, int) and isinstance(b, int):
            q = abs(a) // abs(b) * (1 if (a >= 0) == (b > 0) else -1)
            return q if op == "/" else a - b * q
        return a / b if op == "/" else a % b
    return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b,
            "==": lambda: a == b, "!=": lambda: a != b, "<": lambda: a < b,
            "<=": lambda: a <= b, ">": lambda: a > b, ">=": lambda: a >= b}[op]()


# ---------- 1. Análisis léxico ----------
class Token:
    def __init__(self, tipo, lex, linea, col):
        self.tipo, self.lex, self.linea, self.col = tipo, lex, linea, col


def lexico(texto, errores):
    patron = re.compile(r'(?P<CAD>\$?"(?:\\.|[^"\\\n])*")|' r"(?P<COM>//[^\n]*|/\*[\s\S]*?\*/)|(?P<PRN>Console\.(?:WriteLine|Write|ReadLine)\b)|(?P<MAL>\d+(\.\d+)?[A-Za-z_]\w*)"
                        r"|(?P<NUM>\d+(\.\d+)?)|(?P<ID>[A-Za-z]\w*)"
                        r"|(?P<OP>\+\+|--|[-+*/%]=|==|!=|<=|>=|&&|\|\||[-+*/%<>=!])|(?P<DEL>[(){};\[\],.?:])"
                        r"|(?P<NL>\n)|(?P<ESP>[ \t\r]+)|(?P<OTRO>.)")
    tokens, linea, inicio = [], 1, 0
    for m in patron.finditer(texto):
        tipo, lex, col = m.lastgroup, m.group(), m.start() - inicio + 1
        if tipo == "NL":
            linea, inicio = linea + 1, m.end()
        elif tipo == "COM" and "\n" in lex:
            linea, inicio = linea + lex.count("\n"), m.start() + lex.rindex("\n") + 1
        elif tipo in ("MAL", "OTRO"):
            nota = ("Un identificador no puede iniciar con número." if tipo == "MAL"
                    else "Use solo símbolos del subconjunto de C# admitido.")
            error(errores, "Léxico", "Lexema no reconocido", linea, col, f"'{lex}'", nota)
        elif tipo not in ("COM", "ESP"):
            if lex in CLAVES or tipo == "PRN": tipo = "RESERVADA"
            elif tipo == "NUM": tipo = "DECIMAL" if "." in lex else "ENTERO"
            elif tipo == "CAD": tipo = "CADENA"
            elif tipo == "ID": tipo = "IDENTIFICADOR"
            elif tipo == "DEL": tipo = "DELIMITADOR"
            else: tipo = "ASIGNACION" if lex in ("=", "+=", "-=", "*=", "/=", "%=") else "OPERADOR"
            tokens.append(Token(tipo, lex, linea, col))
    tokens.append(Token("EOF", "<fin>", linea, len(texto) - inicio + 1))
    return tokens


# ---------- 2. Análisis sintáctico ----------
class Nodo:
    def __init__(self, clase, valor, tok, hijos=()):
        self.clase, self.valor, self.hijos = clase, valor, list(hijos)
        self.linea, self.col, self.td = tok.linea, tok.col, None

    def texto(self):
        return self.clase if self.valor is None else f"{self.clase}: {fmt(self.valor)}"


class ErrSint(Exception):
    pass


class Parser:
    NIVELES = [("||",), ("&&",), ("==", "!="), ("<", "<=", ">", ">="),
               ("+", "-"), ("*", "/", "%")]

    def __init__(self, tokens, errores):
        self.t, self.i, self.errores = tokens, 0, errores

    @property
    def tok(self):
        return self.t[self.i]

    def avanzar(self):
        t = self.tok
        if t.tipo != "EOF": self.i += 1
        return t

    def esperar(self, lex):
        if self.tok.lex != lex: self.fallar(f"se esperaba '{lex}'")
        return self.avanzar()

    def fallar(self, msg):
        t = self.tok
        error(self.errores, "Sintáctico", "Estructura inválida", t.linea, t.col,
              f"{msg}, se encontró '{t.lex}'",
              "Revise ';', paréntesis y llaves (también en la línea anterior).")
        raise ErrSint()

    def programa(self):
        raiz = Nodo("Programa", None, self.tok)
        lista = self.miembros(None)
        principales = [m for m in lista if m.clase == "Método" and m.valor == "Main"]
        raiz.hijos = [m for m in lista if m not in principales] + [m.hijos[1] for m in principales]
        return raiz

    def miembros(self, fin):
        lista = []
        while self.tok.tipo != "EOF" and self.tok.lex != fin:
            inicio = self.i
            try:
                lex = self.tok.lex
                if lex == "using":
                    while self.tok.lex != ";" and self.tok.tipo != "EOF": self.avanzar()
                    self.esperar(";")
                elif lex in MODIF: self.avanzar()
                elif lex in ("class", "namespace"):
                    self.avanzar()
                    self.nombre()
                    self.esperar("{")
                    lista += self.miembros("}")
                    self.esperar("}")
                else: lista.append(self.sentencia())
            except ErrSint:
                self.recuperar(inicio)
                if self.i == inicio: self.avanzar()
        return lista

    def sentencias(self, fin):
        lista = []
        while self.tok.tipo != "EOF" and self.tok.lex != fin:
            inicio = self.i
            try:
                lista.append(self.sentencia())
            except ErrSint:
                self.recuperar(inicio)
                if self.i == inicio: self.avanzar()
        return lista

    def recuperar(self, inicio):
        """Modo pánico: descarta tokens hasta un punto seguro."""
        nivel = 0
        while self.tok.tipo != "EOF":
            lex = self.tok.lex
            if nivel == 0 and (lex == "}" or (self.i > inicio and lex in ("if", "while", "do", "for", "return", PRINT, "Console.Write", *TIPOS))):
                return
            self.avanzar()
            if lex == "{": nivel += 1
            elif lex == "}":
                nivel -= 1
                if nivel == 0 and self.tok.lex != "else": return
            elif lex == ";" and nivel == 0: return

    def bloque(self):
        if self.tok.lex != "{":  # C# permite una sola sentencia sin llaves
            if self.tok.lex in TIPOS: self.fallar("una declaración necesita llaves")
            t = self.tok
            return Nodo("Bloque", None, t, [self.sentencia()])
        t = self.avanzar()
        n = Nodo("Bloque", None, t, self.sentencias("}"))
        self.esperar("}")
        return n

    def condicion(self):
        self.esperar("(")
        e = self.expr()
        self.esperar(")")
        return e

    def leer_tipo(self):
        base = self.avanzar().lex
        if base in ("Stack", "Dictionary"):
            self.esperar("<")
            args = [self.leer_tipo()]
            while self.tok.lex == ",":
                self.avanzar()
                args.append(self.leer_tipo())
            self.esperar(">")
            return f"{base}<{','.join(args)}>"
        if self.tok.lex == "[":
            self.avanzar()
            self.esperar("]")
            base += "[]"
        if self.tok.lex == "?": self.avanzar()
        return base

    def nombre(self):
        if self.tok.tipo != "IDENTIFICADOR": self.fallar("se esperaba un nombre")
        return self.avanzar()

    def serie(self, abre, cierra, f):
        self.esperar(abre)
        lista = []
        while self.tok.lex != cierra:
            lista.append(f())
            if self.tok.lex != ",": break
            self.avanzar()
        self.esperar(cierra)
        return lista

    def parametro(self):
        if self.tok.lex not in TIPOS: self.fallar("cada parámetro necesita su tipo, ej. int x")
        t = self.tok
        tipo = self.leer_tipo()
        v = self.nombre()
        return Nodo("Param", tipo, t, [Nodo("Id", v.lex, v)])

    def inicial(self):
        if self.tok.lex != "{": return self.expr()
        t = self.tok
        return Nodo("Lista", None, t, self.serie("{", "}", self.expr))

    def simple(self):
        t = self.tok
        if t.tipo != "IDENTIFICADOR": self.fallar("se esperaba una sentencia")
        d = self.unario()
        op = self.tok
        if op.tipo != "ASIGNACION" and op.lex not in ("++", "--"):
            if d.clase not in ("Llamada", "Método de objeto"): self.fallar("se esperaba '='")
            return Nodo("Expresión", None, t, [d])
        if d.clase not in ("Id", "Índice"): self.fallar("no se puede asignar a esa expresión")
        self.avanzar()
        e = Nodo("Num", 1, op) if op.lex in ("++", "--") else self.expr()
        if op.lex != "=": e = Nodo("Binario", op.lex[0], op, [d, e])
        return Nodo("Asignación", None, t, [d, e])

    def sentencia(self):
        t = self.tok
        if t.lex in TIPOS:
            tipo = self.leer_tipo()
            v = self.nombre()
            if self.tok.lex == "(":
                params = Nodo("Parámetros", None, self.tok, self.serie("(", ")", self.parametro))
                n = Nodo("Método", v.lex, t, [params, self.bloque()])
                n.ret = tipo
                return n
            hijos = [Nodo("Id", v.lex, v)]
            if self.tok.lex == "=":
                self.avanzar()
                hijos.append(self.inicial())
            self.esperar(";")
            return Nodo("Declaración", tipo, t, hijos)
        if t.lex == "for":
            self.avanzar()
            self.esperar("(")
            ini = self.sentencia()
            cond = self.expr()
            self.esperar(";")
            paso = self.simple()
            self.esperar(")")
            return Nodo("For", None, t, [ini, cond, paso, self.bloque()])
        if t.lex == "return":
            self.avanzar()
            h = [] if self.tok.lex == ";" else [self.expr()]
            self.esperar(";")
            return Nodo("Return", None, t, h)
        if t.tipo == "IDENTIFICADOR":
            n = self.simple()
            self.esperar(";")
            return n
        if t.lex == "if":
            self.avanzar()
            hijos = [self.condicion(), self.bloque()]
            if self.tok.lex == "else":
                self.avanzar()
                hijos.append(self.bloque())
            return Nodo("If", None, t, hijos)
        if t.lex == "while":
            self.avanzar()
            return Nodo("While", None, t, [self.condicion(), self.bloque()])
        if t.lex == "do":
            self.avanzar()
            cuerpo = self.bloque()
            self.esperar("while")
            cond = self.condicion()
            self.esperar(";")
            return Nodo("DoWhile", None, t, [cuerpo, cond])
        if t.lex in (PRINT, "Console.Write"):
            self.avanzar()
            args = self.serie("(", ")", self.expr)
            self.esperar(";")
            return Nodo("Print", "Write" if t.lex == "Console.Write" else None, t, args[:1] or [Nodo("Cadena", "", t)])
        if t.lex == "Console.ReadLine":
            e = self.unario()
            self.esperar(";")
            return Nodo("Expresión", None, t, [e])
        self.fallar("se esperaba una sentencia")

    def expr(self, n=0):
        if n == 0:
            e = self.expr_binaria(0)
            if self.tok.lex != "?": return e
            t = self.avanzar()
            si = self.expr()
            self.esperar(":")
            return Nodo("Ternario", None, t, [e, si, self.expr()])
        return self.expr_binaria(n)

    def cadena(self, t):
        def limpiar(x): return x.replace('\\"', '"').replace("\\n", "\n").replace("\\t", "\t")
        if t.lex[0] != "$": return Nodo("Cadena", limpiar(t.lex[1:-1]), t)
        e = Nodo("Cadena", "", t)
        for p in re.split(r"(\{\{|\}\}|\{[^{}]*\})", t.lex[2:-1]):
            if not p: continue
            if p in ("{{", "}}"): parte = Nodo("Cadena", p[0], t)
            elif p[0] == "{":
                sub = lexico(p[1:-1], self.errores)
                for x in sub: x.linea, x.col = t.linea, t.col
                otro = Parser(sub, self.errores)
                parte = otro.expr()
                if otro.tok.tipo != "EOF": otro.fallar("no se admite formato dentro de { }")
            else: parte = Nodo("Cadena", limpiar(p), t)
            e = Nodo("Binario", "+", t, [e, parte])
        return e

    def expr_binaria(self, n):
        if n == len(self.NIVELES): return self.unario()
        ops = self.NIVELES[n]
        izq = self.expr(n + 1)
        while self.tok.lex in ops:
            t = self.avanzar()
            izq = Nodo("Binario", t.lex, t, [izq, self.expr(n + 1)])
        return izq

    def unario(self):
        t = self.tok
        if t.lex in ("-", "!"):
            self.avanzar()
            return Nodo("Unario", "neg" if t.lex == "-" else "!", t, [self.unario()])
        if t.lex == "(": return self.condicion()
        if t.tipo in ("ENTERO", "DECIMAL"):
            self.avanzar()
            return Nodo("Num", float(t.lex) if "." in t.lex else int(t.lex), t)
        if t.lex in ("true", "false"):
            self.avanzar()
            return Nodo("Bool", t.lex == "true", t)
        if t.tipo == "CADENA":
            self.avanzar()
            return self.cadena(t)
        if t.lex == "Console.ReadLine":
            self.avanzar()
            self.esperar("(")
            self.esperar(")")
            return Nodo("Leer", None, t)
        if t.lex == "new":
            self.avanzar()
            if self.tok.lex in ("Stack", "Dictionary"):
                tipo = self.leer_tipo()
                self.esperar("(")
                self.esperar(")")
                return Nodo("Nuevo", tipo, t)
            base = self.avanzar().lex
            self.esperar("[")
            if self.tok.lex == "]":
                self.avanzar()
                return Nodo("Lista", base + "[]", t, self.serie("{", "}", self.expr))
            tam = self.expr()
            self.esperar("]")
            return Nodo("NuevoArreglo", base + "[]", t, [tam])
        if t.tipo == "IDENTIFICADOR":
            self.avanzar()
            if self.tok.lex == "(": return Nodo("Llamada", t.lex, t, self.serie("(", ")", self.expr))
            n = Nodo("Id", t.lex, t)
            while self.tok.lex in ("[", "."):
                if self.avanzar().lex == "[":
                    n = Nodo("Índice", None, t, [n, self.expr()])
                    self.esperar("]")
                else:
                    m = self.nombre()
                    if self.tok.lex == "(": n = Nodo("Método de objeto", m.lex, m, [n] + self.serie("(", ")", self.expr))
                    else: n = Nodo("Propiedad", m.lex, m, [n])
            return n
        self.fallar("se esperaba una expresión")


# ---------- 3. Análisis semántico ----------
def generico(t):
    return t[t.index("<") + 1:-1].split(",", 1) if t and "<" in t else []


def retorna(n):
    if n.clase == "Return": return True
    if n.clase == "Bloque": return any(map(retorna, n.hijos))
    return n.clase == "If" and len(n.hijos) > 2 and retorna(n.hijos[1]) and retorna(n.hijos[2])


class Semantico:
    def __init__(self, errores):
        self.errores, self.tabla, self.amb, self.metodos, self.ret = errores, [], {}, {}, None
        self.ambito = "Principal"

    def err(self, n, tipo, desc, nota):
        error(self.errores, "Semántico", tipo, n.linea, n.col, desc, nota)

    def exigir(self, e, tipo, defs=None):
        """Comprueba que la expresión e pueda usarse como 'tipo'."""
        if defs is not None:
            if e.clase == "Lista" and tipo and tipo.endswith("[]"):
                e.valor = e.valor or tipo
            self.visitar(e, defs)
        if tipo == "double" and e.td == "int": e.conv = True
        elif tipo and e.td and tipo != e.td:
            self.err(e, "Tipos incompatibles", f"se esperaba {tipo} y se obtuvo {e.td}",
                     "C# no convierte este tipo de forma implícita.")

    def declarar(self, var, tipo):
        if var.valor in self.amb:
            self.err(var, "Variable redeclarada", f"'{var.valor}' ya existe en este ámbito", "Cambie el nombre o quite el tipo.")
        else:
            self.amb[var.valor] = tipo
            self.tabla.append((var.valor, tipo, var.linea, self.ambito))
        var.td = self.amb[var.valor]

    def argumentos(self, n, args, tipos, defs):
        if len(args) != len(tipos):
            self.err(n, "Cantidad de argumentos", f"'{n.valor}' espera {len(tipos)} y recibió {len(args)}", "Revise la llamada.")
        for a, t in zip(args, tipos): self.exigir(a, t, defs)

    def visitar(self, n, defs):
        c, h = n.clase, n.hijos
        if c == "Programa":
            for m in h:
                if m.clase == "Método":
                    if m.valor in self.metodos: self.err(m, "Método repetido", f"'{m.valor}' ya existe", "No se admite sobrecarga.")
                    self.metodos[m.valor] = (m.ret, [p.valor for p in m.hijos[0].hijos])
            for x in h: defs = self.visitar(x, defs)
        elif c == "Método":
            fuera, previo = self.amb, self.ret
            self.amb, self.ret, self.ambito = {}, n.ret, n.valor
            for p in h[0].hijos: self.declarar(p.hijos[0], p.valor)
            self.visitar(h[1], set(self.amb))
            if n.ret != "void" and not retorna(h[1]):
                self.err(n, "Falta return", f"'{n.valor}' no devuelve valor en todos los caminos", "Agregue return.")
            self.amb, self.ret, self.ambito = fuera, previo, "Principal"
        elif c in ("Bloque", "For"):
            fuera = self.amb
            self.amb = dict(fuera)
            if c == "Bloque":
                for x in h: defs = self.visitar(x, defs)
                defs = defs & set(fuera)
            else:
                defs = self.visitar(h[0], defs)
                self.exigir(h[1], "bool", defs)
                self.visitar(h[3], defs)
                self.visitar(h[2], defs)
                defs = defs & set(fuera)
            self.amb = fuera
        elif c == "Declaración":
            var, e, tipo = h[0], h[1] if len(h) > 1 else None, n.valor
            if e and tipo == "var":
                self.visitar(e, defs)
                tipo = e.td
            elif e:
                self.exigir(e, tipo, defs)
            elif tipo == "var":
                self.err(var, "Declaración inválida", "'var' necesita un valor inicial", "Escriba var x = 0;")
            self.declarar(var, tipo)
            n.td = var.td
            defs = defs | {var.valor} if e else defs - {var.valor}
        elif c == "Asignación":
            d, e = h
            if d.clase == "Id":
                if d.valor not in self.amb: self.err(d, "Variable no declarada", f"'{d.valor}' no existe", "Declárela primero.")
                d.td = self.amb.get(d.valor)
                self.exigir(e, d.td, defs)
                defs = defs | {d.valor}
            else:
                self.visitar(d, defs)
                self.exigir(e, d.td, defs)
            n.td = d.td
        elif c == "If":
            self.exigir(h[0], "bool", defs)
            si = self.visitar(h[1], defs)
            defs = si & (self.visitar(h[2], defs) if len(h) > 2 else defs)
        elif c == "While":
            self.exigir(h[0], "bool", defs)
            self.visitar(h[1], defs)
        elif c == "DoWhile":
            defs = self.visitar(h[0], defs)
            self.exigir(h[1], "bool", defs)
        elif c in ("Print", "Expresión"):
            self.visitar(h[0], defs)
        elif c == "Return":
            if self.ret is None or bool(h) == (self.ret == "void"):
                self.err(n, "Return inválido", "return no coincide con el método", "void no devuelve valor; los demás sí.")
            elif h: self.exigir(h[0], self.ret, defs)
        elif c == "Num": n.td = "double" if isinstance(n.valor, float) else "int"
        elif c == "Bool": n.td = "bool"
        elif c == "Cadena": n.td = "string"
        elif c == "Id":
            if n.valor not in self.amb:
                self.err(n, "Variable no declarada", f"'{n.valor}' no existe en este ámbito", "Declárela antes de usarla.")
            elif n.valor not in defs:
                self.err(n, "Variable no inicializada", f"'{n.valor}' se usa sin tener un valor seguro", "Asígnele un valor.")
            n.td = self.amb.get(n.valor)
        elif c == "Nuevo": n.td = n.valor
        elif c == "Leer": n.td = "string"
        elif c == "Ternario":
            self.exigir(h[0], "bool", defs)
            self.visitar(h[1], defs)
            self.visitar(h[2], defs)
            tipos = {h[1].td, h[2].td}
            n.td = "double" if tipos == {"int", "double"} else h[1].td
            self.exigir(h[1], n.td)
            self.exigir(h[2], n.td)
        elif c == "NuevoArreglo":
            self.exigir(h[0], "int", defs)
            n.td = n.valor
        elif c == "Lista":
            if not n.valor: return self.err(n, "Lista inválida", "no se conoce el tipo del arreglo", "Use new int[] { ... }") or defs
            for x in h: self.exigir(x, n.valor[:-2], defs)
            n.td = n.valor
        elif c == "Llamada":
            if n.valor not in self.metodos:
                self.err(n, "Método no declarado", f"'{n.valor}' no existe", "Declare el método con su tipo.")
            else:
                n.td, tipos = self.metodos[n.valor]
                self.argumentos(n, h, tipos, defs)
        elif c in ("Índice", "Propiedad", "Método de objeto"):
            self.visitar(h[0], defs)
            t = h[0].td or ""
            g = generico(t)
            if c == "Índice":
                if t.endswith("[]"): clave, n.td = "int", t[:-2]
                elif t.startswith("Dictionary"): clave, n.td = g
                else:
                    clave = None
                    if t: self.err(n, "Índice inválido", f"{t} no admite [ ]", "Solo arreglos y diccionarios.")
                self.exigir(h[1], clave, defs)
            elif c == "Propiedad":
                if (n.valor == "Length" and (t.endswith("[]") or t == "string")) or (n.valor == "Count" and g): n.td = "int"
                elif t: self.err(n, "Propiedad inválida", f"{t} no tiene '{n.valor}'", "Use Length o Count.")
            else:
                firmas = {}
                if t.startswith("Stack"): firmas = {"Push": ("void", g), "Pop": (g[0], []), "Peek": (g[0], [])}
                elif g: firmas = {"Add": ("void", g), "ContainsKey": ("bool", g[:1])}
                if n.valor in firmas:
                    n.td, tipos = firmas[n.valor]
                    self.argumentos(n, h[1:], tipos, defs)
                elif t: self.err(n, "Método inválido", f"{t} no tiene '{n.valor}'", "Push, Pop, Peek, Add, ContainsKey.")
        else:
            for x in h: self.visitar(x, defs)
            self.operador(n)
        return defs

    def operador(self, n):
        tipos = [x.td for x in n.hijos]
        if None in tipos: return
        op = n.valor
        numeros = all(t in ("int", "double") for t in tipos)
        logicos = all(t == "bool" for t in tipos)
        if op == "+" and "string" in tipos: n.td = "string"
        elif op in ("&&", "||", "!") and logicos: n.td = "bool"
        elif op in ("==", "!=") and (numeros or len(set(tipos)) == 1): n.td = "bool"
        elif op not in ("&&", "||", "!", "==", "!=") and numeros:
            n.td = "bool" if op in REL else "double" if "double" in tipos else "int"
        else:
            self.err(n, "Operandos inválidos", f"'{op}' no admite {' y '.join(tipos)}", "Revise los tipos.")


# ---------- 4. Código intermedio ----------
class Intermedio:
    def __init__(self):
        self.q, self.nt, self.nl = [], 0, 0

    def temp(self):
        self.nt += 1
        return f"_t{self.nt}"

    def etiqueta(self):
        self.nl += 1
        return f"L{self.nl}"

    def emit(self, op, a=None, b=None, r=None):
        self.q.append((op, a, b, r))

    def nuevo(self, op, a=None, b=None):
        t = self.temp()
        self.emit(op, a, b, t)
        return t

    def gen(self, n):
        v = self.crudo(n)
        return self.nuevo("double", v) if getattr(n, "conv", False) else v

    def arreglo(self, tipo, tam):
        defecto = {"int": 0, "double": 0.0, "bool": False}.get(tipo[:-2], "")
        return self.nuevo("newarr", tam, Lit(defecto))

    def crudo(self, n):
        c, h = n.clase, n.hijos
        if c == "Programa":
            for x in h:
                if x.clase != "Método": self.gen(x)
            self.emit("halt")
            for m in h:
                if m.clase == "Método":
                    self.emit("func", r="fn_" + m.valor)
                    for p in reversed(m.hijos[0].hijos): self.emit("recv", r=p.hijos[0].valor)
                    self.gen(m.hijos[1])
                    self.emit("ret")
        elif c == "Bloque":
            for x in h: self.gen(x)
        elif c in ("Num", "Bool", "Id"): return n.valor
        elif c == "Cadena": return Lit(n.valor)
        elif c in ("Unario", "Binario"):
            args = [self.gen(x) for x in h] + [None]
            return self.nuevo(n.valor, args[0], args[1])
        elif c == "Nuevo": return self.nuevo("new", Lit(n.valor))
        elif c == "NuevoArreglo": return self.arreglo(n.valor, self.gen(h[0]))
        elif c == "Lista":
            t = self.arreglo(n.valor, len(h))
            for i, x in enumerate(h): self.emit("set", i, self.gen(x), t)
            return t
        elif c == "Índice": return self.nuevo("idx", self.gen(h[0]), self.gen(h[1]))
        elif c == "Propiedad": return self.nuevo("len", self.gen(h[0]))
        elif c == "Método de objeto":
            obj, *a = [self.gen(x) for x in h]
            if n.valor == "Push": self.emit("push", a[0], r=obj)
            elif n.valor == "Add": self.emit("add", a[0], a[1], obj)
            elif n.valor == "ContainsKey": return self.nuevo("has", obj, a[0])
            else: return self.nuevo(n.valor.lower(), obj)
        elif c == "Llamada":
            for a in [self.gen(x) for x in h]: self.emit("param", a)
            t = None if n.td == "void" else self.temp()
            self.emit("call", Lit("fn_" + n.valor), r=t)
            return t
        elif c in ("Asignación", "Declaración"):
            if len(h) < 2: return
            if h[0].clase == "Índice":
                obj, i = [self.gen(x) for x in h[0].hijos]
                self.emit("set", i, self.gen(h[1]), obj)
            else:
                self.emit("=", self.gen(h[1]), None, h[0].valor)
        elif c == "Expresión": self.gen(h[0])
        elif c == "Return": self.emit("ret", self.gen(h[0]) if h else None)
        elif c == "Print": self.emit("write" if n.valor else "print", self.gen(h[0]))
        elif c == "Leer": return self.nuevo("read")
        elif c == "Ternario":
            t, otro, fin = self.temp(), self.etiqueta(), self.etiqueta()
            self.emit("ifFalse", self.gen(h[0]), r=otro)
            self.emit("=", self.gen(h[1]), None, t)
            self.emit("goto", r=fin)
            self.emit("label", r=otro)
            self.emit("=", self.gen(h[2]), None, t)
            self.emit("label", r=fin)
            return t
        elif c == "If":
            falso, fin = self.etiqueta(), self.etiqueta()
            self.emit("ifFalse", self.gen(h[0]), r=falso)
            self.gen(h[1])
            if len(h) > 2: self.emit("goto", r=fin)
            self.emit("label", r=falso)
            if len(h) > 2:
                self.gen(h[2])
                self.emit("label", r=fin)
        elif c in ("While", "For"):
            if c == "For": self.gen(h[0])
            ini, fin = self.etiqueta(), self.etiqueta()
            self.emit("label", r=ini)
            self.emit("ifFalse", self.gen(h[1] if c == "For" else h[0]), r=fin)
            self.gen(h[-1])
            if c == "For": self.gen(h[2])
            self.emit("goto", r=ini)
            self.emit("label", r=fin)
        elif c == "DoWhile":
            ini = self.etiqueta()
            self.emit("label", r=ini)
            self.gen(h[0])
            self.emit("if", self.gen(h[1]), r=ini)


def linea3d(q):
    op, a, b, r = q
    a, b = [fmt(x).lstrip("_") for x in (a, b)]
    r = fmt(r).lstrip("_")
    if op in ("label", "func"): return f"{r}:"
    if op == "set": return f"    {r}[{a}] = {b}"
    if op == "idx": return f"    {r} = {a}[{b}]"
    if op not in MNEM and op not in ("goto", "if", "ifFalse", "print", "="):
        args = ", ".join(x for x in (a, b) if x)
        if op in MUTAN: return f"    {op} {r}, {args}"
        return f"    {r + ' = ' if r else ''}{op} {args}".rstrip()
    if op == "goto": return f"    goto {r}"
    if op in ("if", "ifFalse"): return f"    {op} {a} goto {r}"
    if op == "print": return f"    print {a}"
    if op == "=": return f"    {r} = {a}"
    if op in ("!", "neg", "double"): return f"    {r} = {op} {a}"
    return f"    {r} = {a} {op} {b}"


def triples(q):
    ref, filas = {}, []
    for i, (op, a, b, r) in enumerate(q):
        a, b = [ref.get(x, fmt(x)) if isinstance(x, str) else fmt(x) for x in (a, b)]
        if op in ("label", "goto", "func", "recv"): a = r
        elif op in MUTAN: a = f"{ref.get(r, r).lstrip('_')}: {a}"
        elif op in ("if", "ifFalse"): b = r
        elif op == "=": a, b = r, a
        elif isinstance(r, str) and r.startswith("_"): ref[r] = f"({i})"
        filas.append((f"({i})", op, a, b))
    return filas


# ---------- 5. Optimización ----------
def optimizar(codigo):
    cambios, nuevo, const = [], [], {}
    for q in codigo:
        op, a, b, r = q
        if op in ("label", "func"): const = {}
        a, b = [const.get(x, x) if isinstance(x, str) else x for x in (a, b)]
        if (a, b) != q[1:3]: cambios.append(("Propagación de constantes", linea3d(q).strip(), linea3d((op, a, b, r)).strip()))
        antes = linea3d((op, a, b, r)).strip()
        if op in MNEM and not isinstance(a, (str, Lit)) and not isinstance(b, (str, Lit)):
            try:
                op, a, b = "=", calcular(op, a, b), None
                cambios.append(("Plegado de constantes", antes, linea3d((op, a, b, r)).strip()))
            except ZeroDivisionError:
                pass
        elif (op == "-" and type(b) is int and b == 0) or (op in ("*", "/") and type(b) is int and b == 1):
            op, b = "=", None
            cambios.append(("Simplificación algebraica", antes, linea3d((op, a, b, r)).strip()))
        if op in ("if", "ifFalse") and not isinstance(a, str):
            salta = bool(a) == (op == "if")
            cambios.append(("Salto constante", antes, f"goto {r}" if salta else "(eliminado)"))
            if not salta: continue
            op, a = "goto", None
        if op == "=" and not isinstance(a, str): const[r] = a
        elif op not in ("label", "goto", "if", "ifFalse", "print"): const.pop(r, None)
        nuevo.append((op, a, b, r))
    # código inalcanzable
    alcanzable, vivo = [], True
    for q in nuevo:
        if q[0] in ("label", "func"): vivo = True
        if vivo: alcanzable.append(q)
        else: cambios.append(("Código inalcanzable", linea3d(q).strip(), "(eliminado)"))
        if q[0] in ("goto", "ret", "halt"): vivo = False
    # temporales sin uso
    while True:
        usados = {x for q in alcanzable for x in q[1:3] if isinstance(x, str)} | {q[3] for q in alcanzable if q[0] in MUTAN}
        muertos = [q for q in alcanzable if (q[0] == "=" or q[0] in MNEM) and str(q[3]).startswith("_") and q[3] not in usados]
        if not muertos: break
        cambios += [("Temporal sin uso", linea3d(q).strip(), "(eliminado)") for q in muertos]
        alcanzable = [q for q in alcanzable if q not in muertos]
    # fusionar  t = a op b ; x = t
    final = []
    for q in alcanzable:
        if q[0] == "=" and final and str(q[1]).startswith("_") and final[-1][3] == q[1] and final[-1][0] not in MUTAN:
            previo = final.pop()
            unido = previo[:3] + (q[3],)
            cambios.append(("Eliminación de copia", f"{linea3d(previo).strip()} ; {linea3d(q).strip()}", linea3d(unido).strip()))
            q = unido
        final.append(q)
    return final, cambios


# ---------- 6. Generación de código ----------
def generar(codigo):
    asm = []
    for op, a, b, r in codigo:
        if op in ("label", "func"): asm.append(("LABEL", r))
        elif op == "goto": asm.append(("JMP", r))
        elif op == "halt": asm.append(("HALT",))
        elif op == "recv": asm.append(("POPARG", r))
        elif op == "call":
            asm.append(("CALL", a.v))
            if r: asm.append(("STORE", r, "R0"))
        elif op == "ret":
            if a is not None: asm.append(("LOAD", "R0", a))
            asm.append(("RET",))
        elif op in ("if", "ifFalse", "print", "write", "param", "=") or op in MNEM:
            asm.append(("LOAD", "R1", a))
            if op in ("if", "ifFalse"): asm.append(("JNZ" if op == "if" else "JZ", "R1", r))
            elif op in ("print", "write"): asm.append((op.upper(), "R1"))
            elif op == "param": asm.append(("PUSHARG", "R1"))
            else:
                if b is not None: asm.append(("LOAD", "R2", b))
                if op != "=": asm.append((MNEM[op], "R1") + (("R2",) if b is not None else ()))
                asm.append(("STORE", r, "R1"))
        else:
            asm.append(("OBJ", op, a, b, r))
    return asm + [("HALT",)]


def linea_asm(i):
    if i[0] == "LABEL": return f"{i[1]}:"
    args = [fmt(x).lstrip("_") for x in i[1:] if x is not None]
    if i[0] == "LOAD" and not isinstance(i[2], (str, Lit)): args[1] = "#" + args[1]
    return f"    {i[0]:<7} {', '.join(args)}"


# ---------- 7. Ejecución ----------
def ejecutar(asm, errores, leer=None, limite=100000):
    etiquetas = {i[1]: p for p, i in enumerate(asm) if i[0] == "LABEL"}
    inverso = {v: k for k, v in MNEM.items()}
    mem, reg, salida, traza, pc, pasos, llamadas, args = {}, {}, [], [], 0, 0, [], []
    registro = []

    def val(x):
        return mem[x] if isinstance(x, str) else x.v if isinstance(x, Lit) else x

    def objeto(op, a, b, r):
        if op == "read":
            mem[r] = (leer() if leer else "") or ""
            salida.append(mem[r] + "\n")
        elif op == "newarr":
            if val(a) < 0: raise RuntimeError("tamaño de arreglo negativo")
            mem[r] = [val(b)] * val(a)
        elif op == "new": mem[r] = [] if val(a).startswith("Stack") else {}
        elif op in ("idx", "set"):
            obj, i = (mem[a], val(b)) if op == "idx" else (mem[r], val(a))
            if isinstance(obj, list) and not 0 <= i < len(obj): raise RuntimeError(f"índice {i} fuera de rango")
            if op == "idx": mem[r] = obj[i]
            else: obj[i] = val(b)
        elif op == "len": mem[r] = len(val(a))
        elif op == "push": mem[r].append(val(a))
        elif op in ("pop", "peek"):
            if not val(a): raise RuntimeError("la pila está vacía")
            mem[r] = val(a).pop() if op == "pop" else val(a)[-1]
        elif op == "add":
            if val(a) in mem[r]: raise RuntimeError(f"la clave {val(a)} ya existe")
            mem[r][val(a)] = val(b)
        elif op == "has": mem[r] = val(b) in val(a)

    try:
        while asm[pc][0] != "HALT":
            ins, op = asm[pc], asm[pc][0]
            pasos += 1
            if pasos > limite: raise RuntimeError("se superó el límite de pasos (¿ciclo infinito?)")
            if op == "LOAD": reg[ins[1]] = val(ins[2])
            elif op == "STORE":
                mem[ins[1]] = reg[ins[2]]
                if not ins[1].startswith("_"): traza.append((pasos, ins[1], fmt(mem[ins[1]])))
            elif op in ("PRINT", "WRITE"): salida.append(cs(reg["R1"]) + ("\n" if op == "PRINT" else ""))
            elif op == "OBJ": objeto(*ins[1:])
            elif op == "PUSHARG": args.append(reg["R1"])
            elif op == "POPARG": mem[ins[1]] = args.pop()
            elif op == "CALL":
                if len(llamadas) >= 500: raise RuntimeError("demasiada recursión")
                llamadas.append((pc, mem))
                mem, pc = {}, etiquetas[ins[1]]
            elif op == "RET": pc, mem = llamadas.pop()
            elif op == "JMP": pc = etiquetas[ins[1]]
            elif op in ("JZ", "JNZ"):
                if bool(reg["R1"]) == (op == "JNZ"): pc = etiquetas[ins[2]]
            elif op != "LABEL":
                reg["R1"] = calcular(inverso[op], reg["R1"], reg.get("R2") if len(ins) > 2 else None)
            if len(registro) < 2000:
                efecto = ""
                if op == "LOAD": efecto = f"{ins[1]} = {fmt(reg[ins[1]])}"
                elif op == "STORE": efecto = f"{ins[1].lstrip('_')} = {fmt(reg[ins[2]])}"
                elif op in ("PRINT", "WRITE"): efecto = f"consola: {salida[-1]}"
                elif op == "OBJ" and ins[4] in mem: efecto = f"{ins[4].lstrip('_')} = {fmt(mem[ins[4]])}"
                registro.append(f"{linea_asm(ins).strip():<26} {efecto}")
            pc += 1
    except (RuntimeError, ArithmeticError, LookupError) as e:
        error(errores, "Ejecución", "Error en tiempo de ejecución", "-", "-", str(e),
              "Revise índices, claves, divisores y ciclos.")
    return mem, salida, traza, registro


def compilar(texto, leer=None):
    r = {"errores": []}
    E = r["errores"]
    r["tokens"] = lexico(texto, E)
    r["arbol"] = Parser(r["tokens"], E).programa()
    sem = Semantico(E)
    sem.visitar(r["arbol"], set())
    r["simbolos"] = sem.tabla
    if not E:
        inter = Intermedio()
        inter.gen(r["arbol"])
        r["tac"] = inter.q
        r["opt"], r["cambios"] = optimizar(inter.q)
        r["asm"] = generar(r["opt"])
        r["mem"], r["salida"], r["traza"], r["registro"] = ejecutar(r["asm"], E, leer)
    return r


# ---------- Memoria (estimación según .NET de 64 bits) ----------
TAM = {"int": 4, "double": 8, "bool": 1}


def alinear(n):
    return (n + 7) // 8 * 8


def monton(tipo, v):
    """Bytes aproximados que el valor ocupa en el montón (heap)."""
    if tipo in TAM: return 0
    if tipo == "string": return alinear(22 + 2 * len(v))
    if tipo.endswith("[]"):
        e = tipo[:-2]
        return alinear(24 + len(v) * TAM.get(e, 8)) + sum(monton(e, x) for x in v if x != "")
    g = generico(tipo)
    if tipo.startswith("Stack"):
        if not v: return 32
        cap = 4
        while cap < len(v): cap *= 2
        return 32 + alinear(24 + cap * TAM.get(g[0], 8)) + sum(monton(g[0], x) for x in v)
    if not v: return 80
    cap = next((p for p in (3, 7, 17, 37, 71, 163, 353, 761, 1597, 3371) if p >= len(v)), len(v))
    entrada = alinear(8 + TAM.get(g[0], 8) + TAM.get(g[1], 8))
    hijos = sum(monton(g[0], k) + monton(g[1], x) for k, x in v.items())
    return 80 + alinear(24 + 4 * cap) + alinear(24 + cap * entrada) + hijos


def memoria(simbolos, mem):
    filas, totales = [], {}
    for nombre, tipo, linea, ambito in simbolos:
        if not tipo: continue
        pila, heap = TAM.get(tipo, 8), 0 if tipo in TAM else "—"
        valor = "—"
        if ambito == "Principal" and nombre in mem:
            heap, valor = monton(tipo, mem[nombre]), fmt(mem[nombre])
        filas.append((ambito, nombre, tipo, "Pila" if tipo in TAM else "Referencia → montón", pila, heap, valor))
        t = totales.setdefault(ambito, [0, 0])
        t[0] += pila
        t[1] += heap if isinstance(heap, int) else 0
    for ambito, (p, h) in totales.items():
        filas.append((ambito, "TOTAL", "", "", p, h, ""))
    return filas


def pasos_de(r):
    """Lista de (fase, detalle, línea del código fuente o None)."""
    pasos = []
    def errores(fase):
        pasos.extend((fase, f"ERROR: {e[4]}", e[2]) for e in r["errores"] if e[0] == fase)
    def recorrer(n, nivel, fase):
        if fase == "Sintáctico": pasos.append((fase, "  " * nivel + n.texto(), n.linea))
        elif n.td: pasos.append((fase, f"{n.texto()}  →  {n.td}", n.linea))
        for h in n.hijos: recorrer(h, nivel + 1, fase)
    pasos += [("Léxico", f"{t.tipo:<14} {t.lex}", t.linea) for t in r["tokens"][:-1]]
    errores("Léxico")
    recorrer(r["arbol"], 0, "Sintáctico")
    errores("Sintáctico")
    recorrer(r["arbol"], 0, "Semántico")
    errores("Semántico")
    if "tac" in r:
        pasos += [("Intermedio", linea3d(q), None) for q in r["tac"]]
        pasos += [("Optimización", f"{c[0]}: {c[1]}  ⇒  {c[2]}", None) for c in r["cambios"]]
        pasos += [("Generación", linea_asm(i), None) for i in r["asm"]]
        pasos += [("Ejecución", x, None) for x in r["registro"]]
        errores("Ejecución")
    return pasos


# ---------- Interfaz ----------
EJEMPLO = """int a = 10;
int b = 0;
if (a > 3 && !(a == 5)) { b = a + 1; } else { b = 0; }
while (a > 0 || b < 5) { a--; }
do { b = b + 1; } while (b < 10 && !(a == 3));
Console.WriteLine(b);
"""


class App(tk.Tk):
    MENUS = {"Léxico": ["Tabla de tokens"],
             "Sintáctico": ["Árbol sintáctico", "Árbol sintáctico (gráfico)"],
             "Semántico": ["Árbol anotado", "Árbol anotado (gráfico)", "Tabla de símbolos"],
             "Intermedio": ["Código de 3 direcciones", "Cuádruplos", "Triples"],
             "Optimización": ["Código optimizado", "Cambios realizados"],
             "Generación": ["Código ensamblador"],
             "Ejecución": ["Resultados", "Traza de variables"],
             "Memoria": ["Uso de memoria"],
             "Reproducción": ["Paso a paso"]}

    def __init__(self):
        super().__init__()
        self.title("Compilador de 7 fases - C#")
        self.geometry("1200x720")
        self.r, self.vista, self.job = None, "Resultados", None
        menu = tk.Menu(self)
        for fase, vistas in self.MENUS.items():
            sub = tk.Menu(menu, tearoff=0)
            for v in vistas: sub.add_command(label=v, command=lambda v=v: self.mostrar(v))
            menu.add_cascade(label=fase, menu=sub)
        self.config(menu=menu)
        barra = ttk.Frame(self)
        barra.pack(fill="x", padx=5, pady=5)
        for txt, cmd in (("▶ Compilar y ejecutar", self.compilar), ("⏯ Reproducir", self.reproducir), ("Abrir archivo", self.abrir), ("Limpiar", self.limpiar)):
            ttk.Button(barra, text=txt, command=cmd).pack(side="left", padx=3)
        vert = ttk.PanedWindow(self, orient="vertical")
        vert.pack(fill="both", expand=True)
        horiz = ttk.PanedWindow(vert, orient="horizontal")
        izq = ttk.LabelFrame(horiz, text="Código fuente")
        self.editor = tk.Text(izq, font=("Consolas", 12), width=50, height=20, undo=True, wrap="none")
        self.editor.pack(fill="both", expand=True)
        self.editor.insert("1.0", EJEMPLO)
        self.der = ttk.LabelFrame(horiz, text="Resultado")
        horiz.add(izq, weight=2)
        horiz.add(self.der, weight=3)
        abajo = ttk.LabelFrame(vert, text="Errores (doble clic para ir a la línea)")
        self.errores = self.tabla(abajo, ["Fase", "Tipo", "Línea", "Col", "Descripción", "Nota"],
                                  [80, 170, 45, 40, 320, 420], 6)
        self.errores.bind("<Double-1>", self.ir_a_error)
        vert.add(horiz, weight=4)
        vert.add(abajo, weight=1)
        self.bind("<F5>", lambda e: self.compilar())

    def tabla(self, padre, columnas, anchos=None, alto=20):
        marco = ttk.Frame(padre)
        marco.pack(fill="both", expand=True)
        t = ttk.Treeview(marco, columns=columnas, show="headings", height=alto)
        for i, c in enumerate(columnas):
            t.heading(c, text=c)
            t.column(c, width=anchos[i] if anchos else 110)
        self.con_scroll(marco, t)
        return t

    def con_scroll(self, marco, w):
        y = ttk.Scrollbar(marco, orient="vertical", command=w.yview)
        x = ttk.Scrollbar(marco, orient="horizontal", command=w.xview)
        w.configure(yscrollcommand=y.set, xscrollcommand=x.set)
        y.pack(side="right", fill="y")
        x.pack(side="bottom", fill="x")
        w.pack(fill="both", expand=True)

    def filas(self, columnas, datos):
        t = self.tabla(self.der, columnas)
        for f in datos: t.insert("", "end", values=f)

    def texto(self, contenido):
        marco = ttk.Frame(self.der)
        marco.pack(fill="both", expand=True)
        w = tk.Text(marco, font=("Consolas", 11), wrap="none")
        w.insert("1.0", contenido)
        w.config(state="disabled")
        self.con_scroll(marco, w)

    def arbol(self, raiz, tipos):
        marco = ttk.Frame(self.der)
        marco.pack(fill="both", expand=True)
        t = ttk.Treeview(marco, columns=("tipo",) if tipos else ())
        t.heading("#0", text="Nodo")
        t.column("#0", width=380)
        if tipos: t.heading("tipo", text="Tipo")
        def meter(padre, n):
            i = t.insert(padre, "end", text=n.texto(), open=True, values=(n.td or "",))
            for h in n.hijos: meter(i, h)
        meter("", raiz)
        self.con_scroll(marco, t)

    def grafico(self, raiz, tipos):
        marco = ttk.Frame(self.der)
        marco.pack(fill="both", expand=True)
        c = tk.Canvas(marco, bg="white")
        hoja = [0]
        def dibujar(n, nivel):
            hijos = [dibujar(h, nivel + 1) for h in n.hijos]
            if hijos: x = (hijos[0][0] + hijos[-1][0]) / 2
            else:
                x = 70 + hoja[0] * 110
                hoja[0] += 1
            y = 30 + nivel * 70
            for hx, hy in hijos: c.create_line(x, y + 16, hx, hy - 16, fill="#777")
            etiqueta = fmt(n.valor) if n.valor is not None else n.clase
            if tipos and n.td: etiqueta += f"\n:{n.td}"
            c.create_rectangle(x - 48, y - 16, x + 48, y + 16, fill="#e8f1ff")
            c.create_text(x, y, text=etiqueta, justify="center", font=("Arial", 9))
            return x, y
        dibujar(raiz, 0)
        c.configure(scrollregion=c.bbox("all"))
        self.con_scroll(marco, c)

    def mostrar(self, vista):
        self.vista = vista
        self.pausar()
        self.editor.tag_remove("actual", "1.0", "end")
        for w in self.der.winfo_children(): w.destroy()
        self.der.config(text=f"Resultado — {vista}")
        r = self.r
        if r is None: return self.texto("Presione «Compilar y ejecutar» (F5).")
        if vista == "Paso a paso": return self.panel_pasos()
        if vista == "Uso de memoria":
            self.texto_corto("Estimación para .NET de 64 bits. Las variables locales de métodos solo existen durante la llamada.")
            return self.filas(["Ámbito", "Variable", "Tipo", "Ubicación", "Bytes pila", "Bytes montón", "Valor final"],
                              memoria(r["simbolos"], r.get("mem", {})))
        if vista == "Tabla de tokens":
            self.filas(["#", "Token", "Lexema", "Línea", "Columna"],
                       [(i, t.tipo, t.lex, t.linea, t.col) for i, t in enumerate(r["tokens"][:-1], 1)])
        elif vista.startswith("Árbol"):
            dibujo = self.grafico if "gráfico" in vista else self.arbol
            dibujo(r["arbol"], "anotado" in vista)
        elif vista == "Tabla de símbolos":
            self.filas(["Variable", "Tipo", "Declarada en línea", "Ámbito"], r["simbolos"])
        elif "tac" not in r:
            self.texto("Fase no ejecutada: corrija primero los errores de las fases de análisis.")
        elif vista == "Código de 3 direcciones": self.texto("\n".join(map(linea3d, r["tac"])))
        elif vista == "Cuádruplos":
            self.filas(["#", "Operador", "Arg1", "Arg2", "Resultado"],
                       [(i, q[0], *[fmt(x).lstrip("_") for x in q[1:]]) for i, q in enumerate(r["tac"])])
        elif vista == "Triples":
            self.filas(["Posición", "Operador", "Arg1", "Arg2"], triples(r["tac"]))
        elif vista == "Código optimizado":
            self.texto(f"Instrucciones: {len(r['tac'])} → {len(r['opt'])}\n\n" + "\n".join(map(linea3d, r["opt"])))
        elif vista == "Cambios realizados": self.filas(["Técnica", "Antes", "Después"], r["cambios"])
        elif vista == "Código ensamblador": self.texto("\n".join(map(linea_asm, r["asm"])))
        elif vista == "Traza de variables": self.filas(["Paso", "Variable", "Nuevo valor"], r["traza"])
        else:
            variables = "\n".join(f"  {k} = {fmt(v)}" for k, v in r["mem"].items() if not k.startswith("_"))
            estado = "con errores" if r["errores"] else "correcta"
            self.texto(f"Ejecución {estado}\n\nSalida de consola:\n" + "".join(r["salida"])
                       + f"\n\nValores finales:\n{variables}")

    def texto_corto(self, msg):
        ttk.Label(self.der, text=msg, wraplength=600).pack(anchor="w", padx=5, pady=5)

    def reproducir(self):
        self.r = None
        self.compilar()
        if self.r:
            self.mostrar("Paso a paso")
            self.alternar()

    def panel_pasos(self):
        self.pasos, self.n = pasos_de(self.r), 0
        barra = ttk.Frame(self.der)
        barra.pack(fill="x", pady=3)
        self.boton = ttk.Button(barra, text="▶ Reproducir", command=self.alternar)
        self.boton.pack(side="left", padx=2)
        for txt, cmd in (("Paso →", self.un_paso), ("Saltar fase", self.saltar), ("Reiniciar", lambda: self.mostrar("Paso a paso"))):
            ttk.Button(barra, text=txt, command=cmd).pack(side="left", padx=2)
        ttk.Label(barra, text="Pausa (ms):").pack(side="left", padx=5)
        self.demora = tk.IntVar(value=250)
        ttk.Spinbox(barra, from_=20, to=2000, increment=50, width=6, textvariable=self.demora).pack(side="left")
        self.estado = ttk.Label(self.der, font=("Arial", 11, "bold"))
        self.estado.pack(anchor="w", padx=5)
        marco = ttk.Frame(self.der)
        marco.pack(fill="both", expand=True)
        self.bitacora = tk.Text(marco, font=("Consolas", 11), wrap="none", state="disabled")
        self.con_scroll(marco, self.bitacora)
        self.editor.tag_config("actual", background="#ffe58a")

    def un_paso(self):
        if self.n >= len(self.pasos): return False
        fase, detalle, linea = self.pasos[self.n]
        nueva = self.n == 0 or self.pasos[self.n - 1][0] != fase
        self.n += 1
        self.bitacora.config(state="normal")
        if nueva: self.bitacora.insert("end", f"\n===== FASE: {fase.upper()} =====\n")
        self.bitacora.insert("end", detalle + "\n")
        self.bitacora.config(state="disabled")
        self.bitacora.see("end")
        self.estado.config(text=f"{fase} — paso {self.n} de {len(self.pasos)}")
        self.editor.tag_remove("actual", "1.0", "end")
        if isinstance(linea, int):
            self.editor.tag_add("actual", f"{linea}.0", f"{linea}.end")
            self.editor.see(f"{linea}.0")
        return True

    def avanzar_solo(self):
        self.job = None
        if not self.un_paso():
            return self.boton.config(text="▶ Reproducir")
        try: ms = max(20, self.demora.get())
        except tk.TclError: ms = 250
        self.job = self.after(ms, self.avanzar_solo)

    def alternar(self):
        if self.job: return self.pausar()
        self.boton.config(text="⏸ Pausar")
        self.avanzar_solo()

    def pausar(self):
        if self.job:
            self.after_cancel(self.job)
            self.job = None
            if self.boton.winfo_exists(): self.boton.config(text="▶ Reproducir")

    def saltar(self):
        if self.n >= len(self.pasos): return
        fase = self.pasos[self.n][0]
        while self.n < len(self.pasos) and self.pasos[self.n][0] == fase: self.un_paso()

    def compilar(self):
        try:
            self.r = compilar(self.editor.get("1.0", "end-1c"),
                              lambda: simpledialog.askstring("Console.ReadLine", "Ingrese un dato:", parent=self))
        except RecursionError:
            self.r = None
            return self.texto_error("El código tiene demasiados niveles de anidamiento.")
        self.errores.delete(*self.errores.get_children())
        for e in self.r["errores"]: self.errores.insert("", "end", values=e)
        if not self.r["errores"]: self.errores.insert("", "end", values=("—", "Sin errores", "", "", "Compilación exitosa", ""))
        self.mostrar(self.vista)

    def texto_error(self, msg):
        for w in self.der.winfo_children(): w.destroy()
        self.texto(msg)

    def ir_a_error(self, _):
        sel = self.errores.selection()
        if not sel: return
        linea, col = self.errores.item(sel[0], "values")[2:4]
        if str(linea).isdigit():
            pos = f"{linea}.{int(col) - 1}"
            self.editor.mark_set("insert", pos)
            self.editor.see(pos)
            self.editor.focus()

    def abrir(self):
        ruta = filedialog.askopenfilename(filetypes=[("C#", "*.cs"), ("Texto", "*.txt"), ("Todos", "*.*")])
        if ruta:
            with open(ruta, encoding="utf-8", errors="replace") as f:
                self.editor.delete("1.0", "end")
                self.editor.insert("1.0", f.read())

    def limpiar(self):
        self.editor.delete("1.0", "end")
        self.pausar()
        self.errores.delete(*self.errores.get_children())
        self.r = None
        self.mostrar(self.vista)


if __name__ == "__main__":
    App().mainloop()
