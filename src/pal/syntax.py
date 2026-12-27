"""Lexer, recursive-descent parser, AST and source spans for the PAL language.

PAL ("Program Analysis Language") is a small imperative language with:
  - integer / boolean literals, variables, unary and binary operators
  - heap objects (``new``), field and array loads/stores, aliases
  - if/else, while, break, return, assert, print
  - functions with call-by-value scalar arguments and alias arguments
  - symbolic input via ``input(name)``
  - source line numbers preserved on every AST node
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Optional


@dataclass(frozen=True)
class Span:
    line: int
    col: int
    end_col: int


@dataclass(frozen=True)
class Token:
    kind: str
    text: str
    span: Span


# Reserved words distinguished from identifiers during tokenization
KEYWORDS = frozenset({
    "fn", "let", "if", "else", "while", "break", "return",
    "assert", "print", "new", "true", "false", "input", "and", "or", "not",
})

TWO_CHAR = frozenset({"==", "!=", "<=", ">=", "&&", "||", "->"})


class ParseError(Exception):
    def __init__(self, message: str, span: Optional[Span] = None):
        self.span = span
        loc = f" at line {span.line}, col {span.col}" if span else ""
        super().__init__(f"parse error{loc}: {message}")


def tokenize(src: str) -> list[Token]:
    tokens: list[Token] = []
    i, line, col = 0, 1, 1
    n = len(src)
    while i < n:
        ch = src[i]
        if ch in " \t\r":
            i += 1
            col += 1
            continue
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue
                # Skip '#' line comments
        if ch == "#":
            while i < n and src[i] != "\n":
                i += 1
            continue
        start = (line, col)
        if ch.isdigit():
            j = i
            while j < n and src[j].isdigit():
                j += 1
            text = src[i:j]
            tokens.append(Token("INT", text, Span(*start, col + j - i)))
            col += j - i
            i = j
            continue
        if ch.isalpha() or ch == "_":
            j = i
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            text = src[i:j]
            kind = text if text in KEYWORDS else "ID"
            tokens.append(Token(kind, text, Span(*start, col + j - i)))
            col += j - i
            i = j
            continue
                # Match two-character operators before single-character ones
        if src[i:i + 2] in TWO_CHAR:
            text = src[i:i + 2]
            tokens.append(Token(text, text, Span(*start, col + 2)))
            i += 2
            col += 2
            continue
        if ch in "+-*/%<>=!(){}[],;:&.":
            tokens.append(Token(ch, ch, Span(*start, col + 1)))
            i += 1
            col += 1
            continue
        raise ParseError(f"unexpected character {ch!r}", Span(*start, col + 1))
    tokens.append(Token("EOF", "", Span(line, col, col)))
    return tokens


# ---------------------------------------------------------------------------
# AST: subclasses declare their own fields first; ``span`` is appended last by
# the dataclass machinery, so construct nodes with keyword ``span=...``.
# ---------------------------------------------------------------------------

@dataclass
class Node:
    span: Span


@dataclass
class Expr(Node):
    pass


@dataclass
class IntLit(Expr):
    value: int


@dataclass
class BoolLit(Expr):
    value: bool


@dataclass
class VarRef(Expr):
    name: str


@dataclass
class Unary(Expr):
    op: str
    operand: Expr


@dataclass
class Binary(Expr):
    op: str
    lhs: Expr
    rhs: Expr


@dataclass
class Alloc(Expr):
    size: Expr


@dataclass
class FieldLoad(Expr):
    base: Expr
    field: str


@dataclass
class ArrayLoad(Expr):
    base: Expr
    index: Expr


@dataclass
class Call(Expr):
    name: str
    args: list[Expr]


@dataclass
class Input(Expr):
    name: str


@dataclass
class Stmt(Node):
    pass


@dataclass
class Assign(Stmt):
    target: str
    value: Expr
    field: Optional[str] = None
    index: Optional[Expr] = None


@dataclass
class If(Stmt):
    cond: Expr
    then_body: list[Stmt]
    else_body: list[Stmt] = field(default_factory=list)


@dataclass
class While(Stmt):
    cond: Expr
    body: list[Stmt]


@dataclass
class Break(Stmt):
    pass


@dataclass
class Return(Stmt):
    value: Optional[Expr] = None


@dataclass
class Assert(Stmt):
    cond: Expr
    label: str = ""


@dataclass
class Print(Stmt):
    value: Expr


@dataclass
class ExprStmt(Stmt):
    value: Expr


@dataclass
class BlockStmt(Stmt):
    """Transparent container for a nested ``{ ... }`` block."""
    body: list[Stmt]


@dataclass
class Function(Node):
    name: str
    params: list[str]
    body: list[Stmt]


@dataclass
class Program:
    functions: dict[str, Function]
    order: list[str]
    source: str

    def get(self, name: str) -> Function:
        return self.functions[name]


class Parser:
    def __init__(self, tokens: list[Token]):
        self.tokens = tokens
        self.pos = 0

    def peek(self, offset: int = 0) -> Token:
        return self.tokens[min(self.pos + offset, len(self.tokens) - 1)]

    def take(self, kind: Optional[str] = None) -> Token:
        tok = self.peek()
        if kind is not None and tok.kind != kind:
            raise ParseError(f"expected {kind!r}, found {tok.text or tok.kind!r}", tok.span)
        self.pos += 1
        return tok

    def match(self, kind: str) -> bool:
        if self.peek().kind == kind:
            self.pos += 1
            return True
        return False

        # Top level is a sequence of function definitions; ``main`` is required
    def parse(self) -> Program:
        funcs: dict[str, Function] = {}
        order: list[str] = []
        while self.peek().kind != "EOF":
            fn = self.function()
            if fn.name in funcs:
                raise ParseError(f"duplicate function {fn.name!r}", fn.span)
            funcs[fn.name] = fn
            order.append(fn.name)
        if "main" not in funcs:
            raise ParseError("program must define 'main'")
        return Program(funcs, order, "")

    def function(self) -> Function:
        kw = self.take("fn")
        name = self.take("ID")
        self.take("(")
        params: list[str] = []
        if self.peek().kind != ")":
            params.append(self.take("ID").text)
            while self.match(","):
                params.append(self.take("ID").text)
        self.take(")")
        body = flatten(self.block())
        return Function(name=name.text, params=params, body=body, span=kw.span)

    def block(self) -> list[Stmt]:
        self.take("{")
        stmts: list[Stmt] = []
        while self.peek().kind not in ("}", "EOF"):
            stmts.append(self.statement())
        self.take("}")
        return stmts

    def statement(self) -> Stmt:
        tok = self.peek()
        if tok.kind == "{":
            return BlockStmt(body=self.block(), span=tok.span)
        if tok.kind == "if":
            return self.if_stmt()
        if tok.kind == "while":
            return self.while_stmt()
        if tok.kind == "break":
            self.take("break")
            self.take(";")
            return Break(span=tok.span)
        if tok.kind == "return":
            self.take("return")
            val = None
            if self.peek().kind != ";":
                val = self.expr()
            self.take(";")
            return Return(value=val, span=tok.span)
                # Accept both ``assert(cond, label);`` and ``assert cond, label;``
        if tok.kind == "assert":
            self.take("assert")
            parenthesized = self.match("(")
            cond = self.expr()
            label = ""
            if self.match(","):
                label = self.take("ID").text
            if parenthesized:
                self.take(")")
            self.take(";")
            return Assert(cond=cond, label=label, span=tok.span)
        if tok.kind == "print":
            self.take("print")
            val = self.expr()
            self.take(";")
            return Print(value=val, span=tok.span)
        if tok.kind == "let":
            self.take("let")
            name = self.take("ID").text
            self.take("=")
            val = self.expr()
            self.take(";")
            return Assign(target=name, value=val, span=tok.span)
        if tok.kind == "ID":
            name = self.take("ID").text
                        # ``ID(`` in statement position denotes a call statement
            if self.peek().kind == "(":
                val = Call(name=name, args=self.args(), span=tok.span)
                self.take(";")
                return ExprStmt(value=val, span=tok.span)
            field: Optional[str] = None
            index: Optional[Expr] = None
            if self.match("."):
                field = self.take("ID").text
            elif self.match("["):
                index = self.expr()
                self.take("]")
            self.take("=")
            val = self.expr()
            self.take(";")
            return Assign(target=name, value=val, field=field, index=index, span=tok.span)
        val = self.expr()
        self.take(";")
        return ExprStmt(value=val, span=tok.span)

    def if_stmt(self) -> If:
        tok = self.take("if")
        self.take("(")
        cond = self.expr()
        self.take(")")
        then_body = self.block_or_stmt()
        else_body: list[Stmt] = []
        if self.match("else"):
            else_body = self.block_or_stmt()
        return If(cond=cond, then_body=then_body, else_body=else_body, span=tok.span)

    def while_stmt(self) -> While:
        tok = self.take("while")
        self.take("(")
        cond = self.expr()
        self.take(")")
        body = self.block_or_stmt()
        return While(cond=cond, body=body, span=tok.span)

    def block_or_stmt(self) -> list[Stmt]:
        if self.peek().kind == "{":
            return flatten(self.block())
        return [self.statement()]

    def expr(self) -> Expr:
        return self.or_expr()

        # Recursive descent ordered from lowest to highest precedence
    def or_expr(self) -> Expr:
        node = self.and_expr()
        while self.match("||") or self.match("or"):
            op = self.tokens[self.pos - 1].kind
            node = Binary(op=op, lhs=node, rhs=self.and_expr(), span=node.span)
        return node

    def and_expr(self) -> Expr:
        node = self.equality()
        while self.match("&&") or self.match("and"):
            op = self.tokens[self.pos - 1].kind
            node = Binary(op=op, lhs=node, rhs=self.equality(), span=node.span)
        return node

    def equality(self) -> Expr:
        node = self.relational()
        while self.peek().kind in ("==", "!="):
            op = self.take().kind
            node = Binary(op=op, lhs=node, rhs=self.relational(), span=node.span)
        return node

    def relational(self) -> Expr:
        node = self.additive()
        while self.peek().kind in ("<", "<=", ">", ">="):
            op = self.take().kind
            node = Binary(op=op, lhs=node, rhs=self.additive(), span=node.span)
        return node

    def additive(self) -> Expr:
        node = self.multiplicative()
        while self.peek().kind in ("+", "-"):
            op = self.take().kind
            node = Binary(op=op, lhs=node, rhs=self.multiplicative(), span=node.span)
        return node

    def multiplicative(self) -> Expr:
        node = self.unary()
        while self.peek().kind in ("*", "/", "%"):
            op = self.take().kind
            node = Binary(op=op, lhs=node, rhs=self.unary(), span=node.span)
        return node

    def unary(self) -> Expr:
        tok = self.peek()
        if tok.kind in ("-", "!", "not"):
            op = "not" if tok.kind == "not" else tok.kind
            self.take()
            return Unary(op=op, operand=self.unary(), span=tok.span)
        return self.postfix()

    def postfix(self) -> Expr:
        node = self.primary()
        while True:
            if self.match("."):
                f = self.take("ID")
                node = FieldLoad(base=node, field=f.text, span=node.span)
            elif self.match("["):
                idx = self.expr()
                self.take("]")
                node = ArrayLoad(base=node, index=idx, span=node.span)
            else:
                return node

    def args(self) -> list[Expr]:
        self.take("(")
        args: list[Expr] = []
        if self.peek().kind != ")":
            args.append(self.expr())
            while self.match(","):
                args.append(self.expr())
        self.take(")")
        return args

    def primary(self) -> Expr:
        tok = self.peek()
        if tok.kind == "INT":
            self.take()
            return IntLit(value=int(tok.text), span=tok.span)
        if tok.kind == "true":
            self.take()
            return BoolLit(value=True, span=tok.span)
        if tok.kind == "false":
            self.take()
            return BoolLit(value=False, span=tok.span)
        if tok.kind == "input":
            self.take("input")
            self.take("(")
            name = self.take("ID").text
            self.take(")")
            return Input(name=name, span=tok.span)
        if tok.kind == "new":
            self.take("new")
            size: Expr = IntLit(value=1, span=tok.span)
            if self.match("["):
                size = self.expr()
                self.take("]")
            return Alloc(size=size, span=tok.span)
        if tok.kind == "ID" and self.peek(1).kind == "(":
            name = self.take("ID").text
            args = self.args()
            return Call(name=name, args=args, span=tok.span)
        if tok.kind == "ID":
            self.take()
            return VarRef(name=tok.text, span=tok.span)
        if tok.kind == "(":
            self.take("(")
            node = self.expr()
            self.take(")")
            return node
        raise ParseError(f"expected expression, found {tok.text or tok.kind!r}", tok.span)


def parse(source: str) -> Program:
    prog = Parser(tokenize(source)).parse()
    prog.source = source
    return prog


# Flatten nested blocks while preserving if / while control structure
def flatten(stmts: list[Stmt]) -> list[Stmt]:
    out: list[Stmt] = []
    for s in stmts:
        if isinstance(s, BlockStmt):
            out.extend(flatten(s.body))
        elif isinstance(s, If):
            out.append(If(cond=s.cond, then_body=flatten(s.then_body),
                          else_body=flatten(s.else_body), span=s.span))
        elif isinstance(s, While):
            out.append(While(cond=s.cond, body=flatten(s.body), span=s.span))
        else:
            out.append(s)
    return out
