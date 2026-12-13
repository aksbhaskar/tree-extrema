"""Small arithmetic checker for the local inequalities in the finite proof.

A fact P stores the exact integer polynomial P and a bit. The bit means
P > 0 if true, P >= 0 otherwise. The inputs are ordered real variables.
The only rules beyond ordered-ring arithmetic are the elementary laws
of positive real powers documented in ARITHMETIC.md. No numeric sampling.
"""
from dataclasses import dataclass
from math import prod


def require(valid, *reason):
    if not valid:
        raise ValueError(reason)


@dataclass(frozen=True)
class Poly:
    """A sparse integer polynomial, monomials represented by sorted tuples."""
    terms: tuple

    @staticmethod
    def build(pairs):
        coeffs = {}
        for monomial, c in pairs:
            require(type(c) is int, "integer coefficients required", c)
            key = tuple(sorted(monomial))
            coeffs[key] = coeffs.get(key, 0) + c
        return Poly(tuple(sorted((m, c) for m, c in coeffs.items() if c)))

    def __add__(self, other):
        return Poly.build(self.terms + poly(other).terms)

    __radd__ = __add__

    def __neg__(self):
        return Poly.build((m, -c) for m, c in self.terms)

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return poly(other) + (-self)

    def __mul__(self, other):
        return Poly.build((m + n, c * d)
                          for m, c in self.terms for n, d in poly(other).terms)

    __rmul__ = __mul__


def poly(x):
    return x if isinstance(x, Poly) else Poly.build([((), x)])


def var(name):
    require(isinstance(name, str) and name.isidentifier(), "symbol", name)
    return Poly.build([((name,), 1)])


@dataclass(frozen=True)
class Fact:
    value: Poly
    strict: bool


class Check:
    """Named deductions. A sign can be weakened but cannot be strengthened."""
    def __init__(self, hypotheses):
        self.facts = {}
        self.powers = {}
        self._record("one", poly(1), True)
        for name, (p, strict) in hypotheses.items():
            require(type(strict) is bool, "bad hypothesis", name)
            self._record(name, poly(p), strict)

    def _record(self, name, value, strict):
        require(name not in self.facts, "duplicate name", name)
        self.facts[name] = Fact(value, strict)
        return value

    def value(self, key):
        return self.facts[key].value

    def match(self, name, expression, strict=True):
        f = self.facts[name]
        require(f.value == poly(expression), "wrong conclusion", name)
        require(f.strict or not strict, "strict inequality missing", name)
        return f.value

    def add(self, name, target, *products):
        """The target must equal a sum of products of known nonnegative facts."""
        total = poly(0)
        strict = False
        for term in products:
            factors = (term,) if isinstance(term, str) else term
            require(len(factors) > 0, "empty product", name)
            total += prod((self.value(k) for k in factors), start=poly(1))
            strict = strict or all(self.facts[k].strict for k in factors)
        require(poly(target) == total, "polynomial identity failed", name)
        return self._record(name, total, strict)

    def cancel(self, name, target, known_product, positive):
        require(self.facts[positive].strict, "cancellation by zero possible", positive)
        f = self.facts[known_product]
        require(poly(target) * self.value(positive) == f.value, "bad cancellation", name)
        return self._record(name, poly(target), f.strict)

    def square(self, name, expression):
        return self._record(name, poly(expression) * poly(expression), False)

    def power(self, name, base, kind):
        """A positive base raised to b>0 ('f') or a<0 ('h') is positive."""
        require(kind in ("f", "h"), "power family")
        require(self.facts[base].strict, "base might be zero", base)
        p = self.value(base)
        ident = (kind, p)
        if p == poly(1):
            value = poly(1)
        elif ident in self.powers.values():
            alias = next(k for k, key in self.powers.items() if key == ident)
            value = self.value(alias)
        else:
            # Original variables cannot include '@'. Each new base gets a
            # distinct formal symbol, including across the two power families.
            value = Poly.build([(("@" + str(len(self.powers)),), 1)])
        self.powers[name] = ident
        return self._record(name, value, True)

    def lift(self, name, source, smaller, larger):
        """Check a comparison of products of bases, then apply a single power."""
        require(smaller and larger, "empty list of bases", name)
        kinds = {self.powers[k][0] for k in tuple(smaller) + tuple(larger)}
        require(len(kinds) == 1, "mixed exponents", name)
        src = self.facts[source]
        def bases(keys):
            return prod((self.powers[k][1] for k in keys), start=poly(1))
        require(bases(larger) - bases(smaller) == src.value,
                "base comparison mismatch", name)
        def powers(keys):
            return prod((self.value(k) for k in keys), start=poly(1))
        gap = powers(larger) - powers(smaller)
        return self._record(name, gap if kinds == {"f"} else -gap, src.strict)


# Everything below gives the particular input hypotheses, deductions and goals.
# Positive powers are denoted by f(t) = t^b, negative ones by h(t) = t^a.

def increments(c, e, D):
    """Inputs e > 0, D-e-1 >= 0, 2e-D >= 0."""
    c.match("e", e)
    c.match("gap", D - e - 1, False)
    c.match("half", 2 * e - D, False)
    c.add("e1", e + 1, "e", "one")
    c.add("D", D, "e1", "gap")
    c.add("D1", D + 1, "D", "one")
    c.add("D-e", D - e, "gap", "one")
    u = c.power("u", "e", "f")
    v = c.power("v", "e1", "f")
    X = c.power("X", "D", "f")
    Y = c.power("Y", "D1", "f")
    c.add("base1", e * (D + 1) * (D + 1) - (e + 1) * D * D,
          ("D", "half"), "e")
    c.add("base2", D * D - e * (D + 1), ("gap", "D1"), "one")
    c.lift("cross", "base1", ["v", "X", "X"], ["u", "Y", "Y"])
    c.lift("small", "base2", ["u", "Y"], ["X", "X"])
    c.lift("X-u", "D-e", ["u"], ["X"])
    c.lift("Y-X", "one", ["X"], ["Y"])
    c.lift("Y-v", "D-e", ["v"], ["Y"])
    c.lift("v-u", "one", ["u"], ["v"])
    diff = 2 * (Y - X) - (v - u)
    c.add("X2", X * X, ("X", "X"))
    c.add("scaled", X * X * diff, "cross", ("Y-X", "small"),
          ("Y-X", "X", "X-u"))
    c.cancel("increment", diff, "scaled", "X2")
    c.match("increment", diff)
    return u, v, X, Y


def gain():
    e, D, s, w = map(var, ("e", "D", "s", "w"))
    c = Check({"e": (e, True), "gap": (D - e - 1, False),
               "half": (2 * e - D, False), "s-1": (s - 1, False),
               "weight": (w, True)})
    u, v, X, Y = increments(c, e, D)
    # w can be any positive number, including (s+1)^a.
    target = s * (Y - v) - (1 - w) * (X - u) + (Y - X)
    c.add("endpoint gain", target, "increment", ("s-1", "Y-v"),
          ("weight", "X-u"))
    c.match("endpoint gain", target)
    return c


def transfer(c, x, y):
    """Inputs x > 0, y-x-1 > 0."""
    c.match("x", x)
    c.match("separation", y - x - 1)
    c.add("x1", x + 1, "x", "one")
    c.add("y1", y - 1, "x", "separation")
    c.add("y", y, "y1", "one")
    A = c.power("A", "x", "h")
    B = c.power("B", "y", "h")
    C = c.power("C", "x1", "h")
    E = c.power("E", "y1", "h")
    c.lift("AB-CE", "separation", ["A", "B"], ["C", "E"])
    c.lift("A-C", "one", ["A"], ["C"])
    c.lift("A-E", "separation", ["A"], ["E"])
    c.add("scaled transfer", A * (A + B - C - E), ("A-C", "A-E"), "AB-CE")
    c.cancel("transfer", A + B - C - E, "scaled transfer", "A")
    c.match("transfer", A + B - C - E)
    return A, B, C, E


def balance():
    x, y = var("x"), var("y")
    c = Check({"x": (x, True), "separation": (y - x - 1, True)})
    transfer(c, x, y)
    return c


def eccentricity_step():
    """For m >= 2, e >= 1, the marginal gain rises from e to e+1."""
    m, e = var("m"), var("e")
    c = Check({"m-2": (m - 2, False), "e-1": (e - 1, False)})
    c.add("e", e, "e-1", "one")
    c.add("gap", 0)
    c.add("half", e - 1, "e-1")
    u, v, X, Y = increments(c, e, e + 1)
    require(X == v, "shared f(e+1)")
    c.add("x", 1, "one")
    c.add("separation", m - 1, "m-2", "one")
    one, B, C, E = transfer(c, poly(1), m + 1)
    require(one == poly(1), "h(1)")
    # B=h(m+1), C=h(2), E=h(m). Convexity at 1 and m+1 bounds E-B.
    c.lift("C-E", "m-2", ["C"], ["E"])
    drop = E - B
    c.add("drop", 1 - 2 * drop, "transfer", "C-E", "B")
    step = (Y - drop * v) - (v - drop * u)
    c.add("twice step", 2 * step, "increment", ("drop", "v-u"))
    c.add("two", 2, "one", "one")
    c.cancel("eccentricity step", step, "twice step", "two")
    c.match("eccentricity step", step)
    return c


def load_step():
    """For m,e > 0, the marginal gain rises from load m-2 to m-1."""
    m, e = var("m"), var("e")
    c = Check({"x": (m, True), "e": (e, True)})
    c.add("separation", 1, "one")
    A, B, C, E = transfer(c, m, m + 2)
    require(C == E, "shared h(m+1)")
    c.add("e1", e + 1, "e", "one")
    u = c.power("u", "e", "f")
    v = c.power("v", "e1", "f")
    step = (v - (C - B) * u) - (v - (A - C) * u)
    c.add("load step", step, ("transfer", "u"))
    c.match("load step", step)
    return c


def drop_quarter():
    """The sharper original bound h(2)-h(3)<1/4 used in Section 3."""
    c = Check({})
    c.add("two", 2, "one", "one")
    c.add("three", 3, "two", "one")
    c.add("four", 4, "two", "two")
    A = c.power("A", "two", "h")
    B = c.power("B", "three", "h")
    c.lift("B-AA", "one", ["B"], ["A", "A"])
    c.square("square", 1 - 2 * A)
    c.add("quarter", 1 - 4 * (A - B), "square", ("four", "B-AA"))
    c.match("quarter", 1 - 4 * (A - B))
    return c


def verify():
    cases = [(gain, ["increment", "endpoint gain"]), (balance, ["transfer"]),
             (eccentricity_step, ["eccentricity step"]),
             (load_step, ["load step"]), (drop_quarter, ["quarter"])]
    for check, names in cases:
        c = check()
        for name in names:
            require(c.facts[name].strict, "missing strictness", name)
            print(f"PASS  {name}")
    print("Six sign deductions checked under the stated ordered-real and power laws.")


if __name__ == "__main__":
    verify()
