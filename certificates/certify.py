"""Numerical certificates for "Bounds for the four-slope sum-difference constant".

Run with:  python3 -I certify.py

Standard library only.  All arithmetic is exact rational arithmetic
(fractions.Fraction) on closed intervals whose endpoints are rounded outward to
multiples of 2**-PREC.  Logarithms of positive rationals are enclosed with the
series ln z = e ln 2 + 2 artanh y, y = (z'-1)/(z'+1), z = 2**e z',
3/4 <= z' < 3/2, with an explicit bound for the omitted tail.  No floating
point numbers are used, even in the diagnostic output.

Every claim checked here is asserted; the script stops with an AssertionError
if any check fails.  The sections correspond to the appendices of the paper
and of the supplement.
"""

from fractions import Fraction as Q
import sys

PREC = 320                     # endpoints are multiples of 2**-PREC
SCALE = 1 << PREC


# ---------------------------------------------------------------- intervals
def _down(x):
    return Q((x.numerator * SCALE) // x.denominator, SCALE)


def _up(x):
    return Q(-((-x.numerator * SCALE) // x.denominator), SCALE)


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None, exact=False):
        lo = Q(lo)
        hi = lo if hi is None else Q(hi)
        assert lo <= hi
        if exact:
            self.lo, self.hi = lo, hi
        else:
            self.lo, self.hi = _down(lo), _up(hi)

    @staticmethod
    def c(x):
        return x if isinstance(x, I) else I(Q(x), exact=True)

    def __add__(self, o):
        o = I.c(o)
        return I(self.lo + o.lo, self.hi + o.hi)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo, exact=True)

    def __sub__(self, o):
        return self + (-I.c(o))

    def __rsub__(self, o):
        return I.c(o) - self

    def __mul__(self, o):
        o = I.c(o)
        p = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return I(min(p), max(p))
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = I.c(o)
        assert o.lo > 0 or o.hi < 0, "division by an interval containing 0"
        return self * I(1 / o.hi, 1 / o.lo) if o.lo > 0 else \
            self * I(1 / o.hi, 1 / o.lo)

    def __rtruediv__(self, o):
        return I.c(o) / self

    def sq(self):
        if self.lo >= 0:
            return I(self.lo ** 2, self.hi ** 2)
        if self.hi <= 0:
            return I(self.hi ** 2, self.lo ** 2)
        return I(0, max(self.lo ** 2, self.hi ** 2))

    def absv(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return I(0, max(-self.lo, self.hi))

    def lt(self, o):
        return self.hi < I.c(o).lo

    def gt(self, o):
        return self.lo > I.c(o).hi

    def __repr__(self):
        return "[%s, %s]" % (dec(self.lo, 22, -1), dec(self.hi, 22, 1))


def imax(*xs):
    return I(max(x.lo for x in xs), max(x.hi for x in xs), exact=True)


def dec(x, digits, direction):
    """Decimal string of x rounded down (direction -1) or up (+1)."""
    s = 10 ** digits
    n = x * s
    k = n.numerator // n.denominator if direction < 0 else \
        -((-n.numerator) // n.denominator)
    sign = "-" if k < 0 else ""
    k = abs(k)
    return "%s%d.%0*d" % (sign, k // s, digits, k % s)


def show(name, x, digits=22):
    print("  %-34s [%s, %s]" % (name, dec(x.lo, digits, -1),
                                dec(x.hi, digits, 1)))


# -------------------------------------------------------------- logarithms
def _artanh_enclosure(y):
    """Enclose artanh(y) for rational |y| <= 1/3."""
    assert abs(y) <= Q(1, 3)
    s, term, k = Q(0), y, 0
    eps = Q(1, 1 << (PREC + 16))
    y2 = y * y
    while abs(term) / (2 * k + 1) > eps or k < 2:
        s += term / (2 * k + 1)
        term *= y2
        k += 1
    # omitted tail: |sum_{i>=k} y^(2i+1)/(2i+1)| <= |y|^(2k+1)/((2k+1)(1-y^2))
    tail = abs(term) / ((2 * k + 1) * (1 - y2))
    return s - tail, s + tail


_LN2 = None


def ln2():
    global _LN2
    if _LN2 is None:
        lo, hi = _artanh_enclosure(Q(1, 3))
        _LN2 = I(2 * lo, 2 * hi)
    return _LN2


def _ln_point(z):
    z = Q(z)
    assert z > 0
    e = 0
    while z >= Q(3, 2):
        z /= 2
        e += 1
    while z < Q(3, 4):
        z *= 2
        e -= 1
    y = (z - 1) / (z + 1)
    lo, hi = _artanh_enclosure(y)
    return I(2 * lo, 2 * hi) + e * ln2()


def ln(x):
    x = I.c(x)
    assert x.lo > 0
    a = _ln_point(x.lo)
    b = _ln_point(x.hi) if x.hi != x.lo else a
    return I(a.lo, b.hi, exact=True)


def log2(x):
    return ln(x) / ln2()


def H(dist):
    """Shannon entropy in bits of a dict value -> rational probability."""
    tot = sum(dist.values())
    assert tot == 1, tot
    h = I(0)
    for p in dist.values():
        assert p >= 0
        if p:
            h = h - I.c(p) * log2(p)
    return h


def hbin(p):
    return H({0: 1 - Q(p), 1: Q(p)})


def push(law, f):
    out = {}
    for k, p in law.items():
        v = f(*k) if isinstance(k, tuple) else f(k)
        out[v] = out.get(v, 0) + p
    return out


CHECKS = []


def check(cond, what):
    assert cond, "FAILED: " + what
    CHECKS.append(what)
    print("  ok  " + what)


def Phi(M, D, J):
    return (2 * D - J) / (M + D - J)


# =================================================================
# Part A.  Theorem 1.1: the mixed-moduli residue law and its lift.
# =================================================================
def mixed_table():
    """The eight-letter law of (w,i,j) in units of 10^-18 (paper, Table 1)."""
    t = {
        (0, -1, 0): 43036,
        (0, 1, 0): 4573659687,
        (1, 0, 0): 6624438541560205,
        (1, 1, 0): 1699209864359,
        (0, 0, 1): 73067,
        (0, 1, 1): 1494832,
        (1, 0, 1): 56540717,
    }
    t[(0, 0, 0)] = 10 ** 18 - sum(t.values())
    assert t[(0, 0, 0)] > 0
    return {k: Q(v, 10 ** 18) for k, v in t.items()}, t[(0, 0, 0)]


def digits(w, i, j, b):
    y = b ^ w
    A = b + 2 * (1 - 2 * b) * i
    B = y + 2 * (1 - 2 * y) * j
    E = (i + 2 * j - 1) if w else (i - 2 * j)
    return y, A, B, E


def residue_profile(law, name):
    """Per-letter residue entropies of the digit construction."""
    print("\n" + name)
    # digit identities
    for (w, i, j) in law:
        for b in (0, 1):
            y, A, B, E = digits(w, i, j, b)
            check(A - 2 * B == -b + 2 * (1 - 2 * b) * E,
                  "A-2B = -b+2(1-2b)E for (w,i,j,b)=%s" % ((w, i, j, b),))
            check(A % 2 == b and B % 2 == y and (A + B) % 2 == w,
                  "parities A=b, B=y, A+B=w (mod 2) for %s" % ((w, i, j, b),))
    Ivals = sorted({k[1] for k in law})
    Jvals = sorted({k[2] for k in law})
    Evals = sorted({digits(*k, 0)[3] for k in law})
    print("  values of i, j, E:", Ivals, Jvals, Evals)
    return Ivals, Jvals, Evals


def part_A():
    print("=" * 72)
    print("A. Theorem 1.1 (lower bound)")
    print("=" * 72)
    law, rem = mixed_table()
    print("  mass of (0,0,0) in units of 1e-18:", rem)
    Ivals, Jvals, Evals = residue_profile(law, "A.1 digit identities")
    # distinctness modulo 5 used in the decoding arguments
    for a in Evals:
        for c in Evals:
            if a != c:
                check((2 * (a - c)) % 5 != 0,
                      "2(E-E') != 0 mod 5 for E=%d, E'=%d" % (a, c))
    for a in Ivals:
        for c in Ivals:
            if a != c:
                check((2 * (a - c)) % 5 != 0,
                      "2(i-i') != 0 mod 5 for i=%d, i'=%d" % (a, c))
    for a in Jvals:
        for c in Jvals:
            if a != c:
                check((2 * (a - c)) % 5 != 0,
                      "2(j-j') != 0 mod 5 for j=%d, j'=%d" % (a, c))

    print("\nA.2 single-letter entropies (bits)")
    full = {}
    for (w, i, j), p in law.items():
        for b in (0, 1):
            full[(w, i, j, b)] = full.get((w, i, j, b), 0) + p / 2
    h_i = H(push(law, lambda w, i, j: i))
    h_j = H(push(law, lambda w, i, j: j))
    h_w = H(push(law, lambda w, i, j: w))
    h_E = H(push(law, lambda w, i, j: digits(w, i, j, 0)[3]))
    h_Ep = H(push(law, lambda w, i, j: digits(w, i, j, 0)[3] % 2))
    h_U = H(law)
    h_AB = H(push(full, lambda w, i, j, b: digits(w, i, j, b)[1]
                  - digits(w, i, j, b)[2]))
    h_wAB = H(push(full, lambda w, i, j, b: (w, digits(w, i, j, b)[1]
                                             - digits(w, i, j, b)[2])))
    for nm, v in [("I = H(i)", h_i), ("G = H(j)", h_j), ("H(w)", h_w),
                  ("e = H(E)", h_E), ("H(E mod 2)", h_Ep),
                  ("U = H(w,i,j)", h_U), ("F = H(A-B)", h_AB),
                  ("H(w,A-B)", h_wAB)]:
        show(nm, v)
    check(h_AB.hi >= h_wAB.lo and h_wAB.hi >= h_AB.lo,
          "H(A-B) = H(w,A-B) (w is A-B mod 2): enclosures overlap")
    half = h_E / 2
    check((h_E - h_Ep).lt(half), "H(E | E mod 2) < H(E)/2")
    check((h_U - h_w).lt(half), "H(w,i,j) - H(w) < H(E)/2")
    check(h_i.lt(half) and h_j.lt(half), "H(i), H(j) < H(E)/2")

    print("\nA.3 noise parameters")
    u = Q("-0.000013359166646507")
    x = Q("0.019347090633174416")
    gam = Q("1.821457291947134349")
    for nm, v in [("u", u), ("x", x), ("gamma", gam)]:
        check((v * 10 ** 18).denominator == 1, nm + " * 10^18 is an integer")
    for nm, v in [("(1+u-x)", 1 + u - x), ("(1-u-x)", 1 - u - x), ("x", x)]:
        z = v * 2 * 10 ** 18
        check(z.denominator == 1 and z % 2 == 0 and z > 0,
              nm + " * 2*10^18 is a positive even integer")
    # room for the residue coordinates: n + m + l <= gamma n for large n
    room = 1 + h_E / 2 + h_E / (2 * log2(5))
    check(room.lt(gam), "1 + e/2 + e/(2 log2 5) < gamma")
    # constants in the noise lemma
    a = 1 - abs(u) - x
    c_b = 2 / a + 1 / x + Q(1, 4) * (14 / a + 1 / x)
    check(c_b < Q("70.22"), "binomial and trace errors: 2/(1-|u|-x)+1/x+(14/(1-|u|-x)"
          "+1/x)/4 <= %s < 70.22" % dec(c_b, 6, 1))
    loge = 1 / ln2()
    check((loge / 2).lt(Q("0.722")), "log2(e)/2 < 0.722")
    check((Q("0.722") * Q(4, 3) / (1 - abs(u))) < 1,
          "0.722 * 4/(3(1-|u|)) < 1  (Lemma 5.4(c))")
    check((loge / 24 * 8 / (1 - u * u - x * x)).lt(1),
          "log2(e)/24 * 8/(1-u^2-x^2) < 1  (Lemma 5.4(a), upper bound)")

    print("\nA.4 the limiting profile and the rate")
    s = 1 + h_i + gam / 2 * log2(1 + u)
    t = 1 + h_j + gam / 2 * log2(1 - u)
    p = h_w + h_E + gam / 2 * log2(2 - 2 * x)
    q = h_AB + gam / 2 * log2(2 + 2 * x)
    D = 1 + h_E + gam / 2 * log2(5 - 3 * u + 4 * x)
    J = 1 + h_U + gam / 2 * log2(1 - u * u - x * x)
    M = imax(s, t, p, q)
    for nm, v in [("s_*", s), ("t_*", t), ("p_*", p), ("q_*", q),
                  ("M_*", M), ("D_*", D), ("J_*", J)]:
        show(nm, v)
    R = Phi(M, D, J)
    show("Phi_* = Phi(M_*,D_*,J_*)", R, 24)
    check(D.gt(M), "D_* > M_*")
    check((2 * M).gt(J), "2 M_* > J_*")
    check((M + D - J).gt(0), "M_* + D_* - J_* > 0")
    c0 = Q("1.699226404943128")
    check(R.gt(c0), "Phi_* > c_1 = 1.699226404943128")
    log10_50 = ln(50) / ln(10)
    show("log10 50", log10_50, 24)
    check(R.gt(Q("1.6992261807052766")),
          "Phi_* > 1.6992261807052766 (previous binary rate)")
    gain = R - Q("1.6992261807052766")
    show("Phi_* - 1.6992261807052766", gain, 24)
    check(Q(c0).__gt__(Q("1.698970004336019")) and
          log10_50.lt(Q("1.698970004336019")),
          "c_1 > 1.698970004336019 > log10 50")

    print("\nA.5 membership of the construction in the classes of Thm 1.3(b) (Prop 8.1)"
          "\n    [Thm 1.3(i)-(iii) when 1.3(a) is Remark 1.4; see SWITCHES.md]")
    check(((1 + h_i) * ln2() / gam).lt(Q("0.383")),
          "(A1): (1+I) ln2 / gamma < 0.383")
    show("(1+I) ln2 / gamma", (1 + h_i) * ln2() / gam)
    check((h_i / gam).lt(Q(1, 50000)) and (h_j / gam).lt(Q(1, 50000)),
          "(b)(i): I/gamma < 1/50000 and G/gamma < 1/50000")
    show("I / gamma", h_i / gam)
    check((h_i / gam).lt(Q(1, 20)), "(b)(ii): I/gamma < 1/20, and gamma >= 1")
    check((1 + h_U).lt(2 * gam), "(b)(iii): 1 + U < 2 gamma")
    return dict(I=h_i, G=h_j, W=h_w, E=h_E, U=h_U, F=h_AB, Phi=R,
                M=M, D=D, J=J)


def part_A_r4():
    """Value of the 26-letter variant (stated in a remark, not proved)."""
    print("\nA.6 the 26-letter variant mentioned in Remark 8.2 (value only)")
    rows = [
        (0, 0, 0, "99337385762214051076311332824464163050996270700884807938"),
        (1, 0, 0, "662443853618758958363396565894068142211733461298441163"),
        (1, 1, 0, "169920986057374873090581333625624255737415482756531"),
        (0, 1, 0, "457365967289150711606379358176267373685814560578"),
        (1, 0, 1, "5654071678287700942416525348875151980031621327"),
        (0, 1, 1, "149483230487461500687898114210078648340745303"),
        (0, 0, 1, "7306734444680333346612374712568199668584678"),
        (0, -1, 0, "4303644428816174562761345823502108680073386"),
        (1, -1, 1, "13646830309636039126530257669136863980"),
        (1, -1, 0, "4387939775225552986564911565392136"),
        (0, 0, -1, "1427780100149793664225779958916085"),
        (1, 1, -1, "160652257576934733486812688805685"),
        (1, 1, 1, "2316997341765596468749761669590"),
        (0, -1, -1, "472147651087099705037965374453"),
        (1, 0, -1, "1000836730801793445251308"),
        (0, 2, 1, "2182287208335298965093"),
        (1, 2, 0, "542973657311614664553"),
        (0, 1, 2, "41425044870979609"),
        (0, -1, 1, "3156314245276634"),
        (1, -1, 2, "438728528421693"),
        (1, 2, -1, "187058510355384"),
        (1, 0, 2, "151468506627"),
        (0, 2, 0, "66559257293"),
        (0, 1, -1, "34179704350"),
        (0, 2, 2, "4615"),
        (0, 0, 2, "8"),
    ]
    law = {(w, i, j): Q(int(v), 10 ** 56) for (w, i, j, v) in rows}
    check(sum(law.values()) == 1, "26-letter masses sum to 1")
    full = {}
    for (w, i, j), p in law.items():
        for b in (0, 1):
            full[(w, i, j, b)] = p / 2
    h_i = H(push(law, lambda w, i, j: i))
    h_j = H(push(law, lambda w, i, j: j))
    h_w = H(push(law, lambda w, i, j: w))
    h_E = H(push(law, lambda w, i, j: digits(w, i, j, 0)[3]))
    h_U = H(law)
    h_F = H(push(full, lambda w, i, j, b: (w, digits(w, i, j, b)[1]
                                           - digits(w, i, j, b)[2])))
    u = Q("-0.00001335916661792189908035454711770284133178553586")
    v = Q("0.01934709061915965949936718950973296783967382520262")
    gam = Q("1.82145729206831573569380010423560721906823644489349")
    s = 1 + h_i + gam / 2 * log2(1 + u)
    t = 1 + h_j + gam / 2 * log2(1 - u)
    p = h_w + h_E + gam / 2 * log2(2 - 2 * v)
    q = h_F + gam / 2 * log2(2 + 2 * v)
    D = 1 + h_E + gam / 2 * log2(5 - 3 * u + 4 * v)
    J = 1 + h_U + gam / 2 * log2(1 - u * u - v * v)
    M = imax(s, t, p, q)
    R = Phi(M, D, J)
    show("Phi (26-letter variant)", R, 40)
    check(R.gt(Q("1.69922640494312823295606313930236462605")),
          "26-letter value > 1.69922640494312823295606313930236462605")
    return R


# =================================================================
# Part B.  Theorem 1.2 (Remark 1.2 when \leangeneralfalse): constants in the integer character argument.
# =================================================================
def part_B():
    print("\n" + "=" * 72)
    print("B. Support-dependent upper bound (Theorem 1.2, or Remark 1.2; see SWITCHES.md)")
    print("=" * 72)
    e = Q(1, 250)
    check(e * e == 2 * Q(1, 125000), "sqrt(2/125000) = 1/250 exactly")
    # (3): (1-16e/9) y^2 - (8/3) y - 32/9 > 0 at y = 4, and the quadratic is
    # increasing for y >= 4 (vertex at (4/3)/(1-16e/9) < 4)
    a2 = 1 - Q(16, 9) * e
    check(a2 * 16 - Q(8, 3) * 4 - Q(32, 9) > 0,
          "(1-16e/9)*16 - 32/3 - 32/9 > 0 (root below 4)")
    check(Q(4, 3) / a2 < 4, "vertex (4/3)/(1-16e/9) < 4")
    check(1 - 64 * e > Q(36, 49), "1 - 64e > (6/7)^2")
    check(2 * 8 * e + 2 * e == 18 * e, "(1+ab) sqrt(e w2) + 2e <= 18 e")
    check(18 / (Q(3, 4) * Q(6, 7)) == 28, "18e/(b x2) <= 28 e")
    check(1 - 28 * e > Q(9, 16), "1 - 28e > 9/16 (no frequency with |f|=3/4)")
    check(44 * e < Q(1, 5), "44 e < 1/5")
    # concavity: (81/20)(1-5p/7) <= 5(1-p) on [0,1/5] (linear in p)
    for pp in (Q(0), Q(1, 5)):
        check(Q(81, 20) * (1 - 5 * pp / 7) <= 5 * (1 - pp),
              "(81/20)(1-5p/7) <= 5(1-p) at p=%s" % pp)
    p = Q(1, 5)
    psi = 7 * hbin(5 * p / 7) - 7 * p * hbin(Q(5, 7)) - 4 * hbin(p) \
        - hbin(p) / 20
    show("psi(1/5)", psi)
    check(psi.gt(0), "psi(1/5) = 7h(1/7) - (7/5)h(5/7) - (81/20)h(1/5) > 0")
    check(log2(5).gt(1), "h(p) >= p log2(1/p) >= p log2 5 > p for p <= 1/5")
    check(Q(1, 40) >= Q(1, 125000), "1/(40 log N) >= 1/(125000 log N)")


# =================================================================
# Part C.  Theorem 1.3(a) (Remark 1.4 when \leancondtwofalse): the tangent-plane certificate.
# =================================================================
def gauss_parts(r, a, b, c, d, u, v):
    """F(u,v) = ln(5-3u+4v) - (c+d) ln 2 + (r-a)ln(1+u) + (r-b)ln(1-u)
                + (r-c)ln(1-v) + (r-d)ln(1+v), and its gradient."""
    u, v = Q(u), Q(v)
    L = 5 - 3 * u + 4 * v
    F = ln(L) - (c + d) * ln2() + (r - a) * ln(1 + u) + (r - b) * ln(1 - u) \
        + (r - c) * ln(1 - v) + (r - d) * ln(1 + v)
    Fu = I.c(-3 / L + (r - a) / (1 + u) - (r - b) / (1 - u))
    Fv = I.c(4 / L - (r - c) / (1 - v) + (r - d) / (1 + v))
    return F, Fu, Fv


def part_C():
    print("\n" + "=" * 72)
    print("C. Conditional bound 292/171 (Theorem 1.3(a), or Remark 1.4; see SWITCHES.md)")
    print("=" * 72)
    r, a, b, c, d = Q("2.42"), Q("1.565"), Q("1.71"), Q("0.855"), Q("1.71")
    check(a + b + c + d == 1 + 2 * r, "a+b+c+d = 1+2r = 5.84")
    check(Q("0.855") * 2 == a + Q("0.145") and Q("0.855") * 2 == b and
          Q("0.855") * 1 == c and Q("0.855") * 2 == d and
          Q("0.855") * 3 - Q("0.145") == r and Q("0.855") + Q("0.145") == 1,
          "0.855*(KT) + 0.145*(z<=j) gives weights (a+0.145,b,c,d), r")
    check(min(r - a, r - b, r - c, r - d) >= 0, "r-a, r-b, r-c, r-d >= 0")
    u0, v0 = Q("-0.2371241"), Q("-0.0563451")
    F, Fu, Fv = gauss_parts(r, a, b, c, d, u0, v0)
    show("F(u0,v0)", F)
    show("F_u(u0,v0)", Fu)
    show("F_v(u0,v0)", Fv)
    check(F.lt(Q("-0.1114492")), "F(u0,v0) < -0.1114492")
    check(Fu.absv().lt(Q("0.000000071")) and Fv.absv().lt(Q("0.000000052")),
          "|F_u| < 7.1e-8, |F_v| < 5.2e-8")
    check(1 + abs(u0) < 2 and 1 + abs(v0) < 2, "|u-u0|,|v-v0| < 2 on the disc")
    sup = F + 2 * Fu.absv() + 2 * Fv.absv()
    check(sup.lt(Q("-0.1114")), "sup F <= F + 2|F_u| + 2|F_v| < -0.1114")
    check(Q("0.145") * Q("0.383") - Q("0.0557") + Q("0.0001168")
          == Q("-0.0000482"), "0.145*0.383 - 0.0557 + 0.0001168 = -0.0000482")
    check(Q("5.84") * Q("0.00002") == Q("0.0001168"), "5.84*0.00002 = 0.0001168")
    check((2 + 3 * r) * Q("0.000004") < Q("0.000048"),
          "(2+3r)*0.000004 = 0.00003704 < 0.000048")
    check((1 + 2 * r) / (1 + r) == Q(292, 171), "(1+2r)/(1+r) = 292/171")
    check(Q(7, 4) - Q(292, 171) == Q(29, 684), "7/4 - 292/171 = 29/684")
    # the Katz-Tao weights r=3, (a,b,c,d)=(2,2,1,2), used in Remark S2.5 (supplement, \leancondtwotrue only)
    r3, a3, b3, c3, d3 = Q(3), Q(2), Q(2), Q(1), Q(2)
    check(a3 + b3 + c3 + d3 == 1 + 2 * r3 and
          min(r3 - a3, r3 - b3, r3 - c3, r3 - d3) >= 0,
          "KT weights: a+b+c+d = 7, r-a,...,r-d >= 0")
    u3, v3 = Q("-0.25836265"), Q("-0.08920978")
    F3, F3u, F3v = gauss_parts(r3, a3, b3, c3, d3, u3, v3)
    show("F_KT(u0,v0)", F3)
    sup3 = F3 + 2 * F3u.absv() + 2 * F3v.absv()
    show("F_KT + 2|F_u| + 2|F_v|", sup3)
    check(sup3.lt(Q("-0.3812")), "KT weights: sup F < -0.3812")


# =================================================================
# Part D.  Theorem 1.3(b)(i)-(iii) (1.3(i)-(iii) when \leancondtwofalse): Gaussian-lift profile classes.
# =================================================================
def quad_cert(r, a, b, c, d, U, V):
    """B = (G + G_u^2/(2A) + G_v^2/(2B'))/ln 2 for the concave majorant."""
    G, Gu, Gv = gauss_parts(r, a, b, c, d, U, V)
    A = min(r - a, r - b)
    Bp = min(r - c, r - d)
    assert A > 0 and Bp > 0
    return (G + Gu.sq() / (2 * A) + Gv.sq() / (2 * Bp)) / ln2(), G, Gu, Gv


def part_D():
    print("\n" + "=" * 72)
    print("D. Gaussian-lift classes: Theorem 1.3(b)(i)-(iii), or 1.3(i)-(iii); see SWITCHES.md")
    print("=" * 72)

    print("\nD.1 class (b)(i): binary quotient, eta = 1/50000")
    r = Q("2.366761006798")
    V = Q("0.142345877")
    lam = 3 - r
    eta = Q(1, 50000)
    c, d = Q(1), r - 1
    bma = 3 / (5 + 4 * V)
    a = (1 + r - bma) / 2
    b = (1 + r + bma) / 2
    check(a + b == 1 + r and c + d == r, "a+b = 1+r, c+d = r")
    check(r - 1 <= a < r and r - 1 <= b < r and 0 < c < r and 0 < d < r,
          "r-1 <= a,b < r and 0 < c,d < r")
    Bc, G, Gu, Gv = quad_cert(r, a, b, c, d, 0, V)
    show("G(0,V)", G)
    show("B (bits, twice the scalar bound)", Bc)
    show("-2 lambda eta", I.c(-2 * lam * eta))
    check(Bc.lt(-2 * lam * eta), "B < -2 lambda eta")
    Cb = (1 + 2 * r) / (1 + r)
    show("(1+2r)/(1+r)", I.c(Cb))
    check(Cb < Q("1.702978620110"), "(1+2r)/(1+r) < 1.702978620110")

    print("\nD.2 class (b)(ii): products of binary-quotient and equal-axis blocks")
    r = Q("2.671168339288")
    V = Q("-0.027364945")
    lam = 3 - r
    c, d = r / 3, 2 * r / 3
    bma = 3 / (5 + 4 * V)
    a = (1 + r - bma) / 2
    b = (1 + r + bma) / 2
    check(a + b == 1 + r and c + d == r, "a+b = 1+r, c+d = r")
    check(0 < a < r and 0 < b < r, "0 < a, b < r")
    alpha = (2 - a) / lam
    check(alpha > Q(4, 3), "alpha = (2-a)/(3-r) > 4/3")
    check(a == 2 - alpha * lam and b == 2 + (alpha - 1) * lam,
          "a = 2 - alpha lambda, b = 2 + (alpha-1) lambda")
    coef = (66 * alpha - 63) / 20
    show("(66 alpha - 63)/20", I.c(coef))
    check(log2(3).gt(coef), "(66 alpha - 63)/20 < log2 3")
    Bc, G, Gu, Gv = quad_cert(r, a, b, c, d, 0, V)
    show("B (bits, twice the scalar bound)", Bc)
    target = -2 * lam * log2(3) / 3
    show("-2 lambda log2(3)/3", target)
    check(Bc.lt(target), "B < -2 lambda log2(3)/3")
    Cc = (1 + 2 * r) / (1 + r)
    show("(1+2r)/(1+r)", I.c(Cc))
    check(Cc < Q("1.727607151844"), "(1+2r)/(1+r) < 1.727607151844")

    print("\nD.3 class (b)(iii): residue excess E <= K m with K = 2")
    C = Q("1.734435464403")
    K = 2
    r = (C - 1) / (2 - C)
    show("r = (C-1)/(2-C)", I.c(r))
    check(Q(5, 2) < r < 3, "5/2 < r < 3")
    u0, v0 = Q(-2774113901, 10 ** 10), Q(-642248527, 10 ** 10)
    check(abs(u0) < Q(3, 10) and abs(v0) < Q(3, 10), "|u0|, |v0| < 3/10")
    Lg = 5 - 3 * u0 + 4 * v0
    det = 1 - u0 ** 2 - v0 ** 2
    const = 2 * (1 - r / 3) * K * ln2()
    Fr = ln(Lg) + r * ln(det) - (1 + r) / 2 * ln(1 - u0 ** 2) \
        - r / 3 * ln(1 - v0) - 2 * r / 3 * ln(1 + v0) - r * ln2()
    f = Fr + const
    fu = I.c(-3 / Lg - 2 * r * u0 / det + (1 + r) * u0 / (1 - u0 ** 2))
    fv = I.c(4 / Lg - 2 * r * v0 / det + (r / 3) / (1 - v0)
             - (2 * r / 3) / (1 + v0))
    Gr = ln(Lg) + (r - 1) / 2 * ln(1 - u0 ** 2) + r / 3 * ln(1 - v0 ** 2) \
        + r / 3 * ln(1 - v0) - r * ln2()
    Gu = I.c(-3 / Lg - (r - 1) * u0 / (1 - u0 ** 2))
    Gv = I.c(4 / Lg - (2 * r / 3) * v0 / (1 - v0 ** 2) - (r / 3) / (1 - v0))
    show("f(u0,v0)", f)
    show("f_u, f_v", fu)
    show("", fv)
    val = f + 5 * (fu.absv() + fv.absv()).sq()
    show("f + 5(|f_u|+|f_v|)^2", val)
    check(val.lt(0), "f + 5(|f_u|+|f_v|)^2 < 0 at the centre")
    check((Gu.sq() + Gv.sq()).lt(Q(1, 625)), "|grad G_r|_2 < 1/25")
    check((Gr - Fr).lt(Q(1, 500)), "G_r - F_r < 1/500 at the centre")
    check((13 * r - 29) / 25 >= Q(1, 10) and r * Q(19, 75) >= Q(1, 10),
          "(13r-29)/25 >= 1/10 and 19r/75 >= 1/10 (Hessian on the square)")
    check(r - 1 >= Q(3, 2) and r / 3 * Q(181, 100) >= Q(3, 2),
          "r-1 >= 3/2 and (r/3)*1.81 >= 3/2 (Hessian of G_r)")
    # the three-case bound 2/p^2 + 1/q^2 >= 1.81 for p + q = 2, p, q > 0
    check(2 / Q(21, 20) ** 2 >= Q(181, 100) and
          2 / Q(7, 5) ** 2 + 1 / (2 - Q(21, 20)) ** 2 >= Q(181, 100) and
          1 / (2 - Q(7, 5)) ** 2 >= Q(181, 100),
          "2/p^2 + 1/q^2 >= 1.81 in the three cases of Lemma S5.2")
    ell = Q(1, 10)
    check(Q(1, 500) + ell / 25 - Q(3, 4) * ell ** 2 < 0 and
          Q(1, 25) - Q(3, 2) * ell < 0,
          "1/500 + l/25 - 3l^2/4 < 0 for l >= 1/10")
    check((1 + 2 * r) / (1 + r) == C, "(1+2r)/(1+r) = 1.734435464403")


def main():
    part_A()
    part_A_r4()
    part_B()
    part_C()
    part_D()
    print("\nAll %d checks passed." % len(CHECKS))


if __name__ == "__main__":
    if not __debug__:
        sys.exit("This certificate requires assertions. Run without -O.")
    sys.setrecursionlimit(10000)
    main()
