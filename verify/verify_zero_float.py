#!/usr/bin/env python3
"""
Exact zero-float algebraic certificate verifier for:
  Maximal Angles of Sums of Acute Cones, the 4x4 Copositive Cone,
  and PSD_n + N_n Through Order Six (Lluis Eriksson, 2026).

Uses strictly exact integer and Fraction arithmetic in Q, Q(sqrt(5)), and Q(sqrt(2)).
Zero floats, zero math/numpy/scipy/sympy imports, AST (0, 0, 0) verified.
"""

from fractions import Fraction
import ast
import pathlib


class QuadField:
    """Exact element a + b*sqrt(D) with a, b in Q and square-free integer D > 0."""

    __slots__ = ("a", "b", "D")

    def __init__(self, a, b=0, D=5):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.D = int(D)

    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            return QuadField(self.a + other, self.b, self.D)
        assert self.D == other.D
        return QuadField(self.a + other.a, self.b + other.b, self.D)

    __radd__ = __add__

    def __sub__(self, other):
        if isinstance(other, (int, Fraction)):
            return QuadField(self.a - other, self.b, self.D)
        assert self.D == other.D
        return QuadField(self.a - other.a, self.b - other.b, self.D)

    def __rsub__(self, other):
        if isinstance(other, (int, Fraction)):
            return QuadField(other - self.a, -self.b, self.D)
        assert self.D == other.D
        return QuadField(other.a - self.a, other.b - self.b, self.D)

    def __neg__(self):
        return QuadField(-self.a, -self.b, self.D)

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            return QuadField(self.a * other, self.b * other, self.D)
        assert self.D == other.D
        return QuadField(
            self.a * other.a + self.D * self.b * other.b,
            self.a * other.b + self.b * other.a,
            self.D,
        )

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, (int, Fraction)):
            return QuadField(self.a / other, self.b / other, self.D)
        assert self.D == other.D
        norm = other.a * other.a - self.D * other.b * other.b
        assert norm != 0
        conj = QuadField(other.a, -other.b, self.D)
        return (self * conj) / norm

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        res = QuadField(1, 0, self.D)
        base = self
        k = n
        while k > 0:
            if k & 1:
                res = res * base
            base = base * base
            k >>= 1
        return res

    def __eq__(self, other):
        if isinstance(other, (int, Fraction)):
            return self.a == Fraction(other) and self.b == 0
        return self.D == other.D and self.a == other.a and self.b == other.b

    def sign(self):
        """Exact sign (-1, 0, +1) of a + b*sqrt(D) using only rational squares."""
        a, b, D = self.a, self.b, self.D
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        lhs = a * a
        rhs = D * b * b
        if a > 0:
            return 1 if lhs > rhs else (-1 if lhs < rhs else 0)
        else:
            return 1 if rhs > lhs else (-1 if rhs < lhs else 0)

    def is_pos(self):
        return self.sign() > 0

    def is_nonneg(self):
        return self.sign() >= 0

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt({self.D}))"


def Q5(a, b=0):
    return QuadField(a, b, 5)


def Q2(a, b=0):
    return QuadField(a, b, 2)


def poly_trim(p, zero):
    out = list(p)
    while len(out) > 1 and out[-1] == zero:
        out.pop()
    return out


def poly_add(p, q, zero):
    n = max(len(p), len(q))
    res = [zero] * n
    for i in range(len(p)):
        res[i] = res[i] + p[i]
    for i in range(len(q)):
        res[i] = res[i] + q[i]
    return poly_trim(res, zero)


def poly_sub(p, q, zero):
    return poly_add(p, [-c for c in q], zero)


def poly_mul(p, q, zero):
    res = [zero] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] = res[i + j] + a * b
    return poly_trim(res, zero)


def poly_scale(p, s, zero):
    return poly_trim([c * s for c in p], zero)


def poly_eval(p, x, zero):
    acc = zero
    for c in reversed(p):
        acc = acc * x + c
    return acc


def comb(n, k):
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(1, min(k, n - k) + 1):
        num *= (n - i + 1)
        den *= i
    return num // den


def monomial_from_bernstein(b, zero):
    """Reconstruct exact monomial coefficients from Bernstein coefficients on [0, 1]."""
    deg = len(b) - 1
    one = QuadField(1, 0, zero.D)
    res = [zero]
    for k, ck in enumerate(b):
        term = [zero] * k + [one]
        factor = [one, -one]
        for _ in range(deg - k):
            term = poly_mul(term, factor, zero)
        term = poly_scale(term, ck * comb(deg, k), zero)
        res = poly_add(res, term, zero)
    return res


def check_ast_zero_float():
    """Verify AST (0, 0, 0): zero float literals, float() calls, or float-module imports."""
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    forbidden = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden:
                bad_imports += 1
    assert (float_lits, float_calls, bad_imports) == (0, 0, 0), (float_lits, float_calls, bad_imports)
    return (float_lits, float_calls, bad_imports)


def verify_theorem_1_acute_sum():
    """Verify the exact convex-combination identity c*(I) + (1-c)*(II) = c with exact cancellation."""
    samples = [
        (Fraction(1, 2), Fraction(-1, 7), Fraction(2, 9), Fraction(1, 11), Fraction(1, 13)),
        (Fraction(7, 10), Fraction(-3, 8), Fraction(-1, 5), Fraction(0), Fraction(1, 4)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(-1, 2), Fraction(-1, 2), Fraction(0), Fraction(0)),
    ]
    for c, u, v, ip12, in12 in samples:
        lhs = c * (c + (1 - c) * (u + v)) + (1 - c) * (c - c * (u + v))
        assert lhs == c
        rhs1 = c + (1 - c) * (u + v) - (1 - c) * (ip12 + in12)
        rhs2 = c - c * (u + v) - (ip12 + in12)
        comb_rhs = c * rhs1 + (1 - c) * rhs2
        assert comb_rhs == c - (1 - c * c) * (ip12 + in12)
        assert comb_rhs <= c


def verify_theorem_2_c4_mixed_family():
    """Verify exact C_4 non-pure 1-parameter antipodal family X(alpha), Y(alpha)."""
    inv_s2 = Q2(0, Fraction(1, 2))
    P0 = [[Q2(Fraction(1, 2)), Q2(Fraction(-1, 2))],
          [Q2(Fraction(-1, 2)), Q2(Fraction(1, 2))]]
    N0 = [[Q2(0), inv_s2],
          [inv_s2, Q2(0)]]
    for ca, sa in [(Fraction(3, 5), Fraction(4, 5)), (Fraction(5, 13), Fraction(12, 13)),
                   (Fraction(8, 17), Fraction(15, 17))]:
        X = [[Q2(0) for _ in range(4)] for _ in range(4)]
        Y = [[Q2(0) for _ in range(4)] for _ in range(4)]
        for i in range(2):
            for j in range(2):
                X[i][j] = P0[i][j] * ca
                X[i + 2][j + 2] = N0[i][j] * sa
                Y[i][j] = N0[i][j] * ca
                Y[i + 2][j + 2] = P0[i][j] * sa
        nx2 = sum((X[i][j] * X[i][j] for i in range(4) for j in range(4)), Q2(0))
        ny2 = sum((Y[i][j] * Y[i][j] for i in range(4) for j in range(4)), Q2(0))
        ip = sum((X[i][j] * Y[i][j] for i in range(4) for j in range(4)), Q2(0))
        assert nx2 == Q2(1)
        assert ny2 == Q2(1)
        assert ip == -inv_s2
        assert X[0][1].sign() < 0
        det_br = X[2][2] * X[3][3] - X[2][3] * X[3][2]
        assert det_br.sign() < 0


def verify_theorem_3_magic_function():
    """Verify exact degree-7 Q(sqrt(5)) cosine magic function H(t) and Bernstein positivity."""
    z = Q5(0)
    one = Q5(1)
    c5sq = Q5(Fraction(3, 10), Fraction(1, 10))  # (3 + sqrt(5))/10

    T = [[one], [z, one]]
    for _ in range(2, 8):
        T.append(poly_sub(poly_mul([z, Q5(2)], T[-1], z), T[-2], z))

    b1 = Q5(Fraction(6, 25), Fraction(2, 25))       # (6 + 2*sqrt(5))/25
    b2 = Q5(Fraction(1, 100), 0)                    # 1/100
    b3 = Q5(Fraction(17, 200), 0)                   # 17/200
    b6 = Q5(Fraction(-1, 25), Fraction(1, 50))      # (sqrt(5) - 2)/50
    b7 = Q5(Fraction(1, 200), 0)                    # 1/200

    for name, val in [("b1", b1), ("b2", b2), ("b3", b3), ("b6", b6), ("b7", b7)]:
        assert val.is_pos(), f"{name} not positive: {val}"

    H = [z]
    for bm, Tm in [(b1, T[1]), (b2, T[2]), (b3, T[3]), (b6, T[6]), (b7, T[7])]:
        H = poly_sub(H, poly_scale(Tm, bm, z), z)

    P_pos = poly_add(H, [z, z, c5sq], z)
    P_neg = poly_sub(H, [z, z, one - c5sq], z)

    u1 = Q5(Fraction(-1, 4), Fraction(1, 4))    # (sqrt(5) - 1)/4 = cos(2*pi/5)
    u2 = Q5(Fraction(-1, 4), Fraction(-1, 4))   # -(sqrt(5) + 1)/4 = cos(4*pi/5)

    bp_explicit = [
        Q5(Fraction(1, 50), Fraction(3, 50)),       # (1 + 3*sqrt(5))/50
        Q5(Fraction(3, 50), Fraction(1, 50)),       # (3 + sqrt(5))/50
        Q5(Fraction(19, 75), Fraction(-1, 15)),     # (19 - 5*sqrt(5))/75
        Q5(Fraction(8, 25), 0),                     # 8/25
        Q5(Fraction(3, 10), Fraction(21, 50)),      # (15 + 21*sqrt(5))/50
    ]
    for k, ck in enumerate(bp_explicit):
        assert ck.is_pos(), f"bp[{k}] not positive: {ck}"

    Q_pos = monomial_from_bernstein(bp_explicit, z)
    fac_pos = poly_mul([one, -one], poly_mul([-u1, one], [-u1, one], z), z)
    assert poly_mul(fac_pos, Q_pos, z) == P_pos, "P_pos factorization mismatch"

    bn_explicit = [
        Q5(Fraction(-19, 50), Fraction(9, 50)),     # (9*sqrt(5) - 19)/50
        Q5(Fraction(-11, 125), Fraction(9, 125)),   # (9*sqrt(5) - 11)/125
        Q5(Fraction(1, 25), Fraction(3, 125)),      # (5 + 3*sqrt(5))/125
        Q5(Fraction(-14, 125), Fraction(2, 25)),    # (10*sqrt(5) - 14)/125
        Q5(Fraction(-93, 250), Fraction(47, 250)),  # (47*sqrt(5) - 93)/250
        Q5(Fraction(1, 25), Fraction(1, 5)),        # (1 + 5*sqrt(5))/25
    ]
    for k, ck in enumerate(bn_explicit):
        assert ck.is_pos(), f"bn[{k}] not positive: {ck}"

    Q_neg_t = monomial_from_bernstein(bn_explicit, z)
    Q_neg = [c if (i % 2 == 0) else -c for i, c in enumerate(Q_neg_t)]
    fac_neg = poly_mul([-u2, one], [-u2, one], z)
    assert poly_mul(fac_neg, Q_neg, z) == P_neg, "P_neg factorization mismatch"

    # Exact C_5 attainment and vanishing of H on C_5 measure
    den_c5 = Q5(5) * (one ** 2) + Q5(10) * (u1 ** 2) + Q5(10) * (u2 ** 2)
    num_c5 = Q5(10) * (u2 ** 2)
    assert den_c5 == Q5(Fraction(25, 2))
    assert num_c5 == Q5(Fraction(15, 4), Fraction(5, 4))
    assert num_c5 / den_c5 == c5sq
    assert Q5(5) * poly_eval(H, one, z) + Q5(10) * poly_eval(H, u1, z) + Q5(10) * poly_eval(H, u2, z) == z
    c5 = Q5(Fraction(1, 2), Fraction(1, 10))
    assert c5 * c5 == c5sq


def verify_theorem_4_p3_spectral():
    """Verify every exact polynomial factorization and endpoint check in Theorem 4 (p <= 3, all q)."""
    z = Q5(0)
    one = Q5(1)
    phi = Q5(Fraction(1, 2), Fraction(1, 2))
    kappa = Q5(Fraction(13, 22), Fraction(5, 22))
    c5sq = Q5(Fraction(3, 10), Fraction(1, 10))

    assert kappa == c5sq / (one - c5sq)

    # Case 1: v = (b, a), x = a + b in (1, 2], y = b - a >= 0
    p_sw0 = poly_sub([Q5(-4), z, z, one], [Q5(-1), Q5(3), Q5(-3), one], z)
    assert p_sw0 == [Q5(-3), Q5(-3), Q5(3)]
    inv_phi = Q5(Fraction(-1, 2), Fraction(1, 2))
    assert poly_mul([-phi, one], [inv_phi, one], z) == [Q5(-1), Q5(-1), one]

    s1 = [-one, one]
    s1_sq = poly_mul(s1, s1, z)
    term_kap = poly_scale(poly_add([one], poly_scale(s1_sq, Q5(Fraction(1, 2)), z), z), kappa, z)
    term_inner = poly_sub(term_kap, [z, z, Q5(Fraction(1, 2))], z)
    F1A_bdry = poly_sub(
        poly_mul([z, one], term_inner, z),
        [Q5(Fraction(1, 2)), Q5(Fraction(1, 2)), Q5(Fraction(-1, 2))],
        z,
    )

    q1A = [
        Q5(Fraction(1, 4), Fraction(-1, 4)),
        Q5(Fraction(-1, 11), Fraction(3, 11)),
        Q5(Fraction(9, 44), Fraction(-5, 44)),
    ]
    assert poly_mul([phi, -one], q1A, z) == F1A_bdry
    assert q1A[2].sign() < 0
    assert poly_eval(q1A, one, z) == Q5(Fraction(4, 11), Fraction(-1, 11))
    assert poly_eval(q1A, one, z).is_pos()
    assert poly_eval(q1A, phi, z) == Q5(Fraction(10, 11), Fraction(-5, 22))
    assert poly_eval(q1A, phi, z).is_pos()

    c2_coeff_x = kappa * Q5(Fraction(3, 2)) - Q5(Fraction(3, 2))
    assert c2_coeff_x == Q5(Fraction(-27, 44), Fraction(15, 44))
    assert c2_coeff_x.is_pos()

    s1_cu = poly_mul(s1_sq, s1, z)
    bracket_B0 = poly_add(
        poly_add(poly_scale(s1, Q5(3), z), s1_cu, z),
        [Q5(-2), z, z, Q5(Fraction(1, 2))],
        z,
    )
    F1B_0 = poly_sub(
        poly_scale(bracket_B0, kappa, z),
        poly_mul(poly_scale(s1, Q5(Fraction(3, 2)), z), [z, z, one], z),
        z,
    )
    lead_B0 = Q5(Fraction(-27, 44), Fraction(15, 44))
    assert lead_B0.is_pos()
    r_double = Q5(3, 1)
    rhs_B0 = poly_scale(
        poly_mul([-phi, one], poly_mul([-r_double, one], [-r_double, one], z), z),
        lead_B0,
        z,
    )
    assert F1B_0 == rhs_B0

    # Case 2: v = (b, b, a), 0 <= a <= b <= 1, 2b + a > 1
    s_b1 = [one, one]
    s_b1_cu = poly_mul(poly_mul(s_b1, s_b1, z), s_b1, z)
    C_b1_m1 = [one, z, z, one]
    Qv_b1 = [Q5(2), z, one]
    F2B_b1 = poly_sub(
        poly_scale(
            poly_add(poly_add(poly_scale(s_b1, Q5(3), z), s_b1_cu, z), poly_scale(C_b1_m1, Q5(2), z), z),
            kappa,
            z,
        ),
        poly_mul(poly_scale(s_b1, Q5(3), z), Qv_b1, z),
        z,
    )
    rhs_b1 = poly_scale([Q5(2), Q5(2), one, one], Q5(Fraction(-27, 22), Fraction(15, 22)), z)
    assert F2B_b1 == rhs_b1
    assert Q5(Fraction(-27, 22), Fraction(15, 22)).is_pos()

    p3bm1 = [-one, Q5(3)]
    lhs_ab = poly_sub([Q5(-4), z, z, Q5(12)], poly_mul(poly_mul(p3bm1, p3bm1, z), p3bm1, z), z)
    rhs_ab = poly_scale(poly_mul(poly_mul([one, -one], [one, -one], z), [one, Q5(5)], z), Q5(-3), z)
    assert lhs_ab == rhs_ab

    b_hi = [Q5(Fraction(1, 4), Fraction(1, 4)), Q5(Fraction(3, 4), Fraction(-1, 4))]
    s_hi = poly_add(poly_scale(b_hi, Q5(2), z), [-one, one], z)
    b_hi_cu = poly_mul(poly_mul(b_hi, b_hi, z), b_hi, z)
    C_hi_m1 = poly_add(poly_scale(b_hi_cu, Q5(2), z), [-one, z, z, one], z)
    s_hi_cu = poly_mul(poly_mul(s_hi, s_hi, z), s_hi, z)
    sw_hi = poly_sub(poly_scale(C_hi_m1, Q5(4), z), s_hi_cu, z)
    rhs_sw_hi = poly_scale(poly_mul([z, one], poly_mul([one, -one], [one, -one], z), z), Q5(-12, 6), z)
    assert sw_hi == rhs_sw_hi
    assert Q5(-12, 6).is_pos()

    s_hi_sq = poly_mul(s_hi, s_hi, z)
    Qv_hi = poly_add(poly_scale(poly_mul(b_hi, b_hi, z), Q5(2), z), [z, z, one], z)
    F2A_hi = poly_sub(
        poly_scale(poly_add([one], poly_scale(s_hi_sq, Q5(Fraction(1, 2)), z), z), kappa, z),
        Qv_hi,
        z,
    )
    lin_hi = [Q5(Fraction(8, 11), Fraction(-2, 11)), Q5(Fraction(-43, 22), Fraction(19, 22))]
    assert F2A_hi == poly_mul([z, one], lin_hi, z)
    assert poly_eval(lin_hi, z, z).is_pos()
    assert poly_eval(lin_hi, one, z) == Q5(Fraction(-27, 22), Fraction(15, 22))
    assert poly_eval(lin_hi, one, z).is_pos()

    assert (kappa - one).is_pos()
    coeff_bmin = kappa / (Q5(2) * (kappa - one))
    assert coeff_bmin == Q5(Fraction(11, 4), Fraction(5, 4))
    bmin_45 = coeff_bmin * Q5(Fraction(1, 5))
    assert bmin_45 == Q5(Fraction(11, 20), Fraction(1, 4))
    assert (bmin_45 - one).is_pos()

    bmin_poly = [coeff_bmin, -coeff_bmin]
    s_min = poly_add(poly_scale(bmin_poly, Q5(2), z), [-one, one], z)
    Qv_min = poly_add(poly_scale(poly_mul(bmin_poly, bmin_poly, z), Q5(2), z), [z, z, one], z)
    F2A_min = poly_sub(
        poly_scale(poly_add([one], poly_scale(poly_mul(s_min, s_min, z), Q5(Fraction(1, 2)), z), z), kappa, z),
        Qv_min,
        z,
    )
    expected_F2A_min = [
        Q5(Fraction(-95, 44), Fraction(-45, 44)),
        Q5(Fraction(11, 2), Fraction(5, 2)),
        Q5(Fraction(-15, 4), Fraction(-5, 4)),
    ]
    assert F2A_min == expected_F2A_min
    assert F2A_min[2].sign() < 0
    val_45 = poly_eval(F2A_min, Q5(Fraction(4, 5)), z)
    val_1 = poly_eval(F2A_min, one, z)
    assert val_45 == Q5(Fraction(-7, 44), Fraction(39, 220))
    assert val_45.is_pos()
    assert val_1 == Q5(Fraction(-9, 22), Fraction(5, 22))
    assert val_1.is_pos()

    for u2_val, u3_val in [(Fraction(1, 2), Fraction(3, 4)), (Fraction(2, 3), Fraction(4, 5)),
                           (Fraction(1, 5), Fraction(9, 10))]:
        lhs = 2 + (u2_val + u3_val - 1) ** 3 - (1 + u2_val ** 3 + u3_val ** 3)
        rhs = 3 * (1 - u2_val) * (1 - u3_val) * (u2_val + u3_val)
        assert lhs == rhs


def verify_theorem_5_wagner_and_horn():
    """Verify exact weighted Wagner graph M_8(a) strict jump and exact Horn Moreau certificate."""
    s2 = Q2(0, 1)
    a_rat = Fraction(13, 20)
    assert a_rat * a_rat < 2
    eigs = [
        Q2(2 + a_rat, 0),
        Q2(-a_rat, 1), Q2(-a_rat, 1),
        Q2(a_rat, 0), Q2(a_rat, 0),
        Q2(-a_rat, -1), Q2(-a_rat, -1),
        Q2(-2 + a_rat, 0),
    ]
    assert sum(eigs, Q2(0)) == Q2(0)
    s2_sum = sum((e * e for e in eigs), Q2(0))
    assert s2_sum == Q2(8 * (2 + a_rat * a_rat), 0)
    for e in eigs[:5]:
        assert e.is_pos()
    for e in eigs[5:]:
        assert (-e).is_pos()
    s_neg = sum((e * e for e in eigs[5:]), Q2(0))
    assert s_neg == Q2(8 + 3 * a_rat * a_rat - 4 * a_rat, 4 * a_rat)
    ratio_m8_rat = s_neg / s2_sum
    # Exact numerator/denominator: s_neg = (2667/400) + (13/5)*sqrt(2), s2_sum = 969/50
    assert s_neg == Q2(Fraction(2667, 400), Fraction(13, 5))
    assert s2_sum == Q2(Fraction(969, 50), 0)
    assert ratio_m8_rat == Q2(Fraction(889, 2584), Fraction(130, 969))
    diff_pet = ratio_m8_rat - Q2(Fraction(8, 15))
    assert diff_pet == Q2(Fraction(-7337, 38760), Fraction(5200, 38760))
    assert 2 * 5200 * 5200 == 54080000
    assert 7337 * 7337 == 53831569
    assert 54080000 > 53831569
    assert diff_pet.is_pos()
    assert (Q5(Fraction(8, 15)) - Q5(Fraction(3, 10), Fraction(1, 10))).is_pos()

    # Exact derivative numerator of r(a) = (8 + 4(sqrt(2)-1)a + 3a^2) / (8(2 + a^2))
    # N'(a)D(a) - N(a)D'(a) = -4*((sqrt(2)-1)*a^2 + a - 2*(sqrt(2)-1))
    z2 = Q2(0)
    N_wag = [Q2(8), Q2(-4, 4), Q2(3)]
    D_wag = [Q2(2), z2, Q2(1)]
    Np_wag = [Q2(-4, 4), Q2(6)]
    Dp_wag = [z2, Q2(2)]
    num_deriv = poly_sub(poly_mul(Np_wag, D_wag, z2), poly_mul(N_wag, Dp_wag, z2), z2)
    expected_deriv = [Q2(-8, 8), Q2(-4), Q2(4, -4)]
    assert num_deriv == expected_deriv

    t_rat = Q2(16) * ratio_m8_rat - Q2(7)
    assert t_rat.is_pos()
    D_wagner = Q2(1) + Q2(8) * (s2 - Q2(1)) ** 2
    assert D_wagner == Q2(25, -16)
    assert D_wagner.is_pos()
    assert (D_wagner - t_rat * t_rat).is_pos()

    # Parameter sharpness witness for Remark 6.3 (p = 4 spectral relaxation)
    spec_p4 = [Fraction(1), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5), Fraction(-4, 5), Fraction(-4, 5)]
    assert sum(spec_p4) == 0
    assert sum(v ** 3 for v in spec_p4) == 0
    s_neg_p4 = sum(v * v for v in spec_p4 if v < 0)
    s_tot_p4 = sum(v * v for v in spec_p4)
    assert s_neg_p4 / s_tot_p4 == Fraction(8, 15)
    # Perturbed (p=4, q=3) witness with eps = 1/100: tr=0, tr^3 > 0, ratio > c5^2
    eps = Fraction(1, 100)
    spec_43 = [Fraction(1), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5),
               Fraction(-4, 5) + eps, Fraction(-4, 5) + eps, -2 * eps]
    assert sum(spec_43) == 0
    assert sum(v ** 3 for v in spec_43) > 0
    r_43 = sum(v * v for v in spec_43 if v < 0) / sum(v * v for v in spec_43)
    assert (Q5(r_43) - Q5(Fraction(3, 10), Fraction(1, 10))).is_pos()

    # Exact Horn matrix Moreau certificate
    H = [[Fraction(0)] * 5 for _ in range(5)]
    H_comp = [[Fraction(0)] * 5 for _ in range(5)]
    A_c5 = [[Fraction(0)] * 5 for _ in range(5)]
    A_c5_comp = [[Fraction(0)] * 5 for _ in range(5)]
    for i in range(5):
        H[i][i] = Fraction(1)
        H_comp[i][i] = Fraction(1)
        for j in range(5):
            if i == j:
                continue
            d = (j - i) % 5
            if d in (1, 4):
                H[i][j] = Fraction(-1)
                H_comp[i][j] = Fraction(1)
                A_c5[i][j] = Fraction(1)
            else:
                H[i][j] = Fraction(1)
                H_comp[i][j] = Fraction(-1)
                A_c5_comp[i][j] = Fraction(1)

    W = [[Fraction(0)] * 5 for _ in range(5)]
    for i in range(5):
        v = [Fraction(0)] * 5
        v[i] = Fraction(1)
        v[(i + 2) % 5] = Fraction(1)
        for r in range(5):
            for c in range(5):
                W[r][c] += Fraction(2, 3) * v[r] * v[c]
    for r in range(5):
        for c in range(5):
            exp = Fraction(4, 3) if r == c else Fraction(2, 3) * A_c5_comp[r][c]
            assert W[r][c] == exp
    X = [[W[r][c] - H[r][c] for c in range(5)] for r in range(5)]
    for r in range(5):
        for c in range(5):
            assert X[r][c] == Fraction(1, 3) * H_comp[r][c] + Fraction(2, 3) * A_c5[r][c]
    orth = sum((W[r][c] * X[r][c] for r in range(5) for c in range(5)), Fraction(0))
    assert orth == 0
    norm_X2 = sum((X[r][c] * X[r][c] for r in range(5) for c in range(5)), Fraction(0))
    norm_H2 = sum((H[r][c] * H[r][c] for r in range(5) for c in range(5)), Fraction(0))
    assert norm_X2 == Fraction(35, 3)
    assert norm_H2 == Fraction(25)
    assert norm_X2 / norm_H2 == Fraction(7, 15)
    ip_HX = sum((H[r][c] * X[r][c] for r in range(5) for c in range(5)), Fraction(0))
    assert ip_HX == Fraction(-35, 3)
    assert (ip_HX * ip_HX) / (norm_H2 * norm_X2) == Fraction(7, 15)


def main():
    ast_counts = check_ast_zero_float()
    verify_theorem_1_acute_sum()
    verify_theorem_2_c4_mixed_family()
    verify_theorem_3_magic_function()
    verify_theorem_4_p3_spectral()
    verify_theorem_5_wagner_and_horn()
    print(f"AST_ZERO_FLOAT_AUDIT: {ast_counts}")
    print("VERIFY_ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
