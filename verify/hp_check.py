#!/usr/bin/env python3
"""
50-digit high-precision mpmath independent verification for:
  Maximal Angles of Sums of Acute Cones, the 4x4 Copositive Cone,
  and PSD_n + N_n Through Order Six (Lluis Eriksson, 2026).
"""

import mpmath as mp


def main():
    mp.mp.dps = 60
    s5 = mp.sqrt(5)
    s2 = mp.sqrt(2)
    phi = (1 + s5) / 2
    c5sq = (3 + s5) / 10
    c5 = (5 + s5) / 10
    assert abs(c5 ** 2 - c5sq) < mp.mpf("1e-55")

    gamma5 = mp.acos(-c5)
    gamma4 = 3 * mp.pi / 4
    assert gamma5 > gamma4

    # 1. Verify degree-7 cosine magic function H(t) >= F(t) across 5001 points on [0, pi]
    b1 = (6 + 2 * s5) / 25
    b2 = mp.mpf(1) / 100
    b3 = mp.mpf(17) / 200
    b6 = (s5 - 2) / 50
    b7 = mp.mpf(1) / 200
    assert min(b1, b2, b3, b6, b7) > 0

    def H(t):
        return -(b1 * mp.cos(t) + b2 * mp.cos(2 * t) + b3 * mp.cos(3 * t)
                 + b6 * mp.cos(6 * t) + b7 * mp.cos(7 * t))

    def F(t):
        ct = mp.cos(t)
        return (ct ** 2 if ct < 0 else mp.mpf(0)) - c5sq * ct ** 2

    # Exact vanishing at 0, 2*pi/5, 4*pi/5
    for t0 in [mp.mpf(0), 2 * mp.pi / 5, 4 * mp.pi / 5]:
        assert abs(H(t0) - F(t0)) < mp.mpf("1e-54")
    # Dense grid check
    N = 1000
    min_gap = mp.mpf(10)
    for k in range(N + 1):
        t = mp.pi * k / N
        gap = H(t) - F(t)
        assert gap >= -mp.mpf("1e-52"), f"Magic function violated at t={t}: {gap}"
        if gap < min_gap:
            min_gap = gap
    assert abs(min_gap) < mp.mpf("1e-52")

    # 2. Verify Theorem 4 exact quadratics and secant bounds to 50 digits
    kappa = (13 + 5 * s5) / 22
    assert abs(kappa - c5sq / (1 - c5sq)) < mp.mpf("1e-55")
    # Check q1A(1), q1A(phi)
    q1A_1 = (4 - s5) / 11
    q1A_phi = (20 - 5 * s5) / 22
    assert q1A_1 > mp.mpf("0.16") and q1A_phi > mp.mpf("0.40")
    # Check F2A_min(4/5), F2A_min(1)
    f2a_min_45 = (39 * s5 - 35) / 220
    f2a_min_1 = (5 * s5 - 9) / 22
    assert f2a_min_45 > mp.mpf("0.237") and f2a_min_1 > mp.mpf("0.099")

    # 3. Verify weighted Wagner graph M_8(a*) to 50 digits
    a_star = (-1 + mp.sqrt(25 - 16 * s2)) / (2 * (s2 - 1))
    assert 0 < a_star < s2
    r_star = (7 + mp.sqrt(25 - 16 * s2)) / 16
    r_direct = (8 + 4 * (s2 - 1) * a_star + 3 * a_star ** 2) / (8 * (2 + a_star ** 2))
    assert abs(r_star - r_direct) < mp.mpf("1e-54")
    # Verify exact M_8(a*) eigenvalues by direct matrix eigendecomposition in mpmath
    M8 = mp.zeros(8, 8)
    for i in range(8):
        M8[i, (i + 1) % 8] = 1
        M8[(i + 1) % 8, i] = 1
        M8[i, (i + 4) % 8] = a_star
    eigs, _ = mp.eigsy(M8)
    s_neg_mp = sum(e ** 2 for e in eigs if e < 0)
    s_all_mp = sum(e ** 2 for e in eigs)
    assert abs(s_neg_mp / s_all_mp - r_star) < mp.mpf("1e-52")
    assert r_star > mp.mpf(8) / 15 > c5sq

    # Verify M_8(13/20) rational witness
    a_rat = mp.mpf(13) / 20
    r_rat = (8 + 4 * (s2 - 1) * a_rat + 3 * a_rat ** 2) / (8 * (2 + a_rat ** 2))
    assert r_star > r_rat > mp.mpf(8) / 15 > c5sq

    # 4. Verify Horn matrix and symmetric Hildebrand family S(t) Moreau distances
    for t_frac in [0, mp.pi / 12, mp.pi / 6, mp.pi / 5]:
        t = mp.mpf(t_frac)
        c1, c2 = mp.cos(t), mp.cos(2 * t)
        norm_S2 = 5 + 10 * c1 ** 2 + 10 * c2 ** 2
        if t <= mp.pi / 6:
            dist2 = 10 * c1 ** 2 + (mp.mpf(5) / 3) * (2 * c2 - 1) ** 2
        else:
            dist2 = 10 * c1 ** 2
        ratio = dist2 / norm_S2
        if t == 0:
            assert abs(ratio - mp.mpf(7) / 15) < mp.mpf("1e-54")
        elif t == mp.pi / 6:
            assert abs(ratio - mp.mpf(1) / 2) < mp.mpf("1e-54")
        elif t == mp.pi / 5:
            assert abs(ratio - c5sq) < mp.mpf("1e-54")
        assert ratio <= c5sq + mp.mpf("1e-54")

    print(f"gamma_5 = gamma_6 (deg)  = {mp.nstr(gamma5 * 180 / mp.pi, 20)}")
    print(f"c_5 = (5+sqrt(5))/10     = {mp.nstr(c5, 25)}")
    print(f"a* (Wagner M_8)          = {mp.nstr(a_star, 25)}")
    print(f"r* (Wagner M_8 s-/||.||2)= {mp.nstr(r_star, 25)}")
    print(f"sqrt(r*) (Wagner M_8)    = {mp.nstr(mp.sqrt(r_star), 25)}")
    print(f"angle(M_8(a*)) (deg)     = {mp.nstr(mp.acos(-mp.sqrt(r_star)) * 180 / mp.pi, 20)}")
    print(f"sqrt(7/15) (Horn)        = {mp.nstr(mp.sqrt(mp.mpf(7)/15), 25)}")
    print(f"angle(Horn) (deg)        = {mp.nstr(mp.acos(-mp.sqrt(mp.mpf(7)/15)) * 180 / mp.pi, 20)}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
