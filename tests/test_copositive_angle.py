#!/usr/bin/env python3
"""
Pytest test suite (run with `pytest -W error`) with adversarial negative controls for:
  Maximal Angles of Sums of Acute Cones, the 4x4 Copositive Cone,
  and PSD_n + N_n Through Order Six (Lluis Eriksson, 2026).
"""

import math
import subprocess
import sys
from pathlib import Path
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))
import verify_zero_float as vzf  # noqa: E402


def test_zero_float_script_and_ast():
    counts = vzf.check_ast_zero_float()
    assert counts == (0, 0, 0)
    res = subprocess.run(
        [sys.executable, str(ROOT / "verify" / "verify_zero_float.py")],
        capture_output=True, text=True, check=True,
    )
    assert "VERIFY_ZERO_FLOAT_ALL_PASS" in res.stdout


def test_hp_check_script():
    res = subprocess.run(
        [sys.executable, str(ROOT / "verify" / "hp_check.py")],
        capture_output=True, text=True, check=True,
    )
    assert "HP_ALL_PASS" in res.stdout


def test_theorem_1_random_acute_cones():
    """Random positive tests: PSD_n + N_n for n=3,4,5,6 obeys theta_max(PSD_n + N_n) <= gamma_n."""
    rng = np.random.default_rng(2026)
    bounds = {3: 1 / math.sqrt(2), 4: 1 / math.sqrt(2),
              5: (5 + math.sqrt(5)) / 10, 6: (5 + math.sqrt(5)) / 10}
    for n, cn in bounds.items():
        for _ in range(300):
            A1 = rng.normal(size=(n, n)); P1 = A1 @ A1.T
            A2 = rng.normal(size=(n, n)); P2 = A2 @ A2.T
            N1 = np.abs(rng.normal(size=(n, n))); N1 = N1 + N1.T
            N2 = np.abs(rng.normal(size=(n, n))); N2 = N2 + N2.T
            X = P1 + N1
            Y = P2 + N2
            cos_xy = float(np.sum(X * Y) / (np.linalg.norm(X) * np.linalg.norm(Y)))
            assert -cos_xy <= cn + 1e-12


def test_negative_control_non_acute_cone_breaks_theorem_1():
    """Adversarial negative control: dropping acuteness or using 3 cones violates Theorem 1."""
    # Example 1a: K1 = cone{(1,0), (-cos 20, sin 20)}, K2 = R_+(0,-1).
    # theta_max(K1, K2) = 110 deg (c = sin 20 > 0), yet K1 + K2 = R^2 (theta_max = 180 deg).
    u1 = np.array([1.0, 0.0])
    u2 = np.array([-math.cos(math.radians(20)), math.sin(math.radians(20))])
    n0 = np.array([0.0, -1.0])
    c_inter = max(-float(np.dot(u1, n0)), -float(np.dot(u2, n0)))
    assert abs(c_inter - math.sin(math.radians(20))) < 1e-12
    # Express (-1, 0) as positive combination of u2 and n0: (-cos 20, sin 20) + sin(20)*(0,-1) = (-cos 20, 0)
    neg_u1 = (u2 + math.sin(math.radians(20)) * n0) / math.cos(math.radians(20))
    assert np.allclose(neg_u1, -u1, atol=1e-12)
    assert -float(np.dot(u1, neg_u1)) == 1.0  # 180 deg > 110 deg!

    # Example 1b (pointed K1 + K2): K1 = cone{(1,0), (-cos 30, sin 30)}, K2 = R_+(0,1).
    # theta_max(K1, K2) = 90 deg (c = 0), K1 + K2 = K1 is pointed with theta_max = 150 deg.
    v1 = np.array([1.0, 0.0])
    v2 = np.array([-math.cos(math.radians(30)), math.sin(math.radians(30))])
    m0 = np.array([0.0, 1.0])
    assert abs(max(-float(np.dot(v1, m0)), -float(np.dot(v2, m0))) - 0.0) < 1e-12
    assert abs(math.degrees(math.acos(float(np.dot(v1, v2)))) - 150.0) < 1e-10

    # Example 3 (three acute cones in R^2 at 120 deg): pairwise 120 deg, sum = R^2 (180 deg).
    rays = [np.array([math.cos(2 * math.pi * k / 3), math.sin(2 * math.pi * k / 3)]) for k in range(3)]
    assert np.allclose(rays[0] + rays[1] + rays[2], np.zeros(2), atol=1e-12)
    for i in range(3):
        for j in range(i + 1, 3):
            assert abs(float(np.dot(rays[i], rays[j])) + 0.5) < 1e-12


def test_c5_kronecker_blowup_equality():
    """Verify Kronecker blow-ups A(C_5) otimes J_k attain equality in Theorem 4.1 with q = 2."""
    A5 = np.zeros((5, 5))
    for i in range(5):
        A5[i, (i + 1) % 5] = A5[(i + 1) % 5, i] = 1.0
    c5sq = (3 + math.sqrt(5)) / 10
    for k in (1, 2, 3):
        Ak = np.kron(A5, np.ones((k, k)))
        vals = np.linalg.eigvalsh(Ak)
        neg = vals[vals < -1e-10]
        assert len(neg) == 2
        ratio = float(np.sum(neg ** 2) / np.sum(vals ** 2))
        assert abs(ratio - c5sq) < 1e-12


def test_negative_control_c_negative_breaks_theorem_1():
    """Adversarial negative control: acute K1, K2 with c < 0 (mutually acute) can have theta_max(K1+K2) > theta_max(K1, K2)."""
    # K1 = R_+^2 (internal angle 90 deg), K2 = R_+ * (1, 1) (angle to K1 is at most 45 deg, so c = -1/sqrt(2) < 0)
    # K1 + K2 = K1 has maximal angle 90 deg > 45 deg!
    p1, p2 = np.array([1.0, 0.0]), np.array([0.0, 1.0])
    n0 = np.array([1.0, 1.0]) / math.sqrt(2)
    theta_inter = max(math.acos(np.dot(p1, n0)), math.acos(np.dot(p2, n0)))
    theta_sum = math.acos(np.dot(p1, p2))
    assert theta_sum > theta_inter + 0.7


def test_c4_mixed_antipodal_and_non_pureness():
    """Verify the 1-parameter family of non-pure antipodal pairs in C_4."""
    P0 = np.array([[0.5, -0.5], [-0.5, 0.5]])
    N0 = np.array([[0.0, 1 / math.sqrt(2)], [1 / math.sqrt(2), 0.0]])
    for alpha in [0.2, math.pi / 6, math.pi / 4, 1.1, 1.4]:
        ca, sa = math.cos(alpha), math.sin(alpha)
        X = np.block([[ca * P0, np.zeros((2, 2))], [np.zeros((2, 2)), sa * N0]])
        Y = np.block([[ca * N0, np.zeros((2, 2))], [np.zeros((2, 2)), sa * P0]])
        assert abs(np.linalg.norm(X) - 1.0) < 1e-14
        assert abs(np.linalg.norm(Y) - 1.0) < 1e-14
        assert abs(np.sum(X * Y) + 1 / math.sqrt(2)) < 1e-14
        # Strictly outside PSD_4 union N_4:
        assert np.min(np.linalg.eigvalsh(X)) < -1e-6
        assert np.min(X) < -1e-6
        assert np.min(np.linalg.eigvalsh(Y)) < -1e-6
        assert np.min(Y) < -1e-6


def test_theorem_3_random_rank2_all_dimensions():
    """Random rank-2 PSD matrices in dimensions n=5, 6, 8, 15, 30 obey ||P_-||/||P|| <= (5+sqrt(5))/10."""
    rng = np.random.default_rng(314)
    c5 = (5 + math.sqrt(5)) / 10
    for n in [5, 6, 8, 15, 30]:
        for _ in range(200):
            X = rng.normal(size=(n, 2))
            P = X @ X.T
            ratio = np.linalg.norm(np.minimum(P, 0.0)) / np.linalg.norm(P)
            assert ratio <= c5 + 1e-12


def test_negative_control_rank3_breaks_c5_at_n8():
    """Adversarial negative control: rank-3 PSD (Wagner M_8) strictly exceeds the rank-2 bound c_5."""
    s2 = math.sqrt(2)
    a_star = (-1 + math.sqrt(25 - 16 * s2)) / (2 * (s2 - 1))
    M8 = np.zeros((8, 8))
    for i in range(8):
        M8[i, (i + 1) % 8] = 1.0
        M8[(i + 1) % 8, i] = 1.0
        M8[i, (i + 4) % 8] = a_star
    eigs, U = np.linalg.eigh(M8)
    P8 = (U * np.maximum(-eigs, 0.0)) @ U.T
    rk = int(np.sum(eigs < -1e-9))
    assert rk == 3
    ratio = np.linalg.norm(np.minimum(P8, 0.0)) / np.linalg.norm(P8)
    c5 = (5 + math.sqrt(5)) / 10
    petersen = math.sqrt(8 / 15)
    assert ratio > petersen > c5
    assert abs(ratio - math.sqrt((7 + math.sqrt(25 - 16 * s2)) / 16)) < 1e-13


def test_negative_control_magic_function_b7_zero_fails():
    """Adversarial negative control: dropping the degree-7 term (b7=0) violates H(t) >= F(t)."""
    s5 = math.sqrt(5)
    c5sq = (3 + s5) / 10
    b1 = (6 + 2 * s5) / 25
    b2 = 1 / 50
    b3 = 2 / 25
    b6 = (s5 - 2) / 50
    t = math.pi  # u = -1
    H0 = -(b1 * math.cos(t) + b2 * math.cos(2 * t) + b3 * math.cos(3 * t) + b6 * math.cos(6 * t))
    F0 = 1.0 - c5sq
    assert H0 < F0 - 0.002  # strict violation when b7 = 0!


def test_negative_control_c5_magic_tightness():
    """Adversarial negative control: tightening c5sq by 1e-4 breaks the rank-2 bound on C_5."""
    A_c5 = np.zeros((5, 5))
    for i in range(5):
        A_c5[i, (i + 1) % 5] = 1.0
        A_c5[(i + 1) % 5, i] = 1.0
    eigs = np.linalg.eigvalsh(A_c5)
    ratio_sq = float(np.sum(eigs[eigs < 0] ** 2) / np.sum(eigs ** 2))
    c5sq = (3 + math.sqrt(5)) / 10
    assert abs(ratio_sq - c5sq) < 1e-14
    assert ratio_sq > c5sq - 1e-4


def test_theorem_5_horn_and_hildebrand_moreau():
    """Verify Horn matrix and Hildebrand S(t) exact Moreau projections and orthogonality."""
    H = np.ones((5, 5))
    for i in range(5):
        H[i, (i + 1) % 5] = -1.0
        H[(i + 1) % 5, i] = -1.0
    W = np.zeros((5, 5))
    for i in range(5):
        v = np.zeros(5); v[i] = 1.0; v[(i + 2) % 5] = 1.0
        W += (2.0 / 3.0) * np.outer(v, v)
    X = W - H
    assert abs(np.sum(W * X)) < 1e-14
    assert abs(np.linalg.norm(X) ** 2 / np.linalg.norm(H) ** 2 - 7.0 / 15.0) < 1e-14
    # Verify W is CP (nonnegative factorization verified above) and X is COP_5 on random x >= 0
    rng = np.random.default_rng(99)
    xs = np.abs(rng.normal(size=(2000, 5)))
    qvals = np.einsum("ij,jk,ik->i", xs, X, xs)
    assert np.min(qvals) >= -1e-14
