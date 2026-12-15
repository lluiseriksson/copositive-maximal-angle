# Maximal Angles of Sums of Acute Cones, the 4x4 Copositive Cone, and P_n + N_n Through Order Six

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript and full five-layer independent verification suite accompanying the paper *"Maximal Angles of Sums of Acute Cones, the $4 \times 4$ Copositive Cone, and $\mathcal{P}_n + \mathcal{N}_n$ Through Order Six"*.

## Main Results

1. **Acute-Cone Sum Angle Identity (Theorem 2.1):** For any two nonzero acute convex cones $K_1, K_2$ in a real Hilbert space with $\theta_{\max}(K_1, K_2) \ge \pi/2$, we prove $\theta_{\max}(K_1 + K_2) = \theta_{\max}(K_1, K_2)$ and classify all antipodal pairs.
2. **All-Dimension Resolution for $\mathcal{P}_n + \mathcal{N}_n$, Block-Decoupling, and $\mathcal{C}_4$ (Theorem 3.1, Proposition 3.2, Theorem 3.3, Corollary 3.4):**
   - $\theta_{\max}(\mathcal{P}_n + \mathcal{N}_n) = \gamma_n := \theta_{\max}(\mathcal{P}_n, \mathcal{N}_n)$ for all $n \ge 2$, resolving the open question of Goldberg and Shaked-Monderer (2014) and Berman, Dur, and Shaked-Monderer (2015) for $\mathcal{P}_n + \mathcal{N}_n$.
   - Every extremizer of $\gamma_n$ has automatic doubly nonnegative projection.
   - Universal vertex-disjoint block-decoupling of all non-pure antipodal pairs in $\mathcal{P}_n + \mathcal{N}_n$: gives a five-line proof of $\theta_{\max}(\mathcal{C}_3) = 3\pi/4$ (Gourion 2025) and proves $\theta_{\max}(\mathcal{C}_4) = 3\pi/4$ with a complete classification of antipodal pairs uncovering a one-parameter non-pure $2 \oplus 2$ family.
3. **All-Dimension Rank-2 Bound (Theorem 4.1):** For all $n \ge 2$ and every $P \in \mathcal{P}_n \setminus \{0\}$ with $\mathrm{rank}(P) \le 2$, $\|P_-\|_F / \|P\|_F \le (5 + \sqrt{5})/10$, proved via an explicit degree-7 cosine majorant over $\mathbb{Q}(\sqrt{5})$ with strictly positive Bernstein expansions.
4. **All-Dimension $p \le 3$ Spectral Bound (Theorem 5.1):** For all $n \ge 2$ and every trace-zero $N \in \mathcal{N}_n \setminus \{0\}$ with at most three positive eigenvalues, $s^-(N)/\|N\|_F^2 \le (3 + \sqrt{5})/10$.
5. **Exact Order-Six Angle, Strict Break at $n = 8$, and $\mathcal{C}_5$ Moreau Geometry (Theorem 6.1, Propositions 6.2 and 6.3):**
   - $\theta_{\max}(\mathcal{P}_5 + \mathcal{N}_5) = \gamma_5 = \theta_{\max}(\mathcal{P}_6 + \mathcal{N}_6) = \gamma_6 = \arccos(-(5+\sqrt{5})/10)$, with all antipodal pairs pure.
   - Strict break at $n = 8$ via the weighted Wagner graph $M_8(a^*)$, surpassing the Petersen graph ($\sqrt{8/15}$).
   - Exact maximal angle in $\mathcal{C}_5$ from the Horn matrix ($\arccos(-\sqrt{7/15})$) and from the entire symmetric Hildebrand family via Moreau decomposition.

## Repository Structure

| Path | Description |
| --- | --- |
| `paper/main.tex` | Full LaTeX manuscript (0 warnings, 0 overfull/underfull boxes) |
| `paper/main.pdf` | Compiled 18-page PDF manuscript |
| `verify/verify_zero_float.py` | Pure integer / exact `Fraction` verifier in $\mathbb{Q}$, $\mathbb{Q}(\sqrt{5})$, $\mathbb{Q}(\sqrt{2})$ with AST `(0, 0, 0)` zero-float audit |
| `verify/hp_check.py` | 60-digit `mpmath` high-precision check (`HP_ALL_PASS`) |
| `tests/test_copositive_angle.py` | 11 `pytest -W error` tests including adversarial negative controls |
| `lean/CopositiveMaximalAngle.lean` | Constructive `Init`-only Lean 4.36.0 formalization of 23 theorems |
| `lean/AuditAxioms.lean` | Axiom audit verifying all 23 theorems depend only on `{propext, Quot.sound}` |

## Reproduction Commands

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
```
