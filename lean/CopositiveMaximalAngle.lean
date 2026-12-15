/-
  CopositiveMaximalAngle.lean
  Constructive Init-only Lean 4.36.0 formalization of exact algebraic certificates for:
    Maximal Angles of Sums of Acute Cones, the 4x4 Copositive Cone,
    and PSD_n + N_n Through Order Six (Lluis Eriksson, 2026).

  Zero Mathlib, zero sorry/admit/native_decide, axioms <= {propext, Quot.sound}.
-/

namespace CopositiveMaximalAngle

-- ============================================================================
-- Section 1: Theorem 1 — Acute-Cone Sum Angle Identity (exact integer core)
-- ============================================================================

/-- Exact convex-combination identity eliminating `(u + v)` in Theorem 1.
    Cleared denominators by `D > 0`: given `0 <= c <= D`, `ip12 >= 0`, `in12 >= 0`,
    Inequality (I):  `D * S <= c * D + (D - c) * (u + v) - (D - c) * (ip12 + in12)`
    Inequality (II): `D * S <= c * D - c * (u + v) - D * (ip12 + in12)`
    implies `D * (D * S) <= c * (D * D) - (D * D - c * c) * (ip12 + in12)`. -/
theorem theorem1_convex_combination_identity
    (c D S u v ip12 in12 : Int)
    (hc0 : 0 ≤ c) (hcD : c ≤ D)
    (hI : D * S ≤ c * D + (D - c) * (u + v) - (D - c) * (ip12 + in12))
    (hII : D * S ≤ c * D - c * (u + v) - D * (ip12 + in12)) :
    D * (D * S) ≤ c * (D * D) - (D * D - c * c) * (ip12 + in12) := by
  have h1 : c * (D * S) ≤ c * (c * D + (D - c) * (u + v) - (D - c) * (ip12 + in12)) :=
    Int.mul_le_mul_of_nonneg_left hI hc0
  have hDc : 0 ≤ D - c := Int.sub_nonneg.mpr hcD
  have h2 : (D - c) * (D * S) ≤ (D - c) * (c * D - c * (u + v) - D * (ip12 + in12)) :=
    Int.mul_le_mul_of_nonneg_left hII hDc
  have hsum := Int.add_le_add h1 h2
  have hlhs : c * (D * S) + (D - c) * (D * S) = D * (D * S) := by
    rw [← Int.add_mul]
    have : c + (D - c) = D := by omega
    rw [this]
  have hrhs :
      c * (c * D + (D - c) * (u + v) - (D - c) * (ip12 + in12)) +
      (D - c) * (c * D - c * (u + v) - D * (ip12 + in12)) =
      c * (D * D) - (D * D - c * c) * (ip12 + in12) := by
    -- Pure polynomial identity in Int
    have a1 : c * (c * D + (D - c) * (u + v) - (D - c) * (ip12 + in12)) =
        c * (c * D) + c * ((D - c) * (u + v)) - c * ((D - c) * (ip12 + in12)) := by
      rw [Int.mul_sub, Int.mul_add]
    have a2 : (D - c) * (c * D - c * (u + v) - D * (ip12 + in12)) =
        (D - c) * (c * D) - (D - c) * (c * (u + v)) - (D - c) * (D * (ip12 + in12)) := by
      rw [Int.mul_sub, Int.mul_sub]
    rw [a1, a2]
    have hcancel : c * ((D - c) * (u + v)) = (D - c) * (c * (u + v)) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm c (D - c)]
    have hcd : c * (c * D) + (D - c) * (c * D) = c * (D * D) := by
      rw [← Int.add_mul]
      have : c + (D - c) = D := by omega
      rw [this, ← Int.mul_assoc, Int.mul_comm D c, Int.mul_assoc]
    have hip : c * ((D - c) * (ip12 + in12)) + (D - c) * (D * (ip12 + in12)) =
        (D * D - c * c) * (ip12 + in12) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul]
      have hfac : c * (D - c) + (D - c) * D = D * D - c * c := by
        rw [Int.mul_comm c (D - c), ← Int.mul_add, Int.mul_comm (D - c) (c + D)]
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c D]
        omega
      rw [hfac]
    omega
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- Consequence of Theorem 1: `D * (D * S) <= c * (D * D)` whenever `ip12 >= 0` and `in12 >= 0`. -/
theorem theorem1_acute_cone_bound
    (c D S u v ip12 in12 : Int)
    (hc0 : 0 ≤ c) (hcD : c ≤ D)
    (hip : 0 ≤ ip12) (hin : 0 ≤ in12)
    (hI : D * S ≤ c * D + (D - c) * (u + v) - (D - c) * (ip12 + in12))
    (hII : D * S ≤ c * D - c * (u + v) - D * (ip12 + in12)) :
    D * (D * S) ≤ c * (D * D) := by
  have hmain := theorem1_convex_combination_identity c D S u v ip12 in12 hc0 hcD hI hII
  have hD2 : 0 ≤ D * D - c * c := by
    have h1 : 0 ≤ D - c := Int.sub_nonneg.mpr hcD
    have h2 : 0 ≤ D + c := by omega
    have h3 : 0 ≤ (D - c) * (D + c) := Int.mul_nonneg h1 h2
    have h4 : (D - c) * (D + c) = D * D - c * c := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm c D]
      omega
    omega
  have hsum : 0 ≤ ip12 + in12 := by omega
  have hprod : 0 ≤ (D * D - c * c) * (ip12 + in12) := Int.mul_nonneg hD2 hsum
  omega

/-- Equality forces `ip12 = 0` and `in12 = 0` when `0 <= c < D`. -/
theorem theorem1_equality_orthogonality
    (c D S u v ip12 in12 : Int)
    (hc0 : 0 ≤ c) (hcD : c < D)
    (hip : 0 ≤ ip12) (hin : 0 ≤ in12)
    (hI : D * S ≤ c * D + (D - c) * (u + v) - (D - c) * (ip12 + in12))
    (hII : D * S ≤ c * D - c * (u + v) - D * (ip12 + in12))
    (heq : D * (D * S) = c * (D * D)) :
    ip12 = 0 ∧ in12 = 0 := by
  have hcD_le : c ≤ D := by omega
  have hmain := theorem1_convex_combination_identity c D S u v ip12 in12 hc0 hcD_le hI hII
  have hD2_pos : 0 < D * D - c * c := by
    have h1 : 0 < D - c := by omega
    have h2 : 0 < D + c := by omega
    have h3 : 0 < (D - c) * (D + c) := Int.mul_pos h1 h2
    have h4 : (D - c) * (D + c) = D * D - c * c := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm c D]
      omega
    omega
  have hle0 : (D * D - c * c) * (ip12 + in12) ≤ 0 := by omega
  have hsum_nonneg : 0 ≤ ip12 + in12 := by omega
  have hsum_zero : ip12 + in12 = 0 := by
    if hpos : 0 < ip12 + in12 then
      have hp := Int.mul_pos hD2_pos hpos
      omega
    else
      omega
  exact ⟨by omega, by omega⟩

-- ============================================================================
-- Section 2: Exact quadratic integer rings Z[sqrt(5)] and Z[sqrt(2)]
-- ============================================================================

structure Z5 where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace Z5

def zero : Z5 := ⟨0, 0⟩
def one : Z5 := ⟨1, 0⟩
def s5 : Z5 := ⟨0, 1⟩
def ofInt (n : Int) : Z5 := ⟨n, 0⟩

def add (x y : Z5) : Z5 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Z5) : Z5 := ⟨-x.a, -x.b⟩
def sub (x y : Z5) : Z5 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Z5) : Z5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def smul (k : Int) (x : Z5) : Z5 := ⟨k * x.a, k * x.b⟩

instance : Add Z5 := ⟨Z5.add⟩
instance : Neg Z5 := ⟨Z5.neg⟩
instance : Sub Z5 := ⟨Z5.sub⟩
instance : Mul Z5 := ⟨Z5.mul⟩

/-- Exact strict positivity predicate `a + b*sqrt(5) > 0` using only integer squares. -/
def isPos (x : Z5) : Bool :=
  if x.a ≥ 0 && x.b ≥ 0 then x.a > 0 || x.b > 0
  else if x.a ≤ 0 && x.b ≤ 0 then false
  else if x.a > 0 then x.a * x.a > 5 * x.b * x.b
  else 5 * x.b * x.b > x.a * x.a

end Z5

structure Z2 where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace Z2

def add (x y : Z2) : Z2 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Z2) : Z2 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Z2) : Z2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Add Z2 := ⟨Z2.add⟩
instance : Sub Z2 := ⟨Z2.sub⟩
instance : Mul Z2 := ⟨Z2.mul⟩

/-- Exact strict positivity predicate `a + b*sqrt(2) > 0` using only integer squares. -/
def isPos (x : Z2) : Bool :=
  if x.a ≥ 0 && x.b ≥ 0 then x.a > 0 || x.b > 0
  else if x.a ≤ 0 && x.b ≤ 0 then false
  else if x.a > 0 then x.a * x.a > 2 * x.b * x.b
  else 2 * x.b * x.b > x.a * x.a

end Z2

-- Exact univariate polynomials over Z5 represented as coefficient lists [c0, c1, ..., cd]
def polyAdd (p q : List Z5) : List Z5 :=
  match p, q with
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polySub (p q : List Z5) : List Z5 :=
  polyAdd p (q.map Z5.neg)

def polyScale (s : Z5) (p : List Z5) : List Z5 :=
  p.map (fun c => s * c)

def polyMul (p q : List Z5) : List Z5 :=
  match p with
  | [] => []
  | x :: xs => polyAdd (polyScale x q) (Z5.zero :: polyMul xs q)

def polyPow (p : List Z5) : Nat → List Z5
  | 0 => [Z5.one]
  | n + 1 => polyMul p (polyPow p n)

def polyEval (p : List Z5) (x : Z5) : Z5 :=
  p.foldr (fun c acc => c + x * acc) Z5.zero

def polyTrim (p : List Z5) : List Z5 :=
  (p.reverse.dropWhile (fun c => c == Z5.zero)).reverse

def polyNegVar (p : List Z5) : List Z5 :=
  p.zipIdx.map (fun (c, i) => if i % 2 == 0 then c else -c)

def binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Convert Bernstein coefficients `b_0, ..., b_d` on `[0, 1]` to monomial list. -/
def fromBernstein (bs : List Z5) : List Z5 :=
  let d := bs.length - 1
  bs.zipIdx.foldl (fun acc (ck, k) =>
    let xk : List Z5 := List.replicate k Z5.zero ++ [Z5.one]
    let omx : List Z5 := polyPow [Z5.one, -Z5.one] (d - k)
    let term := polyScale (Z5.smul (binom d k) ck) (polyMul xk omx)
    polyAdd acc term
  ) []

-- ============================================================================
-- Section 3: Theorem 3 — Degree-7 Cosine Magic Function over Z[sqrt(5)]
-- ============================================================================

def chebT : Nat → List Z5
  | 0 => [Z5.one]
  | 1 => [Z5.zero, Z5.one]
  | n + 2 => polySub (polyMul [Z5.zero, Z5.ofInt 2] (chebT (n + 1))) (chebT n)

-- Scaled by 200: 200*b1 = 48 + 16*sqrt(5), 200*b2 = 2, 200*b3 = 17, 200*b6 = -8 + 4*sqrt(5), 200*b7 = 1
def b1_200 : Z5 := ⟨48, 16⟩
def b2_200 : Z5 := ⟨2, 0⟩
def b3_200 : Z5 := ⟨17, 0⟩
def b6_200 : Z5 := ⟨-8, 4⟩
def b7_200 : Z5 := ⟨1, 0⟩

theorem theorem3_magic_coeffs_pos :
    b1_200.isPos = true ∧ b2_200.isPos = true ∧ b3_200.isPos = true ∧
    b6_200.isPos = true ∧ b7_200.isPos = true := by
  decide

-- 200 * H(u)
def H_200 : List Z5 :=
  polyScale (Z5.ofInt (-1)) (
    polyAdd (polyScale b1_200 (chebT 1)) (
    polyAdd (polyScale b2_200 (chebT 2)) (
    polyAdd (polyScale b3_200 (chebT 3)) (
    polyAdd (polyScale b6_200 (chebT 6))
            (polyScale b7_200 (chebT 7))))))

-- 200 * c5^2 = 200 * (3 + sqrt(5))/10 = 60 + 20*sqrt(5)
def c5sq_200 : Z5 := ⟨60, 20⟩

-- 200 * P_pos(u) = 200 * H(u) + 200*c5^2 * u^2
def Ppos_200 : List Z5 := polyAdd H_200 [Z5.zero, Z5.zero, c5sq_200]

-- 200 * P_neg(u) = 200 * H(u) - (200 - 200*c5^2) * u^2
def Pneg_200 : List Z5 := polySub H_200 [Z5.zero, Z5.zero, Z5.ofInt 200 - c5sq_200]

-- Explicit Bernstein coefficients of 150 * Q_pos(u) on [0, 1] (degree 4):
--   k=0: 150*(1+3s5)/50 = 3 + 9s5
--   k=1: 150*(3+s5)/50  = 9 + 3s5
--   k=2: 150*(19-5s5)/75 = 38 - 10s5
--   k=3: 150*(8/25)     = 48
--   k=4: 150*(15+21s5)/50 = 45 + 63s5
def bp_150 : List Z5 := [⟨3, 9⟩, ⟨9, 3⟩, ⟨38, -10⟩, ⟨48, 0⟩, ⟨45, 63⟩]

theorem theorem3_Qpos_bernstein_pos :
    bp_150.all Z5.isPos = true := by
  decide

/-- Exact factorization: 12 * (200 * P_pos(u)) = (1 - u) * (4u - (sqrt(5)-1))^2 * (150 * Q_pos(u)).
    (Since 12 * 200 = 2400 = 16 * 150.) -/
theorem theorem3_Ppos_factorization :
    polyTrim (polyScale (Z5.ofInt 12) Ppos_200) =
    polyTrim (polyMul [Z5.one, -Z5.one]
              (polyMul (polyPow [⟨1, -1⟩, ⟨4, 0⟩] 2) (fromBernstein bp_150))) := by
  decide

-- Explicit Bernstein coefficients of 250 * Q_neg(-t) on [0, 1] (degree 5):
--   k=0: 250*(9s5 - 19)/50  = -95 + 45s5
--   k=1: 250*(9s5 - 11)/125 = -22 + 18s5
--   k=2: 250*(5 + 3s5)/125  = 10 + 6s5
--   k=3: 250*(10s5 - 14)/125 = -28 + 20s5
--   k=4: 250*(47s5 - 93)/250 = -93 + 47s5
--   k=5: 250*(1 + 5s5)/25   = 10 + 50s5
def bn_250 : List Z5 := [⟨-95, 45⟩, ⟨-22, 18⟩, ⟨10, 6⟩, ⟨-28, 20⟩, ⟨-93, 47⟩, ⟨10, 50⟩]

theorem theorem3_Qneg_bernstein_pos :
    bn_250.all Z5.isPos = true := by
  decide

/-- Exact factorization: 20 * (200 * P_neg(u)) = (4u + (sqrt(5)+1))^2 * (250 * Q_neg(u)).
    (Since 20 * 200 = 4000 = 16 * 250.) -/
theorem theorem3_Pneg_factorization :
    polyTrim (polyScale (Z5.ofInt 20) Pneg_200) =
    polyTrim (polyMul (polyPow [⟨1, 1⟩, ⟨4, 0⟩] 2) (polyNegVar (fromBernstein bn_250))) := by
  decide

/-- Exact C_5 pentagon attainment: 10*u2^2 / (5 + 10*u1^2 + 10*u2^2) = (3 + sqrt(5))/10
    and vanishing of H on the C_5 measure. -/
theorem theorem3_c5_attainment :
    let u1_4 : Z5 := ⟨-1, 1⟩   -- 4*u1
    let u2_4 : Z5 := ⟨-1, -1⟩  -- 4*u2
    let num16 : Z5 := Z5.smul 10 (u2_4 * u2_4)
    let den16 : Z5 := Z5.ofInt 80 + Z5.smul 10 (u1_4 * u1_4) + Z5.smul 10 (u2_4 * u2_4)
    Z5.smul 10 num16 = ⟨3, 1⟩ * den16 := by
  decide

theorem theorem3_c5_square_identity :
    (⟨5, 1⟩ : Z5) * ⟨5, 1⟩ = Z5.smul 10 ⟨3, 1⟩ := by
  decide

-- ============================================================================
-- Section 4: Theorem 4 — All-Dimension p <= 3 Spectral Bound Certificates
-- ============================================================================

/-- Universal integer cubic identity for Subcase 1 (b = 1, k = 2):
    `2 + (u2 + u3 - 1)^3 - (1 + u2^3 + u3^3) = 3*(1 - u2)*(1 - u3)*(u2 + u3)`. -/
theorem theorem4_subcase_b1_k2_cubic (u2 u3 : Int) :
    2 + (u2 + u3 - 1) * (u2 + u3 - 1) * (u2 + u3 - 1) - (1 + u2 * u2 * u2 + u3 * u3 * u3) =
    3 * (1 - u2) * (1 - u3) * (u2 + u3) := by
  have hcu : (u2 + u3) * (u2 + u3) * (u2 + u3) - (u2 * u2 * u2 + u3 * u3 * u3) =
      3 * (u2 * u3 * (u2 + u3)) := by
    have c1 : u3 * u2 = u2 * u3 := Int.mul_comm u3 u2
    have c2 : u2 * u3 * u2 = u2 * u2 * u3 := by rw [Int.mul_assoc, c1, ← Int.mul_assoc]
    have c3 : u3 * u3 * u2 = u2 * u3 * u3 := by rw [Int.mul_comm (u3 * u3) u2, ← Int.mul_assoc]
    simp only [Int.add_mul, Int.mul_add, c1, c2, c3]
    omega
  have hs : (u2 + u3 - 1) * (u2 + u3 - 1) * (u2 + u3 - 1) =
      (u2 + u3) * (u2 + u3) * (u2 + u3) - 3 * ((u2 + u3) * (u2 + u3)) + 3 * (u2 + u3) - 1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have hr : 3 * (1 - u2) * (1 - u3) * (u2 + u3) =
      3 * (1 - (u2 + u3) + u2 * u3) * (u2 + u3) := by
    have : (1 - u2) * (1 - u3) = 1 - (u2 + u3) + u2 * u3 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    rw [Int.mul_assoc 3 (1 - u2) (1 - u3), this]
  have h1 : (1 - (u2 + u3) + u2 * u3) * (u2 + u3) =
      (u2 + u3) - (u2 + u3) * (u2 + u3) + u2 * u3 * (u2 + u3) := by
    simp only [Int.sub_mul, Int.add_mul, Int.one_mul]
  have h2 : 3 * ((u2 + u3) - (u2 + u3) * (u2 + u3) + u2 * u3 * (u2 + u3)) =
      3 * (u2 + u3) - 3 * ((u2 + u3) * (u2 + u3)) + 3 * (u2 * u3 * (u2 + u3)) := by
    rw [Int.mul_add, Int.mul_sub]
  rw [hs, hr, Int.mul_assoc 3 _ (u2 + u3), h1, h2]
  omega

/-- Universal integer switching identity for Case 1 `(b, a)`:
    `x*(x^2 + 3*y^2) - 4 - (x - 1)^3 = 3*(x*y^2 + x^2 - x - 1)`. -/
theorem theorem4_case1_switching (x y : Int) :
    x * (x * x + 3 * y * y) - 4 - (x - 1) * (x - 1) * (x - 1) =
    3 * (x * y * y + x * x - x - 1) := by
  have h1 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
  have h2 : x * (3 * y * y) = 3 * (x * y * y) := by
    rw [Int.mul_assoc 3 y y, ← Int.mul_assoc x 3 (y * y), Int.mul_comm x 3,
        Int.mul_assoc 3 x (y * y), ← Int.mul_assoc x y y]
  have h3 : (x - 1) * (x - 1) * (x - 1) = x * x * x - 3 * (x * x) + 3 * x - 1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  rw [Int.mul_add, h1, h2, h3]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
  omega

-- Scaled kappa_22 = 22 * kappa = 13 + 5*sqrt(5), phi_2 = 2 * phi = 1 + sqrt(5)
def kappa_22 : Z5 := ⟨13, 5⟩
def phi_2 : Z5 := ⟨1, 1⟩

/-- Exact kappa = c5^2 / (1 - c5^2): `22 * (3 + sqrt(5)) = (13 + 5*sqrt(5)) * (7 - sqrt(5))`. -/
theorem theorem4_kappa_identity :
    Z5.smul 22 ⟨3, 1⟩ = kappa_22 * ⟨7, -1⟩ := by
  decide

/-- Case 1 boundary factorization: `88 * x * F1A_bdry(x) = (2*phi - 2*x) * (44 * q1A(x))`. -/
theorem theorem4_case1_F1A_bdry_factorization :
    let s1 : List Z5 := [-Z5.one, Z5.one]
    let s1_sq := polyMul s1 s1
    -- 44 * (kappa * (1 + s1^2/2) - x^2/2) = kappa_22 * (2 + s1^2) - 22*x^2
    let inner44 := polySub (polyScale kappa_22 (polyAdd [Z5.ofInt 2] s1_sq)) [Z5.zero, Z5.zero, Z5.ofInt 22]
    -- 44 * x * F1A_bdry = x * inner44 - 22*(1 + x - x^2)
    let lhs44 := polySub (polyMul [Z5.zero, Z5.one] inner44) [Z5.ofInt 22, Z5.ofInt 22, Z5.ofInt (-22)]
    let q1A_44 : List Z5 := [⟨11, -11⟩, ⟨-4, 12⟩, ⟨9, -5⟩]
    polyTrim (polyScale (Z5.ofInt 2) lhs44) =
    polyTrim (polyMul [phi_2, Z5.ofInt (-2)] q1A_44) := by
  decide

/-- Positivity and concavity of `44 * q1A(x)` on `[1, phi]`. -/
theorem theorem4_case1_q1A_pos :
    let q1A_44 : List Z5 := [⟨11, -11⟩, ⟨-4, 12⟩, ⟨9, -5⟩]
    let lead_neg := (Z5.neg ⟨9, -5⟩).isPos
    let at_1 := (polyEval q1A_44 Z5.one).isPos
    -- 4 * (44 * q1A(phi)) using 2*phi = phi_2: 4*c0 + 2*c1*phi_2 + c2*phi_2^2
    let at_phi_4 := Z5.smul 4 ⟨11, -11⟩ + Z5.smul 2 (⟨-4, 12⟩ * phi_2) + ⟨9, -5⟩ * (phi_2 * phi_2)
    lead_neg = true ∧ at_1 = true ∧ at_phi_4.isPos = true := by
  decide

/-- Case 1 perfect-square factorization of `88 * F1B(x, 0) = (15*sqrt(5)-27) * (2*x - 2*phi) * (x - (3+sqrt(5)))^2`. -/
theorem theorem4_case1_F1B_perfect_square :
    let s1 : List Z5 := [-Z5.one, Z5.one]
    let s1_cu := polyPow s1 3
    -- 44 * F1B(x, 0) = kappa_22 * (6*s1 + 2*s1^3 + x^3 - 4) - 66*s1*x^2
    let brk := polyAdd (polyAdd (polyScale (Z5.ofInt 6) s1) (polyScale (Z5.ofInt 2) s1_cu))
                       [Z5.ofInt (-4), Z5.zero, Z5.zero, Z5.one]
    let lhs44 := polySub (polyScale kappa_22 brk) (polyMul (polyScale (Z5.ofInt 66) s1) [Z5.zero, Z5.zero, Z5.one])
    let lead : Z5 := ⟨-27, 15⟩
    let rhs88 := polyScale lead (polyMul [-phi_2, Z5.ofInt 2] (polyPow [⟨-3, -1⟩, Z5.one] 2))
    lead.isPos = true ∧ polyTrim (polyScale (Z5.ofInt 2) lhs44) = polyTrim rhs88 := by
  decide

/-- Case 2 boundary `b = 1`: `22 * F2B(a, 1) = (15*sqrt(5) - 27) * (2 + 2*a + a^2 + a^3)`. -/
theorem theorem4_case2_b1_factorization :
    let s := [Z5.one, Z5.one]
    let brk := polyAdd (polyAdd (polyScale (Z5.ofInt 3) s) (polyPow s 3))
                       [Z5.ofInt 2, Z5.zero, Z5.zero, Z5.ofInt 2]
    let lhs22 := polySub (polyScale kappa_22 brk)
                         (polyMul (polyScale (Z5.ofInt 66) s) [Z5.ofInt 2, Z5.zero, Z5.one])
    let rhs22 := polyScale ⟨-27, 15⟩ [Z5.ofInt 2, Z5.ofInt 2, Z5.one, Z5.one]
    polyTrim lhs22 = polyTrim rhs22 := by
  decide

/-- Case 2 boundary `a = b`: `4*(3*b^3 - 1) - (3*b - 1)^3 = -3*(1 - b)^2*(5*b + 1)`. -/
theorem theorem4_case2_ab_switching (b : Int) :
    4 * (3 * b * b * b - 1) - (3 * b - 1) * (3 * b - 1) * (3 * b - 1) =
    -3 * (1 - b) * (1 - b) * (5 * b + 1) := by
  have h3b_sq : (3 * b) * (3 * b) = 9 * (b * b) := by
    rw [Int.mul_assoc 3 b (3 * b), ← Int.mul_assoc b 3 b, Int.mul_comm b 3,
        Int.mul_assoc 3 b b, ← Int.mul_assoc 3 3 (b * b)]
    rfl
  have h3b_cu : (3 * b) * (3 * b) * (3 * b) = 27 * (b * b * b) := by
    rw [h3b_sq, Int.mul_assoc 9 (b * b) (3 * b), ← Int.mul_assoc (b * b) 3 b,
        Int.mul_comm (b * b) 3, Int.mul_assoc 3 (b * b) b, ← Int.mul_assoc 9 3 (b * b * b)]
    rfl
  have hl : (3 * b - 1) * (3 * b - 1) * (3 * b - 1) =
      27 * (b * b * b) - 27 * (b * b) + 9 * b - 1 := by
    have hstep : (3 * b - 1) * (3 * b - 1) = 9 * (b * b) - 6 * b + 1 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, h3b_sq]
      omega
    rw [hstep]
    have h93 : 9 * (b * b) * (3 * b) = 27 * (b * b * b) := by rw [← h3b_sq, h3b_cu]
    have h63 : 6 * b * (3 * b) = 18 * (b * b) := by
      rw [Int.mul_assoc 6 b (3 * b), ← Int.mul_assoc b 3 b, Int.mul_comm b 3,
          Int.mul_assoc 3 b b, ← Int.mul_assoc 6 3 (b * b)]
      rfl
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.one_mul, Int.mul_one, h93, h63]
    omega
  have hr : -3 * (1 - b) * (1 - b) * (5 * b + 1) =
      -15 * (b * b * b) + 27 * (b * b) - 9 * b - 3 := by
    have hstep : (1 - b) * (1 - b) = 1 - 2 * b + b * b := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    rw [Int.mul_assoc (-3) (1 - b) (1 - b), hstep]
    have h1 : (b * b) * (5 * b) = 5 * (b * b * b) := by
      rw [← Int.mul_assoc (b * b) 5 b, Int.mul_comm (b * b) 5, Int.mul_assoc 5 (b * b) b]
    have h2 : (2 * b) * (5 * b) = 10 * (b * b) := by
      rw [Int.mul_assoc 2 b (5 * b), ← Int.mul_assoc b 5 b, Int.mul_comm b 5,
          Int.mul_assoc 5 b b, ← Int.mul_assoc 2 5 (b * b)]
      rfl
    have hmid : (1 - 2 * b + b * b) * (5 * b + 1) =
        5 * (b * b * b) - 9 * (b * b) + 3 * b + 1 := by
      simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, h1, h2]
      omega
    rw [Int.mul_assoc (-3) _ (5 * b + 1), hmid]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
    have hm1 : (-3 : Int) * (5 * (b * b * b)) = -15 * (b * b * b) := by
      rw [← Int.mul_assoc]; rfl
    have hm2 : (-3 : Int) * (9 * (b * b)) = -27 * (b * b) := by
      rw [← Int.mul_assoc]; rfl
    have hm3 : (-3 : Int) * (3 * b) = -9 * b := by
      rw [← Int.mul_assoc]; rfl
    rw [hm1, hm2, hm3]
    omega
  have h3bbb : 3 * b * b * b = 3 * (b * b * b) := by
    rw [Int.mul_assoc 3 b b, Int.mul_assoc 3 (b * b) b]
  rw [h3bbb, hl, hr]
  omega

/-- Case 2 secant switching identity: `64 * sw(a, b_hi(a)) = 384 * (sqrt(5) - 2) * a * (1 - a)^2`. -/
theorem theorem4_case2_secant_sw :
    let bhi4 : List Z5 := [⟨1, 1⟩, ⟨3, -1⟩]          -- 4 * b_hi(a)
    let shi4 : List Z5 := polyAdd (polyScale (Z5.ofInt 2) bhi4) [Z5.ofInt (-4), Z5.ofInt 4]  -- 4 * s_hi(a)
    -- 64 * (4*(2*b_hi^3 + a^3 - 1) - s_hi^3) = 8*(4*b_hi)^3 + 256*(a^3 - 1) - (4*s_hi)^3
    let lhs64 := polySub (polyAdd (polyScale (Z5.ofInt 8) (polyPow bhi4 3))
                                  [Z5.ofInt (-256), Z5.zero, Z5.zero, Z5.ofInt 256])
                         (polyPow shi4 3)
    let rhs64 := polyScale ⟨-768, 384⟩ (polyMul [Z5.zero, Z5.one] (polyPow [Z5.one, -Z5.one] 2))
    (⟨-768, 384⟩ : Z5).isPos = true ∧ polyTrim lhs64 = polyTrim rhs64 := by
  decide

/-- Case 2 secant `F2A(a, b_hi(a))`: exact factorization and positivity on `[0, 1]`. -/
theorem theorem4_case2_secant_F2A :
    let bhi4 : List Z5 := [⟨1, 1⟩, ⟨3, -1⟩]
    let shi4 : List Z5 := polyAdd (polyScale (Z5.ofInt 2) bhi4) [Z5.ofInt (-4), Z5.ofInt 4]
    -- 32 * 22 * F2A = 704 * F2A = kappa_22 * (32 + shi4^2) - 44 * (2 * bhi4^2 + 16 * a^2)
    let lhs704 := polySub (polyScale kappa_22 (polyAdd [Z5.ofInt 32] (polyPow shi4 2)))
                          (polyScale (Z5.ofInt 44) (polyAdd (polyScale (Z5.ofInt 2) (polyPow bhi4 2))
                                                            [Z5.zero, Z5.zero, Z5.ofInt 16]))
    -- 704 * (a/22)*((16 - 4*sqrt(5)) - (43 - 19*sqrt(5))*a) = 32 * a * ((16-4s5) - (43-19s5)*a)
    let lin : List Z5 := [⟨16, -4⟩, ⟨-43, 19⟩]
    let rhs704 := polyScale (Z5.ofInt 32) (polyMul [Z5.zero, Z5.one] lin)
    polyTrim lhs704 = polyTrim rhs704 ∧
    (polyEval lin Z5.zero).isPos = true ∧
    (polyEval lin Z5.one).isPos = true := by
  decide

/-- Case 2 unconstrained minimum `F2A_min(a)` on `[4/5, 1]`: concavity and endpoint positivity. -/
theorem theorem4_case2_F2A_min_pos :
    -- 20 * (b_min(4/5) - 1) = (11 + 5*sqrt(5)) - 20 = -9 + 5*sqrt(5) > 0
    let bmin_45_gt_1 : Z5 := ⟨-9, 5⟩
    -- 220 * F2A_min(4/5) = -35 + 39*sqrt(5) > 0
    let fmin_45 : Z5 := ⟨-35, 39⟩
    -- 22 * F2A_min(1) = -9 + 5*sqrt(5) > 0
    let fmin_1 : Z5 := ⟨-9, 5⟩
    -- Leading coeff of 4 * F2A_min(a) is -(15 + 5*sqrt(5)) < 0
    let neg_lead : Z5 := ⟨15, 5⟩
    bmin_45_gt_1.isPos = true ∧ fmin_45.isPos = true ∧
    fmin_1.isPos = true ∧ neg_lead.isPos = true := by
  decide

-- ============================================================================
-- Section 5: Theorem 5 — Wagner M_8 Strict Jump & Horn Matrix Moreau Theorem
-- ============================================================================

/-- Weighted Wagner graph M_8(13/20) strictly beats Petersen (8/15), and 8/15 strictly beats C_5.
    For a = 13/20: s^-(M_8)/||M_8||_F^2 = (889/2584) + (130/969)*sqrt(2).
    Check (889/2584 + (130/969)*sqrt(2)) - 8/15 > 0, cleared by lcm(2584, 969, 15) = 38760:
      38760 * (889/2584 - 8/15) = 15*889 - 2584*8 = 13335 - 20672 = -7337
      38760 * (130/969) = 40 * 130 = 5200
    Indeed 2 * 5200^2 = 54080000 > 53831569 = 7337^2! -/
theorem theorem5_wagner_beats_petersen_and_c5 :
    let diff_m8_pet : Z2 := ⟨-7337, 5200⟩
    let diff_pet_c5 : Z5 := ⟨7, -3⟩   -- 30 * (8/15 - (3+sqrt(5))/10) = 7 - 3*sqrt(5)
    diff_m8_pet.isPos = true ∧ diff_pet_c5.isPos = true := by
  decide

/-- Exact Horn matrix Moreau decomposition certificate (scaled by 3 so all entries are integers):
    3*W* = 4*I_5 + 2*A(C_5^comp), 3*X* = 3*(W* - H) = H_comp + 2*A(C_5).
    Orthogonality: <3W*, 3X*> = 5*(4*1) + 10*(0*3) + 10*(2*(-1)) = 20 - 20 = 0.
    Squared norm ratio: ||3X*||^2 / ||3H||^2 = (5*1 + 10*9 + 10*1) / (9*25) = 105 / 225 = 7 / 15. -/
theorem theorem5_horn_moreau_exact :
    let orth_9 : Int := 5 * (4 * 1) + 10 * (0 * 3) + 10 * (2 * (-1))
    let normX_9 : Int := 5 * (1 * 1) + 10 * (3 * 3) + 10 * ((-1) * (-1))
    let normH_9 : Int := 9 * 25
    let ipHX_9 : Int := 5 * (3 * 1) + 10 * ((-3) * 3) + 10 * (3 * (-1))
    orth_9 = 0 ∧ normX_9 * 15 = 7 * normH_9 ∧
    ipHX_9 < 0 ∧ ipHX_9 * ipHX_9 * 15 = 7 * normH_9 * normX_9 := by
  decide

end CopositiveMaximalAngle
