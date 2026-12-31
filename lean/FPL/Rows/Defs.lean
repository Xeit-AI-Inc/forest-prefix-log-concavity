import FPL.Rows.Rows

/-!
# 7: a pair `(m,d)` on a finite probability space, and what a valid row is

The vocabulary of 7.1 and 7.2: `Pair`, the means `pX`, `pe2`, `pvac`, `pK`, the form of a row, and the budget
`h(q) = q(1-q)²/(1+q) + q²/2` of the low rows (`hq`), which is what 5.2 gives: `E e² ≤ h(q) X`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL

/-- A pair `(m,d)` on a finite probability space with `E m > 0` and `E(d - mq) = 0`. -/
structure Pair {Ω : Type} [Fintype Ω] (Pr : Ω → ℝ) (m : Ω → ℕ) (d : Ω → ℤ) (q : ℝ) : Prop where
  law : IsLaw Pr
  q0 : 0 < q
  q1 : q < 1
  X_pos : 0 < ex Pr (fun ω => (m ω : ℝ))
  e_zero : ex Pr (fun ω => (d ω : ℝ) - m ω * q) = 0

section Pair
variable {Ω : Type} [Fintype Ω]

/-- `X = E m`. -/
def pX (Pr : Ω → ℝ) (m : Ω → ℕ) : ℝ := ex Pr (fun ω => (m ω : ℝ))
/-- `E e²`. -/
def pe2 (Pr : Ω → ℝ) (m : Ω → ℕ) (d : Ω → ℤ) (q : ℝ) : ℝ := ex Pr (fun ω => ((d ω : ℝ) - m ω * q) ^ 2)
/-- `E t^m`. -/
def pvac (Pr : Ω → ℝ) (m : Ω → ℕ) (q : ℝ) : ℝ := ex Pr (fun ω => (1 - q) ^ m ω)
/-- `E K_τ(m,d)`. -/
noncomputable def pK (τ : ℝ) (Pr : Ω → ℝ) (m : Ω → ℕ) (d : Ω → ℤ) (q : ℝ) : ℝ :=
  ex Pr (fun ω => Kt τ q (m ω) (d ω))

end Pair

/-- `h(q) = q(1-q)²/(1+q) + q²/2`: the budget `E e² ≤ h(q) X` of the low rows (statement 7.1). -/
noncomputable def hq (q : ℝ) : ℝ := q * (1 - q) ^ 2 / (1 + q) + q ^ 2 / 2

/-- The function of a row (section 7 of the text), in a form that covers all four tables. -/
structure Form where
  a : ℝ
  χ : ℝ
  g2 : ℝ
  b : ℝ
  τ : ℝ
  v : ℝ
  J : ℝ
  A : ℝ
  Λ : ℝ
  X0 : ℝ

/-- `𝔉(q,m,d)`, the function of a row. -/
noncomputable def Form.F (f : Form) (q : ℝ) (m : ℕ) (d : ℤ) : ℝ :=
  let κ := q * (1 - q)
  let e := (d : ℝ) - m * q
  let ν := (m : ℝ) - f.X0
  f.a * e ^ 2 + f.Λ * e - f.χ * κ * e * ν + (f.g2 * κ + f.b) * ν ^ 2 + f.A * ν + f.v * Kt f.τ q m d + f.J * (1 - q) ^ m

/-- The form of a low row (`(𝖺,χ,g₂,b,τ) = (1,0,0,b,1)`). -/
noncomputable def LowRow.form (r : LowRow) : Form := ⟨1, 0, 0, r.b, 1, r.v, r.J, r.A, r.Λ, r.X0⟩

/-- `𝔏(X)` of a low row. -/
noncomputable def LowRow.L (r : LowRow) (X : ℝ) : ℝ :=
  r.C - r.A * (X - r.X0) - r.b * (X + (X - r.X0) ^ 2) - r.J * (1 - (r.qa : ℝ)) ^ (0.9 * X) - hq r.qb * X

/-- `s` of a low row. -/
noncomputable def LowRow.s (r : LowRow) : ℝ := min (r.L r.Xa) (r.L r.Xb)

/-- The conditions on the entries of a low row. -/
def LowRow.Shape (r : LowRow) : Prop :=
  0 < r.qa ∧ r.qa < r.qb ∧ r.qb ≤ 1 / 5 ∧ 0 < r.Xa ∧ r.Xa < r.Xb ∧ 0 ≤ r.v ∧ 0 ≤ r.b ∧ 0 ≤ r.J

/-- A valid low row: `𝔉 ≥ C - (9/10) s` for all integers `m ≥ 0`, `d` and all `q` of the row. -/
def LowRow.Valid (r : LowRow) : Prop := 0 < r.s ∧
  ∀ q : ℝ, (r.qa : ℝ) ≤ q → q ≤ r.qb → ∀ (m : ℕ) (d : ℤ), r.C - 9 / 10 * r.s ≤ r.form.F q m d

/-- Left end `i/(100+i)` of `𝓘_i`. -/
def qL (i : ℕ) : ℚ := i / (100 + i)
/-- Right end `(i+1)/(101+i)` of `𝓘_i`. -/
def qR (i : ℕ) : ℚ := (i + 1) / (101 + i)

end FPL
