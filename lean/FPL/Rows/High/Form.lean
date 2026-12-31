import FPL.Rows.Check
import FPL.Rows.LawLemmas
import FPL.Rows.RowLemma
import FPL.Coin.Pair
import FPL.Vac.Interval
/-!
# The rows from activity `1/4` on: the form of a row, its region, and the row lemma (7.1)

S is **claimed, not established**.  No data in this file.

A **row** is six numbers `(X_b, b, v, J, A, Λ)` with `b, v, J ≥ 0`.  With `ν = m - X_b`, `e = d - mq`, `κ = q(1-q)`
it speaks of the function

  `G = e² + Λe - χκ eν + (gκ + b)ν² + Aν + vK(m,d) + J(1-q)^m`,

and its **cost** at a point `(λ, X)` is

  `H = A(X-X_b) + J exp(-c(q) - a(q)X) + κ(B(λ)X + g(X-X_b)²) + b(ΩX + (X-X_b)²)`,

`a(q)`, `c(q)` the two exponents of 5.5(c).  The numbers `χ, g, Ω` and the function `B(λ) = β + ρ(λ - 9/5)²` are the
**budget** of the row, and there are two:

* `sep Θ Ω`: the two separate bounds `θ ≤ Θ` and `ω ≤ Ω` of 5.6(a) (`χ = g = 0`, `B = Θ`);
* `joint`: the one bound `θ + (7/50)ω - R/4 ≤ P(λ)` of 5.6(b) (`χ = 1/4`, `g = 7/50`, `B = P`, and rows with `b = 0`).

**Row lemma** (7.1).  The lemma is `FPL.Rows.row_lemma` (`FPL/Rows/RowLemma.lean`), for any law and any budget numbers;
`pos_of_valid` is its use for a row of this file: if `H < G` at every integer point and the budget holds, then
`E K(m,d) > 0`.
-/
open Finset
open scoped Classical

namespace FPL.Rows.High
open FPL

/-- A row: the right end `Xb` of its interval of `X`, the multiplier `b` of the width, and four more multipliers. -/
structure Row where
  Xb : ℚ
  b : ℚ
  v : ℚ
  J : ℚ
  A : ℚ
  Λ : ℚ

/-- A budget: the numbers `χ`, `g`, `Ω` and the function `B(λ) = β + ρ (λ - 9/5)²`. -/
structure Bud where
  β : ℚ
  ρ : ℚ
  Ω : ℚ
  χ : ℚ
  g : ℚ

/-- The two separate budgets `θ ≤ Θ`, `ω ≤ Ω` of 5.6(a). -/
def sep (Θ Ω : ℚ) : Bud := ⟨Θ, 0, Ω, 0, 0⟩

/-- The joint budget `θ + (7/50) ω - R/4 ≤ P(λ)` of 5.6(b). -/
def joint : Bud := ⟨557 / 1000, 1 / 4, 0, 1 / 4, 7 / 50⟩

/-- `B(λ)` in the rationals. -/
def Bud.Bq (B : Bud) (l : ℚ) : ℚ := B.β + B.ρ * (l - 9 / 5) ^ 2

/-- `B(λ)`. -/
noncomputable def Bud.Br (B : Bud) (l : ℝ) : ℝ := B.β + B.ρ * (l - 9 / 5) ^ 2

/-- The signs of the numbers of a budget. -/
def Bud.ok (B : Bud) : Bool := decide (0 ≤ B.β ∧ 0 ≤ B.ρ ∧ 0 ≤ B.χ ∧ 0 ≤ B.g)

/-- The region of a table of rows: bounds on `W = qX` and on `V = κX`, and the size bound 5.8. -/
structure Box where
  w0 : ℚ
  v0 : ℚ
  v1 : ℚ

/-- The points `(λ, X)` of the region. -/
def Reg (R : Box) (l X : ℝ) : Prop :=
  (R.w0 : ℝ) ≤ qq l * X ∧ (R.v0 : ℝ) ≤ qq l * (1 - qq l) * X ∧ qq l * (1 - qq l) * X < R.v1 ∧
    (163 / 100 ≤ l → 2 / 3 ≤ (84 / (100 * l) - 31 / 100) * (qq l * X))

/-- The left side of a row. -/
noncomputable def G (B : Bud) (r : Row) (q : ℝ) (m : ℕ) (d : ℤ) : ℝ :=
  ((d : ℝ) - m * q) ^ 2 + r.Λ * ((d : ℝ) - m * q) - B.χ * (q * (1 - q)) * ((d : ℝ) - m * q) * ((m : ℝ) - r.Xb)
    + (B.g * (q * (1 - q)) + r.b) * ((m : ℝ) - r.Xb) ^ 2 + r.A * ((m : ℝ) - r.Xb) + r.v * Kt 1 q m d
    + r.J * (1 - q) ^ m

/-- The cost of a row at `(l, X)`. -/
noncomputable def H (B : Bud) (r : Row) (l X : ℝ) : ℝ :=
  r.A * (X - r.Xb) + r.J * Real.exp (-(Vac.cex (Vac.th (qq l)) (qq l)) - Vac.aex (Vac.th (qq l)) (qq l) * X)
    + qq l * (1 - qq l) * (B.Br l * X + B.g * (X - r.Xb) ^ 2) + r.b * (B.Ω * X + (X - r.Xb) ^ 2)

/-- **[7.1] for the rows from activity `1/4` on**: the row lemma `FPL.Rows.row_lemma` at the point `(λ, X)` itself,
with the budget of the table.  The quadratic budget of the lemma is the sum of
`E e² + κ(g Var m - χ E[me]) ≤ κ B(λ) X` and of `b` times `Var m ≤ Ω X` (asked only if `b ≠ 0`); its vacancy
budget is 5.5(c).  The numbers of the lemma: `c = gκ + b`, `s = -χκ`, `h = κ B(λ) + bΩ`. -/
theorem pos_of_valid {Ω : Type} [Fintype Ω] {Pr : Ω → ℝ} {m : Ω → ℕ} {d : Ω → ℤ} {l : ℝ} (hP : Pair Pr m d (qq l))
    (B : Bud) (r : Row) (hv : 0 ≤ r.v) (hJ : 0 ≤ r.J) (hb : 0 ≤ r.b)
    (hF : ∀ (n : ℕ) (j : ℤ), H B r l (pX Pr m) < G B r (qq l) n j)
    (hM : pe2 Pr m d (qq l) + qq l * (1 - qq l) * (B.g * var Pr (fun x => (m x : ℝ))
        - B.χ * ex Pr (fun x => (m x : ℝ) * ((d x : ℝ) - m x * qq l)))
        ≤ qq l * (1 - qq l) * (B.Br l * pX Pr m))
    (hW : r.b ≠ 0 → var Pr (fun x => (m x : ℝ)) ≤ B.Ω * pX Pr m)
    (hvac : pvac Pr m (qq l) ≤
      Real.exp (-(Vac.cex (Vac.th (qq l)) (qq l)) - Vac.aex (Vac.th (qq l)) (qq l) * pX Pr m)) :
    0 < pK 1 Pr m d (qq l) := by
  have hb' : (0 : ℝ) ≤ r.b := by exact_mod_cast hb
  have hbw : (r.b : ℝ) * var Pr (fun x => (m x : ℝ)) ≤ r.b * (B.Ω * pX Pr m) := by
    by_cases h : r.b = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hW h) hb'
  refine Rows.row_lemma hP (Kt 1 (qq l)) (c := B.g * (qq l * (1 - qq l)) + r.b) (s := -(B.χ * (qq l * (1 - qq l))))
    (Λ := r.Λ) (A := r.A) (J := r.J) (X0 := r.Xb) (h := qq l * (1 - qq l) * B.Br l + r.b * B.Ω) (v := r.v)
    (by exact_mod_cast hv) (by exact_mod_cast hJ) (by linarith) hvac (fun n j => ?_)
  have := hF n j
  unfold H G at this
  linarith

end FPL.Rows.High

#print axioms FPL.Rows.High.pos_of_valid
