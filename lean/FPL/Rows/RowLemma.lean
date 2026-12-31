import FPL.Rows.Base
/-!
# 7.1: the row lemma, once

A *row* shows `E K(m,d) > 0` for a pair `(m,d)` of which only a few means are known.  This file holds the whole
argument for a finite law of `(m,d)`; no theorem about forests is used.

* `mean_pos`: if `G + vK` exceeds a bound `C` of `E G` at every point, then `E K > 0`.
* `row_lemma` (7.1(a)): the case `G = e² + c ν² + s e ν + Λe + Aν + J t^m`, `ν = m - X₀`.  Two things are known: the
  quadratic budget `E e² + c Var m + s E[m e] ≤ h X` and the vacancy budget `E t^m ≤ z`.  The tables `low`, `wide`,
  `window` have `(c,s) = (b,0)`, the table `core` has `(c,s) = (7κ/50, -κ/4)`.
* `floor_rule`: the cost of a row is convex in `X`.  `row_on_cell` (7.1(b)): so one number `T`, above the cost at the
  two ends of an interval of `X` and nowhere above the function, is enough.
* `pos_of_scalar_row`: 7.1(b) in the format of `low`, `wide` and `window`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Rows
open FPL FPL.Rows.Av

variable {Ω : Type} [Fintype Ω] {Pr : Ω → ℝ} {m : Ω → ℕ} {d : Ω → ℤ} {q : ℝ}

/-! ## The lemma -/

/-- A number below `f` at every point is below the mean of `f`, strictly. -/
lemma lt_mean (hL : IsLaw Pr) {c : ℝ} {f : Ω → ℝ} (h : ∀ x, c < f x) : c < ex Pr f := by
  obtain ⟨y, -, hy⟩ : ∃ y ∈ Finset.univ, 0 < Pr y :=
    Finset.exists_lt_of_sum_lt (by rw [Finset.sum_const_zero, hL.sum_one]; exact one_pos)
  have : ∑ x, Pr x * c < ∑ x, Pr x * f x :=
    Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (h x).le (hL.nonneg x))
      ⟨y, Finset.mem_univ _, mul_lt_mul_of_pos_left (h y) hy⟩
  rwa [← Finset.sum_mul, hL.sum_one, one_mul] at this

/-- The principle, for any finite law: a function `G + vK` above the number `C ≥ E G` everywhere gives `E K > 0`. -/
theorem mean_pos (hL : IsLaw Pr) {G K : Ω → ℝ} {v C : ℝ} (hv : 0 ≤ v) (hG : ex Pr G ≤ C)
    (hF : ∀ x, C < G x + v * K x) : 0 < ex Pr K := by
  have h := lt_mean hL hF
  rw [ex_add, ex_mul] at h
  exact pos_of_mul_pos_right (by linarith) hv

/-- The mean of the terms of a row beside `vK`: an identity. -/
lemma mean_rest (hP : Pair Pr m d q) (c s Λ A J X0 : ℝ) :
    ex Pr (fun x => ((d x : ℝ) - m x * q) ^ 2 + c * ((m x : ℝ) - X0) ^ 2
        + s * (((d x : ℝ) - m x * q) * ((m x : ℝ) - X0)) + Λ * ((d x : ℝ) - m x * q) + A * ((m x : ℝ) - X0)
        + J * (1 - q) ^ m x)
      = (pe2 Pr m d q + c * var Pr (fun x => (m x : ℝ)) + s * ex Pr (fun x => (m x : ℝ) * ((d x : ℝ) - m x * q)))
        + c * (pX Pr m - X0) ^ 2 + A * (pX Pr m - X0) + J * pvac Pr m q := by
  have cross : ex Pr (fun x => ((d x : ℝ) - m x * q) * ((m x : ℝ) - X0))
      = ex Pr (fun x => (m x : ℝ) * ((d x : ℝ) - m x * q)) := by
    rw [ex_congr (g := fun x => (m x : ℝ) * ((d x : ℝ) - m x * q) - X0 * ((d x : ℝ) - m x * q))
      (fun x => by ring), ex_sub, ex_mul, hP.e_zero, mul_zero, sub_zero]
  simp only [ex_add, ex_mul, cross, ex_sq_sub hP.law, hP.e_zero, ex_sub, ex_const hP.law]
  simp only [pX, pvac, pe2]; ring

/-- **7.1 with one quadratic budget.** -/
theorem row_lemma (hP : Pair Pr m d q) (K : ℕ → ℤ → ℝ) {c s Λ A J X0 h z v : ℝ} (hv : 0 ≤ v) (hJ : 0 ≤ J)
    (quad : pe2 Pr m d q + c * var Pr (fun x => (m x : ℝ))
      + s * ex Pr (fun x => (m x : ℝ) * ((d x : ℝ) - m x * q)) ≤ h * pX Pr m)
    (vac : pvac Pr m q ≤ z)
    (hF : ∀ (n : ℕ) (j : ℤ), h * pX Pr m + c * (pX Pr m - X0) ^ 2 + A * (pX Pr m - X0) + J * z <
      ((j : ℝ) - n * q) ^ 2 + c * ((n : ℝ) - X0) ^ 2 + s * (((j : ℝ) - n * q) * ((n : ℝ) - X0))
        + Λ * ((j : ℝ) - n * q) + A * ((n : ℝ) - X0) + J * (1 - q) ^ n + v * K n j) :
    0 < ex Pr (fun x => K (m x) (d x)) :=
  mean_pos hP.law hv ((mean_rest hP c s Λ A J X0).trans_le
    (by linarith [mul_le_mul_of_nonneg_left vac hJ])) fun x => hF (m x) (d x)

/-! ## The cost and its floor -/

/-- The cost of a row at `X`: `w + A(X - X0) + J z` of 7.1 with `w = h X + p (X - X0)²` and `z = e^{-c - aX}`. -/
noncomputable def rowCost (A X0 h p J c a X : ℝ) : ℝ :=
  h * X + p * (X - X0) ^ 2 + A * (X - X0) + J * Real.exp (-c - a * X)

/-- The cost is convex in `X` if its curvature `p` and its vacancy multiplier `J` are `≥ 0`. -/
theorem rowCost_convex (A X0 h c a : ℝ) {p J : ℝ} (hp : 0 ≤ p) (hJ : 0 ≤ J) :
    ConvexOn ℝ Set.univ (rowCost A X0 h p J c a) := by
  refine ⟨convex_univ, fun x _ y _ u w hu hw huw => ?_⟩
  have e : -c - a * (u * x + w * y) = u * (-c - a * x) + w * (-c - a * y) := by
    linear_combination c * huw
  have vac := convexOn_exp.2 (Set.mem_univ (-c - a * x)) (Set.mem_univ (-c - a * y)) hu hw huw
  simp only [smul_eq_mul] at vac ⊢
  rw [← e] at vac
  have hw' : w = 1 - u := by linarith
  have sq : (u * x + w * y - X0) ^ 2 ≤ u * (x - X0) ^ 2 + w * (y - X0) ^ 2 := by
    have i : u * (x - X0) ^ 2 + w * (y - X0) ^ 2 - (u * x + w * y - X0) ^ 2 = u * w * (x - y) ^ 2 := by
      rw [hw']; ring
    have : 0 ≤ u * w * (x - y) ^ 2 := mul_nonneg (mul_nonneg hu hw) (sq_nonneg _)
    linarith
  have m1 := mul_le_mul_of_nonneg_left sq hp
  have m2 := mul_le_mul_of_nonneg_left vac hJ
  have lin : h * (u * x + w * y) + A * (u * x + w * y - X0) = u * (h * x + A * (x - X0)) + w * (h * y + A * (y - X0)) := by
    rw [hw']; ring
  unfold rowCost
  linarith

/-- **Floor rule.**  A number above the cost at both ends of an interval of `X` is above it on the whole interval. -/
theorem floor_rule {A X0 h p J c a X1 X2 X T : ℝ} (hp : 0 ≤ p) (hJ : 0 ≤ J) (h1 : X1 ≤ X) (h2 : X ≤ X2)
    (t1 : rowCost A X0 h p J c a X1 < T) (t2 : rowCost A X0 h p J c a X2 < T) : rowCost A X0 h p J c a X < T :=
  ((rowCost_convex A X0 h c a hp hJ).le_max_of_mem_Icc (Set.mem_univ X1) (Set.mem_univ X2) ⟨h1, h2⟩).trans_lt
    (max_lt t1 t2)

/-- **7.1 on a cell (the floor rule as ONE statement)**: a floor `T`, above the cost at both ends, below `F`. -/
theorem row_on_cell (hP : Pair Pr m d q) (K : ℕ → ℤ → ℝ) {c s Λ A J X0 h cV aV v X1 X2 T : ℝ} (hv : 0 ≤ v)
    (hJ : 0 ≤ J) (hc : 0 ≤ c) (h1 : X1 ≤ pX Pr m) (h2 : pX Pr m ≤ X2)
    (quad : pe2 Pr m d q + c * var Pr (fun x => (m x : ℝ))
      + s * ex Pr (fun x => (m x : ℝ) * ((d x : ℝ) - m x * q)) ≤ h * pX Pr m)
    (vac : pvac Pr m q ≤ Real.exp (-cV - aV * pX Pr m))
    (t1 : rowCost A X0 h c J cV aV X1 < T) (t2 : rowCost A X0 h c J cV aV X2 < T)
    (hF : ∀ (n : ℕ) (j : ℤ), T ≤
      ((j : ℝ) - n * q) ^ 2 + c * ((n : ℝ) - X0) ^ 2 + s * (((j : ℝ) - n * q) * ((n : ℝ) - X0))
        + Λ * ((j : ℝ) - n * q) + A * ((n : ℝ) - X0) + J * (1 - q) ^ n + v * K n j) :
    0 < ex Pr (fun x => K (m x) (d x)) :=
  row_lemma hP K hv hJ quad vac fun n j => (floor_rule hc hJ h1 h2 t1 t2).trans_le (hF n j)

/-! ## A row with separate budgets -/

/-- What the row gives at `X`: its constant `C` less the cost. -/
noncomputable def rowL (C A b J H Om c a X0 X : ℝ) : ℝ :=
  C - A * (X - X0) - b * (Om * X + (X - X0) ^ 2) - J * Real.exp (-c - a * X) - H * X

/-- **[7.1] for separate budgets.**  A row with `X` in its interval, positive at both ends, below `F` at every integer
point, and the budgets `E e² ≤ H X`, `Var m ≤ Ω X`, `E t^m ≤ exp(-c - aX)` give `E K > 0`.  The floor is
`C - (9/10) s`. -/
theorem pos_of_scalar_row {Ω : Type} [Fintype Ω] {Pr : Ω → ℝ} {m : Ω → ℕ} {d : Ω → ℤ} {q : ℝ} (hP : Pair Pr m d q)
    {C A b J H Om c a X0 Xa Xb s v Lam : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hs : 0 < s) (hlt : Xa < Xb)
    (h1 : Xa ≤ pX Pr m) (h2 : pX Pr m ≤ Xb)
    (sa : s ≤ rowL C A b J H Om c a X0 Xa) (sb : s ≤ rowL C A b J H Om c a X0 Xb)
    (hF : ∀ (n : ℕ) (j : ℤ), C - 9 / 10 * s ≤ ((j : ℝ) - n * q) ^ 2 + Lam * ((j : ℝ) - n * q)
      + b * ((n : ℝ) - X0) ^ 2 + A * ((n : ℝ) - X0) + J * (1 - q) ^ n + v * Kt 1 q n j)
    (he : pe2 Pr m d q ≤ H * pX Pr m) (hω : var Pr (fun x => (m x : ℝ)) ≤ Om * pX Pr m)
    (hvac : pvac Pr m q ≤ Real.exp (-c - a * pX Pr m)) : 0 < pK 1 Pr m d q := by
  have _ := hlt -- not needed: the floor rule asks for `Xa ≤ X ≤ Xb` only
  have cost : ∀ X, rowCost A X0 (H + b * Om) b J c a X = C - rowL C A b J H Om c a X0 X := fun X => by
    unfold rowCost rowL; ring
  exact row_on_cell hP (Kt 1 q) (c := b) (s := 0) (Λ := Lam) (h := H + b * Om) (T := C - 9 / 10 * s) hv hJ hb h1 h2
    (by linarith [mul_le_mul_of_nonneg_left hω hb]) hvac (by rw [cost]; linarith) (by rw [cost]; linarith)
    fun n j => (hF n j).trans_eq (by ring)

end FPL.Rows

#print axioms FPL.Rows.mean_pos
#print axioms FPL.Rows.row_lemma
#print axioms FPL.Rows.rowCost_convex
#print axioms FPL.Rows.floor_rule
#print axioms FPL.Rows.row_on_cell
#print axioms FPL.Rows.pos_of_scalar_row
