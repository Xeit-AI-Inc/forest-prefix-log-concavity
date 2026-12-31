import FPL.Vac.Main

/-!
# 5.5(a): vacancy at activity at most 1/4

`E t^m ≤ t^{(1 - q/2) X}` for `q ≤ 1/5` and class L, from 5.4 with `θ = 1 - 2q/5`.

S is claimed, not established.
-/

open Finset

namespace FPL.Vac

open FPL FPL.Vac.Tree

/-- `log z ≤ (z - 1/z)/2` for `z ≥ 1`. -/
lemma log_le_half {z : ℝ} (hz : 1 ≤ z) : Real.log z ≤ (z - z⁻¹) / 2 := by
  have h0 : 0 < z := by linarith
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg hz)
  rwa [Real.sinh_eq, Real.exp_neg, Real.exp_log h0] at h

/-- The only inequality in one variable, `u = e^{-x}`. -/
lemma one_var {u x : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hx : x = -Real.log u) :
    5 * (1 - u) * (9 + u) ≤ 8 * x * (5 * u + 2) := by
  set y := (1 - u) / (1 + u) with hy
  have hu' : (0 : ℝ) < 1 + u := by linarith
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hu'.le
  have hy1 : y < 1 := by rw [hy, div_lt_one hu']; linarith
  have huy : u = (1 - y) / (1 + y) := by rw [hy]; field_simp; ring
  clear_value y
  have hS : 2 * y * (1 + y ^ 2 / 3 + y ^ 4 / 5) ≤ x := by
    have h := Real.sum_range_le_log_div hy0 hy1 3
    have e : (1 + y) / (1 - y) = u⁻¹ := by rw [huy, inv_div]
    rw [e, Real.log_inv, ← hx] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h
    linarith
  have hy' : (0 : ℝ) < 1 + y := by linarith
  have p : 5 * (5 + 4 * y) ≤ 4 * (7 - 3 * y) * (1 + y) * (1 + y ^ 2 / 3 + y ^ 4 / 5) := by
    have hy3 : 0 ≤ y ^ 3 := by positivity
    have hy4 : 0 ≤ y ^ 4 := by positivity
    have hy5 : 0 ≤ y ^ 5 := by positivity
    nlinarith [sq_nonneg (y - 1 / 2), sq_nonneg (y - 3 / 5), sq_nonneg (y ^ 2 - 1 / 2),
      mul_nonneg hy0 (sq_nonneg (y - 1 / 2)), mul_nonneg hy3 (sub_nonneg.2 hy1.le),
      mul_nonneg hy4 (sub_nonneg.2 hy1.le), mul_nonneg hy5 (sub_nonneg.2 hy1.le)]
  have e1 : 5 * (1 - u) * (9 + u) = 2 * y * (2 * (5 * (5 + 4 * y))) / (1 + y) ^ 2 := by rw [huy]; field_simp; ring
  have e2 : 5 * u + 2 = (7 - 3 * y) / (1 + y) := by rw [huy]; field_simp; ring
  rw [e1, e2, mul_div_assoc', div_le_div_iff₀ (by positivity) hy']
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ (7 - 3 * y) * (1 + y) by nlinarith)
  have h4 := mul_le_mul_of_nonneg_left p (show 0 ≤ 2 * y by linarith)
  have h5 : 2 * y * (2 * (5 * (5 + 4 * y))) ≤ 8 * x * (7 - 3 * y) * (1 + y) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h5 hy'.le]

/-- (H) holds with `θ = 1 - 2q/5` for `λ ≤ 1/4`. -/
theorem HH_two_fifths {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 4) : HH l (1 - 2 / 5 * qq l) := by
  intro x hx
  set u := Real.exp (-x) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := by rw [hu, Real.exp_le_one_iff]; linarith
  have hxu : x = -Real.log u := by rw [hu, Real.log_exp, neg_neg]
  have h1 := one_var hu0 hu1 hxu
  have hq : qq l = l / (1 + l) := rfl
  have h1l : (0 : ℝ) < 1 + l := by linarith
  have hlu : 0 < 1 + l * u := by positivity
  set D := Real.log ((1 + l) / (1 + l * u)) with hD
  have e1 : Real.log (1 + (1 - qq l) * (Real.exp x - 1)) = x - D := by
    have hE : Real.exp x = u⁻¹ := by rw [hu, Real.exp_neg, inv_inv]
    have : 1 + (1 - qq l) * (Real.exp x - 1) = u⁻¹ * ((1 + l) / (1 + l * u))⁻¹ := by
      rw [hE, hq]; field_simp; ring
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv, ← hxu, ← hD]; ring
  rw [e1]
  -- trapezoid
  have step1 : (1 + l * (1 + u)) * D ≤ l * (1 - u) * (1 + l * (1 + u) / 2) := by
    have hz : 1 ≤ (1 + l) / (1 + l * u) := by rw [le_div_iff₀ hlu]; nlinarith
    have h := log_le_half hz
    have e : ((1 + l) / (1 + l * u) - ((1 + l) / (1 + l * u))⁻¹) / 2 =
        l * (1 - u) * (1 + l * (1 + u) / 2) / ((1 + l) * (1 + l * u)) := by field_simp; ring
    rw [← hD, e, le_div_iff₀ (by positivity)] at h
    have hD0 : 0 ≤ D := Real.log_nonneg hz
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg l) hu0.le) hD0]
  have step2 : (1 - u) * (1 + l * (1 + u) / 2) ≤ x * (u + 2 / 5) := by
    have : (1 - u) * (1 + l * (1 + u) / 2) ≤ (1 - u) * (1 + 1 / 4 * (1 + u) / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    nlinarith
  have e2 : (1 + qq l * u) * (x - D) - (1 - 2 / 5 * qq l) * x =
      (l * (x * (u + 2 / 5)) - (1 + l * (1 + u)) * D) / (1 + l) := by
    rw [hq]; field_simp; ring
  have : 0 ≤ (1 + qq l * u) * (x - D) - (1 - 2 / 5 * qq l) * x := by
    rw [e2]; exact div_nonneg (by nlinarith [mul_le_mul_of_nonneg_left step2 hl.le]) h1l.le
  linarith

/-- `(1 - q/2)(-log (1-q)) ≤ (1 - 2q/5)(1+q) log (1+q)` for `q ≤ 1/5`. -/
lemma two_logs {q : ℝ} (hq : 0 < q) (hq5 : q ≤ 1 / 5) :
    (1 - q / 2) * -Real.log (1 - q) ≤ (1 - 2 / 5 * q) * ((1 + q) * Real.log (1 + q)) := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have rem : q ^ 6 / (1 - q) ≤ 5 / 4 * q ^ 6 := by
    rw [div_le_iff₀ h1q]
    linarith [mul_nonneg (pow_nonneg hq.le 6) (show 0 ≤ 1 - 5 * q by linarith)]
  have up : -Real.log (1 - q) ≤ q + q ^ 2 / 2 + q ^ 3 / 3 + q ^ 4 / 4 + q ^ 5 / 5 + 5 / 4 * q ^ 6 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := q) (by rw [abs_of_pos hq]; linarith) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h
    rw [abs_of_pos hq] at h
    linarith [(abs_le.1 h).1]
  have lo : q - q ^ 2 / 2 + q ^ 3 / 3 - q ^ 4 / 4 + q ^ 5 / 5 - 5 / 4 * q ^ 6 ≤ Real.log (1 + q) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -q) (by rw [abs_neg, abs_of_pos hq]; linarith) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h
    rw [abs_of_pos hq] at h
    have := (abs_le.1 h).1
    have o3 : (-q) ^ 3 = -q ^ 3 := by ring
    have o5 : (-q) ^ 5 = -q ^ 5 := by ring
    rw [o3, o5] at this
    linarith
  refine (mul_le_mul_of_nonneg_left up (by linarith)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo (by linarith)) (by linarith)))
  -- the difference is `q²` times a polynomial that is at least `0 on `[0, 1/5]``
  have q0 := hq.le
  have q2 : q ^ 2 ≤ 1 / 25 := by nlinarith
  have q3 : q ^ 3 ≤ 1 / 125 := by nlinarith [mul_nonneg q0 q0]
  have q4 : q ^ 4 ≤ 1 / 625 := by nlinarith [pow_nonneg q0 3]
  have q5 : 0 ≤ q ^ 5 := by positivity
  have q6 : q ^ 6 ≤ 1 / 15625 := by nlinarith [pow_nonneg q0 2, pow_nonneg q0 4]
  have key : 0 ≤ q ^ 2 * ((1/10) + (-9/20) * q ^ 1 + (1/15) * q ^ 2 + (-19/120) * q ^ 3 + (-109/50) * q ^ 4 + (-41/200) * q ^ 5 + (1/2) * q ^ 6) := mul_nonneg (by positivity) (by nlinarith [pow_nonneg q0 2, pow_nonneg q0 3, pow_nonneg q0 4, pow_nonneg q0 6])
  linarith

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- **Vacancy for `q ≤ 1/5`**: `E t^m ≤ t^{(1 - q/2) X}` for every forest and every `A` in class L. -/
theorem vacancy_half (hG : G.IsAcyclic) {l : ℝ} (hl : 0 < l) (hq : qq l ≤ 1 / 5) {A : Finset V}
    (hA : ClassL G A) :
    ex (hc G l) (fun T => (1 - qq l) ^ mA G A T) ≤ (1 - qq l) ^ ((1 - qq l / 2) * XA G l A) := by
  have q0 := Coins.Tower.qq_pos hl
  have q1 := Coins.Tower.qq_lt_one hl
  have hl' : l ≤ 1 / 4 := by
    have h := hq
    unfold qq at h
    rw [div_le_iff₀ (by linarith)] at h
    linarith
  have h := Tree.vacancy (G := G) hG hl hA (θ := 1 - 2 / 5 * qq l) (by linarith) (by linarith) (HH_two_fifths hl hl')
  -- the coefficient of `N₃` is `(1-θ) log (1+q) + θ q/(1+q) (g₀ - g₁)`
  have hc : 0 ≤ Real.log (1 + qq l) - (1 - 2 / 5 * qq l) * (qq l / (1 + qq l)) * (2 * g1 (qq l) - g0 (qq l)) := by
    have a := root0 (q := qq l) (θ := 1 - 2 / 5 * qq l) q0 (by linarith)
    have b : 0 ≤ (1 - 2 / 5 * qq l) * (qq l / (1 + qq l)) * (g0 (qq l) - g1 (qq l)) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sub_pos.2 (S5.g1_lt_g0 q0 q1)).le
    linarith
  have hW := FPL.Coins.s3_1b G hl A hA.ind
  have hX : 0 ≤ XA G l A := Coins.Tower.ex_nonneg (Coins.Tower.law G hl) _ fun _ => Nat.cast_nonneg _
  refine h.trans ?_
  rw [Real.rpow_def_of_pos (by linarith)]
  refine Real.exp_le_exp.2 ?_
  have e : (1 - 2 / 5 * qq l) * g1 (qq l) * wt G l A =
      (1 - 2 / 5 * qq l) * ((1 + qq l) * Real.log (1 + qq l)) * XA G l A := by
    rw [hW]; unfold g1 KK; field_simp
  rw [e]
  have h1 := mul_nonneg hc (show (0 : ℝ) ≤ (N3 G : ℝ) from Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right (two_logs q0 hq) hX
  linarith

end FPL.Vac

#print axioms FPL.Vac.HH_two_fifths
#print axioms FPL.Vac.vacancy_half
