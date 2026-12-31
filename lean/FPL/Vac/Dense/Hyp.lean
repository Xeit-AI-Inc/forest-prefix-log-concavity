import FPL.Vac.Basic

/-!
# 5.5: the hypothesis (H) of the vacancy theorem, proved by hand

`q = λ/(1+λ)`, `t = 1 - q`.  (H) with the number `θ` says `θ x ≤ (1 + q e^{-x}) log (1 + t (e^x - 1))` for `x ≥ 0`.
With `s = 1 + t (e^x - 1)` the right side has the derivative `1 - q²/s - q t log s / (s - q)`; so it is enough that
this is at least `θ` for all `s ≥ 1` (`hyp_of_slope`).  Then one rational bound for `log s` leaves a polynomial.

The closed `θ` of 5.5(c) is in `FPL/Vac/Dense/Closed.lean`.  S is claimed, not established.
-/

namespace FPL.Vac

open Real FPL

/-- **(H) from the slope.** -/
theorem hyp_of_slope {l θ : ℝ} (hl : 0 < l)
    (H : ∀ s : ℝ, 1 ≤ s → θ ≤ 1 - qq l ^ 2 / s - qq l * (1 - qq l) * log s / (s - qq l)) : Hyp l θ := by
  have q0 : 0 < qq l := by unfold qq; positivity
  have q1 : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
  set q := qq l with hq
  have t0 : 0 < 1 - q := by linarith
  set sf : ℝ → ℝ := fun x => 1 + (1 - q) * (exp x - 1) with hsf
  have s1 : ∀ x : ℝ, 0 ≤ x → 1 ≤ sf x := by
    intro x hx
    have := one_le_exp hx
    have : 0 ≤ (1 - q) * (exp x - 1) := mul_nonneg t0.le (by linarith)
    simp only [hsf]; linarith
  let F : ℝ → ℝ := fun x => (1 + q * exp (-x)) * log (sf x) - θ * x
  have der : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt F (1 - q ^ 2 / sf x - q * (1 - q) * log (sf x) / (sf x - q) - θ) x := by
    intro x hx
    have hs : sf x ≠ 0 := by have := s1 x hx; linarith
    have hsq : sf x - q = (1 - q) * exp x := by simp only [hsf]; ring
    have a : HasDerivAt (fun x : ℝ => 1 + q * exp (-x)) (q * (exp (-x) * -1)) x :=
      (((hasDerivAt_neg x).exp).const_mul q).const_add 1
    have b : HasDerivAt sf ((1 - q) * exp x) x := (((hasDerivAt_exp x).sub_const 1).const_mul (1 - q)).const_add 1
    have c : HasDerivAt (fun x => θ * x) (θ * 1) x := (hasDerivAt_id x).const_mul θ
    refine ((a.mul (b.log hs)).sub c).congr_deriv ?_
    have hE : exp (-x) = (1 - q) / (sf x - q) := by
      rw [hsq, exp_neg]; field_simp
    have hsq0 : sf x - q ≠ 0 := by rw [hsq]; exact (mul_pos t0 (exp_pos x)).ne'
    rw [hE, ← hsq]
    field_simp
    ring
  have mono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => 1 - q ^ 2 / sf x - q * (1 - q) * log (sf x) / (sf x - q) - θ)
      (convex_Ici 0) (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset (s := Set.Ici (0 : ℝ)) hx)).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have := H (sf x) (s1 x (le_of_lt hx))
    linarith
  intro x hx
  have h := mono Set.self_mem_Ici hx hx
  have e : F 0 = 0 := by simp [F, hsf]
  rw [e] at h
  have : 0 ≤ (1 + q * exp (-x)) * log (sf x) - θ * x := h
  linarith

/-! ## The sharp form: `θ = c (1 - q²)`

Here `log s` needs a closer rational bound (Padé [3/2]), and the polynomial is a quartic. -/

end FPL.Vac

#print axioms FPL.Vac.hyp_of_slope
