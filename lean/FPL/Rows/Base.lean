import FPL.Rows.Defs

/-!
# 7.1: means on a finite law

Elementary facts on the mean and variance of a finite law, used by the row lemma.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Rows.Av

variable {Ω : Type} [Fintype Ω] {P : Ω → ℝ}

lemma ex_add (f g : Ω → ℝ) : ex P (fun x => f x + g x) = ex P f + ex P g := by
  simp only [ex, mul_add, sum_add_distrib]

lemma ex_sub (f g : Ω → ℝ) : ex P (fun x => f x - g x) = ex P f - ex P g := by
  simp only [ex, mul_sub, sum_sub_distrib]

lemma ex_mul (c : ℝ) (f : Ω → ℝ) : ex P (fun x => c * f x) = c * ex P f := by
  simp only [ex, mul_sum]; exact sum_congr rfl fun x _ => by ring

lemma ex_const (hP : IsLaw P) (c : ℝ) : ex P (fun _ => c) = c := by
  simp only [ex, ← sum_mul, hP.sum_one, one_mul]

lemma ex_mono (hP : IsLaw P) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : ex P f ≤ ex P g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hP.nonneg x)

lemma ex_nonneg (hP : IsLaw P) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ ex P f :=
  sum_nonneg fun x _ => mul_nonneg (hP.nonneg x) (h x)

lemma ex_congr {f g : Ω → ℝ} (h : ∀ x, f x = g x) : ex P f = ex P g :=
  congrArg _ (funext h)

/-- `E (f - c)² = Var f + (E f - c)²`. -/
lemma ex_sq_sub (hP : IsLaw P) (f : Ω → ℝ) (c : ℝ) :
    ex P (fun x => (f x - c) ^ 2) = var P f + (ex P f - c) ^ 2 := by
  have h1 : ex P (fun x => (f x - c) ^ 2) = ex P (fun x => f x ^ 2) - 2 * c * ex P f + c ^ 2 := by
    rw [ex_congr (g := fun x => f x ^ 2 - (2 * c) * f x + c ^ 2) fun x => by ring, ex_add, ex_sub, ex_mul,
      ex_const hP]
  have h2 : var P f = ex P (fun x => f x ^ 2) - ex P f ^ 2 := by
    unfold var cov
    rw [ex_congr (g := fun x => f x ^ 2 - (2 * ex P f) * f x + ex P f ^ 2) fun x => by ring, ex_add, ex_sub,
      ex_mul, ex_const hP]
    ring
  rw [h1, h2]; ring

end FPL.Rows.Av
