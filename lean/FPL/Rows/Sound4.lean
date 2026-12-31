import FPL.Rows.Sound3

/-!
# 7.2 (checker): soundness of the checker on cells

The lemmas that join the soundness of one cell to the certificates of `FPL/Rows/Check.lean`.

S is claimed, not established.
-/

namespace FPL.Rows
open FPL

/-! ## Rows -/

lemma expUp_ge {z : ℚ} (hz : 0 ≤ z) : Real.exp (-(z : ℝ)) ≤ ((expUp z : ℚ) : ℝ) := by
  unfold expUp
  simp only
  set n := ⌊z⌋.toNat with hn
  have hn' : ((n : ℕ) : ℝ) ≤ (z : ℝ) := floor_toNat hz
  set y : ℝ := (z : ℝ) - n with hy
  have hy0 : 0 ≤ y := by linarith
  have e : Real.exp (-(z : ℝ)) = Real.exp (-1) ^ n * (Real.exp y)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; congr 1; rw [hy]; ring
  have hs := Real.sum_le_exp_of_nonneg hy0 14
  have hpos : 0 < ∑ k ∈ Finset.range 14, y ^ k / (k.factorial : ℝ) := by
    rw [Finset.sum_range_succ']; have : 0 ≤ ∑ k ∈ Finset.range 13, y ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      Finset.sum_nonneg fun k _ => by positivity
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith
  have h1 : Real.exp (-1) ≤ 3678794412 / 10000000000 := by have := Real.exp_neg_one_lt_d9; norm_num at this ⊢; linarith
  rw [e]
  push_cast
  rw [← hy, div_eq_mul_inv ((3678794412 / 10000000000 : ℝ) ^ n)]
  have h2 := inv_anti₀ hpos hs
  have h3 : Real.exp (-1) ^ n ≤ (3678794412 / 10000000000 : ℝ) ^ n := by
    have := (Real.exp_pos (-1)).le; gcongr
  exact mul_le_mul h3 h2 (by positivity) (by positivity)

lemma Q1of_le (i : ℕ) : ((Q1of i : ℕ) / 2 ^ 30 : ℝ) ≤ ((qL i : ℚ) : ℝ) := by
  have h := floor_toNat (x := (i / (100 + i) : ℚ) * 2 ^ 30) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_); unfold qL; push_cast; ring

lemma le_Q2of (i : ℕ) : ((qR i : ℚ) : ℝ) ≤ ((Q2of i : ℕ) / 2 ^ 30 : ℝ) := by
  have h := ceil_toNat (((i + 1) / (101 + i) : ℚ) * 2 ^ 30)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h; unfold qR; push_cast; ring

lemma dn60_le (x : ℚ) : ((dn60 x : ℚ) : ℝ) ≤ (x : ℝ) := by
  have h : dn60 x ≤ x := by unfold dn60; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
  exact_mod_cast h

end FPL.Rows
