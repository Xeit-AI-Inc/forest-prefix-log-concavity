import FPL.Coin.Pointwise

/-!
# 6.3: the exponential term of the coin step

`tail_low`: `(Λ(W) + W)·e^{-(3/10)V} ≤ 29/100` for `V ≥ 40`, `W ≥ 40`, `W ≤ V + 1/2`.  The coin step 6.3
(`FPL.Coin.coin_step`) uses it.

S is claimed, not established.
-/

namespace FPL.Coin

open Real

/-- The exponential term for the split `3/5`. -/
lemma tail_low {V W : ℝ} (hV : 40 ≤ V) (hW : 40 ≤ W) (hWV : W ≤ V + 1 / 2) :
    (Lam W + W) * exp (-(3 / 10) * V) ≤ 29 / 100 := by
  have W0 : 0 < W := by linarith
  have sW : 6 ≤ √W := by
    rw [show (6 : ℝ) = √(6 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by linarith)
  have c : √(2 * π * exp 1) ≤ 4.14 := by
    rw [show (4.14 : ℝ) = √(4.14 ^ 2) by rw [sqrt_sq (by norm_num)]]
    refine sqrt_le_sqrt ?_
    have a := pi_lt_d4
    have b := exp_one_lt_d9
    have : π * exp 1 ≤ 3.1416 * 2.7182818286 :=
      mul_le_mul a.le b.le (exp_pos _).le (by norm_num)
    nlinarith
  have big : Lam W + W ≤ 4.2 * (W ^ 2 * √W) := by
    have p : W ≤ 0.005 * (W ^ 2 * √W) := by
      have h1 : W * (40 * 6) ≤ W * (W * √W) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hW sW (by norm_num) W0.le) W0.le
      have h2 : W * (W * √W) = W ^ 2 * √W := by ring
      nlinarith
    have q : Lam W ≤ 4.14 * (W ^ 2 * √W) := by
      unfold Lam
      exact mul_le_mul_of_nonneg_right c (by positivity)
    have : 0 ≤ W ^ 2 * √W := by positivity
    linarith
  have power : W ^ 2 * √W = exp (5 / 2 * log W) := by
    have e1 : √W = exp (log W / 2) := by rw [← log_sqrt W0.le, exp_log (sqrt_pos.2 W0)]
    have e2 : W ^ 2 = exp (2 * log W) := by rw [two_mul, exp_add, exp_log W0, sq]
    rw [e1, e2, ← exp_add]; congr 1; ring
  have e1 := exp_one_gt_d9
  have l405 : log 40.5 ≤ 3.71 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have e : (3.71 : ℝ) = 1 + 1 + 1 + 0.71 := by norm_num
    rw [e, exp_add, exp_add, exp_add]
    have a : (2.0322 : ℝ) ≤ exp 0.71 := by
      have := sum_le_exp_of_nonneg (x := (0.71 : ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
      linarith
    have b : (2.718 : ℝ) ≤ exp 1 := by linarith
    calc (40.5 : ℝ) ≤ 2.718 * 2.718 * 2.718 * 2.0322 := by norm_num
      _ ≤ exp 1 * exp 1 * exp 1 * exp 0.71 := by gcongr
  have lW : log W ≤ 3.71 + (W / 40.5 - 1) := by
    have := log_le_sub_one_of_pos (show 0 < W / 40.5 by positivity)
    rw [log_div W0.ne' (by norm_num)] at this
    linarith
  have expo : 5 / 2 * log W + -(3 / 10) * V ≤ -2.72 := by
    have : W / 40.5 ≤ (V + 1 / 2) / 40.5 := by gcongr
    have : (V + 1 / 2) / 40.5 = V / 40.5 + 1 / 81 := by ring
    have : V / 40.5 = V * (2 / 81) := by ring
    linarith
  have small : exp (-2.72) ≤ 1 / 15 := by
    have a : (15 : ℝ) ≤ exp 2.72 := by
      have e : (2.72 : ℝ) = 1 + 1 + 0.72 := by norm_num
      rw [e, exp_add, exp_add]
      have b : (2.718 : ℝ) ≤ exp 1 := by linarith
      have c' : (2.04 : ℝ) ≤ exp 0.72 := by
        have := sum_le_exp_of_nonneg (x := (0.72 : ℝ)) (by norm_num) 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
        linarith
      calc (15 : ℝ) ≤ 2.718 * 2.718 * 2.04 := by norm_num
        _ ≤ exp 1 * exp 1 * exp 0.72 := by gcongr
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) a
  calc (Lam W + W) * exp (-(3 / 10) * V)
      ≤ 4.2 * (W ^ 2 * √W) * exp (-(3 / 10) * V) :=
        mul_le_mul_of_nonneg_right big (exp_pos _).le
    _ = 4.2 * exp (5 / 2 * log W + -(3 / 10) * V) := by rw [power, mul_assoc, ← exp_add]
    _ ≤ 4.2 * exp (-2.72) := mul_le_mul_of_nonneg_left (exp_le_exp.2 expo) (by norm_num)
    _ ≤ 4.2 * (1 / 15) := mul_le_mul_of_nonneg_left small (by norm_num)
    _ ≤ 29 / 100 := by norm_num

end FPL.Coin

#print axioms FPL.Coin.tail_low
