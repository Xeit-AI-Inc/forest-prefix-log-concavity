import FPL.Coin.LowStep

/-!
# 6.3 and 6.4: the coin step

One coin step 6.3 (`coin_step`) from the pointwise inequality at the level of means, and its two uses 6.4 (low) and
6.4 (dense).

S is claimed, not established.
-/

namespace FPL.Coin
open Real
variable {Ω : Type*} [Fintype Ω]

/-- **[6.3] Coin step.** `E e = 0`, `V ≥ 40`, `ρ₀` and `Γ` as in 6.2, `cX ≥ Γ`, `E e² + cκ Var m + 3 ≤ V + 2κ`,
`E t^m ≤ exp(-aX)` and `a ≥ ρ₀ℓ + (3/10)κ` give `E K(m,d) > 0`.
**Coin step.** `V ≥ 40`, `cX ≥ Γ`, `E e² + cκ Var m + 3 ≤ V + 2κ`, `E t^m ≤ exp(-aX)`, `a ≥ ρ₀ℓ + (3/10)κ`. -/
theorem coin_step (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
    (m : Ω → ℕ) (d : Ω → ℤ) {q X c a ρ₀ Γ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (h14 : 1 / 4 ≤ ρ₀) (h35 : ρ₀ ≤ 3 / 5) (hΓ : 20 ≤ Γ) (h30 : ρ₀ < 3 / 5 → 30 ≤ Γ)
    (hX : ∑ ω, P ω * m ω = X) (he : ∑ ω, P ω * (d ω - q * m ω) = 0)
    (hV : 40 ≤ q * (1 - q) * X) (hc : Γ ≤ c * X)
    (hbud : ∑ ω, P ω * (d ω - q * m ω) ^ 2 + c * (q * (1 - q)) * ∑ ω, P ω * ((m ω : ℝ) - X) ^ 2 + 3
      ≤ q * (1 - q) * X + 2 * (q * (1 - q)))
    (hvac : ∑ ω, P ω * (1 - q) ^ (m ω) ≤ exp (-(a * X)))
    (ha : ρ₀ * -log (1 - q) + 3 / 10 * (q * (1 - q)) ≤ a) :
    0 < ∑ ω, P ω * K q (m ω) (d ω) := by
  set κ := q * (1 - q) with hκ
  set W := κ * (X + 2) with hWd
  have h1q : 0 < 1 - q := by linarith
  have hκ0 : 0 < κ := mul_pos hq0 h1q
  have hκ4 : κ ≤ 1 / 4 := by rw [hκ]; nlinarith [sq_nonneg (q - 1 / 2)]
  have X0 : 0 < X := by
    by_contra h
    have : κ * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ0.le (by linarith)
    linarith
  have c0 : 0 ≤ c := by
    by_contra h
    have : c * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) X0.le
    linarith
  have Wv : W = κ * X + 2 * κ := by rw [hWd]; ring
  have W40 : 40 ≤ W := by linarith
  have WV : W ≤ κ * X + 1 / 2 := by linarith
  have c2 : Γ ≤ c * (X + 2) := by
    have : c * (X + 2) = c * X + 2 * c := by ring
    linarith
  have Lpos : 0 < Lam W := by
    unfold Lam
    have : 0 < W := by linarith
    positivity
  set J := (Lam W + W) with hJ
  have J0 : 0 ≤ J := by linarith
  have pw : ∀ ω, κ * m ω - (d ω - q * m ω) ^ 2 - (1 - 2 * q) * (d ω - q * m ω)
        - c * κ * ((m ω : ℝ) - X) ^ 2 - J * (1 - q) ^ ((m ω : ℝ) + 2 - ρ₀ * (X + 2)) - (27 / 10 - 2 * κ)
      ≤ Lam W * K q (m ω) (d ω) := fun ω => by
    have h := pointwise (q := q) (X := X) (c := c) hq0 hq1 W40 h14 h35 hΓ h30 c2 (m ω) (d ω)
    have e : q * (1 - q) * ((m ω : ℝ) + 2) - (((d ω : ℝ) + 1) - ((m ω : ℝ) + 2) * q) ^ 2
        + (1 - 2 * q) * (((d ω : ℝ) + 1) - ((m ω : ℝ) + 2) * q)
        = q * (1 - q) * m ω - (d ω - q * m ω) ^ 2 - (1 - 2 * q) * (d ω - q * m ω) + 2 * (q * (1 - q)) := by ring
    rw [e] at h
    simp only [← hκ, ← hWd, ← hJ] at h
    linarith
  have mean := Finset.sum_le_sum (s := Finset.univ) fun ω _ => mul_le_mul_of_nonneg_left (pw ω) (hP ω)
  set Jm := ∑ ω, P ω * (1 - q) ^ ((m ω : ℝ) + 2 - ρ₀ * (X + 2)) with hJm
  have lhs : ∑ ω, P ω * (κ * m ω - (d ω - q * m ω) ^ 2 - (1 - 2 * q) * (d ω - q * m ω)
        - c * κ * ((m ω : ℝ) - X) ^ 2 - J * (1 - q) ^ ((m ω : ℝ) + 2 - ρ₀ * (X + 2)) - (27 / 10 - 2 * κ))
      = κ * X - ∑ ω, P ω * (d ω - q * m ω) ^ 2 - c * κ * ∑ ω, P ω * ((m ω : ℝ) - X) ^ 2 - J * Jm
        - (27 / 10 - 2 * κ) := by
    have e : ∀ ω, P ω * (κ * m ω - (d ω - q * m ω) ^ 2 - (1 - 2 * q) * (d ω - q * m ω)
          - c * κ * ((m ω : ℝ) - X) ^ 2 - J * (1 - q) ^ ((m ω : ℝ) + 2 - ρ₀ * (X + 2)) - (27 / 10 - 2 * κ))
        = κ * (P ω * m ω) - (1 - 2 * q) * (P ω * (d ω - q * m ω))
          - P ω * (d ω - q * m ω) ^ 2 - c * κ * (P ω * ((m ω : ℝ) - X) ^ 2)
          - J * (P ω * (1 - q) ^ ((m ω : ℝ) + 2 - ρ₀ * (X + 2))) - (27 / 10 - 2 * κ) * P ω := fun ω => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hX, he, h1, ← hJm]; ring
  have rhs : ∑ ω, P ω * (Lam W * K q (m ω) (d ω)) = Lam W * ∑ ω, P ω * K q (m ω) (d ω) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
  rw [lhs, rhs] at mean
  have lg : log (1 - q) ≤ 0 := log_nonpos h1q.le (by linarith)
  have JmB : Jm ≤ exp (-(3 / 10) * (κ * X)) := by
    have e : ∀ ω, P ω * (1 - q) ^ ((m ω : ℝ) + 2 - ρ₀ * (X + 2))
        = (P ω * (1 - q) ^ (m ω)) * (1 - q) ^ (2 - 2 * ρ₀ - ρ₀ * X) := fun ω => by
      rw [mul_assoc, ← rpow_natCast, ← rpow_add h1q]; congr 2; ring
    have f : (1 - q) ^ (2 - 2 * ρ₀ - ρ₀ * X) ≤ exp (ρ₀ * -log (1 - q) * X) := by
      rw [rpow_def_of_pos h1q]
      refine exp_le_exp.2 ?_
      have := mul_nonneg (neg_nonneg.2 lg) (show 0 ≤ 2 - 2 * ρ₀ by linarith)
      linarith
    rw [hJm]; simp only [e]; rw [← Finset.sum_mul]
    refine (mul_le_mul hvac f (rpow_nonneg h1q.le _) (exp_pos _).le).trans ?_
    rw [← exp_add]; refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right ha X0.le
    linarith
  have JJ : J * Jm ≤ 29 / 100 :=
    (mul_le_mul_of_nonneg_left JmB J0).trans (tail_low hV W40 WV)
  have pos : 0 < Lam W * ∑ ω, P ω * K q (m ω) (d ω) := by linarith
  exact pos_of_mul_pos_right pos Lpos.le

/-- **[6.4] (low).** `E e = 0`, `V ≥ 40`, `E e² + 3 + 18κ ≤ V`, `Var m ≤ X`, `E t^m ≤ exp(-aX)` and
`a ≥ (3/5)ℓ + (3/10)κ` give `E K(m,d) > 0` (6.3 with `ρ₀ = 3/5`, `Γ = 20`, `c = 20/X`).
6.4 (low) with the room `3 + 18κ`: the spare `2κ` is not thrown away. -/
theorem coin_low (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
    (m : Ω → ℕ) (d : Ω → ℤ) {q X a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hX : ∑ ω, P ω * m ω = X) (he : ∑ ω, P ω * (d ω - q * m ω) = 0)
    (hV : 40 ≤ q * (1 - q) * X)
    (hθ : ∑ ω, P ω * (d ω - q * m ω) ^ 2 + (3 + 18 * (q * (1 - q))) ≤ q * (1 - q) * X)
    (hω : ∑ ω, P ω * ((m ω : ℝ) - X) ^ 2 ≤ X)
    (hvac : ∑ ω, P ω * (1 - q) ^ (m ω) ≤ exp (-(a * X)))
    (ha : 3 / 5 * -log (1 - q) + 3 / 10 * (q * (1 - q)) ≤ a) :
    0 < ∑ ω, P ω * K q (m ω) (d ω) := by
  have h1q : 0 < 1 - q := by linarith
  have κ0 : 0 < q * (1 - q) := mul_pos hq0 h1q
  have X0 : 0 < X := pos_of_mul_pos_right (by linarith : 0 < q * (1 - q) * X) κ0.le
  refine coin_step P hP h1 m d (c := 20 / X) (a := a) (ρ₀ := 3 / 5) (Γ := 20) hq0 hq1
    (by norm_num) le_rfl le_rfl (fun h => absurd h (lt_irrefl _)) hX he hV
    (by rw [div_mul_cancel₀ _ X0.ne']) ?_ hvac ha
  have h := mul_le_mul_of_nonneg_left hω (show 0 ≤ 20 / X * (q * (1 - q)) by positivity)
  have e : 20 / X * (q * (1 - q)) * X = 20 * (q * (1 - q)) := by field_simp
  linarith

/-- **[6.4] (dense).** `E e = 0`, `V ≥ 40`, `E e² + (κ/5) Var m ≤ B·V` with `B ≤ 37/40` (the text asks
`B ≤ 7/8`), `E t^m ≤ exp(-aX)` and `a ≥ ℓ/4 + (3/10)κ` give `E K(m,d) > 0` (6.3 with `ρ₀ = 1/4`, `Γ = 30`, `c = 1/5`).
The statement of `FPL.Coin.coin_dense`, with `37/40` in place of `7/8`. -/
theorem coin_dense (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
    (m : Ω → ℕ) (d : Ω → ℤ) {q X B a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hX : ∑ ω, P ω * m ω = X) (he : ∑ ω, P ω * (d ω - q * m ω) = 0)
    (hV : 40 ≤ q * (1 - q) * X)
    (hjoint : ∑ ω, P ω * ((d ω - q * m ω) ^ 2 + 1 / 5 * (q * (1 - q)) * ((m ω : ℝ) - X) ^ 2)
      ≤ B * (q * (1 - q) * X))
    (hB : B ≤ 37 / 40)
    (hvac : ∑ ω, P ω * (1 - q) ^ (m ω) ≤ exp (-(a * X)))
    (ha : 1 / 4 * -log (1 - q) + 3 / 10 * (q * (1 - q)) ≤ a) :
    0 < ∑ ω, P ω * K q (m ω) (d ω) := by
  have κ0 : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have κ4 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have X160 : 160 ≤ X := by
    by_contra h
    have : q * (1 - q) * X < q * (1 - q) * 160 := mul_lt_mul_of_pos_left (by linarith) κ0
    linarith
  refine coin_step P hP h1 m d (c := 1 / 5) (a := a) (ρ₀ := 1 / 4) (Γ := 30) hq0 hq1
    le_rfl (by norm_num) (by norm_num) (fun _ => le_rfl) hX he hV (by linarith) ?_ hvac ha
  have e : ∑ ω, P ω * ((d ω - q * m ω) ^ 2 + 1 / 5 * (q * (1 - q)) * ((m ω : ℝ) - X) ^ 2)
      = ∑ ω, P ω * (d ω - q * m ω) ^ 2 + 1 / 5 * (q * (1 - q)) * ∑ ω, P ω * ((m ω : ℝ) - X) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at hjoint
  have := mul_le_mul_of_nonneg_right hB (by linarith : (0:ℝ) ≤ q * (1 - q) * X)
  linarith

end FPL.Coin

#print axioms FPL.Coin.coin_step
#print axioms FPL.Coin.coin_low
#print axioms FPL.Coin.coin_dense
