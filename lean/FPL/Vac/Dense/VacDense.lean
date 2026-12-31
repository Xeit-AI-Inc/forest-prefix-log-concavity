import FPL.Vac.Dense.Hyp
import FPL.Situation

/-!
# What the parts of 5.5 share: the two exponents and bounds of logarithms

`q = λ/(1+λ)`, `X = E m`.  No table and no search.

* `vacancy_exp`: the vacancy theorem 5.4 read with `W = qX`.
* `log_lower`, `log_upper`: rational bounds of a logarithm from partial sums.

5.5(b), what the coin step asks of the exponent of 5.5(c), is in `FPL/Vac/Dense/Closed.lean`.

S is claimed, not established.
-/

namespace FPL.Vac

open Real Finset FPL

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The exponent per unit of `X`: `θ (1+q) log(1+q)`. -/
noncomputable def aex (θ q : ℝ) : ℝ := θ * ((1 + q) * log (1 + q))

/-- The exponent per component with three or more vertices. -/
noncomputable def cex (θ q : ℝ) : ℝ := log (1 + q) - θ * (q / (1 + q)) * (2 * g1 q - g0 q)

/-- **[5.4] Vacancy theorem**, in the form with `W = qX` and `c ≥ 0`: if `0 ≤ θ′ ≤ 1` satisfies (H), then
`E t^m ≤ exp(-θ′(1+q)log(1+q)·X - c·N₃)` with `c = c(θ′, q) ≥ 0`, for every forest and every `A` in class L.
**[5.4] with `W = qX`**, and the coefficient of `N₃` is nonnegative. -/
theorem vacancy_exp (hG : G.IsAcyclic) {l θ : ℝ} (hl : 0 < l) {A : Finset V} (hA : ClassL G A)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hH : Hyp l θ) :
    ex (hc G l) (fun T => (1 - qq l) ^ mA G A T) ≤
        exp (-(aex θ (qq l) * XA G l A) - cex θ (qq l) * N3 G) ∧ 0 ≤ cex θ (qq l) := by
  have q0 : 0 < qq l := by unfold qq; positivity
  have q1 : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
  constructor
  · have h := Vac.vacancy (G := G) hG hl hA h0 h1 hH
    have hW := FPL.Coins.s3_1b G hl A hA.ind
    have e : θ * g1 (qq l) * wt G l A = aex θ (qq l) * XA G l A := by
      rw [hW]; unfold aex g1 KK; field_simp
    rw [e] at h
    exact h
  · have a := FPL.Vac.Tree.root0 (q := qq l) (θ := θ) q0 h1
    have b : 0 ≤ θ * (qq l / (1 + qq l)) * (g0 (qq l) - g1 (qq l)) :=
      mul_nonneg (mul_nonneg h0 (by positivity)) (sub_pos.2 (FPL.Vac.S5.g1_lt_g0 q0 q1)).le
    unfold cex
    linarith

/-! ## Bounds of logarithms, and the range of `q` -/

/-- `log((1+y)/(1-y)) ≥ 2 Σ y^(2k+1)/(2k+1)`. -/
lemma log_lower {y r : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ)
    (h : r ≤ 2 * ∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) : r ≤ log ((1 + y) / (1 - y)) := by
  have := Real.sum_range_le_log_div hy0 hy1 n
  linarith

lemma log_upper {y r : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ)
    (h : 2 * ((∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) + y ^ (2 * n + 1) / (1 - y ^ 2)) ≤ r) :
    log ((1 + y) / (1 - y)) ≤ r := by
  have := Real.log_div_le_sum_range_add hy0 hy1 n
  linarith

/-- `q ∈ [1/5, 271/371]` for `λ ∈ [1/4, 2.71]`. -/
lemma q_range {l : ℝ} (h1 : 1 / 4 ≤ l) (h2 : l ≤ 271 / 100) : 1 / 5 ≤ qq l ∧ qq l ≤ 271 / 371 := by
  have p : (0 : ℝ) < 1 + l := by linarith
  unfold qq
  constructor
  · rw [div_le_div_iff₀ (by norm_num) p]; linarith
  · rw [div_le_div_iff₀ p (by norm_num)]; linarith

lemma log_one_sub_q {l : ℝ} (hl : 0 < l) : log (1 - qq l) = -log (1 + l) := by
  rw [one_sub_q hl, one_div, log_inv]

end FPL.Vac

/-! ## 5.5(b) -/

#print axioms FPL.Vac.vacancy_exp
#print axioms FPL.Vac.vacancy_exp
