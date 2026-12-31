import FPL.Setting

/-!
# 5.4: the function `log(1+x)/x`

Monotonicity and convexity facts for `𝒦(x) = (1+x) log(1+x)/x` and the constants `g₀`, `g₁` of 5.4.

S is claimed, not established.
-/

open scoped Classical
open Set Filter Topology

namespace FPL.Vac

namespace S5

/-! ## `log (1+x) / x` -/

/-- `log(1+x)/x` is decreasing. -/
lemma log_div_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (1 + y) / y ≤ Real.log (1 + x) / x := by
  have hy : 0 < y := hx.trans_le hxy
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Ioi 0 by simp)
    (show 1 + y ∈ Ioi (0 : ℝ) by simp; linarith)
    (show 0 ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy]; exact hxy)
    (show 0 ≤ x / y by positivity) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hc
  have e : (1 - x / y) * 1 + x / y * (1 + y) = 1 + x := by field_simp; ring
  rw [e] at hc
  rw [div_le_div_iff₀ hy hx]
  have := mul_le_mul_of_nonneg_right hc hy.le
  have e2 : x / y * Real.log (1 + y) * y = x * Real.log (1 + y) := by field_simp
  rw [e2] at this
  linarith

lemma log_div_lt_one {x : ℝ} (hx : 0 < x) : Real.log (1 + x) / x < 1 := by
  rw [div_lt_one hx]
  have := Real.log_lt_sub_one_of_pos (show 0 < 1 + x by linarith) (by linarith)
  linarith

/-- `y ↦ 𝒦(e^y)`. -/
noncomputable def h (y : ℝ) : ℝ := KK (Real.exp y)

lemma hasDerivAt_h (y : ℝ) : HasDerivAt h (1 - Real.log (1 + Real.exp y) / Real.exp y) y := by
  have he := Real.hasDerivAt_exp y
  have p := Real.exp_pos y
  have h1 : HasDerivAt (fun y => 1 + Real.exp y) (Real.exp y) y := he.const_add 1
  have h2 := h1.log (by linarith : (1 + Real.exp y) ≠ 0)
  have h3 := (h1.mul h2).div he p.ne'
  refine h3.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

lemma deriv_h : deriv h = fun y => 1 - Real.log (1 + Real.exp y) / Real.exp y :=
  funext fun y => (hasDerivAt_h y).deriv

lemma h_strictMono : StrictMono h :=
  strictMono_of_deriv_pos fun y => by
    rw [deriv_h]; exact sub_pos.2 (log_div_lt_one (Real.exp_pos y))

lemma h_convex : ConvexOn ℝ univ h := by
  refine Monotone.convexOn_univ_of_deriv (fun y => (hasDerivAt_h y).differentiableAt) ?_
  rw [deriv_h]
  intro a b hab
  exact sub_le_sub_left (log_div_anti (Real.exp_pos a) (Real.exp_le_exp.2 hab)) 1

variable {q : ℝ}

lemma arg_eq (h0 : 0 < q) (h1 : q < 1) (s : ℝ) :
    KK (q / (1 - q) * (1 - q) ^ s) = h (Real.log (q / (1 - q)) + s * Real.log (1 - q)) := by
  have ht : 0 < 1 - q := by linarith
  unfold h
  rw [Real.exp_add, Real.exp_log (by positivity), Real.rpow_def_of_pos ht, mul_comm s]

lemma part_a (h0 : 0 < q) (h1 : q < 1) :
    StrictAntiOn (fun s : ℝ => KK (q / (1 - q) * (1 - q) ^ s)) (Ici 0) ∧
      ConvexOn ℝ (Ici 0) (fun s : ℝ => KK (q / (1 - q) * (1 - q) ^ s)) := by
  have hl : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  constructor
  · intro a _ b _ hab
    simp only [arg_eq h0 h1]
    exact h_strictMono (by nlinarith)
  · refine ⟨convex_Ici 0, fun a _ b _ u v hu hv huv => ?_⟩
    simp only [arg_eq h0 h1, smul_eq_mul]
    have := h_convex.2 (mem_univ (Real.log (q / (1 - q)) + a * Real.log (1 - q)))
      (mem_univ (Real.log (q / (1 - q)) + b * Real.log (1 - q))) hu hv huv
    simp only [smul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    have : v = 1 - u := by linarith
    subst this; ring

lemma g0_eq (h0 : 0 < q) (h1 : q < 1) : KK (q / (1 - q) * (1 - q) ^ (0 : ℝ)) = g0 q := by
  have ht : 0 < 1 - q := by linarith
  have e : 1 + q / (1 - q) = (1 - q)⁻¹ := by field_simp; ring
  unfold KK g0
  rw [Real.rpow_zero, mul_one, e, Real.log_inv]
  field_simp

lemma g1_eq (h1 : q < 1) : KK (q / (1 - q) * (1 - q) ^ (1 : ℝ)) = g1 q := by
  have ht : 0 < 1 - q := by linarith
  rw [Real.rpow_one, div_mul_cancel₀ _ ht.ne']; rfl

/-- `g₁ < g₀`. -/
lemma g1_lt_g0 (h0 : 0 < q) (h1 : q < 1) : g1 q < g0 q := by
  rw [← g0_eq h0 h1, ← g1_eq h1]
  exact (part_a h0 h1).1 (by simp) (by simp) one_pos

end S5

end FPL.Vac
