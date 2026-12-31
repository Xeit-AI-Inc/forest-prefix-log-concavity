import FPL.Coins.Base
import FPL.Vac.S5

/-!
# 5.4: one-variable inequalities

`λ = l`, `q = λ/(1+λ)`, `t = 1-q = 1/(1+λ)`.  The condition on `θ` used throughout is
`(H)  θ L ≤ (1 + q e^{-L}) log (1 + t (e^L - 1))` for every `L ≥ 0`, together with `0 ≤ θ ≤ 1`.

S is claimed, not established.
-/

open scoped Classical

namespace FPL.Vac.Tree

/-- `1 - 1/x ≤ log x`. -/
lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at this
  rw [one_div]; linarith

/-- The condition on `θ`. -/
def HH (l θ : ℝ) : Prop := ∀ L : ℝ, 0 ≤ L →
  θ * L ≤ (1 + qq l * Real.exp (-L)) * Real.log (1 + (1 - qq l) * (Real.exp L - 1))

/-- The loss of a vertex `v ∉ A` pays `θ (1-p_v) Λ_v`. Here `y = y_v`, `L = Λ_v`, and the marginal enters through
`(1-p) (1+λ+ρ) ≤ 1+λ`, `ρ = y e^{-L}`. -/
lemma vertex {l θ y L p : ℝ} (hl : 0 < l) (hθ : 0 ≤ θ) (H : HH l θ) (hy : 0 ≤ y) (hyl : y ≤ l) (hL : 0 ≤ L)
    (hp : (1 - p) * (1 + l + y * Real.exp (-L)) ≤ 1 + l) :
    θ * ((1 - p) * L) ≤ L + Real.log (1 + y * Real.exp (-L)) - Real.log (1 + y) := by
  have hz : 0 < Real.exp (-L) := Real.exp_pos _
  have hE1 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hzE : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
  have h1 := H L hL
  have hq : qq l = l / (1 + l) := rfl
  have ht : 1 - qq l = 1 / (1 + l) := Coins.Tower.one_sub_qq hl
  have e1 : 1 + (1 - qq l) * (Real.exp L - 1) = (Real.exp L + l) / (1 + l) := by
    rw [ht]; field_simp; ring
  have e2 : L + Real.log (1 + y * Real.exp (-L)) - Real.log (1 + y) = Real.log ((Real.exp L + y) / (1 + y)) := by
    rw [Real.log_div (by positivity) (by positivity)]
    have : Real.exp L + y = Real.exp L * (1 + y * Real.exp (-L)) := by
      linear_combination (-y) * hzE
    rw [this, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  rw [e1] at h1
  rw [e2]
  generalize Real.exp L = E at *
  generalize Real.exp (-L) = z at *
  have hEp : 0 < E := by linarith
  -- comparison of `y` with `λ`
  have c1 : (E - 1) * (l - y) / ((E + y) * (1 + l)) ≤
      Real.log ((E + y) / (1 + y)) - Real.log ((E + l) / (1 + l)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine le_trans (le_of_eq ?_) (one_sub_inv_le_log (by positivity))
    field_simp; ring
  have c2 : Real.log ((E + l) / (1 + l)) ≤ (E - 1) / (1 + l) := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have c3 : 0 ≤ Real.log ((E + l) / (1 + l)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  generalize Real.log ((E + l) / (1 + l)) = Ll at *
  generalize Real.log ((E + y) / (1 + y)) = Ly at *
  -- `h(y) ≥ h(λ)`
  have c4 : (1 + qq l * z) * Ll ≤ (1 + y * z / (1 + l)) * Ly := by
    have hw : 0 ≤ (E - 1) * (l - y) := mul_nonneg (by linarith) (by linarith)
    have d1 : (1 + y * z / (1 + l)) * ((E - 1) * (l - y) / ((E + y) * (1 + l))) ≤
        (1 + y * z / (1 + l)) * (Ly - Ll) := mul_le_mul_of_nonneg_left c1 (by positivity)
    have d2 : (l - y) * z / (1 + l) * Ll ≤ (l - y) * z / (1 + l) * ((E - 1) / (1 + l)) :=
      mul_le_mul_of_nonneg_left c2 (div_nonneg (mul_nonneg (by linarith) hz.le) (by positivity))
    have d3 : (l - y) * z / (1 + l) * ((E - 1) / (1 + l)) ≤
        (1 + y * z / (1 + l)) * ((E - 1) * (l - y) / ((E + y) * (1 + l))) := by
      have : (1 + y * z / (1 + l)) * ((E - 1) * (l - y) / ((E + y) * (1 + l))) -
          (l - y) * z / (1 + l) * ((E - 1) / (1 + l)) =
          (E - 1) * (l - y) * ((1 + l) + y * z - z * (E + y)) / ((E + y) * (1 + l) ^ 2) := by
        field_simp
      have h2 : 0 ≤ (E - 1) * (l - y) * ((1 + l) + y * z - z * (E + y)) / ((E + y) * (1 + l) ^ 2) := by
        refine div_nonneg (mul_nonneg hw ?_) (by positivity)
        nlinarith
      linarith
    have e : (1 + qq l * z) * Ll = (1 + y * z / (1 + l)) * Ll + (l - y) * z / (1 + l) * Ll := by
      rw [hq]; field_simp; ring
    rw [e]; nlinarith
  have c5 : 0 ≤ Ly := by
    have : 0 ≤ (E - 1) * (l - y) / ((E + y) * (1 + l)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  -- insert the marginal
  have c6 : (1 - p) * (1 + y * z / (1 + l)) ≤ 1 := by
    have : (1 - p) * (1 + y * z / (1 + l)) = (1 - p) * (1 + l + y * z) / (1 + l) := by field_simp
    rw [this, div_le_one (by positivity)]; exact hp
  rcases le_total (1 - p) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hθ (mul_nonpos_of_nonpos_of_nonneg h hL)).trans c5
  · calc θ * ((1 - p) * L) = (1 - p) * (θ * L) := by ring
      _ ≤ (1 - p) * ((1 + y * z / (1 + l)) * Ly) := mul_le_mul_of_nonneg_left (h1.trans c4) h
      _ = (1 - p) * (1 + y * z / (1 + l)) * Ly := by ring
      _ ≤ 1 * Ly := mul_le_mul_of_nonneg_right c6 c5
      _ = Ly := one_mul _

/-- `g₁ ≤ 1 + q`. -/
lemma g1_le {q : ℝ} (h0 : 0 < q) : g1 q ≤ 1 + q := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + q by linarith)
  rw [g1, KK, div_le_iff₀ h0]
  nlinarith

lemma g1_pos {q : ℝ} (h0 : 0 < q) : 0 < g1 q := by
  have := Real.log_pos (show 1 < 1 + q by linarith)
  rw [g1, KK]; positivity

/-- The gain at a root, `u = ρ_o ≥ q`. -/
lemma root {q θ u : ℝ} (h0 : 0 < q) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (hu : q ≤ u) :
    Real.log (1 + q) - θ * g1 q * (q / (1 + q)) ≤ Real.log (1 + u) - θ * g1 q * (u / (1 + u)) := by
  have hu0 : 0 < u := h0.trans_le hu
  have h1 : 1 - (1 + q) / (1 + u) ≤ Real.log (1 + u) - Real.log (1 + q) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine le_trans (le_of_eq ?_) (one_sub_inv_le_log (by positivity))
    field_simp
  have h2 : θ * g1 q ≤ 1 + q := by nlinarith [g1_le h0, g1_pos h0]
  have h3 : 0 ≤ (u - q) / ((1 + u) * (1 + q)) := div_nonneg (by linarith) (by positivity)
  have h4 : θ * g1 q * ((u - q) / ((1 + u) * (1 + q))) ≤ (1 + q) * ((u - q) / ((1 + u) * (1 + q))) :=
    mul_le_mul_of_nonneg_right h2 h3
  have e1 : u / (1 + u) - q / (1 + q) = (u - q) / ((1 + u) * (1 + q)) := by field_simp; ring
  have e2 : (1 + q) * ((u - q) / ((1 + u) * (1 + q))) = 1 - (1 + q) / (1 + u) := by field_simp; ring
  rw [e2, ← e1] at h4
  linarith

lemma root0 {q θ : ℝ} (h0 : 0 < q) (hθ : θ ≤ 1) :
    0 ≤ Real.log (1 + q) - θ * g1 q * (q / (1 + q)) := by
  have h1 : g1 q * (q / (1 + q)) = Real.log (1 + q) := by rw [g1, KK]; field_simp
  have := Real.log_pos (show 1 < 1 + q by linarith)
  rw [mul_assoc, h1]; nlinarith

/-- `K` increases. -/
lemma KK_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : KK x ≤ KK y := by
  have hy : 0 < y := hx.trans_le h
  have e : ∀ {x : ℝ}, 0 < x → KK x = S5.h (Real.log x) := fun {x} hx => by
    unfold S5.h; rw [Real.exp_log hx]
  rw [e hx, e hy]
  exact S5.h_strictMono.monotone (Real.log_le_log hx h)

/-- The gain at a vertex `a ∈ A` that is not a root: `k` children, `u = ρ_a ≥ λ t^k`, and `P = 1 - p` for the parent. -/
lemma child {l u P : ℝ} (hl : 0 < l) (k : ℕ) (hu : l * (1 - qq l) ^ k ≤ u) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hP : k = 0 → 1 / (1 + qq l) ≤ P) :
    qq l / (1 + qq l) * (g0 (qq l) - g1 (qq l)) * (1 - k) ≤
      P * Real.log (1 + u) - g1 (qq l) * (P * (u / (1 + u))) := by
  have q0 := Coins.Tower.qq_pos hl
  have q1 := Coins.Tower.qq_lt_one hl
  have ht : 0 < 1 - qq l := by linarith
  have hl' : l = qq l / (1 - qq l) := by rw [Coins.Tower.one_sub_qq hl]; unfold qq; field_simp
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hd : 0 < g0 (qq l) - g1 (qq l) := sub_pos.2 (S5.g1_lt_g0 q0 q1)
  have e : P * Real.log (1 + u) - g1 (qq l) * (P * (u / (1 + u))) =
      P * (u / (1 + u)) * (KK u - g1 (qq l)) := by
    unfold KK; field_simp
  rw [e]
  have hr0 : 0 ≤ u / (1 + u) := by positivity
  -- `K(u) ≥ g(k)`
  have hK : KK (l * (1 - qq l) ^ k) ≤ KK u := KK_mono (by positivity) hu
  rw [hl', ← hl', ← Real.rpow_natCast] at hK
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : g0 (qq l) ≤ KK u := by
      rw [← S5.g0_eq q0 q1, ← hl']; simpa using hK
    have h2 : qq l ≤ u / (1 + u) := by
      have : l ≤ u := by simpa using hu
      unfold qq; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 : 1 / (1 + qq l) * qq l ≤ P * (u / (1 + u)) := mul_le_mul (hP rfl) h2 q0.le hP0
    have h4 : 1 / (1 + qq l) * qq l * (g0 (qq l) - g1 (qq l)) ≤ P * (u / (1 + u)) * (KK u - g1 (qq l)) :=
      mul_le_mul h3 (by linarith) hd.le (by positivity)
    refine le_trans (le_of_eq ?_) h4
    push_cast; ring
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hneg : qq l / (1 + qq l) * (g0 (qq l) - g1 (qq l)) * (1 - k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rcases le_total (g1 (qq l)) (KK u) with h | h
    · exact hneg.trans (mul_nonneg (mul_nonneg hP0 hr0) (by linarith))
    · -- convexity
      have hc := (S5.part_a q0 q1).2.2 (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show (k : ℝ) ∈ Set.Ici 0 by simp)
        (show 0 ≤ 1 - 1 / (k : ℝ) by rw [sub_nonneg, div_le_one (by linarith)]; exact hk1)
        (show 0 ≤ 1 / (k : ℝ) by positivity) (by ring)
      have e1 : (1 - 1 / (k : ℝ)) • (0 : ℝ) + (1 / (k : ℝ)) • (k : ℝ) = 1 := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e1] at hc
      simp only [smul_eq_mul] at hc
      rw [S5.g0_eq q0 q1, S5.g1_eq q1, ← hl'] at hc
      have h5 : k * g1 (qq l) ≤ (k - 1) * g0 (qq l) + KK (l * (1 - qq l) ^ (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ k)
        refine this.trans (le_of_eq ?_)
        field_simp
      have h6 : -((k - 1) * (g0 (qq l) - g1 (qq l))) ≤ KK u - g1 (qq l) := by nlinarith
      -- `r ≤ q/(1+q)`
      have h7 : u ≤ qq l ∨ KK u = g1 (qq l) := by
        rcases le_total u (qq l) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (le_antisymm h (KK_mono q0 h'))
      rcases h7 with h7 | h7
      · have h8 : u / (1 + u) ≤ qq l / (1 + qq l) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have h9 : P * (u / (1 + u)) ≤ qq l / (1 + qq l) := by nlinarith
        have h10 : qq l / (1 + qq l) * (KK u - g1 (qq l)) ≤ P * (u / (1 + u)) * (KK u - g1 (qq l)) :=
          mul_le_mul_of_nonpos_right h9 (by linarith)
        have h11 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ qq l / (1 + qq l) by positivity)
        refine le_trans (le_of_eq ?_) (h11.trans h10)
        ring
      · rw [h7]; simpa using hneg

end FPL.Vac.Tree
