import FPL.Width.AC

/-!
# 5.3: one step of the induction, for abstract children

The children are indexed by a finite set `s`; child `i` has `H_i = x i`, `a_i = a i`.

S is claimed, not established.
-/

namespace FPL.Width

open Real Finset

variable {l : ℝ}

/-- Tangent inequality for `η` (the relative entropy in the text is nonnegative). -/
lemma et_tangent (hl : 0 < l) (H x : ℝ) : 0 ≤ rr l H * (x - H) + et l x - et l H := by
  have h0 := rh_pos hl H
  have h1 := rh_pos hl x
  have hr := rr_pos hl H
  have hr' := rr_lt_one hl H
  have hc : exp (rr l H * (H - x)) ≤ (1 - rr l H) + rr l H * exp (H - x) := by
    have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (H - x)) (by linarith : 0 ≤ 1 - rr l H)
      hr.le (by ring)
    simpa using this
  have he : (1 - rr l H) + rr l H * exp (H - x) = (1 + rh l x) / (1 + rh l H) := by
    have a : rh l H * exp (H - x) = rh l x := by
      unfold rh; rw [mul_assoc, ← exp_add]; ring_nf
    rw [one_sub_rr hl, ← a]; unfold rr; field_simp
  rw [he] at hc
  have h2 := (le_log_iff_exp_le (by positivity)).2 hc
  rw [log_div (by positivity) (by positivity)] at h2
  unfold et
  linarith

/-- `E_i ≥ 0`, multiplied by `η_i`. -/
lemma E_nonneg (hl : 0 < l) {H x : ℝ} (hH : 0 < H) (h : et l x ≤ H) :
    0 ≤ (1 - rr l H) * et l x + rr l H * x - et l H * (et l x / H) := by
  have h1 := et_tangent hl H x
  have h2 : 0 ≤ (H - et l x) * (rr l H + et l H / H) :=
    mul_nonneg (by linarith) (add_nonneg (rr_pos hl H).le (div_nonneg (et_pos hl H).le hH.le))
  have : (1 - rr l H) * et l x + rr l H * x - et l H * (et l x / H) =
      (rr l H * (x - H) + et l x - et l H) + (H - et l x) * (rr l H + et l H / H) := by
    field_simp; ring
  linarith

lemma cauchy {ι : Type*} (s : Finset ι) (g e : ι → ℝ) (he : ∀ i ∈ s, 0 < e i) :
    (∑ i ∈ s, g i) ^ 2 ≤ (∑ i ∈ s, e i) * ∑ i ∈ s, g i ^ 2 / e i := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i hi => (he i hi).le)
    (fun i hi => div_nonneg (sq_nonneg _) (he i hi).le) fun i hi => ?_
  have := (he i hi).ne'
  exact le_of_eq (by field_simp)

/-- (R3.3) -/
lemma R33 (hl : 0 < l) (hl' : l ≤ 1 / 4) {H : ℝ} (hH : 0 < H) :
    rr l H * hh l H * H ≤ nu l * (1 - rr l H) := by
  have h0 := rh_pos hl H
  have h := mul_le_mul_of_nonneg_left (ineqL hl hl' hH) (rr_pos hl H).le
  have e : rr l H * (2 / 5 * exp H) = nu l * (1 - rr l H) := by
    rw [one_sub_rr hl]
    have : l = rh l H * exp H := by unfold rh; rw [mul_assoc, ← exp_add]; simp
    unfold rr nu
    nth_rewrite 3 [this]
    ring
  linarith

/-- The local form of the claim: `r(1-r) + ν r²/η = r h`. -/
lemma rh_combine (hl : 0 < l) (H a : ℝ) :
    rr l H * (1 - rr l H) * a ^ 2 + nu l * (rr l H * a) ^ 2 / et l H = rr l H * hh l H * a ^ 2 := by
  have := et_pos hl H
  unfold hh ss; field_simp

/-- One child, `v ∉ A`. -/
lemma child_out (hl : 0 < l) (hl' : l ≤ 1 / 4) {H x a : ℝ} (hH : 0 < H) (h : et l x ≤ H) :
    0 ≤ (1 - rr l H) * (mu l * et l x + nu l * (rr l x * a) ^ 2 / et l x) + rr l H * (mu l * x)
      - mu l * et l H * (et l x / H) - rr l H * hh l H * H * ((rr l x * a) ^ 2 / et l x) := by
  have he := et_pos hl x
  have h1 := mul_nonneg (mu_pos hl).le (E_nonneg hl hH h)
  have h2 : 0 ≤ (nu l * (1 - rr l H) - rr l H * hh l H * H) * ((rr l x * a) ^ 2 / et l x) :=
    mul_nonneg (by linarith [R33 hl hl' hH]) (by positivity)
  calc (0 : ℝ) ≤ _ := add_nonneg h1 h2
    _ = _ := by ring

/-- One child, `v ∈ A`. -/
lemma child_in (hl : 0 < l) (hl' : l ≤ 1 / 4) {H x a : ℝ} (hH : 0 < H) (hx : 0 < x) :
    0 ≤ (1 - rr l H) * (mu l * et l x + nu l * (rr l x * a) ^ 2 / et l x) +
      rr l H * (mu l * x + nu l * a ^ 2 / x) + 2 * (rr l H * hh l H) * (rr l x * a)
      + (rr l H * (1 - hh l H) - mu l * et l H) * (et l x / H)
      - rr l H * hh l H * H * ((rr l x * a) ^ 2 / et l x) := by
  have he := et_pos hl x
  have hr := rr_pos hl H
  have hn := nu_pos hl
  have h2 : 0 ≤ (nu l * (1 - rr l H) - rr l H * hh l H * H) * ((rr l x * a) ^ 2 / et l x) :=
    mul_nonneg (by linarith [R33 hl hl' hH]) (by positivity)
  -- completing the square
  have h3 : 0 ≤ rr l H * (nu l / x * (a + hh l H * rr l x * x / nu l) ^ 2) := by positivity
  -- (AC)
  have h4 : 0 ≤ rr l H * et l x * ((mu l * (exp H / l + x / et l x) +
      1 / H * (rr l H - nu l * ss l H - mu l / ss l H)) -
      hh l H ^ 2 * rr l x ^ 2 * x / (nu l * et l x)) :=
    mul_nonneg (by positivity) (by linarith [ineqAC hl hl' hx hH])
  have e1 : rr l H * (exp H / l) = 1 - rr l H := by
    have h0 := rh_pos hl H
    have : exp H / l = 1 / rh l H := by unfold rh; rw [exp_neg]; field_simp
    rw [one_sub_rr hl, this]; unfold rr; field_simp
  have e2 : rr l H - nu l * ss l H = 1 - hh l H := by unfold hh; ring
  have e3 : rr l H * (mu l / ss l H) = mu l * et l H := by
    have := et_pos hl H
    unfold ss; field_simp
  calc (0 : ℝ) ≤ _ := add_nonneg (add_nonneg h2 h3) h4
    _ = (nu l * (1 - rr l H) - rr l H * hh l H * H) * ((rr l x * a) ^ 2 / et l x) +
        rr l H * (nu l / x * (a + hh l H * rr l x * x / nu l) ^ 2) +
        (et l x * mu l * (rr l H * (exp H / l)) + rr l H * (mu l * x)
          + et l x / H * (rr l H * (rr l H - nu l * ss l H) - rr l H * (mu l / ss l H))
          - rr l H * (hh l H ^ 2 * rr l x ^ 2 * x / nu l)) := by
      field_simp
    _ = _ := by rw [e1, e2, e3]; field_simp; ring

/-- The induction step: `χ` is the indicator of `v ∈ A`, `S i` stands for `𝒟_i^-`. -/
lemma step (hl : 0 < l) (hl' : l ≤ 1 / 4) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x a S : ι → ℝ) (χ : ℝ) (hS : ∀ i ∈ s, mu l * x i ≤ S i)
    (hχ : χ = 0 ∨ χ = 1 ∧ ∀ i ∈ s, 0 < x i ∧ mu l * x i + nu l * a i ^ 2 / x i ≤ S i)
    (H : ℝ) (hH : H = ∑ i ∈ s, et l (x i)) (b : ℝ) (hb : b = χ - ∑ i ∈ s, rr l (x i) * a i) :
    mu l * et l H + nu l * (rr l H * b) ^ 2 / et l H ≤
      rr l H * χ + (1 - rr l H) *
        ∑ i ∈ s, (mu l * et l (x i) + nu l * (rr l (x i) * a i) ^ 2 / et l (x i)) +
      rr l H * ∑ i ∈ s, S i - rr l H * (1 - rr l H) * b ^ 2 := by
  have he : ∀ i ∈ s, 0 < et l (x i) := fun i _ => et_pos hl _
  have hH0 : 0 < H := hH ▸ Finset.sum_pos he hs
  have hle : ∀ i ∈ s, et l (x i) ≤ H := fun i hi =>
    hH ▸ Finset.single_le_sum (f := fun i => et l (x i)) (fun j hj => (he j hj).le) hi
  have hc := cauchy s (fun i => rr l (x i) * a i) (fun i => et l (x i)) he
  rw [← hH] at hc
  have hr := rr_pos hl H
  have hh0 := hh_pos hl H
  have hcomb := rh_combine hl H b
  have hq : ∑ i ∈ s, et l (x i) / H = 1 := by rw [← Finset.sum_div, ← hH, div_self hH0.ne']
  have hc' := mul_le_mul_of_nonneg_left hc (mul_pos hr hh0).le
  rcases hχ with rfl | ⟨rfl, hi⟩
  · have h1 := Finset.sum_nonneg fun i hi => child_out (a := a i) hl hl' hH0 (hle i hi)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1 ⊢
    rw [hq] at h1
    have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS) hr.le
    rw [← Finset.mul_sum] at h2
    have h3 : b ^ 2 = (∑ i ∈ s, rr l (x i) * a i) ^ 2 := by rw [hb]; ring
    rw [h3] at hcomb ⊢
    linarith
  · have h1 := Finset.sum_nonneg fun i hj => child_in (a := a i) hl hl' hH0 (hi i hj).1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1 ⊢
    rw [hq] at h1
    have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hj => (hi i hj).2) hr.le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    have h3 : b ^ 2 = 1 - 2 * (∑ i ∈ s, rr l (x i) * a i) + (∑ i ∈ s, rr l (x i) * a i) ^ 2 := by
      rw [hb]; ring
    rw [h3] at hcomb ⊢
    linarith

end FPL.Width
