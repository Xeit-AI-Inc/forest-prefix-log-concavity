import Mathlib

/-! The rational bounds of the logarithm used in 5.8 (appendix, B.1). -/

namespace ForestPrefix

/- Each row is in ascending degree order. The zero coefficients are explicit. -/
def row4 (a b c d e x : ℝ) : ℝ :=
  a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4

def row7 (a b c d e f g h x : ℝ) : ℝ :=
  row4 a b c d e x + f * x ^ 5 + g * x ^ 6 + h * x ^ 7

def N40 : ℝ → ℝ := row4 25 160 0 (-160) (-25)
def D40 : ℝ → ℝ := row4 6 96 216 96 6

def N41 : ℝ → ℝ := row4 3 128 108 (-192) (-47)
def D41 : ℝ → ℝ := row4 0 48 216 144 12

def N70 : ℝ → ℝ := row7 363 9947 48363 42875 (-42875) (-48363) (-9947) (-363)
def D70 : ℝ → ℝ := row7 70 3430 30870 85750 85750 30870 3430 70

def N71 : ℝ → ℝ := row7 10 1911 18228 30625 (-12250) (-30135) (-8036) (-353)
def D71 : ℝ → ℝ := row7 0 490 8820 36750 49000 22050 2940 70

lemma pos40 (x : ℝ) (hx : 0 < x) : 0 < D40 x := by
  unfold D40 row4
  positivity

lemma pos41 (x : ℝ) (hx : 0 < x) : 0 < D41 x := by
  unfold D41 row4
  positivity

lemma pos70 (x : ℝ) (hx : 0 < x) : 0 < D70 x := by
  unfold D70 row7 row4
  positivity

lemma pos71 (x : ℝ) (hx : 0 < x) : 0 < D71 x := by
  unfold D71 row7 row4
  positivity

lemma zero40 : N40 1 = 0 := by norm_num [N40, row4]
lemma zero41 : N41 1 = 0 := by norm_num [N41, row4]
lemma zero70 : N70 1 = 0 := by norm_num [N70, row7, row4]
lemma zero71 : N71 1 = 0 := by norm_num [N71, row7, row4]

lemma deriv4 (a b c d e x : ℝ) :
    HasDerivAt (row4 a b c d e)
      (b + c * (2 * x) + d * (3 * x ^ 2) + e * (4 * x ^ 3)) x := by
  have h₁ := (hasDerivAt_const x a).add ((hasDerivAt_id' x).const_mul b)
  have h₂ := h₁.add ((hasDerivAt_pow 2 x).const_mul c)
  have h₃ := h₂.add ((hasDerivAt_pow 3 x).const_mul d)
  have h₄ := h₃.add ((hasDerivAt_pow 4 x).const_mul e)
  norm_num at h₄
  exact h₄

lemma deriv7 (a b c d e f g h x : ℝ) :
    HasDerivAt (row7 a b c d e f g h)
      (b + c * (2 * x) + d * (3 * x ^ 2) + e * (4 * x ^ 3) +
        f * (5 * x ^ 4) + g * (6 * x ^ 5) + h * (7 * x ^ 6)) x := by
  have h₅ := (deriv4 a b c d e x).add ((hasDerivAt_pow 5 x).const_mul f)
  have h₆ := h₅.add ((hasDerivAt_pow 6 x).const_mul g)
  have h₇ := h₆.add ((hasDerivAt_pow 7 x).const_mul h)
  norm_num at h₇
  exact h₇

/- The error is the cleared derivative numerator evaluated at an interior
   point, multiplied by the positive weight (1 - s) / (t * D t ^ 2). -/
lemma logGap (N D P : ℝ → ℝ) {N' D' : ℝ → ℝ}
    (dN : ∀ t, HasDerivAt N (N' t) t) (dD : ∀ t, HasDerivAt D (D' t) t)
    (hD : ∀ t, 0 < t → 0 < D t) (hN : N 1 = 0)
    (hP : ∀ t, D t ^ 2 + t * (N' t * D t - N t * D' t) = P t)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ t ∈ Set.Ioo s 1, ∃ w : ℝ, 0 < w ∧ -Real.log s - N s / D s = P t * w := by
  let F := fun x => N x / D x + Real.log x
  let G := fun x => P x / (x * D x ^ 2)
  have diff (x : ℝ) (hx : 0 < x) : HasDerivAt F (G x) x := by
    have hd := (hD x hx).ne'
    have hq := ((dN x).div (dD x) hd).add (Real.hasDerivAt_log hx.ne')
    have hG : G x = (N' x * D x - N x * D' x) / D x ^ 2 + x⁻¹ := by
      unfold G
      rw [← hP x]
      field_simp
      ring
    rw [hG]
    exact hq
  have cont : ContinuousOn F (Set.Icc s 1) := by
    intro x hx
    exact (diff x (hs.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hsec⟩ := exists_hasDerivAt_eq_slope F G hs1 cont
    (fun x hx => diff x (hs.trans hx.1))
  have ht0 := hs.trans ht.1
  have hw : 0 < (1 - s) / (t * D t ^ 2) :=
    div_pos (sub_pos.mpr hs1) (mul_pos ht0 (pow_pos (hD t ht0) 2))
  refine ⟨t, ht, _, hw, ?_⟩
  have h1 : F 1 = 0 := by simp [F, hN]
  calc
    -Real.log s - N s / D s = F 1 - F s := by
      rw [h1]
      unfold F
      ring
    _ = G t * (1 - s) := ((eq_div_iff (sub_pos.mpr hs1).ne').mp hsec).symm
    _ = P t * ((1 - s) / (t * D t ^ 2)) := by
      unfold G
      rw [div_mul_eq_mul_div, mul_div_assoc]

lemma strict40 {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : N40 s / D40 s < -Real.log s := by
  obtain ⟨t, ht, w, hw, he⟩ := logGap N40 D40 (fun x => 36 * (1 - x) ^ 8)
    (deriv4 _ _ _ _ _) (deriv4 _ _ _ _ _) pos40 zero40 (by
      intro x
      unfold N40 D40 row4
      ring) hs hs1
  apply sub_pos.mp
  rw [he]
  have h := sub_pos.mpr ht.2
  positivity

lemma strict41 {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : -Real.log s < N41 s / D41 s := by
  obtain ⟨t, ht, w, hw, he⟩ := logGap N41 D41 (fun x => -(144 * x * (1 - x) ^ 7))
    (deriv4 _ _ _ _ _) (deriv4 _ _ _ _ _) pos41 zero41 (by
      intro x
      unfold N41 D41 row4
      ring) hs hs1
  apply sub_neg.mp
  rw [he, neg_mul]
  apply neg_lt_zero.mpr
  have h := sub_pos.mpr ht.2
  have ht0 := hs.trans ht.1
  positivity

lemma strict70 {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : N70 s / D70 s < -Real.log s := by
  obtain ⟨t, ht, w, hw, he⟩ := logGap N70 D70 (fun x => 4900 * (1 - x) ^ 14)
    (deriv7 _ _ _ _ _ _ _ _) (deriv7 _ _ _ _ _ _ _ _) pos70 zero70 (by
      intro x
      unfold N70 D70 row7 row4
      ring) hs hs1
  apply sub_pos.mp
  rw [he]
  have h := sub_pos.mpr ht.2
  positivity

lemma strict71 {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : -Real.log s < N71 s / D71 s := by
  obtain ⟨t, ht, w, hw, he⟩ := logGap N71 D71 (fun x => -(4900 * x * (1 - x) ^ 13))
    (deriv7 _ _ _ _ _ _ _ _) (deriv7 _ _ _ _ _ _ _ _) pos71 zero71 (by
      intro x
      unfold N71 D71 row7 row4
      ring) hs hs1
  apply sub_neg.mp
  rw [he, neg_mul]
  apply neg_lt_zero.mpr
  have h := sub_pos.mpr ht.2
  have ht0 := hs.trans ht.1
  positivity

end ForestPrefix

open ForestPrefix

namespace ForestPrefix

theorem concreteLogBounds47 (s : ℝ) (hs : 0 < s) : (0 < D40 s ∧ 0 < D41 s ∧ 0 < D70 s ∧ 0 < D71 s) ∧ (s ≤ 1 → (N40 s / D40 s ≤ -Real.log s ∧ -Real.log s ≤ N41 s / D41 s ∧ N70 s / D70 s ≤ -Real.log s ∧ -Real.log s ≤ N71 s / D71 s) ∧ (s < 1 → (N40 s / D40 s < -Real.log s ∧ -Real.log s < N41 s / D41 s ∧ N70 s / D70 s < -Real.log s ∧ -Real.log s < N71 s / D71 s)) ∧ (s = 1 → (N40 s / D40 s = -Real.log s ∧ -Real.log s = N41 s / D41 s ∧ N70 s / D70 s = -Real.log s ∧ -Real.log s = N71 s / D71 s))) := by
  refine ⟨⟨pos40 s hs, pos41 s hs, pos70 s hs, pos71 s hs⟩, ?_⟩
  intro hs1
  rcases lt_or_eq_of_le hs1 with h | h
  · have h40 := strict40 hs h
    have h41 := strict41 hs h
    have h70 := strict70 hs h
    have h71 := strict71 hs h
    exact ⟨⟨h40.le, h41.le, h70.le, h71.le⟩, fun _ => ⟨h40, h41, h70, h71⟩,
      fun e => (h.ne e).elim⟩
  · subst s
    simp [zero40, zero41, zero70, zero71, Real.log_one]

end ForestPrefix

#print axioms ForestPrefix.concreteLogBounds47

