import Mathlib

/-! The sign test for a cubic on a ray, used in 5.8 (appendix, B.1). -/

namespace ForestPrefix

def rayCubic (a b c d v : ℝ) : ℝ := a + b*v + c*v^2 + d*v^3

def rayPlain (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d

def rayStrong (a b c d : ℝ) : Prop :=
  0 < a ∧ 0 < d ∧
  4*(c^2 - 3*b*d)^3 < (2*c^3 - 9*b*c*d + 27*a*d^2)^2

private def depressed (p z : ℝ) : ℝ := z ^ 3 - 3 * p * z

-- The same bound applies at either endpoint by exchanging x and y.
private theorem endpoint_sq {p x y : ℝ} (hs : x ^ 2 + x * y + y ^ 2 < 3 * p) :
    (depressed p x) ^ 2 ≤ 4 * p ^ 3 := by
  have hx : x ^ 2 < 4 * p := by
    refine lt_of_mul_lt_mul_left (a := (3 : ℝ)) ?_ (by norm_num)
    calc
      3 * x ^ 2 ≤ 3 * x ^ 2 + (x + 2 * y) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = 4 * (x ^ 2 + x * y + y ^ 2) := by ring
      _ < 4 * (3 * p) := mul_lt_mul_of_pos_left hs (by norm_num)
      _ = 3 * (4 * p) := by ring
  apply sub_nonpos.mp
  calc
    (depressed p x) ^ 2 - 4 * p ^ 3 = (x ^ 2 - 4 * p) * (x ^ 2 - p) ^ 2 := by
      unfold depressed
      ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) (sq_nonneg _)

-- A downward crossing of -r confines r² to the same bound.
private theorem crossing_sq {p r x y : ℝ} (hxy : x ≤ y)
    (hx : 0 < depressed p x + r) (hy : depressed p y + r ≤ 0) :
    r ^ 2 ≤ 4 * p ^ 3 := by
  have hl : -r < depressed p x := neg_lt_iff_pos_add.mpr hx
  have hu : depressed p y ≤ -r := le_neg_iff_add_nonpos_right.mpr hy
  have hs : x ^ 2 + x * y + y ^ 2 < 3 * p := by
    have hf : (y - x) * (x ^ 2 + x * y + y ^ 2 - 3 * p) < (y - x) * 0 := by
      calc
        _ = depressed p y - depressed p x := by
          unfold depressed
          ring
        _ < 0 := sub_neg.mpr (hu.trans_lt hl)
        _ = _ := (mul_zero _).symm
    exact sub_neg.mp (lt_of_mul_lt_mul_left hf (sub_nonneg.mpr hxy))
  rcases le_or_gt 0 r with hr | hr
  · have hs' : y ^ 2 + y * x + x ^ 2 < 3 * p := by
      calc
        _ = x ^ 2 + x * y + y ^ 2 := by ring
        _ < 3 * p := hs
    have h : r ≤ -depressed p y := le_neg_iff_add_nonpos_left.mpr hy
    calc
      r ^ 2 ≤ (-depressed p y) ^ 2 := pow_le_pow_left₀ hr h 2
      _ = (depressed p y) ^ 2 := neg_sq _
      _ ≤ 4 * p ^ 3 := endpoint_sq hs'
  · have h : 0 < -r := neg_pos.mpr hr
    calc
      r ^ 2 = (-r) ^ 2 := (neg_sq _).symm
      _ ≤ (depressed p x) ^ 2 := (sq_lt_sq₀ h.le (h.trans hl).le |>.mpr hl).le
      _ ≤ 4 * p ^ 3 := endpoint_sq hs

theorem rayStrong_pos (a b c d v : ℝ) (hv : 0 ≤ v) (hs : rayStrong a b c d) :
    0 < rayCubic a b c d v := by
  obtain ⟨ha, hd, htest⟩ := hs
  let p := c ^ 2 - 3 * b * d
  let r := 2 * c ^ 3 - 9 * b * c * d + 27 * a * d ^ 2
  let X := c
  let Y := c + 3 * d * v
  have hXY : X ≤ Y :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hd.le) hv)
  have hscale : 0 < 27 * d ^ 2 := mul_pos (by norm_num) (pow_pos hd 2)
  apply lt_of_not_ge
  intro hf
  apply (not_le.mpr htest)
  refine crossing_sq (p := p) (r := r) hXY ?_ ?_
  · calc
      0 < 27 * d ^ 2 * a := mul_pos hscale ha
      _ = depressed p X + r := by
        dsimp [depressed, X, p, r]
        ring
  · calc
      depressed p Y + r = 27 * d ^ 2 * rayCubic a b c d v := by
        dsimp [depressed, Y, p, r, rayCubic]
        ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hscale.le hf

theorem rayPlain_nonneg (a b c d v : ℝ) (hv : 0 ≤ v) (hp : rayPlain a b c d) :
    0 ≤ rayCubic a b c d v := by
  obtain ⟨ha, hb, hc, hd⟩ := hp
  exact add_nonneg (add_nonneg (add_nonneg ha (mul_nonneg hb hv))
    (mul_nonneg hc (sq_nonneg v))) (mul_nonneg hd (pow_nonneg hv 3))

end ForestPrefix

open ForestPrefix

namespace ForestPrefix

theorem cubicRayAndWeightedSum : (∀ a b c d v : ℝ, 0 ≤ v → rayStrong a b c d → 0 < rayCubic a b c d v) ∧ (∀ {ι : Type*} (s : Finset ι) (a b c d w : ι → ℝ) (v : ℝ), 0 ≤ v → (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, rayPlain (a i) (b i) (c i) (d i) ∨ rayStrong (a i) (b i) (c i) (d i)) → (0 ≤ s.sum (fun i => w i * rayCubic (a i) (b i) (c i) (d i) v)) ∧ ((∃ i ∈ s, 0 < w i ∧ rayStrong (a i) (b i) (c i) (d i)) → 0 < s.sum (fun i => w i * rayCubic (a i) (b i) (c i) (d i) v))) := by
  refine ⟨rayStrong_pos, ?_⟩
  intro ι s a b c d w v hv hw hcoeff
  have hterms : ∀ i ∈ s, 0 ≤ w i * rayCubic (a i) (b i) (c i) (d i) v := by
    intro i hi
    apply mul_nonneg (hw i hi)
    rcases hcoeff i hi with hp | hs
    · exact rayPlain_nonneg _ _ _ _ v hv hp
    · exact (rayStrong_pos _ _ _ _ v hv hs).le
  refine ⟨Finset.sum_nonneg hterms, ?_⟩
  rintro ⟨i, hi, hwi, hs⟩
  exact Finset.sum_pos' hterms ⟨i, hi, mul_pos hwi (rayStrong_pos _ _ _ _ v hv hs)⟩

end ForestPrefix

#print axioms ForestPrefix.cubicRayAndWeightedSum

