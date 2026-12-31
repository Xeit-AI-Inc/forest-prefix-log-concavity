import FPL.Disp.Mixed.LowData
import FPL.Disp.Mixed.Data

namespace Joint

/-- The pure tests characterize all admissible splits at a fixed positive mass.
When A is mandatory, the limiting N test retains both fixed charges. -/
theorem endpointTestsIff (Y cA cN : ℝ) (mandatory : Bool) (C : (Fin 2 → ℝ) → ℝ) (P Q : ℝ → (Fin 2 → ℝ) → ℝ) (hY : 0 < Y) (hcA : 0 ≤ cA) (hcN : 0 ≤ cN) (hC : ∀ (x y : Fin 2 → ℝ) (s t : ℝ), 0 < s → 0 < t → s + t = 1 → C (s • x + t • y) ≤ s * C x + t * C y) (hP : ∀ (r h : ℝ) (w : Fin 2 → ℝ), 0 < r → 0 < h → P (r * h) (r • w) = r * P h w) (hQ : ∀ (r h : ℝ) (w : Fin 2 → ℝ), 0 < r → 0 < h → Q (r * h) (r • w) = r * Q h w) : (∀ w, C w ≤ P Y w + cA ∧ C w ≤ Q Y w + (if mandatory then cA + cN else cN)) ↔ (∀ (a b : ℝ) (u v : Fin 2 → ℝ), 0 ≤ a → 0 ≤ b → a + b = Y → (a = 0 → u = 0) → (b = 0 → v = 0) → (mandatory = true → 0 < a) → C (u + v) ≤ (if 0 < a then P a u + cA else 0) + (if 0 < b then Q b v + cN else 0)) := by
  constructor
  · intro tests a b u v ha hb hab hu hv hmandatory
    -- On either face the absent group contributes neither a vector nor a charge.
    rcases ha.eq_or_lt with rfl | ha'
    · have hm : mandatory ≠ true := fun h => (lt_irrefl (0 : ℝ)) (hmandatory h)
      rw [zero_add] at hab
      subst b
      simpa [hu rfl, hY, hm] using (tests v).2
    rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab
      subst a
      simpa [hv rfl, hY] using (tests u).1

    -- Normalize the two vectors separately to total mass Y.
    let s := a / Y
    let t := b / Y
    have hs : 0 < s := div_pos ha' hY
    have ht : 0 < t := div_pos hb' hY
    have hst : s + t = 1 := by
      dsimp only [s, t]
      rw [← add_div, hab, div_self hY.ne']
    let x := s⁻¹ • u
    let y := t⁻¹ • v
    have hx : s • x = u := smul_inv_smul₀ hs.ne' u
    have hy : t • y = v := smul_inv_smul₀ ht.ne' v
    have hsY : s * Y = a := div_mul_cancel₀ a hY.ne'
    have htY : t * Y = b := div_mul_cancel₀ b hY.ne'
    have hPa := hP s Y x hs hY
    have hQb := hQ t Y y ht hY
    rw [hsY, hx] at hPa
    rw [htY, hy] at hQb
    have hJ := hC x y s t hs ht hst
    rw [hx, hy] at hJ

    -- Each endpoint charge is bounded by the sum paid in the interior.
    have hd : (if mandatory then cA + cN else cN) ≤ cA + cN := by
      split
      · exact le_rfl
      · exact le_add_of_nonneg_left hcA
    have hfees : s * cA + t * (if mandatory then cA + cN else cN) ≤ cA + cN := by
      calc
        _ ≤ s * (cA + cN) + t * (cA + cN) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hcN) hs.le)
            (mul_le_mul_of_nonneg_left hd ht.le)
        _ = cA + cN := by rw [← add_mul, hst, one_mul]
    simp [ha', hb']
    calc
      C (u + v) ≤ s * C x + t * C y := hJ
      _ ≤ s * (P Y x + cA) + t * (Q Y y + (if mandatory then cA + cN else cN)) :=
        add_le_add (mul_le_mul_of_nonneg_left (tests x).1 hs.le)
          (mul_le_mul_of_nonneg_left (tests y).2 ht.le)
      _ ≤ P a u + cA + (Q b v + cN) := by
        rw [mul_add, mul_add, ← hPa, ← hQb, add_add_add_comm,
          add_add_add_comm (P a u) cA]
        exact add_le_add le_rfl hfees

  · intro splits w
    constructor
    · have h := splits Y 0 w 0 hY.le le_rfl (add_zero Y)
        (fun h0 => (hY.ne' h0).elim) (fun _ => rfl) (fun _ => hY)
      simpa [hY] using h
    · by_cases hm : mandatory = true
      · simp [hm]
        -- Keep the total vector fixed. Only the scalar affine bound is extended.
        let f : ℝ → ℝ := fun s => s * P Y w + cA + ((1 - s) * Q Y w + cN)
        have hinterior : ∀ s ∈ Set.Ioo (0 : ℝ) 1, C w ≤ f s := by
          intro s hs
          have ht : 0 < 1 - s := sub_pos.mpr hs.2
          have ha := mul_pos hs.1 hY
          have hb := mul_pos ht hY
          have hst : s + (1 - s) = 1 := by rw [add_comm, sub_add_cancel]
          have hsum : s * Y + (1 - s) * Y = Y := by
            rw [← add_mul, hst, one_mul]
          have h := splits (s * Y) ((1 - s) * Y) (s • w) ((1 - s) • w)
            ha.le hb.le hsum (fun h0 => (ha.ne' h0).elim)
            (fun h0 => (hb.ne' h0).elim) (fun _ => ha)
          rw [← add_smul, hst, one_smul, hP s Y w hs.1 hY, hQ (1 - s) Y w ht hY] at h
          simpa [f, ha, hb] using h
        have hf : Continuous f := by
          dsimp only [f]
          fun_prop
        have hz : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
          rw [closure_Ioo zero_ne_one]
          exact ⟨le_rfl, zero_le_one⟩
        have hzero := le_on_closure (f := fun _ : ℝ => C w) (g := f)
          hinterior continuousOn_const hf.continuousOn hz
        rw [add_left_comm (Q Y w) cA cN]
        simpa [f] using hzero
      · simp [hm]
        have h := splits 0 Y 0 w le_rfl hY.le (zero_add Y)
          (fun _ => rfl) (fun h0 => (hY.ne' h0).elim) (fun h => (hm h).elim)
        simpa [hY] using h

end Joint

namespace Joint

noncomputable def F (g b c d e f u v : ℝ) : ℝ :=
  (g + b * u + c * v + d * u ^ 2 + 2 * e * u * v + f * v ^ 2) / 100000

noncomputable def L (u v : ℝ) : ℝ :=
  F 8261 (-36471) (-566) 51286 1959 2285 u v

noncomputable def W (l u v : ℝ) : ℝ :=
  F (6259 - 2705 * (l - 2)) (-28181 + 11447 * (l - 2))
    (3380 - 3040 * (l - 2)) (52605 + 10962 * (l - 2))
    (1927 + 3599 * (l - 2)) (5470 - 1150 * (l - 2)) u v

noncomputable def JL : ℝ := 4995 / 100000

noncomputable def JW (l : ℝ) : ℝ := (5812 + 1912 * (l - 2)) / 100000

-- Complete the square after multiplying by the positive factor 4a.
private lemma axisPos (a b k x : ℝ) (ha : 0 < a) (hb : b ^ 2 < 4 * a * k) :
    0 < a * x ^ 2 + b * x + k := by
  apply (mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0 : ℝ) < 4) ha)).mp
  calc
    0 < (4 * a * k - b ^ 2) + (2 * a * x + b) ^ 2 :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr hb) (sq_nonneg _)
    _ = 4 * a * (a * x ^ 2 + b * x + k) := by ring

-- A, H and the losses U, V are in the numerator units of F.
private lemma rowBound {g b c d e f u v t : ℝ} (A H U V : ℝ)
    (he : 0 ≤ e) (hA : 0 < A) (hH : 0 < H)
    (hd : A ≤ d - e) (hf : H ≤ f - e)
    (hb : b ^ 2 < 4 * A * U) (hc : c ^ 2 < 4 * H * V)
    (ht : t * 100000 ≤ g - U - V) :
    t < F g b c d e f u v := by
  have haxes := add_pos (axisPos A b U u hA hb) (axisPos H c V v hH hc)
  have hrest := add_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg u))
      (mul_nonneg (sub_nonneg.mpr hf) (sq_nonneg v)))
    (mul_nonneg he (sq_nonneg (u + v)))
  unfold F
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 100000)).mpr
  calc
    t * 100000 ≤ g - U - V := ht
    _ < g - U - V + ((A * u ^ 2 + b * u + U + (H * v ^ 2 + c * v + V)) +
          ((d - e - A) * u ^ 2 + (f - e - H) * v ^ 2 + e * (u + v) ^ 2)) :=
      lt_add_of_pos_right _ (add_pos_of_pos_of_nonneg haxes hrest)
    _ = g + b * u + c * v + d * u ^ 2 + 2 * e * u * v + f * v ^ 2 := by ring

private lemma lowBound (u v : ℝ) : 961/100000 < L u v := by
  unfold L
  apply rowBound 49000 300 7000 300 <;> norm_num

private lemma windowLeft (u v : ℝ) : 61395/10000000 < W (161/100) u v := by
  unfold W
  apply rowBound 47000 5300 5700 1000 <;> norm_num

private lemma windowRight (u v : ℝ) : 167945/10000000 < W (251/100) u v := by
  unfold W
  apply rowBound 54000 1100 2350 850 <;> norm_num

-- The minimum works even when one interpolation weight vanishes.
private lemma interpolate {l x y z : ℝ} (hl : 161/100 ≤ l) (hr : l ≤ 251/100)
    (hz : z = (251/100 - l) / (90/100) * x + (l - 161/100) / (90/100) * y) :
    min x y ≤ z := by
  have hp : (0 : ℝ) ≤ 90/100 := by norm_num
  calc
    min x y = (251/100 - l) / (90/100) * min x y +
        (l - 161/100) / (90/100) * min x y := by ring
    _ ≤ (251/100 - l) / (90/100) * x + (l - 161/100) / (90/100) * y :=
      add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left x y) (div_nonneg (sub_nonneg.mpr hr) hp))
        (mul_le_mul_of_nonneg_left (min_le_right x y) (div_nonneg (sub_nonneg.mpr hl) hp))
    _ = z := hz.symm

theorem nnRootLower (l u v : ℝ) : (121/100 ≤ l → l ≤ 161/100 → 961/100000 < L u v ∧ JL = 999/20000) ∧ (161/100 ≤ l → l ≤ 251/100 → 61395/10000000 < W l u v ∧ 506632/10000000 ≤ JW l) := by
  constructor
  · intro _ _
    exact ⟨lowBound u v, by norm_num [JL]⟩
  · intro hl hr
    constructor
    · have hright : 61395/10000000 < W (251/100) u v :=
        lt_trans (by norm_num : (61395 : ℝ)/10000000 < 167945/10000000) (windowRight u v)
      apply (lt_min (windowLeft u v) hright).trans_le
      apply interpolate hl hr
      unfold W F
      ring
    · have hcharges : 506632/10000000 ≤ min (JW (161/100)) (JW (251/100)) := by
        apply le_min <;> norm_num [JW]
      apply hcharges.trans
      apply interpolate hl hr
      unfold JW
      ring

end Joint



noncomputable section
namespace FPL.Disp.Mixed
open FPL

namespace C4Endpoint

private abbrev Vec := Fin 2 → ℝ

-- The outgoing form is evaluated at x, the two incoming prices at pY l x Y.
private lemma bounds {l Y x : ℝ} (hl : 0 < l) (hY : 0 ≤ Y)
    (hx : 0 ≤ x) (hxm : x ≤ xmax l Y) :
    x ≤ qq l ∧ 0 < etaY l Y ∧ 0 ≤ pY l x Y ∧ pY l x Y ≤ qq l ∧
      0 ≤ pY l x Y * (1 - rY l Y) := by
  obtain ⟨hr, _, hr1⟩ := rY_facts hl hY
  obtain ⟨hp, hpq⟩ := pY_range hl hY hx hxm
  have hρ : 0 < rhoY l Y := mul_pos hl (Real.exp_pos _)
  have hη : 0 < etaY l Y := Real.log_pos (lt_add_of_pos_right 1 hρ)
  have hsub := sub_pos.mpr hr1
  refine ⟨hxm.trans ?_, hη, hp.le, hpq, (mul_pos hp hsub).le⟩
  unfold xmax qq
  rw [div_le_div_iff₀ (add_pos zero_lt_one (mul_pos hl hsub)) (add_pos zero_lt_one hl)]
  nlinarith only [mul_pos hl hr]

private def Chord (F : Vec → ℝ) : Prop :=
  ∀ (u v : Vec) (s t : ℝ), 0 < s → 0 < t → s + t = 1 →
    F (s • u + t • v) ≤ s * F u + t * F v

-- Both ordered off-diagonal terms occur in the identity.
private lemma chordForm {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ w, 0 ≤ qf M w) : Chord (qf M) := by
  intro u v s t hs ht hst
  have gap : s * qf M u + t * qf M v - qf M (s • u + t • v) =
      s * t * qf M (u - v) := by
    rw [show t = 1 - s by linarith only [hst]]
    simp only [qf, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← sub_nonneg, gap]
  exact mul_nonneg (mul_pos hs ht).le (hM _)

private lemma chordMsg (D : Data) (k : Kind) (x η : ℝ) (hη : 0 < η)
    (hH : ∀ w, 0 ≤ qf (D.H k x) w) : Chord (D.G k x η) := by
  intro u v s t hs ht hst
  have hip : ip (D.g k x) (s • u + t • v) =
      s * ip (D.g k x) u + t * ip (D.g k x) v := by
    simp only [ip, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hquad := mul_le_mul_of_nonneg_left (chordForm hH u v s t hs ht hst)
    (div_nonneg (sq_nonneg (1 - Real.exp (-η))) hη.le)
  unfold Data.G
  rw [hip]
  refine (add_le_add (add_le_add le_rfl hquad) le_rfl).trans (le_of_eq ?_)
  rw [show t = 1 - s by linarith only [hst]]
  ring

-- Scale the variable part only. The fixed charge is added once per present group.
private lemma scalePrice (D : Data) (k : Kind) (p r h : ℝ) (w : Vec)
    (hr : 0 < r) (hh : 0 < h) :
    price D k p (r * h) (r • w) = r * price D k p h w := by
  simp only [price, ip, qf, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  field_simp

private lemma payment (D : Data) (k : Kind) (p h : ℝ) (w : Vec) (hh : 0 ≤ h) :
    (prices D).L k p h w = if 0 < h then price D k p h w + D.c k p else 0 := by
  rcases hh.eq_or_lt with rfl | hp
  · rw [price_empty, ite_eq_right (lt_irrefl (0 : ℝ))]
  · rw [price_group k p hp.ne' w, ite_eq_left hp]

-- Even at share one the merged price uses H_NN. Replace it only in the
-- direction permitted by the form comparison at p and the positive denominator.
private lemma endpoints (D : Data) (m : ℝ → ℝ) (p Y : ℝ) (hY : 0 < Y)
    (ho : ∀ w, qf (D.H .NN p) w ≤ qf (D.H .NA p) w) (w : Vec) :
    mprice D m 1 0 p Y w ≤ price D .NA p Y w ∧
    mprice D m 0 0 p Y w = price D .NN p Y w := by
  constructor
  · simp only [mprice, price, one_mul, sub_self, zero_mul, add_zero, sub_zero]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (ho w) hY.le)
  · simp [mprice, price]

private lemma shiftedChord (D : Data) (a L : ℝ) (O : Vec → ℝ)
    (ha : 0 ≤ a) (hB : ∀ w, 0 ≤ qf D.B w) (hO : Chord O) :
    Chord (fun w => O (eL 2 false - w) + a * qf D.B (eL 2 false - w) - L) := by
  intro x y s t hs ht hst
  have shift : s • (eL 2 false - x) + t • (eL 2 false - y) =
      eL 2 false - (s • x + t • y) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show t = 1 - s by linarith only [hst]]
    ring
  have hmsg := hO (eL 2 false - x) (eL 2 false - y) s t hs ht hst
  have hquad := mul_le_mul_of_nonneg_left
    (chordForm hB (eL 2 false - x) (eL 2 false - y) s t hs ht hst) ha
  rw [shift] at hmsg hquad
  refine (sub_le_sub (add_le_add hmsg hquad) le_rfl).trans (le_of_eq ?_)
  rw [show t = 1 - s by linarith only [hst]]
  ring

-- At a fixed total mass, use C1 with the message O or the constant zero
-- function. The Boolean records whether a positive NA mass is compulsory.
private lemma splitPrice (D : Data) (m : ℝ → ℝ) (p a L : ℝ) (required : Bool)
    (O : Vec → ℝ) (A N : ℝ) (u v : Vec) (hA : 0 ≤ A) (hN : 0 ≤ N) (hY : 0 < A + N)
    (hu : A = 0 → u = 0) (hv : N = 0 → v = 0) (hreq : required = true → 0 < A)
    (ha : 0 ≤ a) (hB : ∀ w, 0 ≤ qf D.B w) (hO : Chord O)
    (hcA : 0 ≤ D.c .NA p) (hcN : 0 ≤ D.c .NN p)
    (ho : ∀ w, qf (D.H .NN p) w ≤ qf (D.H .NA p) w)
    (atOne : ∀ w, O (eL 2 false - w) ≤ L - a * qf D.B (eL 2 false - w) +
      (mprice D m 1 0 p (A + N) w + D.c .NA p))
    (atZero : ∀ w, O (eL 2 false - w) ≤ L - a * qf D.B (eL 2 false - w) +
      (mprice D m 0 0 p (A + N) w + (if required then D.c .NA p + D.c .NN p else D.c .NN p))) :
    O (eL 2 false - u - v) ≤ L - a * qf D.B (eL 2 false - u - v) +
      (prices D).L .NA p A u + (prices D).L .NN p N v := by
  let C := fun w : Vec => O (eL 2 false - w) + a * qf D.B (eL 2 false - w) - L
  have tests : ∀ w, C w ≤ price D .NA p (A + N) w + D.c .NA p ∧
      C w ≤ price D .NN p (A + N) w +
        (if required then D.c .NA p + D.c .NN p else D.c .NN p) := by
    intro w
    obtain ⟨h1, h0⟩ := endpoints D m p (A + N) hY ho w
    have hn := atZero w
    rw [h0] at hn
    dsimp only [C]
    constructor
    · linarith only [atOne w, h1]
    · linarith only [hn]
  have h := (Joint.endpointTestsIff (A + N) (D.c .NA p) (D.c .NN p) required C
    (price D .NA p) (price D .NN p) hY hcA hcN (shiftedChord D a L O ha hB hO)
    (scalePrice D .NA p) (scalePrice D .NN p)).mp tests A N u v hA hN rfl hu hv hreq
  rw [← payment D .NA p A u hA, ← payment D .NN p N v hN] at h
  dsimp only [C] at h
  rw [show eL 2 false - u - v = eL 2 false - (u + v) by abel]
  linarith only [h]

end C4Endpoint

open C4Endpoint

/-- The two marked tests and the four zero-mismatch endpoint tests suffice for
all local price conditions, including the separate root inequality. -/
theorem prices_ok_of_endpoints (D : Data) (l : ℝ) (m : ℝ → ℝ) (hl : 0 < l) (hiso : (1 - qq l) * qf D.B (eL 2 true) ≤ D.K) (hB : ∀ w, 0 ≤ qf D.B w) (hθ : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ D.θN y) (hc : ∀ k y, 0 ≤ y → y ≤ qq l → 0 ≤ D.c k y) (hH : ∀ k y, 0 ≤ y → y ≤ qq l → ∀ w, 0 ≤ qf (D.H k y) w) (ho : ∀ y, 0 ≤ y → y ≤ qq l → ∀ w, qf (D.H .NN y) w ≤ qf (D.H .NA y) w) (h1 : W1 D l) (hz : W1z D l) (h20 : W2at D m l 0 0 (fun y => D.c .NA y + D.c .NN y)) (h24 : W2at D m l 1 0 (D.c .NA)) (h30 : W3at D m l 0 0 (D.c .NN)) (h34 : W3at D m l 1 0 (D.c .NA)) : (prices D).OK l := by
  refine { θN_nonneg := hθ, L_zero := ?_, sub := ?_, v0 := hiso,
           v1 := ?_, v2 := ?_, v3 := ?_ }
  · intro k y
    exact price_empty (D := D) k y 0
  · intro k y hy hyq A N u v hA hN
    exact quadPrice_add_le (g0 := D.g0 k y) (g := D.g k y) u v
      (hH k y hy hyq) (hc k y hy hyq) hA hN
  · intro Y hY x w hw hx hxm
    rw [price_single hl]
    rcases hY.eq_or_lt with hzero | hpos
    · subst Y
      rw [hw rfl, sub_zero, price_empty, add_zero, ite_eq_right (lt_irrefl (0 : ℝ))]
      exact hz x hx hxm
    · rw [price_group .AN _ hpos.ne' w, ite_eq_left hpos]
      have hmin : min (D.θA (pY l x Y)) (D.K - D.θN x) = D.θA (pY l x Y) ∨
          min (D.θA (pY l x Y)) (D.K - D.θN x) = D.K - D.θN x := by
        rcases le_total (D.θA (pY l x Y)) (D.K - D.θN x) with h | h
        · exact Or.inl (min_eq_left h)
        · exact Or.inr (min_eq_right h)
      exact h1 Y x w hpos hx hxm _ hmin
  · intro A N hA hN x u v hu hv hx hxm hpos
    have hY := add_pos_of_pos_of_nonneg hpos hN
    obtain ⟨hxq, hη, hp, hpq, ha⟩ := bounds hl hY.le hx hxm
    have forW2 := fun (O : Vec → ℝ) (hO : Chord O) =>
      splitPrice D m (pY l x (A + N)) (pY l x (A + N) * (1 - rY l (A + N)))
        (D.θN (pY l x (A + N)) * pY l x (A + N)) true O A N u v hA hN hY
        hu hv (fun _ => hpos) ha hB hO (hc .NA _ hp hpq) (hc .NN _ hp hpq) (ho _ hp hpq)
    constructor
    · rw [price_single hl]
      exact forW2 (D.G .NN x (etaY l (A + N))) (chordMsg D .NN x _ hη (hH .NN x hx hxq))
        (fun w => (h24 _ _ w hY hx hxm).1) (fun w => (h20 _ _ w hY hx hxm).1)
    · -- At a root we have separate estimates at both endpoints.
      intro hx0
      have hzero : Chord (fun _ => 0) := by
        intro u' v' s t hs ht hst
        simp
      exact forW2 (fun _ => 0) hzero (fun w => (h24 _ _ w hY hx hxm).2 hx0)
        (fun w => (h20 _ _ w hY hx hxm).2 hx0)
  · intro A N hA hN hY x u v hu hv hx hxm g hg
    obtain ⟨hxq, hη, hp, hpq, ha⟩ := bounds hl hY.le hx hxm
    rw [price_single hl]
    exact splitPrice D m (pY l x (A + N)) (pY l x (A + N) * (1 - rY l (A + N)))
      ((D.K - D.θA x) * (pY l x (A + N) - g) + D.θN (pY l x (A + N)) * g)
      false (D.G .AN x (etaY l (A + N))) A N u v hA hN hY hu hv (by simp)
      ha hB (chordMsg D .AN x _ hη (hH .AN x hx hxq))
      (hc .NA _ hp hpq) (hc .NN _ hp hpq) (ho _ hp hpq)
      (fun w => h34 _ _ w hY hx hxm g hg) (fun w => h30 _ _ w hY hx hxm g hg)

end FPL.Disp.Mixed
end

#print axioms FPL.Disp.Mixed.prices_ok_of_endpoints



noncomputable section
namespace FPL.Disp.Mixed
open FPL

theorem nn_root_pos_and_w2at_iff (B l al mu : ℝ) (m cv : ℝ → ℝ) : (121 / 100 ≤ l → l ≤ 161 / 100 → (∀ (Y : ℝ) (z : Fin 2 → ℝ), 0 ≤ Y → 0 < (toD Low.d B l).G .NN 0 (etaY l Y) z) ∧ ((∀ (Y x : ℝ) (w : Fin 2 → ℝ), 0 < Y → 0 ≤ x → x ≤ xmax l Y → (toD Low.d B l).G .NN x (etaY l Y) (eL 2 false - w) ≤ rhs2 (toD Low.d B l) m l al mu (cv (pY l x Y)) x Y w) ↔ W2at (toD Low.d B l) m l al mu cv)) ∧ (161 / 100 ≤ l → l ≤ 251 / 100 → (∀ (Y : ℝ) (z : Fin 2 → ℝ), 0 ≤ Y → 0 < (toD Window.d B l).G .NN 0 (etaY l Y) z) ∧ ((∀ (Y x : ℝ) (w : Fin 2 → ℝ), 0 < Y → 0 ≤ x → x ≤ xmax l Y → (toD Window.d B l).G .NN x (etaY l Y) (eL 2 false - w) ≤ rhs2 (toD Window.d B l) m l al mu (cv (pY l x Y)) x Y w) ↔ W2at (toD Window.d B l) m l al mu cv)) := by
  -- At x = 0 the ordinary inequality already compares the positive message
  -- against exactly the same right-hand side as the extra root clause.
  have closeW2 (D : Data) (hl : 0 < l)
      (hG : ∀ (h : ℝ) (z : Fin 2 → ℝ), 0 < h → 0 < D.G .NN 0 h z) :
      (∀ (Y : ℝ) (z : Fin 2 → ℝ), 0 ≤ Y → 0 < D.G .NN 0 (etaY l Y) z) ∧
      ((∀ (Y x : ℝ) (w : Fin 2 → ℝ), 0 < Y → 0 ≤ x → x ≤ xmax l Y →
        D.G .NN x (etaY l Y) (eL 2 false - w) ≤
          rhs2 D m l al mu (cv (pY l x Y)) x Y w) ↔ W2at D m l al mu cv) := by
    have pos (Y : ℝ) (z : Fin 2 → ℝ) (_hY : 0 ≤ Y) : 0 < D.G .NN 0 (etaY l Y) z := by
      have hh : 0 < etaY l Y :=
        Real.log_pos (lt_add_of_pos_right (1 : ℝ) (mul_pos hl (Real.exp_pos (-Y))))
      exact hG _ z hh
    refine ⟨pos, ?_⟩
    constructor
    · intro ord Y x w hY hx hm
      have he := ord Y x w hY hx hm
      refine ⟨he, ?_⟩
      intro hx0
      subst x
      exact (pos Y (eL 2 false - w) hY.le).le.trans he
    · intro full Y x w hY hx hm
      exact (full Y x w hY hx hm).1

  -- At zero marginal only the constant coefficient in the marginal survives.
  -- Keep its activity dependence and separate the fixed charge from the row.
  let coeff (T : Tb) : ℝ := Lp.ev T.c0 l
  let row (n : Msg) (u v : ℝ) : ℝ :=
    coeff n.g0 + coeff n.g1 * u + coeff n.g2 * v + coeff n.h11 * u ^ 2 +
      2 * coeff n.h12 * u * v + coeff n.h22 * v ^ 2
  let coord (h : ℝ) (z : Fin 2 → ℝ) (i : Fin 2) : ℝ := (1 - Real.exp (-h)) * z i / h
  have atRoot (d : Dat) (h : ℝ) (z : Fin 2 → ℝ) (hh : 0 < h) :
      (toD d B l).G .NN 0 h z =
        h * row d.n (coord h z 0) (coord h z 1) + coeff d.n.c := by
    simp [Data.G, ip, qf, Fin.sum_univ_two, toD, msgOf, Tb.ev, row, coeff, coord]
    field_simp
    ring

  constructor
  · intro hlo hhi
    refine closeW2 (toD Low.d B l) (by linarith only [hlo]) ?_
    have hrow (u v : ℝ) : row Low.d.n u v = Joint.L u v := by
      norm_num [row, coeff, Low.d, Low.mN, Lp.ev, Joint.L, Joint.F]
      ring
    have hfee : coeff Low.d.n.c = Joint.JL := by
      norm_num [coeff, Low.d, Low.mN, Lp.ev, Joint.JL]
    intro h z hh
    obtain ⟨hq, hc⟩ := (Joint.nnRootLower l (coord h z 0) (coord h z 1)).1 hlo hhi
    rw [atRoot _ _ _ hh, hrow, hfee, hc]
    exact add_pos (mul_pos hh (lt_trans (by norm_num) hq)) (by norm_num)
  · intro hlo hhi
    refine closeW2 (toD Window.d B l) (by linarith only [hlo]) ?_
    have hrow (u v : ℝ) : row Window.d.n u v = Joint.W l u v := by
      norm_num [row, coeff, Window.d, Window.mN, Lp.ev, Joint.W, Joint.F]
      ring
    have hfee : coeff Window.d.n.c = Joint.JW l := by
      norm_num [coeff, Window.d, Window.mN, Lp.ev, Joint.JW]
      ring
    intro h z hh
    obtain ⟨hq, hc⟩ := (Joint.nnRootLower l (coord h z 0) (coord h z 1)).2 hlo hhi
    rw [atRoot _ _ _ hh, hrow, hfee]
    exact add_pos (mul_pos hh (lt_trans (by norm_num) hq)) (lt_of_lt_of_le (by norm_num) hc)

end FPL.Disp.Mixed
end

#print axioms FPL.Disp.Mixed.nn_root_pos_and_w2at_iff
