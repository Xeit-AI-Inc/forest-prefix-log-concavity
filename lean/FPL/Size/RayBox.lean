import FPL.Size.RayCover
import FPL.Size.RayTransfer

namespace FPL.Size.Ray

lemma param {x m a b : ℝ} (hm : 0 < m) (h : a ≤ m*x) (k : m*x < b) :
    ∃ i : ℝ, 0 ≤ i ∧ x = (a+b*i)/(m+m*i) := by
  have h0 := sub_pos.mpr k
  let i := (m*x-a)/(b-m*x)
  have hi : 0 ≤ i := div_nonneg (sub_nonneg.mpr h) h0.le
  refine ⟨i,hi, (eq_div_iff (by positivity : m+m*i ≠ 0)).2 ?_⟩
  have he : i * (b-m*x) = m*x-a := div_mul_cancel₀ _ h0.ne'
  linarith only [he]

theorem interior (j : Bool) {l h u : ℝ} (hl : 163/100 ≤ l) (hl' : l < 271/100)
    (hh : 0 < h) (hh' : h < 1) (hu : 0 ≤ u) (hu' : u < 1) : 0 ≤ score j l h u := by
  obtain ⟨a,b,c,d,e,f,g,k,hp⟩ := cover j hh.le hh' hl hl'
  obtain ⟨i,hi,ei⟩ := param (by norm_num : (0:ℝ) < 1000) e f
  obtain ⟨w,hw,ew⟩ := param (by norm_num : (0:ℝ) < 100) g k
  obtain ⟨v,hv,ev⟩ := param (x := u) (a := 0) (b := 1) (by norm_num : (0:ℝ) < 1)
    (by linarith) (by linarith)
  simp only [one_mul, zero_add] at ev
  rw [ei] at hh hh' ⊢
  rw [ew] at hl ⊢
  rw [ev]
  refine transfer j ?_ (by positivity) ?_ (by positivity) hv (by positivity) hl hh'.le
    (fun q => rectOK (hp q) hi hw hv)
  · exact (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < 100+100*w)).1 (by linarith)
  · exact (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < 1000+1000*i)).1 hh

/- Extend the score, not the logarithm at zero. Apply this once per coordinate. -/
lemma face (f : ℝ → ℝ) {a x b : ℝ} (hab : a < b) (lo : a ≤ x) (hi : x ≤ b)
    (hc : ContinuousAt f x) (inside : ∀ y, a < y → y < b → 0 ≤ f y) : 0 ≤ f x := by
  have hx : x ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨lo,hi⟩
  have inc : f '' Set.Ioo a b ⊆ Set.Ici 0 := by
    rintro _ ⟨y,hy,rfl⟩
    exact inside y hy.1 hy.2
  exact (closure_minimal inc isClosed_Ici) (mem_closure_image hc hx)

set_option maxHeartbeats 1500000 in
lemma cont (j : Bool) {l h u : ℝ → ℝ} {x : ℝ}
    (a : ContinuousAt l x) (b : ContinuousAt h x) (c : ContinuousAt u x)
    (hl : 0 < l x) (hh : 0 < h x) (hu : 0 ≤ u x) :
    ContinuousAt (fun y => score j (l y) (h y) (u y)) x := by
  cases j <;> simp only [score, Bool.false_eq_true, ite_false, ite_true, P, Q] <;>
    fun_prop (disch := positivity)

theorem rectangle_score (j : Bool) {l h u : ℝ} (hl : 163/100 ≤ l) (hl' : l ≤ 271/100)
    (hh : 0 < h) (hh' : h ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) : 0 ≤ score j l h u := by
  have l0 : 0 < l := by linarith
  refine face (fun x => score j x h u) (by norm_num) hl hl'
    (cont j continuousAt_id continuousAt_const continuousAt_const l0 hh hu) ?_
  intro L L0 L1
  have Lp : 0 < L := by linarith
  refine face (fun x => score j L x u) (by norm_num) hh.le hh'
    (cont j continuousAt_const continuousAt_id continuousAt_const Lp hh hu) ?_
  intro H H0 H1
  refine face (fun x => score j L H x) (by norm_num) hu hu'
    (cont j continuousAt_const continuousAt_const continuousAt_id Lp H0 hu) ?_
  exact fun _ U0 U1 => interior j L0.le L1 H0 H1 U0.le U1

end FPL.Size.Ray

#print axioms FPL.Size.Ray.rectangle_score
