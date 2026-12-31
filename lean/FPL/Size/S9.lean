import FPL.Setting
import FPL.Size.Defs

/-!
# 5.7: the size inequality for a given rooting

`s9_1_core` is the proof of 5.7 for a given rooting, from the facts 3.1(b) and (c) about it.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Size.S9

variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : ℝ}

/-! ## Elementary facts about `p_v` -/

/-- Weight of a set. -/
noncomputable def wgt (G : SimpleGraph V) (l : ℝ) (T : Finset V) : ℝ := if IsInd G T then l ^ T.card else 0

omit [Fintype V] in
lemma wgt_nonneg (hl : 0 < l) (T : Finset V) : 0 ≤ wgt G l T := by unfold wgt; split_ifs <;> positivity

lemma Z_pos (G : SimpleGraph V) (hl : 0 < l) : 0 < Z G l := by
  refine Finset.sum_pos' (fun T _ => wgt_nonneg hl T) ⟨∅, mem_univ _, ?_⟩
  rw [ite_eq_left (show IsInd G ∅ from fun u hu => absurd hu (Finset.notMem_empty u))]
  positivity

lemma pv_sum (G : SimpleGraph V) (l : ℝ) (v : V) :
    pv G l v = ∑ T : Finset V, if v ∈ T then hc G l T else 0 := by
  unfold pv pr
  exact Finset.sum_congr rfl fun T _ => by congr

lemma pv_eq (G : SimpleGraph V) (l : ℝ) (v : V) :
    pv G l v = (∑ T ∈ univ.filter (fun T : Finset V => v ∈ T), wgt G l T) / Z G l := by
  rw [pv_sum, ← Finset.sum_filter, Finset.sum_div]
  rfl

lemma pv_nonneg (G : SimpleGraph V) (hl : 0 < l) (v : V) : 0 ≤ pv G l v := by
  rw [pv_eq]
  exact div_nonneg (Finset.sum_nonneg fun T _ => wgt_nonneg hl T) (Z_pos G hl).le

/-- `y ≤ q (1 - x)` for the probabilities `y`, `x` of the two ends of an edge. -/
lemma pv_adj_le (hl : 0 < l) {u v : V} (h : G.Adj u v) : pv G l u ≤ qq l * (1 - pv G l v) := by
  have hZ := Z_pos G hl
  set a := ∑ T ∈ univ.filter (fun T : Finset V => u ∈ T), wgt G l T with ha
  set b := ∑ T ∈ univ.filter (fun T : Finset V => v ∈ T), wgt G l T with hb
  have hvu : v ≠ u := h.ne'
  have h1 : a = l * ∑ T ∈ univ.filter (fun T : Finset V => u ∈ T ∧ IsInd G T), l ^ (T.erase u).card := by
    rw [ha, Finset.mul_sum, ← Finset.filter_filter, Finset.sum_filter (p := fun T => IsInd G T)]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hu : u ∈ T := (mem_filter.1 hT).2
    unfold wgt
    split_ifs
    · rw [← pow_succ', Finset.card_erase_add_one hu]
    · rfl
  have h2 : ∑ T ∈ univ.filter (fun T : Finset V => u ∈ T ∧ IsInd G T), l ^ (T.erase u).card ≤
      ∑ T ∈ univ.filter (fun T : Finset V => u ∉ T ∧ v ∉ T), wgt G l T := by
    have hinj : Set.InjOn (fun T : Finset V => T.erase u)
        (univ.filter (fun T : Finset V => u ∈ T ∧ IsInd G T) : Finset (Finset V)) := by
      intro T hT T' hT' he
      rw [Finset.mem_coe, mem_filter] at hT hT'
      dsimp only at he
      rw [← Finset.insert_erase hT.2.1, ← Finset.insert_erase hT'.2.1, he]
    have e : ∑ T ∈ univ.filter (fun T : Finset V => u ∈ T ∧ IsInd G T), l ^ (T.erase u).card =
        ∑ T ∈ (univ.filter (fun T : Finset V => u ∈ T ∧ IsInd G T)).image (fun T => T.erase u), wgt G l T := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hI := (mem_filter.1 hT).2.2
      unfold wgt
      rw [ite_eq_left (show IsInd G (T.erase u) from fun a ha b hb =>
        hI a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))]
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun T _ _ => wgt_nonneg hl T
    intro T hT
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨-, hu, hI⟩ := mem_filter.1 hT'
    refine mem_filter.2 ⟨mem_univ _, Finset.notMem_erase _ _, fun hv => ?_⟩
    exact hI u hu v (Finset.mem_of_mem_erase hv) h
  have h3 : a + ∑ T ∈ univ.filter (fun T : Finset V => u ∉ T ∧ v ∉ T), wgt G l T + b ≤ Z G l := by
    have hZe : Z G l = ∑ T : Finset V, wgt G l T := rfl
    rw [hZe, ha, hb, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun T _ => ?_
    by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
    · have : wgt G l T = 0 := by
        unfold wgt; exact ite_eq_right fun hI => hI u hu v hv h
      simp [this]
    all_goals simp [hu, hv]
  rw [pv_eq, pv_eq, ← ha, ← hb]
  have e : qq l * (1 - b / Z G l) = (l / (1 + l) * (Z G l - b)) / Z G l := by unfold qq; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

lemma meanS_eq (G : SimpleGraph V) (l : ℝ) : meanS G l = ∑ v, pv G l v := by
  simp only [pv_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-! ## The sum over all vertices -/

lemma w_eq (R : Rooting G) (hl : 0 < l) (v : V) : R.w l v = ∏ c ∈ R.ch v, (1 - R.r l c) := by
  unfold Rooting.w
  rw [Rooting.rho, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hl.ne']
  exact Finset.prod_attach (R.ch v) fun c => 1 - R.rho l c / (1 + R.rho l c)

/-- `f` at the parent, `0` at a root. -/
noncomputable def atPar (R : Rooting G) (f : V → ℝ) (v : V) : ℝ := match R.par v with
  | none => 0
  | some u => f u

lemma sum_ch (R : Rooting G) (f g : V → ℝ) :
    ∑ v, f v * ∑ c ∈ R.ch v, g c = ∑ c, atPar R f c * g c := by
  simp only [Finset.mul_sum, Rooting.ch, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold atPar
  cases h : R.par c with
  | none => simp
  | some u => simp

/-- The telescoping argument of the size bound 5.8. -/
lemma telescope (R : Rooting G) (hl : 0 < l) (hr : ∀ v, R.r l v < 1) (f c : V → ℝ)
    (h : ∀ v, 0 ≤ f v * Real.log (R.w l v) - atPar R f v * Real.log (1 - R.r l v) + c v) : 0 ≤ ∑ v, c v := by
  have h1 := Finset.sum_nonneg fun v (_ : v ∈ univ) => h v
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
  have h2 : ∑ v, f v * Real.log (R.w l v) = ∑ v, atPar R f v * Real.log (1 - R.r l v) := by
    rw [← sum_ch R f fun v => Real.log (1 - R.r l v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [w_eq R hl, Real.log_prod fun c _ => (sub_pos.2 (hr c)).ne']
  linarith

/-! ## The size bound (5.8) for given data -/

theorem s9_1_core {vk : ℝ} (hl : 0 < l) (fa fb : ℝ → ℝ) (ha : fa 0 ≤ 0) (hb : fb 0 ≤ 0)
    (h : SizeOK l vk fa fb) (R : Rooting G)
    (h1b : ∀ v, 0 < R.rho l v)
    (h1c : ∀ v, pv G l v = (1 - R.pi l v) * R.r l v ∧ pv G l v / R.rho l v = 1 - R.pi l v - pv G l v ∧
      0 < pv G l v ∧ R.r l v ≤ qq l)
    (A : Finset V) (hA : IsInd G A) :
    2 / 3 * (A.card : ℝ) ≤ meanS G l + vk * ∑ v ∈ A, pv G l v := by
  have q0 : 0 < qq l := by unfold qq; positivity
  have q1 : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
  set p := pv G l with hp
  let f : V → ℝ := fun v => if v ∈ A then fa (p v) else fb (p v)
  let c : V → ℝ := fun v => if v ∈ A then (1 + vk) * p v - 2 / 3 else p v
  have key : 0 ≤ ∑ v, c v := by
    refine telescope R hl (fun v => (h1c v).2.2.2.trans_lt q1) f c fun v => ?_
    obtain ⟨c1, c2, c3, c4⟩ := h1c v
    have hrho := h1b v
    have hr1 : 0 < 1 - R.r l v := by linarith
    -- `x/(λϱ) = w_v`
    have hw : ∀ ϱ, ϱ = 1 - R.pi l v - p v → p v / (l * ϱ) = R.w l v := by
      intro ϱ h
      rw [h, ← c2]
      unfold Rooting.w
      field_simp
    cases hpar : R.par v with
    | none =>
      have hpi : R.pi l v = 0 := by unfold Rooting.pi; rw [hpar]
      have hat : atPar R f v = 0 := by unfold atPar; rw [hpar]
      rw [hpi] at c1 c2 hw
      have hpq : p v ≤ qq l := by rw [c1]; linarith
      have hlog : 0 ≤ Real.log (1 / (1 - p v)) :=
        Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
      rw [hat, zero_mul, sub_zero]
      by_cases hv : v ∈ A
      · have := h.I1 (p v) 0 ⟨c3.le, le_rfl, by simpa using hpq, by nlinarith⟩ c3
        rw [hw _ (by ring), show (1 - 0 : ℝ) / (1 - p v - 0) = 1 / (1 - p v) by simp] at this
        simp only [f, c, ite_eq_left hv]
        nlinarith [mul_nonneg (neg_nonneg.2 hb) hlog]
      · have := h.I2 0 (p v) ⟨le_rfl, c3.le, by nlinarith, by simpa using hpq⟩ c3
        rw [hw _ (by ring), show (1 - 0 : ℝ) / (1 - 0 - p v) = 1 / (1 - p v) by simp] at this
        simp only [f, c, ite_eq_right hv]
        nlinarith [mul_nonneg (neg_nonneg.2 ha) hlog]
    | some u =>
      have hpi : R.pi l v = p u := by unfold Rooting.pi; rw [hpar]
      have hat : atPar R f v = f u := by unfold atPar; rw [hpar]
      rw [hpi] at c1 c2 hw
      have hadj : G.Adj v u := (R.adj_iff v u).2 (.inl hpar)
      have d1 : p v ≤ qq l * (1 - p u) := pv_adj_le hl hadj
      have d2 : p u ≤ qq l * (1 - p v) := pv_adj_le hl hadj.symm
      have u0 : 0 ≤ p u := pv_nonneg G hl u
      have hu1 : 0 < 1 - p u := by nlinarith
      have hϱ : 1 - p u - p v = (1 - p u) * (1 - R.r l v) := by rw [c1]; ring
      -- `(1-y)/ϱ = 1/(1-r_v)`
      have hz : Real.log ((1 - p u) / (1 - p u - p v)) = -Real.log (1 - R.r l v) := by
        rw [hϱ, ← Real.log_inv]; congr 1; field_simp
      rw [hat]
      by_cases hv : v ∈ A
      · have hu : u ∉ A := fun hu => hA v hv u hu hadj
        have := h.I1 (p v) (p u) ⟨c3.le, u0, d1, d2⟩ c3
        rw [hw _ (by ring), show 1 - p v - p u = 1 - p u - p v by ring, hz] at this
        simp only [f, c, ite_eq_left hv, ite_eq_right hu]
        linarith
      · by_cases hu : u ∈ A
        · have := h.I2 (p u) (p v) ⟨u0, c3.le, d2, d1⟩ c3
          rw [hw _ rfl, hz] at this
          simp only [f, c, ite_eq_left hu, ite_eq_right hv]
          linarith
        · have := h.I3 (p u) (p v) ⟨u0, c3.le, d2, d1⟩ c3
          rw [hw _ rfl, hz] at this
          simp only [f, c, ite_eq_right hu, ite_eq_right hv]
          linarith
  have e : ∑ v, c v = ∑ v, p v + ∑ v ∈ A, (vk * p v - 2 / 3) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ A) c,
      ← Finset.sum_filter_add_sum_filter_not univ (· ∈ A) p, Finset.filter_univ_mem]
    have e1 : ∑ v ∈ A, c v = ∑ v ∈ A, p v + ∑ v ∈ A, (vk * p v - 2 / 3) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [c, ite_eq_left hv]; ring
    have e2 : ∑ v ∈ univ.filter (· ∉ A), c v = ∑ v ∈ univ.filter (· ∉ A), p v :=
      Finset.sum_congr rfl fun v hv => by simp only [c, ite_eq_right (mem_filter.1 hv).2]
    rw [e1, e2]; ring
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at key
  rw [meanS_eq, ← hp]
  linarith

end FPL.Size.S9
