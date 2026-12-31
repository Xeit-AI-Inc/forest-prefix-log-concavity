import FPL.HardCore.Core.Defs

/-!
# 3.1: expectations under the hard-core measure

`toggle`: putting a vertex `a` into an independent set that has no neighbour of `a` multiplies its weight by `λ`.  So
for every function `f`, `E[1_{a∈S} f(S)] = λ E[1_{a ∉ S, a free} f(S ∪ {a})]`, where `a` is free if no vertex of `S`
is a neighbour of `a`.  Every graph; no forest is assumed in this file.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore.Core

variable {V : Type} [Fintype V]

/-! ## Linearity -/

section Law
variable {Ω : Type} [Fintype Ω] (P : Ω → ℝ)

lemma ex_add (f g : Ω → ℝ) : ex P (fun x => f x + g x) = ex P f + ex P g := by
  simp only [ex, mul_add, sum_add_distrib]

lemma ex_sub (f g : Ω → ℝ) : ex P (fun x => f x - g x) = ex P f - ex P g := by
  simp only [ex, mul_sub, sum_sub_distrib]

lemma ex_mul_left (c : ℝ) (f : Ω → ℝ) : ex P (fun x => c * f x) = c * ex P f := by
  simp only [ex, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    ex P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ex P (f i) := by
  simp only [ex, mul_sum]
  exact sum_comm

end Law

/-! ## The measure -/

variable (G : SimpleGraph V) {l : ℝ}

set_option linter.unusedSectionVars false

lemma Z_pos (hl : 0 < l) : 0 < Z G l := by
  refine sum_pos' (fun T _ => ?_) ⟨∅, mem_univ _, ?_⟩
  · split_ifs <;> positivity
  · rw [ite_eq_left (isInd_empty G)]; positivity

lemma hc_nonneg (hl : 0 < l) (T : Finset V) : 0 ≤ hc G l T := by
  refine div_nonneg ?_ (Z_pos G hl).le
  split_ifs <;> positivity

lemma hc_eq_zero {T : Finset V} (h : ¬ IsInd G T) : hc G l T = 0 := by
  rw [hc, ite_eq_right h, zero_div]

/-- Two functions that agree on independent sets have the same mean. -/
lemma ex_congr {f g : Finset V → ℝ} (h : ∀ T, IsInd G T → f T = g T) : ex (hc G l) f = ex (hc G l) g := by
  refine sum_congr rfl fun T _ => ?_
  by_cases hT : IsInd G T
  · rw [h T hT]
  · rw [hc_eq_zero G hT, zero_mul, zero_mul]

lemma ex_const (hl : 0 < l) (c : ℝ) : ex (hc G l) (fun _ => c) = c := by
  have h1 : ∑ T : Finset V, hc G l T = 1 := by
    unfold hc
    rw [← sum_div]
    exact div_self (Z_pos G hl).ne'
  rw [ex, ← sum_mul, h1, one_mul]

/-- The probability of an event is the mean of its indicator. -/
lemma pr_eq_ex (P : Finset V → Prop) : pr (hc G l) P = ex (hc G l) (fun T => if P T then 1 else 0) := by
  refine sum_congr rfl fun T _ => ?_
  by_cases h : P T <;> simp [h]

/-! ## The toggle identity -/

/-- No vertex of `T` is a neighbour of `a`. -/
def Free (G : SimpleGraph V) (T : Finset V) (a : V) : Prop := ∀ u ∈ T, ¬ G.Adj a u

/-- A vertex of an independent set is free. -/
lemma free_of_mem {T : Finset V} (hT : IsInd G T) {a : V} (ha : a ∈ T) : Free G T a :=
  fun u hu => hT a ha u hu

lemma isInd_insert {T : Finset V} {a : V} : IsInd G (insert a T) ↔ IsInd G T ∧ Free G T a := by
  constructor
  · intro h
    exact ⟨h.mono (subset_insert _ _),
      fun u hu => h a (mem_insert_self _ _) u (mem_insert_of_mem hu)⟩
  · rintro ⟨h, hf⟩ u hu v hv
    rcases mem_insert.1 hu with e1 | hu <;> rcases mem_insert.1 hv with e2 | hv
    · rw [e1, e2]; exact G.irrefl
    · rw [e1]; exact hf v hv
    · rw [e2]; exact fun hh => hf u hu hh.symm
    · exact h u hu v hv

/-- `E[1_{a∈S} f(S)] = λ E[1_{a∉S, a free} f(S ∪ {a})]`. -/
theorem toggle (a : V) (f : Finset V → ℝ) :
    ex (hc G l) (fun T => if a ∈ T then f T else 0) =
      l * ex (hc G l) (fun T => if a ∉ T ∧ Free G T a then f (insert a T) else 0) := by
  have key : ∑ T ∈ univ.filter (fun T => IsInd G T ∧ a ∈ T), hc G l T * f T =
      ∑ T ∈ univ.filter (fun T => IsInd G T ∧ a ∉ T ∧ Free G T a), l * (hc G l T * f (insert a T)) := by
    refine sum_nbij' (fun T => T.erase a) (fun T => insert a T) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨-, hI, ha⟩ := mem_filter.1 hT
      exact mem_filter.2 ⟨mem_univ _, hI.mono (erase_subset _ _), notMem_erase _ _,
        fun u hu => hI a ha u (mem_of_mem_erase hu)⟩
    · intro T hT
      obtain ⟨-, hI, -, hf⟩ := mem_filter.1 hT
      exact mem_filter.2 ⟨mem_univ _, (isInd_insert G).2 ⟨hI, hf⟩, mem_insert_self _ _⟩
    · intro T hT
      exact insert_erase (mem_filter.1 hT).2.2
    · intro T hT
      exact erase_insert (mem_filter.1 hT).2.2.1
    · intro T hT
      obtain ⟨-, hI, ha⟩ := mem_filter.1 hT
      have hI' : IsInd G (T.erase a) := hI.mono (erase_subset _ _)
      have hc1 : hc G l T = l * hc G l (T.erase a) := by
        rw [hc, hc, ite_eq_left hI, ite_eq_left hI', ← card_erase_add_one ha, pow_succ]
        ring
      simp only [insert_erase ha, hc1]
      ring
  have e1 : ex (hc G l) (fun T => if a ∈ T then f T else 0) =
      ∑ T ∈ univ.filter (fun T => IsInd G T ∧ a ∈ T), hc G l T * f T := by
    rw [sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases hI : IsInd G T
    · simp [hI, mul_ite]
    · simp [hI, hc_eq_zero G hI]
  have e2 : ex (hc G l) (fun T => if a ∉ T ∧ Free G T a then f (insert a T) else 0) =
      ∑ T ∈ univ.filter (fun T => IsInd G T ∧ a ∉ T ∧ Free G T a), hc G l T * f (insert a T) := by
    rw [sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases hI : IsInd G T
    · simp only [hI, true_and, mul_ite, mul_zero]
    · simp [hI, hc_eq_zero G hI]
  rw [e1, e2, key, mul_sum]

/-- `p_v > 0`. -/
lemma pv_pos (hl : 0 < l) (v : V) : 0 < pv G l v := by
  refine sum_pos' (fun T _ => ?_) ⟨{v}, mem_univ _, ?_⟩
  · split_ifs
    exacts [hc_nonneg G hl T, le_rfl]
  · have h : IsInd G {v} := fun a ha b hb => by
      rw [mem_singleton.1 ha, mem_singleton.1 hb]; exact G.irrefl
    rw [ite_eq_left (mem_singleton_self v), hc, ite_eq_left h]
    exact div_pos (pow_pos hl _) (Z_pos G hl)

end FPL.HardCore.Core

#print axioms FPL.HardCore.Core.toggle
#print axioms FPL.HardCore.Core.pv_pos
