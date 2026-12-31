import FPL.Defs

/-!
# 1.B: from the cutoff on the sequence does not increase

From the cutoff `⌊(2α+1)/3⌋` on the sequence `i_k` of a forest can only decrease, by two lines of counting.  The
corollary 1.B (strict log-concavity at every ascent) uses it, and so does unimodality from 1.1.

S is claimed, not established.
-/

open Finset
open scoped Classical

noncomputable section

namespace FPL

variable {V : Type} [Fintype V]

/-- The vertices that can be added to the independent set `T`. -/
def addable (G : SimpleGraph V) (T : Finset V) : Finset V :=
  univ.filter fun v => v ∉ T ∧ IsInd G (insert v T)

/-- In a forest, at most `2 (α - |T|)` vertices can be added to an independent set `T`:
the forest has a proper 2-colouring, and each colour class of addable vertices extends `T`. -/
theorem card_addable_le {G : SimpleGraph V} (hG : G.IsAcyclic) {T : Finset V} (hT : IsInd G T) :
    (addable G T).card ≤ 2 * (alpha G - T.card) := by
  obtain ⟨col⟩ := hG.colorable_two
  have key : ∀ i : Fin 2, ((addable G T).filter fun v => col v = i).card ≤ alpha G - T.card := by
    intro i
    set F := (addable G T).filter fun v => col v = i with hF
    have hdisj : Disjoint T F := by
      rw [Finset.disjoint_left]
      intro v hv hvF
      simp [hF, addable] at hvF
      exact hvF.1.1 hv
    have hind : IsInd G (T ∪ F) := by
      intro u hu v hv huv
      have mixed : ∀ a ∈ T, ∀ b ∈ F, ¬ G.Adj a b := by
        intro a ha b hb hab
        simp [hF, addable] at hb
        exact hb.1.2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_self _ _) hab
      rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
      · exact hT u hu v hv huv
      · exact mixed u hu v hv huv
      · exact mixed v hv u hu huv.symm
      · have hcu : col u = i := by simp [hF] at hu; exact hu.2
        have hcv : col v = i := by simp [hF] at hv; exact hv.2
        exact col.valid huv (hcu.trans hcv.symm)
    have h := hind.card_le_alpha
    rw [Finset.card_union_of_disjoint hdisj] at h
    omega
  have hsplit : (addable G T).card =
      ((addable G T).filter fun v => col v = 0).card + ((addable G T).filter fun v => col v = 1).card := by
    have h1 : ((addable G T).filter fun v => col v = 1) = (addable G T).filter fun v => ¬ col v = 0 := by
      apply Finset.filter_congr
      intro v _
      constructor
      · intro h; rw [h]; decide
      · intro h; omega
    rw [h1, Finset.card_filter_add_card_filter_not]
  have h0 := key 0
  have h1 := key 1
  omega

/-- Counting independent `(k+1)`-sets with a marked vertex: `(k+1) i_{k+1} ≤ 2 (α - k) i_k`. -/
theorem succ_mul_cnt_succ_le {G : SimpleGraph V} (hG : G.IsAcyclic) (k : ℕ) :
    (k + 1) * cnt G (k + 1) ≤ 2 * (alpha G - k) * cnt G k := by
  set I := fun j => (indSets G).filter fun T => T.card = j with hI
  have hL : ((I (k + 1)).sigma fun T => T).card = (k + 1) * cnt G (k + 1) := by
    rw [Finset.card_sigma, cnt_eq, mul_comm]
    exact Finset.sum_const_nat fun T hT => (Finset.mem_filter.1 hT).2
  have hR : ((I k).sigma fun T => addable G T).card ≤ 2 * (alpha G - k) * cnt G k := by
    rw [Finset.card_sigma, cnt_eq, mul_comm]
    refine le_trans (Finset.sum_le_card_nsmul (I k) _ (2 * (alpha G - k)) ?_) (by simp [hI])
    intro T hT
    obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
    have := card_addable_le hG (mem_indSets.1 hT1)
    rwa [hT2] at this
  refine hL ▸ le_trans ?_ hR
  refine Finset.card_le_card_of_injOn (fun x => ⟨x.1.erase x.2, x.2⟩) ?_ ?_
  · intro x hx
    obtain ⟨T, v⟩ := x
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hx ⊢
    obtain ⟨hT, hv⟩ := hx
    obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
    have hTi := mem_indSets.1 hT1
    refine ⟨Finset.mem_filter.2 ⟨mem_indSets.2 (hTi.mono (Finset.erase_subset _ _)), ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hv, hT2]; omega
    · simp only [addable, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.notMem_erase _ _, by rwa [Finset.insert_erase hv]⟩
  · rintro ⟨T, v⟩ hx ⟨T', v'⟩ hx' h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hx hx'
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, rfl⟩ := h
    have : T = T' := by
      rw [← Finset.insert_erase hx.2, ← Finset.insert_erase hx'.2, h1]
    subst this
    rfl

/-- **[1, remark] The tail.** From the cutoff on, the independence sequence of a forest does not increase. -/
theorem cnt_succ_le_of_cutoff_le {G : SimpleGraph V} (hG : G.IsAcyclic) {k : ℕ} (hk : cutoff G ≤ k) :
    cnt G (k + 1) ≤ cnt G k := by
  have h := succ_mul_cnt_succ_le hG k
  have h2 : 2 * (alpha G - k) ≤ k + 1 := by unfold cutoff at hk; omega
  have h3 : (k + 1) * cnt G (k + 1) ≤ (k + 1) * cnt G k := le_trans h (Nat.mul_le_mul_right _ h2)
  exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)

/-- **[1, remark] Unimodality from the prefix.** If `i_{k-1} i_{k+1} ≤ i_k²` for all
`1 ≤ k < cutoff`, the whole sequence of the forest increases up to some rank and decreases from there. -/
theorem unimodal_of_prefix_logConcave {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hS : ∀ k, 1 ≤ k → k < cutoff G → cnt G (k - 1) * cnt G (k + 1) ≤ cnt G k ^ 2) :
    ∃ p, (∀ j < p, cnt G j ≤ cnt G (j + 1)) ∧ (∀ j, p ≤ j → cnt G (j + 1) ≤ cnt G j) := by
  have hex : ∃ j, cnt G (j + 1) ≤ cnt G j := ⟨cutoff G, cnt_succ_le_of_cutoff_le hG le_rfl⟩
  refine ⟨Nat.find hex, fun j hj => ?_, fun j hj => ?_⟩
  · have := Nat.find_min hex hj
    omega
  · induction j, hj using Nat.le_induction with
    | base => exact Nat.find_spec hex
    | succ n hn ih =>
      by_cases hc : cutoff G ≤ n + 1
      · exact cnt_succ_le_of_cutoff_le hG hc
      · have hlc := hS (n + 1) (by omega) (by omega)
        rw [show n + 1 - 1 = n from rfl] at hlc
        have hcut : cutoff G ≤ alpha G ∨ alpha G = 0 := by unfold cutoff; omega
        have hpos : 0 < cnt G n := cnt_pos (by
          rcases hcut with h | h
          · omega
          · unfold cutoff at hc; omega)
        have h2 : cnt G n * cnt G (n + 1 + 1) ≤ cnt G n * cnt G (n + 1) := by
          refine le_trans hlc ?_
          rw [sq]
          exact Nat.mul_le_mul_right _ ih
        exact Nat.le_of_mul_le_mul_left h2 hpos

end FPL

#print axioms FPL.card_addable_le
#print axioms FPL.succ_mul_cnt_succ_le
#print axioms FPL.cnt_succ_le_of_cutoff_le
#print axioms FPL.unimodal_of_prefix_logConcave
