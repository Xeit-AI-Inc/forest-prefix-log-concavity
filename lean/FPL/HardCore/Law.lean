import FPL.Setting

/-!
# 3.4: the law and a heaviest set

The hard-core measure is a probability law, and a heaviest set exists.

S is claimed, not established.
-/

open FPL.IsLaw
open Finset
open scoped Classical

namespace FPL.HardCore

variable {V : Type} [Fintype V]

lemma Z_pos (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) : 0 < Z G l := by
  refine Finset.sum_pos' (fun T _ => by split_ifs <;> positivity) ⟨∅, mem_univ _, ?_⟩
  rw [ite_eq_left (show IsInd G ∅ from fun u hu => absurd hu (Finset.notMem_empty u))]
  positivity

theorem s2_law (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) : IsLaw (hc G l) where
  nonneg T := div_nonneg (by split_ifs <;> positivity) (Z_pos G hl).le
  sum_one := by
    simp only [hc]
    rw [← Finset.sum_div]
    exact div_self (Z_pos G hl).ne'

theorem s2_heaviest (G : SimpleGraph V) (l : ℝ) : ∃ A, Heaviest G l A := by
  have hne : (univ.filter fun T : Finset V => IsInd G T).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun u hu => absurd hu (Finset.notMem_empty u)⟩⟩
  obtain ⟨A, hA, h⟩ := Finset.exists_max_image _ (wt G l) hne
  exact ⟨A, (mem_filter.1 hA).2, fun B hB => h B (mem_filter.2 ⟨mem_univ _, hB⟩)⟩

end FPL.HardCore

#print axioms FPL.HardCore.s2_law
#print axioms FPL.HardCore.s2_heaviest
