import Mathlib

/-!
# 0. The definitions of the statement

The definitions the statement of Theorem S uses, and nothing else: independent sets, `cnt G k = i_k`,
the independence number `alpha` and `cutoff = ⌊(2α+1)/3⌋`.

S is claimed, not established.
-/

open Finset
open scoped Classical

noncomputable section

namespace FPL

variable {V : Type} [Fintype V]

/-- `T` is an independent set of `G`. -/
def IsInd (G : SimpleGraph V) (T : Finset V) : Prop := ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v

/-- All independent sets of `G`. -/
def indSets (G : SimpleGraph V) : Finset (Finset V) := univ.filter fun T => IsInd G T

/-- `i_j(G)`, the number of independent sets with exactly `j` vertices. -/
def cnt (G : SimpleGraph V) (j : ℕ) : ℕ := (univ.filter fun T : Finset V => IsInd G T ∧ T.card = j).card

/-- `α(G)`, the largest size of an independent set. -/
def alpha (G : SimpleGraph V) : ℕ := (univ.filter fun T : Finset V => IsInd G T).sup Finset.card

/-- The cutoff `⌊(2α+1)/3⌋`. -/
def cutoff (G : SimpleGraph V) : ℕ := (2 * alpha G + 1) / 3

@[simp] lemma mem_indSets {G : SimpleGraph V} {T : Finset V} : T ∈ indSets G ↔ IsInd G T := by
  simp [indSets]

lemma IsInd.mono {G : SimpleGraph V} {S T : Finset V} (h : IsInd G T) (hs : S ⊆ T) : IsInd G S :=
  fun u hu v hv => h u (hs hu) v (hs hv)

lemma isInd_empty (G : SimpleGraph V) : IsInd G ∅ := fun u hu => by simp at hu

lemma IsInd.card_le_alpha {G : SimpleGraph V} {T : Finset V} (h : IsInd G T) : T.card ≤ alpha G :=
  Finset.le_sup (f := Finset.card) (by simpa using h)

/-- There is an independent set with `α` vertices. -/
lemma exists_isInd_card_eq_alpha (G : SimpleGraph V) : ∃ T : Finset V, IsInd G T ∧ T.card = alpha G := by
  have hne : (univ.filter fun T : Finset V => IsInd G T).Nonempty := ⟨∅, by simpa using isInd_empty G⟩
  obtain ⟨T, hT, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨T, by simpa using hT, h.symm⟩

lemma cnt_eq (G : SimpleGraph V) (j : ℕ) : cnt G j = ((indSets G).filter fun T => T.card = j).card := by
  simp only [cnt, indSets, Finset.filter_filter]

/-- `i_j > 0` for `j ≤ α`. -/
lemma cnt_pos {G : SimpleGraph V} {j : ℕ} (hj : j ≤ alpha G) : 0 < cnt G j := by
  obtain ⟨T, hT, hc⟩ := exists_isInd_card_eq_alpha G
  obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq (s := T) (n := j) (by omega)
  exact Finset.card_pos.2 ⟨S, by simpa [cnt] using And.intro (hT.mono hST) hS⟩

end FPL

#print axioms FPL.exists_isInd_card_eq_alpha
#print axioms FPL.cnt_pos
