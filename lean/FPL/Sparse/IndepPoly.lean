import FPL.Rank
import FPL.Sparse.Census.LogConcave

/-!
# 4.4 and 4.5: the independence polynomial of a vertex set

`ipoly G U = ∑_T x^{|T|}` over the independent sets `T ⊆ U`.  Its coefficients are the numbers `i_j` (`coeff_ipoly_univ`), vertex
sets without an edge between them multiply (`ipoly_union`), and one vertex splits off (`ipoly_vertex`).

S is claimed, not established.
-/

open Finset Polynomial
open scoped Classical

namespace FPL.Sparse.Census

section Graph
open FPL
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The independence polynomial of the vertex set `U`. -/
noncomputable def ipoly (U : Finset V) : ℕ[X] := ∑ T ∈ U.powerset.filter (fun T => IsInd G T), X ^ T.card

lemma coeff_ipoly_univ (j : ℕ) : (ipoly G univ).coeff j = cnt G j := by
  rw [ipoly, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, powerset_univ, filter_filter, cnt]
  simp only [Nat.cast_id]
  congr 1
  ext T
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr_right fun _ => eq_comm

lemma ipoly_empty : ipoly G (∅ : Finset V) = 1 := by
  have : (∅ : Finset V).powerset.filter (fun T => IsInd G T) = {∅} := by
    ext T
    simp only [mem_filter, mem_powerset, subset_empty, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by subst h; exact fun u hu => absurd hu (notMem_empty u)⟩⟩
  rw [ipoly, this]; simp

/-- Two vertex sets without an edge between them multiply. -/
lemma ipoly_union {U W : Finset V} (hd : Disjoint U W) (hn : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w) :
    ipoly G (U ∪ W) = ipoly G U * ipoly G W := by
  unfold ipoly
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun T => (T ∩ U, T ∩ W)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ h
    simp only [mem_coe, mem_product, mem_filter, mem_powerset] at h ⊢
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h
    refine ⟨union_subset_union a1 b1, fun x hx y hy hxy => ?_⟩
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact a2 x hx y hy hxy
    · exact hn x (a1 hx) y (b1 hy) hxy
    · exact hn y (a1 hy) x (b1 hx) hxy.symm
    · exact b2 x hx y hy hxy
  · intro T h
    simp only [mem_coe, mem_product, mem_filter, mem_powerset] at h ⊢
    exact ⟨⟨inter_subset_right, fun x hx y hy => h.2 x (mem_inter.1 hx).1 y (mem_inter.1 hy).1⟩,
      inter_subset_right, fun x hx y hy => h.2 x (mem_inter.1 hx).1 y (mem_inter.1 hy).1⟩
  · rintro ⟨A, B⟩ h
    simp only [mem_coe, mem_product, mem_filter, mem_powerset] at h
    obtain ⟨⟨a1, -⟩, b1, -⟩ := h
    refine Prod.ext ?_ ?_ <;> ext x <;> simp only [mem_inter, mem_union]
    · exact ⟨fun ⟨h, hx⟩ => h.resolve_right fun hB => (disjoint_left.1 hd) hx (b1 hB),
        fun hA => ⟨Or.inl hA, a1 hA⟩⟩
    · exact ⟨fun ⟨h, hx⟩ => h.resolve_left fun hA => (disjoint_left.1 hd) (a1 hA) hx,
        fun hB => ⟨Or.inr hB, b1 hB⟩⟩
  · intro T h
    simp only [mem_coe, mem_filter, mem_powerset] at h
    dsimp only
    rw [← inter_union_distrib_left]
    exact inter_eq_left.2 h.1
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_filter, mem_powerset] at h
    obtain ⟨⟨a1, -⟩, b1, -⟩ := h
    have : Disjoint A B := hd.mono a1 b1
    rw [← pow_add, card_union_of_disjoint this]

/-- Splitting on one vertex: the sets without `v`, and `v` with a set that avoids `v` and its neighbours. -/
lemma ipoly_vertex {U : Finset V} {v : V} (hv : v ∈ U) :
    ipoly G U = ipoly G (U.erase v) + X * ipoly G (U.filter fun u => u ≠ v ∧ ¬ G.Adj v u) := by
  set N := U.filter fun u => u ≠ v ∧ ¬ G.Adj v u with hN
  unfold ipoly
  rw [← Finset.sum_filter_add_sum_filter_not (U.powerset.filter fun T => IsInd G T) (fun T => v ∉ T)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_filter, mem_powerset, subset_erase]
    tauto
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij' (fun T => insert v T) (fun T => T.erase v) ?_ ?_ ?_ ?_ ?_
    · intro T h
      simp only [mem_coe, mem_filter, mem_powerset, not_not] at h ⊢
      obtain ⟨h1, h2⟩ := h
      refine ⟨⟨insert_subset hv (h1.trans (filter_subset _ _)), fun x hx y hy hxy => ?_⟩, mem_insert_self _ _⟩
      rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
      · exact G.irrefl (hx ▸ hy ▸ hxy)
      · exact (mem_filter.1 (h1 hy)).2.2 (hx ▸ hxy)
      · exact (mem_filter.1 (h1 hx)).2.2 (hy ▸ hxy.symm)
      · exact h2 x hx y hy hxy
    · intro T h
      simp only [mem_coe, mem_filter, mem_powerset, not_not] at h ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨fun x hx => ?_, fun x hx y hy => h2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
      obtain ⟨hne, hxT⟩ := mem_erase.1 hx
      exact mem_filter.2 ⟨h1 hxT, hne, h2 v h3 x hxT⟩
    · intro T h
      simp only [mem_coe, mem_filter, mem_powerset] at h
      exact erase_insert fun hc => (mem_filter.1 (h.1 hc)).2.1 rfl
    · intro T h
      simp only [mem_coe, mem_filter, mem_powerset, not_not] at h
      exact insert_erase h.2
    · intro T h
      simp only [mem_filter, mem_powerset] at h
      rw [card_insert_of_notMem fun hc => (mem_filter.1 (h.1 hc)).2.1 rfl, pow_succ']

end Graph

end FPL.Sparse.Census
