import FPL.Coins.Tower

/-!
# 3.4 and 4.5: heaviest sets are in class L

A heaviest set is a maximal independent set and may be taken in class L (it holds every isolated vertex, every leaf of
a component with at least three vertices, and one end of every component with two vertices); and `N₃ = 0` exactly when
every component has at most two vertices.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Coins

open FPL.ClassL FPL.Coins.Tower

variable {V : Type} [Fintype V]

namespace Tower

lemma compSize_eq (G : SimpleGraph V) (v : V) :
    Nat.card (G.connectedComponentMk v).supp = compSize G v := by
  refine Nat.subtype_card _ fun u => ?_
  rw [mem_filter, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact ⟨fun h => h.2.symm, fun h => ⟨mem_univ _, h.symm⟩⟩

end Tower

theorem s5_N3 (G : SimpleGraph V) : N3 G = 0 ↔ ∀ v, compSize G v ≤ 2 := by
  rw [N3, Finite.card_eq_zero_iff, isEmpty_subtype]
  constructor
  · intro h v
    have := h (G.connectedComponentMk v)
    rw [compSize_eq] at this
    omega
  · intro h c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      rw [compSize_eq]
      have := h v
      omega

namespace Tower

/-- If every independent set with `u` stays independent when `u` is replaced by `v`, and one
independent set with `v` is not reached, then `p_u < p_v`. -/
lemma pv_lt (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) {u v u' : V} (huv : G.Adj u v)
    (hv : ∀ x, G.Adj v x → x = u) (hu' : G.Adj u u') (hne : u' ≠ v) : pv G l u < pv G l v := by
  have h1 : ∀ x : V, pv G l x =
      ∑ T ∈ univ.filter (fun T : Finset V => IsInd G T ∧ x ∈ T), hc G l T := by
    intro x
    rw [pv, pr, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : IsInd G T
    · by_cases hx : x ∈ T <;> simp [hT, hx]
    · rw [hc_zero G l hT, ite_self, ite_self]
  rw [h1, h1]
  have hvT : ∀ T : Finset V, IsInd G T → u ∈ T → v ∉ T := fun T hI hu hv => hI u hu v hv huv
  let f : Finset V → Finset V := fun T => insert v (T.erase u)
  have hfi : ∀ T, IsInd G T → u ∈ T → IsInd G (f T) := fun T hI _ =>
    ind_insert (ind_mono (erase_subset _ _) hI) fun x hx hvx => (mem_erase.1 hx).1 (hv x hvx)
  have hfc : ∀ T, IsInd G T → u ∈ T → (f T).card = T.card := fun T hI hu => by
    rw [card_insert_of_notMem fun h => hvT T hI hu (mem_erase.1 h).2, card_erase_add_one hu]
  have hinj : Set.InjOn f (univ.filter (fun T : Finset V => IsInd G T ∧ u ∈ T)) := by
    intro S hS T hT hST
    obtain ⟨hSi, hSu⟩ := (mem_filter.1 (mem_coe.1 hS)).2
    obtain ⟨hTi, hTu⟩ := (mem_filter.1 (mem_coe.1 hT)).2
    have hb : ∀ T, IsInd G T → u ∈ T → insert u ((f T).erase v) = T := fun T hI hu => by
      rw [erase_insert fun h => hvT T hI hu (mem_erase.1 h).2, insert_erase hu]
    rw [← hb S hSi hSu, ← hb T hTi hTu, hST]
  have h2 : ∑ T ∈ univ.filter (fun T : Finset V => IsInd G T ∧ u ∈ T), hc G l T =
      ∑ T ∈ (univ.filter (fun T : Finset V => IsInd G T ∧ u ∈ T)).image f, hc G l T := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨hTi, hTu⟩ := (mem_filter.1 hT).2
    unfold hc
    rw [ite_eq_left hTi, ite_eq_left (hfi T hTi hTu), hfc T hTi hTu]
  rw [h2]
  have hW : IsInd G {v, u'} := ind_insert (ind_singleton G u') fun x hx hvx => by
    rw [mem_singleton] at hx
    subst hx
    exact hu'.ne (hv _ hvx).symm
  refine Finset.sum_lt_sum_of_subset (i := {v, u'}) ?_ ?_ ?_ (hc_pos G hl hW)
    fun T _ _ => (law G hl).nonneg T
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hS
    obtain ⟨hTi, hTu⟩ := (mem_filter.1 hT).2
    exact mem_filter.2 ⟨mem_univ _, hfi T hTi hTu, mem_insert_self _ _⟩
  · exact mem_filter.2 ⟨mem_univ _, hW, mem_insert_self _ _⟩
  · intro h
    obtain ⟨T, hT, hTe⟩ := mem_image.1 h
    obtain ⟨hTi, hTu⟩ := (mem_filter.1 hT).2
    have : u' ∈ f T := by rw [hTe]; simp
    rcases mem_insert.1 this with h | h
    · exact hne h
    · exact hTi u hTu u' (mem_erase.1 h).2 hu'

/-- A heaviest set is a maximal independent set. -/
lemma heaviest_max {G : SimpleGraph V} {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : Heaviest G l A) {v : V}
    (hv : v ∉ A) : ∃ u ∈ A, G.Adj v u := by
  by_contra h
  push Not at h
  have h1 := hA.2 _ (ind_insert hA.1 h)
  rw [wt, Finset.sum_insert hv] at h1
  have := pv_pos G hl v
  rw [wt] at h1
  linarith

end Tower

theorem s5_2 (G : SimpleGraph V) (hG : G.IsAcyclic) {l : ℝ} (hl : 0 < l) (A : Finset V)
    (hA : Heaviest G l A) : ClassL G A where
  ind := hA.1
  isolated v hv := by
    by_contra h
    obtain ⟨u, _, huv⟩ := heaviest_max hl hA h
    rw [compSize, card_eq_one] at hv
    obtain ⟨x, hx⟩ := hv
    have h1 : v ∈ ({x} : Finset V) := hx ▸ mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl v⟩
    have h2 : u ∈ ({x} : Finset V) := hx ▸ mem_filter.2 ⟨mem_univ _, huv.reachable⟩
    rw [mem_singleton] at h1 h2
    exact huv.ne (h1.trans h2.symm)
  pair u v huv hu := by
    refine ⟨fun h1 h2 => hA.1 u h1 v h2 huv, fun hv => ?_⟩
    by_contra h
    obtain ⟨x, hx, hux⟩ := heaviest_max hl hA h
    have h3 : ({u, v, x} : Finset V) ⊆ univ.filter fun y => G.Reachable u y := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases hy with rfl | rfl | rfl
      exacts [SimpleGraph.Reachable.refl _, huv.reachable, hux.reachable]
    have h4 := card_le_card h3
    rw [card_eq_three.2 ⟨u, v, x, huv.ne, hux.ne, fun h => hv (h ▸ hx), rfl⟩] at h4
    unfold compSize at hu
    omega
  leaf v h3 hd := by
    by_contra h
    obtain ⟨u, hu, hvu⟩ := heaviest_max hl hA h
    have hv : ∀ x, G.Adj v x → x = u := fun x hx => by
      rw [deg, card_eq_one] at hd
      obtain ⟨y, hy⟩ := hd
      have h1 : x ∈ ({y} : Finset V) := hy ▸ mem_filter.2 ⟨mem_univ _, hx⟩
      have h2 : u ∈ ({y} : Finset V) := hy ▸ mem_filter.2 ⟨mem_univ _, hvu⟩
      rw [mem_singleton] at h1 h2
      exact h1.trans h2.symm
    obtain ⟨u', hu', hne⟩ : ∃ u', G.Adj u u' ∧ u' ≠ v := by
      by_contra hno
      push Not at hno
      have hcl : ∀ y, G.Reachable v y → y = v ∨ y = u := by
        rintro y ⟨p⟩
        have : ∀ a b, G.Walk a b → (a = v ∨ a = u) → (b = v ∨ b = u) := by
          intro a b p
          induction p with
          | nil => exact id
          | cons hab _ ih =>
            rintro (rfl | rfl)
            · exact ih (Or.inr (hv _ hab))
            · exact ih (Or.inl (hno _ hab))
        exact this v y p (Or.inl rfl)
      have h4 : (univ.filter fun y => G.Reachable v y) ⊆ {v, u} := fun y hy => by
        have := hcl y (mem_filter.1 hy).2
        simpa using this
      have h5 := (card_le_card h4).trans (card_le_two)
      unfold compSize at h3
      omega
    have hlt := pv_lt G hl hvu.symm hv hu' hne
    have hI : IsInd G (insert v (A.erase u)) :=
      ind_insert (ind_mono (erase_subset _ _) hA.1) fun x hx hvx => (mem_erase.1 hx).1 (hv x hvx)
    have h6 := hA.2 _ hI
    rw [wt, wt, Finset.sum_insert (fun h' => h (mem_erase.1 h').2), ← Finset.add_sum_erase A _ hu] at h6
    linarith

end FPL.Coins
