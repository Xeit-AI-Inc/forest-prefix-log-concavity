import FPL.HardCore.Innovations
import FPL.HardCore.Rooting
import FPL.Coins.Graph

/-!
# 5.4: roots in `A`, and the count of the children

For `A` in class L every component is rooted at a vertex of `A`: a leaf if the component has at least three vertices,
the end in `A` if it has two, and the vertex itself if it is isolated.  Then `∑ (1 - k_a)` over the `a ∈ A` that are
not roots is at least `N₃`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Vac.Tree

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma adj_iff_ch (R : Rooting G) (v u : V) : G.Adj v u ↔ R.par v = some u ∨ u ∈ R.ch v := by
  rw [R.adj_iff, HardCore.Forest.mem_ch]

lemma par_not_ch (R : Rooting G) {v u : V} (h : R.par v = some u) : u ∉ R.ch v := by
  rw [HardCore.Forest.mem_ch]; intro h'
  have := R.rk_lt _ _ h; have := R.rk_lt _ _ h'; omega

lemma deg_root (R : Rooting G) {v : V} (h : R.par v = none) : deg G v = R.kk v := by
  unfold deg Rooting.kk
  congr 1; ext u
  rw [mem_filter, adj_iff_ch R, h]; simp

lemma deg_nonroot (R : Rooting G) {v u : V} (h : R.par v = some u) : deg G v = R.kk v + 1 := by
  unfold deg Rooting.kk
  rw [← card_insert_of_notMem (par_not_ch R h)]
  congr 1; ext x
  rw [mem_filter, adj_iff_ch R, h, mem_insert]
  simp [eq_comm]

/-- A vertex with a component of more than one vertex has a neighbour. -/
lemma deg_pos {v : V} (h : 2 ≤ compSize G v) : 1 ≤ deg G v := by
  by_contra hd
  have hd0 : ∀ x, ¬ G.Adj v x := fun x hx => by
    have : 0 < deg G v := card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
    omega
  have : (univ.filter fun y => G.Reachable v y) ⊆ {v} := by
    intro y hy
    obtain ⟨p⟩ := (mem_filter.1 hy).2
    cases p with
    | nil => simp
    | cons h _ => exact absurd h (hd0 _)
  have := card_le_card this
  rw [card_singleton] at this
  unfold compSize at h; omega

lemma deg_lt_compSize (v : V) : deg G v + 1 ≤ compSize G v := by
  have h : insert v (univ.filter fun u => G.Adj v u) ⊆ univ.filter fun u => G.Reachable v u := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.reachable⟩
  have := card_le_card h
  rwa [card_insert_of_notMem (by simp)] at this

lemma compSize_congr {u v : V} (h : G.Reachable u v) : compSize G u = compSize G v := by
  unfold compSize; congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- A component with at least three vertices has a leaf. -/
lemma exists_leaf (hG : G.IsAcyclic) (v : V) (h : 2 ≤ compSize G v) :
    ∃ w, G.Reachable v w ∧ deg G w = 1 := by
  obtain ⟨R, -⟩ := HardCore.s2_rooting G hG (fun c => c.out) (fun c => c.out_eq)
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (univ.filter fun y => G.Reachable v y) R.rk
    ⟨v, mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl v⟩⟩
  have hvw := (mem_filter.1 hw).2
  have hk : R.kk w = 0 := by
    rw [Rooting.kk, card_eq_zero, eq_empty_iff_forall_notMem]
    intro c hc
    have h1 := R.rk_lt _ _ ((HardCore.Forest.mem_ch R).1 hc)
    have h2 := hmax c (mem_filter.2 ⟨mem_univ _, hvw.trans ((adj_iff_ch R w c).2 (Or.inr hc)).reachable⟩)
    omega
  have hd := deg_pos (compSize_congr hvw ▸ h)
  refine ⟨w, hvw, ?_⟩
  cases hp : R.par w with
  | none => rw [deg_root R hp, hk] at hd; omega
  | some u => rw [deg_nonroot R hp, hk]

/-- A good root for every component. -/
lemma exists_root (hG : G.IsAcyclic) {A : Finset V} (hA : ClassL G A) (c : G.ConnectedComponent) :
    ∃ o, G.connectedComponentMk o = c ∧ o ∈ A ∧ deg G o ≤ 1 := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ v =>
  have h0 : 1 ≤ compSize G v := card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl v⟩⟩
  rcases (by omega : compSize G v = 1 ∨ compSize G v = 2 ∨ 3 ≤ compSize G v) with h | h | h
  · refine ⟨v, rfl, hA.isolated v h, ?_⟩
    have := deg_lt_compSize (G := G) v; omega
  · obtain ⟨u, hu⟩ : ∃ u, G.Adj v u := by
      obtain ⟨u, hu⟩ := card_pos.1 (deg_pos (G := G) (v := v) (by omega))
      exact ⟨u, (mem_filter.1 hu).2⟩
    by_cases hv : v ∈ A
    · refine ⟨v, rfl, hv, ?_⟩
      have := deg_lt_compSize (G := G) v; omega
    · refine ⟨u, SimpleGraph.ConnectedComponent.eq.2 hu.reachable.symm, ?_, ?_⟩
      · by_contra hu'
        exact hv ((hA.pair v u hu h).2 hu')
      · have := deg_lt_compSize (G := G) u
        rw [← compSize_congr hu.reachable] at this; omega
  · obtain ⟨w, hvw, hw⟩ := exists_leaf hG v (by omega)
    exact ⟨w, SimpleGraph.ConnectedComponent.eq.2 hvw.symm, hA.leaf w (by rwa [← compSize_congr hvw]) hw, hw.le⟩

/-- `N₃` counts the roots of large components. -/
lemma N3_eq (R : Rooting G) (o : G.ConnectedComponent → V) (ho : ∀ c, G.connectedComponentMk (o c) = c)
    (hR : ∀ v, R.isRoot v ↔ v = o (G.connectedComponentMk v)) :
    N3 G = (univ.filter fun v => R.par v = none ∧ 3 ≤ compSize G v).card := by
  rw [N3]
  refine Nat.card_eq_of_bijective (β := {v // v ∈ univ.filter fun v => R.par v = none ∧ 3 ≤ compSize G v})
    (fun c => ⟨o c.1, ?_⟩) ⟨?_, ?_⟩ |>.trans (Nat.card_eq_card_toFinset _ |>.trans (by simp))
  · refine mem_filter.2 ⟨mem_univ _, (hR _).2 (by rw [ho]), ?_⟩
    rw [← Coins.Tower.compSize_eq, ho]; exact c.2
  · intro c d h
    have h' : o c.1 = o d.1 := congrArg Subtype.val h
    exact Subtype.ext (by rw [← ho c.1, h', ho])
  · rintro ⟨v, hv⟩
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
    refine ⟨⟨G.connectedComponentMk v, by rw [Coins.Tower.compSize_eq]; exact h2⟩, Subtype.ext ?_⟩
    exact ((hR v).1 h1).symm

/-- The rooting used for the vacancy bound. -/
theorem rooting (hG : G.IsAcyclic) {A : Finset V} (hA : ClassL G A) :
    ∃ R : Rooting G, (∀ v, R.par v = none → v ∈ A ∧ R.kk v ≤ 1) ∧
      (N3 G : ℝ) ≤ (univ.filter fun v => R.par v = none).card ∧
      (N3 G : ℝ) ≤ ∑ a ∈ A.filter (fun a => R.par a ≠ none), (1 - (R.kk a : ℝ)) := by
  choose o ho1 ho2 ho3 using exists_root hG hA
  obtain ⟨R, hR⟩ := HardCore.s2_rooting G hG o ho1
  have hroot : ∀ v, R.par v = none → v ∈ A ∧ R.kk v ≤ 1 := fun v hv => by
    have h := (hR v).1 hv
    refine ⟨h ▸ ho2 _, ?_⟩
    rw [← deg_root R hv, h]; exact ho3 _
  have hN := N3_eq R o ho1 hR
  refine ⟨R, hroot, ?_, ?_⟩
  · rw [hN]
    have : (univ.filter fun v => R.par v = none ∧ 3 ≤ compSize G v) ⊆ univ.filter fun v => R.par v = none :=
      fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.1⟩
    exact_mod_cast card_le_card this
  -- the kidless vertices outside `A`
  set K := univ.filter (fun v => v ∉ A ∧ R.kk v = 0) with hK
  set R2 := univ.filter (fun v => R.par v = none ∧ compSize G v = 2) with hR2
  have hKR : K.card ≤ R2.card := by
    have key : ∀ v ∈ K, compSize G v = 2 ∧ o (G.connectedComponentMk v) ∈ A := by
      intro v hv
      obtain ⟨-, hvA, hk⟩ := mem_filter.1 hv
      refine ⟨?_, ho2 _⟩
      cases hp : R.par v with
      | none => exact absurd (hroot v hp).1 hvA
      | some u =>
        have hd := deg_nonroot R hp
        rw [hk] at hd
        have h1 := deg_lt_compSize (G := G) v
        by_contra h2
        exact hvA (hA.leaf v (by omega) hd)
    refine Finset.card_le_card_of_injOn (fun v => o (G.connectedComponentMk v)) (fun v hv => ?_) ?_
    · refine mem_filter.2 ⟨mem_univ _, (hR _).2 (by rw [ho1]), ?_⟩
      rw [← (key v hv).1]
      exact compSize_congr (SimpleGraph.ConnectedComponent.eq.1 (ho1 _))
    · intro v hv w hw h
      by_contra hne
      have hvA := (mem_filter.1 (mem_coe.1 hv)).2.1
      have hwA := (mem_filter.1 (mem_coe.1 hw)).2.1
      obtain ⟨k1, k2⟩ := key v hv
      have e : G.connectedComponentMk w = G.connectedComponentMk v := by
        have := congrArg G.connectedComponentMk h
        simp only [ho1] at this; exact this.symm
      have h3 : ({v, w, o (G.connectedComponentMk v)} : Finset V) ⊆ univ.filter fun y => G.Reachable v y := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases hy with rfl | rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact (SimpleGraph.ConnectedComponent.eq.1 e).symm
        · exact (SimpleGraph.ConnectedComponent.eq.1 (ho1 _)).symm
      have h4 := card_le_card h3
      rw [card_eq_three.2 ⟨v, w, _, hne, fun h => hvA (h ▸ k2), fun h => hwA (h ▸ k2), rfl⟩] at h4
      unfold compSize at k1; omega
  -- all children
  have hall : ∑ v, (R.kk v : ℝ) = ∑ v, (if R.par v = none then (0 : ℝ) else 1) := by
    have h := HardCore.Forest.sum_nonroot R (fun _ _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [show ∑ v, (R.kk v : ℝ) = ∑ v, ((R.ch v).card : ℝ) from rfl, h]
    exact Finset.sum_congr rfl fun v _ => by cases R.par v <;> simp
  have hsum : ∑ a ∈ A.filter (fun a => R.par a ≠ none), (1 - (R.kk a : ℝ)) =
      ∑ v, ((if R.par v = none then (R.kk v : ℝ) else 0) + if v ∈ A then 0 else (R.kk v : ℝ) - 1) := by
    have h1 : ∑ a ∈ A.filter (fun a => R.par a ≠ none), (1 - (R.kk a : ℝ)) =
        ∑ v, (if v ∈ A ∧ R.par v ≠ none then 1 - (R.kk v : ℝ) else 0) := by
      rw [← Finset.sum_filter]; congr 1; ext v; simp
    have h2 : ∑ v, ((R.kk v : ℝ) - (if R.par v = none then (0 : ℝ) else 1)) = 0 := by
      rw [Finset.sum_sub_distrib, hall, sub_self]
    rw [h1]
    refine (eq_add_of_sub_eq' (sub_self _)).trans ((congrArg _ h2.symm).trans ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hp : R.par v = none
    · simp [hp, (hroot v hp).1]
    · by_cases hv : v ∈ A <;> simp [hp, hv]
  rw [hsum, hN]
  have h3 : ∑ v, ((if R.par v = none ∧ 3 ≤ compSize G v then (1 : ℝ) else 0) +
      ((if R.par v = none ∧ compSize G v = 2 then (1 : ℝ) else 0) - if v ∉ A ∧ R.kk v = 0 then 1 else 0)) ≤
      ∑ v, ((if R.par v = none then (R.kk v : ℝ) else 0) + if v ∈ A then 0 else (R.kk v : ℝ) - 1) := by
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hp : R.par v = none
    · have hv := (hroot v hp).1
      have hk0 : (0 : ℝ) ≤ R.kk v := Nat.cast_nonneg _
      by_cases h2 : 2 ≤ compSize G v
      · have hd := deg_pos h2
        rw [deg_root R hp] at hd
        have hd' : (1 : ℝ) ≤ R.kk v := by exact_mod_cast hd
        rcases (by omega : compSize G v = 2 ∨ 3 ≤ compSize G v ∧ compSize G v ≠ 2) with h | ⟨h, h'⟩
        · simp [hp, hv, h, hd']
        · simp [hp, hv, h, h', hd']
      · have a : ¬ 3 ≤ compSize G v := by omega
        have b : ¬ compSize G v = 2 := by omega
        simp [hp, hv, a, b]
    · by_cases hv : v ∈ A
      · simp [hp, hv]
      · by_cases hk : R.kk v = 0
        · simp [hp, hv, hk]
        · have : (1 : ℝ) ≤ R.kk v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
          simp [hp, hv, hk, this]
  refine le_trans ?_ h3
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_boole]
  have : (K.card : ℝ) ≤ R2.card := by exact_mod_cast hKR
  rw [hK, hR2] at this
  linarith

end FPL.Vac.Tree
