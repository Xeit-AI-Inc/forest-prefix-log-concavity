import FPL.Proof

/-!
# 1.1 and 1.B in the words of Mathlib

This file ties `cnt`, `alpha` and `cutoff` to Mathlib's `SimpleGraph.IsIndepSet`, `indepSetSet`, `indepNum` and
`IsAcyclic`, shows that `FPL.TheoremS` is equivalent to the statement written with Mathlib's words only (in every
universe), and derives that statement from `FPL.theoremS`.

S is claimed, not established.
-/

open Finset

namespace FPL.Bridge

universe u v

/-! ## 1. Facts on Mathlib's notions alone -/

section Transport

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph isomorphism carries `j`-element independent sets to `j`-element independent sets. -/
theorem isNIndepSet_map (φ : G ≃g H) (j : ℕ) (s : Finset V) :
    H.IsNIndepSet j (s.map φ.toEquiv.toEmbedding) ↔ G.IsNIndepSet j s := by
  have h : H.IsIndepSet (s.map φ.toEquiv.toEmbedding : Set W) ↔ G.IsIndepSet (s : Set V) := by
    constructor
    · intro h a ha b hb hab hadj
      exact h (by simpa using ha) (by simpa using hb) (φ.injective.ne hab) (φ.map_adj_iff.2 hadj)
    · intro h a ha b hb hab hadj
      simp only [coe_map, Set.mem_image, mem_coe] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact h hx hy (fun e => hab (e ▸ rfl)) (φ.map_adj_iff.1 hadj)
  constructor
  · rintro ⟨hi, hc⟩
    exact ⟨h.1 hi, by simpa using hc⟩
  · rintro ⟨hi, hc⟩
    exact ⟨h.2 hi, by simpa using hc⟩

/-- Isomorphic graphs have the same number of independent sets of each size. -/
theorem ncard_indepSetSet_iso (φ : G ≃g H) (j : ℕ) :
    (G.indepSetSet j).ncard = (H.indepSetSet j).ncard := by
  have h : H.indepSetSet j = (Finset.mapEmbedding φ.toEquiv.toEmbedding) '' G.indepSetSet j := by
    ext t
    constructor
    · intro ht
      refine ⟨t.map φ.symm.toEquiv.toEmbedding, ?_, ?_⟩
      · exact (isNIndepSet_map φ.symm j t).2 ht
      · show (t.map _).map _ = t
        ext x
        simp only [map_map, mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          RelIso.coe_fn_toEquiv, RelIso.apply_symm_apply, exists_eq_right]
    · rintro ⟨s, hs, rfl⟩
      exact (isNIndepSet_map φ j s).2 hs
  rw [h, Set.ncard_image_of_injective _ (Finset.mapEmbedding _).injective]

/-- Isomorphic graphs have the same independence number. -/
theorem indepNum_iso (φ : G ≃g H) : G.indepNum = H.indepNum := by
  have h : {n | ∃ s, G.IsNIndepSet n s} = {n | ∃ s, H.IsNIndepSet n s} := by
    ext n
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨_, (isNIndepSet_map φ n s).2 hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨_, (isNIndepSet_map φ.symm n s).2 hs⟩
  exact congrArg sSup h

/-- `indepNum` of a finite graph is the largest size of an independent set (no `sSup` left). -/
theorem isGreatest_indepNum [Finite V] (G : SimpleGraph V) :
    IsGreatest {m | ∃ s : Finset V, G.IsIndepSet ↑s ∧ s.card = m} G.indepNum := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    exact ⟨s, hs.isIndepSet, hs.card_eq⟩
  · rintro m ⟨s, hs, rfl⟩
    exact hs.card_le_indepNum

/-- What "forest" means: no cycle, that is, every connected component is a tree. -/
theorem isAcyclic_iff_components_isTree (G : SimpleGraph V) :
    G.IsAcyclic ↔ ∀ c : G.ConnectedComponent, c.toSimpleGraph.IsTree := by
  classical
  refine ⟨fun h c => h.isTree_connectedComponent c, fun h x w hw => ?_⟩
  set c := G.connectedComponentMk x with hc
  have hs : ∀ y ∈ w.support, y ∈ c.supp := by
    intro y hy
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hc, SimpleGraph.ConnectedComponent.eq]
    exact ⟨(w.takeUntil y (by classical exact hy) |>.reverse)⟩

  have h' : (w.induce c.supp hs).IsCycle := by
    have := SimpleGraph.Walk.map_induce (s := c.supp) w hs
    rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective
      (f := (SimpleGraph.Embedding.induce (G := G) c.supp).toHom)
      (SimpleGraph.Embedding.induce (G := G) c.supp).injective, this]
    exact hw
  exact (h c).isAcyclic _ h'

/-- The graph without edges is a forest, and `i_j` is the binomial coefficient. -/
theorem ncard_indepSetSet_bot [Finite V] (j : ℕ) :
    ((⊥ : SimpleGraph V).indepSetSet j).ncard = (Nat.card V).choose j := by
  have := Fintype.ofFinite V
  have h : (⊥ : SimpleGraph V).indepSetSet j = ↑((univ : Finset V).powersetCard j) := by
    ext s
    simp [SimpleGraph.indepSetSet, SimpleGraph.isNIndepSet_iff, Set.Pairwise]
  rw [h, Set.ncard_coe_finset, card_powersetCard, card_univ, Nat.card_eq_fintype_card]

theorem indepNum_bot [Finite V] : (⊥ : SimpleGraph V).indepNum = Nat.card V := by
  have := Fintype.ofFinite V
  refine (isGreatest_indepNum (⊥ : SimpleGraph V)).unique ⟨?_, ?_⟩
  · exact ⟨univ, by simp [SimpleGraph.isIndepSet_iff, Set.Pairwise], by simp⟩
  · rintro m ⟨s, -, rfl⟩
    rw [Nat.card_eq_fintype_card]
    exact s.card_le_univ

/-- The graph without vertices: `α = 0`, so no rank lies below the cutoff. -/
theorem indepNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.indepNum = 0 := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq, s.eq_empty_of_isEmpty, card_empty]

end Transport

/-! ## 2. The project's definitions against Mathlib's -/

section Defs

variable {V : Type} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem isInd_iff_isIndepSet (T : Finset V) : IsInd G T ↔ G.IsIndepSet (T : Set V) := by
  constructor
  · intro h a ha b hb _
    exact h a ha b hb
  · intro h a ha b hb hab
    exact h ha hb hab.ne hab

/-- `cnt G j` is the number of Mathlib's `j`-element independent sets. -/
theorem cnt_eq_ncard (j : ℕ) : cnt G j = (G.indepSetSet j).ncard := by
  classical
  unfold cnt
  rw [← Set.ncard_coe_finset]
  congr 1
  ext s
  simp [SimpleGraph.indepSetSet, SimpleGraph.isNIndepSet_iff, isInd_iff_isIndepSet]

/-- The same as a finset, for every choice of the decidability instance. -/
theorem cnt_eq_card_filter (j : ℕ) [DecidablePred fun s : Finset V => G.IsIndepSet ↑s ∧ s.card = j] :
    cnt G j = (univ.filter fun s : Finset V => G.IsIndepSet ↑s ∧ s.card = j).card := by
  rw [cnt_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext s
  simp [SimpleGraph.indepSetSet, SimpleGraph.isNIndepSet_iff]

/-- The same with Mathlib's `indepSetFinset`. -/
theorem cnt_eq_card_indepSetFinset [DecidableEq V] [DecidableRel G.Adj] (j : ℕ) :
    cnt G j = (G.indepSetFinset j).card := by
  rw [cnt_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext s
  simp [SimpleGraph.indepSetSet]

theorem alpha_eq_indepNum : alpha G = G.indepNum := by
  refine (isGreatest_indepNum G).unique ⟨?_, ?_⟩ |>.symm
  · obtain ⟨T, hT, hc⟩ := exists_isInd_card_eq_alpha G
    exact ⟨T, (isInd_iff_isIndepSet G T).1 hT, hc⟩
  · rintro m ⟨s, hs, rfl⟩
    exact ((isInd_iff_isIndepSet G s).2 hs).card_le_alpha

theorem cutoff_eq : cutoff G = (2 * G.indepNum + 1) / 3 := by
  rw [cutoff, alpha_eq_indepNum]

end Defs

/-! ## 3. The two ways of writing the cutoff -/

/-- `(2a+1)/3` in natural numbers is `⌊(2a+1)/3⌋`. -/
theorem cast_div_eq_floor (a : ℕ) : (((2 * a + 1) / 3 : ℕ) : ℤ) = ⌊(2 * (a : ℚ) + 1) / 3⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have h1 := Nat.div_add_mod (2 * a + 1) 3
  have h2 := Nat.mod_lt (2 * a + 1) (show 0 < 3 by norm_num)
  set c := (2 * a + 1) / 3
  set r := (2 * a + 1) % 3
  have h1' : 3 * (c : ℚ) + r = 2 * a + 1 := by exact_mod_cast h1
  have h2' : (r : ℚ) ≤ 2 := by exact_mod_cast (show r ≤ 2 by omega)
  have h3 : (0 : ℚ) ≤ r := by positivity
  push_cast
  constructor <;> linarith

/-- The source writes the cutoff as `⌈(2α-1)/3⌉`.  It is the same number. -/
theorem cast_div_eq_ceil (a : ℕ) : (((2 * a + 1) / 3 : ℕ) : ℤ) = ⌈(2 * (a : ℚ) - 1) / 3⌉ := by
  symm
  rw [Int.ceil_eq_iff]
  have h1 := Nat.div_add_mod (2 * a + 1) 3
  have h2 := Nat.mod_lt (2 * a + 1) (show 0 < 3 by norm_num)
  set c := (2 * a + 1) / 3
  set r := (2 * a + 1) % 3
  have h1' : 3 * (c : ℚ) + r = 2 * a + 1 := by exact_mod_cast h1
  have h2' : (r : ℚ) ≤ 2 := by exact_mod_cast (show r ≤ 2 by omega)
  have h3 : (0 : ℚ) ≤ r := by positivity
  push_cast
  constructor <;> linarith

/-! ## 4. The statement with Mathlib's words only -/

/-- Theorem S with Mathlib's words only: `i_j` is the number of `j`-element independent sets. -/
def TheoremSMathlib : Prop :=
  ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.IsAcyclic → ∀ k : ℕ, 1 ≤ k →
    k < (2 * G.indepNum + 1) / 3 →
      (G.indepSetSet (k - 1)).ncard * (G.indepSetSet (k + 1)).ncard ≤ (G.indepSetSet k).ncard ^ 2 ∧
      (6 ≤ k →
        (G.indepSetSet (k - 1)).ncard * (G.indepSetSet (k + 1)).ncard < (G.indepSetSet k).ncard ^ 2)

/-- A finite graph in any universe is isomorphic to a graph on `Fin n`. -/
theorem exists_iso_fin {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), Nonempty (H ≃g G) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  exact ⟨n, G.comap e.symm, ⟨SimpleGraph.Iso.comap e.symm G⟩⟩

/-- The project's `Prop` implies the Mathlib statement in every universe. -/
theorem mathlib_of_theoremS (h : FPL.TheoremS) : TheoremSMathlib.{u} := by
  intro V _ G hG k h1 h2
  obtain ⟨n, H, ⟨φ⟩⟩ := exists_iso_fin G
  have hH : H.IsAcyclic := φ.isAcyclic_iff.2 hG
  have hc : k < cutoff H := by rwa [cutoff_eq, indepNum_iso φ]
  have := h (Fin n) H hH k h1 hc
  simp only [cnt_eq_ncard, ncard_indepSetSet_iso φ] at this
  exact this

/-- The Mathlib statement, in any one universe, implies the project's `Prop`. -/
theorem theoremS_of_mathlib (h : TheoremSMathlib.{u}) : FPL.TheoremS := by
  intro V _ G hG k h1 h2
  let e : ULift.{u} V ≃ V := Equiv.ulift
  have φ : G.comap e ≃g G := SimpleGraph.Iso.comap e G
  have hH : (G.comap e).IsAcyclic := φ.isAcyclic_iff.2 hG
  have hc : k < (2 * (G.comap e).indepNum + 1) / 3 := by
    rwa [indepNum_iso φ, ← cutoff_eq]
  have := h (ULift.{u} V) (G.comap e) hH k h1 hc
  simp only [ncard_indepSetSet_iso φ, ← cnt_eq_ncard] at this
  exact this

/-- **The project's statement is the Mathlib statement.**  This does not use `FPL.theoremS`. -/
theorem theoremS_iff_mathlib : FPL.TheoremS ↔ TheoremSMathlib.{u} :=
  ⟨mathlib_of_theoremS, theoremS_of_mathlib⟩

/-- **Theorem S in Mathlib's words**, derived from `FPL.theoremS`.  (S is claimed, not established.) -/
theorem theoremS_ncard : TheoremSMathlib.{u} := mathlib_of_theoremS FPL.theoremS

/-- The same with finsets, for every choice of the instances. -/
theorem theoremS_mathlib {V : Type u} [Fintype V] (G : SimpleGraph V)
    [∀ j, DecidablePred fun s : Finset V => G.IsIndepSet ↑s ∧ s.card = j]
    (hG : G.IsAcyclic) (k : ℕ) (h1 : 1 ≤ k) (h2 : k < (2 * G.indepNum + 1) / 3) :
    let i := fun j => (univ.filter fun s : Finset V => G.IsIndepSet ↑s ∧ s.card = j).card
    i (k - 1) * i (k + 1) ≤ i k ^ 2 ∧ (6 ≤ k → i (k - 1) * i (k + 1) < i k ^ 2) := by
  have h : ∀ j, (univ.filter fun s : Finset V => G.IsIndepSet ↑s ∧ s.card = j).card
      = (G.indepSetSet j).ncard := by
    intro j
    rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    simp [SimpleGraph.indepSetSet, SimpleGraph.isNIndepSet_iff]
  intro i
  simp only [i, h]
  exact theoremS_ncard V G hG k h1 h2

/-- **Problem 6.3 in the form of its source** (V. E. Levit, arXiv:2610.22098): with
`q(F) = ⌈(2α(F)-1)/3⌉`, the determinant `i_k² - i_{k-1} i_{k+1}` (integers) is `≥ 0` at each
`1 ≤ k < q(F)`; and `> 0` if `k ≥ 6`, which the problem does not ask.  Derived from `FPL.theoremS`;
S is claimed, not established. -/
theorem problem_6_3 {V : Type u} [Finite V] (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ)
    (h1 : 1 ≤ k) (h2 : (k : ℤ) < ⌈(2 * (G.indepNum : ℚ) - 1) / 3⌉) :
    let i := fun j => ((G.indepSetSet j).ncard : ℤ)
    0 ≤ i k ^ 2 - i (k - 1) * i (k + 1) ∧ (6 ≤ k → 0 < i k ^ 2 - i (k - 1) * i (k + 1)) := by
  have h2' : k < (2 * G.indepNum + 1) / 3 := by
    rw [← cast_div_eq_ceil] at h2
    exact_mod_cast h2
  have h := theoremS_ncard V G hG k h1 h2'
  intro i
  refine ⟨?_, fun h6 => ?_⟩
  · have := h.1
    simp only [i]
    rw [sub_nonneg]
    exact_mod_cast this
  · have := h.2 h6
    simp only [i]
    rw [sub_pos]
    exact_mod_cast this

/-- Every rank of the range is an internal rank of the source: `k < α`. -/
theorem lt_indepNum_of_lt_cutoff (a k : ℕ) (h1 : 1 ≤ k) (h : k < (2 * a + 1) / 3) : k + 2 ≤ a := by
  omega

/-! ## 5. The remark after 1.1: the tail and unimodality -/

/-- From the cutoff on the sequence of a forest does not increase (no hypothesis; not Theorem S). -/
theorem tail_mathlib {V : Type u} [Finite V] (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ)
    (hk : (2 * G.indepNum + 1) / 3 ≤ k) :
    (G.indepSetSet (k + 1)).ncard ≤ (G.indepSetSet k).ncard := by
  obtain ⟨n, H, ⟨φ⟩⟩ := exists_iso_fin G
  have hH : H.IsAcyclic := φ.isAcyclic_iff.2 hG
  have hc : cutoff H ≤ k := by rwa [cutoff_eq, indepNum_iso φ]
  have := cnt_succ_le_of_cutoff_le hH hc
  simpa only [cnt_eq_ncard, ncard_indepSetSet_iso φ] using this

/-- Unimodality of every finite forest, derived from `FPL.theoremS`.  (S is claimed, not
established.) -/
theorem unimodal_mathlib {V : Type u} [Finite V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ p, (∀ j < p, (G.indepSetSet j).ncard ≤ (G.indepSetSet (j + 1)).ncard) ∧
      (∀ j, p ≤ j → (G.indepSetSet (j + 1)).ncard ≤ (G.indepSetSet j).ncard) := by
  obtain ⟨n, H, ⟨φ⟩⟩ := exists_iso_fin G
  have hH : H.IsAcyclic := φ.isAcyclic_iff.2 hG
  obtain ⟨p, h1, h2⟩ := unimodal_of_theoremS FPL.theoremS (Fin n) H hH
  refine ⟨p, fun j hj => ?_, fun j hj => ?_⟩
  · simpa only [cnt_eq_ncard, ncard_indepSetSet_iso φ] using h1 j hj
  · simpa only [cnt_eq_ncard, ncard_indepSetSet_iso φ] using h2 j hj

end FPL.Bridge

#print axioms FPL.Bridge.cnt_eq_ncard
#print axioms FPL.Bridge.cnt_eq_card_filter
#print axioms FPL.Bridge.alpha_eq_indepNum
#print axioms FPL.Bridge.cutoff_eq
#print axioms FPL.Bridge.cast_div_eq_floor
#print axioms FPL.Bridge.cast_div_eq_ceil
#print axioms FPL.Bridge.isAcyclic_iff_components_isTree
#print axioms FPL.Bridge.theoremS_iff_mathlib
#print axioms FPL.Bridge.theoremS_ncard
#print axioms FPL.Bridge.theoremS_mathlib
#print axioms FPL.Bridge.problem_6_3
#print axioms FPL.Bridge.tail_mathlib
#print axioms FPL.Bridge.unimodal_mathlib
