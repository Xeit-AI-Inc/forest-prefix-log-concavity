import FPL.Coins.Tower
import FPL.Coins.Mean
import FPL.Sparse.A
import FPL.Sparse.Slab3
import FPL.Setting
import FPL.HardCore.Law

/-!
# 1.2, 4.2, 4.3 and 4.4: counting

Elementary facts on `i_k` and `α`; 4.2(a) and (b); 4.3, the lower bound for `q = λ/(1+λ)` at the activity with mean
`k`.

S is claimed, not established.
-/

open FPL.Coins
open Finset
open scoped Classical

namespace FPL.Sparse

variable {V : Type} [Fintype V]

/-! ## Independent sets of given size -/

omit [Fintype V] in
lemma ind_mono {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T) (hT : IsInd G T) : IsInd G S :=
  fun u hu v hv => hT u (h hu) v (h hv)

lemma card_le_alpha {G : SimpleGraph V} {T : Finset V} (h : IsInd G T) : T.card ≤ alpha G :=
  Finset.le_sup (f := Finset.card) (by simpa using h)

lemma exists_alpha (G : SimpleGraph V) : ∃ T, IsInd G T ∧ T.card = alpha G := by
  have hne : (univ.filter fun T : Finset V => IsInd G T).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun u hu => absurd hu (Finset.notMem_empty u)⟩⟩
  obtain ⟨T, hT, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨T, by simpa using hT, h.symm⟩

lemma cnt_pos_iff (G : SimpleGraph V) (j : ℕ) : 0 < cnt G j ↔ j ≤ alpha G := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := Finset.card_pos.1 h
    simp only [mem_filter, mem_univ, true_and] at hT
    exact hT.2 ▸ card_le_alpha hT.1
  · intro h
    obtain ⟨T, hT, hc⟩ := exists_alpha G
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (hc ▸ h : j ≤ T.card)
    exact Finset.card_pos.2 ⟨S, by simpa using ⟨ind_mono hS hT, hSc⟩⟩

theorem s1_1 (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (h : k < cutoff G) :
    3 * k + 2 ≤ 2 * alpha G ∧ 3 ≤ alpha G ∧ k + 2 ≤ alpha G ∧
      0 < cnt G (k - 1) ∧ 0 < cnt G k ∧ 0 < cnt G (k + 1) := by
  simp only [cnt_pos_iff]
  unfold cutoff at h
  omega

/-! ## 4.2 (a) -/

/-- `𝓡_k(n,s)` does not decrease from `n` to `n + 1`. -/
lemma Rk_succJ (k n : ℕ) (hk : 3 ≤ k) (hn : 3 * k ≤ n) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 2 * k - 2) :
    Rk k n s ≤ Rk k ((n + 1 : ℕ) : ℝ) s := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : 3 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e : Rk k ((n + 1 : ℕ) : ℝ) s - Rk k n s =
      ((k - 2) * (2 * n - 3 * k + 7) - 4 * s) + 2 * k ^ 2 * ((3 * k - 3 - s) / (n * (n + 1))) := by
    unfold Rk; push_cast; field_simp; ring
  have h2 : 0 ≤ 2 * (k : ℝ) ^ 2 * ((3 * k - 3 - s) / (n * (n + 1))) := by
    have : 0 ≤ 3 * (k : ℝ) - 3 - s := by linarith
    positivity
  have h3 : 0 ≤ ((k : ℝ) - 2) * (2 * n - 3 * k + 7) - 4 * s := by nlinarith
  linarith

lemma Rk_posJ (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (hn : n0 k ≤ n) (s : ℝ) (h0 : 0 ≤ s)
    (h1 : s ≤ 2 * k - 2) : 0 < Rk k n s := by
  obtain ⟨h3, h⟩ := s4_n0_spec k hk
  induction n, hn using Nat.le_induction with
  | base => exact h s h0 h1
  | succ n hn ih => exact ih.trans_le (Rk_succJ k n hk (h3.trans hn) s h0 h1)

theorem s4_2a (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ) (hk : 3 ≤ k)
    (hn : n0 k ≤ Fintype.card V) (h : 0 < cnt G k) : cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  have h' : 0 < cnt G (k - 1) := (cnt_pos_iff G _).2 (by have := (cnt_pos_iff G k).1 h; omega)
  obtain ⟨a, b, c⟩ := s4_1 G hG k hk h' h _ _ _ _ rfl rfl rfl rfl
  have hR := Rk_posJ k hk _ hn _ a b
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < cnt G (k - 1) := by exact_mod_cast h'
  unfold Rk at hR
  rw [add_sub_cancel] at hR
  have hM := hR.trans_le c
  have hM' := (pos_iff_pos_of_mul_pos hM).1 (by linarith)
  rw [div_pos_iff_of_pos_right (by positivity)] at hM'
  have := (pos_iff_pos_of_mul_pos hM').1 (by positivity)
  have h3 : (cnt G (k - 1) : ℝ) * cnt G (k + 1) < (cnt G k : ℝ) ^ 2 := by linarith
  exact_mod_cast h3

/-! ## 4.2 (b), 4.3 -/

theorem s4_2b (k : ℕ) (h1 : 3 ≤ k) (h2 : k ≤ 13) : n0 k ≤ 5 * k + 1 := by
  obtain ⟨a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -⟩ := C2
  interval_cases k <;> omega

theorem s4_3 (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k) (h : k < alpha G) {l : ℝ} (hl : 0 < l)
    (hm : meanS G l = k) (hn : Fintype.card V ≤ n0 k - 1) :
    (k : ℝ) / ((n0 k : ℝ) - 1) ≤ qq l ∧
      (4 ≤ k → 1 / (Real.sqrt k + 3 / 2 + 1 / Real.sqrt k) < qq l) := by
  have h3 := (s4_n0_spec k hk).1
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h3' : 3 * (k : ℝ) ≤ n0 k := by exact_mod_cast h3
  have hn' : (Fintype.card V : ℝ) ≤ (n0 k : ℝ) - 1 := by
    have : Fintype.card V + 1 ≤ n0 k := by omega
    have : (Fintype.card V : ℝ) + 1 ≤ n0 k := by exact_mod_cast this
    linarith
  have hq : 0 < qq l := by unfold qq; positivity
  have h4 := s2_2b G hl
  rw [hm] at h4
  have hp : 0 < (n0 k : ℝ) - 1 := by linarith
  have first : (k : ℝ) / ((n0 k : ℝ) - 1) ≤ qq l := by
    rw [div_le_iff₀ hp]
    exact h4.trans (mul_le_mul_of_nonneg_left hn' hq.le)
  refine ⟨first, fun hk4 => lt_of_lt_of_le ?_ first⟩
  have h5 := s4_2c k hk4
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
  rw [div_lt_div_iff₀ (by positivity) hp, one_mul]
  refine h5.trans_eq ?_
  have : (k : ℝ) * (1 / Real.sqrt k) = Real.sqrt k := by
    rw [mul_one_div, div_eq_iff hs.ne', hss]
  linear_combination -this

/-! ## 4.4 -/

lemma cnt_le_choose (G : SimpleGraph V) (j : ℕ) : cnt G j ≤ (Fintype.card V).choose j := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  exact Finset.card_le_card fun T hT => by
    simp only [mem_filter, mem_univ, true_and] at hT
    simpa using hT.2

lemma cnt_zero (G : SimpleGraph V) : cnt G 0 = 1 := by
  have : (univ.filter fun T : Finset V => IsInd G T ∧ T.card = 0) = {∅} := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero]
    exact ⟨fun h => h.2, fun h => ⟨by simp [h, IsInd], h⟩⟩
  rw [cnt, this, card_singleton]

lemma cnt_one (G : SimpleGraph V) : cnt G 1 = Fintype.card V := by
  refine le_antisymm (by simpa using cnt_le_choose G 1) ?_
  rw [← Finset.card_univ, cnt]
  refine Finset.card_le_card_of_injOn (fun v => {v}) (fun v _ => ?_)
    (fun u _ v _ h => Finset.singleton_injective h)
  refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun u hu w hw => ?_, card_singleton v⟩)
  rw [mem_singleton.1 hu, mem_singleton.1 hw]
  exact G.irrefl

/-- `3 i₃ ≤ (n-2) i₂` in every graph. -/
lemma cnt_three_le (G : SimpleGraph V) : cnt G 3 * 3 ≤ cnt G 2 * (Fintype.card V - 3 + 1) := by
  have h := Finset.local_lubell_yamamoto_meshalkin_inequality_mul (α := V) (r := 3)
    (𝒜 := univ.filter fun T : Finset V => IsInd G T ∧ T.card = 3)
    (fun T hT => by simpa using (by simpa using hT : IsInd G T ∧ T.card = 3).2)
  refine h.trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun T hT => ?_))
  obtain ⟨S, hS, a, ha, rfl⟩ := Finset.mem_shadow_iff.1 hT
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  exact ⟨ind_mono (Finset.erase_subset _ _) hS.1, by rw [Finset.card_erase_of_mem ha, hS.2]⟩

lemma forest_edges (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) :
    G.edgeFinset.card + 1 ≤ Fintype.card V := by
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  obtain ⟨F, h1, -, h2⟩ :=
    SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic (le_top : G ≤ ⊤) hG
  rw [← h2.card_edgeFinset]
  exact Nat.add_le_add_right (Finset.card_le_card (SimpleGraph.edgeFinset_mono h1)) 1

lemma cnt_two (G : SimpleGraph V) :
    (Fintype.card V).choose 2 ≤ cnt G 2 + G.edgeFinset.card := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  have h : (univ : Finset V).powersetCard 2 ⊆ (univ.filter fun T : Finset V => IsInd G T ∧ T.card = 2) ∪
      G.edgeFinset.image Sym2.toFinset := by
    intro T hT
    have hT2 : T.card = 2 := by simpa using hT
    by_cases hi : IsInd G T
    · exact mem_union_left _ (by simpa using ⟨hi, hT2⟩)
    · refine mem_union_right _ ?_
      simp only [IsInd, not_forall, not_not] at hi
      obtain ⟨u, hu, v, hv, huv⟩ := hi
      refine mem_image.2 ⟨s(u, v), by simpa using huv, ?_⟩
      rw [Sym2.toFinset_mk_eq]
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hT2, Finset.card_pair huv.ne])
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hu
      · exact (Finset.mem_singleton.1 hx) ▸ hv
  calc _ ≤ _ := Finset.card_le_card h
    _ ≤ _ := (Finset.card_union_le _ _)
    _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _

section Iso
variable {W : Type} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

omit [Fintype V] [Fintype W] in
lemma ind_map (f : G ≃g H) (T : Finset V) :
    IsInd H (T.map f.toEquiv.toEmbedding) ↔ IsInd G T := by
  simp only [IsInd, Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun u _ => forall₂_congr fun v _ => not_congr f.map_adj_iff

lemma cnt_le_iso (f : G ≃g H) (j : ℕ) : cnt G j ≤ cnt H j :=
  Finset.card_le_card_of_injOn (fun T => T.map f.toEquiv.toEmbedding)
    (fun T hT => by
      have hT' : IsInd G T ∧ T.card = j := by simpa using hT
      simpa [ind_map f T] using hT')
    (fun S _ T _ h => Finset.map_injective _ h)

lemma cnt_iso (f : G ≃g H) (j : ℕ) : cnt G j = cnt H j :=
  le_antisymm (cnt_le_iso f j) (cnt_le_iso f.symm j)

lemma alpha_iso (f : G ≃g H) : alpha G = alpha H :=
  le_antisymm ((cnt_pos_iff H _).1 (cnt_iso f _ ▸ (cnt_pos_iff G _).2 le_rfl))
    ((cnt_pos_iff G _).1 ((cnt_iso f _).symm ▸ (cnt_pos_iff H _).2 le_rfl))

end Iso

end FPL.Sparse
