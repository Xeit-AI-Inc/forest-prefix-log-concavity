import FPL.Setting

/-!
# 4.1, part 1: orientation and the swap

The slab inequality, first part: an orientation of the forest with chosen roots, the statistic `s`, and the swap.

S is claimed, not established.
-/

namespace FPL.Sparse.Slab

open Finset

/-! ### Orientation -/

/-- An acyclic graph has an orientation `D` ("`D a b`: `b` is the parent of `a`") in which every vertex has
at most one parent and the chosen vertices `r v` (one for each component) have none. -/
theorem exists_orientation {V : Type} (G : SimpleGraph V) (hG : G.IsAcyclic) (r : V → V)
    (hr : ∀ v, G.Reachable (r v) v) (hradj : ∀ a b, G.Adj a b → r a = r b) :
    ∃ D : V → V → Prop, (∀ a b, G.Adj a b ↔ D a b ∨ D b a) ∧ (∀ a b, D a b → ¬ D b a) ∧
      (∀ a b c, D a b → D a c → b = c) ∧ ∀ a b, r a = a → ¬ D a b := by
  classical
  have hpath : ∀ v, ∃ p : G.Walk (r v) v, p.IsPath := fun v => (hr v).exists_isPath
  refine ⟨fun a b => G.Adj a b ∧ ∃ p : G.Walk (r a) a, p.IsPath ∧ b ∈ p.support, ?_, ?_, ?_, ?_⟩
  · intro a b
    constructor
    · intro h
      obtain ⟨p, hp⟩ := hpath a
      by_cases hb : b ∈ p.support
      · exact Or.inl ⟨h, p, hp, hb⟩
      · right
        obtain ⟨q, hq⟩ := hpath b
        have e := hradj a b h
        refine ⟨h.symm, q, hq, ?_⟩
        revert p
        rw [e]
        intro p hp hb
        exact hG.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp h.symm hb
    · rintro (h | h)
      · exact h.1
      · exact h.1.symm
  · rintro a b ⟨h, p, hp, hb⟩ ⟨-, q, hq, ha⟩
    have e := hradj a b h
    revert p
    rw [e]
    intro p hp hb
    exact hG.ne_mem_support_of_support_of_adj_of_isPath hp hq h hb ha
  · rintro a b c ⟨h, p, hp, hb⟩ ⟨h', q, hq, hc⟩
    have hpq : p = q := congrArg Subtype.val ((hG.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)
    subst hpq
    rw [hG.eq_penultimate_of_adj_end hp h hb, hG.eq_penultimate_of_adj_end hp h' hc]
  · rintro a b hra ⟨h, p, hp, hb⟩
    revert p
    rw [hra]
    intro p hp hb
    obtain rfl := SimpleGraph.Walk.isPath_iff_eq_nil.1 hp
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hb
    exact h.ne hb.symm

/-! ### The local function `g` -/

/-- `g(t,z) = (t-1)_+ + t·1[t+z ≥ 2]`. -/
def g (t z : ℕ) : ℕ := (t - 1) + if 2 ≤ t + z then t else 0

/-- Deletion table. -/
theorem g_table (t z : ℕ) (hz : z ≤ 1) :
    (t : ℤ) * ((g t z : ℤ) - g (t - 1) z) + z * ((g t z : ℤ) - g t 0) ≤ 2 * g t z := by
  have hz' : z = 0 ∨ z = 1 := by omega
  rcases t with _ | _ | _ | t
  · rcases hz' with rfl | rfl <;> simp [g]
  · rcases hz' with rfl | rfl <;> simp [g]
  · rcases hz' with rfl | rfl <;> simp [g]
  · have e1 : ∀ w, g (t + 1 + 1 + 1) w = 2 * t + 5 := fun w => by
      unfold g; rw [ite_eq_left (by omega)]; omega
    have e2 : ∀ w, g (t + 1 + 1 + 1 - 1) w = 2 * t + 3 := fun w => by
      unfold g; rw [ite_eq_left (by omega)]; omega
    rw [e1, e1, e2]
    push_cast
    nlinarith

section Stat

open scoped Classical

variable {V : Type} [Fintype V] (D : V → V → Prop)

/-- children of `v` in `T` -/
noncomputable def tt (T : Finset V) (v : V) : ℕ := (T.filter (fun i => D i v)).card
/-- parents of `v` in `T` (0 or 1) -/
noncomputable def zz (T : Finset V) (v : V) : ℕ := (T.filter (fun u => D v u)).card
/-- roots in `T` -/
noncomputable def rr (T : Finset V) : ℕ := (T.filter (fun i => ∀ u, ¬ D i u)).card
/-- the statistic `s` -/
noncomputable def ss (T : Finset V) : ℕ := 2 * rr D T + ∑ v, g (tt D T v) (zz D T v)
/-- independence -/
def Ind (T : Finset V) : Prop := ∀ a ∈ T, ∀ b ∈ T, ¬ D a b
/-- independent `j`-sets -/
noncomputable def II (j : ℕ) : Finset (Finset V) := univ.filter (fun T => T.card = j ∧ Ind D T)
/-- addable vertices -/
noncomputable def Ad (T : Finset V) : Finset V :=
  univ.filter (fun v => v ∉ T ∧ tt D T v = 0 ∧ zz D T v = 0)
/-- no child in `T`, parent in `T` -/
noncomputable def CC (T : Finset V) : Finset V := univ.filter (fun v => tt D T v = 0 ∧ zz D T v = 1)
/-- one child in `T`, parent not in `T` -/
noncomputable def AA (T : Finset V) : Finset V := univ.filter (fun v => tt D T v = 1 ∧ zz D T v = 0)

variable {D}

theorem mem_II {j : ℕ} {T : Finset V} : T ∈ II D j ↔ T.card = j ∧ Ind D T := by simp [II]

omit [Fintype V] in
theorem tt_zero {T : Finset V} {v : V} : tt D T v = 0 ↔ ∀ w ∈ T, ¬ D w v := by
  simp [tt, Finset.filter_eq_empty_iff]

omit [Fintype V] in
theorem zz_zero {T : Finset V} {v : V} : zz D T v = 0 ↔ ∀ w ∈ T, ¬ D v w := by
  simp [zz, Finset.filter_eq_empty_iff]

omit [Fintype V] in
theorem zz_le (hf : ∀ a b c, D a b → D a c → b = c) (T : Finset V) (v : V) : zz D T v ≤ 1 := by
  unfold zz
  rw [Finset.card_le_one]
  intro a ha b hb
  exact hf v a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2

theorem sum_tt (hf : ∀ a b c, D a b → D a c → b = c) (T : Finset V) :
    ∑ v, tt D T v + rr D T = T.card := by
  have h1 : ∑ v, tt D T v = ∑ i ∈ T, (univ.filter (fun v => D i v)).card := by
    simp only [tt, Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, rr, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ∃ u, D i u
  · obtain ⟨u, hu⟩ := h
    have : univ.filter (fun v => D i v) = {u} := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hw => hf i w u hw hu, fun e => e ▸ hu⟩
    rw [this, ite_eq_right (fun h => h u hu)]; simp
  · push Not at h
    rw [ite_eq_left h]
    simp [h]

/-- Per-set identity: `X + c + 3j = n + s + a`. -/
theorem pointwise (hf : ∀ a b c, D a b → D a c → b = c) (T : Finset V) (hT : Ind D T) :
    (Ad D T).card + (CC D T).card + 3 * T.card
      = Fintype.card V + ss D T + (AA D T).card := by
  have key : ∀ v : V, (if (v ∉ T ∧ tt D T v = 0 ∧ zz D T v = 0) then 1 else 0)
      + (if (tt D T v = 0 ∧ zz D T v = 1) then 1 else 0) + (if v ∈ T then 1 else 0)
      + 2 * tt D T v
      = 1 + g (tt D T v) (zz D T v) + (if (tt D T v = 1 ∧ zz D T v = 0) then 1 else 0) := by
    intro v
    have hz := zz_le hf T v
    have hm : v ∈ T → tt D T v = 0 ∧ zz D T v = 0 := fun hv =>
      ⟨tt_zero.2 fun w hw => hT w hw v hv, zz_zero.2 fun w hw => hT v hv w hw⟩
    generalize tt D T v = t at *
    generalize zz D T v = z at *
    unfold g
    by_cases hv : v ∈ T
    · obtain ⟨rfl, rfl⟩ := hm hv
      simp [hv]
    · simp only [hv, not_false_eq_true, true_and, ite_false]
      split_ifs <;> omega
  have hs := Finset.sum_congr (rfl : (univ : Finset V) = univ) fun v _ => key v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hm : ∑ v : V, (if v ∈ T then 1 else 0) = T.card := by simp
  have h1 : ∑ v : V, 1 = Fintype.card V := by simp
  have ht := sum_tt hf T
  rw [hm, h1] at hs
  simp only [Ad, CC, AA, Finset.card_filter, ss]
  omega

/-! ### The swap -/

theorem card_CC (hf : ∀ a b c, D a b → D a c → b = c) (T : Finset V) :
    (CC D T).card = ((univ ×ˢ univ : Finset (V × V)).filter
      (fun p => p.1 ∈ T ∧ D p.2 p.1 ∧ tt D T p.2 = 0)).card := by
  symm
  apply Finset.card_bij (fun p _ => p.2)
  · rintro ⟨u, i⟩ hp
    simp only [mem_filter, mem_product, mem_univ, true_and, CC] at hp ⊢
    refine ⟨hp.2.2, le_antisymm (zz_le hf T i) ?_⟩
    exact Finset.card_pos.2 ⟨u, by simp [hp.1, hp.2.1]⟩
  · rintro ⟨u, i⟩ hp ⟨u', i'⟩ hp' (e : i = i')
    subst e
    simp only [mem_filter, mem_product, mem_univ, true_and] at hp hp'
    rw [hf i u u' hp.2.1 hp'.2.1]
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, CC] at hi
    have : 0 < zz D T i := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.1 this
    rw [mem_filter] at hu
    exact ⟨(u, i), by simp [hu.1, hu.2, hi.1], rfl⟩

theorem card_AA (T : Finset V) :
    (AA D T).card = ((univ ×ˢ univ : Finset (V × V)).filter
      (fun p => p.2 ∈ T ∧ D p.2 p.1 ∧ tt D T p.1 = 1 ∧ zz D T p.1 = 0)).card := by
  symm
  apply Finset.card_bij (fun p _ => p.1)
  · rintro ⟨u, i⟩ hp
    simp only [mem_filter, mem_product, mem_univ, true_and, AA] at hp ⊢
    exact hp.2.2
  · rintro ⟨u, i⟩ hp ⟨u', i'⟩ hp' (e : u = u')
    subst e
    simp only [mem_filter, mem_product, mem_univ, true_and] at hp hp'
    have h1 := Finset.card_le_one.1 (le_of_eq hp.2.2.1) i (by simp [hp.1, hp.2.1]) i'
      (by simp [hp'.1, hp'.2.1])
    rw [h1]
  · intro u hu
    simp only [mem_filter, mem_univ, true_and, AA] at hu
    have : 0 < tt D T u := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.1 this
    rw [mem_filter] at hi
    exact ⟨(u, i), by simp [hi.1, hi.2, hu.1, hu.2], rfl⟩

theorem swap (ha : ∀ a b, D a b → ¬ D b a) (hf : ∀ a b c, D a b → D a c → b = c) (j : ℕ) :
    ∑ T ∈ II D j, (CC D T).card = ∑ T ∈ II D j, (AA D T).card := by
  simp only [card_CC hf, card_AA]
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  have hirr : ∀ a, ¬ D a a := fun a h => ha a a h h
  refine Finset.card_nbij' (fun x => ⟨insert x.2.2 (x.1.erase x.2.1), x.2⟩)
    (fun x => ⟨insert x.2.1 (x.1.erase x.2.2), x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨T, u, i⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_II, mem_filter, mem_product, mem_univ,
      true_and] at h ⊢
    obtain ⟨⟨hc, hI⟩, hu, hiu, ht⟩ := h
    rw [tt_zero] at ht
    have hiT : i ∉ T := fun hi => hI i hi u hu hiu
    refine ⟨⟨?_, ?_⟩, mem_insert_self _ _, hiu, ?_, ?_⟩
    · rw [card_insert_of_notMem (fun h => hiT (mem_of_mem_erase h)), card_erase_add_one hu, hc]
    · intro a hha b hhb hab
      rw [mem_insert, mem_erase] at hha hhb
      rcases hha with rfl | ⟨hau, haT⟩ <;> rcases hhb with rfl | ⟨hbu, hbT⟩
      · exact hirr _ hab
      · exact hbu (hf _ _ _ hab hiu)
      · exact ht a haT hab
      · exact hI a haT b hbT hab
    · have : (insert i (T.erase u)).filter (fun w => D w u) = {i} := by
        ext w
        simp only [mem_filter, mem_insert, mem_erase, mem_singleton]
        constructor
        · rintro ⟨h | h, hw⟩
          · exact h
          · exact absurd hw (hI w h.2 u hu)
        · rintro rfl; exact ⟨Or.inl rfl, hiu⟩
      rw [tt, this, card_singleton]
    · rw [zz_zero]
      intro w hw huw
      rw [mem_insert, mem_erase] at hw
      rcases hw with rfl | hw
      · exact ha _ _ hiu huw
      · exact hI u hu w hw.2 huw
  · rintro ⟨T, u, i⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_II, mem_filter, mem_product, mem_univ,
      true_and] at h ⊢
    obtain ⟨⟨hc, hI⟩, hi, hiu, ht, hz⟩ := h
    rw [zz_zero] at hz
    have huT : u ∉ T := fun hu => hI i hi u hu hiu
    have hun : ∀ w ∈ T, D w u → w = i := fun w hw hwu =>
      Finset.card_le_one.1 (le_of_eq ht) w (by simp [hw, hwu]) i (by simp [hi, hiu])
    refine ⟨⟨?_, ?_⟩, mem_insert_self _ _, hiu, ?_⟩
    · rw [card_insert_of_notMem (fun h => huT (mem_of_mem_erase h)), card_erase_add_one hi, hc]
    · intro a hha b hhb hab
      rw [mem_insert, mem_erase] at hha hhb
      rcases hha with rfl | ⟨hau, haT⟩ <;> rcases hhb with rfl | ⟨hbu, hbT⟩
      · exact hirr _ hab
      · exact hz b hbT hab
      · exact hau (hun a haT hab)
      · exact hI a haT b hbT hab
    · rw [tt_zero]
      intro w hw hwi
      rw [mem_insert, mem_erase] at hw
      rcases hw with rfl | hw
      · exact ha _ _ hiu hwi
      · exact hI w hw.2 i hi hwi
  · rintro ⟨T, u, i⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_II, mem_filter, mem_product, mem_univ,
      true_and] at h ⊢
    obtain ⟨⟨hc, hI⟩, hu, hiu, ht⟩ := h
    have hiT : i ∉ T := fun hi => hI i hi u hu hiu
    rw [erase_insert (fun h => hiT (mem_of_mem_erase h)), insert_erase hu]
  · rintro ⟨T, u, i⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_II, mem_filter, mem_product, mem_univ,
      true_and] at h ⊢
    obtain ⟨⟨hc, hI⟩, hi, hiu, ht, hz⟩ := h
    have huT : u ∉ T := fun hu => hI i hi u hu hiu
    rw [erase_insert (fun h => huT (mem_of_mem_erase h)), insert_erase hi]

/-- `∑ X + 3j |I_j| = n |I_j| + ∑ s`. -/
theorem sum_Ad (ha : ∀ a b, D a b → ¬ D b a) (hf : ∀ a b c, D a b → D a c → b = c) (j : ℕ) :
    ∑ T ∈ II D j, (Ad D T).card + 3 * j * (II D j).card
      = Fintype.card V * (II D j).card + ∑ T ∈ II D j, ss D T := by
  have h : ∑ T ∈ II D j, ((Ad D T).card + (CC D T).card + 3 * j)
      = ∑ T ∈ II D j, (Fintype.card V + ss D T + (AA D T).card) :=
    Finset.sum_congr rfl fun T hT => by
      rw [mem_II] at hT
      rw [← pointwise hf T hT.2, hT.1]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
  have := swap ha hf j
  linarith [mul_comm (II D j).card (3 * j), mul_comm (II D j).card (Fintype.card V)]

end Stat

end FPL.Sparse.Slab
