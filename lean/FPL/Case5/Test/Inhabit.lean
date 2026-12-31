import FPL.Proof

/-!
# Test (of 8.C): the regions of Case 5 are not empty

A test, not a step of the proof: no proof uses it.  Case 5 speaks of every situation `Sit` in a region of activity and
variance; if a region held no situation, its line would be true for an empty reason.  Here the path with three vertices
together with isolated vertices gives situations in three regions: `core_inhabited` (the joint budget above `161/100`,
rank `k = 10`), `below_inhabited` (the two separate budgets below `121/100`) and `low_core_inhabited` (the joint budget
below `161/100`); all three are 8.C(ii).  They are instances of `sit_exists`, for the family `P_3 ⊔ s K_1`.  The
activity is located by 3.2.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Case5
open FPL

/-- The relation of the path `0 - 1 - 2` on `Fin 3`; the other vertices are isolated. -/
def adjR (s : ℕ) : Fin 3 ⊕ Fin s → Fin 3 ⊕ Fin s → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | _, _ => False

/-- The path `0 - 1 - 2` on `Fin 3` and `s` isolated vertices. -/
def G (s : ℕ) : SimpleGraph (Fin 3 ⊕ Fin s) where
  Adj := adjR s
  symm := ⟨fun x y h => by
    rcases x with i | i <;> rcases y with j | j <;> simp only [adjR] at h ⊢
    exact h.symm⟩
  loopless := ⟨fun x h => by
    rcases x with i | i <;> simp [adjR] at h⟩

lemma adj_ll {s : ℕ} (i j : Fin 3) : (G s).Adj (.inl i) (.inl j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := Iff.rfl
lemma not_adj_r {s : ℕ} (i : Fin s) (y : Fin 3 ⊕ Fin s) : ¬ (G s).Adj (.inr i) y := fun h => by
  change adjR s (.inr i) y at h
  cases y <;> simp [adjR] at h
lemma not_adj_r' {s : ℕ} (i : Fin s) (y : Fin 3 ⊕ Fin s) : ¬ (G s).Adj y (.inr i) := fun h => not_adj_r i y h.symm

/-- The five independent sets of the path. -/
def I3 : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}, {0, 2}}

lemma mem_I3 (a : Finset (Fin 3)) : a ∈ I3 ↔ ∀ i ∈ a, ∀ j ∈ a, ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  revert a; decide

lemma isInd_iff {s : ℕ} (a : Finset (Fin 3)) (b : Finset (Fin s)) : IsInd (G s) (a.disjSum b) ↔ a ∈ I3 := by
  rw [mem_I3]
  constructor
  · intro h i hi j hj
    exact fun r => h (.inl i) (by simpa using hi) (.inl j) (by simpa using hj) ((adj_ll i j).2 r)
  · intro h u hu v hv
    rcases u with i | i
    · rcases v with j | j
      · exact fun r => h i (by simpa using hu) j (by simpa using hv) ((adj_ll i j).1 r)
      · exact not_adj_r' j _
    · exact not_adj_r i v

/-- A sum over the subsets of a sum type. -/
lemma sum_finset_sum {α β : Type} [Fintype α] [Fintype β] (f : Finset (α ⊕ β) → ℝ) :
    ∑ T, f T = ∑ a : Finset α, ∑ b : Finset β, f (a.disjSum b) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Finset.sumEquiv (α := α) (β := β)).toEquiv.symm (fun p => f (p.1.disjSum p.2)) f
    fun p => ?_).symm
  rfl

/-- The sum over the independent sets of `G s`. -/
lemma sum_ind {s : ℕ} (l : ℝ) (f : ℕ → ℝ) :
    (∑ T : Finset (Fin 3 ⊕ Fin s), (if IsInd (G s) T then l ^ T.card else 0) * f T.card)
      = ∑ a ∈ I3, ∑ b : Finset (Fin s), l ^ (a.card + b.card) * f (a.card + b.card) := by
  rw [sum_finset_sum]
  have h : ∀ a : Finset (Fin 3), (∑ b : Finset (Fin s),
      (if IsInd (G s) (a.disjSum b) then l ^ (a.disjSum b).card else 0) * f (a.disjSum b).card)
      = if a ∈ I3 then ∑ b : Finset (Fin s), l ^ (a.card + b.card) * f (a.card + b.card) else 0 := by
    intro a
    by_cases ha : a ∈ I3
    · rw [ite_eq_left ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ite_eq_left ((isInd_iff a b).2 ha), Finset.card_disjSum]
    · rw [ite_eq_right ha]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right (fun h => ha ((isInd_iff a b).1 h)), zero_mul]
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_ite_mem, Finset.univ_inter]

/-- `Σ l^|b|` and `Σ |b| l^|b|` over all subsets. -/
lemma sum_pow {β : Type} [DecidableEq β] (l : ℝ) (u : Finset β) :
    (∑ b ∈ u.powerset, l ^ b.card) = (1 + l) ^ u.card ∧
    (1 + l) * (∑ b ∈ u.powerset, (b.card : ℝ) * l ^ b.card) = u.card * l * (1 + l) ^ u.card := by
  induction u using Finset.induction with
  | empty => simp
  | insert x u hx ih =>
    obtain ⟨h1, h2⟩ := ih
    have c : ∀ b ∈ u.powerset, (insert x b).card = b.card + 1 := fun b hb =>
      Finset.card_insert_of_notMem fun h => hx (Finset.mem_powerset.1 hb h)
    constructor
    · rw [Finset.sum_powerset_insert hx, Finset.card_insert_of_notMem hx, h1]
      rw [Finset.sum_congr rfl fun b hb => by rw [c b hb, pow_succ], ← Finset.sum_mul, h1]
      ring
    · rw [Finset.sum_powerset_insert hx, Finset.card_insert_of_notMem hx]
      have e : (∑ b ∈ u.powerset, ((insert x b).card : ℝ) * l ^ (insert x b).card)
          = l * (∑ b ∈ u.powerset, (b.card : ℝ) * l ^ b.card) + l * (∑ b ∈ u.powerset, l ^ b.card) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [c b hb, pow_succ]; push_cast; ring
      rw [e, h1]
      push_cast
      rw [pow_succ]
      linear_combination (1 + l) * h2

/-- Partition function and first moment of the path. -/
def Z3 (l : ℝ) : ℝ := 1 + 3 * l + l ^ 2
def M3 (l : ℝ) : ℝ := 3 * l + 2 * l ^ 2

lemma sum_I3 (g : ℕ → ℝ) : (∑ a ∈ I3, g a.card) = g 0 + g 1 + g 1 + g 1 + g 2 := by
  have e : I3 = insert ∅ (insert {0} (insert {1} (insert {2} {({0, 2} : Finset (Fin 3))}))) := rfl
  rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have c : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  rw [c]
  simp only [Finset.card_empty, Finset.card_singleton]
  ring

lemma Z_G {s : ℕ} (l : ℝ) : Z (G s) l = Z3 l * (1 + l) ^ s := by
  have h := sum_ind (s := s) l (fun _ => 1)
  simp only [mul_one] at h
  unfold Z
  rw [h]
  have e : ∀ a : Finset (Fin 3), (∑ b : Finset (Fin s), l ^ (a.card + b.card)) = l ^ a.card * (1 + l) ^ s := by
    intro a
    rw [← Finset.powerset_univ]
    simp only [pow_add]
    rw [← Finset.mul_sum, (sum_pow l univ).1, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_mul, sum_I3 (fun n => l ^ n)]
  unfold Z3; ring

/-- **The mean size of `P_3 ⊔ s K_1`** is that of the path plus `s q`. -/
lemma meanS_G (s : ℕ) {l : ℝ} (hl : 0 < l) : meanS (G s) l = M3 l / Z3 l + s * qq l := by
  have h1 : (0 : ℝ) < 1 + l := by linarith
  have hZ3 : 0 < Z3 l := by unfold Z3; positivity
  have hZ : 0 < Z3 l * (1 + l) ^ s := mul_pos hZ3 (pow_pos h1 s)
  have key : (1 + l) * (∑ T : Finset (Fin 3 ⊕ Fin s), (if IsInd (G s) T then l ^ T.card else 0) * (T.card : ℝ))
      = (M3 l * (1 + l) + Z3 l * (s * l)) * (1 + l) ^ s := by
    rw [sum_ind (s := s) l (fun n => (n : ℝ))]
    have e : ∀ a : Finset (Fin 3), (1 + l) * (∑ b : Finset (Fin s), l ^ (a.card + b.card) * ((a.card + b.card : ℕ) : ℝ))
        = ((a.card : ℝ) * l ^ a.card * (1 + l) + l ^ a.card * (s * l)) * (1 + l) ^ s := by
      intro a
      have split : (∑ b : Finset (Fin s), l ^ (a.card + b.card) * ((a.card + b.card : ℕ) : ℝ))
          = (a.card : ℝ) * l ^ a.card * (∑ b ∈ (univ : Finset (Fin s)).powerset, l ^ b.card)
            + l ^ a.card * (∑ b ∈ (univ : Finset (Fin s)).powerset, (b.card : ℝ) * l ^ b.card) := by
        rw [Finset.powerset_univ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [pow_add]; push_cast; ring
      obtain ⟨p1, p2⟩ := sum_pow l (univ : Finset (Fin s))
      rw [Finset.card_univ, Fintype.card_fin] at p1 p2
      rw [split, p1]
      linear_combination (l ^ a.card) * p2
    rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_mul,
      sum_I3 (fun n => (n : ℝ) * l ^ n * (1 + l) + l ^ n * (s * l))]
    unfold M3 Z3; push_cast; ring
  have mean : meanS (G s) l
      = (∑ T : Finset (Fin 3 ⊕ Fin s), (if IsInd (G s) T then l ^ T.card else 0) * (T.card : ℝ)) / Z (G s) l := by
    unfold meanS ex hc szS
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [mean, Z_G]
  set N := (∑ T : Finset (Fin 3 ⊕ Fin s), (if IsInd (G s) T then l ^ T.card else 0) * (T.card : ℝ)) with hN
  have hN' : N = (M3 l * (1 + l) + Z3 l * (s * l)) * (1 + l) ^ s / (1 + l) := by
    rw [eq_div_iff h1.ne', mul_comm]; exact key
  have p : (1 + l) ^ s ≠ 0 := (pow_pos h1 s).ne'
  have h2 : (1 + l) ≠ 0 := h1.ne'
  have h3 : Z3 l ≠ 0 := hZ3.ne'
  rw [hN']; unfold qq
  field_simp

lemma alpha_G (s : ℕ) : alpha (G s) = s + 2 := by
  apply le_antisymm
  · refine Finset.sup_le fun T hT => ?_
    have hT' : IsInd (G s) T := by simpa using hT
    have e : T = T.toLeft.disjSum T.toRight := (Finset.toLeft_disjSum_toRight).symm
    rw [e] at hT' ⊢
    have ha := (isInd_iff _ _).1 hT'
    have c2 : ∀ a ∈ I3, a.card ≤ 2 := by decide
    have cb : T.toRight.card ≤ s := (Finset.card_le_univ _).trans (by simp)
    rw [Finset.card_disjSum]
    have := c2 _ ha
    omega
  · have hI : IsInd (G s) (({0, 2} : Finset (Fin 3)).disjSum (univ : Finset (Fin s))) :=
      (isInd_iff _ _).2 (by decide)
    refine le_of_eq_of_le ?_ hI.card_le_alpha
    rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    have c : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    omega

lemma not_reach {W : Type} {H : SimpleGraph W} {x y : W} (h : ∀ z, ¬ H.Adj x z) (hne : x ≠ y) : ¬ H.Reachable x y := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hne rfl
  | cons a _ => exact h _ a

lemma mA_le_card {W : Type} [Fintype W] (H : SimpleGraph W) (A T : Finset W) : mA H A T ≤ A.card := by
  unfold mA; exact Finset.card_filter_le _ _

lemma acyclic_G (s : ℕ) : (G s).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rcases v with i | i
  swap
  · exact absurd hvw (not_adj_r i _)
  rcases w with j | j
  swap
  · exact absurd hvw (not_adj_r' j _)
  rw [SimpleGraph.isBridge_iff]
  -- one end of the edge is a leaf of the path: after deleting the edge it has no neighbour
  have leaf : ∀ a b : Fin 3, (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 1) →
      ¬ ((G s).deleteEdges {s(.inl a, .inl b)}).Reachable (.inl a) (.inl b) := by
    intro a b hab
    refine not_reach (fun z hz => ?_) (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
    rw [SimpleGraph.deleteEdges_adj] at hz
    obtain ⟨hz, hne⟩ := hz
    rcases z with c | c
    · have : c = b := by
        rw [adj_ll] at hz
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases c <;> simp at hz ⊢
      subst this
      exact hne rfl
    · exact not_adj_r' c _ hz
  rw [adj_ll] at hvw
  have cases : (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (j = 0 ∧ i = 1) ∨ (j = 2 ∧ i = 1) := by
    revert hvw; revert i j; decide
  rcases cases with h | h | h | h
  · exact leaf i j (Or.inl h)
  · exact leaf i j (Or.inr h)
  · intro r
    rw [Sym2.eq_swap] at r
    exact leaf j i (Or.inl h) r.symm
  · intro r
    rw [Sym2.eq_swap] at r
    exact leaf j i (Or.inr h) r.symm

lemma N3_G (s : ℕ) : 1 ≤ N3 (G s) := by
  unfold N3
  set c := (G s).connectedComponentMk (.inl 0) with hc
  have mem : ∀ i : Fin 3, (Sum.inl i : Fin 3 ⊕ Fin s) ∈ c.supp := by
    intro i
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hc, SimpleGraph.ConnectedComponent.eq]
    have r1 : (G s).Reachable (.inl 1) (.inl 0) :=
      SimpleGraph.Adj.reachable (by rw [adj_ll]; simp)
    have r2 : (G s).Reachable (.inl 2) (.inl 1) :=
      SimpleGraph.Adj.reachable (by rw [adj_ll]; simp)
    fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · exact r1
    · exact r2.trans r1
  have h3 : 3 ≤ Nat.card c.supp := by
    have : Nat.card (Fin 3) ≤ Nat.card c.supp :=
      Nat.card_le_card_of_injective (fun i => (⟨.inl i, mem i⟩ : c.supp)) fun a b h => by
        simpa using h
    simpa using this
  have : Nonempty {c : (G s).ConnectedComponent // 3 ≤ Nat.card c.supp} := ⟨⟨c, h3⟩⟩
  exact Nat.card_pos

/-- **The family `P_3 ⊔ s K_1` gives a situation of Case 5 with `a < λ_k < b`** as soon as the mean at `a` is below
`k` and the mean at `b` above it. -/
theorem sit_exists (s k : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b) (hk : 6 ≤ k) (hcut : 3 * k + 3 ≤ 2 * s + 5)
    (hn : s + 3 ≤ n0 k - 1) (hlo : M3 a / Z3 a + s * qq a < k) (hhi : (k : ℝ) < M3 b / Z3 b + s * qq b) :
    ∃ (l : ℝ) (A : Finset (Fin 3 ⊕ Fin s)), Sit (G s) k l A ∧ a < l ∧ l < b ∧ VA (G s) l A ≤ qq l * (1 - qq l) * (s + 2) := by
  have hcard : Fintype.card (Fin 3 ⊕ Fin s) = s + 3 := by simp; omega
  have hcut' : k < cutoff (G s) := by unfold cutoff; rw [alpha_G]; omega
  have hkα : k < alpha (G s) := by rw [alpha_G]; omega
  obtain ⟨l, ⟨hl, hm⟩, -⟩ := HardCore.exists_activity_mean (G s) k (by omega) hkα
  have mono := (HardCore.mean_strictMono (G s) (by omega)).2.1
  have hb : 0 < b := ha.trans hab
  have h1 : a < l := by
    have : meanS (G s) a < meanS (G s) l := by rw [meanS_G s ha, hm]; exact hlo
    exact (mono.lt_iff_lt ha hl).1 this
  have h2 : l < b := by
    have : meanS (G s) l < meanS (G s) b := by rw [meanS_G s hb, hm]; exact hhi
    exact (mono.lt_iff_lt hl hb).1 this
  obtain ⟨A, hA⟩ := HardCore.exists_heaviest (G s) l
  have S : Sit (G s) k l A :=
    { ac := acyclic_G s, cut := hcut', k6 := hk, l0 := hl, mean := hm, hv := hA, n3 := N3_G s,
      nlt := by rw [hcard]; exact hn }
  refine ⟨l, A, S, h1, h2, ?_⟩
  -- `X = E m ≤ |A| ≤ α`
  have hAc : (A.card : ℝ) ≤ (s : ℝ) + 2 := by
    have h := hA.1.card_le_alpha
    rw [alpha_G] at h
    exact_mod_cast h
  have hX : XA (G s) l A ≤ (s : ℝ) + 2 := by
    have law := (HardCore.s2_law (G s) hl)
    refine le_trans ?_ hAc
    unfold XA ex
    refine le_trans (Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
      (show ((mA (G s) A T : ℕ) : ℝ) ≤ (A.card : ℝ) from Nat.cast_le.2 (mA_le_card _ _ _)) (law.nonneg T)) (le_of_eq ?_)
    rw [← Finset.sum_mul, law.sum_one, one_mul]
  have q0 := q_pos hl
  have q1 := q_lt_one hl
  exact mul_le_mul_of_nonneg_left hX (mul_nonneg q0.le (by linarith))

/-- `κ` falls for activities above `1`, so `κ(λ) ≤ κ(a)`. -/
lemma kap_le {a l : ℝ} (ha : 1 ≤ a) (h : a ≤ l) : qq l * (1 - qq l) ≤ qq a * (1 - qq a) := by
  have e : ∀ x : ℝ, 0 < x → qq x * (1 - qq x) = x / (1 + x) ^ 2 := by
    intro x hx; unfold qq; field_simp; ring
  rw [e l (by linarith), e a (by linarith), div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le ha (ha.trans h)))]

/-- **The region of 8.C(iv) is not empty**: `P_3 ⊔ 14 K_1`, `k = 10`, `161/100 < λ_10 < 251/100`, `V < 6`. -/
theorem core_inhabited : ∃ (l : ℝ) (A : Finset (Fin 3 ⊕ Fin 14)), Sit (G 14) 10 l A ∧ 161 / 100 < l ∧
    l < 251 / 100 ∧ VA (G 14) l A < 6 := by
  have n10 : n0 10 = 47 := Sparse.n0_values.1.2.2.2.2.2.2.2.1
  obtain ⟨l, A, S, h1, h2, hV⟩ := sit_exists 14 10 (161 / 100) (251 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [n10]; norm_num) (by norm_num [M3, Z3, qq]) (by norm_num [M3, Z3, qq])
  refine ⟨l, A, S, h1, h2, hV.trans_lt ?_⟩
  have := kap_le (a := 161 / 100) (l := l) (by norm_num) h1.le
  have e : qq (161 / 100) * (1 - qq (161 / 100)) ≤ 237 / 1000 := by norm_num [qq]
  push_cast
  nlinarith

/-- **The region of the two separate budgets is not empty**: `P_3 ⊔ 18 K_1`, `k = 10`, `λ_10` between `9/10` and `11/10`. -/
theorem below_inhabited : ∃ (l : ℝ) (A : Finset (Fin 3 ⊕ Fin 18)), Sit (G 18) 10 l A ∧ 1 / 4 ≤ l ∧ l < 121 / 100 := by
  have n10 : n0 10 = 47 := Sparse.n0_values.1.2.2.2.2.2.2.2.1
  obtain ⟨l, A, S, h1, h2, -⟩ := sit_exists 18 10 (9 / 10) (11 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [n10]; norm_num) (by norm_num [M3, Z3, qq]) (by norm_num [M3, Z3, qq])
  exact ⟨l, A, S, by linarith, by linarith⟩

/-- **The region of the joint budget is not empty below `161/100`**: `P_3 ⊔ 15 K_1`, `k = 10`, `121/100 < λ_10 < 161/100`, `V < 6`. -/
theorem low_core_inhabited : ∃ (l : ℝ) (A : Finset (Fin 3 ⊕ Fin 15)), Sit (G 15) 10 l A ∧ 121 / 100 ≤ l ∧
    l ≤ 161 / 100 ∧ VA (G 15) l A < 6 := by
  have n10 : n0 10 = 47 := Sparse.n0_values.1.2.2.2.2.2.2.2.1
  obtain ⟨l, A, S, h1, h2, hV⟩ := sit_exists 15 10 (121 / 100) (161 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [n10]; norm_num) (by norm_num [M3, Z3, qq]) (by norm_num [M3, Z3, qq])
  refine ⟨l, A, S, h1.le, h2.le, hV.trans_lt ?_⟩
  have := kap_le (a := 121 / 100) (l := l) (by norm_num) h1.le
  have e : qq (121 / 100) * (1 - qq (121 / 100)) ≤ 248 / 1000 := by norm_num [qq]
  push_cast
  nlinarith

end FPL.Case5

#print axioms FPL.Case5.sit_exists
#print axioms FPL.Case5.core_inhabited
#print axioms FPL.Case5.below_inhabited
#print axioms FPL.Case5.low_core_inhabited
