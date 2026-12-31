import FPL.Setting
import FPL.Coins.Basic

/-!
# 2.1: coins under the hard-core law

Finite laws, the binomial weights, and 2.1 (`FPL.coins_law`): given `S` outside `A`, the number of vertices of `A` in
`S` has the binomial law.  It is proved from the set identity of `FPL/Coins/Basic.lean`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Coins.Tower

variable {V : Type} [Fintype V]

/-! ## Finite laws -/
section Law
variable {Ω : Type} [Fintype Ω]

lemma ex_add (P f g : Ω → ℝ) : ex P (fun ω => f ω + g ω) = ex P f + ex P g := by
  simp only [ex, mul_add, Finset.sum_add_distrib]

lemma ex_const {P : Ω → ℝ} (hP : IsLaw P) (c : ℝ) : ex P (fun _ => c) = c := by
  simp only [ex, ← Finset.sum_mul, hP.sum_one, one_mul]

lemma ex_mul_left (P f : Ω → ℝ) (c : ℝ) : ex P (fun ω => c * f ω) = c * ex P f := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ex_nonneg {P : Ω → ℝ} (hP : IsLaw P) (f : Ω → ℝ) (h : ∀ ω, 0 ≤ f ω) : 0 ≤ ex P f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hP.nonneg ω) (h ω)

lemma ex_mono {P : Ω → ℝ} (hP : IsLaw P) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : ex P f ≤ ex P g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hP.nonneg ω)

lemma ex_sum {ι : Type*} (s : Finset ι) (P : Ω → ℝ) (f : ι → Ω → ℝ) :
    ex P (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, ex P (f i) := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_comm

lemma pr_eq_ex (P : Ω → ℝ) (A : Ω → Prop) [DecidablePred A] :
    pr P A = ex P (fun ω => if A ω then 1 else 0) := by
  simp only [pr, ex]
  exact Finset.sum_congr rfl fun ω _ => by by_cases h : A ω <;> simp [h]

lemma cov_eq {P : Ω → ℝ} (hP : IsLaw P) (f g : Ω → ℝ) :
    cov P f g = ex P (fun ω => f ω * g ω) - ex P f * ex P g := by
  have : (fun ω => (f ω - ex P f) * (g ω - ex P g)) =
      fun ω => (f ω * g ω + (-(ex P g)) * f ω) + ((-(ex P f)) * g ω + ex P f * ex P g) := by
    funext ω; ring
  simp only [cov]
  rw [this, ex_add, ex_add, ex_add, ex_mul_left, ex_mul_left, ex_const hP]
  ring

end Law

/-! ## Independent sets and the law -/

omit [Fintype V] in
lemma ind_empty (G : SimpleGraph V) : IsInd G ∅ := fun u hu => absurd hu (Finset.notMem_empty u)

omit [Fintype V] in
lemma ind_mono {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T) (hT : IsInd G T) : IsInd G S :=
  fun u hu v hv => hT u (h hu) v (h hv)

omit [Fintype V] in
lemma ind_singleton (G : SimpleGraph V) (v : V) : IsInd G {v} := by
  intro a ha b hb
  rw [mem_singleton] at ha hb
  subst ha; subst hb; exact G.irrefl

omit [Fintype V] in
lemma ind_insert {G : SimpleGraph V} {T : Finset V} {v : V} (hT : IsInd G T)
    (h : ∀ u ∈ T, ¬ G.Adj v u) : IsInd G (insert v T) := by
  intro a ha b hb
  rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
  · exact G.irrefl
  · exact h b hb'
  · exact fun hab => h a ha' hab.symm
  · exact hT a ha' b hb'

lemma Z_pos (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) : 0 < Z G l := by
  refine Finset.sum_pos' (fun T _ => by split_ifs <;> positivity) ⟨∅, mem_univ _, ?_⟩
  rw [ite_eq_left (ind_empty G)]
  positivity

lemma law (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) : IsLaw (hc G l) where
  nonneg T := div_nonneg (by split_ifs <;> positivity) (Z_pos G hl).le
  sum_one := by
    simp only [hc]
    rw [← Finset.sum_div]
    exact div_self (Z_pos G hl).ne'

lemma hc_pos (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) {T : Finset V} (hT : IsInd G T) :
    0 < hc G l T := by
  unfold hc
  rw [ite_eq_left hT]
  exact div_pos (by positivity) (Z_pos G hl)

lemma hc_zero (G : SimpleGraph V) (l : ℝ) {T : Finset V} (hT : ¬ IsInd G T) : hc G l T = 0 := by
  unfold hc
  rw [ite_eq_right hT, zero_div]

/-! ## `q` and the binomial weights -/

lemma qq_pos {l : ℝ} (hl : 0 < l) : 0 < qq l := by unfold qq; positivity
lemma one_sub_qq {l : ℝ} (hl : 0 < l) : 1 - qq l = 1 / (1 + l) := by
  unfold qq; field_simp; ring
lemma qq_lt_one {l : ℝ} (hl : 0 < l) : qq l < 1 := by
  have := one_sub_qq hl
  have h : 0 < 1 / (1 + l) := by positivity
  linarith

lemma bin_nat (q : ℝ) (m j : ℕ) :
    bin q m (j : ℤ) = if j ≤ m then (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) else 0 := by
  unfold bin
  by_cases h : j ≤ m
  · rw [ite_eq_left ⟨by positivity, by exact_mod_cast h⟩, ite_eq_left h]
    simp
  · rw [ite_eq_right (fun h' => h (by exact_mod_cast h'.2)), ite_eq_right h]

lemma bin_nat_le {q : ℝ} {m j : ℕ} (h : j ≤ m) :
    bin q m (j : ℤ) = (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) := by rw [bin_nat, ite_eq_left h]

/-- The binomial weight times `(1+λ)^m`. -/
lemma bin_mul {l : ℝ} (hl : 0 < l) {m j : ℕ} (h : j ≤ m) :
    (1 + l) ^ m * bin (qq l) m (j : ℤ) = (m.choose j : ℝ) * l ^ j := by
  rw [bin_nat_le h, one_sub_qq hl]
  have h1 : (1 + l) ^ m = (1 + l) ^ j * (1 + l) ^ (m - j) := by rw [← pow_add]; congr 1; omega
  have h2 : (1 + l) ≠ 0 := by positivity
  rw [h1, qq, div_pow, div_pow, one_pow]
  field_simp

lemma bin_eval (q : ℝ) {m j : ℕ} (h : j ≤ m) :
    bin q m (j : ℤ) = (bernsteinPolynomial ℝ m j).eval q := by
  rw [bin_nat_le h]; simp [bernsteinPolynomial]

lemma bin_sum (q : ℝ) (m : ℕ) : ∑ j ∈ range (m + 1), bin q m (j : ℤ) = 1 := by
  have h := congrArg (Polynomial.eval q) (bernsteinPolynomial.sum ℝ m)
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j hj => bin_eval q (by have := mem_range.1 hj; omega)

lemma bin_sum1 (q : ℝ) (m : ℕ) : ∑ j ∈ range (m + 1), bin q m (j : ℤ) * j = q * m := by
  have h := congrArg (Polynomial.eval q) (bernsteinPolynomial.sum_smul ℝ m)
  rw [Polynomial.eval_finsetSum] at h
  simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X] at h
  rw [mul_comm q, ← h]
  exact Finset.sum_congr rfl fun j hj => by
    rw [bin_eval q (by have := mem_range.1 hj; omega), mul_comm]

lemma cast_pred (j : ℕ) : ((j * (j - 1) : ℕ) : ℝ) = (j : ℝ) ^ 2 - j := by
  cases j with
  | zero => simp
  | succ n => push_cast [Nat.add_sub_cancel]; ring

lemma bin_sum2 (q : ℝ) (m : ℕ) :
    ∑ j ∈ range (m + 1), bin q m (j : ℤ) * (j : ℝ) ^ 2 = q * (1 - q) * m + (q * m) ^ 2 := by
  have h := congrArg (Polynomial.eval q) (bernsteinPolynomial.sum_mul_smul ℝ m)
  rw [Polynomial.eval_finsetSum] at h
  simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X,
    Polynomial.eval_pow, cast_pred] at h
  have h1 := bin_sum1 q m
  have h3 : ∑ j ∈ range (m + 1), bin q m (j : ℤ) * (j : ℝ) ^ 2 =
      ∑ j ∈ range (m + 1), ((j : ℝ) ^ 2 - j) * (bernsteinPolynomial ℝ m j).eval q +
        ∑ j ∈ range (m + 1), bin q m (j : ℤ) * j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      rw [bin_eval q (by have := mem_range.1 hj; omega)]; ring
  rw [h3, h, h1]; ring

/-- Picking one value. -/
lemma bin_pick (q : ℝ) (m : ℕ) (d : ℤ) :
    ∑ j ∈ range (m + 1), bin q m (j : ℤ) * (if (j : ℤ) = d then 1 else 0) = bin q m d := by
  by_cases h : 0 ≤ d ∧ d ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb
      rw [ite_eq_right (by exact_mod_cast hb), mul_zero]
    · intro hn
      exact absurd (mem_range.2 (by have := h.2; omega)) hn
  · rw [show bin q m d = 0 from ite_eq_right h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := mem_range.1 hj
    rw [ite_eq_right (by rintro rfl; exact h ⟨by positivity, by omega⟩), mul_zero]

/-! ## 2.1, Coins -/

lemma mA_sdiff (G : SimpleGraph V) {A : Finset V} (hA : IsInd G A) (T : Finset V) :
    mA G A T = mA G A (T \ A) := by
  unfold mA
  congr 1
  refine Finset.filter_congr fun a ha => ⟨fun h u hu => h u (mem_sdiff.1 hu).1, fun h u hu => ?_⟩
  by_cases huA : u ∈ A
  · exact hA a ha u huA
  · exact h u (mem_sdiff.2 ⟨hu, huA⟩)

/-- The mean of `F(S)`, summed over `U = S \ A` and, for each `U`, over the sets `B` of free vertices. -/
lemma ex_outside (G : SimpleGraph V) (l : ℝ) {A : Finset V} (hA : IsInd G A) (F : Finset V → ℝ) :
    ex (hc G l) F =
      (∑ U ∈ FPL.outside G A, ∑ B ∈ (FPL.free G A U).powerset, l ^ (U ∪ B).card * F (U ∪ B)) / Z G l := by
  rw [← FPL.sum_indSets_eq_coins hA (fun T => l ^ T.card * F T), ex, FPL.indSets, Finset.sum_filter,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold hc
  split_ifs <;> ring

/-- `B` a set of free vertices and `U` disjoint from `A`: the union splits back into `U` and `B`. -/
lemma union_parts {G : SimpleGraph V} {A U B : Finset V} (hU : U ∈ FPL.outside G A) (hB : B ⊆ FPL.free G A U) :
    (U ∪ B) \ A = U ∧ (U ∪ B) ∩ A = B ∧ (U ∪ B).card = U.card + B.card := by
  have hd : Disjoint U A := (mem_filter.1 hU).2
  have hBA : B ⊆ A := hB.trans (filter_subset _ _)
  refine ⟨?_, ?_, card_union_of_disjoint (hd.mono_right hBA)⟩
  · rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hd, sdiff_eq_empty_iff_subset.2 hBA, union_empty]
  · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hd, empty_union, inter_eq_left.2 hBA]

/-- Weights `λ^{|B|}` on the subsets of `s` are `(1+λ)^{|s|}` times the binomial law. -/
lemma sum_powerset_bin {l : ℝ} (hl : 0 < l) (s : Finset V) (f : ℕ → ℝ) :
    ∑ B ∈ s.powerset, l ^ B.card * f B.card =
      (1 + l) ^ s.card * ∑ j ∈ range (s.card + 1), bin (qq l) s.card (j : ℤ) * f j := by
  rw [Finset.sum_powerset_apply_card (fun j => l ^ j * f j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc, bin_mul hl (by have := mem_range.1 hj; omega)]

/-- The mean of a function of `S \ A` and of `|S ∩ A|`. -/
lemma ex_parts (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : IsInd G A)
    (g : Finset V → ℕ → ℝ) :
    ex (hc G l) (fun T => g (T \ A) (T ∩ A).card) =
      (∑ U ∈ FPL.outside G A, l ^ U.card * (1 + l) ^ mA G A U *
        ∑ j ∈ range (mA G A U + 1), bin (qq l) (mA G A U) (j : ℤ) * g U j) / Z G l := by
  rw [ex_outside G l hA]
  congr 1
  refine Finset.sum_congr rfl fun U hU => ?_
  have h := sum_powerset_bin hl (FPL.free G A U) (g U)
  rw [show mA G A U = (FPL.free G A U).card from rfl, mul_assoc, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  obtain ⟨h1, h2, h3⟩ := union_parts hU (mem_powerset.1 hB)
  rw [h1, h2, h3, pow_add, mul_assoc]

end FPL.Coins.Tower

namespace FPL

open Finset

variable {V : Type} [Fintype V]

/-- **[2.1] Coins, as a statement on the hard-core law.** `m` is a function of `S \ A`, and given `S \ A = U`
the number `N_A = |S ∩ A|` has the binomial law `b_{m(U)}`.  (Counting form: `FPL.cnt_eq_sum_choose`.) -/
theorem coins_law (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) (A : Finset V) (hA : IsInd G A) :
    (∀ T : Finset V, IsInd G T → mA G A T = mA G A (T \ A)) ∧
    ∀ (U : Finset V) (j : ℕ), pr (hc G l) (fun T => T \ A = U ∧ (T ∩ A).card = j) =
      pr (hc G l) (fun T => T \ A = U) * bin (qq l) (mA G A U) j := by
  refine ⟨fun T _ => Coins.Tower.mA_sdiff G hA T, fun U j => ?_⟩
  have joint := Coins.Tower.ex_parts G hl hA (fun U' j' => if U' = U ∧ j' = j then 1 else 0)
  have marg := Coins.Tower.ex_parts G hl hA (fun U' _ => if U' = U then 1 else 0)
  rw [Coins.Tower.pr_eq_ex, Coins.Tower.pr_eq_ex, joint, marg, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun U' _ => ?_
  by_cases h : U' = U
  · subst h
    have e := Coins.Tower.bin_pick (qq l) (mA G A U') (j : ℤ)
    simp only [Nat.cast_inj] at e
    simp only [true_and, ite_true, mul_one, Coins.Tower.bin_sum, e]
  · simp only [h, false_and, ite_false, mul_zero, Finset.sum_const_zero, zero_mul]

end FPL

namespace FPL.Coins.Tower

variable {V : Type} [Fintype V]

/-- The mean of a function of `f ω`, by the values of `f`. -/
lemma ex_comp {Ω β : Type} [Fintype Ω] [Fintype β] [DecidableEq β] (P : Ω → ℝ) (f : Ω → β) (F : β → ℝ) :
    ex P (fun ω => F (f ω)) = ∑ y, pr P (fun ω => f ω = y) * F y := by
  simp only [ex, pr, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ => by rw [Finset.sum_ite_eq univ (f ω), ite_eq_left (mem_univ _)]

/-- 2.1 as a rule for means: given `S \ A`, the number `|S ∩ A|` has the binomial law.  From `FPL.coins_law`. -/
lemma tower (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : IsInd G A)
    (g : Finset V → ℕ → ℝ) :
    ex (hc G l) (fun T => g (T \ A) (T ∩ A).card) =
      ex (hc G l) (fun T => ∑ j ∈ range (mA G A T + 1), bin (qq l) (mA G A T) (j : ℤ) * g (T \ A) j) := by
  have law21 := FPL.coins_law G hl A hA
  have hm : ∀ T : Finset V, mA G A T = mA G A (T \ A) := fun T => mA_sdiff G hA T
  -- the right side depends on `S \ A` only
  have right : ex (hc G l) (fun T => ∑ j ∈ range (mA G A T + 1), bin (qq l) (mA G A T) (j : ℤ) * g (T \ A) j) =
      ∑ U, pr (hc G l) (fun T => T \ A = U) *
        ∑ j ∈ range (mA G A U + 1), bin (qq l) (mA G A U) (j : ℤ) * g U j := by
    rw [← ex_comp (hc G l) (fun T => T \ A)]
    congr 1
    funext T
    rw [hm T]
  -- the left side by the two values `S \ A` and `|S ∩ A| ≤ |A|`
  have lt : ∀ T : Finset V, (T ∩ A).card < A.card + 1 := fun T =>
    Nat.lt_succ_of_le (card_le_card inter_subset_right)
  have left := ex_comp (hc G l) (fun T => (T \ A, (⟨(T ∩ A).card, lt T⟩ : Fin (A.card + 1))))
    (fun p => g p.1 p.2.val)
  rw [left, right, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun U _ => ?_
  have joint : ∀ j : Fin (A.card + 1),
      pr (hc G l) (fun T => (T \ A, (⟨(T ∩ A).card, lt T⟩ : Fin (A.card + 1))) = (U, j)) =
        pr (hc G l) (fun T => T \ A = U) * bin (qq l) (mA G A U) (j.val : ℤ) := by
    intro j
    rw [← law21.2 U j.val]
    congr 1
    funext T
    rw [Prod.mk.injEq, Fin.ext_iff]
  simp only [joint, mul_assoc, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => bin (qq l) (mA G A U) (j : ℤ) * g U j)]
  congr 1
  have hle : mA G A U + 1 ≤ A.card + 1 := Nat.succ_le_succ (card_filter_le _ _)
  refine (Finset.sum_subset (range_mono hle) fun j _ hj => ?_).symm
  have : mA G A U < j := by
    rw [mem_range] at hj; omega
  rw [bin, ite_eq_right (fun h => absurd (show (j : ℤ) ≤ (mA G A U : ℤ) from h.2) (by omega)), zero_mul]

end FPL.Coins.Tower

#print axioms FPL.coins_law
#print axioms FPL.Coins.Tower.tower
