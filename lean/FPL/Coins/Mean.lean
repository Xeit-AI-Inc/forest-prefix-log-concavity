import FPL.Coins.Tower

/-!
# 3.2: the mean as a function of the activity

`E|S|` is continuous and increases strictly in `λ` from `0` to `α`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Coins

open FPL.Coins.Tower

variable {V : Type} [Fintype V]

namespace Tower

/-- The numerator of the mean. -/
noncomputable def Nu (G : SimpleGraph V) (l : ℝ) : ℝ :=
  ∑ T : Finset V, if IsInd G T then l ^ T.card * (T.card : ℝ) else 0

lemma meanS_div (G : SimpleGraph V) (l : ℝ) : meanS G l = Nu G l / Z G l := by
  rw [meanS, ex, Nu, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold hc szS
  split_ifs <;> ring

lemma cont_Z (G : SimpleGraph V) : Continuous (Z G) := by
  unfold Z
  refine continuous_finsetSum _ fun T _ => ?_
  split_ifs <;> fun_prop

lemma cont_Nu (G : SimpleGraph V) : Continuous (Nu G) := by
  unfold Nu
  refine continuous_finsetSum _ fun T _ => ?_
  split_ifs <;> fun_prop

lemma Z_zero (G : SimpleGraph V) : Z G 0 = 1 := by
  unfold Z
  rw [Finset.sum_eq_single ∅]
  · rw [ite_eq_left (ind_empty G)]; simp
  · intro T _ hT
    rw [zero_pow (card_ne_zero_of_mem (nonempty_iff_ne_empty.2 hT).choose_spec), ite_self]
  · exact fun h => absurd (mem_univ _) h

lemma Nu_zero (G : SimpleGraph V) : Nu G 0 = 0 := by
  unfold Nu
  refine Finset.sum_eq_zero fun T _ => ?_
  rcases eq_or_ne T.card 0 with h | h
  · rw [h]; simp
  · rw [zero_pow h, zero_mul, ite_self]

lemma card_le_alpha {G : SimpleGraph V} {T : Finset V} (h : IsInd G T) : T.card ≤ alpha G :=
  Finset.le_sup (f := Finset.card) (by simpa using h)

lemma exists_alpha (G : SimpleGraph V) : ∃ T, IsInd G T ∧ T.card = alpha G := by
  have hne : (univ.filter fun T : Finset V => IsInd G T).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, ind_empty G⟩⟩
  obtain ⟨T, hT, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨T, by simpa using hT, h.symm⟩

/-- `x^a y^b - x^b y^a` has the sign of `a - b` for `0 < y < x`. -/
lemma swap_nonneg {x y : ℝ} (hy : 0 < y) (hxy : y < x) (a b : ℕ) :
    0 ≤ ((a : ℝ) - b) * (x ^ a * y ^ b - x ^ b * y ^ a) := by
  have hx := hy.trans hxy
  have key : ∀ c d : ℕ, 0 ≤ x ^ (c + d) * y ^ c - x ^ c * y ^ (c + d) := fun c d => by
    have h1 : y ^ d ≤ x ^ d := pow_le_pow_left₀ hy.le hxy.le d
    have h2 : x ^ (c + d) * y ^ c - x ^ c * y ^ (c + d) = x ^ c * y ^ c * (x ^ d - y ^ d) := by ring
    rw [h2]
    exact mul_nonneg (by positivity) (sub_nonneg.2 h1)
  rcases le_total b a with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact mul_nonneg (by push_cast; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (key b d)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    refine mul_nonneg_of_nonpos_of_nonpos (by push_cast; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) ?_
    linarith [key a d]

lemma mono_aux (G : SimpleGraph V) (v : V) {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    0 < Nu G x * Z G y - Nu G y * Z G x := by
  have hx := hy.trans hxy
  let F : Finset V → Finset V → ℝ := fun S T =>
    if IsInd G S ∧ IsInd G T then x ^ S.card * y ^ T.card * ((S.card : ℝ) - T.card) else 0
  have h1 : Nu G x * Z G y - Nu G y * Z G x = ∑ S, ∑ T, F S T := by
    have e1 : Nu G x * Z G y = ∑ S : Finset V, ∑ T : Finset V,
        if IsInd G S ∧ IsInd G T then x ^ S.card * y ^ T.card * (S.card : ℝ) else 0 := by
      rw [Nu, Z, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
      by_cases hS : IsInd G S <;> by_cases hT : IsInd G T <;> simp [hS, hT]
      ring
    have e2 : Nu G y * Z G x = ∑ S : Finset V, ∑ T : Finset V,
        if IsInd G S ∧ IsInd G T then x ^ S.card * y ^ T.card * (T.card : ℝ) else 0 := by
      rw [mul_comm, Nu, Z, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
      by_cases hS : IsInd G S <;> by_cases hT : IsInd G T <;> simp [hS, hT]
      ring
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [F]
    split_ifs <;> ring
  have h2 : 2 * ∑ S, ∑ T, F S T = ∑ S, ∑ T, (F S T + F T S) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun S T => F T S)]
    ring
  have h3 : ∀ S T, 0 ≤ F S T + F T S := fun S T => by
    by_cases h : IsInd G S ∧ IsInd G T
    · simp only [F]
      rw [ite_eq_left h, ite_eq_left h.symm]
      have := swap_nonneg hy hxy S.card T.card
      linarith
    · simp only [F]
      rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm), add_zero]
  have h4 : 0 < F {v} ∅ + F ∅ {v} := by
    simp only [F]
    rw [ite_eq_left ⟨ind_singleton G v, ind_empty G⟩, ite_eq_left ⟨ind_empty G, ind_singleton G v⟩]
    simp only [card_singleton, card_empty]
    push_cast
    linarith
  have h5 : 0 < ∑ S, ∑ T, (F S T + F T S) :=
    Finset.sum_pos' (fun S _ => Finset.sum_nonneg fun T _ => h3 S T)
      ⟨{v}, mem_univ _, Finset.sum_pos' (fun T _ => h3 _ T) ⟨∅, mem_univ _, h4⟩⟩
  linarith

open Filter Topology in
/-- `λ^j / λ^α` tends to `1` if `j = α` and to `0` if `j < α`. -/
lemma tend_pow {j a : ℕ} (h : j ≤ a) :
    Tendsto (fun l : ℝ => l ^ j / l ^ a) atTop (𝓝 (if j = a then 1 else 0)) := by
  rcases h.eq_or_lt with rfl | h
  · rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    rw [div_self (pow_pos hl _).ne']
  · rw [ite_eq_right h.ne]
    exact tendsto_pow_div_pow_atTop_zero h

open Filter Topology in
lemma tend_top (G : SimpleGraph V) : Tendsto (meanS G) atTop (𝓝 (alpha G)) := by
  set a := alpha G with ha
  set c : ℝ := ∑ T : Finset V, if IsInd G T then (if T.card = a then (1 : ℝ) else 0) else 0 with hcdef
  have hZ : Tendsto (fun l => Z G l / l ^ a) atTop (𝓝 c) := by
    simp only [Z, Finset.sum_div]
    refine tendsto_finsetSum _ fun T _ => ?_
    by_cases hT : IsInd G T
    · simp only [hT, ite_true]; exact tend_pow (card_le_alpha hT)
    · simp only [hT, ite_false, zero_div]; exact tendsto_const_nhds
  have hN : Tendsto (fun l => Nu G l / l ^ a) atTop (𝓝 (a * c)) := by
    rw [hcdef, Finset.mul_sum]
    simp only [Nu, Finset.sum_div]
    refine tendsto_finsetSum _ fun T _ => ?_
    by_cases hT : IsInd G T
    · simp only [hT, ite_true]
      have h := (tend_pow (card_le_alpha hT)).mul_const (T.card : ℝ)
      have e : (a : ℝ) * (if T.card = a then 1 else 0) = (if T.card = a then 1 else 0) * (T.card : ℝ) := by
        split_ifs with h'
        · rw [h']; ring
        · ring
      rw [e]
      exact h.congr fun l => by ring
    · simp only [hT, ite_false, zero_div, mul_zero]; exact tendsto_const_nhds
  have hc : 0 < c := by
    obtain ⟨T, hT, hTa⟩ := exists_alpha G
    refine Finset.sum_pos' (fun T _ => by split_ifs <;> norm_num) ⟨T, mem_univ _, ?_⟩
    rw [ite_eq_left hT, ite_eq_left hTa]; norm_num
  have h := hN.div hZ hc.ne'
  rw [mul_div_cancel_right₀ _ hc.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  rw [meanS_div]
  exact div_div_div_cancel_right₀ (pow_pos hl a).ne' _ _

end Tower

theorem s2_2a (G : SimpleGraph V) (hn : 0 < Fintype.card V) :
    ContinuousOn (meanS G) (Set.Ioi 0) ∧ StrictMonoOn (meanS G) (Set.Ioi 0) ∧
      Filter.Tendsto (meanS G) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (meanS G) Filter.atTop (nhds (alpha G)) := by
  have hf : meanS G = fun l => Nu G l / Z G l := funext (meanS_div G)
  refine ⟨?_, ?_, ?_, tend_top G⟩
  · rw [hf]
    exact (cont_Nu G).continuousOn.div (cont_Z G).continuousOn fun l hl => (Z_pos G hl).ne'
  · intro y hy x hx hxy
    obtain ⟨v⟩ := Fintype.card_pos_iff.1 hn
    rw [meanS_div, meanS_div, div_lt_div_iff₀ (Z_pos G hy) (Z_pos G hx)]
    linarith [mono_aux G v hy hxy]
  · have h : ContinuousAt (meanS G) 0 := by
      rw [hf]
      exact (cont_Nu G).continuousAt.div (cont_Z G).continuousAt (by rw [Z_zero]; exact one_ne_zero)
    have h0 : meanS G 0 = 0 := by rw [meanS_div, Nu_zero, zero_div]
    have := h.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds

theorem s2_2a' (G : SimpleGraph V) (k : ℕ) (hk : 0 < k) (h : k < alpha G) :
    ∃! l : ℝ, 0 < l ∧ meanS G l = k := by
  have hn : 0 < Fintype.card V := by
    obtain ⟨T, _, hT⟩ := exists_alpha G
    have := card_le_univ T
    omega
  obtain ⟨hc, hm, h0, h1⟩ := s2_2a G hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hka : (k : ℝ) < alpha G := by exact_mod_cast h
  obtain ⟨x, hx, hx0⟩ := ((h0.eventually_lt_const hk0).and self_mem_nhdsWithin).exists
  obtain ⟨y, hy, hxy⟩ := ((h1.eventually_const_lt hka).and (Filter.eventually_ge_atTop x)).exists
  have hx0' : (0 : ℝ) < x := hx0
  obtain ⟨l, hl, hlk⟩ := intermediate_value_Icc hxy
    (hc.mono fun z hz => hx0'.trans_le hz.1) ⟨hx.le, hy.le⟩
  have hl0 : 0 < l := hx0'.trans_le hl.1
  exact ⟨l, ⟨hl0, hlk⟩, fun l' hl' => hm.injOn hl'.1 hl0 (hl'.2.trans hlk.symm)⟩

end FPL.Coins
