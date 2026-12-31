import FPL.Coins.Base

/-!
# 2.1 and 2.2: the rule for means

The first two moments of `N_A` and of the number `m` of free vertices of `A`, by conditioning on `S` outside `A`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Coins

open FPL.Coins.Tower

variable {V : Type} [Fintype V]

namespace Tower

/-- The first two moments of `N_A`, with coefficients that depend on `S \ A`. -/
lemma tower2 (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : IsInd G A)
    (α β γ : Finset V → ℝ) :
    ex (hc G l) (fun T => α (T \ A) + β (T \ A) * nA A T + γ (T \ A) * nA A T ^ 2) =
      ex (hc G l) (fun T => α (T \ A) + β (T \ A) * (qq l * mA G A T) +
        γ (T \ A) * (qq l * (1 - qq l) * mA G A T + (qq l * mA G A T) ^ 2)) := by
  have h := tower G hl hA (fun U j => α U + β U * (j : ℝ) + γ U * (j : ℝ) ^ 2)
  simp only [nA]
  rw [h]
  congr 1
  funext T
  rw [← bin_sum2, ← bin_sum1, Finset.mul_sum, Finset.mul_sum]
  nth_rewrite 2 [← mul_one (α (T \ A))]
  rw [← bin_sum (qq l) (mA G A T), Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype V] in
/-- `|S| = |S \ A| + N_A`. -/
lemma szS_eq (A T : Finset V) : szS T = ((T \ A).card : ℝ) + nA A T := by
  simp only [szS, nA]
  exact_mod_cast (card_sdiff_add_card_inter T A).symm

/-- `|S \ A| + q m`, the mean of `|S|` given `S \ A`. -/
noncomputable def Y (G : SimpleGraph V) (l : ℝ) (A : Finset V) : Finset V → ℝ :=
  fun T => ((T \ A).card : ℝ) + qq l * mA G A T

lemma eA_Y (G : SimpleGraph V) (l : ℝ) (A : Finset V) (k : ℤ) (T : Finset V) :
    eA G l A k T = k - Y G l A T := by
  simp only [eA, dA, Y]; push_cast; ring

section
variable (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : IsInd G A)
include hl hA

lemma m_N : ex (hc G l) (nA A) = qq l * XA G l A := by
  have h := tower2 G hl hA (fun _ => 0) (fun _ => 1) (fun _ => 0)
  simp only [zero_add, one_mul, zero_mul, add_zero] at h
  exact h.trans (ex_mul_left _ _ _)

lemma m_S : ex (hc G l) szS = ex (hc G l) (Y G l A) := by
  have h := tower2 G hl hA (fun U => (U.card : ℝ)) (fun _ => 1) (fun _ => 0)
  simp only [one_mul, zero_mul, add_zero] at h
  rw [show szS = fun T => ((T \ A).card : ℝ) + nA A T from funext (szS_eq A), h]
  rfl

lemma m_NN : ex (hc G l) (fun T => nA A T * nA A T) =
    VA G l A + qq l ^ 2 * ex (hc G l) (fun T => (mA G A T : ℝ) * mA G A T) := by
  have h := tower2 G hl hA (fun _ => 0) (fun _ => 0) (fun _ => 1)
  simp only [zero_add, one_mul, zero_mul, ← sq] at h ⊢
  rw [h, ex_add, ex_mul_left, VA, XA, ← ex_mul_left _ _ (qq l ^ 2)]
  simp only [mul_pow]

lemma m_SS : ex (hc G l) (fun T => szS T * szS T) =
    VA G l A + ex (hc G l) (fun T => Y G l A T * Y G l A T) := by
  have h := tower2 G hl hA (fun U => (U.card : ℝ) ^ 2) (fun U => 2 * (U.card : ℝ)) (fun _ => 1)
  rw [show (fun T => szS T * szS T) = fun T => ((T \ A).card : ℝ) ^ 2 + 2 * ((T \ A).card : ℝ) * nA A T +
    1 * nA A T ^ 2 from funext fun T => by rw [szS_eq A]; ring, h, VA, XA, ← ex_mul_left, ← ex_add]
  congr 1
  funext T
  simp only [Y]; ring

lemma m_NS : ex (hc G l) (fun T => nA A T * szS T) =
    VA G l A + qq l * ex (hc G l) (fun T => (mA G A T : ℝ) * Y G l A T) := by
  have h := tower2 G hl hA (fun _ => 0) (fun U => (U.card : ℝ)) (fun _ => 1)
  rw [show (fun T => nA A T * szS T) = fun T => 0 + ((T \ A).card : ℝ) * nA A T +
    1 * nA A T ^ 2 from funext fun T => by rw [szS_eq A]; ring, h, VA, XA, ← ex_mul_left, ← ex_mul_left,
    ← ex_add]
  congr 1
  funext T
  simp only [Y]; ring

omit hA in
lemma m_e (k : ℤ) : ex (hc G l) (eA G l A k) = k - ex (hc G l) (Y G l A) := by
  rw [show eA G l A k = fun T => (k : ℝ) + (-1) * Y G l A T from
    funext fun T => by rw [eA_Y]; ring, ex_add, ex_const (law G hl), ex_mul_left]
  ring

omit hA in
lemma m_ee (k : ℤ) : ex (hc G l) (fun T => eA G l A k T * eA G l A k T) =
    (k : ℝ) ^ 2 - 2 * k * ex (hc G l) (Y G l A) + ex (hc G l) (fun T => Y G l A T * Y G l A T) := by
  rw [show (fun T => eA G l A k T * eA G l A k T) =
    fun T => ((k : ℝ) ^ 2 + (-2 * k) * Y G l A T) + Y G l A T * Y G l A T from
    funext fun T => by rw [eA_Y]; ring, ex_add, ex_add, ex_const (law G hl), ex_mul_left]
  ring

omit hl hA in
lemma m_me (k : ℤ) : ex (hc G l) (fun T => (mA G A T : ℝ) * eA G l A k T) =
    k * XA G l A - ex (hc G l) (fun T => (mA G A T : ℝ) * Y G l A T) := by
  rw [show (fun T => (mA G A T : ℝ) * eA G l A k T) =
    fun T => (k : ℝ) * (mA G A T : ℝ) + (-1) * ((mA G A T : ℝ) * Y G l A T) from
    funext fun T => by rw [eA_Y]; ring, ex_add, ex_mul_left, ex_mul_left, XA]
  ring

end

/-! ## Weights as means -/

lemma wt_eq (G : SimpleGraph V) (l : ℝ) (A : Finset V) : wt G l A = ex (hc G l) (nA A) := by
  have h : nA A = fun T : Finset V => ∑ v ∈ A, (if v ∈ T then (1 : ℝ) else 0) := by
    funext T
    simp only [nA]
    rw [inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_boole]
  rw [h, ex_sum, wt]
  exact Finset.sum_congr rfl fun v _ => pr_eq_ex _ _

lemma meanS_eq (G : SimpleGraph V) (l : ℝ) : meanS G l = ∑ v, pv G l v := by
  have h := wt_eq G l univ
  rw [wt] at h
  rw [h, meanS]
  congr 1
  funext T
  simp [szS, nA]

lemma pv_pos (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) (v : V) : 0 < pv G l v := by
  refine Finset.sum_pos' (fun T _ => ?_) ⟨{v}, mem_univ _, ?_⟩
  · split_ifs
    exacts [(law G hl).nonneg T, le_rfl]
  · rw [ite_eq_left (mem_singleton_self v)]
    exact hc_pos G hl (ind_singleton G v)

lemma wt_singleton (G : SimpleGraph V) (l : ℝ) (v : V) : wt G l {v} = pv G l v := by
  rw [wt, Finset.sum_singleton]

end Tower

/-! ## 3.1 (b) to (e) -/

theorem s3_1b (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) (A : Finset V) (hA : IsInd G A) :
    wt G l A = qq l * XA G l A := by
  rw [wt_eq, m_N G hl hA]

theorem s3_1c (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) (A : Finset V) (hA : IsInd G A) (k : ℤ) :
    var (hc G l) szS = VA G l A + var (hc G l) (eA G l A k) ∧
    var (hc G l) (nA A) = VA G l A + qq l ^ 2 * var (hc G l) (fun T => (mA G A T : ℝ)) ∧
    cov (hc G l) (nA A) szS =
      VA G l A - qq l * cov (hc G l) (fun T => (mA G A T : ℝ)) (eA G l A k) := by
  have hP := law G hl
  have hX : ex (hc G l) (fun T => (mA G A T : ℝ)) = XA G l A := rfl
  simp only [var, cov_eq hP, m_SS G hl hA, m_S G hl hA, m_ee G hl, m_e G hl, m_NN G hl hA, m_N G hl hA,
    m_NS G hl hA, m_me G, hX]
  refine ⟨by ring, by ring, by ring⟩

theorem s3_1d (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) (A : Finset V) (hA : IsInd G A) (k : ℤ)
    (hk : meanS G l = k) : ex (hc G l) (eA G l A k) = 0 := by
  rw [m_e G hl, ← m_S G hl hA, ← hk, meanS, sub_self]

namespace Tower

/-- `P_n = i_n λ^n / Z`. -/
lemma ex_card (G : SimpleGraph V) (l : ℝ) (n : ℕ) :
    ex (hc G l) (fun T => if T.card = n then 1 else 0) = cnt G n * l ^ n / Z G l := by
  have h : (cnt G n : ℝ) * l ^ n = ∑ T : Finset V, if IsInd G T ∧ T.card = n then l ^ n else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cnt]
  rw [h, Finset.sum_div, ex]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold hc
  by_cases h1 : IsInd G T <;> by_cases h2 : T.card = n <;> simp [h1, h2]

lemma ex_bin (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : IsInd G A) (n : ℕ) :
    ex (hc G l) (fun T => bin (qq l) (mA G A T) (dA A n T)) = cnt G n * l ^ n / Z G l := by
  rw [← ex_card]
  have h := tower G hl hA (fun U j => if (j : ℤ) = n - (U.card : ℤ) then 1 else 0)
  simp only [bin_pick] at h
  simp only [dA]
  rw [← h]
  congr 1
  funext T
  have h1 := card_sdiff_add_card_inter T A
  congr 1
  rw [eq_iff_iff]
  omega

end Tower

/-! ## Positivity, 2.2 (b), (E2.1) -/

theorem s3_pos (G : SimpleGraph V) (hn : 0 < Fintype.card V) {l : ℝ} (hl : 0 < l) (A : Finset V)
    (hA : Heaviest G l A) : 0 < XA G l A ∧ 0 < wt G l A ∧ 0 < VA G l A := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 hn
  have hW : 0 < wt G l A :=
    (wt_singleton G l v ▸ pv_pos G hl v).trans_le (hA.2 {v} (ind_singleton G v))
  have hq := qq_pos hl
  have hX : 0 < XA G l A := by
    rw [s3_1b G hl A hA.1] at hW
    exact (pos_iff_pos_of_mul_pos hW).1 hq
  exact ⟨hX, hW, mul_pos (mul_pos hq (sub_pos.2 (qq_lt_one hl))) hX⟩

theorem s2_2b (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) : meanS G l ≤ qq l * Fintype.card V := by
  have h : ∀ v, pv G l v ≤ qq l := fun v => by
    rw [← wt_singleton, s3_1b G hl {v} (ind_singleton G v)]
    refine mul_le_of_le_one_right (qq_pos hl).le ?_
    have h1 : XA G l {v} ≤ ex (hc G l) (fun _ => 1) := ex_mono (law G hl) fun T => by
      have : mA G {v} T ≤ 1 := (card_filter_le _ _).trans (card_singleton v).le
      exact_mod_cast this
    rwa [ex_const (law G hl)] at h1
  rw [meanS_eq, mul_comm]
  have := Finset.sum_le_card_nsmul univ (fun v => pv G l v) (qq l) fun v _ => h v
  rwa [nsmul_eq_mul, Finset.card_univ] at this

theorem e2_1 (G : SimpleGraph V) (hG : G.IsAcyclic) {l : ℝ} (hl : 0 < l) (A : Finset V)
    (hA : Heaviest G l A) : meanS G l / 2 ≤ wt G l A := by
  have hc := hG.coloringTwo
  have hi : ∀ i : Fin 2, IsInd G (univ.filter fun v => hc v = i) := fun i u hu v hv huv =>
    hc.valid huv ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm)
  have h0 := hA.2 _ (hi 0)
  have h1 := hA.2 _ (hi 1)
  have h2 : meanS G l = wt G l (univ.filter fun v => hc v = 0) + wt G l (univ.filter fun v => hc v = 1) := by
    rw [meanS_eq, ← Finset.sum_fiberwise univ (fun v => hc v), Fin.sum_univ_two]
    rfl
  linarith

end FPL.Coins
