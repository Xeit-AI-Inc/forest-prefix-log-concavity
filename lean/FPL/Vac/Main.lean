import FPL.Vac.Prod
import FPL.Vac.Scal
import FPL.Vac.Roots

/-!
# 5.4: the vacancy theorem

If `θ L ≤ (1 + q e^{-L}) log (1 + t (e^L - 1))` for all `L ≥ 0`, then for every forest and every `A` in class L
`E t^m ≤ exp(-θ g₁ W(A) - (log (1+q) - θ q/(1+q) (2 g₁ - g₀)) N₃)`.  The vertices of `A` with many children are paid
by the count of the children.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Vac.Tree

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- `ρ_u ≤ λ (1 - r_c)` for a child `c` of `u`. -/
lemma rho_le_child (R : Rooting G) {l : ℝ} (hl : 0 < l) {u c : V} (h : c ∈ R.ch u) :
    R.rho l u ≤ l * (1 - R.r l c) := by
  rw [HardCore.Forest.rho_eq, ← Finset.mul_prod_erase _ _ h]
  refine mul_le_mul_of_nonneg_left ?_ hl.le
  refine mul_le_of_le_one_right (HardCore.Forest.one_sub_r_pos R hl c).le (Finset.prod_le_one₀
    (fun x _ => (HardCore.Forest.one_sub_r_pos R hl x).le) fun x _ => by linarith [HardCore.Forest.r_pos R hl x])

/-- The marginal from below (step 2 of R2): `(1 - p_v)(1 + λ + ρ_v) ≤ 1 + λ`. -/
lemma marginal (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) :
    (1 - pv G l v) * (1 + l + R.rho l v) ≤ 1 + l := by
  have hρ := HardCore.Forest.rho_pos R hl v
  have hr : R.r l v * (1 + R.rho l v) = R.rho l v := by unfold Rooting.r; field_simp
  have key : R.rho l v ≤ pv G l v * (1 + l + R.rho l v) := by
    rw [HardCore.Forest.pv_eq R hl v]
    have hrp := HardCore.Forest.r_pos R hl v
    suffices h : 1 + R.rho l v ≤ (1 - R.pi l v) * (1 + l + R.rho l v) by
      calc R.rho l v = R.r l v * (1 + R.rho l v) := hr.symm
        _ ≤ R.r l v * ((1 - R.pi l v) * (1 + l + R.rho l v)) := mul_le_mul_of_nonneg_left h hrp.le
        _ = _ := by ring
    cases hp : R.par v with
    | none =>
      have : R.pi l v = 0 := by unfold Rooting.pi; rw [hp]
      rw [this]; linarith
    | some u =>
      have hu : v ∈ R.ch u := (HardCore.Forest.mem_ch R).2 hp
      rw [HardCore.Forest.pi_of_ch R l hu]
      have h1 := HardCore.Forest.pv_le_r R hl u
      have h2 := rho_le_child R hl hu
      rw [HardCore.Forest.one_sub_r R hl] at h2
      have h3 := HardCore.Forest.rho_pos R hl u
      have h4 : R.r l u ≤ l / (1 + l + R.rho l v) := by
        unfold Rooting.r
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : R.rho l u * (1 + R.rho l v) ≤ l := by
          have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 + R.rho l v)
          refine this.trans (le_of_eq ?_); field_simp
        nlinarith
      have h5 : 1 - l / (1 + l + R.rho l v) ≤ 1 - pv G l u := by linarith
      have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 1 + l + R.rho l v)
      refine le_trans (le_of_eq ?_) h6
      field_simp; ring
  linarith

/-- `ρ_v ≥ λ t^k`, `k` the number of children. -/
lemma rho_ge_pow (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : l * (1 - qq l) ^ R.kk v ≤ R.rho l v := by
  rw [HardCore.Forest.rho_eq, Rooting.kk, ← Finset.prod_const]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by linarith [Coins.Tower.qq_lt_one hl])
    fun c _ => ?_) hl.le
  linarith [(HardCore.rho_r_bounds G R hl c).2.2.2.1]

/-- `Λ_v`. -/
noncomputable def Lam (R : Rooting G) (l : ℝ) (A : Finset V) (v : V) : ℝ :=
  ∑ a ∈ R.ch v, if a ∈ A then R.eta l a else 0

lemma eta_pos (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : 0 < R.eta l v :=
  Real.log_pos (by linarith [HardCore.Forest.rho_pos R hl v])

lemma Lam_nonneg (R : Rooting G) {l : ℝ} (hl : 0 < l) (A : Finset V) (v : V) : 0 ≤ Lam R l A v :=
  Finset.sum_nonneg fun a _ => by split_ifs; exacts [(eta_pos R hl a).le, le_rfl]

/-- `ρ_v = y_v e^{-Λ_v}`. -/
lemma rho_eq_yy (R : Rooting G) {l : ℝ} (hl : 0 < l) (A : Finset V) {v : V} (hv : v ∉ A) :
    R.rho l v = yy R l A v * Real.exp (-Lam R l A v) := by
  rw [yy, ite_eq_right hv, Lam, ← Finset.sum_neg_distrib, Real.exp_sum, mul_assoc, ← Finset.prod_mul_distrib,
    HardCore.Forest.rho_eq]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs
  · rw [one_mul, Real.exp_neg, Rooting.eta, Real.exp_log (by linarith [HardCore.Forest.rho_pos R hl c]), HardCore.Forest.one_sub_r R hl,
      one_div]
  · simp

lemma yy_le (R : Rooting G) {l : ℝ} (hl : 0 < l) (A : Finset V) (v : V) : yy R l A v ≤ l := by
  unfold yy
  split_ifs
  · exact hl.le
  · refine mul_le_of_le_one_right hl.le (Finset.prod_le_one₀ (fun c _ => ?_) fun c _ => ?_) <;> split_ifs
    exacts [zero_le_one, (HardCore.Forest.one_sub_r_pos R hl c).le, le_rfl, by linarith [HardCore.Forest.r_pos R hl c]]

/-- **The vacancy bound with a parameter.** -/
theorem vacancy (hG : G.IsAcyclic) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : ClassL G A) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (H : HH l θ) :
    ex (hc G l) (fun T => (1 - qq l) ^ mA G A T) ≤ Real.exp (-(θ * g1 (qq l) * wt G l A) -
      (Real.log (1 + qq l) - θ * (qq l / (1 + qq l)) * (2 * g1 (qq l) - g0 (qq l))) * N3 G) := by
  obtain ⟨R, hroot, hN1, hN2⟩ := rooting hG hA
  have q0 := Coins.Tower.qq_pos hl
  have q1 := Coins.Tower.qq_lt_one hl
  refine (prod_bound R hl hA.ind).trans (Real.exp_le_exp.2 ?_)
  -- vertices of `A`
  have a1 : ∑ v ∈ A, R.eta l v = ∑ v, Lam R l A v + ∑ v ∈ univ.filter (fun v => R.par v = none), R.eta l v := by
    have h := HardCore.Forest.sum_nonroot R (fun _ v => if v ∈ A then R.eta l v else 0)
    have h' : ∑ x, Lam R l A x = _ := h
    rw [h', Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (Finset.sum_subset (subset_univ A) fun v _ hvA => ?_)
    · refine Finset.sum_congr rfl fun v hv => ?_
      cases hp : R.par v <;> simp [hv]
    · cases hp : R.par v with
      | none => exact absurd (hroot v hp).1 hvA
      | some u => simp [hvA]
  -- vertices outside `A`
  have a2 : ∀ v, θ * ((1 - pv G l v) * Lam R l A v) ≤
      Lam R l A v + (if v ∈ A then 0 else R.eta l v - Real.log (1 + yy R l A v)) := by
    intro v
    split_ifs with hv
    · have : Lam R l A v = 0 := by
        refine Finset.sum_eq_zero fun a ha => ite_eq_right ?_
        exact fun haA => hA.ind a haA v hv ((R.adj_iff a v).2 (Or.inl ((HardCore.Forest.mem_ch R).1 ha)))
      rw [this]; simp
    · have hm := marginal R hl v
      rw [rho_eq_yy R hl A hv] at hm
      have := vertex hl h0 H (yy_nonneg R hl A v) (yy_le R hl A v) (Lam_nonneg R hl A v) hm
      rw [← rho_eq_yy R hl A hv] at this
      unfold Rooting.eta; linarith
  -- the sum of the payments, grouped by the vertices of `A`
  have a3 : ∑ v, (1 - pv G l v) * Lam R l A v =
      ∑ a ∈ A.filter (fun a => R.par a ≠ none), (1 - R.pi l a) * R.eta l a := by
    have h := HardCore.Forest.sum_nonroot R (fun x v => (1 - pv G l x) * if v ∈ A then R.eta l v else 0)
    simp only [← Finset.mul_sum] at h
    have h' : ∑ v, (1 - pv G l v) * Lam R l A v = _ := h
    rw [h']
    have e : A.filter (fun a => R.par a ≠ none) = univ.filter fun a => a ∈ A ∧ R.par a ≠ none := by ext; simp
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold Rooting.pi
    cases hp : R.par v <;> by_cases hv : v ∈ A <;> simp [hv]
  -- every vertex of `A` that is not a root
  set D := qq l / (1 + qq l) * (g0 (qq l) - g1 (qq l)) with hD
  have hD0 : 0 ≤ D := mul_nonneg (by positivity) (sub_pos.2 (S5.g1_lt_g0 q0 q1)).le
  have a4 : ∀ a ∈ A.filter (fun a => R.par a ≠ none),
      D * (1 - R.kk a) + g1 (qq l) * pv G l a ≤ (1 - R.pi l a) * R.eta l a := by
    intro a ha
    obtain ⟨-, hp⟩ := mem_filter.1 ha
    have hc := child hl (R.kk a) (rho_ge_pow R hl a) (P := 1 - R.pi l a) (by linarith [HardCore.Forest.pi_lt_one R hl a])
      (by linarith [HardCore.Forest.pi_nonneg R hl a]) (fun hk => by
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hp
        have hc : a ∈ R.ch u := (HardCore.Forest.mem_ch R).2 hu
        rw [HardCore.Forest.pi_of_ch R l hc]
        have h2 := rho_le_child R hl hc
        have h3 : R.rho l a = l := by
          rw [HardCore.Forest.rho_eq, card_eq_zero.1 hk]; simp
        have h4 : l * (1 - R.r l a) = qq l := by
          rw [HardCore.Forest.one_sub_r R hl, h3]; unfold qq; ring
        rw [h4] at h2
        have h5 := HardCore.Forest.rho_pos R hl u
        calc 1 / (1 + qq l) ≤ 1 / (1 + R.rho l u) := one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = 1 - R.r l u := (HardCore.Forest.one_sub_r R hl u).symm
          _ ≤ _ := by linarith [HardCore.Forest.pv_le_r R hl u])
    rw [← hD] at hc
    have : pv G l a = (1 - R.pi l a) * (R.rho l a / (1 + R.rho l a)) := HardCore.Forest.pv_eq R hl a
    rw [this]; unfold Rooting.eta; linarith
  -- the roots
  set B := Real.log (1 + qq l) - θ * g1 (qq l) * (qq l / (1 + qq l)) with hB
  have hB0 : 0 ≤ B := root0 q0 h1
  have a5 : ∀ v ∈ univ.filter (fun v => R.par v = none), B + θ * g1 (qq l) * pv G l v ≤ R.eta l v := by
    intro v hv
    have hp := (mem_filter.1 hv).2
    have hk := (hroot v hp).2
    have h2 : qq l ≤ R.rho l v := by
      refine le_trans ?_ (rho_ge_pow R hl v)
      have ht : 0 < 1 - qq l := by linarith
      have e : l * (1 - qq l) = qq l := by rw [Coins.Tower.one_sub_qq hl]; unfold qq; ring
      rcases (by omega : R.kk v = 0 ∨ R.kk v = 1) with h | h
      · rw [h, pow_zero, mul_one]; nlinarith
      · rw [h, pow_one, e]
    have h3 := root q0 h0 h1 h2
    have h4 : pv G l v = R.rho l v / (1 + R.rho l v) := by
      rw [HardCore.Forest.pv_eq R hl v]
      have : R.pi l v = 0 := by unfold Rooting.pi; rw [hp]
      rw [this, sub_zero, one_mul]; rfl
    rw [h4]; unfold Rooting.eta; linarith
  -- sums
  have s2 := Finset.sum_le_sum fun v (_ : v ∈ univ) => a2 v
  have s4 := Finset.sum_le_sum a4
  have s5 := Finset.sum_le_sum a5
  rw [← Finset.mul_sum, a3, Finset.sum_add_distrib] at s2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at s4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at s5
  have w1 : wt G l A = ∑ a ∈ A.filter (fun a => R.par a ≠ none), pv G l a +
      ∑ v ∈ univ.filter (fun v => R.par v = none), pv G l v := by
    rw [wt, ← Finset.sum_filter_add_sum_filter_not A (fun a => R.par a ≠ none)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp only [mem_filter, mem_univ, true_and, not_not]
    exact ⟨fun h => h.2, fun h => ⟨(hroot v h).1, h⟩⟩
  have t1 : ∑ v, (Real.log (1 + yy R l A v) - R.eta l v) = -(∑ v ∈ A, R.eta l v) -
      ∑ v, (if v ∈ A then 0 else R.eta l v - Real.log (1 + yy R l A v)) := by
    have : ∑ v ∈ A, R.eta l v = ∑ v, if v ∈ A then R.eta l v else 0 := by simp
    rw [this, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [yy, ite_eq_left h]; simp
    · ring
  rw [t1, a1, w1]
  have n1 := mul_le_mul_of_nonneg_right hN1 hB0
  have n2 := mul_le_mul_of_nonneg_left hN2 (mul_nonneg h0 hD0)
  have n4 := mul_le_mul_of_nonneg_left s4 h0
  have e : Real.log (1 + qq l) - θ * (qq l / (1 + qq l)) * (2 * g1 (qq l) - g0 (qq l)) = B + θ * D := by
    rw [hB, hD]; ring
  rw [e]
  nlinarith

end FPL.Vac.Tree
