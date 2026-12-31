import FPL.Disp.Forms
import FPL.HardCore.Core.Excess
import FPL.HardCore.Core.Rooting
import FPL.Coins.Graph
import FPL.HardCore.Telescope

/-!
# 5.L: the displacement theorem with labels

`FPL.Disp.var_le`, with one price for each kind of edge, is the only displacement theorem of the project: 5.1
(`FPL/Disp/Potential.lean`), 5.M in rank one (`FPL/Disp/Joint/Core.lean`) and 5.M with two labels
(`FPL/Disp/Mixed/Core.lean`) are choices of prices.

For each kind of edge there is a price `L k x Y w`, what a parent with marginal `x` may count on from a group of its
children of one label with `∑ η = Y` and `∑ r ζ = w`; a single child hands over `L k x η (r ζ)`.  The only thing asked
of a price is that it is subadditive in the group `(Y, w)`.

The proof uses 3.3, 3.4 (a heaviest set of a forest holds the leaves), 3.5, 3.6 and the definitions.  Steps: (1) the
variance identity; (2) `group_ch`, the children of one label are put into one group; (3) `vertex`, one inequality at
each vertex; (4) `dual_sum`, the sum over the vertices by telescoping.

S is claimed, not established.
-/

open Finset
open scoped Classical

noncomputable section

/-! ## One vertex and its children -/

namespace FPL.Disp

open FPL.HardCore FPL.HardCore.Core

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rooting G) {l : ℝ}

/-- The sum of the `η` of the children of `v`. -/
noncomputable def childEta (l : ℝ) (v : V) : ℝ := ∑ i ∈ R.ch v, R.eta l i

/-- `ρ_v = λ e^{-Y}`. -/
lemma rhoY_childEta (hl : 0 < l) (v : V) : rhoY l (childEta R l v) = R.rho l v := by
  rw [rhoY, rho_eq, childEta, ← sum_neg_distrib, Real.exp_sum]
  exact congrArg (l * ·) (prod_congr rfl fun i _ => (one_sub_r_eq_exp R hl i).symm)

lemma rY_childEta (hl : 0 < l) (v : V) : rY l (childEta R l v) = R.r l v := by
  rw [rY, rhoY_childEta R hl]; rfl

lemma etaY_childEta (hl : 0 < l) (v : V) : etaY l (childEta R l v) = R.eta l v := by
  rw [etaY, rhoY_childEta R hl]; rfl

lemma pY_childEta (hl : 0 < l) (v : V) : pY l (R.pi l v) (childEta R l v) = pv G l v := by
  rw [pY, rY_childEta R hl, pv_eq R hl v]

/-- The probability of the parent is at most `λ(1-r)/(1+λ(1-r))`. -/
lemma pi_le_xmax (hl : 0 < l) (v : V) : R.pi l v ≤ xmax l (childEta R l v) := by
  have h2 : 0 < l * (1 - R.r l v) := mul_pos hl (one_sub_r_pos R hl v)
  rw [xmax, rY_childEta R hl]
  cases hp : R.par v with
  | none =>
    have : R.pi l v = 0 := by unfold Rooting.pi; rw [hp]
    rw [this]
    exact div_nonneg h2.le (by linarith)
  | some u =>
    have hvu : v ∈ R.ch u := (mem_ch R).2 hp
    have hρ : R.rho l u ≤ l * (1 - R.r l v) := by
      rw [rho_eq, ← mul_prod_erase _ _ hvu]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (one_sub_r_pos R hl v).le
        (prod_le_one₀ (fun c _ => (one_sub_r_pos R hl c).le) fun c _ => ?_)) hl.le
      linarith [r_pos R hl c]
    have h0 := rho_pos R hl u
    rw [pi_of_ch R l hvu]
    refine (pv_le_r R hl u).trans ?_
    rw [Rooting.r, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

/-- The marginal of a vertex lies in `(0, q]`. -/
lemma pY_range {l x Y : ℝ} (hl : 0 < l) (hY : 0 ≤ Y) (hx : 0 ≤ x) (hx' : x ≤ xmax l Y) :
    0 < pY l x Y ∧ pY l x Y ≤ qq l := by
  have hr : 0 < rhoY l Y := mul_pos hl (Real.exp_pos _)
  have hrl : rhoY l Y ≤ l := mul_le_of_le_one_right hl.le (Real.exp_le_one_iff.2 (by linarith))
  have r0 : 0 < rY l Y := div_pos hr (by linarith)
  have r1 : rY l Y ≤ qq l := by
    unfold rY qq
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have r2 : rY l Y < 1 := by unfold rY; rw [div_lt_one (by linarith)]; linarith
  have xm1 : xmax l Y < 1 := by
    unfold xmax
    have : 0 ≤ l * (1 - rY l Y) := mul_nonneg hl.le (by linarith)
    rw [div_lt_one (by linarith)]; linarith
  have x1 : x < 1 := lt_of_le_of_lt hx' xm1
  unfold pY
  refine ⟨mul_pos (by linarith) r0, ?_⟩
  calc (1 - x) * rY l Y ≤ 1 * rY l Y := mul_le_mul_of_nonneg_right (by linarith) r0.le
    _ = rY l Y := one_mul _
    _ ≤ qq l := r1

end FPL.Disp

namespace FPL.Disp

open FPL FPL.HardCore FPL.HardCore.Core
open FPL.Disp (childEta rhoY_childEta rY_childEta etaY_childEta pY_childEta pi_le_xmax)

/-- The data: a form `B`, a number `K`, two weights, and a price `L k x Y w` for each kind of edge. -/
structure Prices where
  B : Matrix (Fin 2) (Fin 2) ℝ
  K : ℝ
  L : Kind → ℝ → ℝ → (Fin 2 → ℝ) → ℝ
  θA : ℝ → ℝ
  θN : ℝ → ℝ

namespace Prices
variable (D : Prices) (l : ℝ)

/-- What a vertex outside `A` has at its disposal, if its parent is outside `A`. -/
def lhs2 (x YA YN : ℝ) (wA wN : Fin 2 → ℝ) : ℝ :=
  D.θN (pY l x (YA + YN)) * pY l x (YA + YN)
    - pY l x (YA + YN) * (1 - rY l (YA + YN)) * qf D.B (eL 2 false - wA - wN)
    + D.L .NA (pY l x (YA + YN)) YA wA + D.L .NN (pY l x (YA + YN)) YN wN

/-- The conditions at the activity `l`. -/
structure OK : Prop where
  θN_nonneg : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ D.θN y
  L_zero : ∀ k y, D.L k y 0 0 = 0
  /-- the price is subadditive -/
  sub : ∀ k y, 0 ≤ y → y ≤ qq l → ∀ (Y Y' : ℝ) (w w' : Fin 2 → ℝ), 0 < Y → 0 < Y' →
    D.L k y (Y + Y') (w + w') ≤ D.L k y Y w + D.L k y Y' w'
  v0 : (1 - qq l) * qf D.B (eL 2 true) ≤ D.K
  v1 : ∀ Y, 0 ≤ Y → ∀ (x : ℝ) (w : Fin 2 → ℝ), (Y = 0 → w = 0) → 0 ≤ x → x ≤ xmax l Y →
    D.L .NA x (etaY l Y) (rY l Y • (eL 2 true - w)) ≤
      (if 0 < Y then min (D.θA (pY l x Y)) (D.K - D.θN x) else D.K - D.θN x) * pY l x Y
        - pY l x Y * (1 - rY l Y) * qf D.B (eL 2 true - w) + D.L .AN (pY l x Y) Y w
  v2 : ∀ YA YN, 0 ≤ YA → 0 ≤ YN → ∀ (x : ℝ) (wA wN : Fin 2 → ℝ), (YA = 0 → wA = 0) → (YN = 0 → wN = 0) →
    0 ≤ x → x ≤ xmax l (YA + YN) → 0 < YA →
    D.L .NN x (etaY l (YA + YN)) (rY l (YA + YN) • (eL 2 false - wA - wN)) ≤ D.lhs2 l x YA YN wA wN ∧
    (x = 0 → 0 ≤ D.lhs2 l x YA YN wA wN)
  v3 : ∀ YA YN, 0 ≤ YA → 0 ≤ YN → 0 < YA + YN → ∀ (x : ℝ) (wA wN : Fin 2 → ℝ), (YA = 0 → wA = 0) →
    (YN = 0 → wN = 0) → 0 ≤ x → x ≤ xmax l (YA + YN) → ∀ g : ℝ,
    (g = 0 ∨ g = pY l x (YA + YN)) →
    D.L .AN x (etaY l (YA + YN)) (rY l (YA + YN) • (eL 2 false - wA - wN)) ≤
      (D.K - D.θA x) * (pY l x (YA + YN) - g) + D.θN (pY l x (YA + YN)) * g
        - pY l x (YA + YN) * (1 - rY l (YA + YN)) * qf D.B (eL 2 false - wA - wN)
        + D.L .NA (pY l x (YA + YN)) YA wA + D.L .NN (pY l x (YA + YN)) YN wN

end Prices

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-! ## The coefficients `ζ_v` and the choice of roots -/

/-- `ζ_v`: the coefficients of `|S|` (first entry) and of `N_A` (second) in the variance identity. -/
def zv (R : Rooting G) (l : ℝ) (A : Finset V) (v : V) : Fin 2 → ℝ :=
  fun i => R.dcoef l (fun x => eL 2 (decide (x ∈ A)) i) v

/-- `ζ_v = e_{L_v} - ∑ r_i ζ_i`. -/
lemma zv_eq (R : Rooting G) (l : ℝ) (A : Finset V) (v : V) :
    zv R l A v = eL 2 (decide (v ∈ A)) - ∑ i ∈ R.ch v, R.r l i • zv R l A i := by
  funext j
  simp only [zv, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact dcoef_eq R l _ v

lemma eta_sum_zero (R : Rooting G) {l : ℝ} (hl : 0 < l) (C : Finset V) (h : ∑ i ∈ C, R.eta l i = 0) : C = ∅ := by
  by_contra hne
  have := Finset.sum_pos (fun i (_ : i ∈ C) => eta_pos R hl i) (Finset.nonempty_iff_ne_empty.2 hne)
  linarith

/-- Roots outside `A` wherever the component is not inside `A`.  Then a root in `A` has no child, and a vertex outside
`A` whose parent is in `A` has one (3.4: the leaves of a large component are in `A`). -/
lemma exists_root (G : SimpleGraph V) (hG : G.IsAcyclic) {l : ℝ} (hl : 0 < l) (A : Finset V)
    (hA : Heaviest G l A) :
    ∃ R : Rooting G, (∀ v ∈ A, R.par v = none → R.ch v = ∅) ∧
      ∀ v ∉ A, ∀ u ∈ A, R.par v = some u → R.ch v ≠ ∅ := by
  have h1 : ∀ c : G.ConnectedComponent, ∃ o, G.connectedComponentMk o = c ∧
      ((∃ v, G.connectedComponentMk v = c ∧ v ∉ A) → o ∉ A) := by
    intro c
    by_cases h : ∃ v, G.connectedComponentMk v = c ∧ v ∉ A
    · obtain ⟨v, hv, hvA⟩ := h
      exact ⟨v, hv, fun _ => hvA⟩
    · obtain ⟨v, hv⟩ := c.exists_rep
      exact ⟨v, hv, fun h' => absurd h' h⟩
  choose o ho hoA using h1
  obtain ⟨R, hR⟩ := exists_rooting G hG o ho
  refine ⟨R, fun v hv hp => ?_, fun v hv u hu hp hch => ?_⟩
  · by_contra hne
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hadj : G.Adj c v := (R.adj_iff c v).2 (Or.inl ((mem_ch R).1 hc))
    have hcA : c ∉ A := fun hcA => hA.1 c hcA v hv hadj
    have h2 : v = o (G.connectedComponentMk v) := (hR v).1 hp
    exact hoA (G.connectedComponentMk v) ⟨c, SimpleGraph.ConnectedComponent.sound hadj.reachable, hcA⟩ (h2 ▸ hv)
  · have hL := FPL.Coins.s5_2 G hG hl A hA
    have hadj : G.Adj v u := (R.adj_iff v u).2 (Or.inl hp)
    have hdeg : deg G v = 1 := by
      rw [deg, card_eq_one]
      refine ⟨u, ?_⟩
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        rcases (R.adj_iff v x).1 h with h | h
        · rw [hp, Option.some.injEq] at h; exact h.symm
        · have : x ∈ R.ch v := (mem_ch R).2 h
          rw [hch] at this; exact absurd this (Finset.notMem_empty x)
      · rintro rfl; exact hadj
    set w := o (G.connectedComponentMk v) with hw
    have hwA : w ∉ A := hoA _ ⟨v, rfl, hv⟩
    have hwv : G.Reachable v w := (SimpleGraph.ConnectedComponent.exact (ho (G.connectedComponentMk v))).symm
    have hne : v ≠ w := fun h => by
      have := (hR v).2 h
      rw [Rooting.isRoot, hp] at this; simp at this
    refine hv (hL.leaf v ?_ hdeg)
    have h3 : ({v, u, w} : Finset V) ⊆ univ.filter fun y => G.Reachable v y := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases hy with rfl | rfl | rfl
      exacts [SimpleGraph.Reachable.refl _, hadj.reachable, hwv]
    have h4 := card_le_card h3
    rwa [card_eq_three.2 ⟨v, u, w, hadj.ne, hne, fun h => hwA (h ▸ hu), rfl⟩] at h4

/-- The kind of the edge from `u` to its child `v`. -/
noncomputable def kd (A : Finset V) (u v : V) : Kind := if u ∈ A then .AN else if v ∈ A then .NA else .NN

/-- `ϑ_{L_u}`. -/
noncomputable def th (D : Prices) (A : Finset V) (u : V) (y : ℝ) : ℝ := if u ∈ A then D.θA y else D.θN y

/-- The part of the potential that `v` gets from its parent `x`. -/
noncomputable def pot (R : Rooting G) (D : Prices) (l : ℝ) (A : Finset V) (x v : V) : ℝ :=
  th D A x (pv G l x) * R.excess (pv G l) v + D.L (kd A x v) (pv G l x) (R.eta l v) (R.r l v • zv R l A v)

/-- Step 2 (grouping): subadditivity, applied child by child. -/
lemma group_ch (R : Rooting G) (D : Prices) {l : ℝ} (hl : 0 < l) (hD : D.OK l) (A : Finset V) (v : V)
    (k : Kind) (C : Finset V) (hk : ∀ i ∈ C, kd A v i = k) :
    D.L k (pv G l v) (∑ i ∈ C, R.eta l i) (∑ i ∈ C, R.r l i • zv R l A i) ≤
      ∑ i ∈ C, D.L (kd A v i) (pv G l v) (R.eta l i) (R.r l i • zv R l A i) := by
  have hq : pv G l v ≤ qq l := (pv_le_r R hl v).trans (r_le_qq R hl v)
  induction C using Finset.induction_on with
  | empty => simp [hD.L_zero]
  | insert a C ha ih =>
    have ih' := ih fun i hi => hk i (mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, hk a (mem_insert_self _ _)]
    rcases C.eq_empty_or_nonempty with rfl | hC
    · simp
    · have := hD.sub k _ (pv_pos G hl v).le hq _ _ (R.r l a • zv R l A a) (∑ i ∈ C, R.r l i • zv R l A i)
        (eta_pos R hl a) (Finset.sum_pos (fun i _ => eta_pos R hl i) hC)
      linarith

/-- Step 3: the inequality at one vertex ((E5.11) of the text). -/
lemma vertex (R : Rooting G) (D : Prices) {l : ℝ} (hl : 0 < l) (hD : D.OK l) (A : Finset V)
    (hA : Heaviest G l A) (hroot : ∀ v ∈ A, R.par v = none → R.ch v = ∅)
    (hleaf : ∀ v ∉ A, ∀ u ∈ A, R.par v = some u → R.ch v ≠ ∅) (v : V) :
    0 ≤ D.K * R.excess (pv G l) v - (R.par v).elim 0 (fun x => pot R D l A x v)
      - pv G l v * (1 - R.r l v) * qf D.B (zv R l A v) + ∑ i ∈ R.ch v, pot R D l A v i := by
  obtain ⟨-, exA, exN⟩ := heaviest_eq_sum_excess R hA
  set h := R.excess (pv G l) with hh
  set p := pv G l v with hp
  set Gv := ∑ i ∈ R.ch v, h i with hGv
  have hp0 : 0 < p := pv_pos G hl v
  have hpq : p ≤ qq l := (pv_le_r R hl v).trans (r_le_qq R hl v)
  have hh0 : 0 ≤ h v := excess_nonneg R _ v
  have hG0 : 0 ≤ Gv := Finset.sum_nonneg fun i _ => excess_nonneg R _ i
  have hpot : ∑ i ∈ R.ch v, pot R D l A v i =
      th D A v p * Gv + ∑ i ∈ R.ch v, D.L (kd A v i) p (R.eta l i) (R.r l i • zv R l A i) := by
    rw [hGv, Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
  rw [hpot]
  have hYn : 0 ≤ childEta R l v := Finset.sum_nonneg fun i _ => (eta_pos R hl i).le
  by_cases hvA : v ∈ A
  · -- `v ∈ A`
    obtain ⟨a1, a2⟩ := exA v hvA
    have hz : zv R l A v = eL 2 true - ∑ i ∈ R.ch v, R.r l i • zv R l A i := by
      rw [zv_eq]; simp [hvA]
    have hth : th D A v p = D.θA p := by simp [th, hvA]
    rw [hth]
    cases hpar : R.par v with
    | none =>
      have hch := hroot v hvA hpar
      have hv0 := hD.v0
      have hr : R.r l v = qq l := by
        rw [Rooting.r, rho_eq, hch, Finset.prod_empty, mul_one]; rfl
      have hGe : Gv = 0 := by rw [hGv, hch, Finset.sum_empty]
      rw [hz, hch, Finset.sum_empty, Finset.sum_empty, sub_zero, hr, hGe, a2]
      rw [← hGv, hGe]
      have := mul_le_mul_of_nonneg_left hv0 hp0.le
      simp only [Option.elim]
      nlinarith [this]
    | some u =>
      have huA : u ∉ A := fun hu => hA.1 v hvA u hu ((R.adj_iff v u).2 (Or.inl hpar))
      have hpi : R.pi l v = pv G l u := pi_of_ch R l ((mem_ch R).2 hpar)
      have hk : ∀ i ∈ R.ch v, kd A v i = .AN := fun i _ => by simp [kd, hvA]
      have g1 := group_ch R D hl hD A v .AN (R.ch v) hk
      have v1 := hD.v1 (childEta R l v) hYn (R.pi l v) (∑ i ∈ R.ch v, R.r l i • zv R l A i)
        (fun h0 => by rw [eta_sum_zero R hl _ h0, Finset.sum_empty]) (pi_nonneg R hl v) (pi_le_xmax R hl v)
      rw [← hz, etaY_childEta R hl, pY_childEta R hl, rY_childEta R hl, hpi, ← hp] at v1
      have hk' : kd A u v = .NA := by simp [kd, huA, hvA]
      have hth' : th D A u (pv G l u) = D.θN (pv G l u) := by simp [th, huA]
      simp only [Option.elim, pot, hk', hth']
      have key : (if 0 < childEta R l v then min (D.θA p) (D.K - D.θN (pv G l u)) else D.K - D.θN (pv G l u)) * p ≤
          D.K * h v - D.θN (pv G l u) * h v + D.θA p * Gv := by
        split_ifs with h0
        · have m1 := min_le_left (D.θA p) (D.K - D.θN (pv G l u))
          have m2 := min_le_right (D.θA p) (D.K - D.θN (pv G l u))
          have m3 := mul_le_mul_of_nonneg_right m1 hG0
          have m4 := mul_le_mul_of_nonneg_right m2 hh0
          have : p = Gv + h v := by linarith
          have e : min (D.θA p) (D.K - D.θN (pv G l u)) * p =
            min (D.θA p) (D.K - D.θN (pv G l u)) * Gv + min (D.θA p) (D.K - D.θN (pv G l u)) * h v := by
            rw [← mul_add, ← this]
          linarith
        · have hch : R.ch v = ∅ := eta_sum_zero R hl _ (le_antisymm (not_lt.1 h0) hYn)
          have hGe : Gv = 0 := by rw [hGv, hch, Finset.sum_empty]
          have : h v = p := by linarith
          rw [hGe, this]; linarith
      change D.L .AN p (childEta R l v) _ ≤ _ at g1
      change _ ≤ _ * p - p * (1 - R.r l v) * qf D.B (zv R l A v) + D.L .AN p (childEta R l v) _ at v1
      linarith
  · -- `v ∉ A`
    set CA := (R.ch v).filter (· ∈ A) with hCA
    set CN := (R.ch v).filter (¬ · ∈ A) with hCN
    set YA := ∑ i ∈ CA, R.eta l i with hYA
    set YN := ∑ i ∈ CN, R.eta l i with hYN
    set wA := ∑ i ∈ CA, R.r l i • zv R l A i with hwA
    set wN := ∑ i ∈ CN, R.r l i • zv R l A i with hwN
    have hYs : childEta R l v = YA + YN := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hYA0 : 0 ≤ YA := Finset.sum_nonneg fun i _ => (eta_pos R hl i).le
    have hYN0 : 0 ≤ YN := Finset.sum_nonneg fun i _ => (eta_pos R hl i).le
    have hz : zv R l A v = eL 2 false - wA - wN := by
      rw [zv_eq, sub_sub, hwA, hwN, Finset.sum_filter_add_sum_filter_not]; simp [hvA]
    have hth : th D A v p = D.θN p := by simp [th, hvA]
    have gA := group_ch R D hl hD A v .NA CA fun i hi => by simp [kd, hvA, (mem_filter.1 hi).2]
    have gN := group_ch R D hl hD A v .NN CN fun i hi => by simp [kd, hvA, (mem_filter.1 hi).2]
    have gs : ∑ i ∈ R.ch v, D.L (kd A v i) p (R.eta l i) (R.r l i • zv R l A i) =
        ∑ i ∈ CA, D.L (kd A v i) p (R.eta l i) (R.r l i • zv R l A i) +
          ∑ i ∈ CN, D.L (kd A v i) p (R.eta l i) (R.r l i • zv R l A i) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hth, gs]
    have hwA0 : YA = 0 → wA = 0 := fun h0 => by rw [hwA, eta_sum_zero R hl _ h0, Finset.sum_empty]
    have hwN0 : YN = 0 → wN = 0 := fun h0 => by rw [hwN, eta_sum_zero R hl _ h0, Finset.sum_empty]
    have hx := pi_le_xmax R hl v
    have ep := pY_childEta R hl v
    have er := rY_childEta R hl v
    have ee := etaY_childEta R hl v
    rw [hYs] at hx ep er ee
    have hθ : 0 ≤ D.θN p := hD.θN_nonneg p hp0.le hpq
    by_cases hu : ∃ u ∈ A, R.par v = some u
    · -- the parent is in `A`: (V3)
      obtain ⟨u, huA, hpar⟩ := hu
      have hpi : R.pi l v = pv G l u := pi_of_ch R l ((mem_ch R).2 hpar)
      have hYp : 0 < YA + YN := by
        rw [← hYs]
        exact lt_of_le_of_ne hYn fun h0 => hleaf v hvA u huA hpar (eta_sum_zero R hl _ h0.symm)
      have v3 := hD.v3 YA YN hYA0 hYN0 hYp (R.pi l v) wA wN hwA0 hwN0 (pi_nonneg R hl v) hx
      rw [ep, er, ee, ← hz, hpi, ← hp] at v3
      have hk' : kd A u v = .AN := by simp [kd, huA]
      have hth' : th D A u (pv G l u) = D.θA (pv G l u) := by simp [th, huA]
      rw [hpar]
      simp only [Option.elim, pot, hk', hth']
      set a := D.K - D.θA (pv G l u) with ha
      suffices hs : ∃ t, (t = 0 ∨ t = p) ∧ a * (p - t) + D.θN p * t ≤ a * h v + D.θN p * Gv by
        obtain ⟨t, ht, hs⟩ := hs
        have := v3 t ht
        have e : a * h v = D.K * h v - D.θA (pv G l u) * h v := by rw [ha]; ring
        linarith
      rcases le_or_gt Gv p with h1 | h1
      · have h2 : h v = p - Gv := by
          have := excess_eq R (pv G l) v
          rw [← hh, ← hp, ← hGv, max_eq_right (by linarith)] at this; exact this
        rw [h2]
        rcases le_total (D.θN p) a with h4 | h4
        · exact ⟨p, Or.inr rfl, by nlinarith⟩
        · exact ⟨0, Or.inl rfl, by nlinarith⟩
      · have h2 : h v = 0 := by
          have := excess_eq R (pv G l) v
          rw [← hh, ← hp, ← hGv, max_eq_left (by linarith)] at this; exact this
        refine ⟨p, Or.inr rfl, ?_⟩
        rw [h2]
        nlinarith [mul_le_mul_of_nonneg_left h1.le hθ]
    · -- a root, or the parent is not in `A`: (V2)
      obtain ⟨b1, b2⟩ := exN v hvA fun u hu' huA => hu ⟨u, huA, hu'⟩
      -- a child outside `A` has excess `0`, so `v` has a child in `A`
      have hYA1 : 0 < YA := by
        refine lt_of_le_of_ne hYA0 fun h0 => ?_
        have hCA0 : CA = ∅ := eta_sum_zero R hl _ h0.symm
        have : Gv = 0 := Finset.sum_eq_zero fun i hi => by
          have hiA : i ∉ A := fun hiA => by
            have : i ∈ CA := mem_filter.2 ⟨hi, hiA⟩
            rw [hCA0] at this; exact absurd this (Finset.notMem_empty i)
          exact (exN i hiA fun u hu' => by rw [(mem_ch R).1 hi, Option.some.injEq] at hu'; exact hu' ▸ hvA).2
        linarith
      have v2 := hD.v2 YA YN hYA0 hYN0 (R.pi l v) wA wN hwA0 hwN0 (pi_nonneg R hl v) hx hYA1
      rw [Prices.lhs2, ep, er, ee, ← hz, ← hp] at v2
      have h5 : D.θN p * p ≤ D.θN p * Gv := mul_le_mul_of_nonneg_left b1 hθ
      rw [b2]
      cases hpar : R.par v with
      | none =>
        have := v2.2 (by unfold Rooting.pi; rw [hpar])
        simp only [Option.elim]
        linarith
      | some u =>
        have huA : u ∉ A := fun huA => hu ⟨u, huA, hpar⟩
        have hpi : R.pi l v = pv G l u := pi_of_ch R l ((mem_ch R).2 hpar)
        have := v2.1
        rw [hpi] at this
        have hk' : kd A u v = .NN := by simp [kd, huA, hvA]
        simp only [Option.elim, pot, hk']
        have : R.excess (pv G l) v = 0 := b2
        rw [this]
        linarith

/-- Step 4: the sum over the vertices, `∑ p_v (1-r_v) B(ζ_v) ≤ K W`.  The potential of the edge from `v` to its parent
telescopes (3.6). -/
lemma dual_sum (R : Rooting G) (D : Prices) {l : ℝ} (hl : 0 < l) (hD : D.OK l) (A : Finset V)
    (hA : Heaviest G l A) (hroot : ∀ v ∈ A, R.par v = none → R.ch v = ∅)
    (hleaf : ∀ v ∉ A, ∀ u ∈ A, R.par v = some u → R.ch v ≠ ∅) :
    ∑ v, pv G l v * (1 - R.r l v) * qf D.B (zv R l A v) ≤ D.K * wt G l A := by
  have h1 := FPL.telescope R.par (fun v => D.K * R.excess (pv G l) v - pv G l v * (1 - R.r l v) * qf D.B (zv R l A v))
    (fun v => (R.par v).elim 0 (fun x => pot R D l A x v)) (fun v hv => by simp only [hv, Option.elim]; exact le_rfl)
    (fun v => by
      have e : ∑ i ∈ Telescope.ch R.par v, (R.par i).elim 0 (fun x => pot R D l A x i) =
          ∑ i ∈ R.ch v, pot R D l A v i :=
        sum_congr rfl fun i hi => by rw [(mem_ch R).1 hi]; rfl
      rw [e]
      linarith [vertex R D hl hD A hA hroot hleaf v])
  rw [sum_sub_distrib, ← mul_sum, ← (heaviest_eq_sum_excess R hA).1] at h1
  linarith

/-- **[5.L] Displacement theorem with labels.**  If the prices `D` satisfy (sub) and (V0) to (V3) at the activity `l`
(`D.OK l`), then `β₁ Var|S| + β₂ Cov(N_A,|S|) + β₃ Var N_A ≤ K·W` for every forest and every heaviest
`A`, for all `β` whose quadratic form is the one of `D`. -/
theorem var_le (D : Prices) {l : ℝ} (hl : 0 < l) (hD : D.OK l) (β1 β2 β3 : ℝ)
    (hB : ∀ b a : ℝ, qf D.B ![b, a] = β1 * b ^ 2 + β2 * (b * a) + β3 * a ^ 2)
    (G : SimpleGraph V) (hG : G.IsAcyclic) (A : Finset V) (hA : Heaviest G l A) :
    β1 * var (hc G l) szS + β2 * cov (hc G l) (nA A) szS + β3 * var (hc G l) (nA A) ≤ D.K * wt G l A := by
  obtain ⟨R, h1, h2⟩ := exists_root G hG hl A hA
  refine le_trans (le_of_eq ?_) (dual_sum R D hl hD A hA h1 h2)
  have hz : ∀ v, zv R l A v =
      ![R.dcoef l (fun _ => 1) v, R.dcoef l (fun x => if x ∈ A then 1 else 0) v] := by
    intro v
    funext i
    fin_cases i <;> simp [zv, eL]
  have eS : (szS : Finset V → ℝ) = fun T => ∑ v ∈ T, (1 : ℝ) := by funext T; simp [szS]
  have eN : nA A = fun T => ∑ v ∈ T, (if v ∈ A then (1 : ℝ) else 0) := by funext T; simp [nA]
  rw [var, var, eS, eN, cov_eq_sum R hl, cov_eq_sum R hl, cov_eq_sum R hl, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hz, hB]; ring

end FPL.Disp

#print axioms FPL.Disp.var_le
