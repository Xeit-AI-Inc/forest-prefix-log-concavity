import FPL.Statement
import FPL.Rank
import FPL.Coins.Moments
import FPL.HardCore.Basic
import FPL.Sparse.Basic
import FPL.Disp.LowActivity
import FPL.Width.Basic
import FPL.Vac.Basic
import FPL.Coin.Uses
import FPL.Coin.Pointwise
import FPL.Coin.Pair
import FPL.Rows.Lemmas
import FPL.Rows.Low.Defs

/-!
# 8: the situation after Cases 1 to 3

After Cases 1 to 3 of the case list (8.2) there is a forest, a rank `k ≥ 6` below the cutoff, the activity `λ_k`, a
heaviest set `A`, a component with at least three vertices and fewer than `n₀(k)` vertices: a `Sit`.  This file holds
what both remaining cases use (`W = qX`, `V = (1-q)W`, `E e = 0`, `W ≥ k/2`, the criterion 2.3, the bound 4.3) and the
three budgets of Case 4 (`λ < 1/4`): 5.2, 5.3, 5.5(a).  Case 4 is `FPL.Sit.case4_40` (`FPL/Case4.lean`); Case 5 is
8.C (`FPL/Case5/Lines.lean`).

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL
section

variable {V : Type} [Fintype V]

/-! ## Elementary facts on `q = λ/(1+λ)` -/

lemma q_pos {l : ℝ} (hl : 0 < l) : 0 < qq l := by unfold qq; positivity

lemma q_lt_one {l : ℝ} (hl : 0 < l) : qq l < 1 := by
  unfold qq; rw [div_lt_one (by linarith)]; linarith

lemma one_sub_q {l : ℝ} (hl : 0 < l) : 1 - qq l = 1 / (1 + l) := by
  unfold qq; field_simp; ring

/-- `q/(1-q) = λ`. -/
lemma q_back {l : ℝ} (hl : 0 < l) : qq l / (1 - qq l) = l := by
  rw [one_sub_q hl]; unfold qq; field_simp

lemma q_lt_fifth {l : ℝ} (hl : 0 < l) (h : l < 1 / 4) : qq l < 1 / 5 := by
  unfold qq; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- `1/(1+2λ) = (1-q)/(1+q)`. -/
lemma inv_two {l : ℝ} (hl : 0 < l) : 1 / (1 + 2 * l) = (1 - qq l) / (1 + qq l) := by
  unfold qq; field_simp; ring

/-- The image of `[i/100,(i+1)/100]` lies in `𝓘_i`. -/
lemma q_mem {l : ℝ} (hl : 0 < l) (i : ℕ) (h1 : (i : ℝ) / 100 ≤ l) (h2 : l ≤ (i + 1) / 100) :
    (qL i : ℝ) ≤ qq l ∧ qq l ≤ qR i := by
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  constructor
  · unfold qL qq; push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · unfold qR qq; push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-! ## The situation after Cases 1 to 3 -/

/-- A forest, a rank `k ≥ 6` below the cutoff, the activity `λ_k`, a heaviest set, a component with at least
three vertices, and fewer than `n₀(k)` vertices: what is left after Cases 1, 2, 3. -/
structure Sit (G : SimpleGraph V) (k : ℕ) (l : ℝ) (A : Finset V) : Prop where
  ac : G.IsAcyclic
  cut : k < cutoff G
  k6 : 6 ≤ k
  l0 : 0 < l
  mean : meanS G l = k
  hv : Heaviest G l A
  n3 : 1 ≤ N3 G
  nlt : Fintype.card V ≤ n0 k - 1

namespace Sit
variable {G : SimpleGraph V} {k : ℕ} {l : ℝ} {A : Finset V}

lemma alph (S : Sit G k l A) : k + 2 ≤ alpha G :=
  (rank_below_cutoff G k (by have := S.k6; omega) S.cut).2.2.1

lemma card_pos (S : Sit G k l A) : 0 < Fintype.card V := by
  by_contra h
  have h0 : Fintype.card V = 0 := by omega
  have : alpha G ≤ 0 := by
    refine Finset.sup_le fun T _ => ?_
    exact (Finset.card_le_univ T).trans h0.le
  have := S.alph
  omega

/-- [3.4] A heaviest set is in class L. -/
lemma cls (S : Sit G k l A) : ClassL G A := HardCore.classL_of_heaviest G S.ac S.l0 A S.hv

lemma X_pos (S : Sit G k l A) : 0 < XA G l A := (Coins.s3_pos G S.card_pos S.l0 A S.hv).1

lemma V_pos (S : Sit G k l A) : 0 < VA G l A := (Coins.s3_pos G S.card_pos S.l0 A S.hv).2.2

/-- [2.2] `W = qX`. -/
lemma W_eq (S : Sit G k l A) : wt G l A = qq l * XA G l A := (variance_split G S.l0 A S.hv.1 0).1

/-- [3.4] `W ≥ k/2`. -/
lemma W_ge (S : Sit G k l A) : (k : ℝ) / 2 ≤ wt G l A := by
  have := HardCore.half_mean_le_heaviest G S.ac S.l0 A S.hv
  rwa [S.mean] at this

/-- `V = (1-q) W`. -/
lemma V_eq (S : Sit G k l A) : VA G l A = (1 - qq l) * wt G l A := (Coins.e3_1 G S.card_pos S.l0 A S.hv).1

lemma mean' (S : Sit G k l A) : meanS G l = ((k : ℤ) : ℝ) := by rw [S.mean]; simp

/-- The law of `(m,d)` is a pair in the sense of sections 6 and 7; `E e = 0` is 2.2. -/
lemma pair (S : Sit G k l A) : Pair (hc G l) (mA G A) (dA A k) (qq l) where
  law := HardCore.s2_law G S.l0
  q0 := q_pos S.l0
  q1 := q_lt_one S.l0
  X_pos := S.X_pos
  e_zero := by
    have := Coins.s3_1d G S.l0 A S.hv.1 k S.mean'
    rw [← this]; congr 1; funext T; simp only [eA, mul_comm]

/-- `E e² = θ V`. -/
lemma pe2_eq (S : Sit G k l A) : pe2 (hc G l) (mA G A) (dA A k) (qq l) = theta G l A * VA G l A := by
  have := ((Coins.e3_1 G S.card_pos S.l0 A S.hv).2.2.2.2.2 k S.mean').1
  rw [← this]; simp only [pe2, eA, mul_comm]

/-- `E(m e) = R X`. -/
lemma pme_eq (S : Sit G k l A) :
    ex (hc G l) (fun x => (mA G A x : ℝ) * ((dA A k x : ℝ) - mA G A x * qq l)) = RR G l A * XA G l A := by
  have := ((Coins.e3_1 G S.card_pos S.l0 A S.hv).2.2.2.2.2 k S.mean').2
  rw [← this]
  congr 1; funext T
  simp only [eA, mul_comm (qq l)]

/-- `Var m = ω X`. -/
lemma varm_eq (S : Sit G k l A) :
    var (hc G l) (fun T => (mA G A T : ℝ)) = omega G l A * XA G l A :=
  (Coins.e3_1 G S.card_pos S.l0 A S.hv).2.2.2.2.1

/-- [2.3] The criterion: it is enough that `E K(m,d) > 0`. -/
lemma crit (S : Sit G k l A) (h : 0 < pK 1 (hc G l) (mA G A) (dA A k) (qq l)) :
    cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 :=
  logConcave_of_mean_kernel_pos G S.l0 A S.hv.1 k (by have := S.k6; omega)
    (by simpa only [pK, Coin.K_eq_Kt] using h)

/-- [4.3] `q ≥ k/(n₀(k) - 1)`. -/
lemma q_ge (S : Sit G k l A) : (k : ℝ) / ((n0 k : ℝ) - 1) ≤ qq l :=
  (Sparse.dense_of_few_vertices G k (by have := S.k6; omega) (by have := S.alph; omega) S.l0 S.mean S.nlt).1

/-- [4.3] `q > 1/(√k + 3/2 + 1/√k)`. -/
lemma q_gt (S : Sit G k l A) : 1 / (Real.sqrt k + 3 / 2 + 1 / Real.sqrt k) < qq l :=
  (Sparse.dense_of_few_vertices G k (by have := S.k6; omega) (by have := S.alph; omega) S.l0 S.mean S.nlt).2
    (by have := S.k6; omega)

/-- `X = W/q`. -/
lemma X_eq (S : Sit G k l A) : XA G l A = wt G l A / qq l := by
  have := q_pos S.l0
  rw [S.W_eq]; field_simp

/-! ## Case 4: `λ < 1/4` -/

/-- [5.2] in terms of `q`: `θ ≤ (1-q)/(1+q) + q/(2(1-q))`. -/
lemma theta_le (S : Sit G k l A) (h4 : l < 1 / 4) :
    theta G l A ≤ (1 - qq l) / (1 + qq l) + qq l / (1 - qq l) / 2 := by
  rw [q_back S.l0, ← inv_two S.l0]
  exact Disp.theta_le_low G S.ac S.card_pos S.l0 h4.le A S.hv

/-- [5.2] `1 - θ ≥ g(q)`. -/
lemma one_sub_theta (S : Sit G k l A) (h4 : l < 1 / 4) : gLow (qq l) ≤ 1 - theta G l A := by
  have h := S.theta_le h4
  have hq0 := q_pos S.l0
  have hq5 := q_lt_fifth S.l0 h4
  have e1 : (1 - qq l) / (1 + qq l) = 1 - 2 * qq l / (1 + qq l) := by field_simp; ring
  have e2 : qq l / (1 - qq l) / 2 = qq l / (2 * (1 - qq l)) := by rw [div_div, mul_comm]
  unfold gLow
  rw [e1, e2] at h
  linarith

/-- [5.2] `E e² ≤ h(q) X`. -/
lemma e2_le (S : Sit G k l A) (h4 : l < 1 / 4) :
    pe2 (hc G l) (mA G A) (dA A k) (qq l) ≤ hq (qq l) * XA G l A := by
  rw [S.pe2_eq]
  have hq0 := q_pos S.l0
  have hq5 := q_lt_fifth S.l0 h4
  have h1 : (1 - qq l) ≠ 0 := by linarith
  have h2 : (1 + qq l) ≠ 0 := by linarith
  refine (mul_le_mul_of_nonneg_right (S.theta_le h4) S.V_pos.le).trans (le_of_eq ?_)
  unfold hq VA
  field_simp

/-- [5.3] `Var m ≤ X`. -/
lemma varm_le (S : Sit G k l A) (h4 : l < 1 / 4) :
    var (hc G l) (fun T => (mA G A T : ℝ)) ≤ XA G l A :=
  Width.var_free_le_mean_free G S.ac S.card_pos S.l0 h4.le A S.cls

/-- [5.5](a) `E t^m ≤ t^{(9/10) X}`. -/
lemma vac (S : Sit G k l A) (h4 : l < 1 / 4) :
    pvac (hc G l) (mA G A) (qq l) ≤ (1 - qq l) ^ (9 / 10 * XA G l A) :=
  (Vac.vacancy_low S.ac S.l0 (q_lt_fifth S.l0 h4).le S.cls).2

end Sit
end

end FPL

#print axioms FPL.Sit.pair
#print axioms FPL.Sit.crit
#print axioms FPL.Sit.e2_le
#print axioms FPL.Sit.varm_le
#print axioms FPL.Sit.vac
