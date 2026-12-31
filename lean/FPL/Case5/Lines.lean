import FPL.Rows.High.Table
import FPL.Size.Formula
import FPL.Disp.Mixed.Line
import FPL.Case5.Below

/-!
# 8.C: Case 5

In a situation after Cases 1 to 3 with `1/4 ≤ λ ≤ 271/100`: `i_{k-1} i_{k+1} < i_k²` (`FPL.Case5.all`).  From `V = 40`
on it is the coin step (`FPL.Case5.large`, 8.C(i)).  Below `V = 40` the point `(λ, X)` lies in the region of the rows
(3.4, and 5.8 from `163/100` on), a row is valid at that point (7.4), its budgets hold at the current activity, and
7.1 and 2.3 give the claim (8.C(ii)).  The activity alone chooses the budget: the two separate bounds of 5.6(a) for
`λ < 121/100` and for `λ ≥ 251/100` (`separate`), the joint bound of 5.6(b) between (`mixed`).  The vacancy bound
of every row is 5.5(c) at the current activity.  There is no border in `V` below 40.

S is claimed, not established.
-/

open Finset
open scoped Classical
namespace FPL.Case5
open FPL

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ} {l : ℝ} {A : Finset V}

/-- The vacancy budget of every row: 5.5(c) at the current activity, with `N₃ ≥ 1`. -/
lemma vac_row (S : Sit G k l A) :
    pvac (hc G l) (mA G A) (qq l) ≤
      Real.exp (-(Vac.cex (Vac.th (qq l)) (qq l)) - Vac.aex (Vac.th (qq l)) (qq l) * pX (hc G l) (mA G A)) := by
  obtain ⟨hv, c0⟩ := Vac.vacancy_closed S.ac S.l0 S.cls
  refine hv.trans (Real.exp_le_exp.2 ?_)
  have n3 : (1 : ℝ) ≤ N3 G := by exact_mod_cast S.n3
  have m2 := mul_le_mul_of_nonneg_left n3 c0
  change _ ≤ -(Vac.cex (Vac.th (qq l)) (qq l)) - Vac.aex (Vac.th (qq l)) (qq l) * XA G l A
  linarith

/-- `W ≥ 4` up to activity `33/100`: there `q < 1/4`, and `q ≥ k/(n₀(k)-1)` forces `k ≥ 8`. -/
lemma four_le_W (S : Sit G k l A) (h : l ≤ 33 / 100) : 4 ≤ qq l * XA G l A := by
  have q33 : qq l < 1 / 4 := by
    have := S.l0
    unfold qq; rw [div_lt_iff₀ (by linarith)]; linarith
  have k8 : 8 ≤ k := by
    by_contra hc
    have h67 : k = 6 ∨ k = 7 := by have := S.k6; omega
    have g := S.q_ge
    have n6 : n0 6 = 24 := Sparse.n0_values.1.2.2.2.1
    have n7 : n0 7 = 29 := Sparse.n0_values.1.2.2.2.2.1
    rcases h67 with e | e
    · rw [e, n6] at g; norm_num at g; linarith
    · rw [e, n7] at g; norm_num at g; linarith
  have : (8 : ℝ) ≤ k := by exact_mod_cast k8
  rw [← S.W_eq]; linarith [S.W_ge]

/-- The point `(λ, X)` of a situation lies in the region of the rows, if `V < 40`: `W ≥ k/2 ≥ 3` by 3.4, `W ≥ 4` up
to `33/100`, and the bound of 5.8 from `163/100` on. -/
lemma dom (S : Sit G k l A) (h40 : VA G l A < 40) : Rows.High.Dom l (XA G l A) := by
  have hk : (6 : ℝ) ≤ k := by exact_mod_cast S.k6
  refine ⟨by rw [← S.W_eq]; linarith [S.W_ge], four_le_W S, h40, fun h => ?_⟩
  rw [← S.W_eq]
  exact (Size.size_formula G S.ac k (by have := S.k6; omega) S.cut S.l0 S.mean A S.hv).2 h

/-- **The rows with the two separate budgets**: `1/4 ≤ λ < 121/100` or `251/100 ≤ λ ≤ 271/100`, and `V < 40`.
A row is valid at the point `(λ, X)` (`FPL.Rows.High.sep_rows_at`); the bounds `θ ≤ Θ(λ)`, `ω ≤ Ω(λ)` of 5.6(a) and
the vacancy bound 5.5(c) are its budgets; the row lemma (`FPL.Rows.High.pos_of_valid`) gives `E K(m,d) > 0`, and 2.3
the claim. -/
theorem separate (S : Sit G k l A) (h4 : 1 / 4 ≤ l) (h2 : l ≤ 271 / 100) (hout : l < 121 / 100 ∨ 251 / 100 ≤ l)
    (h40 : VA G l A < 40) : cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  have hX := S.X_pos
  have q0 := q_pos S.l0
  have q1 := q_lt_one S.l0
  obtain ⟨r, hv, hJ, hb, hF⟩ := Rows.High.sep_rows_at h4 hout hX.le (dom S h40)
  obtain ⟨⟨t1, t2, t3, t4⟩, ⟨o1, o2⟩, -⟩ := Disp.theta_omega G S.ac S.card_pos h4 h2 A S.hv
  have hθ : theta G l A ≤ (Rows.High.thetaAt l : ℝ) := by
    unfold Rows.High.thetaAt; split_ifs with a b c
    · push_cast; exact t1 a
    · push_cast; exact t2 (by linarith) (by linarith)
    · push_cast; exact t3 (by linarith) c
    · push_cast; exact t4 (by linarith)
  have hω : omega G l A ≤ (Rows.High.omegaAt l : ℝ) := by
    unfold Rows.High.omegaAt; split_ifs with a
    · push_cast; exact o1 a
    · push_cast; exact o2 (by linarith)
  have κ0 : 0 ≤ qq l * (1 - qq l) := mul_nonneg q0.le (by linarith)
  have hX' : pX (hc G l) (mA G A) = XA G l A := rfl
  refine S.crit (Rows.High.pos_of_valid S.pair _ r hv hJ hb hF ?_ (fun _ => ?_) (vac_row S))
  · have hB : (Rows.High.sep (Rows.High.thetaAt l) (Rows.High.omegaAt l)).Br l = (Rows.High.thetaAt l : ℝ) := by
      simp [Rows.High.sep, Rows.High.Bud.Br]
    have hV : VA G l A = qq l * (1 - qq l) * XA G l A := rfl
    rw [S.pe2_eq, hB, hX', hV]
    have := mul_le_mul_of_nonneg_right hθ (mul_nonneg κ0 hX.le)
    simp only [Rows.High.sep, Rat.cast_zero, zero_mul, sub_zero, mul_zero, add_zero]
    linarith
  · have t : FPL.var (hc G l) (fun x => (mA G A x : ℝ)) = omega G l A * XA G l A := S.varm_eq
    rw [t, hX']
    exact mul_le_mul_of_nonneg_right hω hX.le

/-- **The rows with the joint budget**: `121/100 ≤ λ < 251/100` and `V < 40`.  A row is valid at the point `(λ, X)`
(`FPL.Rows.High.joint_rows_at`); the mixed bound (M) of 5.6(b) and the vacancy bound 5.5(c) are its two budgets; then
the row lemma and 2.3. -/
theorem mixed (S : Sit G k l A) (h0 : 121 / 100 ≤ l) (h1 : l < 251 / 100) (h40 : VA G l A < 40) :
    cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  have hX := S.X_pos
  have q0 := q_pos S.l0
  have q1 := q_lt_one S.l0
  obtain ⟨r, hv, hJ, hb, hF⟩ := Rows.High.joint_rows_at h0 h1 hX.le (dom S h40)
  have hM := Disp.Mixed.mixed_line G S.ac S.card_pos h0 h1.le A S.hv
  refine S.crit (Rows.High.pos_of_valid S.pair _ r hv hJ hb.ge hF ?_ (fun h => absurd hb h) (vac_row S))
  have κ0 : 0 ≤ qq l * (1 - qq l) := mul_nonneg q0.le (by linarith)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hX.le) κ0
  have t2 : FPL.var (hc G l) (fun x => (mA G A x : ℝ)) = omega G l A * XA G l A := S.varm_eq
  rw [S.pe2_eq, S.pme_eq, t2]
  have hV : VA G l A = qq l * (1 - qq l) * XA G l A := rfl
  have hX' : pX (hc G l) (mA G A) = XA G l A := rfl
  have hB : Rows.High.joint.Br l = 557 / 1000 + 1 / 4 * (l - 9 / 5) ^ 2 := by
    norm_num [Rows.High.joint, Rows.High.Bud.Br]
  have hg : (Rows.High.joint.g : ℝ) = 7 / 50 := by norm_num [Rows.High.joint]
  have hχ : (Rows.High.joint.χ : ℝ) = 1 / 4 := by norm_num [Rows.High.joint]
  rw [hV, hX', hB, hg, hχ]
  linear_combination h

/-- **[8.C] Case 5.**  In a situation with `1/4 ≤ λ ≤ 271/100`: `i_{k-1} i_{k+1} < i_k²`.  (i) `V ≥ 40`: the coin
step.  (ii) `V < 40`: a row, with the budget that the activity chooses. -/
theorem all (S : Sit G k l A) (h4 : 1 / 4 ≤ l) (h2 : l ≤ 271 / 100) :
    cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  by_cases h40 : 40 ≤ VA G l A
  · exact large S h4 h2 h40
  have h40' := not_le.1 h40
  rcases lt_or_ge l (121 / 100) with a | a
  · exact separate S h4 h2 (Or.inl a) h40'
  rcases lt_or_ge l (251 / 100) with b | b
  · exact mixed S a b h40'
  · exact separate S h4 h2 (Or.inr b) h40'

end FPL.Case5

#print axioms FPL.Case5.separate
#print axioms FPL.Case5.mixed
#print axioms FPL.Case5.all
