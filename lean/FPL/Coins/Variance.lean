import FPL.Coins.Tower
import FPL.Coins.Mean
import FPL.Coins.Graph
import FPL.Setting
import FPL.HardCore.Law

/-!
# 2.2: the variance identities

`W = qX`, `Var|S| = V + Var e`, `Var N_A = V + q² Var m`, `Cov(N_A, |S|) = V - q Cov(m,e)`, and `E|S| = k` gives
`E e = 0`, in the variables of the coins.

S is claimed, not established.
-/

open FPL.HardCore
open Finset
open scoped Classical

namespace FPL.Coins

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

lemma cov_shift {P : Ω → ℝ} (hP : IsLaw P) (f g g' : Ω → ℝ) (c : ℝ) (h : ∀ ω, g' ω = g ω + c) :
    cov P f g' = cov P f g := by
  have h1 : g' = fun ω => g ω + c := funext h
  have h2 : ex P g' = ex P g + c := by rw [h1, ex_add, ex_const hP]
  simp only [cov]
  rw [h2]
  congr 1
  funext ω
  rw [h ω]; ring

lemma cov_comm (P f g : Ω → ℝ) : cov P f g = cov P g f := by
  simp only [cov]; congr 1; funext ω; ring

lemma var_shift {P : Ω → ℝ} (hP : IsLaw P) (g g' : Ω → ℝ) (c : ℝ) (h : ∀ ω, g' ω = g ω + c) :
    var P g' = var P g := by
  simp only [var]
  rw [cov_shift hP g' g g' c h, cov_comm, cov_shift hP g g g' c h]

lemma cov_eq {P : Ω → ℝ} (hP : IsLaw P) (f g : Ω → ℝ) :
    cov P f g = ex P (fun ω => f ω * g ω) - ex P f * ex P g := by
  have : (fun ω => (f ω - ex P f) * (g ω - ex P g)) =
      fun ω => (f ω * g ω + (-(ex P g)) * f ω) + ((-(ex P f)) * g ω + ex P f * ex P g) := by
    funext ω; ring
  simp only [cov]
  rw [this, ex_add, ex_add, ex_add, ex_mul_left, ex_mul_left, ex_const hP]
  ring

end Law

/-! ## 3.2 -/

/-! ## (E3.1) -/

lemma qq_pos {l : ℝ} (hl : 0 < l) : 0 < qq l := by unfold qq; positivity
lemma one_sub_qq {l : ℝ} (hl : 0 < l) : 1 - qq l = 1 / (1 + l) := by
  unfold qq; field_simp; ring

lemma eA_shift (G : SimpleGraph V) (l : ℝ) (A : Finset V) (k : ℤ) (T : Finset V) :
    eA G l A k T = eA G l A 0 T + k := by
  simp only [eA, dA]; push_cast; ring

theorem e3_1 (G : SimpleGraph V) (hn : 0 < Fintype.card V) {l : ℝ} (hl : 0 < l) (A : Finset V)
    (hA : Heaviest G l A) :
    VA G l A = (1 - qq l) * wt G l A ∧
    var (hc G l) szS = (1 + theta G l A) * ((1 - qq l) * wt G l A) ∧
    var (hc G l) (nA A) = (1 - qq l) * wt G l A + qq l ^ 2 * XA G l A * omega G l A ∧
    cov (hc G l) (nA A) szS = (1 - qq l) * wt G l A - qq l * XA G l A * RR G l A ∧
    var (hc G l) (fun T => (mA G A T : ℝ)) = omega G l A * XA G l A ∧
    ∀ k : ℤ, meanS G l = k →
      ex (hc G l) (fun T => eA G l A k T ^ 2) = theta G l A * VA G l A ∧
      ex (hc G l) (fun T => (mA G A T : ℝ) * eA G l A k T) = RR G l A * XA G l A := by
  obtain ⟨hX, hW, hV⟩ := s3_pos G hn hl A hA
  have hP := s2_law G hl
  have hb := s3_1b G hl A hA.1
  obtain ⟨c1, c2, c3⟩ := s3_1c G hl A hA.1 0
  have hVA : VA G l A = (1 - qq l) * wt G l A := by rw [hb, VA]; ring
  have hθ : var (hc G l) (eA G l A 0) = theta G l A * VA G l A := by
    rw [theta, div_mul_cancel₀ _ hV.ne']
  have hω : var (hc G l) (fun T => (mA G A T : ℝ)) = omega G l A * XA G l A := by
    rw [omega, div_mul_cancel₀ _ hX.ne']
  have hR : cov (hc G l) (fun T => (mA G A T : ℝ)) (eA G l A 0) = RR G l A * XA G l A := by
    rw [RR, div_mul_cancel₀ _ hX.ne']
  refine ⟨hVA, ?_, ?_, ?_, hω, ?_⟩
  · rw [c1, hθ, ← hVA]; ring
  · rw [c2, hω, ← hVA]; ring
  · rw [c3, hR, ← hVA]; ring
  · intro k hk
    have he := s3_1d G hl A hA.1 k hk
    constructor
    · rw [← hθ, ← var_shift hP _ _ (k : ℝ) (eA_shift G l A k), var, cov_eq hP, he]
      simp only [mul_zero, sub_zero, sq]
    · rw [← hR, ← cov_shift hP _ _ _ (k : ℝ) (eA_shift G l A k), cov_eq hP, he]
      simp only [mul_zero, sub_zero]

end FPL.Coins
