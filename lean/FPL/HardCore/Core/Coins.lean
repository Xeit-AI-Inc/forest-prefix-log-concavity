import FPL.HardCore.Core.Toggle

/-!
# 2.2: `W = qX` and `Var|S| = V + Var e`

`A` is an independent set of any finite graph.  For `a ∈ A` put `ζ_a = 1_{a∈S} - q·1_{a free}`.  Then
`E[ζ_a f(S)] = 0` for every `f` that does not change when `a` is added to `S`; hence the `ζ_a` have mean zero, are
uncorrelated with each other and with every function of `S \ A`, and `E ζ_a² = q(1-q) P(a free)`.  Since
`∑_{a∈A} ζ_a = |S ∩ A| - q m` and `|S| - k = ∑ ζ_a - e`, the two identities follow.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore.Core

variable {V : Type} [Fintype V] (G : SimpleGraph V) {l : ℝ}

lemma qq_pos (hl : 0 < l) : 0 < qq l := div_pos hl (by linarith)

lemma one_sub_qq (hl : 0 < l) : 1 - qq l = 1 / (1 + l) := by
  have : (1 : ℝ) + l ≠ 0 := by positivity
  unfold qq
  field_simp
  ring

/-- `E[1_{a∈S} f] = q E[1_{a free} f]`, if adding `a` does not change `f`. -/
lemma ex_occ_eq_q_free (hl : 0 < l) (a : V) (f : Finset V → ℝ) (hf : ∀ T, f (insert a T) = f T) :
    ex (hc G l) (fun T => if a ∈ T then f T else 0) =
      qq l * ex (hc G l) (fun T => if Free G T a then f T else 0) := by
  have h1 := toggle G (l := l) a f
  simp only [hf] at h1
  have h2 : ex (hc G l) (fun T => if Free G T a then f T else 0) =
      ex (hc G l) (fun T => if a ∈ T then f T else 0) +
      ex (hc G l) (fun T => if a ∉ T ∧ Free G T a then f T else 0) := by
    rw [← ex_add]
    refine ex_congr G fun T hT => ?_
    by_cases ha : a ∈ T
    · simp [ha, free_of_mem G hT ha]
    · simp [ha]
  have h3 : (1 : ℝ) + l ≠ 0 := by positivity
  rw [h2, qq]
  field_simp
  linear_combination h1

/-- `ζ_a = 1_{a∈S} - q·1_{a free}`. -/
noncomputable def zetaA (l : ℝ) (a : V) (T : Finset V) : ℝ :=
  (if a ∈ T then 1 else 0) - qq l * (if Free G T a then 1 else 0)

/-- `E[ζ_a f] = 0`, if adding `a` does not change `f`. -/
lemma ex_zetaA_mul (hl : 0 < l) (a : V) (f : Finset V → ℝ) (hf : ∀ T, f (insert a T) = f T) :
    ex (hc G l) (fun T => zetaA G l a T * f T) = 0 := by
  have h : ∀ T, zetaA G l a T * f T =
      (if a ∈ T then f T else 0) - qq l * (if Free G T a then f T else 0) := by
    intro T
    unfold zetaA
    split_ifs <;> ring
  simp only [h]
  rw [ex_sub, ex_mul_left, ex_occ_eq_q_free G hl a f hf, sub_self]

/-- `p_a = q P(a free)`. -/
lemma pv_eq_q_free (hl : 0 < l) (a : V) :
    pv G l a = qq l * ex (hc G l) (fun T => if Free G T a then 1 else 0) := by
  have h := ex_occ_eq_q_free G hl a (fun _ => 1) (fun _ => rfl)
  rw [pv, pr_eq_ex]
  convert h using 3
  split_ifs <;> rfl

/-- `m = ∑_{a∈A} 1_{a free}`. -/
lemma mA_eq (A : Finset V) (T : Finset V) : (mA G A T : ℝ) = ∑ a ∈ A, if Free G T a then (1:ℝ) else 0 := by
  rw [sum_boole]
  unfold mA Free
  congr

/-- `W(A) = qX`. -/
theorem wt_eq_q_X (hl : 0 < l) (A : Finset V) : wt G l A = qq l * XA G l A := by
  unfold wt XA
  simp only [mA_eq G A]
  rw [ex_sum, mul_sum]
  exact sum_congr rfl fun a _ => pv_eq_q_free G hl a

/-- The second moment of one `ζ`. -/
lemma ex_zetaA_sq (hl : 0 < l) (a : V) :
    ex (hc G l) (fun T => zetaA G l a T * zetaA G l a T) =
      qq l * (1 - qq l) * ex (hc G l) (fun T => if Free G T a then 1 else 0) := by
  have h : ex (hc G l) (fun T => zetaA G l a T * zetaA G l a T) =
      ex (hc G l) (fun T => (1 - 2 * qq l) * (if a ∈ T then 1 else 0) +
        qq l ^ 2 * (if Free G T a then 1 else 0)) := by
    refine ex_congr G fun T hT => ?_
    unfold zetaA
    by_cases ha : a ∈ T
    · simp only [ha, free_of_mem G hT ha, ite_true]; ring
    · simp only [ha, ite_false]; split_ifs <;> ring
  rw [h, ex_add, ex_mul_left, ex_mul_left,
    ex_occ_eq_q_free G hl a (fun _ => 1) (fun _ => rfl)]
  ring

/-- Two different vertices of an independent set give uncorrelated `ζ`. -/
lemma ex_zetaA_zetaA (hl : 0 < l) {A : Finset V} (hA : IsInd G A) {a b : V} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) : ex (hc G l) (fun T => zetaA G l a T * zetaA G l b T) = 0 := by
  refine ex_zetaA_mul G hl a _ fun T => ?_
  have h1 : b ∈ insert a T ↔ b ∈ T := by simp [mem_insert, hab.symm]
  have h2 : Free G (insert a T) b ↔ Free G T b := by
    unfold Free
    rw [forall_mem_insert]
    exact ⟨fun h => h.2, fun h => ⟨hA b hb a ha, h⟩⟩
  unfold zetaA
  simp only [h1, h2]

/-- `Var(∑_{a∈A} ζ_a) = V`. -/
lemma ex_sum_zetaA_sq (hl : 0 < l) {A : Finset V} (hA : IsInd G A) :
    ex (hc G l) (fun T => (∑ a ∈ A, zetaA G l a T) * (∑ a ∈ A, zetaA G l a T)) = VA G l A := by
  simp only [sum_mul_sum]
  rw [ex_sum]
  unfold VA XA
  simp only [mA_eq G A]
  rw [ex_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [ex_sum, sum_eq_single a, ex_zetaA_sq G hl]
  · exact fun b hb hba => ex_zetaA_zetaA G hl hA ha hb hba.symm
  · exact fun h => absurd ha h

/-- `|S| - e = ∑_{a∈A} ζ_a + k`. -/
lemma card_sub_e (A : Finset V) (k : ℤ) (T : Finset V) :
    szS T - (∑ a ∈ A, zetaA G l a T) = k - eA G l A k T := by
  have h1 : ∑ a ∈ A, zetaA G l a T = ((T ∩ A).card : ℝ) - qq l * (mA G A T : ℝ) := by
    unfold zetaA
    rw [sum_sub_distrib, ← mul_sum, ← mA_eq, sum_boole, filter_mem_eq_inter, inter_comm]
  have h2 : (T.card : ℝ) = ((T ∩ A).card : ℝ) + ((T \ A).card : ℝ) := by
    exact_mod_cast (card_inter_add_card_sdiff T A).symm
  rw [h1, szS, h2, eA, dA]
  push_cast
  ring

/-- **`Var|S| = V + Var e`** for every independent set `A` and every `k`. -/
theorem var_card_eq (hl : 0 < l) {A : Finset V} (hA : IsInd G A) (k : ℤ) :
    var (hc G l) szS = VA G l A + var (hc G l) (eA G l A k) := by
  set Zs : Finset V → ℝ := fun T => ∑ a ∈ A, zetaA G l a T with hZs
  set e := eA G l A k with he
  have zero_of : ∀ f : Finset V → ℝ, (∀ a ∈ A, ∀ T, f (insert a T) = f T) →
      ex (hc G l) (fun T => Zs T * f T) = 0 := by
    intro f hf
    simp only [hZs, sum_mul]
    rw [ex_sum]
    exact sum_eq_zero fun a ha => ex_zetaA_mul G hl a f (hf a ha)
  -- `E Zs = 0` and `E[Zs (e - E e)] = 0`
  have hZ0 : ex (hc G l) Zs = 0 := by
    have := zero_of (fun _ => 1) (fun _ _ _ => rfl)
    simpa using this
  have he' : ∀ c : ℝ, ex (hc G l) (fun T => Zs T * (e T - c)) = 0 := by
    intro c
    refine zero_of _ fun a ha T => ?_
    have h1 : (insert a T) \ A = T \ A := insert_sdiff_of_mem T ha
    have h2 : mA G A (insert a T) = mA G A T := by
      unfold mA
      congr 1
      refine filter_congr fun b hb => ?_
      rw [forall_mem_insert]
      exact ⟨fun h => h.2, fun h => ⟨hA b hb a ha, h⟩⟩
    simp only [he, eA, dA, h1, h2]
  have hS : ∀ T, szS T = Zs T - e T + k := by
    intro T
    have := card_sub_e G (l := l) A k T
    linarith
  have hES : ex (hc G l) szS = k - ex (hc G l) e := by
    have : ex (hc G l) szS = ex (hc G l) (fun T => Zs T - e T + k) := ex_congr G fun T _ => hS T
    rw [this, ex_add, ex_sub, hZ0, ex_const G hl]
    ring
  have hsq : var (hc G l) szS = ex (hc G l) (fun T => Zs T * Zs T - 2 * (Zs T * (e T - ex (hc G l) e))
      + (e T - ex (hc G l) e) * (e T - ex (hc G l) e)) := by
    unfold var cov
    refine ex_congr G fun T _ => ?_
    rw [hES, hS T]
    ring
  rw [hsq, ex_add, ex_sub, ex_mul_left, he', ← ex_sum_zetaA_sq G hl hA]
  unfold var cov
  simp only [hZs]
  ring

/-- A heaviest set of a graph with a vertex has positive weight. -/
lemma wt_pos (hl : 0 < l) (hn : 0 < Fintype.card V) {A : Finset V} (hA : Heaviest G l A) : 0 < wt G l A := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 hn
  have h : IsInd G {v} := fun a ha b hb => by
    rw [mem_singleton.1 ha, mem_singleton.1 hb]; exact G.irrefl
  have h1 := hA.2 {v} h
  rw [wt, sum_singleton] at h1
  exact (pv_pos G hl v).trans_le h1

/-- **From a variance bound to a displacement bound.** If `Var|S| ≤ (1+B)/(1+λ) · W` then `θ ≤ B`. -/
theorem theta_le_of_var_le (hl : 0 < l) (hn : 0 < Fintype.card V) {A : Finset V} (hA : Heaviest G l A)
    {B : ℝ} (h : var (hc G l) szS ≤ (1 + B) / (1 + l) * wt G l A) : theta G l A ≤ B := by
  have hW := wt_pos G hl hn hA
  have hV : VA G l A = 1 / (1 + l) * wt G l A := by
    rw [← one_sub_qq hl, wt_eq_q_X G hl]; unfold VA; ring
  have hV0 : 0 < VA G l A := by
    rw [hV]; exact mul_pos (by positivity) hW
  rw [theta, div_le_iff₀ hV0]
  rw [var_card_eq G hl hA.1 0,
    show (1 + B) / (1 + l) * wt G l A = (1 + B) * (1 / (1 + l) * wt G l A) by ring, ← hV] at h
  linarith

end FPL.HardCore.Core

#print axioms FPL.HardCore.Core.wt_eq_q_X
#print axioms FPL.HardCore.Core.var_card_eq
#print axioms FPL.HardCore.Core.theta_le_of_var_le
