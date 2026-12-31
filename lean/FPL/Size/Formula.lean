import FPL.Size.Basic
import FPL.Size.RayBox
import FPL.HardCore.Basic
import FPL.Rank

/-!
# 5.8: the size bound as one formula

`FPL.Size.size_formula`: if `k ≥ 1` is below the cutoff of a forest and `E|S| = k` at the activity `λ`, then
`λ < 84/31`, and for `λ ≥ 163/100` a heaviest independent set `A` has `(84/(100λ) - 31/100) W(A) ≥ 2/3`.

The proof: §5.7 with the same prices as before. Ray.rectangle_score proves
the two tests on the full continuous domain via the 22-rectangle certificate.
The third follows by ordering the prices.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Size

open Real

variable {V : Type} [Fintype V]

/-- **(I3) is redundant when `f_a ≤ f_b`.**  The left side of (I3) is that of (I2) plus
`(f_b(x) - f_a(x)) log((1-x)/(1-x-y))`, and the logarithm is nonnegative on `𝓓_λ`. -/
theorem SizeOK.of_le {l vk : ℝ} {fa fb : ℝ → ℝ} (l0 : 0 < l)
    (h1 : ∀ x y, (x, y) ∈ DD l → 0 < x → 0 ≤ fa x * Real.log (x / (l * (1 - x - y))) +
      fb y * Real.log ((1 - y) / (1 - x - y)) + (1 + vk) * x - 2 / 3)
    (h2 : ∀ x y, (x, y) ∈ DD l → 0 < y → 0 ≤ fb y * Real.log (y / (l * (1 - x - y))) +
      fa x * Real.log ((1 - x) / (1 - x - y)) + y)
    (h : ∀ x, 0 ≤ x → fa x ≤ fb x) : SizeOK l vk fa fb := by
  refine ⟨h1, h2, fun x y hz hy => ?_⟩
  have c := h2 x y hz hy
  obtain ⟨x0, -, hx, hy'⟩ := hz
  dsimp only at x0 hx hy'
  have l1 : 0 < 1 + l := by linarith
  have e : qq l * (1 + l) = l := by unfold qq; field_simp
  have s0 : 0 < 1 - x - y := by
    have h3 := mul_le_mul_of_nonneg_right hy' l1.le
    have h4 : qq l * (1 - x) * (1 + l) = l * (1 - x) := by rw [mul_right_comm, e]
    rw [h4] at h3
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos l0.le (not_lt.1 k)
    linarith
  have L : 0 ≤ Real.log ((1 - x) / (1 - x - y)) :=
    Real.log_nonneg ((one_le_div s0).2 (by linarith))
  linarith [mul_le_mul_of_nonneg_right (h x x0) L]

open Ray

/-- Translate the two active/passive inequalities back to the edge domain. -/
theorem sizeOK_of_rectangles {l : ℝ} (hl : 163/100 ≤ l) (hupp : l ≤ 271/100)
    (hAB : ∀ x, 0 ≤ x → Q l x ≤ P l x) :
    SizeOK l (84/(100*l)-31/100) (fun x => -P l x) (fun y => -Q l y) := by
  have l0 : 0 < l := by linarith
  -- the point `(t,u)` of a point of the domain
  have coord : ∀ x y : ℝ, (x, y) ∈ DD l → 0 < x + y →
      ∃ t u s : ℝ, 0 < s ∧ s = 1 - x - y ∧ t = x / (l * s) ∧ u = y / (l * s) ∧ (0 ≤ t ∧ t ≤ 1) ∧ (0 ≤ u ∧ u ≤ 1) ∧
        l * t / (1 + l * t + l * u) = x ∧ l * u / (1 + l * t + l * u) = y ∧
        1 + l * t = (1 - y) / s ∧ 1 + l * u = (1 - x) / s := by
    intro x y hz hxy
    obtain ⟨x0, y0, hx, hy⟩ := hz
    dsimp only at x0 y0 hx hy
    have l1 : 0 < 1 + l := by linarith
    have hx' : x ≤ l * (1 - x - y) := by
      have : x * (1 + l) ≤ l * (1 - y) := by
        have := mul_le_mul_of_nonneg_right hx l1.le
        have e : qq l * (1 - y) * (1 + l) = l * (1 - y) := by unfold qq; field_simp
        rwa [e] at this
      linarith
    have hy' : y ≤ l * (1 - x - y) := by
      have : y * (1 + l) ≤ l * (1 - x) := by
        have := mul_le_mul_of_nonneg_right hy l1.le
        have e : qq l * (1 - x) * (1 + l) = l * (1 - x) := by unfold qq; field_simp
        rwa [e] at this
      linarith
    have s0 : 0 < 1 - x - y := by
      by_contra c
      have := mul_nonpos_of_nonneg_of_nonpos l0.le (not_lt.1 c)
      linarith
    have ls : 0 < l * (1 - x - y) := mul_pos l0 s0
    have l' : l ≠ 0 := l0.ne'
    have s' : 1 - x - y ≠ 0 := s0.ne'
    set t := x / (l * (1 - x - y)) with ht
    set u := y / (l * (1 - x - y)) with hu
    have lt : l * t = x / (1 - x - y) := by rw [ht]; field_simp
    have lu : l * u = y / (1 - x - y) := by rw [hu]; field_simp
    have Z : 1 + l * t + l * u = 1 / (1 - x - y) := by
      rw [lt, lu, eq_div_iff s', add_mul, add_mul, div_mul_cancel₀ _ s', div_mul_cancel₀ _ s']; ring
    refine ⟨t, u, _, s0, rfl, ht, hu, ⟨div_nonneg x0 ls.le, (div_le_one ls).2 hx'⟩,
      ⟨div_nonneg y0 ls.le, (div_le_one ls).2 hy'⟩, ?_, ?_, ?_, ?_⟩
    · rw [Z, lt]; field_simp
    · rw [Z, lu]; field_simp
    · rw [lt, eq_div_iff s', add_mul, div_mul_cancel₀ _ s']; ring
    · rw [lu, eq_div_iff s', add_mul, div_mul_cancel₀ _ s']; ring
  refine SizeOK.of_le l0 (fun x y hz hx => ?_) (fun x y hz hy => ?_) (fun x hx => neg_le_neg (hAB x hx))
  · obtain ⟨t, u, s, s0, es, et, eu, ⟨t0, t1⟩, ⟨u0, u1⟩, ex, ey, ea, -⟩ := coord x y hz (by have := hz.2.1; simp at this; linarith)
    have tp : 0 < t := by rw [et]; exact div_pos hx (mul_pos l0 s0)
    have c := rectangle_score false hl hupp tp t1 u0 u1
    simp only [score, Bool.false_eq_true, ite_false, ex, ey] at c
    rw [← es, ← et, ← ea]
    linarith only [c]
  · obtain ⟨t, u, s, s0, es, et, eu, ⟨t0, t1⟩, ⟨u0, u1⟩, ex, ey, -, eb⟩ := coord x y hz (by have := hz.1; simp at this; linarith)
    have up : 0 < u := by rw [eu]; exact div_pos hy (mul_pos l0 s0)
    have c := rectangle_score true hl hupp up u1 t0 t1
    have ez : 1+l*u+l*t = 1+l*t+l*u := by ring
    simp only [score, ite_true, ez, ex, ey] at c
    rw [← es, ← eu, ← eb]
    linarith only [c]

/-- The potential lemma with `ϰ = 84/(100λ) - 31/100`, for `λ` in `[163/100, 84/31]`. -/
theorem size_line_main (G : SimpleGraph V) (hG : G.IsAcyclic) (A : Finset V) (hA : IsInd G A) {l : ℝ}
    (h1 : 163 / 100 ≤ l) (h2 : l ≤ 84 / 31) :
    2 / 3 * (A.card : ℝ) ≤ meanS G l + (84 / (100 * l) - 31 / 100) * ∑ v ∈ A, pv G l v := by
  have l0 : 0 < l := by linarith
  have hw : 0 ≤ 84 / (100 * l) - 31 / 100 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  refine mean_ge_of_potential l0 hw _ _ ?_ ?_
    (sizeOK_of_rectangles h1 (by linarith) ?_) G hG A hA
  · exact neg_nonpos.mpr (Ppos h1 le_rfl (by norm_num))
  · simp only [Q, mul_zero, sub_zero, neg_nonpos]
    exact div_nonneg (by linarith) (by positivity)
  · intro x hx
    unfold P Q
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have p1 : 0 ≤ 71 + 3002 * x - 2605 * x ^ 2 + 6203 * x ^ 3 := by
      nlinarith [mul_nonneg hx (sq_nonneg (x - 21 / 100)), mul_nonneg hx (sq_nonneg x)]
    have p2 : 0 ≤ 160 + 221 * x - 1256 * x ^ 2 + 1573 * x ^ 3 := by
      nlinarith [mul_nonneg hx (sq_nonneg (x - 2 / 5)), sq_nonneg (x - 2 / 5)]
    nlinarith [mul_nonneg l0.le p2]

/-- From a potential inequality at a set `A₁` with `(2/3)|A₁| ≥ k + 2/3` to the weight of a heaviest set. -/
lemma weight_of_line (G : SimpleGraph V) (k : ℕ) {l vk : ℝ} (hm : meanS G l = k) (v0 : 0 ≤ vk)
    (A A₁ : Finset V) (hA : Heaviest G l A) (h1 : IsInd G A₁)
    (line : 2 / 3 * (A₁.card : ℝ) ≤ meanS G l + vk * ∑ v ∈ A₁, pv G l v)
    (big : (k : ℝ) + 2 / 3 ≤ 2 / 3 * (A₁.card : ℝ)) : 2 / 3 ≤ vk * wt G l A := by
  have h2 := mul_le_mul_of_nonneg_left (hA.2 A₁ h1) v0
  unfold wt at h2 ⊢
  rw [hm] at line
  linarith

/-- Below the cutoff `3k + 2 ≤ 2α` (1.2), so a largest independent set `A₁` has `(2/3)|A₁| ≥ k + 2/3`. -/
lemma largest_big (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (hcut : k < cutoff G) :
    ∃ A₁ : Finset V, IsInd G A₁ ∧ (k : ℝ) + 2 / 3 ≤ 2 / 3 * (A₁.card : ℝ) ∧ 0 < Fintype.card V := by
  obtain ⟨a1, -, -, -, -, -⟩ := rank_below_cutoff G k hk hcut
  have a1' : 3 * (k : ℝ) + 2 ≤ 2 * alpha G := by exact_mod_cast a1
  obtain ⟨A1, hA1, hc⟩ := exists_isInd_card_eq_alpha G
  refine ⟨A1, hA1, ?_, lt_of_lt_of_le (by omega) (Finset.card_le_univ A1)⟩
  rw [hc]; linarith

/-- The activity of a rank below the cutoff is below `84/31`. -/
theorem activity_lt (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ) (hk : 1 ≤ k) (hcut : k < cutoff G) {l : ℝ}
    (hl : 0 < l) (hm : meanS G l = k) : l < 84 / 31 := by
  obtain ⟨A1, hA1, big, hn⟩ := largest_big G k hk hcut
  by_contra hcon
  have h1 := size_line_main G hG A1 hA1 (l := 84 / 31) (by norm_num) le_rfl
  have h2 := (FPL.HardCore.mean_strictMono G hn).2.1.monotoneOn (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 84 / 31))
    (Set.mem_Ioi.2 hl) (not_lt.1 hcon)
  rw [hm] at h2
  norm_num at h1
  linarith

/-- **[5.8] Size.** -/
theorem size_formula (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ) (hk : 1 ≤ k) (hcut : k < cutoff G) {l : ℝ}
    (hl : 0 < l) (hm : meanS G l = k) (A : Finset V) (hA : Heaviest G l A) :
    l < 84 / 31 ∧ (163 / 100 ≤ l → 2 / 3 ≤ (84 / (100 * l) - 31 / 100) * wt G l A) := by
  have hlt := activity_lt G hG k hk hcut hl hm
  refine ⟨hlt, fun h163 => ?_⟩
  obtain ⟨A1, hA1, big, -⟩ := largest_big G k hk hcut
  have v0 : 0 ≤ 84 / (100 * l) - 31 / 100 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  exact weight_of_line G k hm v0 A A1 hA hA1
    (size_line_main G hG A1 hA1 h163 hlt.le) big

end FPL.Size

#print axioms FPL.Size.size_formula

#print axioms FPL.Size.SizeOK.of_le
