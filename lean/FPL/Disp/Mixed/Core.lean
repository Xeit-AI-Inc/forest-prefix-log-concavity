import FPL.Disp.Prices
import FPL.HardCore.Rooting
import FPL.Coins.Variance

/-!
# 5.M: 5.L with two labels

`FPL.Disp.mixed_of_cond`: if data `D` (for each of the three kinds of edges functions `g⁰, g, H, c`, and two weights
`θ_A, θ_N`) with equal forms `H` on the two kinds of edges with a parent outside `A`, and one function `m`, satisfy the
conditions `W1`, `W1z`, `W2`, `W3` below, then `theta + cc * omega + ss * RR ≤ B` on every forest, for every heaviest
independent set.  It is 5.L (`FPL.Disp.var_le`) with the price `quadPrice`.  In the conditions the two groups of
children of a vertex outside `A` have been merged: one number `Y`, one vector `w`, and the share `α = Y_A / Y` only at
the four values `0, 1/4, 3/4, 1`.

S is claimed, not established.
-/

open Finset
open scoped Classical

noncomputable section

namespace FPL.Disp.Mixed

open FPL FPL.Disp.Prices

/-- The data of 5.M at one activity.  All functions are used on `[0,q]` only. -/
structure Data where
  /-- the quadratic form `𝖡` -/
  B : Matrix (Fin 2) (Fin 2) ℝ
  K : ℝ
  g0 : Kind → ℝ → ℝ
  g : Kind → ℝ → Fin 2 → ℝ
  H : Kind → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  c : Kind → ℝ → ℝ
  /-- `ϑ_𝖠` -/
  θA : ℝ → ℝ
  /-- `ϑ_𝖭` -/
  θN : ℝ → ℝ

/-- The message of one child with `η = s` and coefficients `z`: the price of a group of one, `r = 1 - e^{-s}`. -/
def Data.G (D : Data) (k : Kind) (x s : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  D.g0 k x * s + (1 - Real.exp (-s)) * ip (D.g k x) z + (1 - Real.exp (-s)) ^ 2 / s * qf (D.H k x) z + D.c k x

/-- The conditions on the data themselves. -/
structure Base (D : Data) (m : ℝ → ℝ) (l cc ss B : ℝ) : Prop where
  l_pos : 0 < l
  B_nonneg : 0 ≤ B
  K_pos : 0 < D.K
  hK : D.K = 1 + B + cc / l - ss * (1 - qq l)
  hB : ∀ b a : ℝ, qf D.B ![b, a] = 1 / (1 - qq l) * b ^ 2 - ss * (b * a) + cc / qq l * a ^ 2
  hH : ∀ y, D.H .NA y = D.H .NN y
  H_psd : ∀ k y, 0 ≤ y → y ≤ qq l → ∀ z, 0 ≤ qf (D.H k y) z
  c_nonneg : ∀ k y, 0 ≤ y → y ≤ qq l → 0 ≤ D.c k y
  θN_nonneg : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ D.θN y
  /-- `[[m, Δᵀ/2], [Δ/2, H]]` is positive semidefinite, `Δ = g_NA - g_NN`. -/
  m_psd : ∀ y, 0 ≤ y → y ≤ qq l → ∀ (τ : ℝ) (u : Fin 2 → ℝ),
    0 ≤ qf (D.H .NN y) u + τ * ip (fun i => D.g .NA y i - D.g .NN y i) u + τ ^ 2 * m y

/-- The price of one group, without the term in `c`. -/
def price (D : Data) (k : Kind) (y Y : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  D.g0 k y * Y + ip (D.g k y) w + qf (D.H k y) w / Y

/-- The price of the merged group: share `al` of `Y` on `A`, loss `mu * m` for the difference of the two `g`. -/
def mprice (D : Data) (m : ℝ → ℝ) (al mu y Y : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  (al * D.g0 .NA y + (1 - al) * D.g0 .NN y - mu * m y) * Y
    + (al * ip (D.g .NA y) w + (1 - al) * ip (D.g .NN y) w) + qf (D.H .NN y) w / Y

/-- A vertex of `A` below a parent outside `A`, `Y > 0`. -/
def W1 (D : Data) (l : ℝ) : Prop := ∀ (Y x : ℝ) (w : Fin 2 → ℝ), 0 < Y → 0 ≤ x → x ≤ xmax l Y → ∀ mm,
  (mm = D.θA (pY l x Y) ∨ mm = D.K - D.θN x) →
  D.G .NA x (etaY l Y) (eL 2 true - w) ≤
    mm * pY l x Y - pY l x Y * (1 - rY l Y) * qf D.B (eL 2 true - w)
      + (price D .AN (pY l x Y) Y w + D.c .AN (pY l x Y))

/-- The same for a vertex without children. -/
def W1z (D : Data) (l : ℝ) : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ xmax l 0 →
  D.G .NA x (etaY l 0) (eL 2 true) ≤
    (D.K - D.θN x) * pY l x 0 - pY l x 0 * (1 - rY l 0) * qf D.B (eL 2 true)

/-- The right side for a vertex outside `A` below a parent outside `A`, with merged children. -/
def rhs2 (D : Data) (m : ℝ → ℝ) (l al mu cv x Y : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  D.θN (pY l x Y) * pY l x Y - pY l x Y * (1 - rY l Y) * qf D.B (eL 2 false - w)
    + (mprice D m al mu (pY l x Y) Y w + cv)

/-- A vertex outside `A` below a parent outside `A` (and `x = 0`: a root), at one share `al`. -/
def W2at (D : Data) (m : ℝ → ℝ) (l al mu : ℝ) (cv : ℝ → ℝ) : Prop :=
  ∀ (Y x : ℝ) (w : Fin 2 → ℝ), 0 < Y → 0 ≤ x → x ≤ xmax l Y →
    D.G .NN x (etaY l Y) (eL 2 false - w) ≤ rhs2 D m l al mu (cv (pY l x Y)) x Y w ∧
    (x = 0 → 0 ≤ rhs2 D m l al mu (cv (pY l x Y)) x Y w)

/-- A vertex outside `A` below a parent in `A`, at one share `al`. -/
def W3at (D : Data) (m : ℝ → ℝ) (l al mu : ℝ) (cv : ℝ → ℝ) : Prop :=
  ∀ (Y x : ℝ) (w : Fin 2 → ℝ), 0 < Y → 0 ≤ x → x ≤ xmax l Y → ∀ g : ℝ, (g = 0 ∨ g = pY l x Y) →
    D.G .AN x (etaY l Y) (eL 2 false - w) ≤
      (D.K - D.θA x) * (pY l x Y - g) + D.θN (pY l x Y) * g
        - pY l x Y * (1 - rY l Y) * qf D.B (eL 2 false - w)
        + (mprice D m al mu (pY l x Y) Y w + cv (pY l x Y))

structure W2 (D : Data) (m : ℝ → ℝ) (l : ℝ) : Prop where
  a0 : W2at D m l 0 0 (fun y => D.c .NA y + D.c .NN y)
  a1 : W2at D m l (1 / 4) (1 / 4) (fun y => D.c .NA y + D.c .NN y)
  a3 : W2at D m l (3 / 4) (1 / 4) (fun y => D.c .NA y + D.c .NN y)
  a4 : W2at D m l 1 0 (fun y => D.c .NA y)

structure W3 (D : Data) (m : ℝ → ℝ) (l : ℝ) : Prop where
  a0 : W3at D m l 0 0 (fun y => D.c .NN y)
  a1 : W3at D m l (1 / 4) (1 / 4) (fun y => D.c .NA y + D.c .NN y)
  a3 : W3at D m l (3 / 4) (1 / 4) (fun y => D.c .NA y + D.c .NN y)
  a4 : W3at D m l 1 0 (fun y => D.c .NA y)

variable {D : Data} {m : ℝ → ℝ} {l cc ss B : ℝ}

/-! ## Ranges -/

lemma rY_facts (hl : 0 < l) {Y : ℝ} (hY : 0 ≤ Y) : 0 < rY l Y ∧ rY l Y ≤ qq l ∧ rY l Y < 1 := by
  have hr : 0 < rhoY l Y := mul_pos hl (Real.exp_pos _)
  have hrl : rhoY l Y ≤ l := mul_le_of_le_one_right hl.le (Real.exp_le_one_iff.2 (by linarith))
  refine ⟨div_pos hr (by linarith), ?_, ?_⟩
  · unfold rY qq
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · unfold rY; rw [div_lt_one (by linarith)]; linarith

lemma pY_range (hl : 0 < l) {x Y : ℝ} (hY : 0 ≤ Y) (hx : 0 ≤ x) (hx' : x ≤ xmax l Y) :
    0 < pY l x Y ∧ pY l x Y ≤ qq l :=
  FPL.Disp.pY_range hl hY hx hx'

/-! ## Merging the two groups -/

lemma qf_split (M : Matrix (Fin 2) (Fin 2) ℝ) (w u : Fin 2 → ℝ) {a YA YN : ℝ} (hA : 0 < YA) (hN : 0 < YN)
    (ha : a = YA / (YA + YN)) :
    qf M (fun i => a * w i + u i) / YA + qf M (fun i => (1 - a) * w i - u i) / YN
      = qf M w / (YA + YN) + qf M u / (YA * YN / (YA + YN)) := by
  have hS : (0:ℝ) < YA + YN := by linarith
  subst ha
  simp only [qf, Fin.sum_univ_two]
  field_simp
  ring

/-- The two groups cost at least the merged price with the exact loss `al (1 - al) m`. -/
lemma merge (h : Base D m l cc ss B) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ qq l) {YA YN : ℝ} (hA : 0 < YA)
    (hN : 0 < YN) (wA wN : Fin 2 → ℝ) :
    mprice D m (YA / (YA + YN)) (YA / (YA + YN) * (1 - YA / (YA + YN))) y (YA + YN) (wA + wN)
      ≤ price D .NA y YA wA + price D .NN y YN wN := by
  have hS : (0:ℝ) < YA + YN := by linarith
  set a := YA / (YA + YN) with ha
  set u : Fin 2 → ℝ := fun i => wA i - a * (wA i + wN i) with hu
  set τ := YA * YN / (YA + YN) with hτ
  have τ0 : 0 < τ := div_pos (mul_pos hA hN) hS
  have eA : wA = fun i => a * (wA + wN) i + u i := by
    funext i; simp only [hu, Pi.add_apply]; ring
  have eN : wN = fun i => (1 - a) * (wA + wN) i - u i := by
    funext i; simp only [hu, Pi.add_apply]; ring
  have key := qf_split (D.H .NN y) (wA + wN) u hA hN ha
  rw [← eA, ← eN, ← hτ] at key
  have P := h.m_psd y y0 y1 τ u
  have P' : -(ip (fun i => D.g .NA y i - D.g .NN y i) u) - τ * m y ≤ qf (D.H .NN y) u / τ := by
    rw [le_div_iff₀ τ0]; nlinarith
  have eτ : τ = a * (1 - a) * (YA + YN) := by
    rw [hτ, ha]; field_simp; ring
  have lin : ip (D.g .NA y) wA + ip (D.g .NN y) wN
      = (a * ip (D.g .NA y) (wA + wN) + (1 - a) * ip (D.g .NN y) (wA + wN))
        + ip (fun i => D.g .NA y i - D.g .NN y i) u := by
    simp only [ip, Fin.sum_univ_two, hu, Pi.add_apply]; ring
  have g0e : D.g0 .NA y * YA + D.g0 .NN y * YN
      = (a * D.g0 .NA y + (1 - a) * D.g0 .NN y) * (YA + YN) := by
    have e1 : a * (YA + YN) = YA := by rw [ha]; field_simp
    have e2 : (1 - a) * (YA + YN) = YN := by linear_combination -e1
    linear_combination (-(D.g0 .NA y)) * e1 - (D.g0 .NN y) * e2
  unfold mprice price
  rw [h.hH y]
  have e3 : a * (1 - a) * m y * (YA + YN) = τ * m y := by rw [eτ]; ring
  nlinarith [P', key, lin, g0e, e3]

/-- Positivity at the four shares gives it at every share. -/
lemma interp {R g0a g0n ga gn h mm ca cn Y a : ℝ} (hY : 0 ≤ Y) (hm : 0 ≤ mm)
    (a0 : 0 ≤ a) (a1 : a ≤ 1)
    {c0 c4 : ℝ} (hc0 : c0 ≤ cn + ca) (hc4 : ca ≤ cn + ca) (hcn : 0 ≤ cn) (hca : 0 ≤ ca)
    (H0 : R ≤ (0 * g0a + (1 - 0) * g0n - 0 * mm) * Y + (0 * ga + (1 - 0) * gn) + h + c0)
    (H1 : R ≤ ((1/4) * g0a + (1 - 1/4) * g0n - (1/4) * mm) * Y + ((1/4) * ga + (1 - 1/4) * gn) + h + (ca + cn))
    (H3 : R ≤ ((3/4) * g0a + (1 - 3/4) * g0n - (1/4) * mm) * Y + ((3/4) * ga + (1 - 3/4) * gn) + h + (ca + cn))
    (H4 : R ≤ (1 * g0a + (1 - 1) * g0n - 0 * mm) * Y + (1 * ga + (1 - 1) * gn) + h + c4)
    (h4 : c4 = ca) {cact : ℝ} (mid : 0 < a → a < 1 → cact = ca + cn) (e0 : a = 0 → c0 ≤ cact)
    (e1 : a = 1 → ca ≤ cact) :
    R ≤ (a * g0a + (1 - a) * g0n - a * (1 - a) * mm) * Y + (a * ga + (1 - a) * gn) + h + cact := by
  have mY : 0 ≤ mm * Y := mul_nonneg hm hY
  rcases a0.eq_or_lt with z | z
  · subst z
    have := e0 rfl
    have e : (0 * g0a + (1 - 0) * g0n - 0 * (1 - 0) * mm) * Y + (0 * ga + (1 - 0) * gn) + h + cact
        = ((0 * g0a + (1 - 0) * g0n - 0 * mm) * Y + (0 * ga + (1 - 0) * gn) + h + c0) + (cact - c0) := by ring
    rw [e]; linarith
  rcases a1.eq_or_lt with o | o
  · subst o
    have := e1 rfl
    have e : (1 * g0a + (1 - 1) * g0n - 1 * (1 - 1) * mm) * Y + (1 * ga + (1 - 1) * gn) + h + cact
        = ((1 * g0a + (1 - 1) * g0n - 0 * mm) * Y + (1 * ga + (1 - 1) * gn) + h + c4) + (cact - c4) := by ring
    rw [e]; linarith
  rw [mid z o]
  rcases le_total a (1/4) with q1 | q1
  · -- between 0 and 1/4
    have t0 : 0 ≤ 4 * a := by linarith
    have t1 : 0 ≤ 1 - 4 * a := by linarith
    have s := add_le_add (mul_le_mul_of_nonneg_left H0 t1) (mul_le_mul_of_nonneg_left H1 t0)
    have r : (1 - 4 * a) * R + 4 * a * R = R := by ring
    rw [r] at s
    refine s.trans ?_
    have key : 0 ≤ a * a * (mm * Y) + (1 - 4 * a) * (cn + ca - c0) :=
      add_nonneg (mul_nonneg (mul_self_nonneg _) mY) (mul_nonneg t1 (by linarith))
    nlinarith [key]
  rcases le_total a (3/4) with q3 | q3
  · have t0 : 0 ≤ 2 * a - 1/2 := by linarith
    have t1 : 0 ≤ 3/2 - 2 * a := by linarith
    have s := add_le_add (mul_le_mul_of_nonneg_left H1 t1) (mul_le_mul_of_nonneg_left H3 t0)
    have r : (3/2 - 2 * a) * R + (2 * a - 1/2) * R = R := by ring
    rw [r] at s
    refine s.trans ?_
    have key : 0 ≤ (1/2 - a) * (1/2 - a) * (mm * Y) := mul_nonneg (mul_self_nonneg _) mY
    nlinarith [key]
  · have t0 : 0 ≤ 4 * a - 3 := by linarith
    have t1 : 0 ≤ 4 - 4 * a := by linarith
    have s := add_le_add (mul_le_mul_of_nonneg_left H3 t1) (mul_le_mul_of_nonneg_left H4 t0)
    have r : (4 - 4 * a) * R + (4 * a - 3) * R = R := by ring
    rw [r] at s
    refine s.trans ?_
    subst h4
    have key : 0 ≤ (1 - a) * (1 - a) * (mm * Y) + (4 * a - 3) * cn :=
      add_nonneg (mul_nonneg (mul_self_nonneg _) mY) (mul_nonneg t0 hcn)
    nlinarith [key]

lemma m_nonneg (h : Base D m l cc ss B) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ qq l) : 0 ≤ m y := by
  have := h.m_psd y y0 y1 1 0
  simpa [qf, ip] using this

lemma v0 (h : Base D m l cc ss B) : (1 - qq l) * qf D.B (eL 2 true) ≤ D.K := by
  have hl := h.l_pos
  have e : eL 2 true = ![(1:ℝ), 1] := by funext i; fin_cases i <;> simp [eL]
  rw [e, h.hB, h.hK]
  have q0 : 0 < qq l := by unfold qq; positivity
  have q1 : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
  have t : 0 < 1 - qq l := by linarith
  have e2 : (1 - qq l) * (1 / (1 - qq l) * 1 ^ 2 - ss * (1 * 1) + cc / qq l * 1 ^ 2)
      = 1 + cc / l - ss * (1 - qq l) := by
    have : (1 - qq l) / qq l = 1 / l := by
      unfold qq; have : (0:ℝ) < 1 + l := by linarith
      field_simp; ring
    calc (1 - qq l) * (1 / (1 - qq l) * 1 ^ 2 - ss * (1 * 1) + cc / qq l * 1 ^ 2)
        = (1 - qq l) / (1 - qq l) + cc * ((1 - qq l) / qq l) - ss * (1 - qq l) := by ring
      _ = 1 + cc / l - ss * (1 - qq l) := by rw [div_self t.ne', this]; ring
  rw [e2]; linarith [h.B_nonneg]

/-! ## The prices -/

/-- The data of 5.L: the price of a group at one kind of edge is `g⁰Y + g·w + wᵀHw/Y + c`. -/
def prices (D : Data) : Prices where
  B := D.B
  K := D.K
  L k y Y w := quadPrice (D.g0 k y) (D.g k y) (D.H k y) (D.c k y) Y w
  θA := D.θA
  θN := D.θN

/-- A single child hands over the price of its group of one. -/
lemma price_single (hl : 0 < l) (k : Kind) (x Y : ℝ) (z : Fin 2 → ℝ) :
    (prices D).L k x (etaY l Y) (rY l Y • z) = D.G k x (etaY l Y) z := by
  have h : 0 < rhoY l Y := mul_pos hl (Real.exp_pos _)
  have h1 : 0 < 1 + rhoY l Y := by linarith
  have s0 : etaY l Y ≠ 0 := (Real.log_pos (by linarith)).ne'
  have er : 1 - Real.exp (-etaY l Y) = rY l Y := by
    unfold etaY rY
    rw [Real.exp_neg, Real.exp_log h1]; field_simp; ring
  have i : ip (D.g k x) (rY l Y • z) = rY l Y * ip (D.g k x) z := by
    simp only [ip, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  have j : qf (D.H k x) (rY l Y • z) = rY l Y ^ 2 * qf (D.H k x) z := by
    simp only [qf, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  show quadPrice (D.g0 k x) (D.g k x) (D.H k x) (D.c k x) (etaY l Y) (rY l Y • z) = _
  rw [quadPrice_of_ne _ s0, i, j]
  unfold Data.G
  rw [er]; ring

/-- The price of a non-empty group is `price` plus `c`, once. -/
lemma price_group (k : Kind) (y : ℝ) {Y : ℝ} (hY : Y ≠ 0) (w : Fin 2 → ℝ) :
    (prices D).L k y Y w = price D k y Y w + D.c k y :=
  quadPrice_of_ne w hY

lemma price_empty (k : Kind) (y : ℝ) (w : Fin 2 → ℝ) : (prices D).L k y 0 w = 0 := quadPrice_zero w

/-- **The two groups and the four shares.**  If a number `R` is below the merged price at the four shares (with the
constants shown), it is below the sum of the prices of the two groups.  `hz`: at share `0` the constant `c0` may be
`c_NA + c_NN` only if the share `0` itself does not occur. -/
lemma shares (h : Base D m l cc ss B) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ qq l) {YA YN : ℝ} (hA : 0 ≤ YA)
    (hN : 0 ≤ YN) (hS : 0 < YA + YN) (wA wN : Fin 2 → ℝ) (hwA : YA = 0 → wA = 0) (hwN : YN = 0 → wN = 0)
    {R c0 : ℝ} (hc0 : c0 ≤ D.c .NA y + D.c .NN y) (hz : YA = 0 → c0 ≤ D.c .NN y)
    (H0 : R ≤ mprice D m 0 0 y (YA + YN) (wA + wN) + c0)
    (H1 : R ≤ mprice D m (1/4) (1/4) y (YA + YN) (wA + wN) + (D.c .NA y + D.c .NN y))
    (H3 : R ≤ mprice D m (3/4) (1/4) y (YA + YN) (wA + wN) + (D.c .NA y + D.c .NN y))
    (H4 : R ≤ mprice D m 1 0 y (YA + YN) (wA + wN) + D.c .NA y) :
    R ≤ (prices D).L .NA y YA wA + (prices D).L .NN y YN wN := by
  have cN := h.c_nonneg .NN y y0 y1
  have cA := h.c_nonneg .NA y y0 y1
  rcases hA.eq_or_lt with zA | zA
  · -- no child in `A`: share `0`
    have hz' := hz zA.symm
    have zN : 0 < YN := by linarith
    rw [hwA zA.symm, ← zA, zero_add, zero_add] at H0
    rw [← zA, price_empty, zero_add, price_group _ _ zN.ne']
    have e : mprice D m 0 0 y YN wN = price D .NN y YN wN := by
      unfold mprice price; ring
    linarith [e]
  rcases hN.eq_or_lt with zN | zN
  · -- no child outside `A`: share `1`
    rw [hwN zN.symm, ← zN, add_zero, add_zero] at H4
    rw [← zN, price_empty, add_zero, price_group _ _ zA.ne']
    have e : mprice D m 1 0 y YA wA = price D .NA y YA wA := by
      unfold mprice price; rw [h.hH y]; ring
    linarith [e]
  -- both groups
  rw [price_group _ _ zA.ne', price_group _ _ zN.ne']
  have M := merge h y0 y1 zA zN wA wN
  have a0 : 0 < YA / (YA + YN) := div_pos zA hS
  have a1 : YA / (YA + YN) < 1 := (div_lt_one hS).2 (by linarith)
  have I : R ≤ mprice D m (YA / (YA + YN)) (YA / (YA + YN) * (1 - YA / (YA + YN))) y (YA + YN) (wA + wN)
      + (D.c .NA y + D.c .NN y) := by
    unfold mprice at H0 H1 H3 H4 ⊢
    exact interp (cn := D.c .NN y) (ca := D.c .NA y) (c0 := c0) (c4 := D.c .NA y)
      (cact := D.c .NA y + D.c .NN y) hS.le (m_nonneg h y0 y1) a0.le a1.le (by linarith) (by linarith) cN cA
      H0 H1 H3 H4 rfl (fun _ _ => rfl) (fun z => absurd z a0.ne') (fun z => absurd z a1.ne)
  linarith

/-! ## The conditions of 5.L -/

/-- `W1`, `W1z`, `W2`, `W3` give (V0) to (V3) for the prices of the data, and (sub) is Cauchy-Schwarz. -/
theorem prices_ok (h : Base D m l cc ss B) (h1 : W1 D l) (h1z : W1z D l) (h2 : W2 D m l) (h3 : W3 D m l) :
    (prices D).OK l := by
  have hl := h.l_pos
  -- (V1) with a child, at either end
  have one : ∀ (Y x : ℝ) (w : Fin 2 → ℝ), 0 < Y → 0 ≤ x → x ≤ xmax l Y → ∀ mm,
      (mm = D.θA (pY l x Y) ∨ mm = D.K - D.θN x) →
      (prices D).L .NA x (etaY l Y) (rY l Y • (eL 2 true - w)) ≤
        mm * pY l x Y - pY l x Y * (1 - rY l Y) * qf D.B (eL 2 true - w) + (prices D).L .AN (pY l x Y) Y w := by
    intro Y x w hY hx hx' mm hmm
    rw [price_single hl, price_group _ _ hY.ne']
    exact h1 Y x w hY hx hx' mm hmm
  refine ⟨h.θN_nonneg, fun k y => quadPrice_zero _, ?_, v0 h, ?_, ?_, ?_⟩
  · -- (sub)
    intro k y y0 y1 Y Y' w w' hY hY'
    exact quadPrice_add_le w w' (h.H_psd k y y0 y1) (h.c_nonneg k y y0 y1) hY hY'
  · -- (V1)
    intro Y hY x w hw hx hx'
    show (prices D).L .NA x (etaY l Y) (rY l Y • (eL 2 true - w)) ≤
      (if 0 < Y then min (D.θA (pY l x Y)) (D.K - D.θN x) else D.K - D.θN x) * pY l x Y
        - pY l x Y * (1 - rY l Y) * qf D.B (eL 2 true - w) + (prices D).L .AN (pY l x Y) Y w
    split_ifs with h0
    · rcases min_choice (D.θA (pY l x Y)) (D.K - D.θN x) with e | e <;> rw [e]
      exacts [one Y x w h0 hx hx' _ (.inl rfl), one Y x w h0 hx hx' _ (.inr rfl)]
    · have z : Y = 0 := le_antisymm (not_lt.1 h0) hY
      subst z
      rw [hw rfl, sub_zero, price_empty, add_zero, price_single hl]
      exact h1z x hx hx'
  · -- (V2)
    intro YA YN hA hN x wA wN hwA hwN hx hx' zA
    have p := pY_range hl (add_nonneg hA hN) hx hx'
    have hS : 0 < YA + YN := by linarith
    have H0 := h2.a0 _ x (wA + wN) hS hx hx'
    have H1 := h2.a1 _ x (wA + wN) hS hx hx'
    have H3 := h2.a3 _ x (wA + wN) hS hx hx'
    have H4 := h2.a4 _ x (wA + wN) hS hx hx'
    have e : eL 2 false - wA - wN = eL 2 false - (wA + wN) := by abel
    unfold Disp.Prices.lhs2
    show (prices D).L .NN x (etaY l (YA + YN)) (rY l (YA + YN) • (eL 2 false - wA - wN)) ≤
        D.θN (pY l x (YA + YN)) * pY l x (YA + YN)
          - pY l x (YA + YN) * (1 - rY l (YA + YN)) * qf D.B (eL 2 false - wA - wN)
          + (prices D).L .NA (pY l x (YA + YN)) YA wA + (prices D).L .NN (pY l x (YA + YN)) YN wN ∧
      (x = 0 → 0 ≤ D.θN (pY l x (YA + YN)) * pY l x (YA + YN)
          - pY l x (YA + YN) * (1 - rY l (YA + YN)) * qf D.B (eL 2 false - wA - wN)
          + (prices D).L .NA (pY l x (YA + YN)) YA wA + (prices D).L .NN (pY l x (YA + YN)) YN wN)
    rw [e, price_single hl]
    set Y := YA + YN with hY
    set p' := pY l x Y with hp'
    have key : ∀ R : ℝ, R ≤ rhs2 D m l 0 0 (D.c .NA p' + D.c .NN p') x Y (wA + wN) →
        R ≤ rhs2 D m l (1/4) (1/4) (D.c .NA p' + D.c .NN p') x Y (wA + wN) →
        R ≤ rhs2 D m l (3/4) (1/4) (D.c .NA p' + D.c .NN p') x Y (wA + wN) →
        R ≤ rhs2 D m l 1 0 (D.c .NA p') x Y (wA + wN) →
        R ≤ D.θN p' * p' - p' * (1 - rY l Y) * qf D.B (eL 2 false - (wA + wN))
          + (prices D).L .NA p' YA wA + (prices D).L .NN p' YN wN := by
      intro R k0 k1 k3 k4
      unfold rhs2 at k0 k1 k3 k4
      rw [← hp'] at k0 k1 k3 k4
      have S := shares (cc := cc) (ss := ss) h p.1.le p.2 hA hN hS wA wN hwA hwN
        (R := R - (D.θN p' * p' - p' * (1 - rY l Y) * qf D.B (eL 2 false - (wA + wN))))
        (c0 := D.c .NA p' + D.c .NN p') le_rfl (fun z => absurd z zA.ne') (by rw [← hY]; linarith)
        (by rw [← hY]; linarith) (by rw [← hY]; linarith) (by rw [← hY]; linarith)
      linarith
    exact ⟨key _ H0.1 H1.1 H3.1 H4.1, fun z => key _ (H0.2 z) (H1.2 z) (H3.2 z) (H4.2 z)⟩
  · -- (V3)
    intro YA YN hA hN hS x wA wN hwA hwN hx hx' g hg
    have p := pY_range hl (add_nonneg hA hN) hx hx'
    have e : eL 2 false - wA - wN = eL 2 false - (wA + wN) := by abel
    rw [e, price_single hl]
    set Y := YA + YN with hY
    set p' := pY l x Y with hp'
    show D.G .AN x (etaY l Y) (eL 2 false - (wA + wN)) ≤
      (D.K - D.θA x) * (p' - g) + D.θN p' * g - p' * (1 - rY l Y) * qf D.B (eL 2 false - (wA + wN))
        + (prices D).L .NA p' YA wA + (prices D).L .NN p' YN wN
    have H0 := h3.a0 Y x (wA + wN) hS hx hx' g hg
    have H1 := h3.a1 Y x (wA + wN) hS hx hx' g hg
    have H3 := h3.a3 Y x (wA + wN) hS hx hx' g hg
    have H4 := h3.a4 Y x (wA + wN) hS hx hx' g hg
    rw [← hp'] at H0 H1 H3 H4
    have S := shares (cc := cc) (ss := ss) h p.1.le p.2 hA hN hS wA wN hwA hwN
      (R := D.G .AN x (etaY l Y) (eL 2 false - (wA + wN)) - ((D.K - D.θA x) * (p' - g) + D.θN p' * g
        - p' * (1 - rY l Y) * qf D.B (eL 2 false - (wA + wN))))
      (c0 := D.c .NN p') (le_add_of_nonneg_left (h.c_nonneg .NA p' p.1.le p.2))
      (fun _ => le_rfl) (by rw [← hY]; linarith) (by rw [← hY]; linarith)
      (by rw [← hY]; linarith) (by rw [← hY]; linarith)
    linarith

end FPL.Disp.Mixed

/-! ## The theorem -/

namespace FPL.Disp.Mixed
open FPL FPL.Disp.Prices

/-- **[5.M] Two labels.**  If the data satisfy (W1), (W1z), (W2), (W3) at `l`, then `θ + cc ω + ss R ≤ B` for every
forest with a vertex and every heaviest independent set.  The conclusion of 5.L, with the identities (E2.1). -/
theorem _root_.FPL.Disp.mixed_of_cond {V : Type} [Fintype V] {D : Mixed.Data} {m : ℝ → ℝ} {l cc ss B : ℝ} (h : Base D m l cc ss B)
    (h1 : W1 D l) (h1z : W1z D l) (h2 : W2 D m l) (h3 : W3 D m l) (G : SimpleGraph V) (hG : G.IsAcyclic)
    (hn : 0 < Fintype.card V) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A + cc * omega G l A + ss * RR G l A ≤ B := by
  have hl := h.l_pos
  obtain ⟨-, hW, -⟩ := FPL.Coins.s3_pos G hn hl A hA
  have v := var_le (prices D) hl (prices_ok h h1 h1z h2 h3) (1 / (1 - qq l)) (-ss) (cc / qq l)
    (fun b a => by show qf D.B _ = _; rw [h.hB]; ring) G hG A hA
  obtain ⟨-, e1, e2, e3, -⟩ := FPL.Coins.e3_1 G hn hl A hA
  have hb := FPL.Coins.s3_1b G hl A hA.1
  have hq : 0 < qq l := by unfold qq; positivity
  have ht : 0 < 1 - qq l := by
    have : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
    linarith
  have hl' : cc / l = cc * (1 - qq l) / qq l := by
    have : (0:ℝ) < 1 + l := by linarith
    unfold qq; field_simp; ring
  have eK : (prices D).K = 1 + B + cc / l - ss * (1 - qq l) := h.hK
  rw [e1, e2, e3, eK, hl'] at v
  have h4 : qq l * XA G l A = wt G l A := hb.symm
  have key : 1 / (1 - qq l) * ((1 + theta G l A) * ((1 - qq l) * wt G l A)) +
      -ss * ((1 - qq l) * wt G l A - qq l * XA G l A * RR G l A) +
      cc / qq l * ((1 - qq l) * wt G l A + qq l ^ 2 * XA G l A * omega G l A) -
      (1 + B + cc * (1 - qq l) / qq l - ss * (1 - qq l)) * wt G l A =
      wt G l A * (theta G l A + cc * omega G l A + ss * RR G l A - B) := by
    rw [← h4]; field_simp; ring
  have h5 : wt G l A * (theta G l A + cc * omega G l A + ss * RR G l A - B) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right h5 hW]

end FPL.Disp.Mixed

#print axioms FPL.Disp.mixed_of_cond
