import FPL.Disp.Prices
import FPL.HardCore.Rooting
import FPL.Coins.Variance

/-!
# 5.1: the corollary of 5.L with one number per vertex

`FPL.Disp.var_two_le`: a bound `Var(a · n_A + b · n_N) ≤ K · W`, where `n_A = |S ∩ A|`, `n_N = |S \ A|`,
`W = ∑_{v ∈ A} p_v`, for a heaviest independent set `A` of a forest.  The data are three functions for each label of
the parent (`g0`, `g`, `H`) and two weights (`θA`, `θN`); the message of a child is a number `w`.  The conditions `W1`
to `W3` involve one number `Y ≥ 0`, one number `x` and one number `w`.  `b = 1, a = 1` is the variance of `|S|`;
`a = 1, b = 0` is the variance of `n_A` (the width).

The proof is 5.L (`FPL.Disp.var_le`): the form is `φ(ζ)²` and the price of a group of children is `price` at the number
`φ(w)`, where `φ(ζ) = b ζ₀ + (a-b) ζ₁`.  So a child hands one number to its parent.

S is claimed, not established.
-/

open Finset
open scoped Classical

noncomputable section

namespace FPL.Disp.Joint

open FPL FPL.Disp.Prices

/-- The data: for the label `L` of the parent (`true`: parent in `A`) three functions, and two weights. -/
structure Data where
  g0 : Bool → ℝ → ℝ
  g : Bool → ℝ → ℝ
  H : Bool → ℝ → ℝ
  θA : ℝ → ℝ
  θN : ℝ → ℝ

variable (D : Data) (l K a b : ℝ)

/-- What a child costs: `L` label of the parent, `x` occupation of the parent, `s = η`, `r`, `z` its coefficient. -/
def msg (L : Bool) (x s r z : ℝ) : ℝ := D.g0 L x * s + D.g L x * (r * z) + D.H L x * ((r * z) ^ 2 / s)

/-- What a group of children with `∑ η = Y`, `∑ r z = w` costs at least. -/
def price (L : Bool) (y Y w : ℝ) : ℝ := D.g0 L y * Y + D.g L y * w + D.H L y * (w ^ 2 / Y)

/-- Signs. -/
structure Side : Prop where
  K_pos : 0 < K
  H_nonneg : ∀ L y, 0 ≤ y → y ≤ qq l → 0 ≤ D.H L y
  θN_nonneg : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ D.θN y
  root : (1 - qq l) * a ^ 2 ≤ K

/-- A vertex of `A` below a parent outside `A`. -/
def W1 : Prop := ∀ Y x w : ℝ, 0 ≤ Y → (Y = 0 → w = 0) → 0 ≤ x → x ≤ xmax l Y → ∀ m,
  (m = D.θA (pY l x Y) ∨ m = K - D.θN x) →
  msg D false x (etaY l Y) (rY l Y) (a - w) ≤
    m * pY l x Y - pY l x Y * (1 - rY l Y) * (a - w) ^ 2 + price D true (pY l x Y) Y w

/-- The right side for a vertex outside `A` below a parent outside `A`. -/
def rhs2 (x Y w : ℝ) : ℝ :=
  D.θN (pY l x Y) * pY l x Y - pY l x Y * (1 - rY l Y) * (b - w) ^ 2 + price D false (pY l x Y) Y w

/-- A vertex outside `A` below a parent outside `A` (and `x = 0`: a root). -/
def W2 : Prop := ∀ Y x w : ℝ, 0 ≤ Y → (Y = 0 → w = 0) → 0 ≤ x → x ≤ xmax l Y →
  msg D false x (etaY l Y) (rY l Y) (b - w) ≤ rhs2 D l b x Y w ∧ (x = 0 → 0 ≤ rhs2 D l b x Y w)

/-- A vertex outside `A` below a parent in `A`. -/
def W3 : Prop := ∀ Y x w : ℝ, 0 ≤ Y → (Y = 0 → w = 0) → 0 ≤ x → x ≤ xmax l Y → ∀ g : ℝ,
  (g = 0 ∨ g = pY l x Y) →
  msg D true x (etaY l Y) (rY l Y) (b - w) ≤
    (K - D.θA x) * (pY l x Y - g) + D.θN (pY l x Y) * g
      - pY l x Y * (1 - rY l Y) * (b - w) ^ 2 + price D false (pY l x Y) Y w

variable {D l K a b}

lemma pY_range (hl : 0 < l) {x Y : ℝ} (hY : 0 ≤ Y) (hx : 0 ≤ x) (hx' : x ≤ xmax l Y) :
    0 ≤ pY l x Y ∧ pY l x Y ≤ qq l :=
  ⟨(FPL.Disp.pY_range hl hY hx hx').1.le, (FPL.Disp.pY_range hl hY hx hx').2⟩

/-! ## The prices -/

/-- The coefficients of the statistic in `(|S|, n_A)`: `a n_A + b n_N = b |S| + (a - b) n_A`. -/
def vec (a b : ℝ) : Fin 2 → ℝ := ![b, a - b]

/-- The label of the parent. -/
def par : Kind → Bool
  | .AN => true
  | .NA => false
  | .NN => false

/-- The data of 5.L: the form `φ(ζ)²`, and for each kind of edge the price of the scalar data at `φ(w)`. -/
def prices (D : Data) (K a b : ℝ) : Prices where
  B := fun i j => vec a b i * vec a b j
  K := K
  L k y Y w := price D (par k) y Y (ip (vec a b) w)
  θA := D.θA
  θN := D.θN

lemma qf_vec (z : Fin 2 → ℝ) : qf (prices D K a b).B z = ip (vec a b) z ^ 2 := by
  simp only [prices, qf, ip, Fin.sum_univ_two]; ring

lemma ip_vec (z : Fin 2 → ℝ) : ip (vec a b) z = b * z 0 + (a - b) * z 1 := by
  simp [ip, vec, Fin.sum_univ_two]

lemma ip_eA (w : Fin 2 → ℝ) : ip (vec a b) (eL 2 true - w) = a - ip (vec a b) w := by
  simp [ip_vec, eL]; ring

lemma ip_eNN (wA wN : Fin 2 → ℝ) :
    ip (vec a b) (eL 2 false - wA - wN) = b - (ip (vec a b) wA + ip (vec a b) wN) := by
  simp [ip_vec, eL]; ring

lemma ip_smulv (r : ℝ) (w : Fin 2 → ℝ) : ip (vec a b) (r • w) = r * ip (vec a b) w := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring

/-- The conditions `W1` to `W3` are (V0) to (V3) for these prices. -/
theorem prices_ok (hl : 0 < l) (hS : Side D l K a) (h1 : W1 D l K a) (h2 : W2 D l b) (h3 : W3 D l K b) :
    (prices D K a b).OK l := by
  have z : ip (vec a b) 0 = 0 := by simp [ip]
  -- a single child is a group of one
  have one : ∀ (L : Bool) (x s r : ℝ) (w : Fin 2 → ℝ),
      price D L x s (ip (vec a b) (r • w)) = msg D L x s r (ip (vec a b) w) := fun L x s r w => by
    rw [ip_smulv]; rfl
  -- the two groups of children of a vertex outside `A` may be added into one
  have two : ∀ {x YA YN : ℝ}, 0 ≤ YA → 0 ≤ YN → 0 ≤ x → x ≤ xmax l (YA + YN) → ∀ (wA wN : Fin 2 → ℝ),
      (YA = 0 → wA = 0) → (YN = 0 → wN = 0) →
      price D false (pY l x (YA + YN)) (YA + YN) (ip (vec a b) wA + ip (vec a b) wN) ≤
        price D false (pY l x (YA + YN)) YA (ip (vec a b) wA)
          + price D false (pY l x (YA + YN)) YN (ip (vec a b) wN) := by
    intro x YA YN hA hN hx hx' wA wN hwA hwN
    have p := FPL.Disp.pY_range hl (add_nonneg hA hN) hx hx'
    exact FPL.Disp.price_add (D.g0 false) (D.g false) (D.H false) (hS.H_nonneg false _ p.1.le p.2) hA hN _ _
      (fun h => by rw [hwA h, z]) (fun h => by rw [hwN h, z])
  have sum_zero : ∀ {YA YN : ℝ}, 0 ≤ YA → 0 ≤ YN → ∀ (wA wN : Fin 2 → ℝ), (YA = 0 → wA = 0) → (YN = 0 → wN = 0) →
      YA + YN = 0 → ip (vec a b) wA + ip (vec a b) wN = 0 := by
    intro YA YN hA hN wA wN hwA hwN h
    rw [hwA (by linarith), hwN (by linarith), z, add_zero]
  refine ⟨hS.θN_nonneg, fun k y => by simp [prices, price, z], ?_, ?_, ?_, ?_, ?_⟩
  · -- (sub)
    intro k y y0 y1 Y Y' w w' hY hY'
    have i : ip (vec a b) (w + w') = ip (vec a b) w + ip (vec a b) w' := by
      simp only [ip, Pi.add_apply, Fin.sum_univ_two]; ring
    show price D (par k) y (Y + Y') (ip (vec a b) (w + w')) ≤ price D (par k) y Y _ + price D (par k) y Y' _
    rw [i]
    exact FPL.Disp.price_add (D.g0 (par k)) (D.g (par k)) (D.H (par k)) (hS.H_nonneg _ y y0 y1) hY.le hY'.le _ _
      (fun h => absurd h hY.ne') (fun h => absurd h hY'.ne')
  · -- (V0)
    have e : ip (vec a b) (eL 2 true) = a := by simp [ip_vec, eL]
    rw [qf_vec, e]; exact hS.root
  · -- (V1)
    intro Y hY x w hw hx hx'
    have h := h1 Y x (ip (vec a b) w) hY (fun h0 => by rw [hw h0, z]) hx hx'
    show price D false x (etaY l Y) (ip (vec a b) (rY l Y • (eL 2 true - w))) ≤
      (if 0 < Y then min (D.θA (pY l x Y)) (K - D.θN x) else K - D.θN x) * pY l x Y
        - pY l x Y * (1 - rY l Y) * qf (prices D K a b).B (eL 2 true - w) + price D true (pY l x Y) Y (ip (vec a b) w)
    rw [one, qf_vec, ip_eA]
    split_ifs
    · rcases min_choice (D.θA (pY l x Y)) (K - D.θN x) with e | e <;> rw [e]
      exacts [h _ (.inl rfl), h _ (.inr rfl)]
    · exact h _ (.inr rfl)
  · -- (V2)
    intro YA YN hA hN x wA wN hwA hwN hx hx' _
    have h := h2 _ x _ (add_nonneg hA hN) (sum_zero hA hN wA wN hwA hwN) hx hx'
    have t := two hA hN hx hx' wA wN hwA hwN
    have le : rhs2 D l b x (YA + YN) (ip (vec a b) wA + ip (vec a b) wN) ≤ (prices D K a b).lhs2 l x YA YN wA wN := by
      unfold rhs2 Disp.Prices.lhs2
      rw [qf_vec, ip_eNN]
      show _ ≤ D.θN _ * _ - _ + price D false _ YA (ip (vec a b) wA) + price D false _ YN (ip (vec a b) wN)
      linarith
    refine ⟨?_, fun h0 => (h.2 h0).trans le⟩
    show price D false x (etaY l (YA + YN)) (ip (vec a b) (rY l (YA + YN) • (eL 2 false - wA - wN))) ≤ _
    rw [one, ip_eNN]
    exact h.1.trans le
  · -- (V3)
    intro YA YN hA hN _ x wA wN hwA hwN hx hx' g hg
    have t := two hA hN hx hx' wA wN hwA hwN
    have w0 := sum_zero hA hN wA wN hwA hwN
    have c := h3 _ x _ (add_nonneg hA hN) w0 hx hx' g hg
    show price D true x (etaY l (YA + YN)) (ip (vec a b) (rY l (YA + YN) • (eL 2 false - wA - wN))) ≤
      (K - D.θA x) * (pY l x (YA + YN) - g) + D.θN (pY l x (YA + YN)) * g
        - pY l x (YA + YN) * (1 - rY l (YA + YN)) * qf (prices D K a b).B (eL 2 false - wA - wN)
        + price D false (pY l x (YA + YN)) YA (ip (vec a b) wA)
        + price D false (pY l x (YA + YN)) YN (ip (vec a b) wN)
    rw [one, qf_vec, ip_eNN]
    linarith

end FPL.Disp.Joint

/-! ## The theorem -/

namespace FPL.Disp.Joint
open FPL

/-- **[5.M, rank one] Variance of a two-valued statistic.** `a` is the value on `A`, `b` the value off `A`:
`Var(a n_A + b n_N) ≤ K W`, written with `n_N = |S| - n_A`. -/
theorem _root_.FPL.Disp.var_two_le {V : Type} [Fintype V] {D : Data} {l K a b : ℝ} (hl : 0 < l) (hS : Side D l K a)
    (h1 : W1 D l K a) (h2 : W2 D l b) (h3 : W3 D l K b) (G : SimpleGraph V) (hG : G.IsAcyclic)
    (A : Finset V) (hA : Heaviest G l A) :
    b ^ 2 * var (hc G l) szS + 2 * b * (a - b) * cov (hc G l) (nA A) szS
      + (a - b) ^ 2 * var (hc G l) (nA A) ≤ K * wt G l A :=
  var_le (prices D K a b) hl (prices_ok hl hS h1 h2 h3) _ _ _
    (fun s n => by
      rw [qf_vec, ip_vec]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring) G hG A hA

end FPL.Disp.Joint

#print axioms FPL.Disp.var_two_le
