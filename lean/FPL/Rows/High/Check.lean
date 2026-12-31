import FPL.Rows.High.Form
/-!
# The rows from activity `1/4` on: the checker of a row and its soundness (7.2), the cover by a list (7.3)

S is **claimed, not established**.  No data in this file.

A row that starts at `X_a` is **valid on `[l₀, l₁]`** for a budget `B` and a region `R` if `H < G` at every point
`(λ, X)` of the region with `l₀ ≤ λ ≤ l₁`, `X_a ≤ X ≤ X_b`, and every integer point `(m, d)`.

The checker halves `[q(l₀), q(l₁)]`.  On a part it takes the worst values of `κ`, `B(λ)`, `a(q)`, `c(q)`, cuts
`[X_a, X_b]` with the region of the part, takes a number `T` above the cost at the two ends (the cost is convex in
`X`), and tests `G ≥ T` on the whole part with the checker of `FPL/Rows/Check.lean`.
-/
open Finset
open scoped Classical
set_option maxRecDepth 20000

namespace FPL.Rows.High
open FPL FPL.Rows.Dual

/-- **A valid row** on `[l₀, l₁]`, from `X_a` on. -/
def Valid (B : Bud) (R : Box) (l0 l1 : ℚ) (Xa : ℚ) (r : Row) : Prop :=
  0 ≤ r.v ∧ 0 ≤ r.J ∧ 0 ≤ r.b ∧ ∀ l X : ℝ, (l0 : ℝ) ≤ l → l ≤ l1 → (Xa : ℝ) ≤ X → X ≤ r.Xb → Reg R l X →
    ∀ (m : ℕ) (d : ℤ), H B r l X < G B r (qq l) m d

/-! ## Rounding and the numbers of a part -/

/-- `λ = q/(1-q)`. -/
def lam (q : ℚ) : ℚ := q / (1 - q)
/-- `q = λ/(1+λ)`. -/
def qa (l : ℚ) : ℚ := l / (1 + l)
def dn20 (x : ℚ) : ℚ := ⌊x * 2 ^ 20⌋ / 2 ^ 20
def up20 (x : ℚ) : ℚ := ⌈x * 2 ^ 20⌉ / 2 ^ 20

/-- The largest `k + j` with `p (k + j)`, `j < 2^b`, built bit by bit (not trusted). -/
def bits (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, k => k
  | b + 1, k => bits p b (if p (k + 2 ^ b) then k + 2 ^ b else k)

/-- The six numbers of `FPL.Vac.pieceOK` on `[lo, hi]`, computed: the two bounds of `(√(1+q²+2q³) - 1)/q` to `2^-20`,
and partial sums of the logarithm series.  Not trusted: `FPL.Vac.pieceOK` tests them. -/
def autoPiece (lo hi : ℚ) : Vac.VPiece :=
  ⟨hi, (bits (fun k => decide (2 * (k / 2 ^ 20 : ℚ) ≤ 2 * lo ^ 2 + (1 - (k / 2 ^ 20 : ℚ) ^ 2) * lo)) 20 0 : ℚ) / 2 ^ 20,
    ((bits (fun k => !decide (2 * hi ^ 2 + (1 - (k / 2 ^ 20 : ℚ) ^ 2) * hi ≤ 2 * (k / 2 ^ 20 : ℚ))) 20 0 : ℚ) + 1)
      / 2 ^ 20,
    2 * Vac.ser (lo / (2 + lo)) 4,
    2 * (Vac.ser (hi / (2 + hi)) 4 + (hi / (2 + hi)) ^ 9 / (1 - (hi / (2 + hi)) ^ 2)),
    2 * Vac.ser (lo / (2 - lo)) 8⟩

/-- The lower bound of `a(q)` on `[q₁, q₂]`. -/
def aLow (q1 q2 : ℚ) : ℚ :=
  let p := autoPiece q1 q2
  dn20 ((1 - q2 ^ 2) * (1 + p.lam0) * p.Lq)
/-- The lower bound of `c(q)` on `[q₁, q₂]`. -/
def cLow (q1 q2 : ℚ) : ℚ :=
  let p := autoPiece q1 q2
  dn20 (p.Lq - (1 - q1) * (1 + p.lam1) * (2 * p.Uq - p.M / (1 + q2)))

/-- `κ = q(1-q)`. -/
def kq (q : ℚ) : ℚ := q * (1 - q)
/-- The largest and the least `κ` on `[q₁, q₂]`. -/
def kHi (q1 q2 : ℚ) : ℚ := if q1 ≤ 1 / 2 ∧ 1 / 2 ≤ q2 then 1 / 4 else max (kq q1) (kq q2)
def kLo (q1 q2 : ℚ) : ℚ := min (kq q1) (kq q2)

/-- The least `W = qX` of the region on a part that starts at `q₁`. -/
def wLow (R : Box) (q1 : ℚ) : ℚ :=
  if 163 / 100 ≤ lam q1 then max R.w0 (2 / (3 * (84 / (100 * lam q1) - 31 / 100))) else R.w0

/-- The least and the largest `X` of the region on a part. -/
def lowX (R : Box) (q1 q2 : ℚ) : ℚ := dn20 (max (wLow R q1 / q2) (R.v0 / kHi q1 q2))
def highX (R : Box) (q1 q2 : ℚ) : ℚ := up20 (R.v1 / kLo q1 q2)

/-! ## The checker -/

/-- The form of a row for the checker of `FPL/Rows/`: `a = 1`, `χ`, `g₂ = g`, `b`, `τ = 1`, centre `X_b`. -/
def formR (B : Bud) (r : Row) : FQ := ⟨1, B.χ, B.g, r.b, 1, r.v, r.J, r.A, r.Λ, r.Xb⟩

/-- An upper bound of the cost at `X` on a part. -/
def Hup (B : Bud) (r : Row) (q1 q2 X : ℚ) : ℚ :=
  r.A * (X - r.Xb) + r.J * expUp (cLow q1 q2 + aLow q1 q2 * X)
    + kHi q1 q2 * (max (B.Bq (lam q1)) (B.Bq (lam q2)) * X + B.g * (X - r.Xb) ^ 2)
    + r.b * (B.Ω * X + (X - r.Xb) ^ 2)

/-- One part `[Q₁, Q₂]/2^30`: the row's interval misses the region there, or the test of the row passes with the worst
numbers. -/
def partOK (B : Bud) (R : Box) (r : Row) (Xa : ℚ) (Q1 Q2 : ℕ) : Bool :=
  let q1 : ℚ := Q1 / 2 ^ 30
  let q2 : ℚ := Q2 / 2 ^ 30
  let lo := max Xa (lowX R q1 q2)
  let hi := min r.Xb (highX R q1 q2)
  decide (0 < q1 ∧ q1 ≤ q2 ∧ q2 < 1 ∧ lam q2 ≤ 27 / 10 ∧ 0 ≤ Xa) &&
  (decide (hi < lo) ||
    let T := up20 (max (Hup B r q1 q2 lo) (Hup B r q1 q2 hi)) + 1 / 2 ^ 20
    decide (0 ≤ aLow q1 q2 ∧ 0 ≤ cLow q1 q2) && Vac.pieceOK q1 (autoPiece q1 q2) (aLow q1 q2) (cLow q1 q2) &&
      cellK (formR B r) T (1 / 2 ^ 20) (findM (formR B r) T Q1 Q2 14 (⌊r.Xb⌋.toNat) (⌊r.Xb⌋.toNat + 8192)) Q1 Q2)

/-- Halve up to `n` times. -/
def parts (B : Bud) (R : Box) (r : Row) (Xa : ℚ) : ℕ → ℕ → ℕ → Bool
  | 0, Q1, Q2 => partOK B R r Xa Q1 Q2
  | n + 1, Q1, Q2 => partOK B R r Xa Q1 Q2 ||
      (parts B R r Xa n Q1 ((Q1 + Q2) / 2) && parts B R r Xa n ((Q1 + Q2) / 2) Q2)

/-- **The checker of a row** on `[l₀, l₁]`. -/
def rowOK (B : Bud) (R : Box) (l0 l1 : ℚ) (Xa : ℚ) (r : Row) : Bool :=
  decide (0 ≤ r.v ∧ 0 ≤ r.J ∧ 0 ≤ r.b ∧ 0 ≤ l0) && B.ok &&
    parts B R r Xa 16 (⌊qa l0 * 2 ^ 30⌋.toNat) (⌈qa l1 * 2 ^ 30⌉.toNat)

/-! ## Soundness -/

lemma dn20_le (x : ℚ) : dn20 x ≤ x := by unfold dn20; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
lemma le_up20 (x : ℚ) : x ≤ up20 x := by unfold up20; rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _

lemma qa_cast (x : ℚ) : ((qa x : ℚ) : ℝ) = qq (x : ℝ) := by unfold qa qq; push_cast; ring
lemma qq_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : qq x ≤ qq y := by
  unfold qq; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
lemma lam_cast (q : ℚ) : ((lam q : ℚ) : ℝ) = q / (1 - q) := by unfold lam; push_cast; rfl
lemma lam_qq {l : ℝ} (hl : 0 < l) : qq l / (1 - qq l) = l := by
  unfold qq; have : 1 + l ≠ 0 := by linarith
  field_simp; ring
lemma lam_mono {x y : ℝ} (h : x ≤ y) (hy : y < 1) : x / (1 - x) ≤ y / (1 - y) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma Q1_le (l : ℚ) (h : 0 ≤ l) : (((⌊qa l * 2 ^ 30⌋.toNat : ℕ) : ℝ) / 2 ^ 30) ≤ (qa l : ℝ) := by
  have h0 : (0 : ℚ) ≤ qa l * 2 ^ 30 := by
    unfold qa; exact mul_nonneg (div_nonneg h (by linarith)) (by positivity)
  have e : ((⌊qa l * 2 ^ 30⌋.toNat : ℕ) : ℚ) ≤ qa l * 2 ^ 30 := by
    have z : (0 : ℤ) ≤ ⌊qa l * 2 ^ 30⌋ := Int.floor_nonneg.2 h0
    have : (((⌊qa l * 2 ^ 30⌋).toNat : ℕ) : ℚ) = (⌊qa l * 2 ^ 30⌋ : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg z
    rw [this]; exact Int.floor_le _
  rw [div_le_iff₀ (by positivity)]
  have := (Rat.cast_le (K := ℝ)).2 e
  push_cast at this ⊢
  exact this

lemma le_Q2 (l : ℚ) : (qa l : ℝ) ≤ (((⌈qa l * 2 ^ 30⌉.toNat : ℕ) : ℝ) / 2 ^ 30) := by
  have e : qa l * 2 ^ 30 ≤ ((⌈qa l * 2 ^ 30⌉.toNat : ℕ) : ℚ) := by
    refine (Int.le_ceil _).trans ?_
    have : (⌈qa l * 2 ^ 30⌉ : ℤ) ≤ ((⌈qa l * 2 ^ 30⌉.toNat : ℕ) : ℤ) := Int.self_le_toNat _
    exact_mod_cast this
  rw [le_div_iff₀ (by positivity)]
  have := (Rat.cast_le (K := ℝ)).2 e
  push_cast at this ⊢
  exact this

/-- `B(λ)` is convex: below its larger value at the ends. -/
lemma Br_le (B : Bud) (hρ : 0 ≤ B.ρ) {a b : ℚ} {l : ℝ} (ha : (a : ℝ) ≤ l) (hb : l ≤ b) :
    B.Br l ≤ ((max (B.Bq a) (B.Bq b) : ℚ) : ℝ) := by
  have hρ' : (0 : ℝ) ≤ B.ρ := by exact_mod_cast hρ
  have e : ∀ x : ℚ, B.Br x = ((B.Bq x : ℚ) : ℝ) := by intro x; unfold Bud.Br Bud.Bq; push_cast; rfl
  rw [Rat.cast_max, ← e, ← e]
  unfold Bud.Br
  rcases le_total l (9 / 5) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have : (l - 9 / 5) ^ 2 ≤ ((a : ℝ) - 9 / 5) ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left this hρ']
  · refine le_trans ?_ (le_max_right _ _)
    have : (l - 9 / 5) ^ 2 ≤ ((b : ℝ) - 9 / 5) ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left this hρ']

lemma kHi_ge {q1 q2 : ℚ} {q : ℝ} (h1 : (q1 : ℝ) ≤ q) (h2 : q ≤ q2) : q * (1 - q) ≤ (kHi q1 q2 : ℝ) := by
  unfold kHi
  split_ifs with h
  · push_cast; nlinarith [sq_nonneg (q - 1 / 2)]
  · rw [Rat.cast_max]
    have e : ∀ x : ℚ, ((kq x : ℚ) : ℝ) = (x : ℝ) * (1 - x) := by intro x; unfold kq; push_cast; rfl
    rw [e, e]
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · have h' : (1 / 2 : ℝ) < q1 := by
        have := (Rat.cast_lt (K := ℝ)).2 h; push_cast at this; exact this
      refine le_trans ?_ (le_max_left _ _); nlinarith
    · have h' : (q2 : ℝ) < 1 / 2 := by
        have := (Rat.cast_lt (K := ℝ)).2 h; push_cast at this; exact this
      refine le_trans ?_ (le_max_right _ _); nlinarith

lemma kLo_le {q1 q2 : ℚ} {q : ℝ} (h1 : (q1 : ℝ) ≤ q) (h2 : q ≤ q2) : (kLo q1 q2 : ℝ) ≤ q * (1 - q) := by
  have e : ∀ x : ℚ, ((kq x : ℚ) : ℝ) = (x : ℝ) * (1 - x) := by intro x; unfold kq; push_cast; rfl
  unfold kLo; rw [Rat.cast_min, e, e]
  rcases le_total ((q1 : ℝ) + q) 1 with c | c
  · refine (min_le_left _ _).trans ?_; nlinarith
  · refine (min_le_right _ _).trans ?_; nlinarith

/-- **The region of a part.**  A point of the region whose `q` is in the part has `X` between the two numbers. -/
lemma region_X (R : Box) {q1 q2 : ℚ} (q10 : 0 < q1) (q21 : q2 < 1) (h27 : lam q2 ≤ 27 / 10) {l X : ℝ} (hl : 0 < l) (c1 : (q1 : ℝ) ≤ qq l) (c2 : qq l ≤ q2) (X0 : 0 ≤ X)
    (hR : Reg R l X) : (lowX R q1 q2 : ℝ) ≤ X ∧ X ≤ (highX R q1 q2 : ℝ) := by
  have q10' : (0 : ℝ) < q1 := by exact_mod_cast q10
  have q21' : (q2 : ℝ) < 1 := by exact_mod_cast q21
  have q20 : (0 : ℝ) < q2 := by linarith
  have q1lt : (q1 : ℝ) < 1 := by linarith
  have q0 : 0 < qq l := by linarith
  obtain ⟨r1, r2, r3, r4⟩ := hR
  have kh : 0 < (kHi q1 q2 : ℝ) := lt_of_lt_of_le (mul_pos q0 (by linarith)) (kHi_ge c1 c2)
  have kl : 0 < (kLo q1 q2 : ℝ) := by
    have e : ∀ x : ℚ, ((kq x : ℚ) : ℝ) = (x : ℝ) * (1 - x) := by intro x; unfold kq; push_cast; rfl
    unfold kLo; rw [Rat.cast_min, e, e]
    exact lt_min (mul_pos q10' (by linarith)) (mul_pos q20 (by linarith))
  constructor
  · unfold lowX
    refine ((Rat.cast_le (K := ℝ)).2 (dn20_le _)).trans ?_
    rw [Rat.cast_max]
    refine max_le ?_ ?_
    · have key : ∀ w : ℚ, (w : ℝ) ≤ qq l * X → ((w / q2 : ℚ) : ℝ) ≤ X := by
        intro w hw
        push_cast
        rw [div_le_iff₀ q20]
        exact hw.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left c2 X0)
      refine key _ ?_
      unfold wLow
      split_ifs with h
      · have l1 : ((lam q1 : ℚ) : ℝ) ≤ l := by
          rw [lam_cast, ← lam_qq hl]; exact lam_mono c1 (by linarith)
        have h' : (163 / 100 : ℝ) ≤ (lam q1 : ℚ) := by
          have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this ⊢; exact this
        have top : ((lam q1 : ℚ) : ℝ) ≤ 27 / 10 := by
          have m : (q1 : ℝ) / (1 - q1) ≤ q2 / (1 - q2) := lam_mono (c1.trans c2) q21'
          rw [lam_cast]
          refine m.trans ?_
          have := (Rat.cast_le (K := ℝ)).2 h27; rw [lam_cast] at this; push_cast at this; exact this
        have kp : (0 : ℝ) < 84 / (100 * ((lam q1 : ℚ) : ℝ)) - 31 / 100 := by
          rw [sub_pos, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
        rw [Rat.cast_max]
        refine max_le r1 ?_
        push_cast
        have s := r4 (h'.trans l1)
        have e : 84 / (100 * l) ≤ 84 / (100 * ((lam q1 : ℚ) : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
        have := mul_le_mul_of_nonneg_right (sub_le_sub_right e (31 / 100)) (mul_nonneg q0.le X0)
        rw [div_le_iff₀ (by linarith)]; linarith
      · exact r1
    · push_cast
      rw [div_le_iff₀ kh]
      exact r2.trans (by rw [mul_comm X]; exact mul_le_mul_of_nonneg_right (kHi_ge c1 c2) X0)
  · unfold highX
    refine le_trans ?_ ((Rat.cast_le (K := ℝ)).2 (le_up20 _))
    push_cast
    rw [le_div_iff₀ kl]
    have := mul_le_mul_of_nonneg_left (kLo_le c1 c2) X0
    linarith

/-- **Soundness on one part.** -/
theorem partOK_sound (B : Bud) (hB : B.ok = true) (R : Box) (r : Row) (hJ : 0 ≤ r.J) (hb : 0 ≤ r.b) (Xa : ℚ)
    (Q1 Q2 : ℕ) (h : partOK B R r Xa Q1 Q2 = true) {l X : ℝ} (hl : 0 < l) (h1 : (Q1 / 2 ^ 30 : ℝ) ≤ qq l)
    (h2 : qq l ≤ Q2 / 2 ^ 30) (hXa : (Xa : ℝ) ≤ X) (hXb : X ≤ r.Xb) (hR : Reg R l X) (m : ℕ) (d : ℤ) :
    H B r l X < G B r (qq l) m d := by
  unfold partOK at h
  simp only at h
  set q1 : ℚ := Q1 / 2 ^ 30 with hq1
  set q2 : ℚ := Q2 / 2 ^ 30 with hq2
  have c1 : (q1 : ℝ) ≤ qq l := by rw [hq1]; push_cast; exact h1
  have c2 : qq l ≤ (q2 : ℝ) := by rw [hq2]; push_cast; exact h2
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨q10, q12, q21, h27, a4⟩, h⟩ := h
  simp only [Bud.ok, decide_eq_true_eq] at hB
  obtain ⟨hβ, hρ, -, hg⟩ := hB
  have q10' : (0 : ℝ) < q1 := by exact_mod_cast q10
  have q21' : (q2 : ℝ) < 1 := by exact_mod_cast q21
  have b4 : (0 : ℝ) ≤ Xa := by exact_mod_cast a4
  have X0 : 0 ≤ X := b4.trans hXa
  have q0 : 0 < qq l := by linarith
  have q1' : qq l < 1 := by linarith
  -- the cut with the region
  obtain ⟨x1, x2⟩ := region_X R q10 q21 h27 hl c1 c2 X0 hR
  set lo := max Xa (lowX R q1 q2) with hlo
  set hi := min r.Xb (highX R q1 q2) with hhi
  have y1 : (lo : ℝ) ≤ X := by rw [hlo, Rat.cast_max]; exact max_le hXa x1
  have y2 : X ≤ (hi : ℝ) := by rw [hhi, Rat.cast_min]; exact le_min hXb x2
  rcases h with h | ⟨⟨⟨ha, hc⟩, hp⟩, hcell⟩
  · have : (hi : ℝ) < lo := by exact_mod_cast h
    linarith
  set T := up20 (max (Hup B r q1 q2 lo) (Hup B r q1 q2 hi)) + 1 / 2 ^ 20 with hT
  have F := cellK_sound _ _ _ _ _ _ hcell h1 h2 m d
  have e : (formR B r).form.F (qq l) m d = G B r (qq l) m d := by
    simp only [formR, FQ.form, Form.F, G]; push_cast; ring
  rw [e] at F
  refine lt_of_lt_of_le ?_ F
  -- the cost is at most `Hup` at `X`, by the worst numbers of the part and convexity in `X`
  set Bm : ℚ := max (B.Bq (lam q1)) (B.Bq (lam q2)) with hBm
  have hBl : B.Br l ≤ (Bm : ℝ) := by
    refine Br_le B hρ ?_ ?_
    · rw [lam_cast, ← lam_qq hl]; exact lam_mono c1 q1'
    · rw [lam_cast]; nth_rewrite 1 [← lam_qq hl]; exact lam_mono c2 q21'
  have hBr0 : 0 ≤ B.Br l := by
    unfold Bud.Br
    have a : (0 : ℝ) ≤ B.β := by exact_mod_cast hβ
    have b : (0 : ℝ) ≤ B.ρ := by exact_mod_cast hρ
    positivity
  have kq' : qq l * (1 - qq l) ≤ (kHi q1 q2 : ℝ) := kHi_ge c1 c2
  have k0 : 0 ≤ qq l * (1 - qq l) := mul_nonneg q0.le (by linarith)
  obtain ⟨va, vc⟩ := Vac.piece_sound hp c1 (by simpa [autoPiece] using c2)
  have hJ' : (0 : ℝ) ≤ r.J := by exact_mod_cast hJ
  have hb' : (0 : ℝ) ≤ r.b := by exact_mod_cast hb
  have hg' : (0 : ℝ) ≤ B.g := by exact_mod_cast hg
  set a := aLow q1 q2 with haq
  set c := cLow q1 q2 with hcq
  let Hc : ℝ → ℝ := fun Y => -(r.A * (Y - r.Xb)) - r.J * Real.exp (-(c : ℝ) - (a : ℝ) * Y)
    - (kHi q1 q2 : ℝ) * ((Bm : ℝ) * Y + B.g * (Y - r.Xb) ^ 2) - r.b * (B.Ω * Y + (Y - r.Xb) ^ 2)
  -- `-Hc` is the cost of 7.1 with the worst numbers of the part: convex in `X` (`FPL.Rows.rowCost_convex`)
  have conc : ConcaveOn ℝ Set.univ Hc := by
    have h := (Rows.rowCost_convex (r.A : ℝ) r.Xb ((kHi q1 q2 : ℝ) * Bm + r.b * B.Ω) c a
      (add_nonneg (mul_nonneg (k0.trans kq') hg') hb') hJ').neg
    have e : Hc = -Rows.rowCost (r.A : ℝ) r.Xb ((kHi q1 q2 : ℝ) * Bm + r.b * B.Ω)
        ((kHi q1 q2 : ℝ) * B.g + r.b) r.J c a := by
      funext Y; simp only [Hc, Rows.rowCost, Pi.neg_apply]; ring
    rw [e]; exact h
  have m0 := conc.min_le_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) ⟨y1, y2⟩
  have up : ∀ Y : ℚ, 0 ≤ Y → -((Hup B r q1 q2 Y : ℚ) : ℝ) ≤ Hc Y := by
    intro Y hY
    have z := mul_le_mul_of_nonneg_left (expUp_ge (add_nonneg hc (mul_nonneg ha hY))) hJ'
    have e : -((c + a * Y : ℚ) : ℝ) = -(c : ℝ) - (a : ℝ) * Y := by push_cast; ring
    rw [e] at z
    simp only [Hc]; unfold Hup; rw [← haq, ← hcq, ← hBm]; push_cast at z ⊢; linarith
  have lo0 : 0 ≤ lo := a4.trans (le_max_left _ _)
  have lohi : lo ≤ hi := by have : (lo : ℝ) ≤ hi := y1.trans y2
                            exact_mod_cast this
  have t1 : -((max (Hup B r q1 q2 lo) (Hup B r q1 q2 hi) : ℚ) : ℝ) ≤ Hc X := by
    refine le_trans ?_ m0
    rw [Rat.cast_max, ← min_neg_neg]
    exact min_le_min (up lo lo0) (up hi (lo0.trans lohi))
  have t2 : ((max (Hup B r q1 q2 lo) (Hup B r q1 q2 hi) : ℚ) : ℝ) < (T : ℝ) := by
    have : max (Hup B r q1 q2 lo) (Hup B r q1 q2 hi) < T := by
      rw [hT]; have := le_up20 (max (Hup B r q1 q2 lo) (Hup B r q1 q2 hi))
      linarith [show (0 : ℚ) < 1 / 2 ^ 20 by norm_num]
    exact_mod_cast this
  have t3 : H B r l X ≤ -Hc X := by
    have z1 := mul_le_mul_of_nonneg_right va X0
    have z2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (show -(Vac.cex (Vac.th (qq l)) (qq l)) - Vac.aex (Vac.th (qq l)) (qq l) * X ≤ -(c : ℝ) - (a : ℝ) * X by
        linarith)) hJ'
    have z3 : B.Br l * X + B.g * (X - r.Xb) ^ 2 ≤ (Bm : ℝ) * X + B.g * (X - r.Xb) ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_right hBl X0) _
    have z4 := mul_le_mul kq' z3 (add_nonneg (mul_nonneg hBr0 X0) (mul_nonneg hg' (sq_nonneg _))) (k0.trans kq')
    simp only [Hc, H]; linarith
  linarith

theorem parts_sound (B : Bud) (hB : B.ok = true) (R : Box) (r : Row) (hJ : 0 ≤ r.J) (hb : 0 ≤ r.b) (Xa : ℚ) :
    ∀ (n Q1 Q2 : ℕ), parts B R r Xa n Q1 Q2 = true → ∀ {l X : ℝ},
    0 < l → (Q1 / 2 ^ 30 : ℝ) ≤ qq l → qq l ≤ Q2 / 2 ^ 30 → (Xa : ℝ) ≤ X → X ≤ r.Xb → Reg R l X →
    ∀ (m : ℕ) (d : ℤ), H B r l X < G B r (qq l) m d := by
  intro n
  induction n with
  | zero => intro Q1 Q2 h l X hl h1 h2 a b c; exact partOK_sound B hB R r hJ hb Xa Q1 Q2 h hl h1 h2 a b c
  | succ n ih =>
    intro Q1 Q2 h l X hl h1 h2 a b c
    simp only [parts, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, hb'⟩
    · exact partOK_sound B hB R r hJ hb Xa Q1 Q2 h hl h1 h2 a b c
    · rcases le_total (qq l) (((Q1 + Q2) / 2 : ℕ) / 2 ^ 30 : ℝ) with s | s
      · exact ih _ _ ha hl h1 s a b c
      · exact ih _ _ hb' hl s h2 a b c

/-- **7.2 (soundness of the checker of a row).**  `l₀ > 0` is used. -/
theorem rowOK_sound (B : Bud) (R : Box) (l0 l1 Xa : ℚ) (r : Row) (h0 : 0 < l0) (h : rowOK B R l0 l1 Xa r = true) :
    Valid B R l0 l1 Xa r := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv, hJ, hb, -⟩, hB⟩, h⟩ := h
  refine ⟨hv, hJ, hb, fun l X a b c e Rg => ?_⟩
  have hl0 : (0 : ℝ) < l0 := by exact_mod_cast h0
  have w : 0 < l := lt_of_lt_of_le hl0 a
  have m1 : (qa l0 : ℝ) ≤ qq l := by rw [qa_cast]; exact qq_mono hl0.le a
  have m2 : qq l ≤ (qa l1 : ℝ) := by rw [qa_cast]; exact qq_mono w.le b
  have u1 : (((⌊qa l0 * 2 ^ 30⌋.toNat : ℕ) : ℝ) / 2 ^ 30) ≤ qq l := (Q1_le l0 h0.le).trans m1
  have u2 : qq l ≤ (((⌈qa l1 * 2 ^ 30⌉.toNat : ℕ) : ℝ) / 2 ^ 30) := m2.trans (le_Q2 l1)
  exact parts_sound B hB R r hJ hb Xa _ _ _ h w u1 u2 c e Rg

/-! ## The check of a row in pieces

`parts` finds the halving by itself, at the price of the tests that fail on the way, and in one theorem.  A row of a
long range is checked faster and with less memory if the halving is written down (it is found outside the kernel and
proves nothing by itself) and the check is made in several theorems, one for a subtree. -/

/-- Where a part is taken as it is (`l`) and where it is halved (`n`). -/
inductive Tree
  | l : Tree
  | n (a b : Tree) : Tree

def Tree.depth : Tree → ℕ
  | .l => 0
  | .n a b => max a.depth b.depth + 1

/-- The tests of the parts named by the tree. -/
def partsT (B : Bud) (R : Box) (r : Row) (Xa : ℚ) : Tree → ℕ → ℕ → Bool
  | .l, Q1, Q2 => partOK B R r Xa Q1 Q2
  | .n a b, Q1, Q2 => partsT B R r Xa a Q1 ((Q1 + Q2) / 2) && partsT B R r Xa b ((Q1 + Q2) / 2) Q2

lemma partsT_node {B : Bud} {R : Box} {r : Row} {Xa : ℚ} {a b : Tree} {Q1 Q2 m : ℕ} (hm : m = (Q1 + Q2) / 2)
    (ha : partsT B R r Xa a Q1 m = true) (hb : partsT B R r Xa b m Q2 = true) :
    partsT B R r Xa (.n a b) Q1 Q2 = true := by
  subst hm; rw [partsT, ha, hb]; rfl

lemma parts_of_tree (B : Bud) (R : Box) (r : Row) (Xa : ℚ) : ∀ (t : Tree) (k Q1 Q2 : ℕ), t.depth ≤ k →
    partsT B R r Xa t Q1 Q2 = true → parts B R r Xa k Q1 Q2 = true := by
  intro t
  induction t with
  | l =>
    intro k Q1 Q2 _ h
    cases k with
    | zero => exact h
    | succ k => rw [parts]; rw [partsT] at h; rw [h]; rfl
  | n a b iha ihb =>
    intro k Q1 Q2 hk h
    cases k with
    | zero => simp [Tree.depth] at hk
    | succ k =>
      simp only [Tree.depth] at hk
      rw [partsT, Bool.and_eq_true] at h
      rw [parts, iha k _ _ (by omega) h.1, ihb k _ _ (by omega) h.2]
      simp

/-- The check of a row from the check of its halving. -/
lemma rowOK_of_tree {B : Bud} {R : Box} {l0 l1 Xa : ℚ} {r : Row} {Q1 Q2 : ℕ} (t : Tree)
    (hs : (decide (0 ≤ r.v ∧ 0 ≤ r.J ∧ 0 ≤ r.b ∧ 0 ≤ l0) && B.ok) = true)
    (h1 : Q1 = ⌊qa l0 * 2 ^ 30⌋.toNat) (h2 : Q2 = ⌈qa l1 * 2 ^ 30⌉.toNat) (hd : t.depth ≤ 16)
    (h : partsT B R r Xa t Q1 Q2 = true) : rowOK B R l0 l1 Xa r = true := by
  subst h1 h2
  rw [rowOK, hs, parts_of_tree B R r Xa t 16 _ _ hd h]; rfl

/-! ## 7.3: the rows of a list follow one another -/

/-- The rows follow one another from `X = x`, and the last ends at or beyond `top`. -/
def rowsOK (B : Bud) (R : Box) (l0 l1 top : ℚ) : List Row → ℚ → Bool
  | [], x => decide (top ≤ x)
  | r :: rs, x => rowOK B R l0 l1 x r && rowsOK B R l0 l1 top rs r.Xb

/-- A block: a range of activities `[l₀, l₁]`, a region, a budget and the rows. -/
structure Block where
  l0 : ℚ
  l1 : ℚ
  R : Box
  B : Bud
  rows : List Row

/-- The end that the rows of a block must reach: `v₁/κ` at the worse end of the range. -/
def Block.top (b : Block) : ℚ := b.R.v1 / kLo (qa b.l0) (qa b.l1)

def Block.ok (b : Block) : Bool :=
  decide (0 < b.l0 ∧ b.l0 ≤ b.l1 ∧ 0 ≤ b.R.v1) && rowsOK b.B b.R b.l0 b.l1 b.top b.rows 0

/-! The check of a block from the checks of its rows, one theorem for a row: this keeps the memory of the kernel low. -/
lemma rows_cons {B : Bud} {R : Box} {l0 l1 top x : ℚ} {r : Row} {rs : List Row} (h : rowOK B R l0 l1 x r = true)
    (hs : rowsOK B R l0 l1 top rs r.Xb = true) : rowsOK B R l0 l1 top (r :: rs) x = true := by
  rw [rowsOK, h, hs]; rfl
lemma rows_end {B : Bud} {R : Box} {l0 l1 top x : ℚ} (h : top ≤ x) : rowsOK B R l0 l1 top [] x = true := by
  rw [rowsOK]; exact decide_eq_true h
lemma block_ok {b : Block} (h : 0 < b.l0 ∧ b.l0 ≤ b.l1 ∧ 0 ≤ b.R.v1) (hs : rowsOK b.B b.R b.l0 b.l1 b.top b.rows 0 = true) :
    b.ok = true := by
  rw [Block.ok, hs, decide_eq_true h]; rfl

/-- **The rows of a list cover**: at every point of the region with `λ` in the range and `X` from the start of the list
on, below `top`, some row of the list is valid at that point. -/
lemma rowsOK_sound (B : Bud) (R : Box) (l0 l1 top : ℚ) (h0 : 0 < l0) {l X : ℝ} (a : (l0 : ℝ) ≤ l) (b : l ≤ l1)
    (Rg : Reg R l X) (hX : X < (top : ℝ)) : ∀ (rs : List Row) (x : ℚ), rowsOK B R l0 l1 top rs x = true →
    (x : ℝ) ≤ X → ∃ r ∈ rs, 0 ≤ r.v ∧ 0 ≤ r.J ∧ 0 ≤ r.b ∧
      ∀ (m : ℕ) (d : ℤ), H B r l X < G B r (qq l) m d := by
  intro rs
  induction rs with
  | nil =>
    intro x h h1
    simp only [rowsOK, decide_eq_true_eq] at h
    have : (top : ℝ) ≤ x := by exact_mod_cast h
    linarith
  | cons r rs ih =>
    intro x h h1
    simp only [rowsOK, Bool.and_eq_true] at h
    rcases le_total X (r.Xb : ℝ) with c | c
    · obtain ⟨v, j, w, f⟩ := rowOK_sound B R _ _ _ _ h0 h.1
      exact ⟨r, by simp, v, j, w, f l X a b h1 c Rg⟩
    · obtain ⟨r', hr', p⟩ := ih _ h.2 c
      exact ⟨r', List.mem_cons_of_mem _ hr', p⟩

/-- **One block** (7.2 and 7.3 for it): if its check returns true, then at every point `(λ, X)` of its region with `λ`
in its range and `X ≥ 0` some row of the block is valid. -/
theorem row_at_of_block (b : Block) (ok : b.ok = true) {l X : ℝ} (lo : (b.l0 : ℝ) ≤ l) (hi : l ≤ b.l1)
    (Rg : Reg b.R l X) (hX : 0 ≤ X) :
    ∃ r ∈ b.rows, 0 ≤ r.v ∧ 0 ≤ r.J ∧ 0 ≤ r.b ∧ ∀ (m : ℕ) (d : ℤ), H b.B r l X < G b.B r (qq l) m d := by
  simp only [Block.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨i0, i1, iv⟩, h⟩ := ok
  have j0 : (0 : ℝ) < b.l0 := by exact_mod_cast i0
  have hl : 0 < l := lt_of_lt_of_le j0 lo
  have q0 := q_pos hl
  have q1 := q_lt_one hl
  have qL : (qa b.l0 : ℝ) ≤ qq l := by rw [qa_cast]; exact qq_mono j0.le lo
  have qR : qq l ≤ (qa b.l1 : ℝ) := by rw [qa_cast]; exact qq_mono hl.le hi
  have x2 : X < (b.top : ℝ) := by
    have kl : 0 < (kLo (qa b.l0) (qa b.l1) : ℝ) := by
      have e : ∀ x : ℚ, ((kq x : ℚ) : ℝ) = (x : ℝ) * (1 - x) := by intro x; unfold kq; push_cast; rfl
      have p : 0 < (qa b.l0 : ℝ) := by rw [qa_cast]; exact q_pos j0
      have s : (qa b.l1 : ℝ) < 1 := by rw [qa_cast]; exact q_lt_one (lt_of_lt_of_le j0 (by exact_mod_cast i1))
      have pq : (qa b.l0 : ℝ) ≤ qa b.l1 := qL.trans qR
      unfold kLo; rw [Rat.cast_min, e, e]
      exact lt_min (mul_pos p (by linarith)) (mul_pos (lt_of_lt_of_le p pq) (by linarith))
    unfold Block.top
    push_cast
    rw [lt_div_iff₀ kl]
    have := mul_le_mul_of_nonneg_left (kLo_le (q1 := qa b.l0) (q2 := qa b.l1) qL qR) hX
    have r3 := Rg.2.2.1
    linarith
  exact rowsOK_sound b.B b.R _ _ _ i0 lo hi Rg x2 _ _ h (by push_cast; exact hX)

end FPL.Rows.High

#print axioms FPL.Rows.High.rowOK_sound
#print axioms FPL.Rows.High.row_at_of_block
