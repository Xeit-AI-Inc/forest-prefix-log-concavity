import FPL.Disp.Cert.PolyPos

/-!
# 5.2: the one polynomial inequality

Theorem `reduced`, behind `θ ≤ 1/(1+2λ) + λ/2`.  Variables: the activity `l`, `E = e^{-Y}` with `Y ≥ 0`, `t = x/q`,
the number `N = η/l`, the message sum `w`, and the multiplier `m` (two choices).  Data: `g⁰ = H = λ/2`,
`g(τ) = -λ(9/10 + 2τ² - 3λτ)`, `ϑ = K/2 - λ(1 - 2τ²)`.

The inequality is a quadratic in `w`.  Its discriminant condition is a concave quadratic in `Y`, so it is enough to
test a lower and an upper bound of `-log E`.  These are tangents and chords of `-log` on eight intervals of `E`; each
test is a polynomial in `(l, E, t)` whose positivity is decided in the kernel.  For `E ≤ 1/256` a direct estimate is
used.

S is claimed, not established.
-/

namespace FPL.Disp.Low

open Real FPL.Disp.Poly FPL.Disp.Poly.Ex

/-! ## The quantities -/

/-- `r/λ`. -/
noncomputable def RR (l E : ℝ) : ℝ := E / (1 + l * E)
/-- `p/q`, where `x = t q`. -/
noncomputable def Sig (l E t : ℝ) : ℝ := E * (1 + l - l * t) / (1 + l * E)
/-- `p/λ`. -/
noncomputable def PP (l E t : ℝ) : ℝ := Sig l E t / (1 + l)
/-- `K/2`. -/
noncomputable def K2 (l : ℝ) : ℝ := 1 / (1 + 2 * l) + l / (4 * (1 + l))
/-- The potential that the data leave on an edge. -/
noncomputable def phi (l s : ℝ) : ℝ := 1 / 20 - s ^ 2 + 3 / 2 * l * s
/-- `ϑ(p)/1`, the first choice of the multiplier. -/
noncomputable def m0 (l E t : ℝ) : ℝ := K2 l - l + 2 * l * Sig l E t ^ 2
/-- `K - ϑ(x)`, the second choice of the multiplier. -/
noncomputable def m1 (l t : ℝ) : ℝ := K2 l + l - 2 * l * t ^ 2

/-- The constant term, up to `Y/2`. -/
noncomputable def A0 (l E t m : ℝ) : ℝ :=
  PP l E t * (m - 1 + l * RR l E) - l ^ 3 * RR l E ^ 2 * E / 2 - 2 * l * RR l E * phi l t
/-- Upper bound for the coefficient taken off `w²`. -/
noncomputable def kb (l E t : ℝ) : ℝ := PP l E t * (1 - l * RR l E) + l * RR l E / 2
/-- The half linear coefficient, at `N = R`. -/
noncomputable def b1 (l E t : ℝ) : ℝ :=
  PP l E t * (1 - l * RR l E) - 1 / 2 + phi l (Sig l E t) + l * RR l E * phi l t
/-- Upper bound for the absolute value of the half linear coefficient. -/
noncomputable def BB (l E t : ℝ) : ℝ := l ^ 2 * RR l E ^ 2 / 2 - b1 l E t
/-- The discriminant condition. -/
noncomputable def FF (l E t m Y : ℝ) : ℝ :=
  (A0 l E t m + Y / 2) * (1 / 2 - kb l E t * Y) - Y * BB l E t ^ 2

/-! ## The polynomials -/

def lamX : Ex := q 1 4 * v0

/-- The multiplier times `2 u v z²`. -/
def mnX (side : Bool) (E : Ex) : Ex :=
  let l := lamX
  let u := q 1 1 + l
  let v := q 1 1 + q 2 1 * l
  let z := q 1 1 + l * E
  let t := v2
  let Sg := E * (q 1 1 + l - l * t)
  let K2n := q 2 1 * u + q 1 2 * l * v
  cond side
    (K2n * z * z + q 2 1 * l * u * v * z * z - q 4 1 * l * u * v * t * t * z * z)
    (K2n * z * z - q 2 1 * l * u * v * z * z + q 4 1 * l * u * v * Sg * Sg)

/-- `FF` times `2 u² v z³ · (u z²)²`. -/
def Gx (side : Bool) (E Y : Ex) : Ex :=
  let l := lamX
  let u := q 1 1 + l
  let v := q 1 1 + q 2 1 * l
  let z := q 1 1 + l * E
  let t := v2
  let Sg := E * (q 1 1 + l - l * t)
  let phiS := q 1 20 * z * z - Sg * Sg + q 3 2 * l * Sg * z
  let phiT := q 1 20 - t * t + q 3 2 * l * t
  let X := mnX side E - q 2 1 * u * v * z * z + q 2 1 * u * v * z * l * E
  let DA := q 2 1 * u * u * v * z * z * z
  let NA0 := Sg * X - q 1 2 * l * l * l * E * E * E * (q 2 1 * u * u * v * z)
    - q 2 1 * l * E * phiT * (q 2 1 * u * u * v * z * z)
  let Dk := u * z * z
  let Nk := Sg + q 1 2 * l * E * u * z
  let Nb1 := Sg - q 1 2 * u * z * z + phiS * u + l * E * phiT * u * z
  let NB := q 1 2 * l * l * E * E * u - Nb1
  (NA0 + q 1 2 * Y * DA) * (q 1 2 * Dk - Nk * Y) * Dk - Y * NB * NB * DA

lemma eval_Gx (side : Bool) (E Y : Ex) (s : ℕ → ℝ) (hs0 : 0 ≤ s 0) (hE : 0 ≤ E.eval s) :
    ∃ D : ℝ, 0 < D ∧ (Gx side E Y).eval s = D * FF (s 0 / 4) (E.eval s) (s 2)
      (cond side (m1 (s 0 / 4) (s 2)) (m0 (s 0 / 4) (E.eval s) (s 2))) (Y.eval s) := by
  set l : ℝ := s 0 / 4 with hl
  set e : ℝ := E.eval s with he
  set t : ℝ := s 2 with ht
  set y : ℝ := Y.eval s with hy
  have l0 : 0 ≤ l := by positivity
  have u0 : (0 : ℝ) < 1 + l := by linarith
  have v0' : (0 : ℝ) < 1 + 2 * l := by linarith
  have z0 : (0 : ℝ) < 1 + l * e := by positivity
  set u : ℝ := 1 + l with hu
  set v : ℝ := 1 + 2 * l with hv
  set z : ℝ := 1 + l * e with hz
  set m : ℝ := cond side (m1 l t) (m0 l e t) with hm
  have hlam : lamX.eval s = l := by simp [lamX, hl]; ring
  have hmn : (mnX side E).eval s = m * (2 * u * v * z ^ 2) := by
    cases side
    · simp only [mnX, Bool.cond_false, eval_add, eval_sub, eval_mul, eval_q, eval_v2, hlam, ← he, ← ht, hm,
        m0, K2, Sig, ← hu, ← hv, ← hz]
      have h1 := u0.ne'
      have h2 := v0'.ne'
      have h3 := z0.ne'
      push_cast
      simp only [show (1 : ℝ) / 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
        show (4 : ℝ) / 1 = 4 by norm_num]
      rw [← hu, ← hv, ← hz]
      field_simp
      rw [hu, hv]
      ring
    · simp only [mnX, Bool.cond_true, eval_add, eval_sub, eval_mul, eval_q, eval_v2, hlam, ← he, ← ht, hm,
        m1, K2, ← hu, ← hv]
      have h1 := u0.ne'
      have h2 := v0'.ne'
      push_cast
      simp only [show (1 : ℝ) / 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
        show (4 : ℝ) / 1 = 4 by norm_num]
      rw [← hu, ← hv, ← hz]
      field_simp
      rw [hu, hv]
      ring
  refine ⟨2 * u ^ 2 * v * z ^ 3 * (u * z ^ 2) ^ 2, by positivity, ?_⟩
  have h1 := u0.ne'
  have h2 := v0'.ne'
  have h3 := z0.ne'
  -- the three pieces
  have hA : (e * (1 + l - l * t)) * (m * (2 * u * v * z ^ 2) - 2 * u * v * z * z + 2 * u * v * z * l * e)
        - 1 / 2 * l * l * l * e * e * e * (2 * u * u * v * z)
        - 2 * l * e * (1 / 20 - t * t + 3 / 2 * l * t) * (2 * u * u * v * z * z)
      = (2 * u ^ 2 * v * z ^ 3) * A0 l e t m := by
    unfold A0 PP Sig RR phi
    rw [← hu, ← hz]
    field_simp
  have hk : e * (1 + l - l * t) + 1 / 2 * l * e * u * z = (u * z ^ 2) * kb l e t := by
    have hzz : 1 - l * (e / z) = 1 / z := by
      field_simp
      rw [hz]; ring
    unfold kb PP Sig RR
    rw [← hu, ← hz, hzz]
    field_simp
  have hB : 1 / 2 * l * l * e * e * u - (e * (1 + l - l * t) - 1 / 2 * u * z * z
        + (1 / 20 * z * z - (e * (1 + l - l * t)) * (e * (1 + l - l * t))
          + 3 / 2 * l * (e * (1 + l - l * t)) * z) * u
        + l * e * (1 / 20 - t * t + 3 / 2 * l * t) * u * z)
      = (u * z ^ 2) * BB l e t := by
    have hzz : 1 - l * (e / z) = 1 / z := by
      field_simp
      rw [hz]; ring
    unfold BB b1 PP Sig RR phi
    rw [← hu, ← hz, hzz]
    field_simp
  simp only [Gx, eval_add, eval_sub, eval_mul, eval_q, eval_v2, hlam, hmn, ← he, ← ht, ← hy]
  push_cast
  simp only [show (1 : ℝ) / 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num]
  rw [← hu, ← hv, ← hz, hA, hk, hB]
  unfold FF
  ring

/-! ## One interval of `E` -/

/-- `E` runs from `n₁/256` to `n₂/256`. -/
def EX (n1 n2 : ℤ) : Ex := q n1 256 + q (n2 - n1) 256 * v1
/-- The chord of `-log`, with `h₁/100`, `h₂/100` above `-log` at the two ends. -/
def chordX (h1 h2 : ℤ) : Ex := q h1 100 * (q 1 1 - v1) + q h2 100 * v1
/-- The tangent of `-log` at the middle `m`, with `c/100` below `-log m`. -/
def tangX (n1 n2 c : ℤ) : Ex := q c 100 + q 1 1 - q 512 (n1 + n2).toNat * EX n1 n2

/-- A concave quadratic that is nonnegative at both ends is nonnegative between. -/
lemma concave_ends {c0 c1 c2 a b y : ℝ} (h2 : 0 ≤ c2) (hay : a ≤ y) (hyb : y ≤ b)
    (ha : 0 ≤ c0 + c1 * a - c2 * a ^ 2) (hb : 0 ≤ c0 + c1 * b - c2 * b ^ 2) :
    0 ≤ c0 + c1 * y - c2 * y ^ 2 := by
  rcases eq_or_lt_of_le (le_trans hay hyb) with h | h
  · have : y = a := le_antisymm (by linarith) hay
    rw [this]; exact ha
  · have key : (b - a) * (c0 + c1 * y - c2 * y ^ 2)
        = (b - y) * (c0 + c1 * a - c2 * a ^ 2) + (y - a) * (c0 + c1 * b - c2 * b ^ 2)
          + c2 * ((y - a) * (b - y) * (b - a)) := by ring
    have h1 : 0 ≤ (b - a) * (c0 + c1 * y - c2 * y ^ 2) := by
      rw [key]
      have d1 : 0 ≤ b - y := by linarith
      have d2 : 0 ≤ y - a := by linarith
      have d3 : 0 ≤ b - a := by linarith
      positivity
    exact nonneg_of_mul_nonneg_right h1 (by linarith)

lemma kb_nonneg {l E t : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1 / 4) (E0 : 0 ≤ E) (E1 : E ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 ≤ kb l E t ∧ kb l E t ≤ 9 / 8 * E := by
  have z0 : (0 : ℝ) < 1 + l * E := by positivity
  have u0 : (0 : ℝ) < 1 + l := by linarith
  have R0 : 0 ≤ RR l E := div_nonneg E0 z0.le
  have RE : RR l E ≤ E := div_le_self E0 (by nlinarith)
  have PR : PP l E t ≤ RR l E := by
    unfold PP Sig RR
    rw [div_le_iff₀ u0, div_mul_eq_mul_div]
    gcongr
    nlinarith
  have P0 : 0 ≤ PP l E t := by
    unfold PP Sig
    have : 0 ≤ 1 + l - l * t := by nlinarith
    positivity
  have lR : l * RR l E ≤ 1 / 4 * E := mul_le_mul l1 RE R0 (by norm_num)
  have lR1 : l * RR l E ≤ 1 := by nlinarith
  have lR0 : 0 ≤ l * RR l E := mul_nonneg l0 R0
  unfold kb
  constructor
  · have : 0 ≤ PP l E t * (1 - l * RR l E) := mul_nonneg P0 (by linarith)
    linarith
  · have : PP l E t * (1 - l * RR l E) ≤ E * 1 :=
      mul_le_mul (PR.trans RE) (by linarith) (by linarith) E0
    linarith

/-- The step from the two ends of an interval to the true value of `Y`. -/
lemma FF_between {l E t m Ya Yb Y : ℝ} (hk : 0 ≤ kb l E t) (hay : Ya ≤ Y) (hyb : Y ≤ Yb)
    (ha : 0 ≤ FF l E t m Ya) (hb : 0 ≤ FF l E t m Yb) : 0 ≤ FF l E t m Y := by
  have ex : ∀ y, FF l E t m y = A0 l E t m / 2
      + (1 / 4 - kb l E t * A0 l E t m - BB l E t ^ 2) * y - kb l E t / 2 * y ^ 2 := by
    intro y; unfold FF; ring
  rw [ex] at ha hb ⊢
  exact concave_ends (by linarith) hay hyb ha hb

/-- If the four polynomials of an interval pass the test, `FF ≥ 0` on that interval. -/
lemma interval (n1 n2 : ℤ) (Yl Yh : Ex) (T : Bool → Bool → Tree)
    (n0 : 0 ≤ n1) (n12 : n1 < n2) (n256 : n2 ≤ 256)
    (hwf : ∀ side up, (Gx side (EX n1 n2) (cond up Yh Yl)).wf = true)
    (hc : ∀ side up, check (T side up) (Gx side (EX n1 n2) (cond up Yh Yl)) = true)
    {l E t Y : ℝ} (l0 : 0 < l) (l1 : l ≤ 1 / 4) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hE1 : (n1 : ℝ) / 256 ≤ E) (hE2 : E ≤ (n2 : ℝ) / 256)
    (hY : ∀ s : ℕ → ℝ, 0 ≤ s 1 → s 1 ≤ 1 → (EX n1 n2).eval s = E → Yl.eval s ≤ Y ∧ Y ≤ Yh.eval s)
    (side : Bool) : 0 ≤ FF l E t (cond side (m1 l t) (m0 l E t)) Y := by
  have hn : (0 : ℝ) < (n2 : ℝ) - n1 := by
    have : (n1 : ℝ) < n2 := by exact_mod_cast n12
    linarith
  set s1 : ℝ := (256 * E - n1) / ((n2 : ℝ) - n1) with hs1
  have s10 : 0 ≤ s1 := div_nonneg (by linarith) hn.le
  have s11 : s1 ≤ 1 := (div_le_one hn).2 (by linarith)
  set s : ℕ → ℝ := fun i => if i = 0 then 4 * l else if i = 1 then s1 else if i = 2 then t else 0
    with hs
  have h0 : s 0 = 4 * l := by simp [hs]
  have h1 : s 1 = s1 := by simp [hs]
  have h2 : s 2 = t := by simp [hs]
  have hbox : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := by
    intro i
    simp only [hs]
    split_ifs
    · constructor <;> linarith
    · exact ⟨s10, s11⟩
    · exact ⟨t0, t1⟩
    · norm_num
  have hE : (EX n1 n2).eval s = E := by
    simp only [EX, eval_add, eval_mul, eval_q, eval_v1, h1, hs1]
    have := hn.ne'
    push_cast
    field_simp
    ring
  have E0 : 0 ≤ E := le_trans (div_nonneg (by exact_mod_cast n0) (by norm_num)) hE1
  have E1 : E ≤ 1 := by
    refine hE2.trans ?_
    rw [div_le_one (by norm_num)]
    exact_mod_cast n256
  have pos : ∀ up, 0 ≤ FF l E t (cond side (m1 l t) (m0 l E t)) ((cond up Yh Yl).eval s) := by
    intro up
    have g := check_sound (T side up) _ (hwf side up) (hc side up) s hbox
    obtain ⟨D, D0, hD⟩ := eval_Gx side (EX n1 n2) (cond up Yh Yl) s (by rw [h0]; linarith)
      (by rw [hE]; exact E0)
    rw [hD, hE, h2, h0] at g
    have e4 : 4 * l / 4 = l := by ring
    rw [e4] at g
    exact nonneg_of_mul_nonneg_right g D0
  have hy := hY s (by rw [h1]; exact s10) (by rw [h1]; exact s11) hE
  exact FF_between (kb_nonneg l0.le l1 E0 E1 t0 t1).1 hy.1 hy.2 (pos false) (pos true)

/-! ## Bounds for `-log` -/

lemma log_hi {x h : ℝ} (hx : 0 < x) (h0 : 0 ≤ h) (n : ℕ)
    (hs : 1 / x ≤ ∑ i ∈ Finset.range n, h ^ i / (i.factorial : ℝ)) : -Real.log x ≤ h := by
  have h1 : 1 / x ≤ exp h := hs.trans (Real.sum_le_exp_of_nonneg h0 n)
  have h2 : Real.log (1 / x) ≤ h := (Real.log_le_iff_le_exp (by positivity)).2 h1
  rwa [one_div, Real.log_inv] at h2

/-- `e^c ≤ 1/x` from the series of `e^{c/4}`. -/
lemma log_lo {x c : ℝ} (hx : 0 < x) (c0 : 0 ≤ c) (c4 : c ≤ 4)
    (hs : ((∑ i ∈ Finset.range 7, (c / 4) ^ i / (i.factorial : ℝ)) + (c / 4) ^ 7 * 8 / (5040 * 7)) ^ 4
      ≤ 1 / x) : c ≤ -Real.log x := by
  have b := Real.exp_bound' (x := c / 4) (by linarith) (by linarith) (n := 7) (by norm_num)
  have e7 : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by
    rw [show Nat.factorial 7 = 5040 from rfl]; norm_num
  rw [e7] at b
  have b' : exp (c / 4) ≤ (∑ i ∈ Finset.range 7, (c / 4) ^ i / (i.factorial : ℝ))
      + (c / 4) ^ 7 * 8 / (5040 * 7) := by
    refine b.trans (le_of_eq ?_)
    push_cast
    ring
  have b4 : exp c ≤ 1 / x := by
    have h4 : exp c = exp (c / 4) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h4]
    exact le_trans (pow_le_pow_left₀ (exp_pos _).le b' 4) hs
  have h2 : c ≤ Real.log (1 / x) := (Real.le_log_iff_exp_le (by positivity)).2 b4
  rwa [one_div, Real.log_inv] at h2

/-- The chord lies above. -/
lemma chord_above {a b s h1 h2 : ℝ} (ha : 0 < a) (hb : 0 < b) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (A : -Real.log a ≤ h1) (B : -Real.log b ≤ h2) :
    -Real.log ((1 - s) * a + s * b) ≤ h1 * (1 - s) + h2 * s := by
  have c := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hb)
    (show (0 : ℝ) ≤ 1 - s by linarith) s0 (by ring)
  simp only [smul_eq_mul] at c
  nlinarith [mul_le_mul_of_nonneg_left A (show (0 : ℝ) ≤ 1 - s by linarith),
    mul_le_mul_of_nonneg_left B s0]

/-- The tangent lies below. -/
lemma tang_below {E m c : ℝ} (hE : 0 < E) (hm : 0 < m) (hc : c ≤ -Real.log m) :
    c + 1 - E / m ≤ -Real.log E := by
  have := Real.log_le_sub_one_of_pos (div_pos hE hm)
  rw [Real.log_div hE.ne' hm.ne'] at this
  linarith

/-! ## The eight intervals -/

def leafT : Tree := .leaf
def cutT : Tree := .cut 2 .leaf .leaf

/-- One interval with both `-log` bounds, `E` strictly below the top interval. -/
lemma inner (n1 n2 h1 h2 c : ℤ) (T : Bool → Bool → Tree)
    (n0 : 0 < n1) (n12 : n1 < n2) (n256 : n2 ≤ 256)
    (hh1 : -Real.log ((n1 : ℝ) / 256) ≤ (h1 : ℝ) / 100)
    (hh2 : -Real.log ((n2 : ℝ) / 256) ≤ (h2 : ℝ) / 100)
    (hcc : (c : ℝ) / 100 ≤ -Real.log (((n1 : ℝ) + n2) / 512))
    (hwf : ∀ side up, (Gx side (EX n1 n2) (cond up (chordX h1 h2) (tangX n1 n2 c))).wf = true)
    (hc : ∀ side up, check (T side up)
      (Gx side (EX n1 n2) (cond up (chordX h1 h2) (tangX n1 n2 c))) = true)
    {l E t Y : ℝ} (l0 : 0 < l) (l1 : l ≤ 1 / 4) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hE1 : (n1 : ℝ) / 256 ≤ E) (hE2 : E ≤ (n2 : ℝ) / 256) (hY : Y = -Real.log E)
    (side : Bool) : 0 ≤ FF l E t (cond side (m1 l t) (m0 l E t)) Y := by
  have q1 : (0 : ℝ) < (n1 : ℝ) / 256 := by
    have : (0 : ℝ) < n1 := by exact_mod_cast n0
    positivity
  have q2 : (0 : ℝ) < (n2 : ℝ) / 256 := by
    have : (0 : ℝ) < n2 := by exact_mod_cast (n0.trans n12)
    positivity
  have E0 : 0 < E := lt_of_lt_of_le q1 hE1
  refine interval n1 n2 _ _ T n0.le n12 n256 hwf hc l0 l1 t0 t1 hE1 hE2 (fun s s0 s1 he => ?_) side
  constructor
  · have hsum : (0 : ℝ) < (n1 : ℝ) + n2 := by
      have a : (0 : ℝ) < n1 := by exact_mod_cast n0
      have b : (0 : ℝ) < n2 := by exact_mod_cast (n0.trans n12)
      linarith
    have tn : (((n1 + n2).toNat : ℕ) : ℝ) = (n1 : ℝ) + n2 := by
      have : (((n1 + n2).toNat : ℕ) : ℤ) = n1 + n2 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have := tang_below E0 (show (0 : ℝ) < ((n1 : ℝ) + n2) / 512 by positivity) hcc
    rw [hY]
    refine le_trans (le_of_eq ?_) this
    simp only [tangX, eval_add, eval_sub, eval_mul, eval_q, he, tn]
    have := hsum.ne'
    push_cast
    field_simp
  · have ee : E = (1 - s 1) * ((n1 : ℝ) / 256) + s 1 * ((n2 : ℝ) / 256) := by
      rw [← he]
      simp only [EX, eval_add, eval_mul, eval_q, eval_v1]
      push_cast
      ring
    have := chord_above q1 q2 s0 s1 hh1 hh2
    rw [← ee] at this
    rw [hY]
    refine this.trans (le_of_eq ?_)
    simp only [chordX, eval_add, eval_sub, eval_mul, eval_q, eval_v1]
    push_cast
    ring

/-! ## The certificates -/

lemma wf_Gx (side : Bool) (E Y : Ex) (hE : E.wf = true) (hY : Y.wf = true) :
    (Gx side E Y).wf = true := by
  cases side <;> simp [Gx, mnX, lamX, hE, hY]

lemma wf_up (n1 n2 h1 h2 c : ℤ) (n : 0 < (n1 + n2).toNat) (side up : Bool) :
    (Gx side (EX n1 n2) (cond up (chordX h1 h2) (tangX n1 n2 c))).wf = true := by
  have hE : (EX n1 n2).wf = true := by simp [EX]
  refine wf_Gx _ _ _ hE ?_
  have n' : n1 + n2 > 0 := by omega
  cases up <;> simp [tangX, chordX, hE, n']

/-- The trees: which of the sixteen tests of an interval need halving. -/
def T_34 : Bool → Bool → Tree
  | false, false => cutT
  | _, _ => leafT
def T_67 : Bool → Bool → Tree
  | false, false => .cut 2 cutT .leaf
  | false, true => cutT
  | _, _ => leafT
def T_all : Bool → Bool → Tree := fun _ _ => cutT
def T_none : Bool → Bool → Tree := fun _ _ => leafT

lemma c1 : ∀ side up, check (T_none side up)
    (Gx side (EX 1 16) (cond up (chordX 555 278) (tangX 1 16 340))) = true := by decide +kernel
lemma c2 : ∀ side up, check (T_none side up)
    (Gx side (EX 16 32) (cond up (chordX 278 208) (tangX 16 32 236))) = true := by decide +kernel
lemma c3 : ∀ side up, check (T_none side up)
    (Gx side (EX 32 48) (cond up (chordX 208 168) (tangX 32 48 185))) = true := by decide +kernel
lemma c4 : ∀ side up, check (T_none side up)
    (Gx side (EX 48 64) (cond up (chordX 168 139) (tangX 48 64 151))) = true := by decide +kernel
lemma c5 : ∀ side up, check (T_none side up)
    (Gx side (EX 64 128) (cond up (chordX 139 70) (tangX 64 128 98))) = true := by decide +kernel
lemma c6 : ∀ side up, check (T_34 side up)
    (Gx side (EX 128 192) (cond up (chordX 70 29) (tangX 128 192 46))) = true := by decide +kernel
lemma c7 : ∀ side up, check (T_67 side up)
    (Gx side (EX 192 224) (cond up (chordX 29 14) (tangX 192 224 20))) = true := by decide +kernel

/-- The tangent of `-log` at `1`. -/
def topY : Ex := q 1 1 - EX 224 256

lemma c8 : ∀ side up, check (T_all side up)
    (Gx side (EX 224 256) (cond up (chordX 14 0) topY)) = true := by decide +kernel

/-! ## `FF ≥ 0` -/

lemma b1_nonpos {l E t : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1 / 4) (E0 : 0 ≤ E) (E1 : E ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) : b1 l E t ≤ 0 := by
  have z0 : (0 : ℝ) < 1 + l * E := by positivity
  have u0 : (0 : ℝ) < 1 + l := by linarith
  have R0 : 0 ≤ RR l E := div_nonneg E0 z0.le
  have RE : RR l E ≤ E := div_le_self E0 (by nlinarith)
  have S0 : 0 ≤ Sig l E t := by
    unfold Sig
    have : 0 ≤ 1 + l - l * t := by nlinarith
    positivity
  have lR : l * RR l E ≤ 1 / 4 := le_trans (mul_le_mul l1 (RE.trans E1) R0 (by norm_num)) (by norm_num)
  have lR0 : 0 ≤ l * RR l E := mul_nonneg l0 R0
  have h1 : PP l E t * (1 - l * RR l E) ≤ PP l E t * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg S0 u0.le)
  have h2 : PP l E t = Sig l E t * (1 / (1 + l)) := by unfold PP; ring
  have h3 : 1 / (1 + l) + 3 / 2 * l ≤ 47 / 40 := by
    have : 1 / (1 + l) ≤ 1 - 4 / 5 * l := by
      rw [div_le_iff₀ u0]; nlinarith
    linarith
  have h4 : Sig l E t * (1 / (1 + l) + 3 / 2 * l) ≤ Sig l E t * (47 / 40) :=
    mul_le_mul_of_nonneg_left h3 S0
  have h5 : phi l t ≤ 11 / 128 := by
    unfold phi; nlinarith [sq_nonneg (t - 3 / 4 * l)]
  have h6 : l * RR l E * phi l t ≤ 1 / 4 * (11 / 128) :=
    le_trans (mul_le_mul_of_nonneg_left h5 lR0) (mul_le_mul_of_nonneg_right lR (by norm_num))
  unfold b1
  unfold phi at h6 ⊢
  nlinarith [sq_nonneg (Sig l E t - 47 / 80)]

/-- The tail `E ≤ 1/256`, by hand. -/
lemma FF_tail {l E t Y : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1 / 4) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hE : E = exp (-Y)) (Ys : E ≤ 1 / 256) (side : Bool) :
    0 ≤ FF l E t (cond side (m1 l t) (m0 l E t)) Y := by
  have E0 : 0 < E := hE ▸ exp_pos _
  have E1 : E ≤ 1 := Ys.trans (by norm_num)
  have Y5 : 5 ≤ Y := by
    by_contra h
    have h5 : exp (-5) ≤ exp (-Y) := exp_le_exp.2 (by linarith [not_le.1 h])
    have h6 : (1 : ℝ) / 256 < exp (-5) := by
      rw [exp_neg, one_div]
      apply inv_strictAnti₀ (exp_pos _)
      have : exp 5 = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      have h9 := exp_one_lt_d9
      have : exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 := pow_le_pow_left₀ (exp_pos _).le h9.le 5
      exact lt_of_le_of_lt this (by norm_num)
    linarith
  have Y0 : 0 ≤ Y := by linarith
  have EY : E * Y ≤ 1 / 20 := by
    have a : Y * exp (-(Y / 2)) ≤ 3 / 4 := by
      have b := add_one_le_exp (Y / 2 - 1)
      have c : Y / 2 ≤ exp (Y / 2 - 1) := by linarith
      have d : Y / 2 * exp (-(Y / 2)) ≤ exp (-1) := by
        refine (mul_le_mul_of_nonneg_right c (exp_pos (-(Y / 2))).le).trans (le_of_eq ?_)
        rw [← exp_add]; congr 1; ring
      rw [exp_neg 1] at d
      have f : (exp 1)⁻¹ ≤ 3 / 8 := by
        rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
        have := exp_one_gt_d9
        norm_num
        linarith
      linarith
    have s : E = exp (-(Y / 2)) * exp (-(Y / 2)) := by
      rw [hE, ← exp_add]; congr 1; ring
    have h16 : exp (-(Y / 2)) ≤ 1 / 16 := by
      have h0 := (exp_pos (-(Y / 2))).le
      have : exp (-(Y / 2)) ^ 2 ≤ (1 / 16) ^ 2 := by
        rw [sq, ← s]; linarith
      exact (pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num)).1 this
    calc E * Y = (Y * exp (-(Y / 2))) * exp (-(Y / 2)) := by rw [s]; ring
      _ ≤ 3 / 4 * (1 / 16) := mul_le_mul a h16 (exp_pos _).le (by norm_num)
      _ ≤ 1 / 20 := by norm_num
  have z0 : (0 : ℝ) < 1 + l * E := by positivity
  have u0 : (0 : ℝ) < 1 + l := by linarith
  have R0 : 0 ≤ RR l E := div_nonneg E0.le z0.le
  have RE : RR l E ≤ E := div_le_self E0.le (by nlinarith)
  have lR : l * RR l E ≤ 1 / 4 * E := mul_le_mul l1 RE R0 (by norm_num)
  have lR0 : 0 ≤ l * RR l E := mul_nonneg l0 R0
  have S0 : 0 ≤ Sig l E t := by
    unfold Sig
    have : 0 ≤ 1 + l - l * t := by nlinarith
    positivity
  have P0 : 0 ≤ PP l E t := div_nonneg S0 u0.le
  have PR : PP l E t ≤ RR l E := by
    unfold PP Sig RR
    rw [div_le_iff₀ u0, div_mul_eq_mul_div]
    gcongr
    nlinarith
  have PE : PP l E t ≤ E := PR.trans RE
  have SP : Sig l E t = (1 + l) * PP l E t := by unfold PP; field_simp
  have Ssmall : Sig l E t ≤ 1 / 2 := by
    rw [SP]
    have : (1 + l) * PP l E t ≤ (5 / 4) * E := mul_le_mul (by linarith) PE P0 (by norm_num)
    linarith
  -- the multiplier is at least `2/5`
  have hm : 2 / 5 ≤ cond side (m1 l t) (m0 l E t) := by
    have k : 2 / 3 ≤ K2 l := by
      unfold K2
      have a : 2 / 3 ≤ 1 / (1 + 2 * l) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have b : 0 ≤ l / (4 * (1 + l)) := by positivity
      linarith
    cases side
    · have : 0 ≤ 2 * l * Sig l E t ^ 2 := by positivity
      simp only [Bool.cond_false, m0]; linarith
    · have : l * t ^ 2 ≤ l * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ t0 t1) l0
      simp only [Bool.cond_true, m1]; linarith
  set m := cond side (m1 l t) (m0 l E t)
  have hphiT : phi l t ≤ 11 / 128 := by unfold phi; nlinarith [sq_nonneg (t - 3 / 4 * l)]
  have hphiT' : -1 ≤ phi l t := by
    unfold phi; nlinarith [pow_le_one₀ t0 t1 (n := 2), mul_nonneg l0 t0]
  have A : -E ≤ A0 l E t m := by
    have a1 : -(3 / 5 * E) ≤ PP l E t * (m - 1 + l * RR l E) := by
      have : -(3 / 5) ≤ m - 1 + l * RR l E := by linarith
      have h1 := mul_le_mul_of_nonneg_left this P0
      nlinarith
    have a2 : l ^ 3 * RR l E ^ 2 * E / 2 ≤ E / 100 := by
      have l3 : l ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ l0 l1 3
      have R2 : RR l E ^ 2 ≤ 1 := pow_le_one₀ R0 (RE.trans E1)
      have : l ^ 3 * RR l E ^ 2 ≤ (1 / 4) ^ 3 * 1 := mul_le_mul l3 R2 (by positivity) (by norm_num)
      have := mul_le_mul_of_nonneg_right this E0.le
      linarith
    have a3 : 2 * l * RR l E * phi l t ≤ E / 20 := by
      have h1 := mul_le_mul_of_nonneg_left hphiT lR0
      have h2 := mul_le_mul_of_nonneg_right lR (show (0 : ℝ) ≤ 11 / 128 by norm_num)
      have e : 2 * l * RR l E * phi l t = 2 * (l * RR l E * phi l t) := by ring
      linarith
    unfold A0; linarith
  have Bn : 0 ≤ BB l E t := by
    have := b1_nonpos l0 l1 E0.le E1 t0 t1
    have h2 : 0 ≤ l ^ 2 * RR l E ^ 2 := by positivity
    unfold BB; linarith
  have Bu : BB l E t ≤ 452 / 1000 := by
    have h1 : PP l E t * (1 / 2) * (1 + l) ≤ PP l E t * (1 - l * RR l E) * (1 + l) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ P0) u0.le
      linarith
    have h2 : Sig l E t * Sig l E t ≤ Sig l E t * (1 / 2) := mul_le_mul_of_nonneg_left Ssmall S0
    have h3 : PP l E t * (1 / 2) = Sig l E t * (1 / (2 * (1 + l))) := by rw [SP]; field_simp
    have h4 : 2 / 5 ≤ 1 / (2 * (1 + l)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h5 : Sig l E t * (2 / 5) ≤ PP l E t * (1 / 2) := by
      rw [h3]; exact mul_le_mul_of_nonneg_left h4 S0
    have h6 : PP l E t * (1 / 2) ≤ PP l E t * (1 - l * RR l E) :=
      mul_le_mul_of_nonneg_left (by linarith) P0
    have h7 : -(l * RR l E) ≤ l * RR l E * phi l t := by
      have := mul_le_mul_of_nonneg_left hphiT' lR0
      linarith
    have h8 : l ^ 2 * RR l E ^ 2 ≤ (1 / 1000) := by
      have : l * RR l E ≤ 1 / 1000 := by linarith
      have := pow_le_pow_left₀ lR0 this 2
      rw [mul_pow] at this
      linarith
    have h9 : l * RR l E ≤ 1 / 1000 := by linarith
    have hS : Sig l E t ^ 2 - 3 / 2 * l * Sig l E t - Sig l E t * (2 / 5) ≤ Sig l E t / 10 := by
      have := mul_nonneg l0 S0
      nlinarith
    have hS2 : Sig l E t ≤ 1 / 200 := by
      rw [SP]
      have : (1 + l) * PP l E t ≤ (5 / 4) * (1 / 256) :=
        mul_le_mul (by linarith) (PE.trans Ys) P0 (by norm_num)
      linarith
    have e : phi l (Sig l E t) = 1 / 20 - Sig l E t ^ 2 + 3 / 2 * l * Sig l E t := rfl
    unfold BB b1
    rw [e]
    linarith
  have k := kb_nonneg l0 l1 E0.le E1 t0 t1
  have kY : kb l E t * Y ≤ 9 / 160 := by
    have := mul_le_mul_of_nonneg_right k.2 Y0
    linarith
  have f1 : 499 / 1000 * Y ≤ A0 l E t m + Y / 2 := by linarith
  have f2 : 443 / 1000 ≤ 1 / 2 - kb l E t * Y := by linarith
  have f3 : 499 / 1000 * Y * (443 / 1000) ≤ (A0 l E t m + Y / 2) * (1 / 2 - kb l E t * Y) :=
    mul_le_mul f1 f2 (by norm_num) (le_trans (by positivity) f1)
  have f4 : Y * BB l E t ^ 2 ≤ Y * (452 / 1000) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Bn Bu 2) Y0
  unfold FF
  linarith

/-- The discriminant condition holds for every `Y ≥ 0`. -/
theorem FF_nonneg {l t Y : ℝ} (l0 : 0 < l) (l1 : l ≤ 1 / 4) (t0 : 0 ≤ t) (t1 : t ≤ 1) (Y0 : 0 ≤ Y)
    (side : Bool) : 0 ≤ FF l (exp (-Y)) t (cond side (m1 l t) (m0 l (exp (-Y)) t)) Y := by
  set E := exp (-Y) with hE
  have E0 : 0 < E := exp_pos _
  have E1 : E ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hY : Y = -Real.log E := by rw [hE, Real.log_exp]; ring
  -- upper bounds of `-log` at the ends
  have u1 : -Real.log (((1 : ℤ) : ℝ) / 256) ≤ ((555 : ℤ) : ℝ) / 100 :=
    log_hi (by norm_num) (by norm_num) 20 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have u2 : -Real.log (((16 : ℤ) : ℝ) / 256) ≤ ((278 : ℤ) : ℝ) / 100 :=
    log_hi (by norm_num) (by norm_num) 14 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have u3 : -Real.log (((32 : ℤ) : ℝ) / 256) ≤ ((208 : ℤ) : ℝ) / 100 :=
    log_hi (by norm_num) (by norm_num) 12 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have u4 : -Real.log (((48 : ℤ) : ℝ) / 256) ≤ ((168 : ℤ) : ℝ) / 100 :=
    log_hi (by norm_num) (by norm_num) 12 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have u5 : -Real.log (((64 : ℤ) : ℝ) / 256) ≤ ((139 : ℤ) : ℝ) / 100 :=
    log_hi (by norm_num) (by norm_num) 10 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have u6 : -Real.log (((128 : ℤ) : ℝ) / 256) ≤ ((70 : ℤ) : ℝ) / 100 :=
    log_hi (by norm_num) (by norm_num) 8 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have u7 : -Real.log (((192 : ℤ) : ℝ) / 256) ≤ ((29 : ℤ) : ℝ) / 100 :=
    log_hi (by norm_num) (by norm_num) 7 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have u8 : -Real.log (((224 : ℤ) : ℝ) / 256) ≤ ((14 : ℤ) : ℝ) / 100 :=
    log_hi (by norm_num) (by norm_num) 7 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have u9 : -Real.log (((256 : ℤ) : ℝ) / 256) ≤ ((0 : ℤ) : ℝ) / 100 := by norm_num
  -- lower bounds at the middles
  have d1 : ((340 : ℤ) : ℝ) / 100 ≤ -Real.log ((((1 : ℤ) : ℝ) + ((16 : ℤ) : ℝ)) / 512) :=
    log_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have d2 : ((236 : ℤ) : ℝ) / 100 ≤ -Real.log ((((16 : ℤ) : ℝ) + ((32 : ℤ) : ℝ)) / 512) :=
    log_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have d3 : ((185 : ℤ) : ℝ) / 100 ≤ -Real.log ((((32 : ℤ) : ℝ) + ((48 : ℤ) : ℝ)) / 512) :=
    log_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have d4 : ((151 : ℤ) : ℝ) / 100 ≤ -Real.log ((((48 : ℤ) : ℝ) + ((64 : ℤ) : ℝ)) / 512) :=
    log_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have d5 : ((98 : ℤ) : ℝ) / 100 ≤ -Real.log ((((64 : ℤ) : ℝ) + ((128 : ℤ) : ℝ)) / 512) :=
    log_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have d6 : ((46 : ℤ) : ℝ) / 100 ≤ -Real.log ((((128 : ℤ) : ℝ) + ((192 : ℤ) : ℝ)) / 512) :=
    log_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have d7 : ((20 : ℤ) : ℝ) / 100 ≤ -Real.log ((((192 : ℤ) : ℝ) + ((224 : ℤ) : ℝ)) / 512) :=
    log_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rcases le_total E (1 / 256) with a | a
  · exact FF_tail l0.le l1 t0 t1 hE a side
  have a' : (((1 : ℤ) : ℝ)) / 256 ≤ E := by simpa using a
  rcases le_total E (((16 : ℤ) : ℝ) / 256) with b2 | b2
  · exact inner 1 16 555 278 340 T_none (by norm_num) (by norm_num) (by norm_num) u1 u2 d1
      (wf_up 1 16 555 278 340 (by decide)) c1 l0 l1 t0 t1 a' b2 hY side
  rcases le_total E (((32 : ℤ) : ℝ) / 256) with b3 | b3
  · exact inner 16 32 278 208 236 T_none (by norm_num) (by norm_num) (by norm_num) u2 u3 d2
      (wf_up 16 32 278 208 236 (by decide)) c2 l0 l1 t0 t1 b2 b3 hY side
  rcases le_total E (((48 : ℤ) : ℝ) / 256) with b4 | b4
  · exact inner 32 48 208 168 185 T_none (by norm_num) (by norm_num) (by norm_num) u3 u4 d3
      (wf_up 32 48 208 168 185 (by decide)) c3 l0 l1 t0 t1 b3 b4 hY side
  rcases le_total E (((64 : ℤ) : ℝ) / 256) with b5 | b5
  · exact inner 48 64 168 139 151 T_none (by norm_num) (by norm_num) (by norm_num) u4 u5 d4
      (wf_up 48 64 168 139 151 (by decide)) c4 l0 l1 t0 t1 b4 b5 hY side
  rcases le_total E (((128 : ℤ) : ℝ) / 256) with b6 | b6
  · exact inner 64 128 139 70 98 T_none (by norm_num) (by norm_num) (by norm_num) u5 u6 d5
      (wf_up 64 128 139 70 98 (by decide)) c5 l0 l1 t0 t1 b5 b6 hY side
  rcases le_total E (((192 : ℤ) : ℝ) / 256) with b7 | b7
  · exact inner 128 192 70 29 46 T_34 (by norm_num) (by norm_num) (by norm_num) u6 u7 d6
      (wf_up 128 192 70 29 46 (by decide)) c6 l0 l1 t0 t1 b6 b7 hY side
  rcases le_total E (((224 : ℤ) : ℝ) / 256) with b8 | b8
  · exact inner 192 224 29 14 20 T_67 (by norm_num) (by norm_num) (by norm_num) u7 u8 d7
      (wf_up 192 224 29 14 20 (by decide)) c7 l0 l1 t0 t1 b7 b8 hY side
  have b9 : E ≤ ((256 : ℤ) : ℝ) / 256 := by simpa using E1
  have q1 : (0 : ℝ) < ((224 : ℤ) : ℝ) / 256 := by norm_num
  have q2 : (0 : ℝ) < ((256 : ℤ) : ℝ) / 256 := by norm_num
  refine interval 224 256 topY (chordX 14 0) T_all (by norm_num) (by norm_num) (by norm_num)
    (fun sd up => wf_Gx sd _ _ (by simp [EX]) (by cases up <;> simp [topY, chordX, EX])) c8 l0 l1 t0 t1 b8 b9
    (fun s s0 s1 he => ?_) side
  constructor
  · have h := Real.log_le_sub_one_of_pos E0
    have e : topY.eval s = 1 - E := by
      simp only [topY, eval_sub, eval_q, he]; norm_num
    rw [e, hY]; linarith
  · have ee : E = (1 - s 1) * (((224 : ℤ) : ℝ) / 256) + s 1 * (((256 : ℤ) : ℝ) / 256) := by
      rw [← he]
      simp only [EX, eval_add, eval_mul, eval_q, eval_v1]
      push_cast
      ring
    have := chord_above q1 q2 s0 s1 u8 u9
    rw [← ee] at this
    rw [hY]
    refine this.trans (le_of_eq ?_)
    simp only [chordX, eval_add, eval_sub, eval_mul, eval_q, eval_v1]
    push_cast
    ring

/-! ## The inequality -/

/-- The inequality behind (V1), (V2), (V3), divided by `λ`. -/
theorem reduced {l t Y N w : ℝ} (l0 : 0 < l) (l1 : l ≤ 1 / 4) (t0 : 0 ≤ t) (t1 : t ≤ 1) (Y0 : 0 ≤ Y)
    (N1 : RR l (exp (-Y)) ≤ N) (N2 : N ≤ exp (-Y)) (hw : Y = 0 → w = 0) (side : Bool) :
    let E := exp (-Y)
    let R := RR l E
    let s := Sig l E t
    let P := PP l E t
    let m := cond side (m1 l t) (m0 l E t)
    0 ≤ P * m - P * (1 - l * R) * (1 - w) ^ 2
      + (Y / 2 + (-(9 / 10) - 2 * s ^ 2 + 3 * l * s) * w + w ^ 2 / (2 * Y))
      - l * (N / 2 + (-(9 / 10) - 2 * t ^ 2 + 3 * l * t) * R * (1 - w)
          + R ^ 2 * (1 - w) ^ 2 / (2 * N)) := by
  intro E R s P m
  have hE : E = exp (-Y) := rfl
  have hR : R = RR l E := rfl
  have hs : s = Sig l E t := rfl
  have hP : P = PP l E t := rfl
  have hm : m = cond side (m1 l t) (m0 l E t) := rfl
  have N1' : R ≤ N := N1
  have N2' : N ≤ E := N2
  clear_value m P s R E
  have F : 0 ≤ FF l E t m Y := by rw [hm, hE]; exact FF_nonneg l0 l1 t0 t1 Y0 side
  have E0 : 0 < E := hE ▸ exp_pos _
  have E1 : E ≤ 1 := hE ▸ exp_le_one_iff.2 (by linarith)
  have z0 : (0 : ℝ) < 1 + l * E := by nlinarith
  have R0 : 0 < R := hR ▸ div_pos E0 z0
  have N0 : 0 < N := lt_of_lt_of_le R0 N1'
  have hRE : E - R = l * R * E := by
    rw [hR]; unfold RR; field_simp; ring
  have EY : E * Y ≤ 3 / 8 := by
    have b := add_one_le_exp (Y - 1)
    have c : Y ≤ exp (Y - 1) := by linarith
    have d : Y * exp (-Y) ≤ exp (-1) := by
      refine (mul_le_mul_of_nonneg_right c (exp_pos (-Y)).le).trans (le_of_eq ?_)
      rw [← exp_add]; congr 1; ring
    rw [exp_neg 1, ← hE] at d
    have f : (exp 1)⁻¹ ≤ 3 / 8 := by
      rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := exp_one_gt_d9
      norm_num
      linarith
    linarith
  have k := kb_nonneg l0.le l1 E0.le E1 t0 t1
  have kY : kb l E t * Y < 1 / 2 := by
    have := mul_le_mul_of_nonneg_right k.2 Y0
    linarith
  -- the three coefficients
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = P * (m - 1 + l * R) + Y / 2 - l * ((N - R) ^ 2 / (2 * N))
      - 2 * l * R * phi l t := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = b1 l E t + l / 2 * (R ^ 2 / N - R) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = P * (1 - l * R) + l * R ^ 2 / (2 * N) := ⟨_, rfl⟩
  have expand : P * m - P * (1 - l * R) * (1 - w) ^ 2
      + (Y / 2 + (-(9 / 10) - 2 * s ^ 2 + 3 * l * s) * w + w ^ 2 / (2 * Y))
      - l * (N / 2 + (-(9 / 10) - 2 * t ^ 2 + 3 * l * t) * R * (1 - w)
          + R ^ 2 * (1 - w) ^ 2 / (2 * N))
      = A + 2 * b * w + (w ^ 2 / (2 * Y) - c * w ^ 2) := by
    have e1 : b1 l E t = P * (1 - l * R) - 1 / 2 + phi l s + l * R * phi l t := by
      rw [hP, hR, hs]; rfl
    rw [hA, hb, hc, e1]
    unfold phi
    field_simp
    ring
  rw [expand]
  have AF : A0 l E t m + Y / 2 ≤ A := by
    have h1 : (N - R) ^ 2 / (2 * N) ≤ (E - R) ^ 2 / (2 * E) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have h2 : (E - R) ^ 2 * N - (N - R) ^ 2 * E = (E - N) * (E * N - R ^ 2) := by ring
      have h3 : R ^ 2 ≤ E * N := by
        rw [sq]; exact mul_le_mul (N1'.trans N2') N1' R0.le E0.le
      have h4 : 0 ≤ (E - N) * (E * N - R ^ 2) := mul_nonneg (by linarith) (by linarith)
      linarith
    have h5 : (E - R) ^ 2 / (2 * E) = l ^ 2 * R ^ 2 * E / 2 := by
      rw [hRE]; field_simp
    have h6 := mul_le_mul_of_nonneg_left (h1.trans_eq h5) l0.le
    have e : A0 l E t m = P * (m - 1 + l * R) - l ^ 3 * R ^ 2 * E / 2 - 2 * l * R * phi l t := by
      rw [hP, hR]; rfl
    rw [hA, e]
    linarith
  have bB : b ^ 2 ≤ BB l E t ^ 2 := by
    have hb1 := b1_nonpos l0.le l1 E0.le E1 t0 t1
    have u1 : R ^ 2 / N - R ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ N0, sq]
      exact mul_le_mul_of_nonneg_left N1' R0.le
    have u2 : -(l * R ^ 2) ≤ R ^ 2 / N - R := by
      have h1 : R ^ 2 / E ≤ R ^ 2 / N := div_le_div_of_nonneg_left (sq_nonneg _) N0 N2'
      have h2 : R ^ 2 / E = R - l * R ^ 2 := by
        rw [div_eq_iff E0.ne']
        linear_combination (-R) * hRE
      linarith
    have v1 : l / 2 * (R ^ 2 / N - R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) u1
    have v2 : l / 2 * (-(l * R ^ 2)) ≤ l / 2 * (R ^ 2 / N - R) :=
      mul_le_mul_of_nonneg_left u2 (by linarith)
    have e : BB l E t = l ^ 2 * R ^ 2 / 2 - b1 l E t := by rw [hR]; rfl
    have h1 : b ≤ 0 := by rw [hb]; linarith
    have h2 : -(BB l E t) ≤ b := by rw [hb, e]; linarith
    have h3 : 0 ≤ BB l E t := by linarith
    exact sq_le_sq' h2 (h1.trans h3)
  have cK : c ≤ kb l E t := by
    have h1 : R ^ 2 / N ≤ R := by
      rw [div_le_iff₀ N0, sq]; exact mul_le_mul_of_nonneg_left N1' R0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ l / 2 by linarith)
    have e : kb l E t = P * (1 - l * R) + l * R / 2 := by rw [hP, hR]; rfl
    have e2 : l * R ^ 2 / (2 * N) = l / 2 * (R ^ 2 / N) := by ring
    rw [hc, e, e2]
    linarith
  unfold FF at F
  have Apos : 0 ≤ A0 l E t m + Y / 2 := by
    have : 0 ≤ Y * BB l E t ^ 2 := mul_nonneg Y0 (sq_nonneg _)
    exact nonneg_of_mul_nonneg_left (show 0 ≤ (A0 l E t m + Y / 2) * (1 / 2 - kb l E t * Y) by linarith)
      (by linarith)
  have A0' : 0 ≤ A := Apos.trans AF
  rcases Y0.eq_or_lt with hY | hY
  · rw [hw hY.symm]; simpa using A0'
  · obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 / (2 * Y) - c := ⟨_, rfl⟩
    have gY : 1 / 2 - kb l E t * Y ≤ γ * Y := by
      have : γ * Y = 1 / 2 - c * Y := by rw [hγ]; field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_right cK hY.le
      linarith
    have gpos : 0 < γ := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hY.le
      linarith
    have disc : b ^ 2 ≤ A * γ := by
      have h1 : Y * BB l E t ^ 2 ≤ A * (γ * Y) :=
        le_trans (show Y * BB l E t ^ 2 ≤ (A0 l E t m + Y / 2) * (1 / 2 - kb l E t * Y) by linarith)
          (mul_le_mul AF gY (by linarith) A0')
      have h2 : BB l E t ^ 2 * Y ≤ A * γ * Y := by
        rw [mul_comm (BB l E t ^ 2), mul_assoc]; exact h1
      exact bB.trans (le_of_mul_le_mul_right h2 hY)
    have goal : w ^ 2 / (2 * Y) - c * w ^ 2 = γ * w ^ 2 := by rw [hγ]; ring
    rw [goal]
    have h1 : 0 ≤ γ * (A + 2 * b * w + γ * w ^ 2) := by
      have : γ * (A + 2 * b * w + γ * w ^ 2) = (γ * w + b) ^ 2 + (A * γ - b ^ 2) := by ring
      rw [this]
      have := sq_nonneg (γ * w + b)
      linarith
    exact nonneg_of_mul_nonneg_right h1 gpos

end FPL.Disp.Low

#print axioms FPL.Disp.Low.reduced
