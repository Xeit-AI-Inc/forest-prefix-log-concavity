import FPL.Disp.Joint.Cert
import FPL.Disp.Cert.PolyPos
import FPL.Disp.Mixed.Pointwise

/-!
# 5.6(b): the polynomial certificate for one condition of 5.M

`Typ` describes one condition of 5.M (which message, which price, which multiplier).  `iP1 … iP4` are the four
polynomials of a cell with `e^{-Y}` in `[e0,e1]`, `tP1 … tP4` those of the cell `e^{-Y} ∈ [0,e1]`, `zP` the one of
`Y = 0`.  `int_sound`, `tail_sound`, `zero_sound` turn their positivity on `[0,1]³` into `Holds`.  The three variables
are: the position of `λ` in `[lo,hi]`, the position of `e^{-Y}`, and `t = x / xmax`.

Every coefficient of the data is a polynomial in `λ - 2`, so one set of data serves a long range of activities; the
range of a `Par` is the range of one box, and several boxes share the data.  The target is `Bt(λ) - 1/(4 (1 + λ))`
with a polynomial `Bt`.

S is claimed, not established.
-/

open Finset

noncomputable section

namespace FPL.Disp.Mixed

open FPL FPL.Disp.Poly

/-! ## Data: cubic polynomials in `y/q` whose coefficients are polynomials in `l - 2` -/

def qx (a : ℚ) : Ex := Ex.q a.num a.den

@[simp] lemma eval_qx (v : ℕ → ℝ) (a : ℚ) : (qx a).eval v = (a : ℝ) := by
  rw [qx, Ex.eval_q, Rat.cast_def]

/-- A polynomial in `l - 2`: the list of its coefficients. -/
abbrev Lp := List ℚ

noncomputable def Lp.ev : Lp → ℝ → ℝ
  | [], _ => 0
  | [a], _ => a
  | a :: b :: t, l => a + (l - 2) * Lp.ev (b :: t) l

/-- The same polynomial as an expression; `lam` stands for `l`. -/
def Lp.ex : Lp → Ex → Ex
  | [], _ => qx 0
  | [a], _ => qx a
  | a :: b :: t, lam => qx a + (lam - qx 2) * Lp.ex (b :: t) lam

lemma Lp.eval_ex (v : ℕ → ℝ) (lam : Ex) : ∀ a : Lp, (Lp.ex a lam).eval v = Lp.ev a (lam.eval v)
  | [] => by simp [Lp.ex, Lp.ev]
  | [a] => by simp [Lp.ex, Lp.ev]
  | a :: b :: t => by
    simp [Lp.ex, Lp.ev, Lp.eval_ex v lam (b :: t)]

lemma Lp.ev_cons (a : ℚ) (t : Lp) (l : ℝ) : Lp.ev (a :: t) l = a + (l - 2) * Lp.ev t l := by
  cases t <;> simp [Lp.ev]

structure Tb where
  c0 : Lp
  c1 : Lp
  c2 : Lp
  c3 : Lp

noncomputable def Tb.ev (T : Tb) (l τ : ℝ) : ℝ :=
  Lp.ev T.c0 l + Lp.ev T.c1 l * τ + Lp.ev T.c2 l * τ ^ 2 + Lp.ev T.c3 l * τ ^ 3

/-- `D³ · T(N/D)`, the coefficients taken at `lam`. -/
def Tb.hom (T : Tb) (lam N D : Ex) : Ex :=
  Lp.ex T.c0 lam * (D * D * D) + Lp.ex T.c1 lam * (N * (D * D)) + Lp.ex T.c2 lam * (N * N * D)
    + Lp.ex T.c3 lam * (N * N * N)

lemma eval_hom (v : ℕ → ℝ) (T : Tb) (lam N D : Ex) (h : D.eval v ≠ 0) :
    (T.hom lam N D).eval v = D.eval v ^ 3 * T.ev (lam.eval v) (N.eval v / D.eval v) := by
  simp only [Tb.hom, Tb.ev, Ex.eval_add, Ex.eval_mul, Lp.eval_ex]
  field_simp

structure Msg where
  g0 : Tb
  g1 : Tb
  g2 : Tb
  h11 : Tb
  h12 : Tb
  h22 : Tb
  c : Tb

structure Prc where
  g0 : Tb
  g1 : Tb
  g2 : Tb
  h11 : Tb
  h12 : Tb
  h22 : Tb
  cv : Tb

/-- One condition: `eA` the label of the child's `e`, `isK` the multiplier `K - th(x)` (else `th(p)`), `root`: `x = 0`. -/
structure Typ where
  eA : Bool
  isK : Bool
  th : Tb
  msg : Msg
  pr : Prc
  root : Bool

/-- The range of `λ` of a box and the polynomial `Bt` of the target. -/
structure Par where
  lo : ℚ
  hi : ℚ
  B : Lp

/-- A cell of `e^{-Y}` with its bounds for logarithms. -/
structure Iv where
  e0 : ℚ
  e1 : ℚ
  la : ℚ
  lb : ℚ
  Lm : ℚ
  h0 : ℚ
  h1 : ℚ
  c : ℚ
  em : ℚ

variable (P : Par) (I : Iv) (T : Typ)

def ra : ℚ := P.lo * I.e0
def rb : ℚ := P.hi * I.e1
def rm : ℚ := (ra P I + rb P I) / 2
def e2 : ℚ := if T.eA then 1 else 0

def aLam : Ex := qx P.lo + qx (P.hi - P.lo) * Ex.v0
def aE : Ex := qx I.e0 + qx (I.e1 - I.e0) * Ex.v1
def aU : Ex := qx 1 + aLam P
def aZ : Ex := qx 1 + aLam P * aE I
def aD : Ex := aU P + aLam P * aE I
def aT : Ex := if T.root then qx 0 else Ex.v2
def aDt : Ex := aD P I - aT T * aLam P
def aH : Ex := qx I.la + qx ((I.lb - I.la) / (rb P I - ra P I)) * (aLam P * aE I - qx (ra P I))
def aEta : Ex := qx I.Lm + qx (1 / (1 + rm P I)) * (aLam P * aE I - qx (rm P I))
def aYhi : Ex := qx I.h0 + qx (I.h1 - I.h0) * Ex.v1
def aYlo : Ex := qx (I.c + 1) - qx (1 / I.em) * aE I
/-- `λ` times a lower bound for `K`. -/
def aKL : Ex := aLam P * (qx 1 + Lp.ex P.B (aLam P)) + qx (7 / 50)

def atP (t : Tb) : Ex := t.hom (aLam P) (aDt P I T * aE I * aU P) (aD P I * aZ P I)
def atX (t : Tb) : Ex := t.hom (aLam P) (aT T * aU P) (aD P I)

def d3 : Ex := aD P I * aD P I * aD P I
def z2 : Ex := aZ P I * aZ P I
def rho2 : Ex := aLam P * aE I * (aLam P * aE I)

/-- The multiplier term, without the factor `h`. -/
def mu0 : Ex :=
  if T.isK then (aKL P * d3 P I - atX P I T T.th * aLam P) * aDt P I T * aE I * (z2 P I * aZ P I)
  else atP P I T T.th * aDt P I T * aLam P * aE I

/-! ### Cells with `e0 > 0` -/

def k11 : Ex := aDt P I T * aLam P * aE I * aU P * (aD P I * aD P I) * aH P I + rho2 P I * atX P I T T.msg.h11
def k12 : Ex := aDt P I T * aLam P * aE I * qx (1 / 8) * (aD P I * aD P I) * aH P I + rho2 P I * atX P I T T.msg.h12
def k22 : Ex := aDt P I T * aE I * qx (7 / 50) * aU P * (aD P I * aD P I) * aH P I + rho2 P I * atX P I T T.msg.h22

def s11 (Y : Ex) : Ex := atP P I T T.pr.h11 * aH P I - Y * k11 P I T * aZ P I
def s12 (Y : Ex) : Ex := atP P I T T.pr.h12 * aH P I - Y * k12 P I T * aZ P I
def s22 (Y : Ex) : Ex := atP P I T T.pr.h22 * aH P I - Y * k22 P I T * aZ P I

def bb1 : Ex := (k11 P I T + qx (e2 T) * k12 P I T) * aZ P I
  + qx (1 / 2) * (atP P I T T.pr.g1 * aH P I + aLam P * aE I * atX P I T T.msg.g1 * z2 P I * aH P I)
def bb2 : Ex := (k12 P I T + qx (e2 T) * k22 P I T) * aZ P I
  + qx (1 / 2) * (atP P I T T.pr.g2 * aH P I + aLam P * aE I * atX P I T T.msg.g2 * z2 P I * aH P I)

def mm : Ex :=
  mu0 P I T * aH P I
    - atX P I T T.msg.g0 * aEta P I * aD P I * (z2 P I * z2 P I) * aH P I
    - aLam P * aE I * (atX P I T T.msg.g1 + qx (e2 T) * atX P I T T.msg.g2) * aD P I * (z2 P I * aZ P I) * aH P I
    - (k11 P I T + qx (2 * e2 T) * k12 P I T + qx (e2 T * e2 T) * k22 P I T) * aD P I * z2 P I
    - atX P I T T.msg.c * aD P I * (z2 P I * z2 P I) * aH P I
    + atP P I T T.pr.cv * aD P I * aZ P I * aH P I

def mY (Y : Ex) : Ex := mm P I T + atP P I T T.pr.g0 * Y * aD P I * aZ P I * aH P I
def det (Y : Ex) : Ex := s11 P I T Y * s22 P I T Y - s12 P I T Y * s12 P I T Y
def adj (Y : Ex) : Ex :=
  bb1 P I T * bb1 P I T * s22 P I T Y - qx 2 * bb1 P I T * bb2 P I T * s12 P I T Y
    + bb2 P I T * bb2 P I T * s11 P I T Y

def iP1 : Ex := s11 P I T (aYhi I) - qx (1 / 1000000)
def iP2 : Ex := det P I T (aYhi I) - qx (1 / 1000000)
def iP3 : Ex := mY P I T (aYlo I) * det P I T (aYlo I) - aYlo I * adj P I T (aYlo I) * (aD P I * aZ P I)
def iP4 : Ex := mY P I T (aYhi I) * det P I T (aYhi I) - aYhi I * adj P I T (aYhi I) * (aD P I * aZ P I)
def zP : Ex := mm P I T

/-! ### The cell `e0 = 0` -/

def l11 : Ex := aLam P * (aDt P I T * aU P * (aD P I * aD P I))
  + aLam P * qx (rb P I / I.lb) * atX P I T T.msg.h11
def l12 : Ex := aLam P * (aDt P I T * qx (1 / 8) * (aD P I * aD P I))
  + aLam P * qx (rb P I / I.lb) * atX P I T T.msg.h12
def l22 : Ex := aDt P I T * qx (7 / 50) * aU P * (aD P I * aD P I)
  + aLam P * qx (rb P I / I.lb) * atX P I T T.msg.h22

def a11 : Ex := atP P I T T.pr.h11 - qx (I.h1 * I.e1) * l11 P I T * aZ P I
def a12 : Ex := atP P I T T.pr.h12 - qx (I.h1 * I.e1) * l12 P I T * aZ P I
def a22 : Ex := atP P I T T.pr.h22 - qx (I.h1 * I.e1) * l22 P I T * aZ P I

def cc1 : Ex := aE I * (l11 P I T + qx (e2 T) * l12 P I T) * aZ P I
  + qx (1 / 2) * (atP P I T T.pr.g1 + aLam P * aE I * atX P I T T.msg.g1 * z2 P I)
def cc2 : Ex := aE I * (l12 P I T + qx (e2 T) * l22 P I T) * aZ P I
  + qx (1 / 2) * (atP P I T T.pr.g2 + aLam P * aE I * atX P I T T.msg.g2 * z2 P I)

def tm : Ex :=
  mu0 P I T
    - atX P I T T.msg.g0 * aEta P I * aD P I * (z2 P I * z2 P I)
    - aLam P * aE I * (atX P I T T.msg.g1 + qx (e2 T) * atX P I T T.msg.g2) * aD P I * (z2 P I * aZ P I)
    - aE I * (l11 P I T + qx (2 * e2 T) * l12 P I T + qx (e2 T * e2 T) * l22 P I T) * aD P I * z2 P I
    - atX P I T T.msg.c * aD P I * (z2 P I * z2 P I)
    + atP P I T T.pr.cv * aD P I * aZ P I

def tdet : Ex := a11 P I T * a22 P I T - a12 P I T * a12 P I T
def tadj : Ex := cc1 P I T * cc1 P I T * a22 P I T - qx 2 * cc1 P I T * cc2 P I T * a12 P I T
  + cc2 P I T * cc2 P I T * a11 P I T

def tP1 : Ex := a11 P I T - qx (1 / 1000000)
def tP2 : Ex := tdet P I T - qx (1 / 1000000)
def tP3 : Ex := atP P I T T.pr.g0 * tdet P I T - tadj P I T
def tP4 : Ex := (tm P I T + atP P I T T.pr.g0 * qx I.c * aD P I * aZ P I) * tdet P I T
  - qx I.c * tadj P I T * (aD P I * aZ P I)

/-! ## Meaning -/

noncomputable def Kre (l : ℝ) : ℝ := 1 + Lp.ev P.B l + (7 / 50) / l

/-- The condition at `(l, Y, x, w)`. -/
def Holds (l Y x w1 w2 : ℝ) : Prop :=
  T.msg.g0.ev l (x / qq l) * etaY l Y
      + rY l Y * (T.msg.g1.ev l (x / qq l) * (1 - w1) + T.msg.g2.ev l (x / qq l) * (e2 T - w2))
      + rY l Y ^ 2 / etaY l Y * q2 (T.msg.h11.ev l (x / qq l)) (T.msg.h12.ev l (x / qq l)) (T.msg.h22.ev l (x / qq l))
          (1 - w1) (e2 T - w2)
      + T.msg.c.ev l (x / qq l)
    ≤ (if T.isK then Kre P l - T.th.ev l (x / qq l) else T.th.ev l (pY l x Y / qq l)) * pY l x Y
      - pY l x Y * (1 - rY l Y) * q2 (1 + l) (1 / 8) ((7 / 50) * (1 + l) / l) (1 - w1) (e2 T - w2)
      + (T.pr.g0.ev l (pY l x Y / qq l) * Y
          + (T.pr.g1.ev l (pY l x Y / qq l) * w1 + T.pr.g2.ev l (pY l x Y / qq l) * w2)
          + q2 (T.pr.h11.ev l (pY l x Y / qq l)) (T.pr.h12.ev l (pY l x Y / qq l)) (T.pr.h22.ev l (pY l x Y / qq l))
              w1 w2 / Y
          + T.pr.cv.ev l (pY l x Y / qq l))

/-- What the data of a message must satisfy. -/
structure MsgOk (M : Msg) (l : ℝ) : Prop where
  g0 : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → 0 ≤ M.g0.ev l τ
  psd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ∀ v1 v2, 0 ≤ q2 (M.h11.ev l τ) (M.h12.ev l τ) (M.h22.ev l τ) v1 v2

lemma psd_of_form {s11 s12 s22 : ℝ} (h : ∀ v1 v2, 0 ≤ q2 s11 s12 s22 v1 v2) :
    0 ≤ s11 ∧ 0 ≤ s22 ∧ 0 ≤ s11 * s22 - s12 ^ 2 := by
  have a : 0 ≤ s11 := by simpa [q2] using h 1 0
  have b : 0 ≤ s22 := by simpa [q2] using h 0 1
  refine ⟨a, b, ?_⟩
  rcases a.eq_or_lt with z | z
  · have c : s12 = 0 := by
      by_contra n
      have := h (-(s22 + 1) / (2 * s12)) 1
      have e : q2 s11 s12 s22 (-(s22 + 1) / (2 * s12)) 1 = -1 := by
        unfold q2; rw [← z]; field_simp; ring
      rw [e] at this; linarith
    rw [← z, c]; simp
  · have := h (-s12) s11
    have e : q2 s11 s12 s22 (-s12) s11 = s11 * (s11 * s22 - s12 ^ 2) := by unfold q2; ring
    rw [e] at this
    exact nonneg_of_mul_nonneg_right this z

lemma qm_psd {l : ℝ} (hl : 0 < l) (v1 v2 : ℝ) : 0 ≤ q2 (1 + l) (1 / 8) ((7 / 50) * (1 + l) / l) v1 v2 := by
  have h4 : 4 ≤ (1 + l) ^ 2 / l := by
    rw [le_div_iff₀ hl]; nlinarith [sq_nonneg (l - 1)]
  have e : (1 + l) * q2 (1 + l) (1 / 8) ((7 / 50) * (1 + l) / l) v1 v2
      = ((1 + l) * v1 + v2 / 8) ^ 2 + ((7 / 50) * ((1 + l) ^ 2 / l) - 1 / 64) * v2 ^ 2 := by
    unfold q2; field_simp; ring
  have : 0 ≤ (1 + l) * q2 (1 + l) (1 / 8) ((7 / 50) * (1 + l) / l) v1 v2 := by
    rw [e]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right this (by linarith)

/-! ## Logarithms -/

lemma log_chord {a b x la lb : ℝ} (ha : 0 ≤ a) (hab : a < b) (h1 : a ≤ x) (h2 : x ≤ b)
    (A : la ≤ Real.log (1 + a)) (B : lb ≤ Real.log (1 + b)) :
    la + (lb - la) / (b - a) * (x - a) ≤ Real.log (1 + x) := by
  set θ := (x - a) / (b - a) with hθ
  have d : 0 < b - a := by linarith
  have t0 : 0 ≤ θ := div_nonneg (by linarith) d.le
  have t1 : θ ≤ 1 := (div_le_one d).2 (by linarith)
  have ex : (1 - θ) * (1 + a) + θ * (1 + b) = 1 + x := by
    rw [hθ]; field_simp; ring
  have c := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (show (0:ℝ) < 1 + a by linarith))
    (Set.mem_Ioi.2 (show (0:ℝ) < 1 + b by linarith)) (show (0 : ℝ) ≤ 1 - θ by linarith) t0 (by ring)
  simp only [smul_eq_mul] at c
  rw [ex] at c
  have e : la + (lb - la) / (b - a) * (x - a) = (1 - θ) * la + θ * lb := by
    rw [hθ]; field_simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left A (show 0 ≤ 1 - θ by linarith), mul_le_mul_of_nonneg_left B t0]

lemma log_tang {x m L : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (h : Real.log (1 + m) ≤ L) :
    Real.log (1 + x) ≤ L + 1 / (1 + m) * (x - m) := by
  have a : 0 < 1 + x := by linarith
  have b : 0 < 1 + m := by linarith
  have := Real.log_le_sub_one_of_pos (div_pos a b)
  rw [Real.log_div a.ne' b.ne'] at this
  have e : (1 + x) / (1 + m) - 1 = 1 / (1 + m) * (x - m) := by field_simp; ring
  linarith

lemma lo_log {r la : ℚ} (h : Joint.logLo (1 / (1 + r)) la = true) : (la : ℝ) ≤ Real.log (1 + (r : ℝ)) := by
  have := Joint.logLo_sound h
  push_cast at this
  rwa [one_div, Real.log_inv, neg_neg] at this

lemma hi_log {r L : ℚ} (h : Joint.logHi (1 / (1 + r)) L = true) : Real.log (1 + (r : ℝ)) ≤ (L : ℝ) := by
  have := Joint.logHi_sound h
  push_cast at this
  rwa [one_div, Real.log_inv, neg_neg] at this

/-! ## The cube -/

/-- `t` as used: `0` at a root. -/
def tre (t : ℝ) : ℝ := if T.root then 0 else t

lemma eval_aT (v : ℕ → ℝ) : (aT T).eval v = tre T (v 2) := by
  unfold aT tre; split <;> simp

/-- The real point `(l, E, t)` and the cube point. -/
structure At (v : ℕ → ℝ) (l E : ℝ) : Prop where
  lam : (aLam P).eval v = l
  e : (aE I).eval v = E
  l0 : 0 < l
  E0 : 0 ≤ E
  E1 : E ≤ 1
  t0 : 0 ≤ tre T (v 2)
  t1 : tre T (v 2) ≤ 1

section
variable {P I T} {v : ℕ → ℝ} {l E : ℝ}

lemma e_u (h : At P I T v l E) : (aU P).eval v = 1 + l := by simp [aU, h.lam]
lemma e_z (h : At P I T v l E) : (aZ P I).eval v = 1 + l * E := by simp [aZ, h.lam, h.e]
lemma e_d (h : At P I T v l E) : (aD P I).eval v = 1 + l + l * E := by simp [aD, aU, h.lam, h.e]
lemma e_dt (h : At P I T v l E) : (aDt P I T).eval v = 1 + l + l * E - tre T (v 2) * l := by
  simp [aDt, e_d h, eval_aT, h.lam]

lemma pos_u (h : At P I T v l E) : (0:ℝ) < 1 + l := by linarith [h.l0]
lemma pos_z (h : At P I T v l E) : (0:ℝ) < 1 + l * E := by nlinarith [mul_nonneg h.l0.le h.E0]
lemma pos_d (h : At P I T v l E) : (0:ℝ) < 1 + l + l * E := by
  nlinarith [mul_nonneg h.l0.le h.E0, h.l0]

/-- `x` of the cube point. -/
def xre (l E t : ℝ) : ℝ := t * l / (1 + l + l * E)
def pre (l E t : ℝ) : ℝ := (1 - xre l E t) * (l * E / (1 + l * E))

lemma eval_atX (h : At P I T v l E) (s : Tb) :
    (atX P I T s).eval v = (1 + l + l * E) ^ 3 * s.ev l (xre l E (tre T (v 2)) / qq l) := by
  have d := pos_d h
  have l0 := h.l0
  rw [atX, eval_hom _ _ _ _ _ (by rw [e_d h]; exact d.ne'), e_d h, h.lam]
  congr 2
  rw [Ex.eval_mul, eval_aT, e_u h]
  unfold xre qq
  have u := pos_u h
  field_simp

lemma eval_atP (h : At P I T v l E) (s : Tb) :
    (atP P I T s).eval v
      = ((1 + l + l * E) * (1 + l * E)) ^ 3 * s.ev l (pre l E (tre T (v 2)) / qq l) := by
  have d := pos_d h
  have z := pos_z h
  have u := pos_u h
  have l0 := h.l0
  have den : (aD P I * aZ P I).eval v = (1 + l + l * E) * (1 + l * E) := by rw [Ex.eval_mul, e_d h, e_z h]
  rw [atP, eval_hom _ _ _ _ _ (by rw [den]; exact (mul_pos d z).ne'), den, h.lam]
  congr 2
  rw [Ex.eval_mul, Ex.eval_mul, e_dt h, h.e, e_u h]
  unfold pre xre qq
  field_simp

lemma x_range (h : At P I T v l E) :
    0 ≤ xre l E (tre T (v 2)) ∧ xre l E (tre T (v 2)) ≤ qq l := by
  have d := pos_d h
  have u := pos_u h
  have l0 := h.l0
  refine ⟨div_nonneg (mul_nonneg h.t0 l0.le) d.le, ?_⟩
  unfold xre qq
  rw [div_le_div_iff₀ d u]
  have := mul_le_mul_of_nonneg_right h.t1 l0.le
  nlinarith [mul_le_mul_of_nonneg_right this u.le, mul_nonneg (mul_nonneg l0.le l0.le) h.E0]

lemma p_nonneg (h : At P I T v l E) : 0 ≤ pre l E (tre T (v 2)) := by
  have x := x_range h
  have q1 : qq l < 1 := by
    unfold qq; rw [div_lt_one (pos_u h)]; linarith
  unfold pre
  exact mul_nonneg (by linarith) (div_nonneg (mul_nonneg h.l0.le h.E0) (pos_z h).le)

end

/-! ## Soundness -/

/-- The link between the real variables `(Y, x)` and the cell quantities. -/
structure Link (l Y x E t : ℝ) : Prop where
  E_eq : E = Real.exp (-Y)
  x_eq : x = xre l E t

lemma rY_eq {l Y E : ℝ} (h : E = Real.exp (-Y)) : rY l Y = l * E / (1 + l * E) := by
  unfold rY rhoY; rw [h]

/-- The common last step: from the quadratic in `w` to `Holds`. -/
lemma finish {l Y x w1 w2 E t ηl ηh KL : ℝ} (hl : 0 < l) (hE0 : 0 ≤ E) (L : Link l Y x E t)
    (p0 : 0 ≤ pre l E t) (hη : 0 < ηl) (h1 : ηl ≤ etaY l Y) (h2 : etaY l Y ≤ ηh)
    (M : MsgOk T.msg l) (x0 : 0 ≤ x) (x1 : x ≤ qq l) (hK : KL ≤ Kre P l)
    (F : 0 ≤
      ((if T.isK then KL - T.th.ev l (x / qq l) else T.th.ev l (pre l E t / qq l)) * pre l E t
          - T.msg.g0.ev l (x / qq l) * ηh
          - rY l Y * (T.msg.g1.ev l (x / qq l) * 1 + T.msg.g2.ev l (x / qq l) * e2 T)
          - q2 (pre l E t * (1 - rY l Y) * (1 + l) + rY l Y ^ 2 / ηl * T.msg.h11.ev l (x / qq l))
              (pre l E t * (1 - rY l Y) * (1 / 8) + rY l Y ^ 2 / ηl * T.msg.h12.ev l (x / qq l))
              (pre l E t * (1 - rY l Y) * ((7 / 50) * (1 + l) / l) + rY l Y ^ 2 / ηl * T.msg.h22.ev l (x / qq l))
              1 (e2 T)
          - T.msg.c.ev l (x / qq l) + T.pr.cv.ev l (pre l E t / qq l))
        + T.pr.g0.ev l (pre l E t / qq l) * Y
        + 2 * (((pre l E t * (1 - rY l Y) * (1 + l) + rY l Y ^ 2 / ηl * T.msg.h11.ev l (x / qq l)) * 1
              + (pre l E t * (1 - rY l Y) * (1 / 8) + rY l Y ^ 2 / ηl * T.msg.h12.ev l (x / qq l)) * e2 T
              + (T.pr.g1.ev l (pre l E t / qq l) + rY l Y * T.msg.g1.ev l (x / qq l)) / 2) * w1
            + ((pre l E t * (1 - rY l Y) * (1 / 8) + rY l Y ^ 2 / ηl * T.msg.h12.ev l (x / qq l)) * 1
              + (pre l E t * (1 - rY l Y) * ((7 / 50) * (1 + l) / l) + rY l Y ^ 2 / ηl * T.msg.h22.ev l (x / qq l)) * e2 T
              + (T.pr.g2.ev l (pre l E t / qq l) + rY l Y * T.msg.g2.ev l (x / qq l)) / 2) * w2)
        + (q2 (T.pr.h11.ev l (pre l E t / qq l)) (T.pr.h12.ev l (pre l E t / qq l)) (T.pr.h22.ev l (pre l E t / qq l))
              w1 w2 / Y
          - q2 (pre l E t * (1 - rY l Y) * (1 + l) + rY l Y ^ 2 / ηl * T.msg.h11.ev l (x / qq l))
              (pre l E t * (1 - rY l Y) * (1 / 8) + rY l Y ^ 2 / ηl * T.msg.h12.ev l (x / qq l))
              (pre l E t * (1 - rY l Y) * ((7 / 50) * (1 + l) / l) + rY l Y ^ 2 / ηl * T.msg.h22.ev l (x / qq l))
              w1 w2)) :
    Holds P T l Y x w1 w2 := by
  have q0 : 0 < qq l := by unfold qq; positivity
  have τ0 : 0 ≤ x / qq l := div_nonneg x0 q0.le
  have τ1 : x / qq l ≤ 1 := (div_le_one q0).2 x1
  have ep : pY l x Y = pre l E t := by
    unfold pY pre; rw [rY_eq L.E_eq, L.x_eq]
  have a1 := mul_le_mul_of_nonneg_left h2 (M.g0 _ τ0 τ1)
  have a2 : rY l Y ^ 2 / etaY l Y * q2 (T.msg.h11.ev l (x / qq l)) (T.msg.h12.ev l (x / qq l))
        (T.msg.h22.ev l (x / qq l)) (1 - w1) (e2 T - w2)
      ≤ rY l Y ^ 2 / ηl * q2 (T.msg.h11.ev l (x / qq l)) (T.msg.h12.ev l (x / qq l))
        (T.msg.h22.ev l (x / qq l)) (1 - w1) (e2 T - w2) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hη h1) (M.psd _ τ0 τ1 _ _)
  have a3 : (if T.isK then KL - T.th.ev l (x / qq l) else T.th.ev l (pre l E t / qq l)) * pre l E t
      ≤ (if T.isK then Kre P l - T.th.ev l (x / qq l) else T.th.ev l (pre l E t / qq l)) * pre l E t := by
    split
    · exact mul_le_mul_of_nonneg_right (by linarith) p0
    · exact le_rfl
  unfold Holds
  rw [ep]
  unfold q2 at F a2 ⊢
  linear_combination (norm := skip) a1 + a2 + a3 + F
  ring_nf
  exact le_rfl

lemma eval_aKL {P : Par} {I : Iv} {T : Typ} {v : ℕ → ℝ} {l E : ℝ} (h : At P I T v l E) :
    (aKL P).eval v
      = l * (1 + Lp.ev P.B l + (7 / 50) / l) := by
  have l0 := h.l0.ne'
  simp only [aKL, Ex.eval_add, Ex.eval_mul, eval_qx, Lp.eval_ex, h.lam]
  push_cast
  field_simp
  try ring

/-- The value of the multiplier polynomial. -/
lemma eval_mu0 {P : Par} {I : Iv} {T : Typ} {v : ℕ → ℝ} {l E : ℝ} (h : At P I T v l E) :
    (mu0 P I T).eval v = ((1 + l + l * E) * (1 + l * E)) ^ 4 *
      ((if T.isK then (1 + Lp.ev P.B l + (7 / 50) / l)
            - T.th.ev l (xre l E (tre T (v 2)) / qq l)
        else T.th.ev l (pre l E (tre T (v 2)) / qq l)) * pre l E (tre T (v 2))) := by
  have d := (pos_d h).ne'
  have z := (pos_z h).ne'
  have l0 := h.l0.ne'
  have ep : pre l E (tre T (v 2))
      = (1 + l + l * E - tre T (v 2) * l) * (l * E) / ((1 + l + l * E) * (1 + l * E)) := by
    unfold pre xre; field_simp
  unfold mu0
  split
  · simp only [d3, z2, Ex.eval_sub, Ex.eval_mul, eval_aKL h, eval_atX h, h.lam, h.e, e_dt h, e_d h, e_z h]
    rw [ep]
    field_simp
  · simp only [Ex.eval_mul, eval_atP h, h.lam, h.e, e_dt h]
    rw [ep]
    field_simp

/-- What the four Booleans of an interval cell give. -/
structure IOk : Prop where
  lo : 0 < P.lo
  lohi : P.lo < P.hi
  e0 : 0 < I.e0
  e01 : I.e0 < I.e1
  e1 : I.e1 ≤ 1
  em : 0 < I.em
  pos : I.e1 ≤ I.em * (I.c + 1)
  la0 : 0 < I.la
  lb0 : 0 < I.lb
  la : Joint.logLo (1 / (1 + ra P I)) I.la = true
  lb : Joint.logLo (1 / (1 + rb P I)) I.lb = true
  Lm : Joint.logHi (1 / (1 + rm P I)) I.Lm = true
  h0 : Joint.logHi I.e0 I.h0 = true
  h1 : Joint.logHi I.e1 I.h1 = true
  c : Joint.logLo I.em I.c = true

def okI : Bool :=
  decide (0 < P.lo ∧ P.lo < P.hi ∧ 0 < I.e0 ∧ I.e0 < I.e1 ∧ I.e1 ≤ 1 ∧ 0 < I.em ∧ I.e1 ≤ I.em * (I.c + 1)
      ∧ 0 < I.la ∧ 0 < I.lb)
    && Joint.logLo (1 / (1 + ra P I)) I.la && Joint.logLo (1 / (1 + rb P I)) I.lb && Joint.logHi (1 / (1 + rm P I)) I.Lm
    && Joint.logHi I.e0 I.h0 && Joint.logHi I.e1 I.h1 && Joint.logLo I.em I.c

lemma okI_sound (h : okI P I = true) : IOk P I := by
  unfold okI at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b, d, e, f, g, i, j, j'⟩, k⟩, l⟩, m⟩, n⟩, o⟩, p⟩ := h
  exact ⟨a, b, d, e, f, g, i, j, j', k, l, m, n, o, p⟩

/-- The `η` bounds on a cell; also used at `Y = 0`. -/
lemma eta_bounds {P : Par} {I : Iv} {l E : ℝ} (hab : (ra P I : ℝ) < rb P I) (ra0 : (0:ℝ) ≤ ra P I)
    (h1 : (ra P I : ℝ) ≤ l * E) (h2 : l * E ≤ rb P I) (la0 : 0 < I.la) (lb0 : 0 < I.lb)
    (la : Joint.logLo (1 / (1 + ra P I)) I.la = true) (lb : Joint.logLo (1 / (1 + rb P I)) I.lb = true)
    (Lm : Joint.logHi (1 / (1 + rm P I)) I.Lm = true) :
    let ηl := (I.la : ℝ) + ((I.lb : ℝ) - I.la) / ((rb P I : ℝ) - ra P I) * (l * E - ra P I)
    let ηh := (I.Lm : ℝ) + 1 / (1 + (rm P I : ℝ)) * (l * E - rm P I)
    0 < ηl ∧ ηl ≤ Real.log (1 + l * E) ∧ Real.log (1 + l * E) ≤ ηh := by
  intro ηl ηh
  have A := lo_log la
  have B := lo_log lb
  have C := hi_log Lm
  have le1 : ηl ≤ Real.log (1 + l * E) := log_chord ra0 hab h1 h2 A B
  have rm0 : (0:ℝ) ≤ rm P I := by
    have e : (rm P I : ℝ) = ((ra P I : ℝ) + rb P I) / 2 := by unfold rm; push_cast; ring
    rw [e]; linarith
  refine ⟨?_, le1, log_tang (by linarith) rm0 C⟩
  have la' : (0:ℝ) < I.la := by exact_mod_cast la0
  have d : (0:ℝ) < (rb P I : ℝ) - ra P I := by linarith
  set θ := (l * E - ra P I) / ((rb P I : ℝ) - ra P I) with hθ
  have t0 : 0 ≤ θ := div_nonneg (by linarith) d.le
  have t1 : θ ≤ 1 := (div_le_one d).2 (by linarith)
  have e : ηl = (1 - θ) * I.la + θ * I.lb := by
    simp only [ηl, hθ]; field_simp; ring
  have lb' : (0:ℝ) < I.lb := by exact_mod_cast lb0
  rw [e]
  rcases t0.eq_or_lt with z | z
  · rw [← z]; simpa using la'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) la'.le) (mul_pos z lb')

/-! ## The three soundness theorems -/

/-- The position of `x` in `[0, xmax]`. -/
lemma t_of_x {l Y x E : ℝ} (hl : 0 < l) (hE : E = Real.exp (-Y)) (root : Bool) (x0 : 0 ≤ x)
    (x1 : x ≤ xmax l Y) (hr : root = true → x = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (root = true → t = 0) ∧ x = xre l E t := by
  have E0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have d : (0:ℝ) < 1 + l + l * E := by nlinarith [mul_pos hl E0]
  have z : (0:ℝ) < 1 + l * E := by nlinarith [mul_pos hl E0]
  have xm : xmax l Y = l / (1 + l + l * E) := by
    unfold xmax; rw [rY_eq hE]
    have e : 1 - l * E / (1 + l * E) = 1 / (1 + l * E) := by field_simp; ring
    rw [e]; field_simp; ring
  refine ⟨x * (1 + l + l * E) / l, div_nonneg (mul_nonneg x0 d.le) hl.le, ?_, ?_, ?_⟩
  · rw [div_le_one hl]
    rw [xm, le_div_iff₀ d] at x1
    exact x1
  · intro h; rw [hr h]; simp
  · unfold xre; field_simp

/-- `v` for a point of a cell. -/
def cube (a b c : ℝ) : ℕ → ℝ := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else 0

lemma cube_mem {a b c : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    ∀ i, 0 ≤ cube a b c i ∧ cube a b c i ≤ 1 := by
  intro i; unfold cube
  split_ifs <;> constructor <;> linarith

lemma cube_at {P : Par} {I : Iv} {T : Typ} {l E t : ℝ} (hl : 0 < l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi)
    (lohi : P.lo < P.hi) (e0 : (I.e0:ℝ) ≤ E) (e1 : E ≤ I.e1) (e01 : I.e0 < I.e1) (E0 : 0 ≤ E) (E1 : E ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (tr : T.root = true → t = 0) :
    let v := cube ((l - P.lo) / ((P.hi:ℝ) - P.lo)) ((E - I.e0) / ((I.e1:ℝ) - I.e0)) t
    At P I T v l E ∧ (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ tre T (v 2) = t ∧ v 1 = (E - I.e0) / ((I.e1:ℝ) - I.e0) := by
  intro v
  have dl : (0:ℝ) < (P.hi:ℝ) - P.lo := by
    have : (P.lo:ℝ) < P.hi := by exact_mod_cast lohi
    linarith
  have de : (0:ℝ) < (I.e1:ℝ) - I.e0 := by
    have : (I.e0:ℝ) < I.e1 := by exact_mod_cast e01
    linarith
  have v0 : v 0 = (l - P.lo) / ((P.hi:ℝ) - P.lo) := rfl
  have v1 : v 1 = (E - I.e0) / ((I.e1:ℝ) - I.e0) := rfl
  have v2 : v 2 = t := rfl
  have tr' : tre T (v 2) = t := by
    unfold tre; rw [v2]; split
    next h => rw [tr h]
    next => rfl
  have mem : ∀ i, 0 ≤ v i ∧ v i ≤ 1 :=
    cube_mem (div_nonneg (by linarith) dl.le) ((div_le_one dl).2 (by linarith))
      (div_nonneg (by linarith) de.le) ((div_le_one de).2 (by linarith)) t0 t1
  refine ⟨⟨?_, ?_, hl, E0, E1, by rw [tr']; exact t0, by rw [tr']; exact t1⟩, mem, tr', v1⟩
  · simp only [aLam, Ex.eval_add, Ex.eval_mul, eval_qx, Ex.eval_v0, v0]
    push_cast; field_simp; ring
  · simp only [aE, Ex.eval_add, Ex.eval_mul, eval_qx, Ex.eval_v1, v1]
    push_cast; field_simp; ring

/-- Signs of the message form and of the form `k`. -/
lemma k_psd {l x c a d : ℝ} (hl : 0 < l) {s11 s12 s22 : ℝ} (M : ∀ v1 v2, 0 ≤ q2 s11 s12 s22 v1 v2)
    (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ a * (1 + l) + d * s11 ∧ 0 ≤ a * ((7 / 50) * (1 + l) / l) + d * s22 ∧
      0 ≤ (a * (1 + l) + d * s11) * (a * ((7 / 50) * (1 + l) / l) + d * s22) - (a * (1 / 8) + d * s12) ^ 2 := by
  refine psd_of_form fun v1 v2 => ?_
  have e : q2 (a * (1 + l) + d * s11) (a * (1 / 8) + d * s12) (a * ((7 / 50) * (1 + l) / l) + d * s22) v1 v2
      = a * q2 (1 + l) (1 / 8) ((7 / 50) * (1 + l) / l) v1 v2 + d * q2 s11 s12 s22 v1 v2 := by
    unfold q2; ring
  rw [e]
  exact add_nonneg (mul_nonneg ha (qm_psd hl _ _)) (mul_nonneg hd (M _ _))

/-! ## Algebra of one cell, with every quantity a variable -/

lemma ek_alg {dt l E u d z h hm : ℝ} (d0 : d ≠ 0) (z0 : z ≠ 0) (h0 : h ≠ 0) :
    dt * l * E * u * (d * d) * h + l * E * (l * E) * (d ^ 3 * hm)
      = d ^ 3 * z ^ 2 * h * (dt * (l * E) / (d * z ^ 2) * u + (l * E / z) ^ 2 / h * hm) := by
  field_simp

lemma ek22_alg {dt l E c d z h hm : ℝ} (d0 : d ≠ 0) (z0 : z ≠ 0) (h0 : h ≠ 0) (l0 : l ≠ 0) :
    dt * E * c * (1 + l) * (d * d) * h + l * E * (l * E) * (d ^ 3 * hm)
      = d ^ 3 * z ^ 2 * h * (dt * (l * E) / (d * z ^ 2) * (c * (1 + l) / l) + (l * E / z) ^ 2 / h * hm) := by
  field_simp

lemma eb_alg {l E d z h e k1 k2 gp gm : ℝ} (z0 : z ≠ 0) :
    (d ^ 3 * z ^ 2 * h * k1 + e * (d ^ 3 * z ^ 2 * h * k2)) * z
        + 1 / 2 * ((d * z) ^ 3 * gp * h + l * E * (d ^ 3 * gm) * (z * z) * h)
      = d ^ 3 * z ^ 3 * h * (k1 * 1 + k2 * e + (gp + l * E / z * gm) / 2) := by
  field_simp

lemma em_alg {l E d z h mu g0 eta g1 g2 e k11 k12 k22 cm cv : ℝ} (z0 : z ≠ 0) :
    (d * z) ^ 4 * mu * h - d ^ 3 * g0 * eta * d * (z * z * (z * z)) * h
      - l * E * (d ^ 3 * g1 + e * (d ^ 3 * g2)) * d * (z * z * z) * h
      - (d ^ 3 * z ^ 2 * h * k11 + 2 * e * (d ^ 3 * z ^ 2 * h * k12) + e * e * (d ^ 3 * z ^ 2 * h * k22)) * d * (z * z)
      - d ^ 3 * cm * d * (z * z * (z * z)) * h + (d * z) ^ 3 * cv * d * z * h
    = d ^ 3 * z ^ 3 * h * (d * z) * (mu - g0 * eta - l * E / z * (g1 * 1 + g2 * e)
        - (k11 * 1 ^ 2 + 2 * k12 * 1 * e + k22 * e ^ 2) - cm + cv) := by
  field_simp

-- the proof has many `field_simp` steps
set_option maxHeartbeats 3000000 in
/-- A cell with `e0 > 0`. -/
theorem int_sound {P : Par} {I : Iv} {T : Typ} (ok : okI P I = true)
    (w1' : (iP1 P I T).wf = true) (w2' : (iP2 P I T).wf = true) (w3' : (iP3 P I T).wf = true)
    (w4' : (iP4 P I T).wf = true) {t1 t2 t3 t4 : Disp.Poly.Tree} (c1 : check t1 (iP1 P I T) = true)
    (c2 : check t2 (iP2 P I T) = true) (c3 : check t3 (iP3 P I T) = true) (c4 : check t4 (iP4 P I T) = true)
    {l Y x w1 w2 : ℝ} (M : MsgOk T.msg l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) (Y0 : 0 ≤ Y) (he0 : (I.e0:ℝ) ≤ Real.exp (-Y))
    (he1 : Real.exp (-Y) ≤ I.e1) (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T.root = true → x = 0)
    (hw : Y = 0 → w1 = 0 ∧ w2 = 0) : Holds P T l Y x w1 w2 := by
  have O := okI_sound P I ok
  have l0 : 0 < l := lt_of_lt_of_le (by exact_mod_cast O.lo) lo
  obtain ⟨E, hE⟩ : ∃ z0 , z0 = Real.exp (-Y) := ⟨_, rfl⟩
  rw [← hE] at he0 he1
  have Ep : 0 < E := by rw [hE]; exact Real.exp_pos _
  have E1 : E ≤ 1 := by rw [hE]; exact Real.exp_le_one_iff.2 (by linarith)
  have x1q : x ≤ qq l := by
    have h1 := (pY_range l0 Y0 x0 x1)
    have : xmax l Y ≤ qq l := by
      have r := (rY_facts l0 Y0)
      unfold xmax qq
      have a : 0 ≤ l * (1 - rY l Y) := mul_nonneg l0.le (by linarith [r.2.2])
      have b : l * (1 - rY l Y) ≤ l := mul_le_of_le_one_right l0.le (by linarith [r.1])
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact x1.trans this
  obtain ⟨t, t0, t1le, tr, hx⟩ := t_of_x l0 hE T.root x0 x1 hr
  obtain ⟨At', mem, etre, v1⟩ := cube_at (P := P) (I := I) (T := T) l0 lo hi O.lohi he0 he1 O.e01 Ep.le E1 t0 t1le tr
  obtain ⟨v, hv⟩ : ∃ z0 , z0 = cube ((l - P.lo) / ((P.hi:ℝ) - P.lo)) ((E - I.e0) / ((I.e1:ℝ) - I.e0)) t := ⟨_, rfl⟩
  rw [← hv] at At' mem etre v1
  have P1 := check_sound t1 _ w1' c1 v mem
  have P2 := check_sound t2 _ w2' c2 v mem
  have P3 := check_sound t3 _ w3' c3 v mem
  have P4 := check_sound t4 _ w4' c4 v mem
  -- positivity
  have d := pos_d At'
  have z := pos_z At'
  have u := pos_u At'
  -- rational facts
  have e0' : (0:ℝ) < I.e0 := by exact_mod_cast O.e0
  have de : (0:ℝ) < (I.e1:ℝ) - I.e0 := by
    have : (I.e0:ℝ) < I.e1 := by exact_mod_cast O.e01
    linarith
  have dl : (P.lo:ℝ) < P.hi := by exact_mod_cast O.lohi
  have lo' : (0:ℝ) < P.lo := by exact_mod_cast O.lo
  have era : (ra P I : ℝ) = P.lo * I.e0 := by unfold ra; push_cast; ring
  have erb : (rb P I : ℝ) = P.hi * I.e1 := by unfold rb; push_cast; ring
  have ρ1 : (ra P I : ℝ) ≤ l * E := by rw [era]; exact mul_le_mul lo he0 e0'.le l0.le
  have ρ2 : l * E ≤ rb P I := by rw [erb]; exact mul_le_mul hi he1 Ep.le (by linarith)
  have rab : (ra P I : ℝ) < rb P I := by
    rw [era, erb]
    exact mul_lt_mul dl (by exact_mod_cast O.e01.le) e0' (by linarith)
  have ra0 : (0:ℝ) ≤ ra P I := by rw [era]; exact mul_nonneg lo'.le e0'.le
  obtain ⟨h0, h1, h2⟩ := eta_bounds (E := E) rab ra0 ρ1 ρ2 O.la0 O.lb0 O.la O.lb O.Lm
  obtain ⟨ηl, hηl⟩ : ∃ z0 , z0 = (I.la : ℝ) + ((I.lb : ℝ) - I.la) / ((rb P I : ℝ) - ra P I) * (l * E - ra P I) := ⟨_, rfl⟩
  obtain ⟨ηh, hηh⟩ : ∃ z0 , z0 = (I.Lm : ℝ) + 1 / (1 + (rm P I : ℝ)) * (l * E - rm P I) := ⟨_, rfl⟩
  rw [← hηl] at h0 h1
  rw [← hηh] at h2
  have eH : (aH P I).eval v = ηl := by
    simp only [aH, Ex.eval_add, Ex.eval_mul, Ex.eval_sub, eval_qx, At'.lam, At'.e, hηl]; push_cast; ring
  have eEta : (aEta P I).eval v = ηh := by
    simp only [aEta, Ex.eval_add, Ex.eval_mul, Ex.eval_sub, eval_qx, At'.lam, At'.e, hηh]; push_cast; ring
  have eta : etaY l Y = Real.log (1 + l * E) := by rw [hE]; rfl
  -- bounds for `Y`
  have em0 : (0:ℝ) < I.em := by exact_mod_cast O.em
  have cb := Joint.logLo_sound O.c
  have Ylo_le : (I.c:ℝ) + 1 - E / I.em ≤ Y := by
    have := Joint.tang_le Ep em0 cb
    rwa [hE, Real.log_exp, neg_neg, ← hE] at this
  have Ylo0 : 0 ≤ (I.c:ℝ) + 1 - E / I.em := by
    have p : (I.e1:ℝ) ≤ I.em * (I.c + 1) := by exact_mod_cast O.pos
    have : E / I.em ≤ I.c + 1 := by
      rw [div_le_iff₀ em0]; linarith [he1]
    linarith
  obtain ⟨σ, hσ⟩ : ∃ z0 , z0 = (E - I.e0) / ((I.e1:ℝ) - I.e0) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; exact div_nonneg (by linarith) de.le
  have σ1 : σ ≤ 1 := by rw [hσ]; exact (div_le_one de).2 (by linarith)
  have Eσ : E = (1 - σ) * I.e0 + σ * I.e1 := by rw [hσ]; field_simp; ring
  have Yhi_ge : Y ≤ (I.h0:ℝ) + ((I.h1:ℝ) - I.h0) * σ := by
    have c := Joint.chord_le e0' (show (0:ℝ) < I.e1 by linarith) σ0 σ1 (Joint.logHi_sound O.h0) (Joint.logHi_sound O.h1)
    rw [← Eσ, hE, Real.log_exp, neg_neg] at c
    linarith
  obtain ⟨Ylo, hYlo⟩ : ∃ z0 , z0 = (I.c:ℝ) + 1 - E / I.em := ⟨_, rfl⟩
  obtain ⟨Yhi, hYhi⟩ : ∃ z0 , z0 = (I.h0:ℝ) + ((I.h1:ℝ) - I.h0) * σ := ⟨_, rfl⟩
  rw [← hYlo] at Ylo_le Ylo0
  rw [← hYhi] at Yhi_ge
  have eYlo : (aYlo I).eval v = Ylo := by
    simp only [aYlo, Ex.eval_sub, Ex.eval_mul, eval_qx, At'.e, hYlo]; push_cast; ring
  rw [← hσ] at v1
  have eYhi : (aYhi I).eval v = Yhi := by
    simp only [aYhi, Ex.eval_add, Ex.eval_mul, eval_qx, Ex.eval_v1, v1, hYhi]; push_cast; ring
  -- the real quantities
  obtain ⟨p, hp⟩ : ∃ z0 , z0 = pre l E t := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by have := p_nonneg At'; rw [etre, ← hp] at this; exact this
  obtain ⟨r, hr'⟩ : ∃ z0 , z0 = l * E / (1 + l * E) := ⟨_, rfl⟩
  have rr : rY l Y = r := by rw [hr']; exact rY_eq hE
  have r0 : 0 ≤ r := by rw [hr']; exact div_nonneg (mul_nonneg l0.le Ep.le) z.le
  obtain ⟨dt, hdt⟩ : ∃ z0 , z0 = 1 + l + l * E - t * l := ⟨_, rfl⟩
  have ep : p = dt * (l * E) / ((1 + l + l * E) * (1 + l * E)) := by
    rw [hp, hdt]; unfold pre xre; field_simp
  have dt0 : 0 ≤ dt := by
    have := mul_le_mul_of_nonneg_right t1le l0.le
    have := mul_nonneg l0.le Ep.le
    rw [hdt]; linarith
  have e1r : p * (1 - r) = dt * (l * E) / ((1 + l + l * E) * (1 + l * E) ^ 2) := by
    rw [ep, hr']; field_simp; ring
  have q0 : 0 < qq l := by unfold qq; positivity
  have τ0 : 0 ≤ x / qq l := div_nonneg x0 q0.le
  have τ1 : x / qq l ≤ 1 := (div_le_one q0).2 x1q
  obtain ⟨hm11, h11e⟩ : ∃ z0 , z0 = T.msg.h11.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨hm12, h12e⟩ : ∃ z0 , z0 = T.msg.h12.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨hm22, h22e⟩ : ∃ z0 , z0 = T.msg.h22.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨k11r, hk11⟩ : ∃ z0 , z0 = p * (1 - r) * (1 + l) + r ^ 2 / ηl * hm11 := ⟨_, rfl⟩
  obtain ⟨k12r, hk12⟩ : ∃ z0 , z0 = p * (1 - r) * (1 / 8) + r ^ 2 / ηl * hm12 := ⟨_, rfl⟩
  obtain ⟨k22r, hk22⟩ : ∃ z0 , z0 = p * (1 - r) * ((7 / 50) * (1 + l) / l) + r ^ 2 / ηl * hm22 := ⟨_, rfl⟩
  have pr0 : 0 ≤ p * (1 - r) := by
    refine mul_nonneg p0 ?_
    rw [hr', sub_nonneg, div_le_one z]; linarith
  have kp := k_psd (x := x) (c := 0) l0 (M.psd _ τ0 τ1) pr0 (div_nonneg (sq_nonneg r) h0.le)
  rw [← h11e, ← h12e, ← h22e, ← hk11, ← hk12, ← hk22] at kp
  obtain ⟨DS, hDS⟩ : ∃ z0 , z0 = (1 + l + l * E) ^ 3 * (1 + l * E) ^ 3 * ηl := ⟨_, rfl⟩
  have DS0 : 0 < DS := by rw [hDS]; exact mul_pos (mul_pos (pow_pos d 3) (pow_pos z 3)) h0
  have l0' := l0.ne'
  have d' := d.ne'
  have z' := z.ne'
  have h0' := h0.ne'
  have ex : xre l E (tre T (v 2)) = x := by rw [etre, hx]
  have epv : pre l E (tre T (v 2)) = p := by rw [etre, hp]
  have eX : ∀ s : Tb, (atX P I T s).eval v = (1 + l + l * E) ^ 3 * s.ev l (x / qq l) := fun s => by
    rw [eval_atX At', ex]
  have eP : ∀ s : Tb, (atP P I T s).eval v = ((1 + l + l * E) * (1 + l * E)) ^ 3 * s.ev l (p / qq l) := fun s => by
    rw [eval_atP At', epv]
  have edt : (aDt P I T).eval v = dt := by rw [e_dt At', etre, hdt]
  have ek11 : (k11 P I T).eval v = (1 + l + l * E) ^ 3 * (1 + l * E) ^ 2 * ηl * k11r := by
    simp only [k11, rho2, Ex.eval_add, Ex.eval_mul, edt, At'.lam, At'.e, e_u At', e_d At', eH, eX,
      ← h11e]
    rw [hk11, e1r, hr']; exact ek_alg d' z' h0'
  have ek12 : (k12 P I T).eval v = (1 + l + l * E) ^ 3 * (1 + l * E) ^ 2 * ηl * k12r := by
    simp only [k12, rho2, Ex.eval_add, Ex.eval_mul, edt, At'.lam, At'.e, e_u At', e_d At', eH, eX,
      eval_qx, ← h12e]
    rw [hk12, e1r, hr']; push_cast; exact ek_alg d' z' h0'
  have ek22 : (k22 P I T).eval v = (1 + l + l * E) ^ 3 * (1 + l * E) ^ 2 * ηl * k22r := by
    simp only [k22, rho2, Ex.eval_add, Ex.eval_mul, edt, At'.lam, At'.e, e_u At', e_d At', eH, eX,
      eval_qx, ← h22e]
    rw [hk22, e1r, hr']; push_cast; exact ek22_alg d' z' h0' l0'
  obtain ⟨hp11, hp11e⟩ : ∃ z0 , z0 = T.pr.h11.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨hp12, hp12e⟩ : ∃ z0 , z0 = T.pr.h12.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨hp22, hp22e⟩ : ∃ z0 , z0 = T.pr.h22.ev l (p / qq l) := ⟨_, rfl⟩
  have eS11 : ∀ Yv : Ex, (s11 P I T Yv).eval v = DS * (hp11 - Yv.eval v * k11r) := fun Yv => by
    simp only [s11, Ex.eval_sub, Ex.eval_mul, eP, ek11, eH, e_z At', ← hp11e, hDS]; ring
  have eS12 : ∀ Yv : Ex, (s12 P I T Yv).eval v = DS * (hp12 - Yv.eval v * k12r) := fun Yv => by
    simp only [s12, Ex.eval_sub, Ex.eval_mul, eP, ek12, eH, e_z At', ← hp12e, hDS]; ring
  have eS22 : ∀ Yv : Ex, (s22 P I T Yv).eval v = DS * (hp22 - Yv.eval v * k22r) := fun Yv => by
    simp only [s22, Ex.eval_sub, Ex.eval_mul, eP, ek22, eH, e_z At', ← hp22e, hDS]; ring
  obtain ⟨gm1, g1e⟩ : ∃ z0 , z0 = T.msg.g1.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨gm2, g2e⟩ : ∃ z0 , z0 = T.msg.g2.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨gp1, gp1e⟩ : ∃ z0 , z0 = T.pr.g1.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨gp2, gp2e⟩ : ∃ z0 , z0 = T.pr.g2.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨b1r, hb1⟩ : ∃ z0 , z0 = k11r * 1 + k12r * e2 T + (gp1 + r * gm1) / 2 := ⟨_, rfl⟩
  obtain ⟨b2r, hb2⟩ : ∃ z0 , z0 = k12r * 1 + k22r * e2 T + (gp2 + r * gm2) / 2 := ⟨_, rfl⟩
  have eB1 : (bb1 P I T).eval v = DS * b1r := by
    simp only [bb1, z2, Ex.eval_add, Ex.eval_mul, eval_qx, ek11, ek12, eP, eX, eH, e_z At', At'.lam, At'.e,
      ← gp1e, ← g1e]
    rw [hb1, hDS, hr']; push_cast; exact eb_alg z'
  have eB2 : (bb2 P I T).eval v = DS * b2r := by
    simp only [bb2, z2, Ex.eval_add, Ex.eval_mul, eval_qx, ek12, ek22, eP, eX, eH, e_z At', At'.lam, At'.e,
      ← gp2e, ← g2e]
    rw [hb2, hDS, hr']; push_cast; exact eb_alg z'
  obtain ⟨KL, hKL⟩ : ∃ z0 , z0 = 1 + Lp.ev P.B l + (7 / 50) / l := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ z0 , z0 = (if T.isK then KL - T.th.ev l (x / qq l) else T.th.ev l (p / qq l)) * p := ⟨_, rfl⟩
  obtain ⟨gm0, g0e⟩ : ∃ z0 , z0 = T.msg.g0.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨cm, cme⟩ : ∃ z0 , z0 = T.msg.c.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨cv, cve⟩ : ∃ z0 , z0 = T.pr.cv.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨al, ale⟩ : ∃ z0 , z0 = T.pr.g0.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨Mr, hMr⟩ : ∃ z0 , z0 = mu - gm0 * ηh - r * (gm1 * 1 + gm2 * e2 T) - q2 k11r k12r k22r 1 (e2 T) - cm + cv := ⟨_, rfl⟩
  have eMu : (mu0 P I T).eval v = ((1 + l + l * E) * (1 + l * E)) ^ 4 * mu := by
    rw [eval_mu0 At', ex, epv, hmu, hKL]
  have eM : (mm P I T).eval v = DS * ((1 + l + l * E) * (1 + l * E)) * Mr := by
    simp only [mm, z2, Ex.eval_add, Ex.eval_sub, Ex.eval_mul, eval_qx, eMu, ek11, ek12, ek22, eP, eX, eH, eEta,
      e_z At', e_d At', At'.lam, At'.e, ← g0e, ← g1e, ← g2e, ← cme, ← cve]
    rw [hMr, hDS, hr']; unfold q2; push_cast; exact em_alg z'
  have emY : ∀ Yv : Ex, (mY P I T Yv).eval v = DS * ((1 + l + l * E) * (1 + l * E)) * (Mr + al * Yv.eval v) :=
    fun Yv => by
    simp only [mY, Ex.eval_add, Ex.eval_mul, eM, eP, eH, e_z At', e_d At', ← ale, hDS]; ring
  obtain ⟨detr, hdetr⟩ : ∃ z0 , z0 = fun y : ℝ => (hp11 - y * k11r) * (hp22 - y * k22r) - (hp12 - y * k12r) ^ 2 := ⟨_, rfl⟩
  have edet : ∀ Yv : Ex, (det P I T Yv).eval v = DS ^ 2 * detr (Yv.eval v) := fun Yv => by
    simp only [det, Ex.eval_sub, Ex.eval_mul, eS11, eS12, eS22, hdetr]; ring
  have eadj : ∀ Yv : Ex, (adj P I T Yv).eval v
      = DS ^ 3 * adj2 (hp11 - Yv.eval v * k11r) (hp12 - Yv.eval v * k12r) (hp22 - Yv.eval v * k22r) b1r b2r :=
    fun Yv => by
    simp only [adj, Ex.eval_add, Ex.eval_sub, Ex.eval_mul, eval_qx, eS11, eS12, eS22, eB1, eB2]
    unfold adj2; push_cast; ring
  have Q1 : 0 < hp11 - Yhi * k11r := by
    simp only [iP1, Ex.eval_sub, eS11, eval_qx, eYhi] at P1
    push_cast at P1
    exact pos_of_mul_pos_right (by linarith) DS0.le
  have Q2 : 0 < detr Yhi := by
    simp only [iP2, Ex.eval_sub, edet, eval_qx, eYhi] at P2
    push_cast at P2
    exact pos_of_mul_pos_right (show 0 < DS ^ 2 * detr Yhi by linarith) (sq_nonneg _)
  have step : ∀ (Pe Ye : Ex) (y : ℝ), Ye.eval v = y → Pe = mY P I T Ye * det P I T Ye
        - Ye * adj P I T Ye * (aD P I * aZ P I) → 0 ≤ Pe.eval v →
      y * adj2 (hp11 - y * k11r) (hp12 - y * k12r) (hp22 - y * k22r) b1r b2r ≤ (Mr + al * y) * detr y := by
    intro Pe Ye y ey eq hP
    rw [eq] at hP
    simp only [Ex.eval_sub, Ex.eval_mul, emY, edet, eadj, e_d At', e_z At', ey] at hP
    have c : 0 < DS ^ 3 * ((1 + l + l * E) * (1 + l * E)) := mul_pos (pow_pos DS0 3) (mul_pos d z)
    have e : DS * ((1 + l + l * E) * (1 + l * E)) * (Mr + al * y) * (DS ^ 2 * detr y)
          - y * (DS ^ 3 * adj2 (hp11 - y * k11r) (hp12 - y * k12r) (hp22 - y * k22r) b1r b2r)
            * ((1 + l + l * E) * (1 + l * E))
        = (DS ^ 3 * ((1 + l + l * E) * (1 + l * E)))
          * ((Mr + al * y) * detr y - y * adj2 (hp11 - y * k11r) (hp12 - y * k12r) (hp22 - y * k22r) b1r b2r) := by
      ring
    rw [e] at hP
    have := nonneg_of_mul_nonneg_right hP c
    linarith
  have Q3 := step _ _ Ylo eYlo rfl P3
  have Q4 := step _ _ Yhi eYhi rfl P4
  rw [hdetr] at Q2 Q3 Q4
  have core := core_int (M := Mr) (al := al) (b1 := b1r) (b2 := b2r) (h11 := hp11) (h12 := hp12) (h22 := hp22)
    (k11 := k11r) (k12 := k12r) (k22 := k22r) (Y := Y) (Ylo := Ylo) (Yhi := Yhi) (w1 := w1) (w2 := w2)
    kp.1 kp.2.1 kp.2.2 Ylo0 Ylo_le Yhi_ge hw Q1 Q2 Q3 Q4
  have KLle : KL ≤ Kre P l := le_of_eq hKL
  refine finish (P := P) (T := T) (E := E) (t := t) (ηl := ηl) (ηh := ηh) (KL := KL) l0 Ep.le ⟨hE, hx⟩ (by rw [← hp]; exact p0) h0 (by rw [eta]; exact h1) (by rw [eta]; exact h2) M x0
    x1q KLle ?_
  rw [rr, ← hp]
  rw [hMr, hmu, hb1, hb2, hk11, hk12, hk22, g0e, g1e, g2e, h11e, h12e, h22e, cme, cve, gp1e, gp2e, ale,
    hp11e, hp12e, hp22e] at core
  exact core

/-! ### `Y = 0` -/

def okZ : Bool :=
  decide (0 < P.lo ∧ P.lo < P.hi ∧ I.e0 = 1 ∧ I.e1 = 1 ∧ 0 < I.la ∧ 0 < I.lb)
    && Joint.logLo (1 / (1 + ra P I)) I.la && Joint.logLo (1 / (1 + rb P I)) I.lb && Joint.logHi (1 / (1 + rm P I)) I.Lm

set_option maxHeartbeats 1000000 in
/-- The condition of a vertex without children. -/
theorem zero_sound {P : Par} {I : Iv} {T : Typ} (ok : okZ P I = true)
    (cv0 : T.pr.cv = ⟨[], [], [], []⟩) (w' : (zP P I T).wf = true) {t1 : Disp.Poly.Tree}
    (c1 : check t1 (zP P I T) = true) {l x : ℝ} (M : MsgOk T.msg l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi)
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l 0) (hr : T.root = true → x = 0) : Holds P T l 0 x 0 0 := by
  unfold okZ at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨lo0, lohi, e0e, e1e, la0, lb0⟩, la⟩, lb⟩, Lm⟩ := ok
  have l0 : 0 < l := lt_of_lt_of_le (by exact_mod_cast lo0) lo
  have hE : (1:ℝ) = Real.exp (-0) := by simp
  have x1q : x ≤ qq l := by
    have r := rY_facts l0 (le_refl (0:ℝ))
    have : xmax l 0 ≤ qq l := by
      unfold xmax qq
      have a : 0 ≤ l * (1 - rY l 0) := mul_nonneg l0.le (by linarith [r.2.2])
      have b : l * (1 - rY l 0) ≤ l := mul_le_of_le_one_right l0.le (by linarith [r.1])
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact x1.trans this
  obtain ⟨t, t0, t1le, tr, hx⟩ := t_of_x l0 hE T.root x0 x1 hr
  have dl : (0:ℝ) < (P.hi:ℝ) - P.lo := by
    have : (P.lo:ℝ) < P.hi := by exact_mod_cast lohi
    linarith
  obtain ⟨v, hv⟩ : ∃ z0 , z0 = cube ((l - P.lo) / ((P.hi:ℝ) - P.lo)) 0 t := ⟨_, rfl⟩
  have mem : ∀ i, 0 ≤ v i ∧ v i ≤ 1 := by
    rw [hv]
    exact cube_mem (div_nonneg (by linarith) dl.le) ((div_le_one dl).2 (by linarith)) le_rfl zero_le_one t0 t1le
  have tr' : tre T (v 2) = t := by
    have v2 : v 2 = t := by rw [hv]; rfl
    unfold tre; rw [v2]; split
    next h => rw [tr h]
    next => rfl
  have At' : At P I T v l 1 := by
    refine ⟨?_, ?_, l0, zero_le_one, le_rfl, by rw [tr']; exact t0, by rw [tr']; exact t1le⟩
    · have v0 : v 0 = (l - P.lo) / ((P.hi:ℝ) - P.lo) := by rw [hv]; rfl
      simp only [aLam, Ex.eval_add, Ex.eval_mul, eval_qx, Ex.eval_v0, v0]
      push_cast; field_simp; ring
    · simp only [aE, Ex.eval_add, Ex.eval_mul, eval_qx, e0e, e1e]
      push_cast; ring
  have P1 := check_sound t1 _ w' c1 v mem
  have d := pos_d At'
  have z := pos_z At'
  have u := pos_u At'
  have lo' : (0:ℝ) < P.lo := by exact_mod_cast lo0
  have era : (ra P I : ℝ) = P.lo := by unfold ra; rw [e0e]; push_cast; ring
  have erb : (rb P I : ℝ) = P.hi := by unfold rb; rw [e1e]; push_cast; ring
  obtain ⟨h0, h1, h2⟩ := eta_bounds (P := P) (I := I) (l := l) (E := 1) (by rw [era, erb]; linarith)
    (by rw [era]; exact lo'.le) (by rw [era]; linarith) (by rw [erb]; linarith) la0 lb0 la lb Lm
  obtain ⟨ηl, hηl⟩ : ∃ z0 , z0 = (I.la : ℝ) + ((I.lb : ℝ) - I.la) / ((rb P I : ℝ) - ra P I) * (l * 1 - ra P I) := ⟨_, rfl⟩
  obtain ⟨ηh, hηh⟩ : ∃ z0 , z0 = (I.Lm : ℝ) + 1 / (1 + (rm P I : ℝ)) * (l * 1 - rm P I) := ⟨_, rfl⟩
  rw [← hηl] at h0 h1
  rw [← hηh] at h2
  have eH : (aH P I).eval v = ηl := by
    simp only [aH, Ex.eval_add, Ex.eval_mul, Ex.eval_sub, eval_qx, At'.lam, At'.e, hηl]; push_cast; ring
  have eEta : (aEta P I).eval v = ηh := by
    simp only [aEta, Ex.eval_add, Ex.eval_mul, Ex.eval_sub, eval_qx, At'.lam, At'.e, hηh]; push_cast; ring
  have eta : etaY l 0 = Real.log (1 + l * 1) := by unfold etaY rhoY; simp
  obtain ⟨p, hp⟩ : ∃ z0 , z0 = pre l 1 t := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by have := p_nonneg At'; rw [tr', ← hp] at this; exact this
  obtain ⟨r, hr'⟩ : ∃ z0 , z0 = l * 1 / (1 + l * 1) := ⟨_, rfl⟩
  have rr : rY l 0 = r := by rw [hr']; exact rY_eq hE
  obtain ⟨dt, hdt⟩ : ∃ z0 , z0 = 1 + l + l * 1 - t * l := ⟨_, rfl⟩
  have ep : p = dt * (l * 1) / ((1 + l + l * 1) * (1 + l * 1)) := by
    rw [hp, hdt]; unfold pre xre; field_simp
  have e1r : p * (1 - r) = dt * (l * 1) / ((1 + l + l * 1) * (1 + l * 1) ^ 2) := by
    rw [ep, hr']; field_simp; ring
  have d' := d.ne'
  have z' := z.ne'
  have h0' := h0.ne'
  have l0' := l0.ne'
  have ex : xre l 1 (tre T (v 2)) = x := by rw [tr', hx]
  have epv : pre l 1 (tre T (v 2)) = p := by rw [tr', hp]
  have eX : ∀ s : Tb, (atX P I T s).eval v = (1 + l + l * 1) ^ 3 * s.ev l (x / qq l) := fun s => by
    rw [eval_atX At', ex]
  have eP : ∀ s : Tb, (atP P I T s).eval v = ((1 + l + l * 1) * (1 + l * 1)) ^ 3 * s.ev l (p / qq l) := fun s => by
    rw [eval_atP At', epv]
  have edt : (aDt P I T).eval v = dt := by rw [e_dt At', tr', hdt]
  obtain ⟨hm11, h11e⟩ : ∃ z0 , z0 = T.msg.h11.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨hm12, h12e⟩ : ∃ z0 , z0 = T.msg.h12.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨hm22, h22e⟩ : ∃ z0 , z0 = T.msg.h22.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨k11r, hk11⟩ : ∃ z0 , z0 = p * (1 - r) * (1 + l) + r ^ 2 / ηl * hm11 := ⟨_, rfl⟩
  obtain ⟨k12r, hk12⟩ : ∃ z0 , z0 = p * (1 - r) * (1 / 8) + r ^ 2 / ηl * hm12 := ⟨_, rfl⟩
  obtain ⟨k22r, hk22⟩ : ∃ z0 , z0 = p * (1 - r) * ((7 / 50) * (1 + l) / l) + r ^ 2 / ηl * hm22 := ⟨_, rfl⟩
  have ek11 : (k11 P I T).eval v = (1 + l + l * 1) ^ 3 * (1 + l * 1) ^ 2 * ηl * k11r := by
    simp only [k11, rho2, Ex.eval_add, Ex.eval_mul, edt, At'.lam, At'.e, e_u At', e_d At', eH, eX, ← h11e]
    rw [hk11, e1r, hr']; exact ek_alg d' z' h0'
  have ek12 : (k12 P I T).eval v = (1 + l + l * 1) ^ 3 * (1 + l * 1) ^ 2 * ηl * k12r := by
    simp only [k12, rho2, Ex.eval_add, Ex.eval_mul, edt, At'.lam, At'.e, e_u At', e_d At', eH, eX,
      eval_qx, ← h12e]
    rw [hk12, e1r, hr']; push_cast; exact ek_alg d' z' h0'
  have ek22 : (k22 P I T).eval v = (1 + l + l * 1) ^ 3 * (1 + l * 1) ^ 2 * ηl * k22r := by
    simp only [k22, rho2, Ex.eval_add, Ex.eval_mul, edt, At'.lam, At'.e, e_u At', e_d At', eH, eX,
      eval_qx, ← h22e]
    rw [hk22, e1r, hr']; push_cast; exact ek22_alg d' z' h0' l0'
  obtain ⟨gm0, g0e⟩ : ∃ z0 , z0 = T.msg.g0.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨gm1, g1e⟩ : ∃ z0 , z0 = T.msg.g1.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨gm2, g2e⟩ : ∃ z0 , z0 = T.msg.g2.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨cm, cme⟩ : ∃ z0 , z0 = T.msg.c.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨KL, hKL⟩ : ∃ z0 , z0 = 1 + Lp.ev P.B l + (7 / 50) / l := ⟨_, rfl⟩
  have KLle : KL ≤ Kre P l := le_of_eq hKL
  obtain ⟨mu, hmu⟩ : ∃ z0 , z0 = (if T.isK then KL - T.th.ev l (x / qq l) else T.th.ev l (p / qq l)) * p := ⟨_, rfl⟩
  have cvz : ∀ y, T.pr.cv.ev l y = 0 := fun y => by rw [cv0]; simp [Tb.ev, Lp.ev]
  obtain ⟨Mr, hMr⟩ : ∃ z0 , z0 = mu - gm0 * ηh - r * (gm1 * 1 + gm2 * e2 T) - q2 k11r k12r k22r 1 (e2 T) - cm + 0 := ⟨_, rfl⟩
  have eMu : (mu0 P I T).eval v = ((1 + l + l * 1) * (1 + l * 1)) ^ 4 * mu := by
    rw [eval_mu0 At', ex, epv, hmu, hKL]
  have eM : (mm P I T).eval v = (1 + l + l * 1) ^ 3 * (1 + l * 1) ^ 3 * ηl * ((1 + l + l * 1) * (1 + l * 1)) * Mr := by
    simp only [mm, z2, Ex.eval_add, Ex.eval_sub, Ex.eval_mul, eval_qx, eMu, ek11, ek12, ek22, eP, eX, eH, eEta,
      e_z At', e_d At', At'.lam, At'.e, ← g0e, ← g1e, ← g2e, ← cme, cvz]
    rw [hMr, hr']; unfold q2; push_cast; exact em_alg z'
  have M0 : 0 ≤ Mr := by
    have c : 0 < (1 + l + l * 1) ^ 3 * (1 + l * 1) ^ 3 * ηl * ((1 + l + l * 1) * (1 + l * 1)) :=
      mul_pos (mul_pos (mul_pos (pow_pos d 3) (pow_pos z 3)) h0) (mul_pos d z)
    unfold zP at P1
    rw [eM] at P1
    exact nonneg_of_mul_nonneg_right P1 c
  refine finish (P := P) (T := T) (E := 1) (t := t) (ηl := ηl) (ηh := ηh) (KL := KL) l0 zero_le_one ⟨hE, hx⟩
    (by rw [← hp]; exact p0) h0 (by rw [eta]; exact h1) (by rw [eta]; exact h2) M x0 x1q KLle ?_
  rw [rr, ← hp]
  rw [hMr, hmu, hk11, hk12, hk22, g0e, g1e, g2e, h11e, h12e, h22e, cme] at M0
  simpa [cvz, q2] using M0

/-! ### Large `Y` -/

lemma mul_exp_le {Y Y0 : ℝ} (h1 : 1 ≤ Y0) (h : Y0 ≤ Y) : Y * Real.exp (-Y) ≤ Y0 * Real.exp (-Y0) := by
  have p : 0 < Y0 := by linarith
  have a : Y ≤ Y0 * Real.exp (Y - Y0) := by
    have := Real.add_one_le_exp (Y - Y0)
    nlinarith [mul_le_mul_of_nonneg_left this p.le]
  have e : Real.exp (Y - Y0) * Real.exp (-Y) = Real.exp (-Y0) := by
    rw [← Real.exp_add]; ring_nf
  have := mul_le_mul_of_nonneg_right a (Real.exp_pos (-Y)).le
  rwa [mul_assoc, e] at this

def okT : Bool :=
  decide (0 < P.lo ∧ P.lo < P.hi ∧ I.e0 = 0 ∧ 0 < I.e1 ∧ I.e1 < 1 ∧ 0 < I.lb ∧ 1 ≤ I.c)
    && Joint.logLo (1 / (1 + rb P I)) I.lb && Joint.logHi (1 / (1 + rm P I)) I.Lm && Joint.logLo I.e1 I.c
    && Joint.logHi I.e1 I.h1

set_option maxHeartbeats 3000000 in
/-- The cell `e^{-Y} ∈ [0, e1]`. -/
theorem tail_sound {P : Par} {I : Iv} {T : Typ} (ok : okT P I = true)
    (w1' : (tP1 P I T).wf = true) (w2' : (tP2 P I T).wf = true) (w3' : (tP3 P I T).wf = true)
    (w4' : (tP4 P I T).wf = true) {t1 t2 t3 t4 : Disp.Poly.Tree} (c1 : check t1 (tP1 P I T) = true)
    (c2 : check t2 (tP2 P I T) = true) (c3 : check t3 (tP3 P I T) = true) (c4 : check t4 (tP4 P I T) = true)
    {l Y x w1 w2 : ℝ} (M : MsgOk T.msg l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) (Y0 : 0 ≤ Y)
    (he1 : Real.exp (-Y) ≤ I.e1) (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T.root = true → x = 0) :
    Holds P T l Y x w1 w2 := by
  unfold okT at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨lo0, lohi, e0e, e10, e11, lb0, c1le⟩, lb⟩, Lm⟩, cc⟩, hh1⟩ := ok
  have l0 : 0 < l := lt_of_lt_of_le (by exact_mod_cast lo0) lo
  obtain ⟨E, hE⟩ : ∃ z0 , z0 = Real.exp (-Y) := ⟨_, rfl⟩
  rw [← hE] at he1
  have Ep : 0 < E := by rw [hE]; exact Real.exp_pos _
  have E1 : E ≤ 1 := by rw [hE]; exact Real.exp_le_one_iff.2 (by linarith)
  have x1q : x ≤ qq l := by
    have r := rY_facts l0 Y0
    have : xmax l Y ≤ qq l := by
      unfold xmax qq
      have a : 0 ≤ l * (1 - rY l Y) := mul_nonneg l0.le (by linarith [r.2.2])
      have b : l * (1 - rY l Y) ≤ l := mul_le_of_le_one_right l0.le (by linarith [r.1])
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact x1.trans this
  obtain ⟨t, t0, t1le, tr, hx⟩ := t_of_x l0 hE T.root x0 x1 hr
  have e10' : (0:ℝ) < I.e1 := by exact_mod_cast e10
  have e11' : (I.e1:ℝ) < 1 := by exact_mod_cast e11
  have e00 : (I.e0:ℝ) = 0 := by rw [e0e]; simp
  obtain ⟨At', mem, etre, v1⟩ := cube_at (P := P) (I := I) (T := T) (E := E) l0 lo hi lohi (by rw [e00]; exact Ep.le) he1
    (by rw [e0e]; exact e10) Ep.le E1 t0 t1le tr
  obtain ⟨v, hv⟩ : ∃ z0 , z0 = cube ((l - P.lo) / ((P.hi:ℝ) - P.lo)) ((E - I.e0) / ((I.e1:ℝ) - I.e0)) t := ⟨_, rfl⟩
  rw [← hv] at At' mem etre v1
  have P1 := check_sound t1 _ w1' c1 v mem
  have P2 := check_sound t2 _ w2' c2 v mem
  have P3 := check_sound t3 _ w3' c3 v mem
  have P4 := check_sound t4 _ w4' c4 v mem
  have d := pos_d At'
  have z := pos_z At'
  have u := pos_u At'
  have lo' : (0:ℝ) < P.lo := by exact_mod_cast lo0
  have dl : (P.lo:ℝ) < P.hi := by exact_mod_cast lohi
  have era : (ra P I : ℝ) = 0 := by unfold ra; rw [e0e]; simp
  have erb : (rb P I : ℝ) = P.hi * I.e1 := by unfold rb; push_cast; ring
  have rb0 : (0:ℝ) < rb P I := by rw [erb]; exact mul_pos (by linarith) e10'
  have ρ0 : 0 < l * E := mul_pos l0 Ep
  have ρ2 : l * E ≤ rb P I := by rw [erb]; exact mul_le_mul hi he1 Ep.le (by linarith)
  have lb' : (0:ℝ) < I.lb := by exact_mod_cast lb0
  obtain ⟨ηl, hηl⟩ : ∃ z0 , z0 = (I.lb : ℝ) / (rb P I : ℝ) * (l * E) := ⟨_, rfl⟩
  have h0 : 0 < ηl := by rw [hηl]; exact mul_pos (div_pos lb' rb0) ρ0
  have h1 : ηl ≤ Real.log (1 + l * E) := by
    have c := log_chord (a := 0) (la := 0) le_rfl rb0 ρ0.le ρ2 (by simp) (lo_log lb)
    rw [hηl]; simpa using c
  obtain ⟨ηh, hηh⟩ : ∃ z0 , z0 = (I.Lm : ℝ) + 1 / (1 + (rm P I : ℝ)) * (l * E - rm P I) := ⟨_, rfl⟩
  have h2 : Real.log (1 + l * E) ≤ ηh := by
    have rm0 : (0:ℝ) ≤ rm P I := by
      have e : (rm P I : ℝ) = ((ra P I : ℝ) + rb P I) / 2 := by unfold rm; push_cast; ring
      rw [e, era]; linarith
    rw [hηh]; exact log_tang ρ0.le rm0 (hi_log Lm)
  have eEta : (aEta P I).eval v = ηh := by
    simp only [aEta, Ex.eval_add, Ex.eval_mul, Ex.eval_sub, eval_qx, At'.lam, At'.e, hηh]; push_cast; ring
  have eta : etaY l Y = Real.log (1 + l * E) := by rw [hE]; rfl
  -- `Y` is large
  have logE : -Real.log E = Y := by rw [hE, Real.log_exp, neg_neg]
  have cY : (I.c:ℝ) ≤ Y := by
    have a := Joint.logLo_sound cc
    have b : Real.log E ≤ Real.log I.e1 := Real.log_le_log Ep he1
    linarith
  have c1' : (1:ℝ) ≤ I.c := by exact_mod_cast c1le
  have YE : Y * E ≤ (I.h1:ℝ) * I.e1 := by
    have a : -Real.log (I.e1:ℝ) ≤ I.h1 := Joint.logHi_sound hh1
    have b : (I.c:ℝ) ≤ -Real.log (I.e1:ℝ) := Joint.logLo_sound cc
    have le : -Real.log (I.e1:ℝ) ≤ Y := by
      have := Real.log_le_log Ep he1; linarith
    have k := mul_exp_le (by linarith : (1:ℝ) ≤ -Real.log (I.e1:ℝ)) le
    rw [neg_neg, Real.exp_log e10', ← hE] at k
    exact k.trans (mul_le_mul_of_nonneg_right a e10'.le)
  -- the real quantities
  obtain ⟨p, hp⟩ : ∃ z0 , z0 = pre l E t := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by have := p_nonneg At'; rw [etre, ← hp] at this; exact this
  obtain ⟨r, hr'⟩ : ∃ z0 , z0 = l * E / (1 + l * E) := ⟨_, rfl⟩
  have rr : rY l Y = r := by rw [hr']; exact rY_eq hE
  obtain ⟨dt, hdt⟩ : ∃ z0 , z0 = 1 + l + l * E - t * l := ⟨_, rfl⟩
  have ep : p = dt * (l * E) / ((1 + l + l * E) * (1 + l * E)) := by
    rw [hp, hdt]; unfold pre xre; field_simp
  have e1r : p * (1 - r) = dt * (l * E) / ((1 + l + l * E) * (1 + l * E) ^ 2) := by
    rw [ep, hr']; field_simp; ring
  have q0 : 0 < qq l := by unfold qq; positivity
  have τ0 : 0 ≤ x / qq l := div_nonneg x0 q0.le
  have τ1 : x / qq l ≤ 1 := (div_le_one q0).2 x1q
  have d' := d.ne'
  have z' := z.ne'
  have E0' := Ep.ne'
  have l0' := l0.ne'
  have lbn := lb'.ne'
  have rbn := rb0.ne'
  have ex : xre l E (tre T (v 2)) = x := by rw [etre, hx]
  have epv : pre l E (tre T (v 2)) = p := by rw [etre, hp]
  have eX : ∀ s : Tb, (atX P I T s).eval v = (1 + l + l * E) ^ 3 * s.ev l (x / qq l) := fun s => by
    rw [eval_atX At', ex]
  have eP : ∀ s : Tb, (atP P I T s).eval v = ((1 + l + l * E) * (1 + l * E)) ^ 3 * s.ev l (p / qq l) := fun s => by
    rw [eval_atP At', epv]
  have edt : (aDt P I T).eval v = dt := by rw [e_dt At', etre, hdt]
  obtain ⟨hm11, h11e⟩ : ∃ z0 , z0 = T.msg.h11.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨hm12, h12e⟩ : ∃ z0 , z0 = T.msg.h12.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨hm22, h22e⟩ : ∃ z0 , z0 = T.msg.h22.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨k11r, hk11⟩ : ∃ z0 , z0 = p * (1 - r) * (1 + l) + r ^ 2 / ηl * hm11 := ⟨_, rfl⟩
  obtain ⟨k12r, hk12⟩ : ∃ z0 , z0 = p * (1 - r) * (1 / 8) + r ^ 2 / ηl * hm12 := ⟨_, rfl⟩
  obtain ⟨k22r, hk22⟩ : ∃ z0 , z0 = p * (1 - r) * ((7 / 50) * (1 + l) / l) + r ^ 2 / ηl * hm22 := ⟨_, rfl⟩
  have pr0 : 0 ≤ p * (1 - r) := by
    refine mul_nonneg p0 ?_
    rw [hr', sub_nonneg, div_le_one z]; linarith
  have kp := k_psd (x := x) (c := 0) l0 (M.psd _ τ0 τ1) pr0 (div_nonneg (sq_nonneg r) h0.le)
  rw [← h11e, ← h12e, ← h22e, ← hk11, ← hk12, ← hk22] at kp
  have kform : ∀ v1 v2, 0 ≤ q2 k11r k12r k22r v1 v2 := by
    intro v1 v2
    have e : q2 k11r k12r k22r v1 v2
        = p * (1 - r) * q2 (1 + l) (1 / 8) ((7 / 50) * (1 + l) / l) v1 v2
          + r ^ 2 / ηl * q2 hm11 hm12 hm22 v1 v2 := by
      rw [hk11, hk12, hk22]; unfold q2; ring
    rw [e]
    have hm := M.psd _ τ0 τ1 v1 v2
    rw [← h11e, ← h12e, ← h22e] at hm
    exact add_nonneg (mul_nonneg pr0 (qm_psd l0 _ _)) (mul_nonneg (div_nonneg (sq_nonneg r) h0.le) hm)
  obtain ⟨D3, hD3⟩ : ∃ z0 , z0 = (1 + l + l * E) ^ 3 * (1 + l * E) ^ 2 := ⟨_, rfl⟩
  have D30 : 0 < D3 := by rw [hD3]; exact mul_pos (pow_pos d 3) (pow_pos z 2)
  have D3n := D30.ne'
  have el11 : (l11 P I T).eval v = D3 * k11r / E := by
    simp only [l11, Ex.eval_add, Ex.eval_mul, edt, At'.lam, e_u At', e_d At', eX, eval_qx, ← h11e]
    rw [hD3, hk11, e1r, hr', hηl]; push_cast; field_simp
  have el12 : (l12 P I T).eval v = D3 * k12r / E := by
    simp only [l12, Ex.eval_add, Ex.eval_mul, edt, At'.lam, e_d At', eX, eval_qx, ← h12e]
    rw [hD3, hk12, e1r, hr', hηl]; push_cast; field_simp
  have el22 : (l22 P I T).eval v = D3 * k22r / E := by
    simp only [l22, Ex.eval_add, Ex.eval_mul, edt, At'.lam, e_u At', e_d At', eX, eval_qx, ← h22e]
    rw [hD3, hk22, e1r, hr', hηl]; push_cast; field_simp
  obtain ⟨DS, hDS⟩ : ∃ z0 , z0 = D3 * (1 + l * E) := ⟨_, rfl⟩
  have DS0 : 0 < DS := by rw [hDS]; exact mul_pos D30 z
  have eDS : ((1 + l + l * E) * (1 + l * E)) ^ 3 = DS := by rw [hDS, hD3]; ring
  have edz : (1 + l + l * E) * (1 + l * E) = (aD P I).eval v * (aZ P I).eval v := by rw [e_d At', e_z At']
  obtain ⟨cEY, hcEY⟩ : ∃ z0 , z0 = (I.h1:ℝ) * I.e1 := ⟨_, rfl⟩
  obtain ⟨hp11, hp11e⟩ : ∃ z0 , z0 = T.pr.h11.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨hp12, hp12e⟩ : ∃ z0 , z0 = T.pr.h12.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨hp22, hp22e⟩ : ∃ z0 , z0 = T.pr.h22.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨a11r, ha11⟩ : ∃ z0 , z0 = hp11 - cEY * (k11r / E) := ⟨_, rfl⟩
  obtain ⟨a12r, ha12⟩ : ∃ z0 , z0 = hp12 - cEY * (k12r / E) := ⟨_, rfl⟩
  obtain ⟨a22r, ha22⟩ : ∃ z0 , z0 = hp22 - cEY * (k22r / E) := ⟨_, rfl⟩
  have ea11 : (a11 P I T).eval v = DS * a11r := by
    simp only [a11, Ex.eval_sub, Ex.eval_mul, eval_qx, eP, el11, e_z At', ← hp11e, eDS]
    rw [ha11, hDS, hcEY]; push_cast; ring
  have ea12 : (a12 P I T).eval v = DS * a12r := by
    simp only [a12, Ex.eval_sub, Ex.eval_mul, eval_qx, eP, el12, e_z At', ← hp12e, eDS]
    rw [ha12, hDS, hcEY]; push_cast; ring
  have ea22 : (a22 P I T).eval v = DS * a22r := by
    simp only [a22, Ex.eval_sub, Ex.eval_mul, eval_qx, eP, el22, e_z At', ← hp22e, eDS]
    rw [ha22, hDS, hcEY]; push_cast; ring
  obtain ⟨gm1, g1e⟩ : ∃ z0 , z0 = T.msg.g1.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨gm2, g2e⟩ : ∃ z0 , z0 = T.msg.g2.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨gp1, gp1e⟩ : ∃ z0 , z0 = T.pr.g1.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨gp2, gp2e⟩ : ∃ z0 , z0 = T.pr.g2.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨b1r, hb1⟩ : ∃ z0 , z0 = k11r * 1 + k12r * e2 T + (gp1 + r * gm1) / 2 := ⟨_, rfl⟩
  obtain ⟨b2r, hb2⟩ : ∃ z0 , z0 = k12r * 1 + k22r * e2 T + (gp2 + r * gm2) / 2 := ⟨_, rfl⟩
  have eB1 : (cc1 P I T).eval v = DS * b1r := by
    simp only [cc1, z2, Ex.eval_add, Ex.eval_mul, eval_qx, el11, el12, eP, eX, e_z At', At'.lam, At'.e,
      ← gp1e, ← g1e]
    rw [hb1, hDS, hD3, hr']; push_cast; field_simp
  have eB2 : (cc2 P I T).eval v = DS * b2r := by
    simp only [cc2, z2, Ex.eval_add, Ex.eval_mul, eval_qx, el12, el22, eP, eX, e_z At', At'.lam, At'.e,
      ← gp2e, ← g2e]
    rw [hb2, hDS, hD3, hr']; push_cast; field_simp
  obtain ⟨detr, hdetr⟩ : ∃ z0 , z0 = a11r * a22r - a12r ^ 2 := ⟨_, rfl⟩
  obtain ⟨adjr, hadj⟩ : ∃ z0 , z0 = adj2 a11r a12r a22r b1r b2r := ⟨_, rfl⟩
  have edet : (tdet P I T).eval v = DS ^ 2 * detr := by
    simp only [tdet, Ex.eval_sub, Ex.eval_mul, ea11, ea12, ea22]
    rw [hdetr]; ring
  have eadj : (tadj P I T).eval v = DS ^ 3 * adjr := by
    simp only [tadj, Ex.eval_add, Ex.eval_sub, Ex.eval_mul, eval_qx, ea11, ea12, ea22, eB1, eB2]
    rw [hadj]; unfold adj2; push_cast; ring
  obtain ⟨gm0, g0e⟩ : ∃ z0 , z0 = T.msg.g0.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨cm, cme⟩ : ∃ z0 , z0 = T.msg.c.ev l (x / qq l) := ⟨_, rfl⟩
  obtain ⟨cv, cve⟩ : ∃ z0 , z0 = T.pr.cv.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨al, ale⟩ : ∃ z0 , z0 = T.pr.g0.ev l (p / qq l) := ⟨_, rfl⟩
  obtain ⟨KL, hKL⟩ : ∃ z0 , z0 = 1 + Lp.ev P.B l + (7 / 50) / l := ⟨_, rfl⟩
  have KLle : KL ≤ Kre P l := le_of_eq hKL
  obtain ⟨mu, hmu⟩ : ∃ z0 , z0 = (if T.isK then KL - T.th.ev l (x / qq l) else T.th.ev l (p / qq l)) * p := ⟨_, rfl⟩
  obtain ⟨Mr, hMr⟩ : ∃ z0 , z0 = mu - gm0 * ηh - r * (gm1 * 1 + gm2 * e2 T) - q2 k11r k12r k22r 1 (e2 T) - cm + cv := ⟨_, rfl⟩
  have eMu : (mu0 P I T).eval v = ((1 + l + l * E) * (1 + l * E)) ^ 4 * mu := by
    rw [eval_mu0 At', ex, epv, hmu, hKL]
  have eM : (tm P I T).eval v = DS * ((1 + l + l * E) * (1 + l * E)) * Mr := by
    simp only [tm, z2, Ex.eval_add, Ex.eval_sub, Ex.eval_mul, eval_qx, eMu, el11, el12, el22, eP, eX, eEta,
      e_z At', e_d At', At'.lam, At'.e, ← g0e, ← g1e, ← g2e, ← cme, ← cve]
    rw [hMr, hDS, hD3, hr']; unfold q2; push_cast; field_simp
  have eg0 : (atP P I T T.pr.g0).eval v = DS * al := by rw [eP, eDS, ale]
  have Q1 : 0 < a11r := by
    simp only [tP1, Ex.eval_sub, ea11, eval_qx] at P1
    push_cast at P1
    exact pos_of_mul_pos_right (by linarith) DS0.le
  have Q2 : 0 < detr := by
    simp only [tP2, Ex.eval_sub, edet, eval_qx] at P2
    push_cast at P2
    exact pos_of_mul_pos_right (show 0 < DS ^ 2 * detr by linarith) (sq_nonneg _)
  have Q3 : adjr ≤ al * detr := by
    simp only [tP3, Ex.eval_sub, Ex.eval_mul, eg0, edet, eadj] at P3
    have e : DS * al * (DS ^ 2 * detr) - DS ^ 3 * adjr = DS ^ 3 * (al * detr - adjr) := by ring
    rw [e] at P3
    have := nonneg_of_mul_nonneg_right P3 (pow_pos DS0 3)
    linarith
  have Q4 : (I.c:ℝ) * adjr ≤ (Mr + al * I.c) * detr := by
    simp only [tP4, Ex.eval_add, Ex.eval_sub, Ex.eval_mul, eval_qx, eM, eg0, edet, eadj, e_d At', e_z At'] at P4
    have e : (DS * ((1 + l + l * E) * (1 + l * E)) * Mr + DS * al * I.c * (1 + l + l * E) * (1 + l * E))
          * (DS ^ 2 * detr) - I.c * (DS ^ 3 * adjr) * ((1 + l + l * E) * (1 + l * E))
        = (DS ^ 3 * ((1 + l + l * E) * (1 + l * E))) * ((Mr + al * I.c) * detr - I.c * adjr) := by ring
    rw [e] at P4
    have := nonneg_of_mul_nonneg_right P4 (mul_pos (pow_pos DS0 3) (mul_pos d z))
    linarith
  rw [hdetr, hadj] at Q3 Q4
  rw [hdetr] at Q2
  have core := core_tail (M := Mr) (al := al) (b1 := b1r) (b2 := b2r) (h11 := hp11) (h12 := hp12) (h22 := hp22)
    (k11 := k11r) (k12 := k12r) (k22 := k22r) (a11 := a11r) (a12 := a12r) (a22 := a22r) (Y := Y) (Y1 := I.c)
    (w1 := w1) (w2 := w2) (by linarith only [c1']) cY (fun v1 v2 => by
      have k := kform v1 v2
      have e1 : q2 a11r a12r a22r v1 v2 = q2 hp11 hp12 hp22 v1 v2 - cEY * (q2 k11r k12r k22r v1 v2 / E) := by
        rw [ha11, ha12, ha22]; unfold q2; ring
      have le : Y * E ≤ cEY := by rw [hcEY]; exact YE
      have h5 : Y * q2 k11r k12r k22r v1 v2 ≤ cEY * (q2 k11r k12r k22r v1 v2 / E) := by
        rw [mul_div_assoc', le_div_iff₀ Ep]
        exact le_of_eq_of_le (mul_right_comm _ _ _) (mul_le_mul_of_nonneg_right le k)
      rw [e1]; exact sub_le_sub_left h5 _) Q1 Q2 Q3 Q4
  refine finish (P := P) (T := T) (E := E) (t := t) (ηl := ηl) (ηh := ηh) (KL := KL) l0 Ep.le ⟨hE, hx⟩
    (by rw [← hp]; exact p0) h0 (by rw [eta]; exact h1) (by rw [eta]; exact h2) M x0 x1q KLle ?_
  rw [rr, ← hp]
  rw [hMr, hmu, hb1, hb2, hk11, hk12, hk22, g0e, g1e, g2e, h11e, h12e, h22e, cme, cve, gp1e, gp2e, ale,
    hp11e, hp12e, hp22e] at core
  exact core

end FPL.Disp.Mixed

#print axioms FPL.Disp.Mixed.int_sound
#print axioms FPL.Disp.Mixed.zero_sound
#print axioms FPL.Disp.Mixed.tail_sound
