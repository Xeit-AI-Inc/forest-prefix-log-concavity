import FPL.Disp.Mixed.Gen

/-!
# 5.6(b): from the certificate to the forests

`mixed_of_cells`: data tables, the side conditions, and the nineteen conditions `AllHolds`/`ZHolds` on one range
`[lo, hi]` give `θ + (7/50) ω - R/4 ≤ Bt(λ) - 1/(4 (1 + λ))` for every `λ` of the range.

S is claimed, not established.
-/

open Finset
open scoped Classical

noncomputable section

namespace FPL.Disp.Mixed

open FPL FPL.Coins FPL.Disp.Mixed.Data FPL.Disp.Poly

/-- The data: messages of the three kinds of edges (`AN`, `NA`, `NN`; `NA` and `NN` with one form `H`), the two
weights and the function `m`. -/
structure Dat where
  a : Msg
  g0b : Tb
  g1b : Tb
  g2b : Tb
  cb : Tb
  n : Msg
  thA : Tb
  thN : Tb
  m : Tb

variable (d : Dat)

def Dat.b : Msg := ⟨d.g0b, d.g1b, d.g2b, d.n.h11, d.n.h12, d.n.h22, d.cb⟩

def tz : Tb := ⟨[], [], [], []⟩
def msgZ : Msg := ⟨tz, tz, tz, tz, tz, tz, tz⟩
def prZ : Prc := ⟨tz, tz, tz, tz, tz, tz, tz⟩

def Lp.lin (a b : ℚ) : Lp → Lp → Lp
  | x :: s, y :: t => (a * x + b * y) :: Lp.lin a b s t
  | [], t => t.map (b * ·)
  | s, [] => s.map (a * ·)

lemma Lp.ev_map (a : ℚ) (l : ℝ) : ∀ s : Lp, Lp.ev (s.map (a * ·)) l = a * Lp.ev s l
  | [] => by simp [Lp.ev]
  | x :: t => by
    rw [List.map_cons, Lp.ev_cons, Lp.ev_cons, Lp.ev_map a l t]; push_cast; ring

lemma Lp.ev_nil (l : ℝ) : Lp.ev [] l = 0 := by simp [Lp.ev]

lemma Lp.ev_lin (a b : ℚ) (l : ℝ) : ∀ s t : Lp, Lp.ev (Lp.lin a b s t) l = a * Lp.ev s l + b * Lp.ev t l
  | [], [] => by simp [Lp.lin, Lp.ev]
  | [], y :: t => by
    rw [Lp.lin, Lp.ev_map, Lp.ev_nil, mul_zero, zero_add]
  | x :: s, [] => by
    have h : Lp.lin a b (x :: s) [] = (x :: s).map (a * ·) := rfl
    rw [h, Lp.ev_map, Lp.ev_nil, mul_zero, add_zero]
  | x :: s, y :: t => by
    rw [Lp.lin, Lp.ev_cons, Lp.ev_cons, Lp.ev_cons, Lp.ev_lin a b l s t]; push_cast; ring

def Tb.lin (a : ℚ) (s : Tb) (b : ℚ) (t : Tb) : Tb :=
  ⟨Lp.lin a b s.c0 t.c0, Lp.lin a b s.c1 t.c1, Lp.lin a b s.c2 t.c2, Lp.lin a b s.c3 t.c3⟩

lemma ev_lin (a b : ℚ) (s t : Tb) (l τ : ℝ) : (Tb.lin a s b t).ev l τ = a * s.ev l τ + b * t.ev l τ := by
  unfold Tb.lin Tb.ev; simp only [Lp.ev_lin]; ring

lemma ev_tz (l τ : ℝ) : tz.ev l τ = 0 := by simp [tz, Tb.ev, Lp.ev]

/-- The price of one `AN` group. -/
def prA : Prc := ⟨d.a.g0, d.a.g1, d.a.g2, d.a.h11, d.a.h12, d.a.h22, d.a.c⟩

/-- The merged price at share `al` with loss `mu`, and the constant `cv`. -/
def prM (al mu : ℚ) (cv : Tb) : Prc :=
  ⟨Tb.lin 1 (Tb.lin al d.g0b (1 - al) d.n.g0) (-mu) d.m, Tb.lin al d.g1b (1 - al) d.n.g1,
    Tb.lin al d.g2b (1 - al) d.n.g2, d.n.h11, d.n.h12, d.n.h22, cv⟩

def cBN : Tb := Tb.lin 1 d.cb 1 d.n.c

def y1a : Typ := ⟨true, false, d.thA, d.b, prA d, false⟩
def y1b : Typ := ⟨true, true, d.thN, d.b, prA d, false⟩
def y1z : Typ := ⟨true, true, d.thN, d.b, prZ, false⟩
def y2 (al mu : ℚ) (cv : Tb) : Typ := ⟨false, false, d.thN, d.n, prM d al mu cv, false⟩
def y2r (al mu : ℚ) (cv : Tb) : Typ := ⟨false, false, d.thN, msgZ, prM d al mu cv, true⟩
def y3a (al mu : ℚ) (cv : Tb) : Typ := ⟨false, true, d.thA, d.a, prM d al mu cv, false⟩
def y3b (al mu : ℚ) (cv : Tb) : Typ := ⟨false, false, d.thN, d.a, prM d al mu cv, false⟩

def AllHolds (P : Par) (T : Typ) : Prop :=
  ∀ l Y x w1 w2 : ℝ, (P.lo:ℝ) ≤ l → l ≤ P.hi → 0 ≤ Y → 0 ≤ x → x ≤ xmax l Y → (T.root = true → x = 0) →
    (Y = 0 → w1 = 0 ∧ w2 = 0) → Holds P T l Y x w1 w2

def ZHolds (P : Par) (T : Typ) : Prop :=
  ∀ l x : ℝ, (P.lo:ℝ) ≤ l → l ≤ P.hi → 0 ≤ x → x ≤ xmax l 0 → (T.root = true → x = 0) → Holds P T l 0 x 0 0

/-- The three shares' conditions and their constants. -/
structure Conds (P : Par) (d : Dat) : Prop where
  c1a : AllHolds P (y1a d)
  c1b : AllHolds P (y1b d)
  c1z : ZHolds P (y1z d)
  c20 : AllHolds P (y2 d 0 0 (cBN d))
  c21 : AllHolds P (y2 d (1/4) (1/4) (cBN d))
  c23 : AllHolds P (y2 d (3/4) (1/4) (cBN d))
  c24 : AllHolds P (y2 d 1 0 d.cb)
  r20 : AllHolds P (y2r d 0 0 (cBN d))
  r21 : AllHolds P (y2r d (1/4) (1/4) (cBN d))
  r23 : AllHolds P (y2r d (3/4) (1/4) (cBN d))
  r24 : AllHolds P (y2r d 1 0 d.cb)
  a30 : AllHolds P (y3a d 0 0 d.n.c)
  a31 : AllHolds P (y3a d (1/4) (1/4) (cBN d))
  a33 : AllHolds P (y3a d (3/4) (1/4) (cBN d))
  a34 : AllHolds P (y3a d 1 0 d.cb)
  b30 : AllHolds P (y3b d 0 0 d.n.c)
  b31 : AllHolds P (y3b d (1/4) (1/4) (cBN d))
  b33 : AllHolds P (y3b d (3/4) (1/4) (cBN d))
  b34 : AllHolds P (y3b d 1 0 d.cb)

/-! ## Side conditions: polynomials in the position of `l` (`v0`) and `v2 = y/q` -/

variable (P : Par)

def one1 : Ex := Ex.q 1 1
def po (T : Tb) : Ex := T.hom (aLam P) Ex.v2 one1
def eps : Ex := Ex.q 1 1000000
def sDet (M : Msg) : Ex := po P M.h11 * po P M.h22 - po P M.h12 * po P M.h12 - eps
def sH (M : Msg) : Ex := po P M.h11 - eps
def sM : Ex :=
  po P d.m * (po P d.n.h11 * po P d.n.h22 - po P d.n.h12 * po P d.n.h12)
    - Ex.q 1 4 * ((po P d.g1b - po P d.n.g1) * (po P d.g1b - po P d.n.g1) * po P d.n.h22
      - Ex.q 2 1 * (po P d.g1b - po P d.n.g1) * (po P d.g2b - po P d.n.g2) * po P d.n.h12
      + (po P d.g2b - po P d.n.g2) * (po P d.g2b - po P d.n.g2) * po P d.n.h11)

def Pos1 (e : Ex) : Prop := ∀ σ τ : ℝ, 0 ≤ σ → σ ≤ 1 → 0 ≤ τ → τ ≤ 1 → 0 ≤ e.eval (cube σ 0 τ)

lemma pos1_of (t : Disp.Poly.Tree) (e : Ex) (w : e.wf = true) (c : check t e = true) : Pos1 e :=
  fun _ _ s0 s1 t0 t1 => check_sound t e w c _ (cube_mem s0 s1 le_rfl zero_le_one t0 t1)

/-- The activity at position `σ` of the range. -/
def lamAt (σ : ℝ) : ℝ := P.lo + ((P.hi : ℝ) - P.lo) * σ

lemma eval_aLam (σ τ : ℝ) : (aLam P).eval (cube σ 0 τ) = lamAt P σ := by
  simp [aLam, lamAt, cube]

lemma eval_po (T : Tb) (σ τ : ℝ) : (po P T).eval (cube σ 0 τ) = T.ev (lamAt P σ) τ := by
  have e : one1.eval (cube σ 0 τ) = 1 := by simp [one1]
  rw [po, eval_hom _ _ _ _ _ (by rw [e]; exact one_ne_zero), e, eval_aLam]
  simp [cube]

structure Sides (d : Dat) : Prop where
  ha : Pos1 (sH P d.a)
  da : Pos1 (sDet P d.a)
  hn : Pos1 (sH P d.n)
  dn : Pos1 (sDet P d.n)
  ca : Pos1 (po P d.a.c)
  cb : Pos1 (po P d.cb)
  cn : Pos1 (po P d.n.c)
  thN : Pos1 (po P d.thN)
  g0a : Pos1 (po P d.a.g0)
  g0b : Pos1 (po P d.g0b)
  g0n : Pos1 (po P d.n.g0)
  m : Pos1 (sM d P)

variable {P d}

lemma exists_pos (lohi : P.lo < P.hi) {l : ℝ} (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ lamAt P σ = l := by
  have dl : (0:ℝ) < (P.hi:ℝ) - P.lo := by
    have : (P.lo:ℝ) < P.hi := by exact_mod_cast lohi
    linarith
  refine ⟨(l - P.lo) / ((P.hi:ℝ) - P.lo), div_nonneg (by linarith) dl.le, (div_le_one dl).2 (by linarith), ?_⟩
  unfold lamAt; field_simp; ring

lemma sign_of (lohi : P.lo < P.hi) {T : Tb} (h : Pos1 (po P T)) {l : ℝ} (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi)
    {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) : 0 ≤ T.ev l τ := by
  obtain ⟨σ, s0, s1, e⟩ := exists_pos lohi lo hi
  have := h σ τ s0 s1 t0 t1; rwa [eval_po, e] at this

lemma psd_of_sides (lohi : P.lo < P.hi) {M : Msg} (h : Pos1 (sH P M)) (hd : Pos1 (sDet P M)) {l : ℝ}
    (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) :
    0 < M.h11.ev l τ ∧ 0 < M.h11.ev l τ * M.h22.ev l τ - M.h12.ev l τ ^ 2 := by
  obtain ⟨σ, s0, s1, el⟩ := exists_pos lohi lo hi
  have a := h σ τ s0 s1 t0 t1
  have b := hd σ τ s0 s1 t0 t1
  simp only [sH, sDet, Ex.eval_sub, Ex.eval_mul, eval_po, el] at a b
  have e : eps.eval (cube σ 0 τ) = 1 / 1000000 := by simp [eps]
  rw [e] at a b
  rw [sq]; constructor <;> linarith

lemma form_of_sides (lohi : P.lo < P.hi) {M : Msg} (h : Pos1 (sH P M)) (hd : Pos1 (sDet P M)) {l : ℝ}
    (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1)
    (v1 v2 : ℝ) : 0 ≤ q2 (M.h11.ev l τ) (M.h12.ev l τ) (M.h22.ev l τ) v1 v2 := by
  obtain ⟨a, b⟩ := psd_of_sides lohi h hd lo hi t0 t1
  have := quad2 (b1 := 0) (b2 := 0) (M := 0) (v1 := v1) (v2 := v2) a b (by simp [adj2])
  simpa using this

lemma msgOk_a (S : Sides P d) (lohi : P.lo < P.hi) {l : ℝ} (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) : MsgOk d.a l :=
  ⟨fun _ t0 t1 => sign_of lohi S.g0a lo hi t0 t1, fun _ t0 t1 => form_of_sides lohi S.ha S.da lo hi t0 t1⟩
lemma msgOk_b (S : Sides P d) (lohi : P.lo < P.hi) {l : ℝ} (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) : MsgOk d.b l :=
  ⟨fun _ t0 t1 => sign_of lohi S.g0b lo hi t0 t1,
    fun _ t0 t1 => form_of_sides lohi (M := d.n) S.hn S.dn lo hi t0 t1⟩
lemma msgOk_n (S : Sides P d) (lohi : P.lo < P.hi) {l : ℝ} (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) : MsgOk d.n l :=
  ⟨fun _ t0 t1 => sign_of lohi S.g0n lo hi t0 t1, fun _ t0 t1 => form_of_sides lohi S.hn S.dn lo hi t0 t1⟩
lemma msgOk_z (l : ℝ) : MsgOk msgZ l :=
  ⟨fun _ _ _ => by simp [msgZ, ev_tz], fun _ _ _ _ _ => by simp [msgZ, ev_tz, q2]⟩

/-- The claimed bound at `l`. -/
noncomputable def Bf (P : Par) (l : ℝ) : ℝ := Lp.ev P.B l - 1 / (4 * (1 + l))

/-! ## The data of the displacement theorem -/

variable (d)

def msgOf : Kind → Msg
  | .AN => d.a
  | .NA => d.b
  | .NN => d.n

def toD (B l : ℝ) : Data where
  B := !![1 + l, 1 / 8; 1 / 8, (7 / 50) * (1 + l) / l]
  K := 1 + B + (7 / 50) / l + (1 / 4) * (1 - qq l)
  g0 k y := (msgOf d k).g0.ev l (y / qq l)
  g k y := ![(msgOf d k).g1.ev l (y / qq l), (msgOf d k).g2.ev l (y / qq l)]
  H k y := !![(msgOf d k).h11.ev l (y / qq l), (msgOf d k).h12.ev l (y / qq l);
    (msgOf d k).h12.ev l (y / qq l), (msgOf d k).h22.ev l (y / qq l)]
  c k y := (msgOf d k).c.ev l (y / qq l)
  θA y := d.thA.ev l (y / qq l)
  θN y := d.thN.ev l (y / qq l)

variable {d}

lemma qf22 (a b c e : ℝ) (z : Fin 2 → ℝ) :
    qf !![a, b; c, e] z = a * z 0 ^ 2 + (b + c) * z 0 * z 1 + e * z 1 ^ 2 := by
  simp [qf, Fin.sum_univ_two]; ring

lemma qfH (B l : ℝ) (k : Kind) (y : ℝ) (z : Fin 2 → ℝ) :
    qf ((toD d B l).H k y) z
      = q2 ((msgOf d k).h11.ev l (y / qq l)) ((msgOf d k).h12.ev l (y / qq l)) ((msgOf d k).h22.ev l (y / qq l))
          (z 0) (z 1) := by
  show qf !![_, _; _, _] z = _
  rw [qf22]; unfold q2; ring

lemma ipg (B l : ℝ) (k : Kind) (y : ℝ) (z : Fin 2 → ℝ) :
    ip ((toD d B l).g k y) z = (msgOf d k).g1.ev l (y / qq l) * z 0 + (msgOf d k).g2.ev l (y / qq l) * z 1 := by
  simp [toD, ip, Fin.sum_univ_two]

lemma qfB (B l : ℝ) (z : Fin 2 → ℝ) :
    qf (toD d B l).B z = q2 (1 + l) (1 / 8) ((7 / 50) * (1 + l) / l) (z 0) (z 1) := by
  show qf !![_, _; _, _] z = _
  rw [qf22]; unfold q2; ring

lemma G_toD {B l : ℝ} (hl : 0 < l) (k : Kind) (x Y : ℝ) (z : Fin 2 → ℝ) :
    (toD d B l).G k x (etaY l Y) z
      = (msgOf d k).g0.ev l (x / qq l) * etaY l Y
        + rY l Y * ((msgOf d k).g1.ev l (x / qq l) * z 0 + (msgOf d k).g2.ev l (x / qq l) * z 1)
        + rY l Y ^ 2 / etaY l Y * q2 ((msgOf d k).h11.ev l (x / qq l)) ((msgOf d k).h12.ev l (x / qq l))
            ((msgOf d k).h22.ev l (x / qq l)) (z 0) (z 1)
        + (msgOf d k).c.ev l (x / qq l) := by
  have hr : 1 - Real.exp (-etaY l Y) = rY l Y := by
    have h : 0 < rhoY l Y := mul_pos hl (Real.exp_pos _)
    have h1 : 0 < 1 + rhoY l Y := by linarith
    unfold etaY rY
    rw [Real.exp_neg, Real.exp_log h1]; field_simp; ring
  unfold Data.G
  rw [hr, ipg, qfH]
  rfl

lemma eA_sub (w : Fin 2 → ℝ) : (eL 2 true - w) 0 = 1 - w 0 ∧ (eL 2 true - w) 1 = 1 - w 1 := by
  simp [eL]
lemma eN_sub (w : Fin 2 → ℝ) : (eL 2 false - w) 0 = 1 - w 0 ∧ (eL 2 false - w) 1 = 0 - w 1 := by
  simp [eL]

/-- `Holds` in the terms of the data. -/
lemma holds_D {P : Par} {l Y x : ℝ} (hl : 0 < l) (k : Kind) (T : Typ) (hm : T.msg = msgOf d k)
    (w : Fin 2 → ℝ) (z : Fin 2 → ℝ) (z0 : z 0 = 1 - w 0) (z1 : z 1 = e2 T - w 1)
    (h : Holds P T l Y x (w 0) (w 1)) :
    (toD d (Bf P l) l).G k x (etaY l Y) z ≤
      (if T.isK then (toD d (Bf P l) l).K - T.th.ev l (x / qq l) else T.th.ev l (pY l x Y / qq l)) * pY l x Y
        - pY l x Y * (1 - rY l Y) * qf (toD d (Bf P l) l).B z
        + (T.pr.g0.ev l (pY l x Y / qq l) * Y
          + (T.pr.g1.ev l (pY l x Y / qq l) * w 0 + T.pr.g2.ev l (pY l x Y / qq l) * w 1)
          + q2 (T.pr.h11.ev l (pY l x Y / qq l)) (T.pr.h12.ev l (pY l x Y / qq l)) (T.pr.h22.ev l (pY l x Y / qq l))
              (w 0) (w 1) / Y
          + T.pr.cv.ev l (pY l x Y / qq l)) := by
  have eK : (toD d (Bf P l) l).K = Kre P l := by
    show 1 + Bf P l + (7 / 50) / l + (1 / 4) * (1 - qq l) = Kre P l
    unfold Kre Bf
    have : (0:ℝ) < 1 + l := by linarith
    rw [one_sub_qq hl]; field_simp; ring
  rw [G_toD hl, qfB, z0, z1, eK]
  unfold Holds at h
  rw [hm] at h
  exact h

variable {P : Par}

lemma base (S : Sides P d) (lohi : P.lo < P.hi) {l : ℝ} (hl : 0 < l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi)
    (hB : 0 ≤ Bf P l) :
    Base (toD d (Bf P l) l) (fun y => d.m.ev l (y / qq l)) l (7 / 50) (-(1 / 4)) (Bf P l) := by
  have q0 : 0 < qq l := by unfold qq; positivity
  have q1 : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
  have τ : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ y / qq l ∧ y / qq l ≤ 1 := fun y y0 y1 =>
    ⟨div_nonneg y0 q0.le, (div_le_one q0).2 y1⟩
  have ok : ∀ k, MsgOk (msgOf d k) l := by
    intro k; cases k
    · exact msgOk_a S lohi lo hi
    · exact msgOk_b S lohi lo hi
    · exact msgOk_n S lohi lo hi
  refine
    { l_pos := hl, B_nonneg := hB, K_pos := ?_, hK := ?_, hB := ?_, hH := fun _ => rfl, H_psd := ?_, c_nonneg := ?_, θN_nonneg := ?_, m_psd := ?_ }
  · show 0 < 1 + Bf P l + (7 / 50) / l + (1 / 4) * (1 - qq l)
    have : 0 < (7 / 50 : ℝ) / l := by positivity
    linarith
  · show 1 + Bf P l + (7 / 50) / l + (1 / 4) * (1 - qq l) = 1 + Bf P l + (7 / 50) / l - -(1 / 4) * (1 - qq l)
    ring
  · intro b a
    rw [qfB, one_sub_qq hl]
    unfold q2 qq
    have : (0:ℝ) < 1 + l := by linarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  · intro k y y0 y1 z
    rw [qfH]; exact (ok k).psd _ (τ y y0 y1).1 (τ y y0 y1).2 _ _
  · intro k y y0 y1
    show 0 ≤ (msgOf d k).c.ev l (y / qq l)
    cases k
    · exact sign_of lohi S.ca lo hi (τ y y0 y1).1 (τ y y0 y1).2
    · exact sign_of lohi S.cb lo hi (τ y y0 y1).1 (τ y y0 y1).2
    · exact sign_of lohi S.cn lo hi (τ y y0 y1).1 (τ y y0 y1).2
  · intro y y0 y1
    exact sign_of lohi S.thN lo hi (τ y y0 y1).1 (τ y y0 y1).2
  · intro y y0 y1 s u
    obtain ⟨t0, t1⟩ := τ y y0 y1
    obtain ⟨a, b⟩ := psd_of_sides lohi S.hn S.dn lo hi t0 t1
    obtain ⟨σ, s0, s1, el⟩ := exists_pos lohi lo hi
    have M := S.m σ _ s0 s1 t0 t1
    simp only [sM, Ex.eval_sub, Ex.eval_mul, Ex.eval_add, eval_po, el] at M
    have e1 : (Ex.q 1 4).eval (cube σ 0 (y / qq l)) = 1 / 4 := by simp
    have e2 : (Ex.q 2 1).eval (cube σ 0 (y / qq l)) = 2 := by simp
    rw [e1, e2] at M
    have eip : ip (fun i => (toD d (Bf P l) l).g .NA y i - (toD d (Bf P l) l).g .NN y i) u
        = (d.g1b.ev l (y / qq l) - d.n.g1.ev l (y / qq l)) * u 0
          + (d.g2b.ev l (y / qq l) - d.n.g2.ev l (y / qq l)) * u 1 := by
      simp [ip, Fin.sum_univ_two, toD, msgOf, Dat.b]
    rw [qfH, eip]
    show 0 ≤ q2 (d.n.h11.ev l (y / qq l)) (d.n.h12.ev l (y / qq l)) (d.n.h22.ev l (y / qq l)) (u 0) (u 1) + _
      + s ^ 2 * d.m.ev l (y / qq l)
    set τ' := y / qq l
    have Q := quad2 (M := s ^ 2 * d.m.ev l τ') (b1 := s * (d.g1b.ev l τ' - d.n.g1.ev l τ') / 2)
      (b2 := s * (d.g2b.ev l τ' - d.n.g2.ev l τ') / 2) (v1 := u 0) (v2 := u 1) a b (by
        have := mul_nonneg (sq_nonneg s) M
        unfold adj2
        nlinarith)
    nlinarith [Q]

/-! ## The four families of conditions -/

lemma w1_of (C : Conds P d) {l : ℝ} (hl : 0 < l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) :
    W1 (toD d (Bf P l) l) l := by
  intro Y x w Y0 x0 x1 mm hmm
  have hw : Y = 0 → w 0 = 0 ∧ w 1 = 0 := fun h => absurd h Y0.ne'
  have z := eA_sub w
  have ep : price (toD d (Bf P l) l) .AN (pY l x Y) Y w + (toD d (Bf P l) l).c .AN (pY l x Y)
      = (prA d).g0.ev l (pY l x Y / qq l) * Y
          + ((prA d).g1.ev l (pY l x Y / qq l) * w 0 + (prA d).g2.ev l (pY l x Y / qq l) * w 1)
          + q2 ((prA d).h11.ev l (pY l x Y / qq l)) ((prA d).h12.ev l (pY l x Y / qq l))
              ((prA d).h22.ev l (pY l x Y / qq l)) (w 0) (w 1) / Y
          + (prA d).cv.ev l (pY l x Y / qq l) := by
    unfold price; rw [ipg, qfH]; rfl
  rw [ep]
  rcases hmm with h | h <;> rw [h]
  · exact holds_D (d := d) hl .NA (y1a d) rfl w _ z.1 (by rw [z.2]; simp [y1a, e2])
      (C.c1a l Y x _ _ lo hi Y0.le x0 x1 (by simp [y1a]) hw)
  · exact holds_D (d := d) hl .NA (y1b d) rfl w _ z.1 (by rw [z.2]; simp [y1b, e2])
      (C.c1b l Y x _ _ lo hi Y0.le x0 x1 (by simp [y1b]) hw)

lemma w1z_of (C : Conds P d) {l : ℝ} (hl : 0 < l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) :
    W1z (toD d (Bf P l) l) l := by
  intro x x0 x1
  have h := holds_D (d := d) (P := P) (Y := 0) (x := x) hl .NA (y1z d) rfl 0 (eL 2 true) (by simp [eL])
    (by simp [eL, y1z, e2]) (C.c1z l x lo hi x0 x1 (by simp [y1z]))
  have e : ((y1z d).pr.g0.ev l (pY l x 0 / qq l) * 0
        + ((y1z d).pr.g1.ev l (pY l x 0 / qq l) * (0 : Fin 2 → ℝ) 0
          + (y1z d).pr.g2.ev l (pY l x 0 / qq l) * (0 : Fin 2 → ℝ) 1)
        + q2 ((y1z d).pr.h11.ev l (pY l x 0 / qq l)) ((y1z d).pr.h12.ev l (pY l x 0 / qq l))
            ((y1z d).pr.h22.ev l (pY l x 0 / qq l)) ((0 : Fin 2 → ℝ) 0) ((0 : Fin 2 → ℝ) 1) / 0
        + (y1z d).pr.cv.ev l (pY l x 0 / qq l)) = 0 := by
    simp [y1z, prZ, ev_tz]
  rw [e, add_zero] at h
  exact h

lemma mprice_eq (B l : ℝ) (al mu : ℚ) (cv : Tb) (y Y : ℝ) (w : Fin 2 → ℝ) :
    mprice (toD d B l) (fun y => d.m.ev l (y / qq l)) al mu y Y w + cv.ev l (y / qq l)
      = (prM d al mu cv).g0.ev l (y / qq l) * Y
          + ((prM d al mu cv).g1.ev l (y / qq l) * w 0 + (prM d al mu cv).g2.ev l (y / qq l) * w 1)
          + q2 ((prM d al mu cv).h11.ev l (y / qq l)) ((prM d al mu cv).h12.ev l (y / qq l))
              ((prM d al mu cv).h22.ev l (y / qq l)) (w 0) (w 1) / Y
          + (prM d al mu cv).cv.ev l (y / qq l) := by
  unfold mprice
  rw [ipg, ipg, qfH]
  have eg : ∀ k y, (toD d B l).g0 k y = (msgOf d k).g0.ev l (y / qq l) := fun _ _ => rfl
  rw [eg, eg]
  simp only [prM, ev_lin, msgOf, Dat.b]
  push_cast
  ring

lemma w2_of {l : ℝ} (hl : 0 < l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) (al mu : ℚ) (cv : Tb) (cvf : ℝ → ℝ)
    (hcv : ∀ y, cvf y = cv.ev l (y / qq l)) (h1 : AllHolds P (y2 d al mu cv)) (h2 : AllHolds P (y2r d al mu cv)) :
    W2at (toD d (Bf P l) l) (fun y => d.m.ev l (y / qq l)) l al mu cvf := by
  intro Y x w Y0 x0 x1
  have hw : Y = 0 → w 0 = 0 ∧ w 1 = 0 := fun h => absurd h Y0.ne'
  have z := eN_sub w
  have er : rhs2 (toD d (Bf P l) l) (fun y => d.m.ev l (y / qq l)) l al mu (cvf (pY l x Y)) x Y w
      = d.thN.ev l (pY l x Y / qq l) * pY l x Y
        - pY l x Y * (1 - rY l Y) * qf (toD d (Bf P l) l).B (eL 2 false - w)
        + ((prM d al mu cv).g0.ev l (pY l x Y / qq l) * Y
          + ((prM d al mu cv).g1.ev l (pY l x Y / qq l) * w 0 + (prM d al mu cv).g2.ev l (pY l x Y / qq l) * w 1)
          + q2 ((prM d al mu cv).h11.ev l (pY l x Y / qq l)) ((prM d al mu cv).h12.ev l (pY l x Y / qq l))
              ((prM d al mu cv).h22.ev l (pY l x Y / qq l)) (w 0) (w 1) / Y
          + (prM d al mu cv).cv.ev l (pY l x Y / qq l)) := by
    unfold rhs2
    rw [hcv, mprice_eq]
    rfl
  rw [er]
  constructor
  · exact holds_D (d := d) hl .NN (y2 d al mu cv) rfl w _ z.1 (by rw [z.2]; simp [y2, e2])
      (h1 l Y x _ _ lo hi Y0.le x0 x1 (by simp [y2]) hw)
  · intro hx
    have h := h2 l Y x (w 0) (w 1) lo hi Y0.le x0 x1 (fun _ => hx) hw
    have z' : (eL 2 false - w) 1 = e2 (y2r d al mu cv) - w 1 := by rw [z.2]; simp [y2r, e2]
    have e := qfB (d := d) (Bf P l) l (eL 2 false - w)
    rw [z.1, z.2] at e
    unfold Holds at h
    have e0 : e2 (y2r d al mu cv) = 0 := by simp [y2r, e2]
    rw [e0] at h
    have em : (y2r d al mu cv).msg = msgZ := rfl
    rw [em] at h
    simp only [msgZ, ev_tz, q2, zero_mul, mul_zero, add_zero, zero_add, Rat.cast_zero, zero_pow two_ne_zero, zero_div] at h
    rw [e]
    unfold q2
    exact h

lemma w3_of {l : ℝ} (hl : 0 < l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) (al mu : ℚ) (cv : Tb) (cvf : ℝ → ℝ)
    (hcv : ∀ y, cvf y = cv.ev l (y / qq l)) (h1 : AllHolds P (y3a d al mu cv)) (h2 : AllHolds P (y3b d al mu cv)) :
    W3at (toD d (Bf P l) l) (fun y => d.m.ev l (y / qq l)) l al mu cvf := by
  intro Y x w Y0 x0 x1 g hg
  have hw : Y = 0 → w 0 = 0 ∧ w 1 = 0 := fun h => absurd h Y0.ne'
  have z := eN_sub w
  rw [hcv, mprice_eq]
  rcases hg with h | h <;> rw [h]
  · have k := holds_D (d := d) hl .AN (y3a d al mu cv) rfl w _ z.1 (by rw [z.2]; simp [y3a, e2])
      (h1 l Y x _ _ lo hi Y0.le x0 x1 (by simp [y3a]) hw)
    simp only [sub_zero, mul_zero, add_zero]
    exact k
  · simp only [sub_self, mul_zero, zero_add]
    exact holds_D (d := d) hl .AN (y3b d al mu cv) rfl w _ z.1 (by rw [z.2]; simp [y3b, e2])
      (h2 l Y x _ _ lo hi Y0.le x0 x1 (by simp [y3b]) hw)

/-- **The joint bound from a certificate.** -/
theorem mixed_of_cells {V : Type} [Fintype V] (S : Sides P d) (C : Conds P d) (lohi : P.lo < P.hi)
    (hB : ∀ l : ℝ, (P.lo:ℝ) ≤ l → l ≤ P.hi → 0 ≤ Bf P l)
    (lo0 : (0:ℝ) < P.lo) (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) {l : ℝ}
    (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A + 7 / 50 * omega G l A - 1 / 4 * RR G l A ≤ Bf P l := by
  have hl : 0 < l := lt_of_lt_of_le lo0 lo
  have h2 : W2 (toD d (Bf P l) l) (fun y => d.m.ev l (y / qq l)) l :=
    { a0 := by
        simpa using w2_of hl lo hi 0 0 (cBN d) (fun y => (toD d (Bf P l) l).c .NA y + (toD d (Bf P l) l).c .NN y)
          (fun y => by simp [cBN, ev_lin, toD, msgOf, Dat.b]) C.c20 C.r20
      a1 := by
        simpa using w2_of hl lo hi (1/4) (1/4) (cBN d) (fun y => (toD d (Bf P l) l).c .NA y + (toD d (Bf P l) l).c .NN y)
          (fun y => by simp [cBN, ev_lin, toD, msgOf, Dat.b]) C.c21 C.r21
      a3 := by
        simpa using w2_of hl lo hi (3/4) (1/4) (cBN d) (fun y => (toD d (Bf P l) l).c .NA y + (toD d (Bf P l) l).c .NN y)
          (fun y => by simp [cBN, ev_lin, toD, msgOf, Dat.b]) C.c23 C.r23
      a4 := by
        simpa using w2_of hl lo hi 1 0 d.cb (fun y => (toD d (Bf P l) l).c .NA y) (fun _ => rfl) C.c24 C.r24 }
  have h3 : W3 (toD d (Bf P l) l) (fun y => d.m.ev l (y / qq l)) l :=
    { a0 := by
        simpa using w3_of hl lo hi 0 0 d.n.c (fun y => (toD d (Bf P l) l).c .NN y) (fun _ => rfl) C.a30 C.b30
      a1 := by
        simpa using w3_of hl lo hi (1/4) (1/4) (cBN d) (fun y => (toD d (Bf P l) l).c .NA y + (toD d (Bf P l) l).c .NN y)
          (fun y => by simp [cBN, ev_lin, toD, msgOf, Dat.b]) C.a31 C.b31
      a3 := by
        simpa using w3_of hl lo hi (3/4) (1/4) (cBN d) (fun y => (toD d (Bf P l) l).c .NA y + (toD d (Bf P l) l).c .NN y)
          (fun y => by simp [cBN, ev_lin, toD, msgOf, Dat.b]) C.a33 C.b33
      a4 := by
        simpa using w3_of hl lo hi 1 0 d.cb (fun y => (toD d (Bf P l) l).c .NA y) (fun _ => rfl) C.a34 C.b34 }
  have := mixed_of_cond (base (P := P) S lohi hl lo hi (hB l lo hi)) (w1_of C hl lo hi) (w1z_of C hl lo hi) h2 h3 G hG hn A hA
  linarith

end FPL.Disp.Mixed

#print axioms FPL.Disp.Mixed.mixed_of_cells
