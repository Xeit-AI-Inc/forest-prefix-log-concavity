import FPL.Disp.Joint.Cert

/-!
# 5.6(a): the generic polynomial certificate

Data functions are polynomials in `2 y/q - 1` and `2 s - 1`, where `s` is the position of `λ` in a closed piece
`[lo, hi]`; their coefficients are integers over `100000`.  `Q` is a rational function: a numerator
`FPL.Disp.Poly.Ex` over a product of powers of five fixed positive polynomials.

S is claimed, not established.
-/

open Finset

noncomputable section

namespace FPL.Disp.Joint

open FPL FPL.Disp.Poly

/-! ## Rational functions with fixed denominators -/

structure Den where
  u : ℕ := 0
  d : ℕ := 0
  z : ℕ := 0
  s : ℕ := 0
  h : ℕ := 0

structure Q where
  n : Ex
  e : Den := {}

structure Atoms where
  u : Ex
  d : Ex
  z : Ex
  s : Ex
  h : Ex

def mp (n a : Ex) : ℕ → Ex
  | 0 => n
  | k + 1 => mp n a k * a

def lift (A : Atoms) (q : Q) (m : Den) : Ex :=
  mp (mp (mp (mp (mp q.n A.u (m.u - q.e.u)) A.d (m.d - q.e.d)) A.z (m.z - q.e.z)) A.s (m.s - q.e.s))
    A.h (m.h - q.e.h)

def dmax (a b : Den) : Den :=
  ⟨Nat.max a.u b.u, Nat.max a.d b.d, Nat.max a.z b.z, Nat.max a.s b.s, Nat.max a.h b.h⟩

def qadd (A : Atoms) (p q : Q) : Q := ⟨lift A p (dmax p.e q.e) + lift A q (dmax p.e q.e), dmax p.e q.e⟩
def qsub (A : Atoms) (p q : Q) : Q := ⟨lift A p (dmax p.e q.e) - lift A q (dmax p.e q.e), dmax p.e q.e⟩
def qmul (p q : Q) : Q := ⟨p.n * q.n, ⟨p.e.u + q.e.u, p.e.d + q.e.d, p.e.z + q.e.z, p.e.s + q.e.s, p.e.h + q.e.h⟩⟩
def qc (n : ℤ) (d : ℕ) : Q := ⟨Ex.q n d, {}⟩

def dv (A : Atoms) (v : ℕ → ℝ) (e : Den) : ℝ :=
  A.u.eval v ^ e.u * A.d.eval v ^ e.d * A.z.eval v ^ e.z * A.s.eval v ^ e.s * A.h.eval v ^ e.h

def val (A : Atoms) (v : ℕ → ℝ) (q : Q) : ℝ := q.n.eval v / dv A v q.e

structure Pos (A : Atoms) (v : ℕ → ℝ) : Prop where
  u : 0 < A.u.eval v
  d : 0 < A.d.eval v
  z : 0 < A.z.eval v
  s : 0 < A.s.eval v
  h : 0 < A.h.eval v

variable {A : Atoms} {v : ℕ → ℝ}

lemma dv_pos (P : Pos A v) (e : Den) : 0 < dv A v e := by
  have := P.u; have := P.d; have := P.z; have := P.s; have := P.h
  unfold dv; positivity

lemma eval_mp (n a : Ex) (k : ℕ) : (mp n a k).eval v = n.eval v * a.eval v ^ k := by
  induction k with
  | zero => simp [mp]
  | succ k ih => simp only [mp, Ex.eval_mul, ih, pow_succ]; ring

lemma val_lift (P : Pos A v) (q : Q) (m : Den) (h1 : q.e.u ≤ m.u) (h2 : q.e.d ≤ m.d) (h3 : q.e.z ≤ m.z)
    (h4 : q.e.s ≤ m.s) (h5 : q.e.h ≤ m.h) : (lift A q m).eval v / dv A v m = val A v q := by
  have e1 : (lift A q m).eval v = q.n.eval v * (A.u.eval v ^ (m.u - q.e.u) * A.d.eval v ^ (m.d - q.e.d)
      * A.z.eval v ^ (m.z - q.e.z) * A.s.eval v ^ (m.s - q.e.s) * A.h.eval v ^ (m.h - q.e.h)) := by
    simp only [lift, eval_mp]; ring
  have e2 : dv A v m = dv A v q.e * (A.u.eval v ^ (m.u - q.e.u) * A.d.eval v ^ (m.d - q.e.d)
      * A.z.eval v ^ (m.z - q.e.z) * A.s.eval v ^ (m.s - q.e.s) * A.h.eval v ^ (m.h - q.e.h)) := by
    unfold dv
    conv_lhs => rw [← pow_mul_pow_sub (A.u.eval v) h1, ← pow_mul_pow_sub (A.d.eval v) h2,
      ← pow_mul_pow_sub (A.z.eval v) h3, ← pow_mul_pow_sub (A.s.eval v) h4,
      ← pow_mul_pow_sub (A.h.eval v) h5]
    ring
  have := P.u; have := P.d; have := P.z; have := P.s; have := P.h
  rw [e1, e2, val, mul_div_mul_right]
  positivity

lemma val_add (P : Pos A v) (p q : Q) : val A v (qadd A p q) = val A v p + val A v q := by
  have h : val A v (qadd A p q) = (lift A p (dmax p.e q.e)).eval v / dv A v (dmax p.e q.e)
      + (lift A q (dmax p.e q.e)).eval v / dv A v (dmax p.e q.e) := by
    rw [← add_div]; rfl
  rw [h, val_lift P p, val_lift P q] <;> first | exact Nat.le_max_left _ _ | exact Nat.le_max_right _ _

lemma val_sub (P : Pos A v) (p q : Q) : val A v (qsub A p q) = val A v p - val A v q := by
  have h : val A v (qsub A p q) = (lift A p (dmax p.e q.e)).eval v / dv A v (dmax p.e q.e)
      - (lift A q (dmax p.e q.e)).eval v / dv A v (dmax p.e q.e) := by
    rw [← sub_div]; rfl
  rw [h, val_lift P p, val_lift P q] <;> first | exact Nat.le_max_left _ _ | exact Nat.le_max_right _ _

lemma val_mul (p q : Q) : val A v (qmul p q) = val A v p * val A v q := by
  unfold val qmul dv
  simp only [Ex.eval_mul, pow_add]
  rw [div_mul_div_comm]
  ring

lemma val_qc (n : ℤ) (d : ℕ) : val A v (qc n d) = (n:ℝ) / d := by
  simp [val, qc, dv]

lemma val_ex (e : Ex) : val A v ⟨e, {}⟩ = e.eval v := by
  simp [val, dv]

lemma val_nonneg (P : Pos A v) {q : Q} {T : Tree} (hw : q.n.wf = true) (hc : check T q.n = true)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : 0 ≤ val A v q :=
  div_nonneg (check_sound T q.n hw hc v hv) (dv_pos P _).le

/-- The Boolean test of one polynomial. -/
def okQ (T : Tree) (q : Q) : Bool := q.n.wf && check T q.n

lemma okQ_sound (P : Pos A v) {q : Q} {T : Tree} (h : okQ T q = true) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    0 ≤ val A v q := by
  rw [okQ, Bool.and_eq_true] at h
  exact val_nonneg P h.1 h.2 hv

/-! ## Data functions -/

/-- Coefficient table: `c[i][j]` is the coefficient of `(2τ-1)^i (2s-1)^j`, over `100000`. -/
abbrev Tbl := List (List ℤ)

def hR (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => c + x * hR x cs

def hQ (A : Atoms) (x : Q) : List Q → Q
  | [] => qc 0 1
  | c :: cs => qadd A c (qmul x (hQ A x cs))

/-- The value at `v = 2τ - 1`, `w = 2s - 1`. -/
def tval (c : Tbl) (w v : ℝ) : ℝ := hR v (c.map fun row : List ℤ => hR w (row.map fun k : ℤ => (k:ℝ) / 100000))

def tQ (A : Atoms) (c : Tbl) (w v : Q) : Q :=
  hQ A v (c.map fun row : List ℤ => hQ A w (row.map fun k : ℤ => qc k 100000))

lemma val_hQ (P : Pos A v) (x : Q) (l : List Q) : val A v (hQ A x l) = hR (val A v x) (l.map (val A v)) := by
  induction l with
  | nil => simp [hQ, hR, val_qc]
  | cons c cs ih => simp only [hQ, hR, List.map_cons, val_add P, val_mul, ih]

lemma val_tQ (P : Pos A v) (c : Tbl) (w x : Q) : val A v (tQ A c w x) = tval c (val A v w) (val A v x) := by
  unfold tQ tval
  rw [val_hQ P, List.map_map]
  congr 1
  refine List.map_congr_left fun row _ => ?_
  simp only [Function.comp, val_hQ P, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp [val_qc]

/-! ## One condition -/

/-- A piece of `λ`, `[loN/D, (loN+dN)/D]`; `eta` picks the Padé bounds for `η`; `K = (1+a)/(1+λ)` or
`(1+aλ)/(1+λ)` with `a = aN/D`. -/
structure Par where
  loN : ℤ
  dN : ℕ
  D : ℕ
  aN : ℤ
  labelled : Bool
  eta : ℕ
  N : ℕ

/-- One condition: message data at `x`, price data at `p`, the weight `th`; `c` is the value of the statistic at the
vertex; `atP`: the multiplier is `th(p)`, else `K - th(x)`; `root`: there is no message and `x = 0`. -/
structure Typ where
  am : Tbl
  gm : Tbl
  hm : Tbl
  ap : Tbl
  gp : Tbl
  hp : Tbl
  th : Tbl
  c : Bool
  atP : Bool
  root : Bool

def exL (P : Par) : Ex := Ex.q P.loN P.D + Ex.q (P.dN : ℤ) P.D * Ex.v0

/-- `E = e^{-Y}` runs over `[e0/N, e1/N]`. -/
def exE (P : Par) (e0 e1 : ℕ) : Ex := Ex.q (e0 : ℤ) P.N + Ex.q ((e1 - e0 : ℕ) : ℤ) P.N * Ex.v1

def exRho (P : Par) (e0 e1 : ℕ) : Ex := exL P * exE P e0 e1

def atoms (P : Par) (e0 e1 : ℕ) : Atoms where
  u := Ex.q 1 1 + exL P
  d := Ex.q 1 1 + exL P + exRho P e0 e1
  z := Ex.q 1 1 + exRho P e0 e1
  s := if P.eta = 0 then Ex.q 1 1 else Ex.q 6 1 + Ex.q 3 1 * exRho P e0 e1
  h := if P.eta = 0 then Ex.q 1 1 else
        if P.eta = 1 then Ex.q 6 1 + Ex.q 4 1 * exRho P e0 e1
        else Ex.q 30 1 + Ex.q 36 1 * exRho P e0 e1 + Ex.q 9 1 * (exRho P e0 e1 * exRho P e0 e1)

/-- `r² / ηlow / ρ`. -/
def qS (P : Par) (e0 e1 : ℕ) : Q :=
  if P.eta = 0 then ⟨Ex.q 1 2 * (Ex.q 2 1 + exRho P e0 e1), { z := 2 }⟩
  else ⟨Ex.q 6 1 + Ex.q 6 1 * exRho P e0 e1 + exRho P e0 e1 * exRho P e0 e1, { s := 1, z := 2 }⟩

/-- `ηhigh / ρ`. -/
def qH1 (P : Par) (e0 e1 : ℕ) : Q :=
  if P.eta = 0 then ⟨Ex.q 1 2 * (Ex.q 2 1 + exRho P e0 e1), { z := 1 }⟩
  else if P.eta = 1 then ⟨Ex.q 6 1 + exRho P e0 e1, { h := 1 }⟩
  else ⟨Ex.q 30 1 + Ex.q 21 1 * exRho P e0 e1 + exRho P e0 e1 * exRho P e0 e1, { h := 1 }⟩

structure Vals where
  A : Q      -- M / ρ
  B : Q
  k : Q      -- k / ρ
  αp : Q
  Hp : Q

def mkA (At : Atoms) (m ph am H1 c gm zi k : Q) : Q :=
  qsub At (qsub At (qmul m ph) (qmul am H1)) (qmul c (qadd At (qmul gm zi) k))

def mkB (At : Atoms) (c ρ k gp gm zi : Q) : Q :=
  qadd At (qmul (qmul c ρ) k) (qmul (qadd At gp (qmul (qmul gm ρ) zi)) (qc 1 2))

lemma val_mkA {A : Atoms} {v : ℕ → ℝ} (P : Pos A v) (m ph am H1 c gm zi k : Q) :
    val A v (mkA A m ph am H1 c gm zi k)
      = val A v m * val A v ph - val A v am * val A v H1 - val A v c * (val A v gm * val A v zi + val A v k) := by
  unfold mkA; rw [val_sub P, val_sub P, val_mul, val_mul, val_mul, val_add P, val_mul]

lemma val_mkB {A : Atoms} {v : ℕ → ℝ} (P : Pos A v) (c ρ k gp gm zi : Q) :
    val A v (mkB A c ρ k gp gm zi)
      = val A v c * val A v ρ * val A v k + (val A v gp + val A v gm * val A v ρ * val A v zi) * (1 / 2) := by
  have h : val A v (qc 1 2) = 1 / 2 := by rw [val_qc]; norm_num
  unfold mkB; rw [val_add P, val_mul, val_mul, val_mul, val_add P, val_mul, val_mul, h]

def vals (P : Par) (T : Typ) (e0 e1 : ℕ) : Vals :=
  let At := atoms P e0 e1
  let t : Ex := if T.root then Ex.q 0 1 else Ex.v2
  let w : Q := ⟨Ex.q 2 1 * Ex.v0 - Ex.q 1 1, {}⟩
  let xτ : Q := ⟨t * At.u, { d := 1 }⟩
  let ph : Q := ⟨At.d - t * exL P, { d := 1, z := 1 }⟩
  let pτ : Q := ⟨(At.d - t * exL P) * exE P e0 e1 * At.u, { d := 1, z := 1 }⟩
  let data : Tbl → Q → Q := fun c τ => tQ At c w (qsub At (qmul (qc 2 1) τ) (qc 1 1))
  let K : Q := ⟨Ex.q 1 1 + Ex.q P.aN P.D * (if P.labelled then exL P else Ex.q 1 1), { u := 1 }⟩
  let m : Q := if T.atP then data T.th pτ else qsub At K (data T.th xτ)
  let am := data T.am xτ
  let gm := data T.gm xτ
  let Hm := data T.hm xτ
  let zi : Q := ⟨Ex.q 1 1, { z := 1 }⟩
  let c : Q := qc (if T.c then 1 else 0) 1
  let ρ : Q := ⟨exRho P e0 e1, {}⟩
  let k := qadd At (qmul Hm (qS P e0 e1)) (qmul ph zi)
  let gp := data T.gp pτ
  { A := mkA At m ph am (qH1 P e0 e1) c gm zi k
    B := mkB At c ρ k gp gm zi
    k := k
    αp := data T.ap pτ
    Hp := data T.hp pτ }

/-! ### An interval of `E` -/

/-- `[e0/N, e1/N]`; `h0, h1` bound `-log` at the ends from above; `cm` bounds `-log` of the midpoint from below
(`none`: use the tangent at `1`); four subdivision trees. All logarithms over `100000`. -/
structure Iv where
  e0 : ℕ
  e1 : ℕ
  h0 : ℤ
  h1 : ℤ
  cm : Option ℤ
  t1 : Tree
  t2 : Tree
  t3 : Tree
  t4 : Tree

def ivLogs (P : Par) (I : Iv) : Bool :=
  decide (0 < P.N ∧ 0 < I.e0 ∧ I.e0 < I.e1) && logHi (I.e0 / P.N) (I.h0 / 100000)
    && logHi (I.e1 / P.N) (I.h1 / 100000)
    && (match I.cm with
        | some c => logLo ((I.e0 + I.e1) / (2 * P.N)) (c / 100000)
        | none => true)

def exYhi (I : Iv) : Ex := Ex.q I.h0 100000 * (Ex.q 1 1 - Ex.v1) + Ex.q I.h1 100000 * Ex.v1

def exYlo (P : Par) (I : Iv) : Ex :=
  match I.cm with
  | some c => Ex.q c 100000 + Ex.q 1 1 - exE P I.e0 I.e1 * Ex.q (2 * P.N : ℕ) (I.e0 + I.e1)
  | none => Ex.q 1 1 - exE P I.e0 I.e1

def checkIv (P : Par) (T : Typ) (I : Iv) : Bool :=
  let At := atoms P I.e0 I.e1
  let V := vals P T I.e0 I.e1
  let ρ : Q := ⟨exRho P I.e0 I.e1, {}⟩
  let M := qmul ρ V.A
  let kY := qmul ρ V.k
  let Ylo : Q := ⟨exYlo P I, {}⟩
  let Yhi : Q := ⟨exYhi I, {}⟩
  let c0 : Q → Q := fun Y => qadd At M (qmul V.αp Y)
  let det : Q → Q := fun Y => qsub At (qmul (c0 Y) (qsub At V.Hp (qmul kY Y))) (qmul (qmul V.B V.B) Y)
  ivLogs P I && okQ I.t1 (c0 Ylo) && okQ I.t2 (qsub At V.Hp (qmul kY Yhi)) && okQ I.t3 (det Ylo)
    && okQ I.t4 (det Yhi)

/-! ### The tail `E ≤ e1/N` -/

structure Tl where
  e1 : ℕ
  Y1 : ℤ      -- lower bound of `-log (e1/N)`
  h : ℤ       -- upper bound of `-log (e1/N)`
  cEY : ℤ     -- `e1/N * h ≤ cEY`
  t1 : Tree
  t2 : Tree
  t3 : Tree
  t4 : Tree

def tlLogs (P : Par) (I : Tl) : Bool :=
  decide (0 < P.N ∧ 0 < I.e1 ∧ 4 * I.e1 ≤ P.N ∧ 100000 ≤ I.Y1 ∧ (I.e1 : ℚ) / P.N * (I.h / 100000) ≤ I.cEY / 100000)
    && logLo (I.e1 / P.N) (I.Y1 / 100000) && logHi (I.e1 / P.N) (I.h / 100000)

def checkTl (P : Par) (T : Typ) (I : Tl) : Bool :=
  let At := atoms P 0 I.e1
  let V := vals P T 0 I.e1
  let ρ : Q := ⟨exRho P 0 I.e1, {}⟩
  let M := qmul ρ V.A
  let L : Q := ⟨exL P, {}⟩
  let H' := qsub At V.Hp (qmul (qmul L V.k) (qc I.cEY 100000))
  let Y1 : Q := qc I.Y1 100000
  let a1 := qadd At (qmul V.αp Y1) M
  tlLogs P I && okQ I.t1 H' && okQ I.t2 a1 && okQ I.t3 (qsub At (qmul V.αp H') (qmul V.B V.B))
    && okQ I.t4 (qsub At (qmul a1 H') (qmul (qmul V.B V.B) Y1))

/-! ## Soundness -/

def lam0 (P : Par) : ℝ := (P.loN:ℝ) / P.D
def lam1 (P : Par) : ℝ := (P.loN:ℝ) / P.D + (P.dN:ℝ) / P.D

/-- The data function of the table `c` at `λ = l`. -/
def fn (P : Par) (c : Tbl) (l y : ℝ) : ℝ :=
  tval c (2 * ((l - lam0 P) / (lam1 P - lam0 P)) - 1) (2 * (y / qq l) - 1)

def Kf (P : Par) (l : ℝ) : ℝ := (1 + (P.aN:ℝ) / P.D * (if P.labelled then l else 1)) / (1 + l)

def cr (T : Typ) : ℝ := if T.c then 1 else 0

/-- The inequality of the condition `T` at `(λ, x, Y)`, for all `w`. -/
def Goal (P : Par) (T : Typ) (l x Y : ℝ) : Prop :=
  ∀ w, (Y = 0 → w = 0) →
    fn P T.am l x * etaY l Y + fn P T.gm l x * (rY l Y * (cr T - w))
        + fn P T.hm l x * ((rY l Y * (cr T - w)) ^ 2 / etaY l Y) ≤
      (if T.atP then fn P T.th l (pY l x Y) else Kf P l - fn P T.th l x) * pY l x Y
        - pY l x Y * (1 - rY l Y) * (cr T - w) ^ 2
        + (fn P T.ap l (pY l x Y) * Y + fn P T.gp l (pY l x Y) * w + fn P T.hp l (pY l x Y) * (w ^ 2 / Y))

/-- The signs that the certificate of one condition needs. -/
structure Signs (P : Par) (T : Typ) (l x Y : ℝ) : Prop where
  am : 0 ≤ fn P T.am l x
  hm : 0 ≤ fn P T.hm l x
  ap : 0 ≤ fn P T.ap l (pY l x Y)

/-- The facts about a point. -/
structure Pt (P : Par) (l x Y : ℝ) : Prop where
  D_pos : 0 < P.D
  dN_pos : 0 < P.dN
  l_pos : 0 < l
  lo : lam0 P ≤ l
  hi : l ≤ lam1 P
  Y0 : 0 ≤ Y
  x0 : 0 ≤ x
  x1 : x ≤ xmax l Y

def pt (P : Par) (e0 e1 : ℕ) (l x Y : ℝ) : ℕ → ℝ := fun i =>
  if i = 0 then (l - lam0 P) / (lam1 P - lam0 P)
  else if i = 1 then (Real.exp (-Y) - (e0:ℝ) / P.N) / (((e1 - e0 : ℕ) : ℝ) / P.N)
  else x * (1 + l + l * Real.exp (-Y)) / l

structure Eq0 (P : Par) (T : Typ) (e0 e1 : ℕ) (l x Y : ℝ) (v : ℕ → ℝ) : Prop where
  cube : ∀ i, 0 ≤ v i ∧ v i ≤ 1
  L : (exL P).eval v = l
  E : (exE P e0 e1).eval v = Real.exp (-Y)

lemma xmax_eq {l Y : ℝ} (hl : 0 < l) : xmax l Y = l / (1 + l + l * Real.exp (-Y)) := by
  have h : 0 < l * Real.exp (-Y) := mul_pos hl (Real.exp_pos _)
  have a : 0 < 1 + l * Real.exp (-Y) := by linarith
  have b : 0 < 1 + l + l * Real.exp (-Y) := by linarith
  have e : 1 - rY l Y = 1 / (1 + l * Real.exp (-Y)) := by
    unfold rY rhoY; field_simp; ring
  unfold xmax
  rw [e]; field_simp; ring

lemma pt_ok {P : Par} {T : Typ} {e0 e1 : ℕ} {l x Y : ℝ} (h : Pt P l x Y) (hN : 0 < P.N) (he : e0 < e1)
    (E0 : (e0:ℝ) / P.N ≤ Real.exp (-Y)) (E1 : Real.exp (-Y) ≤ (e1:ℝ) / P.N) :
    Eq0 P T e0 e1 l x Y (pt P e0 e1 l x Y) := by
  have D0 : (0:ℝ) < P.D := by exact_mod_cast h.D_pos
  have N0 : (0:ℝ) < P.N := by exact_mod_cast hN
  have dl : lam1 P - lam0 P = (P.dN:ℝ) / P.D := by unfold lam1 lam0; ring
  have dl0 : 0 < lam1 P - lam0 P := by
    rw [dl]; exact div_pos (by exact_mod_cast h.dN_pos) D0
  have ee : (((e1 - e0 : ℕ) : ℝ) / P.N) = (e1:ℝ) / P.N - (e0:ℝ) / P.N := by
    rw [Nat.cast_sub he.le]; ring
  have de0 : (0:ℝ) < ((e1 - e0 : ℕ) : ℝ) / P.N :=
    div_pos (by exact_mod_cast Nat.sub_pos_of_lt he) N0
  have hl := h.l_pos
  have E' : 0 < Real.exp (-Y) := Real.exp_pos _
  have den : 0 < 1 + l + l * Real.exp (-Y) := by have := mul_pos hl E'; linarith
  refine ⟨fun i => ?_, ?_, ?_⟩
  · unfold pt
    split
    · refine ⟨div_nonneg (by linarith [h.lo]) dl0.le, (div_le_one dl0).2 (by linarith [h.hi])⟩
    split
    · refine ⟨div_nonneg (by linarith) de0.le, (div_le_one de0).2 (by rw [ee]; linarith)⟩
    · have x0 := h.x0
      refine ⟨div_nonneg (mul_nonneg x0 den.le) hl.le, (div_le_one hl).2 ?_⟩
      have := h.x1
      rw [xmax_eq hl, le_div_iff₀ den] at this
      linarith
  · have e : (exL P).eval (pt P e0 e1 l x Y)
        = lam0 P + (P.dN:ℝ) / P.D * ((l - lam0 P) / (lam1 P - lam0 P)) := by
      simp [exL, pt, lam0]
    rw [e, ← dl]; field_simp; ring
  · have e : (exE P e0 e1).eval (pt P e0 e1 l x Y)
        = (e0:ℝ) / P.N + (((e1 - e0 : ℕ) : ℝ) / P.N)
          * ((Real.exp (-Y) - (e0:ℝ) / P.N) / (((e1 - e0 : ℕ) : ℝ) / P.N)) := by
      simp only [exE, Ex.eval_add, Ex.eval_mul, Ex.eval_q, Ex.eval_v1, pt, Int.cast_natCast]
      norm_num
    rw [e, mul_div_cancel₀ _ de0.ne']; ring

/-- The bounds for `η` that the certificate uses. -/
structure EtaB (P : Par) (At : Atoms) (e0 e1 : ℕ) (v : ℕ → ℝ) (ρ : ℝ) : Prop where
  S_pos : 0 < val At v (qS P e0 e1)
  up : Real.log (1 + ρ) ≤ ρ * val At v (qH1 P e0 e1)
  low : (ρ / (1 + ρ)) ^ 2 / (ρ * val At v (qS P e0 e1)) ≤ Real.log (1 + ρ)

lemma etaB {P : Par} {e0 e1 : ℕ} {v : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hv : (exRho P e0 e1).eval v = ρ) :
    Pos (atoms P e0 e1) v → EtaB P (atoms P e0 e1) e0 e1 v ρ := by
  intro _
  have a : 0 < 1 + ρ := by linarith
  have b : 0 < 2 + ρ := by linarith
  have c : 0 < 6 + 3 * ρ := by linarith
  have d : 0 < 6 + 6 * ρ + ρ * ρ := by nlinarith
  have z : (atoms P e0 e1).z.eval v = 1 + ρ := by simp [atoms, hv]
  have low2 := log_low2 hρ.le
  by_cases h0 : P.eta = 0
  · have S : val (atoms P e0 e1) v (qS P e0 e1) = (2 + ρ) / (2 * (1 + ρ) ^ 2) := by
      simp only [qS, h0, ite_true, val, dv, pow_zero, one_mul, mul_one, z, Ex.eval_mul, Ex.eval_add,
        Ex.eval_q, hv]
      try (push_cast; field_simp)
    have H : val (atoms P e0 e1) v (qH1 P e0 e1) = (2 + ρ) / (2 * (1 + ρ)) := by
      simp only [qH1, h0, ite_true, val, dv, pow_zero, pow_one, one_mul, mul_one, z, Ex.eval_mul, Ex.eval_add,
        Ex.eval_q, hv]
      try (push_cast; field_simp)
    refine ⟨by rw [S]; positivity, ?_, ?_⟩
    · rw [H]; refine (log_up1 hρ.le).trans (le_of_eq ?_); field_simp; try ring
    · rw [S]; refine le_trans (le_of_eq ?_) (log_low1 hρ.le); field_simp
  have s : (atoms P e0 e1).s.eval v = 6 + 3 * ρ := by simp [atoms, h0, hv]
  have S : val (atoms P e0 e1) v (qS P e0 e1) = (6 + 6 * ρ + ρ * ρ) / ((6 + 3 * ρ) * (1 + ρ) ^ 2) := by
    simp only [qS, h0, ite_false, val, dv, pow_zero, pow_one, one_mul, mul_one, z, s, Ex.eval_mul, Ex.eval_add,
      Ex.eval_q, hv]
    try (push_cast; field_simp)
  have Sp : 0 < val (atoms P e0 e1) v (qS P e0 e1) := by rw [S]; positivity
  have low : (ρ / (1 + ρ)) ^ 2 / (ρ * val (atoms P e0 e1) v (qS P e0 e1)) ≤ Real.log (1 + ρ) := by
    rw [S]; refine le_trans (le_of_eq ?_) low2; field_simp
  by_cases h1 : P.eta = 1
  · have h : (atoms P e0 e1).h.eval v = 6 + 4 * ρ := by simp [atoms, h0, h1, hv]
    have H : val (atoms P e0 e1) v (qH1 P e0 e1) = (6 + ρ) / (6 + 4 * ρ) := by
      simp only [qH1, h0, h1, ite_true, val, dv, h, Ex.eval_add, Ex.eval_q, hv]
      push_cast; simp [hv]
    refine ⟨Sp, ?_, low⟩
    rw [H]; refine (log_up2 hρ.le).trans (le_of_eq ?_); ring
  · have h : (atoms P e0 e1).h.eval v = 30 + 36 * ρ + 9 * (ρ * ρ) := by simp [atoms, h0, h1, hv]
    have H : val (atoms P e0 e1) v (qH1 P e0 e1) = (30 + 21 * ρ + ρ * ρ) / (30 + 36 * ρ + 9 * (ρ * ρ)) := by
      simp only [qH1, h0, h1, ite_false, val, dv, h, Ex.eval_add, Ex.eval_mul, Ex.eval_q, hv]
      push_cast; simp [hv]
    refine ⟨Sp, ?_, low⟩
    rw [H]; refine (log_up3 hρ.le).trans (le_of_eq ?_); ring

/-- What the numbers `vals` mean at a point. -/
structure Meaning (P : Par) (T : Typ) (e0 e1 : ℕ) (l x Y : ℝ) (v : ℕ → ℝ) : Prop where
  pos : Pos (atoms P e0 e1) v
  eta : EtaB P (atoms P e0 e1) e0 e1 v (l * Real.exp (-Y))
  rho : (exRho P e0 e1).eval v = l * Real.exp (-Y)
  k : val (atoms P e0 e1) v (vals P T e0 e1).k
      = fn P T.hm l x * val (atoms P e0 e1) v (qS P e0 e1)
        + (1 - x) / (1 + l * Real.exp (-Y)) * (1 / (1 + l * Real.exp (-Y)))
  A : val (atoms P e0 e1) v (vals P T e0 e1).A
      = (if T.atP then fn P T.th l (pY l x Y) else Kf P l - fn P T.th l x)
          * ((1 - x) / (1 + l * Real.exp (-Y)))
        - fn P T.am l x * val (atoms P e0 e1) v (qH1 P e0 e1)
        - cr T * (fn P T.gm l x * (1 / (1 + l * Real.exp (-Y))) + val (atoms P e0 e1) v (vals P T e0 e1).k)
  B : val (atoms P e0 e1) v (vals P T e0 e1).B
      = cr T * (l * Real.exp (-Y)) * val (atoms P e0 e1) v (vals P T e0 e1).k
        + (fn P T.gp l (pY l x Y) + fn P T.gm l x * (l * Real.exp (-Y)) * (1 / (1 + l * Real.exp (-Y)))) * (1 / 2)
  ap : val (atoms P e0 e1) v (vals P T e0 e1).αp = fn P T.ap l (pY l x Y)
  Hp : val (atoms P e0 e1) v (vals P T e0 e1).Hp = fn P T.hp l (pY l x Y)

lemma meaning {P : Par} {T : Typ} {e0 e1 : ℕ} {l x Y : ℝ} {v : ℕ → ℝ} (h : Pt P l x Y)
    (hv : Eq0 P T e0 e1 l x Y v) (hv0 : v 0 = (l - lam0 P) / (lam1 P - lam0 P))
    (hv2 : v 2 = x * (1 + l + l * Real.exp (-Y)) / l) (hroot : T.root = true → x = 0) :
    Meaning P T e0 e1 l x Y v := by
  have hl := h.l_pos
  have E' : 0 < Real.exp (-Y) := Real.exp_pos _
  set E := Real.exp (-Y) with hE
  have ρ0 : 0 < l * E := mul_pos hl E'
  have D0 : (0:ℝ) < P.D := by exact_mod_cast h.D_pos
  have rho : (exRho P e0 e1).eval v = l * E := by simp only [exRho, Ex.eval_mul, hv.L, hv.E]; rfl
  have u : (atoms P e0 e1).u.eval v = 1 + l := by simp [atoms, hv.L]
  have d : (atoms P e0 e1).d.eval v = 1 + l + l * E := by simp [atoms, hv.L, rho]
  have z : (atoms P e0 e1).z.eval v = 1 + l * E := by simp [atoms, rho]
  have u0 : 0 < 1 + l := by linarith
  have d0 : 0 < 1 + l + l * E := by linarith
  have z0 : 0 < 1 + l * E := by linarith
  have pos : Pos (atoms P e0 e1) v := by
    refine ⟨by rw [u]; exact u0, by rw [d]; exact d0, by rw [z]; exact z0, ?_, ?_⟩
    · by_cases h0 : P.eta = 0
      · simp [atoms, h0]
      · have : (atoms P e0 e1).s.eval v = 6 + 3 * (l * E) := by simp [atoms, h0, rho]
        rw [this]; positivity
    · by_cases h0 : P.eta = 0
      · simp [atoms, h0]
      by_cases h1 : P.eta = 1
      · have : (atoms P e0 e1).h.eval v = 6 + 4 * (l * E) := by simp [atoms, h0, h1, rho]
        rw [this]; positivity
      · have : (atoms P e0 e1).h.eval v = 30 + 36 * (l * E) + 9 * (l * E * (l * E)) := by
          simp [atoms, h0, h1, rho]
        rw [this]; positivity
  have qpos : 0 < qq l := by unfold qq; positivity
  have tv : (if T.root then Ex.q 0 1 else Ex.v2).eval v = x * (1 + l + l * E) / l := by
    by_cases hr : T.root = true
    · simp [hr, hroot hr]
    · simp [hr, hv2]
  have pe : pY l x Y = (1 - x) * (l * E / (1 + l * E)) := rfl
  -- the arguments
  have xt : val (atoms P e0 e1) v ⟨(if T.root then Ex.q 0 1 else Ex.v2) * (atoms P e0 e1).u, { d := 1 }⟩
      = x / qq l := by
    simp only [val, dv, pow_zero, pow_one, one_mul, mul_one, Ex.eval_mul, tv, u, d]
    unfold qq; field_simp
  have ph : val (atoms P e0 e1) v
      ⟨(atoms P e0 e1).d - (if T.root then Ex.q 0 1 else Ex.v2) * exL P, { d := 1, z := 1 }⟩
      = (1 - x) / (1 + l * E) := by
    simp only [val, dv, pow_zero, pow_one, one_mul, mul_one, Ex.eval_mul, Ex.eval_sub, tv, d, z, hv.L]
    field_simp
  have pt' : val (atoms P e0 e1) v
      ⟨((atoms P e0 e1).d - (if T.root then Ex.q 0 1 else Ex.v2) * exL P) * exE P e0 e1 * (atoms P e0 e1).u,
        { d := 1, z := 1 }⟩ = pY l x Y / qq l := by
    simp only [val, dv, pow_zero, pow_one, one_mul, mul_one, Ex.eval_mul, Ex.eval_sub, tv, u, d, z, hv.L, hv.E]
    rw [pe]; unfold qq; field_simp
    all_goals (simp only [← hE]; try ring)
  have wv : val (atoms P e0 e1) v ⟨Ex.q 2 1 * Ex.v0 - Ex.q 1 1, {}⟩
      = 2 * ((l - lam0 P) / (lam1 P - lam0 P)) - 1 := by
    rw [val_ex]; simp [hv0]
  have data : ∀ (c : Tbl) (τ : Q) (y : ℝ), val (atoms P e0 e1) v τ = y / qq l →
      val (atoms P e0 e1) v (tQ (atoms P e0 e1) c ⟨Ex.q 2 1 * Ex.v0 - Ex.q 1 1, {}⟩
        (qsub (atoms P e0 e1) (qmul (qc 2 1) τ) (qc 1 1))) = fn P c l y := by
    intro c τ y hτ
    rw [val_tQ pos, wv, val_sub pos, val_mul, val_qc, val_qc, hτ]
    unfold fn; congr 1; push_cast; ring
  have K : val (atoms P e0 e1) v
      ⟨Ex.q 1 1 + Ex.q P.aN P.D * (if P.labelled then exL P else Ex.q 1 1), { u := 1 }⟩ = Kf P l := by
    have e : (if P.labelled then exL P else Ex.q 1 1).eval v = (if P.labelled then l else 1) := by
      split_ifs <;> simp [hv.L]
    simp only [val, dv, pow_zero, pow_one, one_mul, mul_one, Ex.eval_add, Ex.eval_mul, Ex.eval_q, e, u]
    unfold Kf; simp
  have zi : val (atoms P e0 e1) v ⟨Ex.q 1 1, { z := 1 }⟩ = 1 / (1 + l * E) := by
    simp only [val, dv, pow_zero, pow_one, one_mul, mul_one, Ex.eval_q, z]; simp
  have ρv : val (atoms P e0 e1) v ⟨exRho P e0 e1, {}⟩ = l * E := by rw [val_ex, rho]
  have cv : val (atoms P e0 e1) v (qc (if T.c then 1 else 0) 1) = cr T := by
    rw [val_qc]; unfold cr; split_ifs <;> simp
  refine ⟨pos, etaB ρ0 rho pos, rho, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [vals]
    rw [val_add pos, val_mul, val_mul, data T.hm _ x xt, ph, zi]
  · have m : val (atoms P e0 e1) v (if T.atP then
          tQ (atoms P e0 e1) T.th ⟨Ex.q 2 1 * Ex.v0 - Ex.q 1 1, {}⟩ (qsub (atoms P e0 e1) (qmul (qc 2 1)
            ⟨((atoms P e0 e1).d - (if T.root then Ex.q 0 1 else Ex.v2) * exL P) * exE P e0 e1
              * (atoms P e0 e1).u, { d := 1, z := 1 }⟩) (qc 1 1))
        else qsub (atoms P e0 e1)
          ⟨Ex.q 1 1 + Ex.q P.aN P.D * (if P.labelled then exL P else Ex.q 1 1), { u := 1 }⟩
          (tQ (atoms P e0 e1) T.th ⟨Ex.q 2 1 * Ex.v0 - Ex.q 1 1, {}⟩ (qsub (atoms P e0 e1) (qmul (qc 2 1)
            ⟨(if T.root then Ex.q 0 1 else Ex.v2) * (atoms P e0 e1).u, { d := 1 }⟩) (qc 1 1))))
        = (if T.atP then fn P T.th l (pY l x Y) else Kf P l - fn P T.th l x) := by
      by_cases hP : T.atP = true
      · simp only [hP, ite_true]; exact data T.th _ _ pt'
      · simp only [hP, ite_false, Bool.false_eq_true]; rw [val_sub pos, K, data T.th _ x xt]
    refine (val_mkA pos _ _ _ _ _ _ _ _).trans ?_
    rw [m, ph, data T.am _ x xt, data T.gm _ x xt, cv, zi]
    rfl
  · refine (val_mkB pos _ _ _ _ _ _).trans ?_
    rw [cv, ρv, data T.gp _ _ pt', data T.gm _ x xt, zi]
    rfl
  · simp only [vals]; exact data T.ap _ _ pt'
  · simp only [vals]; exact data T.hp _ _ pt'

/-- From the meaning of the numbers to the inequality, once the quadratic in `w` is nonnegative. -/
lemma finish {P : Par} {T : Typ} {e0 e1 : ℕ} {l x Y : ℝ} {v : ℕ → ℝ} (h : Pt P l x Y)
    (M : Meaning P T e0 e1 l x Y v) (S : Signs P T l x Y)
    (core : ∀ w, (Y = 0 → w = 0) →
      0 ≤ l * Real.exp (-Y) * val (atoms P e0 e1) v (vals P T e0 e1).A
        + val (atoms P e0 e1) v (vals P T e0 e1).αp * Y
        + 2 * val (atoms P e0 e1) v (vals P T e0 e1).B * w
        + (val (atoms P e0 e1) v (vals P T e0 e1).Hp * (w ^ 2 / Y)
          - l * Real.exp (-Y) * val (atoms P e0 e1) v (vals P T e0 e1).k * w ^ 2)) :
    Goal P T l x Y := by
  intro w hw
  have hl := h.l_pos
  set E := Real.exp (-Y) with hE
  have ρ0 : 0 < l * E := mul_pos hl (Real.exp_pos _)
  have z0 : 0 < 1 + l * E := by linarith
  have re : rY l Y = l * E / (1 + l * E) := rfl
  have ee : etaY l Y = Real.log (1 + l * E) := rfl
  have pe : pY l x Y = (1 - x) * (l * E / (1 + l * E)) := rfl
  have η0 : 0 < etaY l Y := by rw [ee]; exact Real.log_pos (by linarith)
  have B := M.eta
  have r0 : 0 < rY l Y := by rw [re]; positivity
  have lowpos : 0 < (rY l Y) ^ 2 / (l * E * val (atoms P e0 e1) v (qS P e0 e1)) := by
    have := B.S_pos; positivity
  have c2 : cr T ^ 2 = cr T := by unfold cr; split_ifs <;> norm_num
  have inner := core w hw
  rw [M.ap, M.Hp] at inner
  have rr : rY l Y ^ 2 / ((rY l Y) ^ 2 / (l * E * val (atoms P e0 e1) v (qS P e0 e1)))
      = l * E * val (atoms P e0 e1) v (qS P e0 e1) := by
    have a : rY l Y ^ 2 ≠ 0 := by positivity
    have b : l * E * val (atoms P e0 e1) v (qS P e0 e1) ≠ 0 := by
      have := B.S_pos; positivity
    field_simp
  refine reduce (ηh := l * E * val (atoms P e0 e1) v (qH1 P e0 e1))
    (ηl := (rY l Y) ^ 2 / (l * E * val (atoms P e0 e1) v (qS P e0 e1)))
    (k := l * E * val (atoms P e0 e1) v (vals P T e0 e1).k)
    (M := l * E * val (atoms P e0 e1) v (vals P T e0 e1).A)
    (B := val (atoms P e0 e1) v (vals P T e0 e1).B) η0 ?_ ?_ lowpos S.am S.hm ?_ ?_ ?_ inner
  · rw [ee]; exact B.up
  · rw [ee, re]; exact B.low
  · rw [rr, M.k, pe, re]; simp only [← hE]; field_simp; try ring
  · rw [M.A, pe, re, c2]; simp only [← hE]; field_simp; try ring
  · rw [M.B, re]; simp only [← hE]; field_simp; try ring

lemma k_nonneg {P : Par} {T : Typ} {e0 e1 : ℕ} {l x Y : ℝ} {v : ℕ → ℝ} (h : Pt P l x Y)
    (M : Meaning P T e0 e1 l x Y v) (S : Signs P T l x Y) :
    0 ≤ val (atoms P e0 e1) v (vals P T e0 e1).k := by
  have hl := h.l_pos
  have z0 : 0 < 1 + l * Real.exp (-Y) := by have := mul_pos hl (Real.exp_pos (-Y)); linarith
  have x1 : x ≤ 1 := by
    refine h.x1.trans ?_
    rw [xmax_eq hl, div_le_one (by have := mul_pos hl (Real.exp_pos (-Y)); linarith)]
    have := mul_pos hl (Real.exp_pos (-Y)); linarith
  rw [M.k]
  have := M.eta.S_pos
  have := S.hm
  have : 0 ≤ 1 - x := by linarith
  positivity

theorem goal_of_int {P : Par} {T : Typ} {I : Iv} (hc : checkIv P T I = true) {l x Y : ℝ} (h : Pt P l x Y)
    (E0 : (I.e0:ℝ) / P.N ≤ Real.exp (-Y)) (E1 : Real.exp (-Y) ≤ (I.e1:ℝ) / P.N)
    (hroot : T.root = true → x = 0) (S : Signs P T l x Y) : Goal P T l x Y := by
  simp only [checkIv, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨logs, k1⟩, k2⟩, k3⟩, k4⟩ := hc
  simp only [ivLogs, Bool.and_eq_true, decide_eq_true_eq] at logs
  obtain ⟨⟨⟨⟨hN, he0, he⟩, L0⟩, L1⟩, Lm⟩ := logs
  have N0 : (0:ℝ) < P.N := by exact_mod_cast hN
  have a0 : (0:ℝ) < (I.e0:ℝ) / P.N := div_pos (by exact_mod_cast he0) N0
  have a1 : (0:ℝ) < (I.e1:ℝ) / P.N := div_pos (by exact_mod_cast (he0.trans he)) N0
  set v := pt P I.e0 I.e1 l x Y with vdef
  have hv : Eq0 P T I.e0 I.e1 l x Y v := pt_ok h hN he E0 E1
  have M := meaning (P := P) (T := T) h hv (by simp [vdef, pt]) (by simp [vdef, pt]) hroot
  refine finish h M S fun w hw => ?_
  have H0 := logHi_sound L0
  have H1 := logHi_sound L1
  push_cast at H0 H1
  set σ := v 1 with σdef
  have σ01 := hv.cube 1
  have ee : (((I.e1 - I.e0 : ℕ) : ℝ) / P.N) = (I.e1:ℝ) / P.N - (I.e0:ℝ) / P.N := by
    rw [Nat.cast_sub he.le]; ring
  have Eσ : Real.exp (-Y) = (1 - σ) * ((I.e0:ℝ) / P.N) + σ * ((I.e1:ℝ) / P.N) := by
    have := hv.E
    simp only [exE, Ex.eval_add, Ex.eval_mul, Ex.eval_q, Ex.eval_v1, Int.cast_natCast] at this
    rw [← σdef, ee] at this
    rw [← this]; ring
  have Yhi : Y ≤ (exYhi I).eval v := by
    have c := chord_le a0 a1 σ01.1 σ01.2 H0 H1
    rw [← Eσ, Real.log_exp, neg_neg] at c
    refine c.trans (le_of_eq ?_)
    simp [exYhi, ← σdef]
  have Ylo : (exYlo P I).eval v ≤ Y := by
    unfold exYlo
    cases hm : I.cm with
    | none =>
      have := Real.log_le_sub_one_of_pos (Real.exp_pos (-Y))
      rw [Real.log_exp] at this
      simp only [Ex.eval_sub, Ex.eval_q, hv.E]
      norm_num
      linarith
    | some c =>
      rw [hm] at Lm
      have Lm' := logLo_sound Lm
      push_cast at Lm'
      have m0 : (0:ℝ) < ((I.e0:ℝ) + I.e1) / (2 * P.N) := by
        have : (0:ℝ) < I.e0 := by exact_mod_cast he0
        have : (0:ℝ) ≤ I.e1 := Nat.cast_nonneg _
        positivity
      have t := tang_le (Real.exp_pos (-Y)) m0 Lm'
      rw [Real.log_exp, neg_neg] at t
      refine le_trans (le_of_eq ?_) t
      simp only [Ex.eval_add, Ex.eval_sub, Ex.eval_mul, Ex.eval_q, hv.E]
      have : (0:ℝ) < (I.e0:ℝ) + I.e1 := by
        have : (0:ℝ) < I.e0 := by exact_mod_cast he0
        have : (0:ℝ) ≤ I.e1 := Nat.cast_nonneg _
        positivity
      push_cast
      field_simp
  have pos := M.pos
  have P1 := okQ_sound pos k1 hv.cube
  have P2 := okQ_sound pos k2 hv.cube
  have P3 := okQ_sound pos k3 hv.cube
  have P4 := okQ_sound pos k4 hv.cube
  simp only [val_sub pos, val_add pos, val_mul, val_ex, M.rho] at P1 P2 P3 P4
  refine core_int (Ylo := (exYlo P I).eval v) (Yhi := (exYhi I).eval v) (by rw [M.ap]; exact S.ap)
    (mul_nonneg (mul_pos h.l_pos (Real.exp_pos _)).le (k_nonneg h M S)) h.Y0 hw Ylo Yhi P1 P2 ?_ ?_
  · rw [pow_two]; exact P3
  · rw [pow_two]; exact P4

theorem goal_of_tail {P : Par} {T : Typ} {I : Tl} (hc : checkTl P T I = true) {l x Y : ℝ} (h : Pt P l x Y)
    (E1 : Real.exp (-Y) ≤ (I.e1:ℝ) / P.N) (hroot : T.root = true → x = 0) (S : Signs P T l x Y) :
    Goal P T l x Y := by
  simp only [checkTl, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨logs, k1⟩, k2⟩, k3⟩, k4⟩ := hc
  simp only [tlLogs, Bool.and_eq_true, decide_eq_true_eq] at logs
  obtain ⟨⟨⟨hN, he, h4, hY1, hcEY⟩, L0⟩, L1⟩ := logs
  have N0 : (0:ℝ) < P.N := by exact_mod_cast hN
  set ε := (I.e1:ℝ) / P.N with εdef
  have a1 : 0 < ε := div_pos (by exact_mod_cast he) N0
  have E0 : ((0:ℕ):ℝ) / P.N ≤ Real.exp (-Y) := by
    rw [Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
  set v := pt P 0 I.e1 l x Y with vdef
  have hv : Eq0 P T 0 I.e1 l x Y v := pt_ok h hN he E0 E1
  have M := meaning (P := P) (T := T) h hv (by simp [vdef, pt]) (by simp [vdef, pt]) hroot
  refine finish h M S fun w hw => ?_
  have H0 := logLo_sound L0
  have H1 := logHi_sound L1
  push_cast at H0 H1
  rw [← εdef] at H0 H1
  have hc' : ε * ((I.h:ℝ) / 100000) ≤ (I.cEY:ℝ) / 100000 := by
    have := (Rat.cast_le (K := ℝ)).2 hcEY
    push_cast at this
    exact this
  have Y1' : (1:ℝ) ≤ (I.Y1:ℝ) / 100000 := by
    rw [le_div_iff₀ (by norm_num)]
    have : (100000:ℝ) ≤ I.Y1 := by exact_mod_cast hY1
    linarith
  have Yε : -Real.log ε ≤ Y := by
    have := Real.log_le_log (Real.exp_pos (-Y)) E1
    rw [Real.log_exp] at this; linarith
  have Yge : (I.Y1:ℝ) / 100000 ≤ Y := H0.trans Yε
  have EY : Real.exp (-Y) * Y ≤ (I.cEY:ℝ) / 100000 := by
    set E := Real.exp (-Y) with hE
    have E' : 0 < E := Real.exp_pos _
    have eY : Y = -Real.log E := by rw [hE, Real.log_exp, neg_neg]
    have k := Real.log_le_sub_one_of_pos (div_pos a1 E')
    rw [Real.log_div a1.ne' E'.ne'] at k
    have one : (1:ℝ) ≤ -Real.log ε := Y1'.trans H0
    have k' : E * Y ≤ E * (-Real.log ε) + (ε - E) := by
      have h1 : Y ≤ -Real.log ε + (ε / E - 1) := by rw [eY]; linarith
      have := mul_le_mul_of_nonneg_left h1 E'.le
      have e : E * (-Real.log ε + (ε / E - 1)) = E * (-Real.log ε) + (ε - E) := by field_simp; try ring
      linarith
    have k'' : E * (-Real.log ε) + (ε - E) ≤ ε * (-Real.log ε) := by
      nlinarith [mul_nonneg (sub_nonneg.2 E1) (sub_nonneg.2 one)]
    exact k'.trans (k''.trans ((mul_le_mul_of_nonneg_left H1 a1.le).trans hc'))
  have pos := M.pos
  have P1 := okQ_sound pos k1 hv.cube
  have P2 := okQ_sound pos k2 hv.cube
  have P3 := okQ_sound pos k3 hv.cube
  have P4 := okQ_sound pos k4 hv.cube
  have Y1v : val (atoms P 0 I.e1) v (qc I.Y1 100000) = (I.Y1:ℝ) / 100000 := by rw [val_qc]; norm_num
  have cv : val (atoms P 0 I.e1) v (qc I.cEY 100000) = (I.cEY:ℝ) / 100000 := by rw [val_qc]; norm_num
  simp only [val_sub pos, val_add pos, val_mul, val_ex, M.rho, Y1v, cv, hv.L] at P1 P2 P3 P4
  have k0 := k_nonneg h M S
  have kY : (val (atoms P 0 I.e1) v (vals P T 0 I.e1).Hp
        - l * val (atoms P 0 I.e1) v (vals P T 0 I.e1).k * ((I.cEY:ℝ) / 100000))
      ≤ val (atoms P 0 I.e1) v (vals P T 0 I.e1).Hp
        - l * Real.exp (-Y) * val (atoms P 0 I.e1) v (vals P T 0 I.e1).k * Y := by
    have := mul_le_mul_of_nonneg_left EY (mul_nonneg h.l_pos.le k0)
    nlinarith
  refine core_tail (Y1 := (I.Y1:ℝ) / 100000) (by rw [M.ap]; exact S.ap) (lt_of_lt_of_le one_pos Y1') Yge kY P1
    ?_ ?_ ?_
  · rw [add_comm]; exact P2
  · rw [pow_two]; exact P3
  · rw [pow_two, add_comm]; exact P4

/-! ## All `Y` -/

/-- The intervals follow one another up to `N`. -/
def chain (N : ℕ) : ℕ → List Iv → Bool
  | a, [] => decide (a = N)
  | a, I :: r => decide (I.e0 = a) && chain N I.e1 r

/-- The whole certificate of one condition. -/
def checkAll (P : Par) (T : Typ) (tl : Tl) (ivs : List Iv) : Bool :=
  checkTl P T tl && chain P.N tl.e1 ivs && ivs.all (fun I => checkIv P T I)

lemma cover (N : ℕ) (E : ℝ) (hE : E ≤ (N:ℝ) / N) : ∀ (ivs : List Iv) (a : ℕ), chain N a ivs = true →
    E ≤ (a:ℝ) / N ∨ ∃ I ∈ ivs, (I.e0:ℝ) / N ≤ E ∧ E ≤ (I.e1:ℝ) / N := by
  intro ivs
  induction ivs with
  | nil =>
    intro a h
    simp only [chain, decide_eq_true_eq] at h
    exact .inl (h ▸ hE)
  | cons I r ih =>
    intro a h
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, h1⟩ := h
    rcases le_total E ((a:ℝ) / N) with c | c
    · exact .inl c
    rcases ih I.e1 h1 with d | ⟨J, m, d⟩
    · exact .inr ⟨I, List.mem_cons_self, h0 ▸ c, d⟩
    · exact .inr ⟨J, List.mem_cons_of_mem _ m, d⟩

theorem goal_of_all {P : Par} {T : Typ} {tl : Tl} {ivs : List Iv} (hc : checkAll P T tl ivs = true)
    {l x Y : ℝ} (h : Pt P l x Y) (hroot : T.root = true → x = 0) (S : Signs P T l x Y) : Goal P T l x Y := by
  simp only [checkAll, Bool.and_eq_true] at hc
  obtain ⟨⟨ht, hch⟩, hall⟩ := hc
  have hN : 0 < P.N := by
    have := ht
    simp only [checkTl, tlLogs, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.1.1.1
  have N0 : (0:ℝ) < P.N := by exact_mod_cast hN
  have E1 : Real.exp (-Y) ≤ (P.N:ℝ) / P.N := by
    rw [div_self N0.ne']; exact Real.exp_le_one_iff.2 (by linarith [h.Y0])
  rcases cover P.N _ E1 ivs tl.e1 hch with c | ⟨I, m, c0, c1⟩
  · exact goal_of_tail ht h c hroot S
  · exact goal_of_int (List.all_eq_true.1 hall I m) h c0 c1 hroot S

end FPL.Disp.Joint

#print axioms FPL.Disp.Joint.goal_of_all
