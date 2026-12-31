import FPL.Disp.Mixed.JointInputs

open Finset
open scoped Classical
noncomputable section
namespace FPL.Disp.Mixed
open FPL FPL.Coins FPL.Disp.Mixed.Data FPL.Disp.Poly

/- Only the individual side signs, never the mismatch block. -/

variable {D : Data} {l cc ss B : ℝ}

structure Bare (D : Data) (l cc ss B : ℝ) : Prop where
  l_pos : 0 < l
  B_nonneg : 0 ≤ B
  K_pos : 0 < D.K
  hK : D.K = 1 + B + cc / l - ss * (1 - qq l)
  hB : ∀ b a : ℝ, qf D.B ![b, a] = 1 / (1 - qq l) * b ^ 2 - ss * (b * a) + cc / qq l * a ^ 2
  hH : ∀ y, D.H .NA y = D.H .NN y
  H_psd : ∀ k y, 0 ≤ y → y ≤ qq l → ∀ z, 0 ≤ qf (D.H k y) z
  c_nonneg : ∀ k y, 0 ≤ y → y ≤ qq l → 0 ≤ D.c k y
  θN_nonneg : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ D.θN y

lemma bare_v0 (h : Bare D l cc ss B) : (1 - qq l) * qf D.B (eL 2 true) ≤ D.K := by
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

theorem from_local {V : Type} [Fintype V] {D : Mixed.Data} {l cc ss B : ℝ} (h : Bare D l cc ss B)
    (hlocal : (prices D).OK l) (G : SimpleGraph V) (hG : G.IsAcyclic)
    (hn : 0 < Fintype.card V) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A + cc * omega G l A + ss * RR G l A ≤ B := by
  have hl := h.l_pos
  obtain ⟨-, hW, -⟩ := FPL.Coins.s3_pos G hn hl A hA
  have v := var_le (prices D) hl hlocal (1 / (1 - qq l)) (-ss) (cc / qq l)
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

structure Nine (P : Par) (d : Dat) : Prop where
  c1a : AllHolds P (y1a d)
  c1b : AllHolds P (y1b d)
  c1z : ZHolds P (y1z d)
  c20 : AllHolds P (y2 d 0 0 (cBN d))
  c24 : AllHolds P (y2 d 1 0 d.cb)
  a30 : AllHolds P (y3a d 0 0 d.n.c)
  a34 : AllHolds P (y3a d 1 0 d.cb)
  b30 : AllHolds P (y3b d 0 0 d.n.c)
  b34 : AllHolds P (y3b d 1 0 d.cb)

variable (P : Par)

structure Eleven (d : Dat) : Prop where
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

variable {P} {d : Dat}

lemma ok11_a (S : Eleven P d) (lohi : P.lo < P.hi) {l : ℝ} (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) : MsgOk d.a l :=
  ⟨fun _ t0 t1 => sign_of lohi S.g0a lo hi t0 t1, fun _ t0 t1 => form_of_sides lohi S.ha S.da lo hi t0 t1⟩
lemma ok11_b (S : Eleven P d) (lohi : P.lo < P.hi) {l : ℝ} (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) : MsgOk d.b l :=
  ⟨fun _ t0 t1 => sign_of lohi S.g0b lo hi t0 t1,
    fun _ t0 t1 => form_of_sides lohi (M := d.n) S.hn S.dn lo hi t0 t1⟩
lemma ok11_n (S : Eleven P d) (lohi : P.lo < P.hi) {l : ℝ} (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) : MsgOk d.n l :=
  ⟨fun _ t0 t1 => sign_of lohi S.g0n lo hi t0 t1, fun _ t0 t1 => form_of_sides lohi S.hn S.dn lo hi t0 t1⟩

lemma base11 (S : Eleven P d) (lohi : P.lo < P.hi) {l : ℝ} (hl : 0 < l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi)
    (hB : 0 ≤ Bf P l) :
    Bare (toD d (Bf P l) l) l (7 / 50) (-(1 / 4)) (Bf P l) := by
  have q0 : 0 < qq l := by unfold qq; positivity
  have q1 : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
  have τ : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ y / qq l ∧ y / qq l ≤ 1 := fun y y0 y1 =>
    ⟨div_nonneg y0 q0.le, (div_le_one q0).2 y1⟩
  have ok : ∀ k, MsgOk (msgOf d k) l := by
    intro k; cases k
    · exact ok11_a S lohi lo hi
    · exact ok11_b S lohi lo hi
    · exact ok11_n S lohi lo hi
  refine
    { l_pos := hl, B_nonneg := hB, K_pos := ?_, hK := ?_, hB := ?_, hH := fun _ => rfl, H_psd := ?_, c_nonneg := ?_, θN_nonneg := ?_ }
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

lemma nine_w1 (C : Nine P d) {l : ℝ} (hl : 0 < l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) :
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

lemma nine_w1z (C : Nine P d) {l : ℝ} (hl : 0 < l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) :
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


lemma nine_ord {l : ℝ} (hl : 0 < l) (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) (al mu : ℚ) (cv : Tb) (cvf : ℝ → ℝ)
    (hcv : ∀ y, cvf y = cv.ev l (y / qq l)) (h1 : AllHolds P (y2 d al mu cv)) :
    ∀ (Y x : ℝ) (w : Fin 2 → ℝ), 0 < Y → 0 ≤ x → x ≤ xmax l Y →
      (toD d (Bf P l) l).G .NN x (etaY l Y) (eL 2 false - w) ≤
        rhs2 (toD d (Bf P l) l) (fun y => d.m.ev l (y / qq l)) l al mu (cvf (pY l x Y)) x Y w := by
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
  exact holds_D (d := d) hl .NN (y2 d al mu cv) rfl w _ z.1 (by rw [z.2]; simp [y2, e2])
      (h1 l Y x _ _ lo hi Y0.le x0 x1 (by simp [y2]) hw)

/-- The only data-specific root input: no duplicate cell table. -/
def LiftRoot (d : Dat) (l : ℝ) : Prop :=
  ∀ (B al mu : ℝ) (m cv : ℝ → ℝ),
    (∀ (Y x : ℝ) (w : Fin 2 → ℝ), 0 < Y → 0 ≤ x → x ≤ xmax l Y →
        (toD d B l).G .NN x (etaY l Y) (eL 2 false - w) ≤
          rhs2 (toD d B l) m l al mu (cv (pY l x Y)) x Y w) →
    W2at (toD d B l) m l al mu cv

lemma lowLift (h0 : 121/100 ≤ l) (h1 : l ≤ 161/100) : LiftRoot Low.d l :=
  fun B a u m cv => ((nn_root_pos_and_w2at_iff B l a u m cv).1 h0 h1).2.mp

lemma highLift (h0 : 161/100 ≤ l) (h1 : l ≤ 251/100) : LiftRoot Window.d l :=
  fun B a u m cv => ((nn_root_pos_and_w2at_iff B l a u m cv).2 h0 h1).2.mp

lemma mixedB_pos (hl : 0 < l) (z : Fin 2 → ℝ) : 0 ≤ qf (toD d B l).B z := by
  rw [qfB]
  have ha : (7/50:ℝ) ≤ 7/50 * (1+l) / l := by
    rw [le_div_iff₀ hl]; linarith
  unfold q2
  nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 0), sq_nonneg (z 1),
    mul_nonneg hl.le (sq_nonneg (z 0)), mul_le_mul_of_nonneg_right ha (sq_nonneg (z 1))]

/-- Local application with nine case families, eleven side signs and root recovery. -/
theorem mixed_of_nine {V : Type} [Fintype V] (S : Eleven P d) (C : Nine P d) (lohi : P.lo < P.hi)
    (hB : ∀ l : ℝ, (P.lo:ℝ) ≤ l → l ≤ P.hi → 0 ≤ Bf P l)
    (lo0 : (0:ℝ) < P.lo) (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) {l : ℝ}
    (lo : (P.lo:ℝ) ≤ l) (hi : l ≤ P.hi) (A : Finset V) (hA : Heaviest G l A) (lift : LiftRoot d l) :
    theta G l A + 7 / 50 * omega G l A - 1 / 4 * RR G l A ≤ Bf P l := by
  have hl : 0 < l := lt_of_lt_of_le lo0 lo
  have ba := base11 S lohi hl lo hi (hB l lo hi)
  let D := toD d (Bf P l) l
  let m := fun y => d.m.ev l (y / qq l)
  have h20 : W2at D m l 0 0 (fun y => D.c .NA y + D.c .NN y) := by
    apply lift
    simpa [D, m] using nine_ord hl lo hi 0 0 (cBN d) (fun y => D.c .NA y + D.c .NN y)
      (fun y => by simp [D, cBN, ev_lin, toD, msgOf, Dat.b]) C.c20
  have h24 : W2at D m l 1 0 (D.c .NA) := by
    apply lift
    simpa [D, m] using nine_ord hl lo hi 1 0 d.cb (D.c .NA) (fun _ => rfl) C.c24
  have h30 : W3at D m l 0 0 (D.c .NN) := by
    simpa [D, m] using w3_of hl lo hi 0 0 d.n.c (D.c .NN) (fun _ => rfl) C.a30 C.b30
  have h34 : W3at D m l 1 0 (D.c .NA) := by
    simpa [D, m] using w3_of hl lo hi 1 0 d.cb (D.c .NA) (fun _ => rfl) C.a34 C.b34
  have ho := prices_ok_of_endpoints D l m hl (bare_v0 ba) (mixedB_pos hl)
    ba.θN_nonneg ba.c_nonneg ba.H_psd (fun y _ _ w => le_of_eq rfl)
    (nine_w1 C hl lo hi) (nine_w1z C hl lo hi) h20 h24 h30 h34
  have hh := from_local ba ho G hG hn A hA
  linarith

end FPL.Disp.Mixed
end
#print axioms FPL.Disp.Mixed.mixed_of_nine


namespace FPL.Disp.Mixed

def PrintedHBounds (msg : Msg) (l : ℝ) (tau : ℝ) : Prop :=
  (1 : ℝ) / 1000 ≤ msg.h11.ev l tau ∧
  (1 : ℝ) / 1000000 ≤
    msg.h11.ev l tau * msg.h22.ev l tau - (msg.h12.ev l tau) ^ 2

def PrintedSideSigns (d : Dat) (l : ℝ) (tau : ℝ) : Prop :=
  (1 : ℝ) / 100000 < d.a.g0.ev l tau ∧
  (1 : ℝ) / 100000 < d.g0b.ev l tau ∧
  (1 : ℝ) / 100000 < d.n.g0.ev l tau ∧
  (1 : ℝ) / 100000 < d.a.c.ev l tau ∧
  (1 : ℝ) / 100000 < d.cb.ev l tau ∧
  (1 : ℝ) / 100000 < d.n.c.ev l tau ∧
  (1 : ℝ) / 100000 < d.thN.ev l tau ∧
  PrintedHBounds d.a l tau ∧
  PrintedHBounds d.n l tau

namespace SideProof
noncomputable section

-- The same real cubic is used for individual prices and for fixed directions.
private def poly (a b c d t : ℝ) : ℝ := a + b*t + c*t^2 + d*t^3
private def delta (a b f u : ℝ) : ℝ := a + b - (1-u)^2*f
private def leftC (a b f u v : ℝ) : ℝ := delta a b f u + 2*v*a
private def rightC (a b d f u v : ℝ) : ℝ := leftC a b f u v + u^2*f - d - v^2*a

private lemma decompose (a b c d t u v : ℝ) :
    poly a b c d t =
      (1-t)*(1-v*t)^2*a + t*(1-u*(1-t))^2*(a+b+c+d) +
      t*(1-t)^2*leftC a b (a+b+c+d) u v +
      t^2*(1-t)*rightC a b d (a+b+c+d) u v := by
  unfold poly rightC leftC delta
  ring

private lemma firstThree {a f t u v z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hz : 0 ≤ z) :
    0 ≤ (1-t)*(1-v*t)^2*a + t*(1-u*(1-t))^2*f + t*(1-t)^2*z :=
  add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg _)) ha)
    (mul_nonneg (mul_nonneg ht (sq_nonneg _)) hf))
    (mul_nonneg (mul_nonneg ht (sq_nonneg _)) hz)

private lemma cubicNonneg {a b c d t : ℝ} (u v : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ a) (hf : 0 ≤ a+b+c+d)
    (hl : 0 ≤ leftC a b (a+b+c+d) u v)
    (hr : 0 ≤ rightC a b d (a+b+c+d) u v) :
    0 ≤ poly a b c d t := by
  rw [decompose a b c d t u v]
  exact add_nonneg (firstThree ht ht' ha hf hl)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht')) hr)

private lemma cubicPos {a b c d t : ℝ} (u v : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 < a) (hf : 0 < a+b+c+d)
    (hl : 0 ≤ leftC a b (a+b+c+d) u v)
    (hr : 0 < rightC a b d (a+b+c+d) u v) :
    0 < poly a b c d t := by
  rcases ht.eq_or_lt with h | h
  · simpa [poly, ← h] using ha
  rcases ht'.eq_or_lt with h' | h'
  · simpa [poly, h'] using hf
  rw [decompose a b c d t u v]
  exact add_pos_of_nonneg_of_pos (firstThree ht ht' ha.le hf.le hl)
    (mul_pos (mul_pos (sq_pos_of_pos h) (sub_pos.mpr h')) hr)

-- For cb, cn and thN the choice v = -D/(2a) sets the left residual to zero.
private def tuned (a b f u : ℝ) : ℝ := -delta a b f u / (2*a)

private lemma tunedPos {a b c d t : ℝ} (u : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 < a) (hf : 0 < a+b+c+d)
    (hr : 0 < rightC a b d (a+b+c+d) u (tuned a b (a+b+c+d) u)) :
    0 < poly a b c d t := by
  refine cubicPos u (tuned a b (a+b+c+d) u) ht ht' ha hf ?_ hr
  apply le_of_eq
  unfold leftC tuned
  field_simp
  ring

private lemma scalarScale {T : Tb} {l t : ℝ} (s : ℝ) (hs : 0 < s)
    (hp : 0 < poly (s * (Lp.ev T.c0 l - 1/100000)) (s * Lp.ev T.c1 l)
      (s * Lp.ev T.c2 l) (s * Lp.ev T.c3 l) t) :
    1/100000 < T.ev l t := by
  apply sub_pos.mp
  apply (mul_pos_iff_of_pos_left hs).mp
  convert hp using 1
  unfold Tb.ev poly
  ring

-- Triples are ordered (11,12,22). Only the two diagonal entries are shifted.
private def form (p h k x y : ℝ) : ℝ := p*x^2 + 2*h*x*y + k*y^2

private def shifted (m : Msg) (l t : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ form (m.h11.ev l t - 1/1000) (m.h12.ev l t) (m.h22.ev l t - 1/1000) x y

private def good (p h k : ℝ) : Prop := 0 < p ∧ 0 < p*k - h^2

private lemma goodForm {p h k : ℝ} (hg : good p h k) (x y : ℝ) :
    0 ≤ form p h k x y := by
  apply (mul_nonneg_iff_of_pos_left hg.1).mp
  calc
    0 ≤ (p*x+h*y)^2 + (p*k-h^2)*y^2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hg.2.le (sq_nonneg _))
    _ = p * form p h k x y := by unfold form; ring

-- At u = 3/2, v = 1 the four tests below are for A, F, 4L and R.
private lemma matrixTest {p₀ h₀ k₀ p₁ h₁ k₁ p₂ h₂ k₂ p₃ h₃ k₃ t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : good p₀ h₀ k₀)
    (hf : good (p₀+p₁+p₂+p₃) (h₀+h₁+h₂+h₃) (k₀+k₁+k₂+k₃))
    (hl : good (12*p₀+4*p₁-(p₀+p₁+p₂+p₃)) (12*h₀+4*h₁-(h₀+h₁+h₂+h₃))
      (12*k₀+4*k₁-(k₀+k₁+k₂+k₃)))
    (hr : good (2*p₀+p₁+2*(p₀+p₁+p₂+p₃)-p₃) (2*h₀+h₁+2*(h₀+h₁+h₂+h₃)-h₃)
      (2*k₀+k₁+2*(k₀+k₁+k₂+k₃)-k₃)) :
    ∀ x y : ℝ, 0 ≤ poly (form p₀ h₀ k₀ x y) (form p₁ h₁ k₁ x y)
      (form p₂ h₂ k₂ x y) (form p₃ h₃ k₃ x y) t := by
  intro x y
  apply cubicNonneg (3/2) 1 ht ht'
  · exact goodForm ha x y
  · convert goodForm hf x y using 1
    unfold form
    ring
  · apply (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 4)).mp
    convert goodForm hl x y using 1
    unfold leftC delta form
    ring
  · convert goodForm hr x y using 1
    unfold rightC leftC delta form
    ring

private lemma matrixScale {m : Msg} {l t : ℝ} (s : ℝ) (hs : 0 < s)
    (hp : ∀ x y : ℝ, 0 ≤ poly
      (form (s * (Lp.ev m.h11.c0 l - 1/1000)) (s * Lp.ev m.h12.c0 l)
        (s * (Lp.ev m.h22.c0 l - 1/1000)) x y)
      (form (s * Lp.ev m.h11.c1 l) (s * Lp.ev m.h12.c1 l) (s * Lp.ev m.h22.c1 l) x y)
      (form (s * Lp.ev m.h11.c2 l) (s * Lp.ev m.h12.c2 l) (s * Lp.ev m.h22.c2 l) x y)
      (form (s * Lp.ev m.h11.c3 l) (s * Lp.ev m.h12.c3 l) (s * Lp.ev m.h22.c3 l) x y) t) :
    shifted m l t := by
  intro x y
  apply (mul_nonneg_iff_of_pos_left hs).mp
  convert hp x y using 1
  unfold form Tb.ev poly
  ring

-- Recover the shifted determinant, including the possible zero pivot.
private lemma detShift {p h k : ℝ} (hq : ∀ x y, 0 ≤ form p h k x y) :
    0 ≤ p ∧ 0 ≤ k ∧ 0 ≤ p*k - h^2 := by
  have hp : 0 ≤ p := by simpa [form] using hq 1 0
  have hk : 0 ≤ k := by simpa [form] using hq 0 1
  refine ⟨hp, hk, ?_⟩
  rcases hp.eq_or_lt with h0 | hpos
  · subst p
    have hh : h = 0 := by
      by_contra hn
      have he : form 0 h k (-(k+1)/(2*h)) 1 = -1 := by
        unfold form
        field_simp
        ring
      have hb := hq (-(k+1)/(2*h)) 1
      rw [he] at hb
      norm_num at hb
    simp [hh]
  · apply (mul_nonneg_iff_of_pos_left hpos).mp
    convert hq (-h) p using 1
    unfold form
    ring

private lemma recover {m : Msg} {l t : ℝ} (hq : shifted m l t) : PrintedHBounds m l t := by
  obtain ⟨hp, hk, hd⟩ := detShift hq
  refine ⟨sub_nonneg.mp hp, ?_⟩
  calc
    (1 : ℝ)/1000000 ≤
        ((m.h11.ev l t - 1/1000) * (m.h22.ev l t - 1/1000) - (m.h12.ev l t)^2) +
        ((m.h11.ev l t - 1/1000) + (m.h22.ev l t - 1/1000))/1000 + 1/1000000 :=
      le_add_of_nonneg_left (add_nonneg hd (div_nonneg (add_nonneg hp hk) (by norm_num)))
    _ = _ := by ring

-- Low coefficients do not depend on activity.
private lemma lowG0a (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Low.d.a.g0.ev l t := by
  apply scalarScale 100000 (by norm_num)
  norm_num [Low.d, Low.mA, Lp.ev]
  apply cubicPos 1 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma lowG0b (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Low.d.g0b.ev l t := by
  apply scalarScale 100000 (by norm_num)
  norm_num [Low.d, Low.g0b, Lp.ev]
  apply cubicPos 1 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma lowG0n (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Low.d.n.g0.ev l t := by
  apply scalarScale 100000 (by norm_num)
  norm_num [Low.d, Low.mN, Lp.ev]
  apply cubicPos 1 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma lowCa (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Low.d.a.c.ev l t := by
  apply scalarScale 100000 (by norm_num)
  norm_num [Low.d, Low.mA, Lp.ev]
  apply cubicPos (7/5) 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma lowCb (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Low.d.cb.ev l t := by
  apply scalarScale 100000 (by norm_num)
  norm_num [Low.d, Low.cb, Lp.ev]
  apply tunedPos (4/3) ht ht' <;> norm_num [rightC, leftC, tuned, delta]

private lemma lowCn (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Low.d.n.c.ev l t := by
  apply scalarScale 100000 (by norm_num)
  norm_num [Low.d, Low.mN, Lp.ev]
  apply tunedPos (4/3) ht ht' <;> norm_num [rightC, leftC, tuned, delta]

private lemma lowThN (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Low.d.thN.ev l t := by
  apply scalarScale 100000 (by norm_num)
  norm_num [Low.d, Low.thN, Lp.ev]
  apply tunedPos 1 ht ht' <;> norm_num [rightC, leftC, tuned, delta]

private lemma lowHA (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    shifted Low.d.a l t := by
  apply matrixScale 100000 (by norm_num)
  norm_num [Low.d, Low.mA, Lp.ev]
  apply matrixTest ht ht' <;> norm_num [good]

private lemma lowHN (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    shifted Low.d.n l t := by
  apply matrixScale 100000 (by norm_num)
  norm_num [Low.d, Low.mN, Lp.ev]
  apply matrixTest ht ht' <;> norm_num [good]

-- Window at its left endpoint.
private lemma leftG0a (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.a.g0.ev (161/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mA, Lp.ev]
  apply cubicPos 1 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma leftG0b (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.g0b.ev (161/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.g0b, Lp.ev]
  apply cubicPos 1 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma leftG0n (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.n.g0.ev (161/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mN, Lp.ev]
  apply cubicPos 1 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma leftCa (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.a.c.ev (161/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mA, Lp.ev]
  apply cubicPos (7/5) 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma leftCb (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.cb.ev (161/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.cb, Lp.ev]
  apply tunedPos (4/3) ht ht' <;> norm_num [rightC, leftC, tuned, delta]

private lemma leftCn (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.n.c.ev (161/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mN, Lp.ev]
  apply tunedPos (4/3) ht ht' <;> norm_num [rightC, leftC, tuned, delta]

private lemma leftThN (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.thN.ev (161/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.thN, Lp.ev]
  apply tunedPos 1 ht ht' <;> norm_num [rightC, leftC, tuned, delta]

private lemma leftHA (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    shifted Window.d.a (161/100) t := by
  apply matrixScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mA, Lp.ev]
  apply matrixTest ht ht' <;> norm_num [good]

private lemma leftHN (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    shifted Window.d.n (161/100) t := by
  apply matrixScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mN, Lp.ev]
  apply matrixTest ht ht' <;> norm_num [good]

-- Window at its right endpoint.
private lemma rightG0a (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.a.g0.ev (251/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mA, Lp.ev]
  apply cubicPos 1 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma rightG0b (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.g0b.ev (251/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.g0b, Lp.ev]
  apply cubicPos 1 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma rightG0n (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.n.g0.ev (251/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mN, Lp.ev]
  apply cubicPos 1 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma rightCa (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.a.c.ev (251/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mA, Lp.ev]
  apply cubicPos (7/5) 0 ht ht' <;> norm_num [rightC, leftC, delta]

private lemma rightCb (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.cb.ev (251/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.cb, Lp.ev]
  apply tunedPos (4/3) ht ht' <;> norm_num [rightC, leftC, tuned, delta]

private lemma rightCn (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.n.c.ev (251/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mN, Lp.ev]
  apply tunedPos (4/3) ht ht' <;> norm_num [rightC, leftC, tuned, delta]

private lemma rightThN (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/100000 < Window.d.thN.ev (251/100) t := by
  apply scalarScale 10000000 (by norm_num)
  norm_num [Window.d, Window.thN, Lp.ev]
  apply tunedPos 1 ht ht' <;> norm_num [rightC, leftC, tuned, delta]

private lemma rightHA (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    shifted Window.d.a (251/100) t := by
  apply matrixScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mA, Lp.ev]
  apply matrixTest ht ht' <;> norm_num [good]

private lemma rightHN (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    shifted Window.d.n (251/100) t := by
  apply matrixScale 10000000 (by norm_num)
  norm_num [Window.d, Window.mN, Lp.ev]
  apply matrixTest ht ht' <;> norm_num [good]

-- The two list shapes in Window suffice for interpolation of each coefficient.
private def weight (l : ℝ) : ℝ := (100*l-161)/90
private def mix (l a b : ℝ) : ℝ := (1-weight l)*a + weight l*b

private def short (T : Tb) : Prop :=
  T.c0.drop 2 = [] ∧ T.c1.drop 2 = [] ∧ T.c2.drop 2 = [] ∧ T.c3.drop 2 = []

private lemma lpMix {p : Lp} (hp : p.drop 2 = []) (l : ℝ) :
    Lp.ev p l = mix l (Lp.ev p (161/100)) (Lp.ev p (251/100)) := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, q⟩⟩⟩
  · simp [Lp.ev, mix]
  · simp only [Lp.ev, mix]
    ring
  · simp only [Lp.ev, mix, weight]
    ring
  · simp at hp

private lemma tbMix {T : Tb} (hs : short T) (l t : ℝ) :
    T.ev l t = mix l (T.ev (161/100) t) (T.ev (251/100) t) := by
  unfold Tb.ev
  rw [lpMix hs.1 l, lpMix hs.2.1 l, lpMix hs.2.2.1 l, lpMix hs.2.2.2 l]
  unfold mix
  ring

private lemma scalarBetween {l t : ℝ} {T : Tb} (hw : 0 ≤ weight l ∧ weight l ≤ 1)
    (ha : 1/100000 < T.ev (161/100) t) (hb : 1/100000 < T.ev (251/100) t)
    (hs : short T) : 1/100000 < T.ev l t := by
  rw [tbMix hs l t]
  rcases hw.1.eq_or_lt with h | h
  · simpa [mix, ← h] using ha
  · apply sub_pos.mp
    have hp := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hw.2) (sub_pos.mpr ha).le) (mul_pos h (sub_pos.mpr hb))
    convert hp using 1
    unfold mix
    ring

-- Hold both coordinates fixed throughout interpolation of the shifted form.
private lemma matrixBetween {l t : ℝ} {m : Msg} (hw : 0 ≤ weight l ∧ weight l ≤ 1)
    (ha : shifted m (161/100) t) (hb : shifted m (251/100) t)
    (hs₁ : short m.h11) (hs₂ : short m.h12) (hs₃ : short m.h22) : shifted m l t := by
  intro x y
  rw [tbMix hs₁ l t, tbMix hs₂ l t, tbMix hs₃ l t]
  have hp := add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (ha x y)) (mul_nonneg hw.1 (hb x y))
  convert hp using 1
  unfold form mix
  ring

private lemma lowSigns (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : PrintedSideSigns Low.d l t :=
  ⟨lowG0a l t ht ht', lowG0b l t ht ht', lowG0n l t ht ht',
    lowCa l t ht ht', lowCb l t ht ht', lowCn l t ht ht', lowThN l t ht ht',
    recover (lowHA l t ht ht'), recover (lowHN l t ht ht')⟩

private lemma windowSigns (l t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : 161/100 ≤ l) (hr : l ≤ 251/100) : PrintedSideSigns Window.d l t := by
  have hw : 0 ≤ weight l ∧ weight l ≤ 1 := by
    unfold weight
    constructor <;> linarith only [hl, hr]
  exact ⟨
    scalarBetween hw (leftG0a t ht ht') (rightG0a t ht ht') ⟨rfl, rfl, rfl, rfl⟩,
    scalarBetween hw (leftG0b t ht ht') (rightG0b t ht ht') ⟨rfl, rfl, rfl, rfl⟩,
    scalarBetween hw (leftG0n t ht ht') (rightG0n t ht ht') ⟨rfl, rfl, rfl, rfl⟩,
    scalarBetween hw (leftCa t ht ht') (rightCa t ht ht') ⟨rfl, rfl, rfl, rfl⟩,
    scalarBetween hw (leftCb t ht ht') (rightCb t ht ht') ⟨rfl, rfl, rfl, rfl⟩,
    scalarBetween hw (leftCn t ht ht') (rightCn t ht ht') ⟨rfl, rfl, rfl, rfl⟩,
    scalarBetween hw (leftThN t ht ht') (rightThN t ht ht') ⟨rfl, rfl, rfl, rfl⟩,
    recover (matrixBetween hw (leftHA t ht ht') (rightHA t ht ht')
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩),
    recover (matrixBetween hw (leftHN t ht ht') (rightHN t ht ht')
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)⟩

end
end SideProof

theorem printed_side_signs (l : ℝ) (tau : ℝ) (ht0 : 0 ≤ tau) (ht1 : tau ≤ 1) : (121 / 100 ≤ l → l ≤ 161 / 100 → PrintedSideSigns Low.d l tau) ∧ (161 / 100 ≤ l → l ≤ 251 / 100 → PrintedSideSigns Window.d l tau) := by
  exact ⟨fun _ _ => SideProof.lowSigns l tau ht0 ht1, SideProof.windowSigns l tau ht0 ht1⟩

end FPL.Disp.Mixed

#print axioms FPL.Disp.Mixed.printed_side_signs

namespace FPL.Disp.Mixed
open FPL FPL.Disp.Poly

/-- The side certificate talks about values, not success of a particular Boolean checker. -/
theorem eleven_of_printed (P : Par) (d : Dat)
    (signs : ∀ σ τ : ℝ, 0 ≤ σ → σ ≤ 1 → 0 ≤ τ → τ ≤ 1 →
      PrintedSideSigns d (lamAt P σ) τ) : Eleven P d := by
  have scalar (T : Tb)
      (h : ∀ l t, PrintedSideSigns d l t → 1/100000 < T.ev l t) :
      Pos1 (po P T) := by
    intro σ τ hσ hσ' hτ hτ'
    rw [eval_po]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1/100000)
      (h _ _ (signs σ τ hσ hσ' hτ hτ')).le
  have matrix (M : Msg)
      (h : ∀ l t, PrintedSideSigns d l t → PrintedHBounds M l t) :
      Pos1 (sH P M) ∧ Pos1 (sDet P M) := by
    have he (σ τ : ℝ) : eps.eval (cube σ 0 τ) = 1 / 1000000 := by simp [eps]
    constructor
    · intro σ τ hσ hσ' hτ hτ'
      rw [sH, Ex.eval_sub, eval_po, he]
      exact sub_nonneg.mpr (le_trans (by norm_num : (1:ℝ)/1000000 ≤ 1/1000)
        (h _ _ (signs σ τ hσ hσ' hτ hτ')).1)
    · intro σ τ hσ hσ' hτ hτ'
      simp only [sDet, Ex.eval_sub, Ex.eval_mul, eval_po, he]
      apply sub_nonneg.mpr
      simpa only [sq] using (h _ _ (signs σ τ hσ hσ' hτ hτ')).2
  have a := matrix d.a (fun _ _ p => p.2.2.2.2.2.2.2.1)
  have n := matrix d.n (fun _ _ p => p.2.2.2.2.2.2.2.2)
  exact ⟨a.1, a.2, n.1, n.2,
    scalar d.a.c (fun _ _ p => p.2.2.2.1),
    scalar d.cb (fun _ _ p => p.2.2.2.2.1),
    scalar d.n.c (fun _ _ p => p.2.2.2.2.2.1),
    scalar d.thN (fun _ _ p => p.2.2.2.2.2.2.1),
    scalar d.a.g0 (fun _ _ p => p.1),
    scalar d.g0b (fun _ _ p => p.2.1),
    scalar d.n.g0 (fun _ _ p => p.2.2.1)⟩

end FPL.Disp.Mixed

#print axioms FPL.Disp.Mixed.eleven_of_printed
