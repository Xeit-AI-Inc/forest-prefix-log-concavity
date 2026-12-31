import FPL.Disp.Cert.MixedLow.C_000
import FPL.Disp.Cert.MixedLow.C_001
import FPL.Disp.Cert.MixedLow.C_002
import FPL.Disp.Cert.MixedLow.C_003
import FPL.Disp.Cert.MixedLow.C_004
import FPL.Disp.Cert.MixedLow.C_005
import FPL.Disp.Cert.MixedLow.C_006
import FPL.Disp.Cert.MixedLow.C_007
import FPL.Disp.Cert.MixedLow.C_008
import FPL.Disp.Cert.MixedLow.C_009
import FPL.Disp.Cert.MixedLow.C_010

/-!
# 5.6(b): the mixed bound on [1.21, 1.61]

For every forest, every heaviest independent set and every activity `l` in `[1.21, 1.61]`:
`θ + (7/50) ω - R/4 ≤ Bt(l) - 1/(4 (1 + l))`, where `Bt` is one quadratic polynomial.  The data of the certificate do
not depend on `l` (cubics in `y/q`).

S is claimed, not established.
-/

open Finset
open scoped Classical
namespace FPL.Disp.Mixed.Low
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem sw_ha : (sH Pg d.a).wf = true := by decide +kernel
theorem sk_ha : check .leaf (sH Pg d.a) = true := by decide +kernel
theorem sw_da : (sDet Pg d.a).wf = true := by decide +kernel
theorem sk_da : check .leaf (sDet Pg d.a) = true := by decide +kernel
theorem sw_hn : (sH Pg d.n).wf = true := by decide +kernel
theorem sk_hn : check .leaf (sH Pg d.n) = true := by decide +kernel
theorem sw_dn : (sDet Pg d.n).wf = true := by decide +kernel
theorem sk_dn : check .leaf (sDet Pg d.n) = true := by decide +kernel
theorem sw_ca : (po Pg d.a.c).wf = true := by decide +kernel
theorem sk_ca : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (po Pg d.a.c) = true := by decide +kernel
theorem sw_cb : (po Pg d.cb).wf = true := by decide +kernel
theorem sk_cb : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) .leaf) .leaf) (po Pg d.cb) = true := by decide +kernel
theorem sw_cn : (po Pg d.n.c).wf = true := by decide +kernel
theorem sk_cn : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (po Pg d.n.c) = true := by decide +kernel
theorem sw_thN : (po Pg d.thN).wf = true := by decide +kernel
theorem sk_thN : check .leaf (po Pg d.thN) = true := by decide +kernel
theorem sw_g0a : (po Pg d.a.g0).wf = true := by decide +kernel
theorem sk_g0a : check .leaf (po Pg d.a.g0) = true := by decide +kernel
theorem sw_g0b : (po Pg d.g0b).wf = true := by decide +kernel
theorem sk_g0b : check .leaf (po Pg d.g0b) = true := by decide +kernel
theorem sw_g0n : (po Pg d.n.g0).wf = true := by decide +kernel
theorem sk_g0n : check .leaf (po Pg d.n.g0) = true := by decide +kernel
theorem sw_m : (sM d Pg).wf = true := by decide +kernel
theorem sk_m : check (.cut 2 .leaf .leaf) (sM d Pg) = true := by decide +kernel
theorem sides : Sides Pg d :=
  ⟨pos1_of _ _ sw_ha sk_ha, pos1_of _ _ sw_da sk_da, pos1_of _ _ sw_hn sk_hn, pos1_of _ _ sw_dn sk_dn, pos1_of _ _ sw_ca sk_ca, pos1_of _ _ sw_cb sk_cb, pos1_of _ _ sw_cn sk_cn, pos1_of _ _ sw_thN sk_thN, pos1_of _ _ sw_g0a sk_g0a, pos1_of _ _ sw_g0b sk_g0b, pos1_of _ _ sw_g0n sk_g0n, pos1_of _ _ sw_m sk_m⟩
theorem lohi : Pg.lo < Pg.hi := by decide +kernel
theorem all_c1a (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c1a.msg l) : AllHolds Pg T_c1a := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · exact bx_c1a_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_c1a_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_c1a_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_c1a_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((3/64) : ℚ) : ℝ) with c6 | c6
        · exact bx_c1a_4 M glo ghi Y0 c2 c6 x0 x1 hr hw
        · exact bx_c1a_5 M glo ghi Y0 c6 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c7 | c7
      · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c8 | c8
        · exact bx_c1a_6 M glo ghi Y0 c1 c8 x0 x1 hr hw
        · exact bx_c1a_7 M glo ghi Y0 c8 c7 x0 x1 hr hw
      · exact bx_c1a_8 M glo ghi Y0 c7 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c9 | c9
    · exact bx_c1a_9 M glo ghi Y0 d0 c9 x0 x1 hr hw
    · exact bx_c1a_10 M glo ghi Y0 c9 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with c10 | c10
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c11 | c11
      · exact bx_c1a_11 M glo ghi Y0 d1 c11 x0 x1 hr hw
      · exact bx_c1a_12 M glo ghi Y0 c11 c10 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c12 | c12
      · exact bx_c1a_13 M glo ghi Y0 c10 c12 x0 x1 hr hw
      · exact bx_c1a_14 M glo ghi Y0 c12 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with c13 | c13
    · rcases le_total l (((141/100) : ℚ) : ℝ) with c14 | c14
      · exact bx_c1a_15 M glo c14 Y0 d2 c13 x0 x1 hr hw
      · exact bx_c1a_16 M c14 ghi Y0 d2 c13 x0 x1 hr hw
    · exact bx_c1a_17 M glo ghi Y0 c13 d3 x0 x1 hr hw
  exact bx_c1a_18 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_c1b (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c1b.msg l) : AllHolds Pg T_c1b := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · exact bx_c1b_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_c1b_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_c1b_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_c1b_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((3/64) : ℚ) : ℝ) with c6 | c6
        · exact bx_c1b_4 M glo ghi Y0 c2 c6 x0 x1 hr hw
        · exact bx_c1b_5 M glo ghi Y0 c6 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c7 | c7
      · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c8 | c8
        · exact bx_c1b_6 M glo ghi Y0 c1 c8 x0 x1 hr hw
        · exact bx_c1b_7 M glo ghi Y0 c8 c7 x0 x1 hr hw
      · exact bx_c1b_8 M glo ghi Y0 c7 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c9 | c9
    · exact bx_c1b_9 M glo ghi Y0 d0 c9 x0 x1 hr hw
    · exact bx_c1b_10 M glo ghi Y0 c9 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with c10 | c10
    · exact bx_c1b_11 M glo ghi Y0 d1 c10 x0 x1 hr hw
    · exact bx_c1b_12 M glo ghi Y0 c10 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with c11 | c11
    · exact bx_c1b_13 M glo ghi Y0 d2 c11 x0 x1 hr hw
    · exact bx_c1b_14 M glo ghi Y0 c11 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with c12 | c12
  · exact bx_c1b_15 M glo ghi Y0 d3 c12 x0 x1 hr hw
  · exact bx_c1b_16 M glo ghi Y0 c12 h1 x0 x1 hr hw
theorem all_c1z (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c1z.msg l) : ZHolds Pg T_c1z := by
  intro l x lo hi x0 x1 hr
  replace M := M l lo hi
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  exact bx_c1z_0 M glo ghi x0 x1 hr
theorem all_c20 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c20.msg l) : AllHolds Pg T_c20 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c6 | c6
              · exact bx_c20_0 M glo ghi Y0 c6 x0 x1 hr hw
              · exact bx_c20_1 M glo ghi Y0 c6 c5 x0 x1 hr hw
            · exact bx_c20_2 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_c20_3 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_c20_4 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_c20_5 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_c20_6 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c7 | c7
    · exact bx_c20_7 M glo ghi Y0 d0 c7 x0 x1 hr hw
    · exact bx_c20_8 M glo ghi Y0 c7 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with c8 | c8
    · exact bx_c20_9 M glo ghi Y0 d1 c8 x0 x1 hr hw
    · exact bx_c20_10 M glo ghi Y0 c8 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_c20_11 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_c20_12 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_r20 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_r20.msg l) : AllHolds Pg T_r20 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · exact bx_r20_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_r20_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_r20_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_r20_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_r20_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_r20_5 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · exact bx_r20_6 M glo ghi Y0 d0 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · exact bx_r20_7 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_r20_8 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_r20_9 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_a30 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_a30.msg l) : AllHolds Pg T_a30 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c6 | c6
              · exact bx_a30_0 M glo ghi Y0 c6 x0 x1 hr hw
              · exact bx_a30_1 M glo ghi Y0 c6 c5 x0 x1 hr hw
            · exact bx_a30_2 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_a30_3 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_a30_4 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_a30_5 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c7 | c7
      · exact bx_a30_6 M glo ghi Y0 c1 c7 x0 x1 hr hw
      · exact bx_a30_7 M glo ghi Y0 c7 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c8 | c8
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c9 | c9
      · exact bx_a30_8 M glo ghi Y0 d0 c9 x0 x1 hr hw
      · exact bx_a30_9 M glo ghi Y0 c9 c8 x0 x1 hr hw
    · exact bx_a30_10 M glo ghi Y0 c8 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · exact bx_a30_11 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with c10 | c10
    · exact bx_a30_12 M glo ghi Y0 d2 c10 x0 x1 hr hw
    · exact bx_a30_13 M glo ghi Y0 c10 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with c11 | c11
  · exact bx_a30_14 M glo ghi Y0 d3 c11 x0 x1 hr hw
  · exact bx_a30_15 M glo ghi Y0 c11 h1 x0 x1 hr hw
theorem all_b30 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_b30.msg l) : AllHolds Pg T_b30 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c6 | c6
              · exact bx_b30_0 M glo ghi Y0 c6 x0 x1 hr hw
              · exact bx_b30_1 M glo ghi Y0 c6 c5 x0 x1 hr hw
            · exact bx_b30_2 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_b30_3 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_b30_4 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_b30_5 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c7 | c7
      · exact bx_b30_6 M glo ghi Y0 c1 c7 x0 x1 hr hw
      · exact bx_b30_7 M glo ghi Y0 c7 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c8 | c8
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c9 | c9
      · exact bx_b30_8 M glo ghi Y0 d0 c9 x0 x1 hr hw
      · exact bx_b30_9 M glo ghi Y0 c9 c8 x0 x1 hr hw
    · exact bx_b30_10 M glo ghi Y0 c8 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with c10 | c10
    · exact bx_b30_11 M glo ghi Y0 d1 c10 x0 x1 hr hw
    · exact bx_b30_12 M glo ghi Y0 c10 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with c11 | c11
    · exact bx_b30_13 M glo ghi Y0 d2 c11 x0 x1 hr hw
    · exact bx_b30_14 M glo ghi Y0 c11 d3 x0 x1 hr hw
  exact bx_b30_15 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_c21 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c21.msg l) : AllHolds Pg T_c21 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · exact bx_c21_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_c21_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_c21_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_c21_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_c21_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_c21_5 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c6 | c6
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c7 | c7
      · exact bx_c21_6 M glo ghi Y0 d0 c7 x0 x1 hr hw
      · exact bx_c21_7 M glo ghi Y0 c7 c6 x0 x1 hr hw
    · exact bx_c21_8 M glo ghi Y0 c6 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with c8 | c8
    · exact bx_c21_9 M glo ghi Y0 d1 c8 x0 x1 hr hw
    · exact bx_c21_10 M glo ghi Y0 c8 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_c21_11 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_c21_12 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_r21 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_r21.msg l) : AllHolds Pg T_r21 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · exact bx_r21_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_r21_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_r21_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_r21_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_r21_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_r21_5 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · exact bx_r21_6 M glo ghi Y0 d0 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · exact bx_r21_7 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_r21_8 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_r21_9 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_a31 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_a31.msg l) : AllHolds Pg T_a31 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · exact bx_a31_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_a31_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_a31_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_a31_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_a31_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c6 | c6
      · exact bx_a31_5 M glo ghi Y0 c1 c6 x0 x1 hr hw
      · exact bx_a31_6 M glo ghi Y0 c6 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c7 | c7
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c8 | c8
      · exact bx_a31_7 M glo ghi Y0 d0 c8 x0 x1 hr hw
      · exact bx_a31_8 M glo ghi Y0 c8 c7 x0 x1 hr hw
    · exact bx_a31_9 M glo ghi Y0 c7 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · exact bx_a31_10 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_a31_11 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_a31_12 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_b31 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_b31.msg l) : AllHolds Pg T_b31 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · exact bx_b31_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_b31_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_b31_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_b31_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_b31_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c6 | c6
      · exact bx_b31_5 M glo ghi Y0 c1 c6 x0 x1 hr hw
      · exact bx_b31_6 M glo ghi Y0 c6 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c7 | c7
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c8 | c8
      · exact bx_b31_7 M glo ghi Y0 d0 c8 x0 x1 hr hw
      · exact bx_b31_8 M glo ghi Y0 c8 c7 x0 x1 hr hw
    · exact bx_b31_9 M glo ghi Y0 c7 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · exact bx_b31_10 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_b31_11 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_b31_12 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_c23 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c23.msg l) : AllHolds Pg T_c23 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · exact bx_c23_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_c23_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_c23_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_c23_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_c23_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_c23_5 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c6 | c6
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c7 | c7
      · exact bx_c23_6 M glo ghi Y0 d0 c7 x0 x1 hr hw
      · exact bx_c23_7 M glo ghi Y0 c7 c6 x0 x1 hr hw
    · exact bx_c23_8 M glo ghi Y0 c6 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with c8 | c8
    · exact bx_c23_9 M glo ghi Y0 d1 c8 x0 x1 hr hw
    · exact bx_c23_10 M glo ghi Y0 c8 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_c23_11 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_c23_12 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_r23 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_r23.msg l) : AllHolds Pg T_r23 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · exact bx_r23_0 M glo ghi Y0 c4 x0 x1 hr hw
          · exact bx_r23_1 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_r23_2 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_r23_3 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_r23_4 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · exact bx_r23_5 M glo ghi Y0 d0 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · exact bx_r23_6 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_r23_7 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_r23_8 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_a33 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_a33.msg l) : AllHolds Pg T_a33 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · exact bx_a33_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_a33_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_a33_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_a33_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_a33_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c6 | c6
      · exact bx_a33_5 M glo ghi Y0 c1 c6 x0 x1 hr hw
      · exact bx_a33_6 M glo ghi Y0 c6 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c7 | c7
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c8 | c8
      · exact bx_a33_7 M glo ghi Y0 d0 c8 x0 x1 hr hw
      · exact bx_a33_8 M glo ghi Y0 c8 c7 x0 x1 hr hw
    · exact bx_a33_9 M glo ghi Y0 c7 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · exact bx_a33_10 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_a33_11 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_a33_12 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_b33 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_b33.msg l) : AllHolds Pg T_b33 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · exact bx_b33_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_b33_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_b33_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_b33_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_b33_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c6 | c6
      · exact bx_b33_5 M glo ghi Y0 c1 c6 x0 x1 hr hw
      · exact bx_b33_6 M glo ghi Y0 c6 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c7 | c7
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c8 | c8
      · exact bx_b33_7 M glo ghi Y0 d0 c8 x0 x1 hr hw
      · exact bx_b33_8 M glo ghi Y0 c8 c7 x0 x1 hr hw
    · exact bx_b33_9 M glo ghi Y0 c7 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · exact bx_b33_10 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_b33_11 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_b33_12 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_c24 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c24.msg l) : AllHolds Pg T_c24 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c5 | c5
            · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c6 | c6
              · rcases le_total (Real.exp (-Y)) (((1/1024) : ℚ) : ℝ) with c7 | c7
                · exact bx_c24_0 M glo ghi Y0 c7 x0 x1 hr hw
                · exact bx_c24_1 M glo ghi Y0 c7 c6 x0 x1 hr hw
              · exact bx_c24_2 M glo ghi Y0 c6 c5 x0 x1 hr hw
            · exact bx_c24_3 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((3/256) : ℚ) : ℝ) with c8 | c8
            · exact bx_c24_4 M glo ghi Y0 c4 c8 x0 x1 hr hw
            · exact bx_c24_5 M glo ghi Y0 c8 c3 x0 x1 hr hw
        · exact bx_c24_6 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_c24_7 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c9 | c9
      · exact bx_c24_8 M glo ghi Y0 c1 c9 x0 x1 hr hw
      · exact bx_c24_9 M glo ghi Y0 c9 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c10 | c10
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c11 | c11
      · exact bx_c24_10 M glo ghi Y0 d0 c11 x0 x1 hr hw
      · exact bx_c24_11 M glo ghi Y0 c11 c10 x0 x1 hr hw
    · exact bx_c24_12 M glo ghi Y0 c10 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with c12 | c12
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c13 | c13
      · exact bx_c24_13 M glo ghi Y0 d1 c13 x0 x1 hr hw
      · exact bx_c24_14 M glo ghi Y0 c13 c12 x0 x1 hr hw
    · exact bx_c24_15 M glo ghi Y0 c12 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with c14 | c14
    · exact bx_c24_16 M glo ghi Y0 d2 c14 x0 x1 hr hw
    · exact bx_c24_17 M glo ghi Y0 c14 d3 x0 x1 hr hw
  exact bx_c24_18 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_r24 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_r24.msg l) : AllHolds Pg T_r24 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · exact bx_r24_0 M glo ghi Y0 c4 x0 x1 hr hw
          · exact bx_r24_1 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_r24_2 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_r24_3 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_r24_4 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · exact bx_r24_5 M glo ghi Y0 d0 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · exact bx_r24_6 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_r24_7 M glo ghi Y0 d2 d3 x0 x1 hr hw
  exact bx_r24_8 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem all_a34 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_a34.msg l) : AllHolds Pg T_a34 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · exact bx_a34_0 M glo ghi Y0 c4 x0 x1 hr hw
          · exact bx_a34_1 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_a34_2 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_a34_3 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c5 | c5
      · exact bx_a34_4 M glo ghi Y0 c1 c5 x0 x1 hr hw
      · exact bx_a34_5 M glo ghi Y0 c5 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c6 | c6
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c7 | c7
      · exact bx_a34_6 M glo ghi Y0 d0 c7 x0 x1 hr hw
      · exact bx_a34_7 M glo ghi Y0 c7 c6 x0 x1 hr hw
    · exact bx_a34_8 M glo ghi Y0 c6 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with c8 | c8
    · exact bx_a34_9 M glo ghi Y0 d1 c8 x0 x1 hr hw
    · exact bx_a34_10 M glo ghi Y0 c8 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with c9 | c9
    · exact bx_a34_11 M glo ghi Y0 d2 c9 x0 x1 hr hw
    · exact bx_a34_12 M glo ghi Y0 c9 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with c10 | c10
  · exact bx_a34_13 M glo ghi Y0 d3 c10 x0 x1 hr hw
  · exact bx_a34_14 M glo ghi Y0 c10 h1 x0 x1 hr hw
theorem all_b34 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_b34.msg l) : AllHolds Pg T_b34 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((121/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((161/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c4 | c4
          · exact bx_b34_0 M glo ghi Y0 c4 x0 x1 hr hw
          · exact bx_b34_1 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_b34_2 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_b34_3 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c5 | c5
      · exact bx_b34_4 M glo ghi Y0 c1 c5 x0 x1 hr hw
      · exact bx_b34_5 M glo ghi Y0 c5 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with c6 | c6
    · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c7 | c7
      · exact bx_b34_6 M glo ghi Y0 d0 c7 x0 x1 hr hw
      · exact bx_b34_7 M glo ghi Y0 c7 c6 x0 x1 hr hw
    · exact bx_b34_8 M glo ghi Y0 c6 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with c8 | c8
    · exact bx_b34_9 M glo ghi Y0 d1 c8 x0 x1 hr hw
    · exact bx_b34_10 M glo ghi Y0 c8 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with c9 | c9
    · exact bx_b34_11 M glo ghi Y0 d2 c9 x0 x1 hr hw
    · exact bx_b34_12 M glo ghi Y0 c9 d3 x0 x1 hr hw
  exact bx_b34_13 M glo ghi Y0 d3 h1 x0 x1 hr hw
theorem conds : Conds Pg d :=
  { c1a := all_c1a (fun _ a b => msgOk_b sides lohi a b)
    c1b := all_c1b (fun _ a b => msgOk_b sides lohi a b)
    c1z := all_c1z (fun _ a b => msgOk_b sides lohi a b)
    c20 := all_c20 (fun _ a b => msgOk_n sides lohi a b)
    r20 := all_r20 (fun l _ _ => msgOk_z l)
    a30 := all_a30 (fun _ a b => msgOk_a sides lohi a b)
    b30 := all_b30 (fun _ a b => msgOk_a sides lohi a b)
    c21 := all_c21 (fun _ a b => msgOk_n sides lohi a b)
    r21 := all_r21 (fun l _ _ => msgOk_z l)
    a31 := all_a31 (fun _ a b => msgOk_a sides lohi a b)
    b31 := all_b31 (fun _ a b => msgOk_a sides lohi a b)
    c23 := all_c23 (fun _ a b => msgOk_n sides lohi a b)
    r23 := all_r23 (fun l _ _ => msgOk_z l)
    a33 := all_a33 (fun _ a b => msgOk_a sides lohi a b)
    b33 := all_b33 (fun _ a b => msgOk_a sides lohi a b)
    c24 := all_c24 (fun _ a b => msgOk_n sides lohi a b)
    r24 := all_r24 (fun l _ _ => msgOk_z l)
    a34 := all_a34 (fun _ a b => msgOk_a sides lohi a b)
    b34 := all_b34 (fun _ a b => msgOk_a sides lohi a b) }

lemma Bf_eq (l : ℝ) : Bf Pg l = ((64983:ℝ)/100000) + (l - 2) * (((7173:ℝ)/100000) + (l - 2) * ((5229:ℝ)/20000)) - 1 / (4 * (1 + l)) := by
  have e : Pg.B = [(64983/100000), (7173/100000), (5229/20000)] := rfl
  unfold Bf
  rw [e]
  simp only [Lp.ev]
  push_cast
  ring

/-- **(M) below the window of the second certificate**, on the range named above; `FPL.Disp.Mixed.cert_low_le` puts the
bound below the parabola of 5.6(b). -/
theorem mixed_low {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V)
    {l : ℝ} (h0 : ((121:ℝ)/100) ≤ l) (h1 : l ≤ ((161:ℝ)/100)) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A + 7 / 50 * omega G l A - 1 / 4 * RR G l A
      ≤ ((64983:ℝ)/100000) + (l - 2) * (((7173:ℝ)/100000) + (l - 2) * ((5229:ℝ)/20000)) - 1 / (4 * (1 + l)) := by
  have lo : (Pg.lo : ℝ) ≤ l := le_trans (le_of_eq (by norm_num [Pg, P0])) h0
  have hi : l ≤ (Pg.hi : ℝ) := le_trans h1 (le_of_eq (by norm_num [Pg, P0]))
  have pos : ∀ t : ℝ, (Pg.lo:ℝ) ≤ t → t ≤ (Pg.hi:ℝ) → 0 ≤ Bf Pg t := by
    intro t a b
    have a' : ((121:ℝ)/100) ≤ t := le_trans (le_of_eq (by norm_num [Pg, P0])) a
    have c : 1 / (4 * (1 + t)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [Bf_eq]
    nlinarith [sq_nonneg (t - 2)]
  have h := mixed_of_cells (P := Pg) (d := d) sides conds lohi pos (by norm_num [Pg, P0]) G hG hn lo hi A hA
  rwa [Bf_eq] at h

end FPL.Disp.Mixed.Low
#print axioms FPL.Disp.Mixed.Low.mixed_low
