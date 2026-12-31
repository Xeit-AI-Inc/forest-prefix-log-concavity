import FPL.Disp.Cert.Mixed.C_000
import FPL.Disp.Cert.Mixed.C_001
import FPL.Disp.Cert.Mixed.C_002
import FPL.Disp.Cert.Mixed.C_003
import FPL.Disp.Cert.Mixed.C_004
import FPL.Disp.Cert.Mixed.C_005
import FPL.Disp.Cert.Mixed.C_006
import FPL.Disp.Cert.Mixed.C_007
import FPL.Disp.Cert.Mixed.C_008
import FPL.Disp.Cert.Mixed.C_009
import FPL.Disp.Cert.Mixed.C_010
import FPL.Disp.Cert.Mixed.C_011
import FPL.Disp.Cert.Mixed.C_012
import FPL.Disp.Cert.Mixed.C_013
import FPL.Disp.Cert.Mixed.C_014
import FPL.Disp.Cert.Mixed.C_015
import FPL.Disp.Cert.Mixed.C_016
import FPL.Disp.Cert.Mixed.C_017
import FPL.Disp.Cert.Mixed.C_018
import FPL.Disp.Cert.Mixed.C_019
import FPL.Disp.Cert.Mixed.C_020
import FPL.Disp.Cert.Mixed.C_021
import FPL.Disp.Cert.Mixed.C_022
import FPL.Disp.Cert.Mixed.C_023
import FPL.Disp.Cert.Mixed.C_024
import FPL.Disp.Cert.Mixed.C_025
import FPL.Disp.Cert.Mixed.C_026
import FPL.Disp.Cert.Mixed.C_027
import FPL.Disp.Cert.Mixed.C_028
import FPL.Disp.Cert.Mixed.C_029
import FPL.Disp.Cert.Mixed.C_030
import FPL.Disp.Cert.Mixed.C_031
import FPL.Disp.Cert.Mixed.C_032
import FPL.Disp.Cert.Mixed.C_033
import FPL.Disp.Cert.Mixed.C_034
import FPL.Disp.Cert.Mixed.C_035
import FPL.Disp.Cert.Mixed.C_036
import FPL.Disp.Cert.Mixed.C_037
import FPL.Disp.Cert.Mixed.C_038
import FPL.Disp.Cert.Mixed.C_039
import FPL.Disp.Cert.Mixed.C_040

/-!
# 5.6(b): the mixed bound on [1.61, 2.51]

For every forest, every heaviest independent set and every activity `l` in `[1.61, 2.51]`:
`θ + (7/50) ω - R/4 ≤ Bt(l) - 1/(4 (1 + l))`, where `Bt` is one quadratic polynomial.  The data of the certificate are
polynomials of degree 1 in `l - 2`.

S is claimed, not established.
-/

open Finset
open scoped Classical
namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem sw_ha : (sH Pg d.a).wf = true := by decide +kernel
theorem sk_ha : check .leaf (sH Pg d.a) = true := by decide +kernel
theorem sw_da : (sDet Pg d.a).wf = true := by decide +kernel
theorem sk_da : check .leaf (sDet Pg d.a) = true := by decide +kernel
theorem sw_hn : (sH Pg d.n).wf = true := by decide +kernel
theorem sk_hn : check (.cut 2 .leaf .leaf) (sH Pg d.n) = true := by decide +kernel
theorem sw_dn : (sDet Pg d.n).wf = true := by decide +kernel
theorem sk_dn : check .leaf (sDet Pg d.n) = true := by decide +kernel
theorem sw_ca : (po Pg d.a.c).wf = true := by decide +kernel
theorem sk_ca : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (po Pg d.a.c) = true := by decide +kernel
theorem sw_cb : (po Pg d.cb).wf = true := by decide +kernel
theorem sk_cb : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (po Pg d.cb) = true := by decide +kernel
theorem sw_cn : (po Pg d.n.c).wf = true := by decide +kernel
theorem sk_cn : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) .leaf) (po Pg d.n.c) = true := by decide +kernel
theorem sw_thN : (po Pg d.thN).wf = true := by decide +kernel
theorem sk_thN : check (.cut 2 .leaf .leaf) (po Pg d.thN) = true := by decide +kernel
theorem sw_g0a : (po Pg d.a.g0).wf = true := by decide +kernel
theorem sk_g0a : check .leaf (po Pg d.a.g0) = true := by decide +kernel
theorem sw_g0b : (po Pg d.g0b).wf = true := by decide +kernel
theorem sk_g0b : check .leaf (po Pg d.g0b) = true := by decide +kernel
theorem sw_g0n : (po Pg d.n.g0).wf = true := by decide +kernel
theorem sk_g0n : check .leaf (po Pg d.n.g0) = true := by decide +kernel
theorem sw_m : (sM d Pg).wf = true := by decide +kernel
theorem sk_m : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (sM d Pg) = true := by decide +kernel
theorem sides : Sides Pg d :=
  ⟨pos1_of _ _ sw_ha sk_ha, pos1_of _ _ sw_da sk_da, pos1_of _ _ sw_hn sk_hn, pos1_of _ _ sw_dn sk_dn, pos1_of _ _ sw_ca sk_ca, pos1_of _ _ sw_cb sk_cb, pos1_of _ _ sw_cn sk_cn, pos1_of _ _ sw_thN sk_thN, pos1_of _ _ sw_g0a sk_g0a, pos1_of _ _ sw_g0b sk_g0b, pos1_of _ _ sw_g0n sk_g0n, pos1_of _ _ sw_m sk_m⟩
theorem lohi : Pg.lo < Pg.hi := by decide +kernel
theorem all_c1a (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c1a.msg l) : AllHolds Pg T_c1a := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · exact bx_c1a_0 M glo ghi Y0 c3 x0 x1 hr hw
        · exact bx_c1a_1 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_c1a_2 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/64) : ℚ) : ℝ) with c4 | c4
      · exact bx_c1a_3 M glo ghi Y0 c1 c4 x0 x1 hr hw
      · exact bx_c1a_4 M glo ghi Y0 c4 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c5 | c5
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c6 | c6
      · rcases le_total (Real.exp (-Y)) (((9/128) : ℚ) : ℝ) with c7 | c7
        · exact bx_c1a_5 M glo ghi Y0 d0 c7 x0 x1 hr hw
        · rcases le_total l (((103/50) : ℚ) : ℝ) with c8 | c8
          · exact bx_c1a_6 M glo c8 Y0 c7 c6 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((19/256) : ℚ) : ℝ) with c9 | c9
            · exact bx_c1a_7 M c8 ghi Y0 c7 c9 x0 x1 hr hw
            · exact bx_c1a_8 M c8 ghi Y0 c9 c6 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c10 | c10
        · rcases le_total l (((103/50) : ℚ) : ℝ) with c11 | c11
          · exact bx_c1a_9 M glo c11 Y0 c6 c10 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((21/256) : ℚ) : ℝ) with c12 | c12
            · rcases le_total l (((457/200) : ℚ) : ℝ) with c13 | c13
              · exact bx_c1a_10 M c11 c13 Y0 c6 c12 x0 x1 hr hw
              · rcases le_total (Real.exp (-Y)) (((41/512) : ℚ) : ℝ) with c14 | c14
                · exact bx_c1a_11 M c13 ghi Y0 c6 c14 x0 x1 hr hw
                · exact bx_c1a_12 M c13 ghi Y0 c14 c12 x0 x1 hr hw
            · rcases le_total l (((457/200) : ℚ) : ℝ) with c15 | c15
              · exact bx_c1a_13 M c11 c15 Y0 c12 c10 x0 x1 hr hw
              · exact bx_c1a_14 M c15 ghi Y0 c12 c10 x0 x1 hr hw
        · rcases le_total l (((103/50) : ℚ) : ℝ) with c16 | c16
          · exact bx_c1a_15 M glo c16 Y0 c10 c5 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((23/256) : ℚ) : ℝ) with c17 | c17
            · exact bx_c1a_16 M c16 ghi Y0 c10 c17 x0 x1 hr hw
            · exact bx_c1a_17 M c16 ghi Y0 c17 c5 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c18 | c18
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c19 | c19
        · exact bx_c1a_18 M glo c19 Y0 c5 c18 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c20 | c20
          · exact bx_c1a_19 M c19 ghi Y0 c5 c20 x0 x1 hr hw
          · exact bx_c1a_20 M c19 ghi Y0 c20 c18 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c21 | c21
        · exact bx_c1a_21 M glo c21 Y0 c18 d1 x0 x1 hr hw
        · exact bx_c1a_22 M c21 ghi Y0 c18 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c22 | c22
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c23 | c23
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c24 | c24
        · exact bx_c1a_23 M glo c23 Y0 d1 c24 x0 x1 hr hw
        · exact bx_c1a_24 M glo c23 Y0 c24 c22 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c25 | c25
        · exact bx_c1a_25 M c23 ghi Y0 d1 c25 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c26 | c26
          · exact bx_c1a_26 M c23 c26 Y0 c25 c22 x0 x1 hr hw
          · exact bx_c1a_27 M c26 ghi Y0 c25 c22 x0 x1 hr hw
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c27 | c27
      · rcases le_total (Real.exp (-Y)) (((11/64) : ℚ) : ℝ) with c28 | c28
        · exact bx_c1a_28 M glo c27 Y0 c22 c28 x0 x1 hr hw
        · exact bx_c1a_29 M glo c27 Y0 c28 d2 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/64) : ℚ) : ℝ) with c29 | c29
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c30 | c30
          · exact bx_c1a_30 M c27 c30 Y0 c22 c29 x0 x1 hr hw
          · exact bx_c1a_31 M c30 ghi Y0 c22 c29 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c31 | c31
          · exact bx_c1a_32 M c27 c31 Y0 c29 d2 x0 x1 hr hw
          · exact bx_c1a_33 M c31 ghi Y0 c29 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c32 | c32
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c33 | c33
      · rcases le_total (Real.exp (-Y)) (((13/64) : ℚ) : ℝ) with c34 | c34
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c35 | c35
          · exact bx_c1a_34 M glo c35 Y0 d2 c34 x0 x1 hr hw
          · exact bx_c1a_35 M c35 c32 Y0 d2 c34 x0 x1 hr hw
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c36 | c36
          · exact bx_c1a_36 M glo c36 Y0 c34 c33 x0 x1 hr hw
          · exact bx_c1a_37 M c36 c32 Y0 c34 c33 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c37 | c37
        · rcases le_total (Real.exp (-Y)) (((15/64) : ℚ) : ℝ) with c38 | c38
          · exact bx_c1a_38 M glo c37 Y0 c33 c38 x0 x1 hr hw
          · exact bx_c1a_39 M glo c37 Y0 c38 d3 x0 x1 hr hw
        · exact bx_c1a_40 M c37 c32 Y0 c33 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c39 | c39
      · rcases le_total (Real.exp (-Y)) (((13/64) : ℚ) : ℝ) with c40 | c40
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c41 | c41
          · exact bx_c1a_41 M c32 c41 Y0 d2 c40 x0 x1 hr hw
          · exact bx_c1a_42 M c41 ghi Y0 d2 c40 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c42 | c42
          · exact bx_c1a_43 M c32 c42 Y0 c40 c39 x0 x1 hr hw
          · exact bx_c1a_44 M c42 ghi Y0 c40 c39 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c43 | c43
        · rcases le_total (Real.exp (-Y)) (((15/64) : ℚ) : ℝ) with c44 | c44
          · exact bx_c1a_45 M c32 c43 Y0 c39 c44 x0 x1 hr hw
          · exact bx_c1a_46 M c32 c43 Y0 c44 d3 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/64) : ℚ) : ℝ) with c45 | c45
          · exact bx_c1a_47 M c43 ghi Y0 c39 c45 x0 x1 hr hw
          · exact bx_c1a_48 M c43 ghi Y0 c45 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c46 | c46
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c47 | c47
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c48 | c48
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c49 | c49
          · rcases le_total (Real.exp (-Y)) (((17/64) : ℚ) : ℝ) with c50 | c50
            · exact bx_c1a_49 M glo c49 Y0 d3 c50 x0 x1 hr hw
            · exact bx_c1a_50 M glo c49 Y0 c50 c48 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((17/64) : ℚ) : ℝ) with c51 | c51
            · exact bx_c1a_51 M c49 c46 Y0 d3 c51 x0 x1 hr hw
            · exact bx_c1a_52 M c49 c46 Y0 c51 c48 x0 x1 hr hw
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c52 | c52
          · rcases le_total (Real.exp (-Y)) (((19/64) : ℚ) : ℝ) with c53 | c53
            · exact bx_c1a_53 M glo c52 Y0 c48 c53 x0 x1 hr hw
            · exact bx_c1a_54 M glo c52 Y0 c53 c47 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((19/64) : ℚ) : ℝ) with c54 | c54
            · exact bx_c1a_55 M c52 c46 Y0 c48 c54 x0 x1 hr hw
            · rcases le_total l (((779/400) : ℚ) : ℝ) with c55 | c55
              · exact bx_c1a_56 M c52 c55 Y0 c54 c47 x0 x1 hr hw
              · exact bx_c1a_57 M c55 c46 Y0 c54 c47 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c56 | c56
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c57 | c57
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c58 | c58
            · exact bx_c1a_58 M glo c58 Y0 c47 c57 x0 x1 hr hw
            · exact bx_c1a_59 M c58 c56 Y0 c47 c57 x0 x1 hr hw
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c59 | c59
            · exact bx_c1a_60 M glo c59 Y0 c57 d4 x0 x1 hr hw
            · exact bx_c1a_61 M c59 c56 Y0 c57 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c60 | c60
          · rcases le_total (Real.exp (-Y)) (((21/64) : ℚ) : ℝ) with c61 | c61
            · rcases le_total l (((779/400) : ℚ) : ℝ) with c62 | c62
              · exact bx_c1a_62 M c56 c62 Y0 c47 c61 x0 x1 hr hw
              · exact bx_c1a_63 M c62 c46 Y0 c47 c61 x0 x1 hr hw
            · rcases le_total l (((779/400) : ℚ) : ℝ) with c63 | c63
              · exact bx_c1a_64 M c56 c63 Y0 c61 c60 x0 x1 hr hw
              · exact bx_c1a_65 M c63 c46 Y0 c61 c60 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c64 | c64
            · rcases le_total (Real.exp (-Y)) (((23/64) : ℚ) : ℝ) with c65 | c65
              · exact bx_c1a_66 M c56 c64 Y0 c60 c65 x0 x1 hr hw
              · exact bx_c1a_67 M c56 c64 Y0 c65 d4 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((23/64) : ℚ) : ℝ) with c66 | c66
              · exact bx_c1a_68 M c64 c46 Y0 c60 c66 x0 x1 hr hw
              · exact bx_c1a_69 M c64 c46 Y0 c66 d4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c67 | c67
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c68 | c68
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c69 | c69
          · rcases le_total (Real.exp (-Y)) (((17/64) : ℚ) : ℝ) with c70 | c70
            · exact bx_c1a_70 M c46 c69 Y0 d3 c70 x0 x1 hr hw
            · rcases le_total l (((869/400) : ℚ) : ℝ) with c71 | c71
              · exact bx_c1a_71 M c46 c71 Y0 c70 c68 x0 x1 hr hw
              · exact bx_c1a_72 M c71 c69 Y0 c70 c68 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((17/64) : ℚ) : ℝ) with c72 | c72
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c73 | c73
              · exact bx_c1a_73 M c69 c73 Y0 d3 c72 x0 x1 hr hw
              · exact bx_c1a_74 M c73 ghi Y0 d3 c72 x0 x1 hr hw
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c74 | c74
              · exact bx_c1a_75 M c69 c74 Y0 c72 c68 x0 x1 hr hw
              · exact bx_c1a_76 M c74 ghi Y0 c72 c68 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c75 | c75
          · rcases le_total (Real.exp (-Y)) (((19/64) : ℚ) : ℝ) with c76 | c76
            · rcases le_total l (((869/400) : ℚ) : ℝ) with c77 | c77
              · exact bx_c1a_77 M c46 c77 Y0 c68 c76 x0 x1 hr hw
              · exact bx_c1a_78 M c77 c75 Y0 c68 c76 x0 x1 hr hw
            · rcases le_total l (((869/400) : ℚ) : ℝ) with c78 | c78
              · exact bx_c1a_79 M c46 c78 Y0 c76 c67 x0 x1 hr hw
              · exact bx_c1a_80 M c78 c75 Y0 c76 c67 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((19/64) : ℚ) : ℝ) with c79 | c79
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c80 | c80
              · exact bx_c1a_81 M c75 c80 Y0 c68 c79 x0 x1 hr hw
              · exact bx_c1a_82 M c80 ghi Y0 c68 c79 x0 x1 hr hw
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c81 | c81
              · exact bx_c1a_83 M c75 c81 Y0 c79 c67 x0 x1 hr hw
              · rcases le_total (Real.exp (-Y)) (((39/128) : ℚ) : ℝ) with c82 | c82
                · exact bx_c1a_84 M c81 ghi Y0 c79 c82 x0 x1 hr hw
                · exact bx_c1a_85 M c81 ghi Y0 c82 c67 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c83 | c83
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c84 | c84
          · rcases le_total (Real.exp (-Y)) (((21/64) : ℚ) : ℝ) with c85 | c85
            · rcases le_total l (((869/400) : ℚ) : ℝ) with c86 | c86
              · exact bx_c1a_86 M c46 c86 Y0 c67 c85 x0 x1 hr hw
              · exact bx_c1a_87 M c86 c83 Y0 c67 c85 x0 x1 hr hw
            · rcases le_total l (((869/400) : ℚ) : ℝ) with c87 | c87
              · exact bx_c1a_88 M c46 c87 Y0 c85 c84 x0 x1 hr hw
              · exact bx_c1a_89 M c87 c83 Y0 c85 c84 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c88 | c88
            · rcases le_total (Real.exp (-Y)) (((23/64) : ℚ) : ℝ) with c89 | c89
              · exact bx_c1a_90 M c46 c88 Y0 c84 c89 x0 x1 hr hw
              · exact bx_c1a_91 M c46 c88 Y0 c89 d4 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((23/64) : ℚ) : ℝ) with c90 | c90
              · exact bx_c1a_92 M c88 c83 Y0 c84 c90 x0 x1 hr hw
              · exact bx_c1a_93 M c88 c83 Y0 c90 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c91 | c91
          · rcases le_total (Real.exp (-Y)) (((21/64) : ℚ) : ℝ) with c92 | c92
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c93 | c93
              · exact bx_c1a_94 M c83 c93 Y0 c67 c92 x0 x1 hr hw
              · rcases le_total (Real.exp (-Y)) (((41/128) : ℚ) : ℝ) with c94 | c94
                · exact bx_c1a_95 M c93 ghi Y0 c67 c94 x0 x1 hr hw
                · exact bx_c1a_96 M c93 ghi Y0 c94 c92 x0 x1 hr hw
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c95 | c95
              · exact bx_c1a_97 M c83 c95 Y0 c92 c91 x0 x1 hr hw
              · rcases le_total (Real.exp (-Y)) (((43/128) : ℚ) : ℝ) with c96 | c96
                · exact bx_c1a_98 M c95 ghi Y0 c92 c96 x0 x1 hr hw
                · exact bx_c1a_99 M c95 ghi Y0 c96 c91 x0 x1 hr hw
          · rcases le_total l (((959/400) : ℚ) : ℝ) with c97 | c97
            · rcases le_total (Real.exp (-Y)) (((23/64) : ℚ) : ℝ) with c98 | c98
              · exact bx_c1a_100 M c83 c97 Y0 c91 c98 x0 x1 hr hw
              · exact bx_c1a_101 M c83 c97 Y0 c98 d4 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((23/64) : ℚ) : ℝ) with c99 | c99
              · rcases le_total (Real.exp (-Y)) (((45/128) : ℚ) : ℝ) with c100 | c100
                · exact bx_c1a_102 M c97 ghi Y0 c91 c100 x0 x1 hr hw
                · exact bx_c1a_103 M c97 ghi Y0 c100 c99 x0 x1 hr hw
              · exact bx_c1a_104 M c97 ghi Y0 c99 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c101 | c101
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c102 | c102
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c103 | c103
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c104 | c104
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c105 | c105
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c106 | c106
              · exact bx_c1a_105 M glo c105 Y0 d4 c106 x0 x1 hr hw
              · exact bx_c1a_106 M glo c105 Y0 c106 c104 x0 x1 hr hw
            · exact bx_c1a_107 M c105 c103 Y0 d4 c104 x0 x1 hr hw
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c107 | c107
            · rcases le_total (Real.exp (-Y)) (((27/64) : ℚ) : ℝ) with c108 | c108
              · exact bx_c1a_108 M glo c107 Y0 c104 c108 x0 x1 hr hw
              · exact bx_c1a_109 M glo c107 Y0 c108 c102 x0 x1 hr hw
            · exact bx_c1a_110 M c107 c103 Y0 c104 c102 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c109 | c109
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c110 | c110
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c111 | c111
              · exact bx_c1a_111 M c103 c110 Y0 d4 c111 x0 x1 hr hw
              · exact bx_c1a_112 M c103 c110 Y0 c111 c109 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c112 | c112
              · exact bx_c1a_113 M c110 c101 Y0 d4 c112 x0 x1 hr hw
              · exact bx_c1a_114 M c110 c101 Y0 c112 c109 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c113 | c113
            · rcases le_total (Real.exp (-Y)) (((27/64) : ℚ) : ℝ) with c114 | c114
              · exact bx_c1a_115 M c103 c113 Y0 c109 c114 x0 x1 hr hw
              · exact bx_c1a_116 M c103 c113 Y0 c114 c102 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((27/64) : ℚ) : ℝ) with c115 | c115
              · exact bx_c1a_117 M c113 c101 Y0 c109 c115 x0 x1 hr hw
              · exact bx_c1a_118 M c113 c101 Y0 c115 c102 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c116 | c116
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c117 | c117
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c118 | c118
            · rcases le_total (Real.exp (-Y)) (((29/64) : ℚ) : ℝ) with c119 | c119
              · exact bx_c1a_119 M glo c118 Y0 c102 c119 x0 x1 hr hw
              · exact bx_c1a_120 M glo c118 Y0 c119 c117 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((29/64) : ℚ) : ℝ) with c120 | c120
              · exact bx_c1a_121 M c118 c116 Y0 c102 c120 x0 x1 hr hw
              · exact bx_c1a_122 M c118 c116 Y0 c120 c117 x0 x1 hr hw
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c121 | c121
            · rcases le_total (Real.exp (-Y)) (((31/64) : ℚ) : ℝ) with c122 | c122
              · exact bx_c1a_123 M glo c121 Y0 c117 c122 x0 x1 hr hw
              · exact bx_c1a_124 M glo c121 Y0 c122 d5 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((31/64) : ℚ) : ℝ) with c123 | c123
              · exact bx_c1a_125 M c121 c116 Y0 c117 c123 x0 x1 hr hw
              · exact bx_c1a_126 M c121 c116 Y0 c123 d5 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c124 | c124
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c125 | c125
            · rcases le_total (Real.exp (-Y)) (((29/64) : ℚ) : ℝ) with c126 | c126
              · exact bx_c1a_127 M c116 c125 Y0 c102 c126 x0 x1 hr hw
              · exact bx_c1a_128 M c116 c125 Y0 c126 c124 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((29/64) : ℚ) : ℝ) with c127 | c127
              · exact bx_c1a_129 M c125 c101 Y0 c102 c127 x0 x1 hr hw
              · exact bx_c1a_130 M c125 c101 Y0 c127 c124 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c128 | c128
            · rcases le_total (Real.exp (-Y)) (((31/64) : ℚ) : ℝ) with c129 | c129
              · exact bx_c1a_131 M c116 c128 Y0 c124 c129 x0 x1 hr hw
              · exact bx_c1a_132 M c116 c128 Y0 c129 d5 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((31/64) : ℚ) : ℝ) with c130 | c130
              · exact bx_c1a_133 M c128 c101 Y0 c124 c130 x0 x1 hr hw
              · exact bx_c1a_134 M c128 c101 Y0 c130 d5 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c131 | c131
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c132 | c132
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c133 | c133
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c134 | c134
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c135 | c135
              · exact bx_c1a_135 M c101 c134 Y0 d4 c135 x0 x1 hr hw
              · exact bx_c1a_136 M c101 c134 Y0 c135 c133 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c136 | c136
              · exact bx_c1a_137 M c134 c132 Y0 d4 c136 x0 x1 hr hw
              · exact bx_c1a_138 M c134 c132 Y0 c136 c133 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c137 | c137
            · rcases le_total (Real.exp (-Y)) (((27/64) : ℚ) : ℝ) with c138 | c138
              · exact bx_c1a_139 M c101 c137 Y0 c133 c138 x0 x1 hr hw
              · exact bx_c1a_140 M c101 c137 Y0 c138 c131 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((27/64) : ℚ) : ℝ) with c139 | c139
              · exact bx_c1a_141 M c137 c132 Y0 c133 c139 x0 x1 hr hw
              · exact bx_c1a_142 M c137 c132 Y0 c139 c131 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c140 | c140
          · rcases le_total l (((959/400) : ℚ) : ℝ) with c141 | c141
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c142 | c142
              · exact bx_c1a_143 M c132 c141 Y0 d4 c142 x0 x1 hr hw
              · exact bx_c1a_144 M c132 c141 Y0 c142 c140 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c143 | c143
              · exact bx_c1a_145 M c141 ghi Y0 d4 c143 x0 x1 hr hw
              · exact bx_c1a_146 M c141 ghi Y0 c143 c140 x0 x1 hr hw
          · rcases le_total l (((959/400) : ℚ) : ℝ) with c144 | c144
            · rcases le_total (Real.exp (-Y)) (((27/64) : ℚ) : ℝ) with c145 | c145
              · exact bx_c1a_147 M c132 c144 Y0 c140 c145 x0 x1 hr hw
              · exact bx_c1a_148 M c132 c144 Y0 c145 c131 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((27/64) : ℚ) : ℝ) with c146 | c146
              · exact bx_c1a_149 M c144 ghi Y0 c140 c146 x0 x1 hr hw
              · exact bx_c1a_150 M c144 ghi Y0 c146 c131 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c147 | c147
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c148 | c148
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c149 | c149
            · rcases le_total (Real.exp (-Y)) (((29/64) : ℚ) : ℝ) with c150 | c150
              · exact bx_c1a_151 M c101 c149 Y0 c131 c150 x0 x1 hr hw
              · exact bx_c1a_152 M c101 c149 Y0 c150 c148 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((29/64) : ℚ) : ℝ) with c151 | c151
              · exact bx_c1a_153 M c149 c147 Y0 c131 c151 x0 x1 hr hw
              · exact bx_c1a_154 M c149 c147 Y0 c151 c148 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c152 | c152
            · rcases le_total (Real.exp (-Y)) (((31/64) : ℚ) : ℝ) with c153 | c153
              · exact bx_c1a_155 M c101 c152 Y0 c148 c153 x0 x1 hr hw
              · exact bx_c1a_156 M c101 c152 Y0 c153 d5 x0 x1 hr hw
            · exact bx_c1a_157 M c152 c147 Y0 c148 d5 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c154 | c154
          · rcases le_total l (((959/400) : ℚ) : ℝ) with c155 | c155
            · rcases le_total (Real.exp (-Y)) (((29/64) : ℚ) : ℝ) with c156 | c156
              · exact bx_c1a_158 M c147 c155 Y0 c131 c156 x0 x1 hr hw
              · exact bx_c1a_159 M c147 c155 Y0 c156 c154 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((29/64) : ℚ) : ℝ) with c157 | c157
              · exact bx_c1a_160 M c155 ghi Y0 c131 c157 x0 x1 hr hw
              · exact bx_c1a_161 M c155 ghi Y0 c157 c154 x0 x1 hr hw
          · rcases le_total l (((959/400) : ℚ) : ℝ) with c158 | c158
            · exact bx_c1a_162 M c147 c158 Y0 c154 d5 x0 x1 hr hw
            · exact bx_c1a_163 M c158 ghi Y0 c154 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c159 | c159
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c160 | c160
      · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c161 | c161
        · rcases le_total l (((689/400) : ℚ) : ℝ) with c162 | c162
          · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c163 | c163
            · exact bx_c1a_164 M glo c162 Y0 d5 c163 x0 x1 hr hw
            · exact bx_c1a_165 M glo c162 Y0 c163 c161 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c164 | c164
            · exact bx_c1a_166 M c162 c160 Y0 d5 c164 x0 x1 hr hw
            · exact bx_c1a_167 M c162 c160 Y0 c164 c161 x0 x1 hr hw
        · exact bx_c1a_168 M glo c160 Y0 c161 d6 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c165 | c165
        · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c166 | c166
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c167 | c167
            · exact bx_c1a_169 M c160 c167 Y0 d5 c166 x0 x1 hr hw
            · exact bx_c1a_170 M c167 c159 Y0 d5 c166 x0 x1 hr hw
          · exact bx_c1a_171 M c160 c159 Y0 c166 c165 x0 x1 hr hw
        · exact bx_c1a_172 M c160 c159 Y0 c165 d6 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c168 | c168
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c169 | c169
        · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c170 | c170
          · exact bx_c1a_173 M c159 c169 Y0 d5 c170 x0 x1 hr hw
          · exact bx_c1a_174 M c159 c169 Y0 c170 c168 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c171 | c171
          · exact bx_c1a_175 M c169 ghi Y0 d5 c171 x0 x1 hr hw
          · exact bx_c1a_176 M c169 ghi Y0 c171 c168 x0 x1 hr hw
      · exact bx_c1a_177 M c159 ghi Y0 c168 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c172 | c172
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c173 | c173
      · rcases le_total (Real.exp (-Y)) (((11/16) : ℚ) : ℝ) with c174 | c174
        · exact bx_c1a_178 M glo c173 Y0 d6 c174 x0 x1 hr hw
        · exact bx_c1a_179 M glo c173 Y0 c174 d7 x0 x1 hr hw
      · exact bx_c1a_180 M c173 c172 Y0 d6 d7 x0 x1 hr hw
    · exact bx_c1a_181 M c172 ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_c1a_182 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_c1a_183 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_c1b (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c1b.msg l) : AllHolds Pg T_c1b := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · exact bx_c1b_0 M glo ghi Y0 c3 x0 x1 hr hw
        · exact bx_c1b_1 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_c1b_2 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_c1b_3 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c4 | c4
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c5 | c5
      · exact bx_c1b_4 M glo ghi Y0 d0 c5 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c6 | c6
        · exact bx_c1b_5 M glo ghi Y0 c5 c6 x0 x1 hr hw
        · exact bx_c1b_6 M glo ghi Y0 c6 c4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c7 | c7
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c8 | c8
        · exact bx_c1b_7 M glo c8 Y0 c4 c7 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c9 | c9
          · exact bx_c1b_8 M c8 ghi Y0 c4 c9 x0 x1 hr hw
          · exact bx_c1b_9 M c8 ghi Y0 c9 c7 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c10 | c10
        · exact bx_c1b_10 M glo c10 Y0 c7 d1 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/128) : ℚ) : ℝ) with c11 | c11
          · exact bx_c1b_11 M c10 ghi Y0 c7 c11 x0 x1 hr hw
          · exact bx_c1b_12 M c10 ghi Y0 c11 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c12 | c12
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c13 | c13
      · exact bx_c1b_13 M glo c13 Y0 d1 c12 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c14 | c14
        · rcases le_total (Real.exp (-Y)) (((17/128) : ℚ) : ℝ) with c15 | c15
          · exact bx_c1b_14 M c13 ghi Y0 d1 c15 x0 x1 hr hw
          · rcases le_total l (((457/200) : ℚ) : ℝ) with c16 | c16
            · exact bx_c1b_15 M c13 c16 Y0 c15 c14 x0 x1 hr hw
            · exact bx_c1b_16 M c16 ghi Y0 c15 c14 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c17 | c17
          · exact bx_c1b_17 M c13 c17 Y0 c14 c12 x0 x1 hr hw
          · exact bx_c1b_18 M c17 ghi Y0 c14 c12 x0 x1 hr hw
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c18 | c18
      · rcases le_total (Real.exp (-Y)) (((11/64) : ℚ) : ℝ) with c19 | c19
        · exact bx_c1b_19 M glo c18 Y0 c12 c19 x0 x1 hr hw
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c20 | c20
          · exact bx_c1b_20 M glo c20 Y0 c19 d2 x0 x1 hr hw
          · exact bx_c1b_21 M c20 c18 Y0 c19 d2 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/64) : ℚ) : ℝ) with c21 | c21
        · exact bx_c1b_22 M c18 ghi Y0 c12 c21 x0 x1 hr hw
        · exact bx_c1b_23 M c18 ghi Y0 c21 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c22 | c22
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c23 | c23
      · rcases le_total (Real.exp (-Y)) (((13/64) : ℚ) : ℝ) with c24 | c24
        · exact bx_c1b_24 M glo c22 Y0 d2 c24 x0 x1 hr hw
        · exact bx_c1b_25 M glo c22 Y0 c24 c23 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c25 | c25
        · exact bx_c1b_26 M glo c25 Y0 c23 d3 x0 x1 hr hw
        · exact bx_c1b_27 M c25 c22 Y0 c23 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c26 | c26
      · rcases le_total (Real.exp (-Y)) (((13/64) : ℚ) : ℝ) with c27 | c27
        · exact bx_c1b_28 M c22 ghi Y0 d2 c27 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c28 | c28
          · exact bx_c1b_29 M c22 c28 Y0 c27 c26 x0 x1 hr hw
          · exact bx_c1b_30 M c28 ghi Y0 c27 c26 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c29 | c29
        · rcases le_total (Real.exp (-Y)) (((15/64) : ℚ) : ℝ) with c30 | c30
          · exact bx_c1b_31 M c22 c29 Y0 c26 c30 x0 x1 hr hw
          · exact bx_c1b_32 M c22 c29 Y0 c30 d3 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/64) : ℚ) : ℝ) with c31 | c31
          · exact bx_c1b_33 M c29 ghi Y0 c26 c31 x0 x1 hr hw
          · exact bx_c1b_34 M c29 ghi Y0 c31 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c32 | c32
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c33 | c33
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c34 | c34
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c35 | c35
          · exact bx_c1b_35 M glo c35 Y0 d3 c34 x0 x1 hr hw
          · exact bx_c1b_36 M c35 c32 Y0 d3 c34 x0 x1 hr hw
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c36 | c36
          · exact bx_c1b_37 M glo c36 Y0 c34 c33 x0 x1 hr hw
          · exact bx_c1b_38 M c36 c32 Y0 c34 c33 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c37 | c37
        · exact bx_c1b_39 M glo c37 Y0 c33 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c38 | c38
          · exact bx_c1b_40 M c37 c32 Y0 c33 c38 x0 x1 hr hw
          · exact bx_c1b_41 M c37 c32 Y0 c38 d4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c39 | c39
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c40 | c40
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c41 | c41
          · rcases le_total (Real.exp (-Y)) (((17/64) : ℚ) : ℝ) with c42 | c42
            · exact bx_c1b_42 M c32 c41 Y0 d3 c42 x0 x1 hr hw
            · exact bx_c1b_43 M c32 c41 Y0 c42 c40 x0 x1 hr hw
          · exact bx_c1b_44 M c41 ghi Y0 d3 c40 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c43 | c43
          · exact bx_c1b_45 M c32 c43 Y0 c40 c39 x0 x1 hr hw
          · exact bx_c1b_46 M c43 ghi Y0 c40 c39 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c44 | c44
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c45 | c45
          · exact bx_c1b_47 M c32 c44 Y0 c39 c45 x0 x1 hr hw
          · exact bx_c1b_48 M c32 c44 Y0 c45 d4 x0 x1 hr hw
        · exact bx_c1b_49 M c44 ghi Y0 c39 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c46 | c46
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c47 | c47
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c48 | c48
        · exact bx_c1b_50 M glo c48 Y0 d4 c47 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c49 | c49
          · exact bx_c1b_51 M c48 c46 Y0 d4 c49 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c50 | c50
            · exact bx_c1b_52 M c48 c50 Y0 c49 c47 x0 x1 hr hw
            · exact bx_c1b_53 M c50 c46 Y0 c49 c47 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c51 | c51
        · exact bx_c1b_54 M glo c51 Y0 c47 d5 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c52 | c52
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c53 | c53
            · exact bx_c1b_55 M c51 c53 Y0 c47 c52 x0 x1 hr hw
            · exact bx_c1b_56 M c53 c46 Y0 c47 c52 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c54 | c54
            · exact bx_c1b_57 M c51 c54 Y0 c52 d5 x0 x1 hr hw
            · exact bx_c1b_58 M c54 c46 Y0 c52 d5 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c55 | c55
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c56 | c56
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c57 | c57
          · exact bx_c1b_59 M c46 c56 Y0 d4 c57 x0 x1 hr hw
          · exact bx_c1b_60 M c46 c56 Y0 c57 c55 x0 x1 hr hw
        · exact bx_c1b_61 M c56 ghi Y0 d4 c55 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c58 | c58
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c59 | c59
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c60 | c60
            · exact bx_c1b_62 M c46 c60 Y0 c55 c59 x0 x1 hr hw
            · exact bx_c1b_63 M c60 c58 Y0 c55 c59 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c61 | c61
            · exact bx_c1b_64 M c46 c61 Y0 c59 d5 x0 x1 hr hw
            · exact bx_c1b_65 M c61 c58 Y0 c59 d5 x0 x1 hr hw
        · exact bx_c1b_66 M c58 ghi Y0 c55 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c62 | c62
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c63 | c63
      · exact bx_c1b_67 M glo c63 Y0 d5 d6 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c64 | c64
        · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c65 | c65
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c66 | c66
            · exact bx_c1b_68 M c63 c66 Y0 d5 c65 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((33/64) : ℚ) : ℝ) with c67 | c67
              · exact bx_c1b_69 M c66 c62 Y0 d5 c67 x0 x1 hr hw
              · exact bx_c1b_70 M c66 c62 Y0 c67 c65 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c68 | c68
            · exact bx_c1b_71 M c63 c68 Y0 c65 c64 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((35/64) : ℚ) : ℝ) with c69 | c69
              · exact bx_c1b_72 M c68 c62 Y0 c65 c69 x0 x1 hr hw
              · exact bx_c1b_73 M c68 c62 Y0 c69 c64 x0 x1 hr hw
        · rcases le_total l (((779/400) : ℚ) : ℝ) with c70 | c70
          · exact bx_c1b_74 M c63 c70 Y0 c64 d6 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((19/32) : ℚ) : ℝ) with c71 | c71
            · rcases le_total l (((1603/800) : ℚ) : ℝ) with c72 | c72
              · exact bx_c1b_75 M c70 c72 Y0 c64 c71 x0 x1 hr hw
              · exact bx_c1b_76 M c72 c62 Y0 c64 c71 x0 x1 hr hw
            · rcases le_total l (((1603/800) : ℚ) : ℝ) with c73 | c73
              · exact bx_c1b_77 M c70 c73 Y0 c71 d6 x0 x1 hr hw
              · exact bx_c1b_78 M c73 c62 Y0 c71 d6 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c74 | c74
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c75 | c75
        · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c76 | c76
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c77 | c77
            · exact bx_c1b_79 M c62 c77 Y0 d5 c76 x0 x1 hr hw
            · exact bx_c1b_80 M c77 c75 Y0 d5 c76 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c78 | c78
            · rcases le_total (Real.exp (-Y)) (((35/64) : ℚ) : ℝ) with c79 | c79
              · exact bx_c1b_81 M c62 c78 Y0 c76 c79 x0 x1 hr hw
              · exact bx_c1b_82 M c62 c78 Y0 c79 c74 x0 x1 hr hw
            · exact bx_c1b_83 M c78 c75 Y0 c76 c74 x0 x1 hr hw
        · exact bx_c1b_84 M c75 ghi Y0 d5 c74 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c80 | c80
        · rcases le_total (Real.exp (-Y)) (((19/32) : ℚ) : ℝ) with c81 | c81
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c82 | c82
            · rcases le_total (Real.exp (-Y)) (((37/64) : ℚ) : ℝ) with c83 | c83
              · exact bx_c1b_85 M c62 c82 Y0 c74 c83 x0 x1 hr hw
              · exact bx_c1b_86 M c62 c82 Y0 c83 c81 x0 x1 hr hw
            · exact bx_c1b_87 M c82 c80 Y0 c74 c81 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c84 | c84
            · rcases le_total l (((1693/800) : ℚ) : ℝ) with c85 | c85
              · exact bx_c1b_88 M c62 c85 Y0 c81 d6 x0 x1 hr hw
              · exact bx_c1b_89 M c85 c84 Y0 c81 d6 x0 x1 hr hw
            · exact bx_c1b_90 M c84 c80 Y0 c81 d6 x0 x1 hr hw
        · exact bx_c1b_91 M c80 ghi Y0 c74 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c86 | c86
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c87 | c87
      · exact bx_c1b_92 M glo c87 Y0 d6 d7 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/16) : ℚ) : ℝ) with c88 | c88
        · rcases le_total l (((779/400) : ℚ) : ℝ) with c89 | c89
          · exact bx_c1b_93 M c87 c89 Y0 d6 c88 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((21/32) : ℚ) : ℝ) with c90 | c90
            · rcases le_total l (((1603/800) : ℚ) : ℝ) with c91 | c91
              · exact bx_c1b_94 M c89 c91 Y0 d6 c90 x0 x1 hr hw
              · exact bx_c1b_95 M c91 c86 Y0 d6 c90 x0 x1 hr hw
            · exact bx_c1b_96 M c89 c86 Y0 c90 c88 x0 x1 hr hw
        · rcases le_total l (((779/400) : ℚ) : ℝ) with c92 | c92
          · exact bx_c1b_97 M c87 c92 Y0 c88 d7 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((23/32) : ℚ) : ℝ) with c93 | c93
            · exact bx_c1b_98 M c92 c86 Y0 c88 c93 x0 x1 hr hw
            · exact bx_c1b_99 M c92 c86 Y0 c93 d7 x0 x1 hr hw
    · rcases le_total l (((457/200) : ℚ) : ℝ) with c94 | c94
      · rcases le_total (Real.exp (-Y)) (((11/16) : ℚ) : ℝ) with c95 | c95
        · rcases le_total l (((869/400) : ℚ) : ℝ) with c96 | c96
          · rcases le_total (Real.exp (-Y)) (((21/32) : ℚ) : ℝ) with c97 | c97
            · exact bx_c1b_100 M c86 c96 Y0 d6 c97 x0 x1 hr hw
            · exact bx_c1b_101 M c86 c96 Y0 c97 c95 x0 x1 hr hw
          · exact bx_c1b_102 M c96 c94 Y0 d6 c95 x0 x1 hr hw
        · rcases le_total l (((869/400) : ℚ) : ℝ) with c98 | c98
          · rcases le_total (Real.exp (-Y)) (((23/32) : ℚ) : ℝ) with c99 | c99
            · exact bx_c1b_103 M c86 c98 Y0 c95 c99 x0 x1 hr hw
            · exact bx_c1b_104 M c86 c98 Y0 c99 d7 x0 x1 hr hw
          · exact bx_c1b_105 M c98 c94 Y0 c95 d7 x0 x1 hr hw
      · exact bx_c1b_106 M c94 ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c100 | c100
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c101 | c101
      · exact bx_c1b_107 M glo c101 Y0 d7 d8 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((13/16) : ℚ) : ℝ) with c102 | c102
        · rcases le_total l (((779/400) : ℚ) : ℝ) with c103 | c103
          · exact bx_c1b_108 M c101 c103 Y0 d7 c102 x0 x1 hr hw
          · exact bx_c1b_109 M c103 c100 Y0 d7 c102 x0 x1 hr hw
        · exact bx_c1b_110 M c101 c100 Y0 c102 d8 x0 x1 hr hw
    · rcases le_total l (((457/200) : ℚ) : ℝ) with c104 | c104
      · rcases le_total (Real.exp (-Y)) (((13/16) : ℚ) : ℝ) with c105 | c105
        · exact bx_c1b_111 M c100 c104 Y0 d7 c105 x0 x1 hr hw
        · exact bx_c1b_112 M c100 c104 Y0 c105 d8 x0 x1 hr hw
      · exact bx_c1b_113 M c104 ghi Y0 d7 d8 x0 x1 hr hw
  rcases le_total l (((103/50) : ℚ) : ℝ) with c106 | c106
  · rcases le_total l (((367/200) : ℚ) : ℝ) with c107 | c107
    · rcases le_total (Real.exp (-Y)) (((15/16) : ℚ) : ℝ) with c108 | c108
      · exact bx_c1b_114 M glo c107 Y0 d8 c108 x0 x1 hr hw
      · exact bx_c1b_115 M glo c107 Y0 c108 h1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((15/16) : ℚ) : ℝ) with c109 | c109
      · exact bx_c1b_116 M c107 c106 Y0 d8 c109 x0 x1 hr hw
      · exact bx_c1b_117 M c107 c106 Y0 c109 h1 x0 x1 hr hw
  · rcases le_total l (((457/200) : ℚ) : ℝ) with c110 | c110
    · rcases le_total (Real.exp (-Y)) (((15/16) : ℚ) : ℝ) with c111 | c111
      · exact bx_c1b_118 M c106 c110 Y0 d8 c111 x0 x1 hr hw
      · exact bx_c1b_119 M c106 c110 Y0 c111 h1 x0 x1 hr hw
    · exact bx_c1b_120 M c110 ghi Y0 d8 h1 x0 x1 hr hw
theorem all_c1z (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c1z.msg l) : ZHolds Pg T_c1z := by
  intro l x lo hi x0 x1 hr
  replace M := M l lo hi
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total l (((103/50) : ℚ) : ℝ) with c1 | c1
  · rcases le_total l (((367/200) : ℚ) : ℝ) with c2 | c2
    · exact bx_c1z_0 M glo c2 x0 x1 hr
    · rcases le_total l (((779/400) : ℚ) : ℝ) with c3 | c3
      · exact bx_c1z_1 M c2 c3 x0 x1 hr
      · exact bx_c1z_2 M c3 c1 x0 x1 hr
  · rcases le_total l (((457/200) : ℚ) : ℝ) with c4 | c4
    · rcases le_total l (((869/400) : ℚ) : ℝ) with c5 | c5
      · exact bx_c1z_3 M c1 c5 x0 x1 hr
      · exact bx_c1z_4 M c5 c4 x0 x1 hr
    · exact bx_c1z_5 M c4 ghi x0 x1 hr
theorem all_c20 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c20.msg l) : AllHolds Pg T_c20 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c5 | c5
            · rcases le_total (Real.exp (-Y)) (((1/1024) : ℚ) : ℝ) with c6 | c6
              · exact bx_c20_0 M glo ghi Y0 c6 x0 x1 hr hw
              · exact bx_c20_1 M glo ghi Y0 c6 c5 x0 x1 hr hw
            · exact bx_c20_2 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_c20_3 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_c20_4 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_c20_5 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_c20_6 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c7 | c7
    · exact bx_c20_7 M glo ghi Y0 d0 c7 x0 x1 hr hw
    · exact bx_c20_8 M glo ghi Y0 c7 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c8 | c8
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c9 | c9
      · exact bx_c20_9 M glo c9 Y0 d1 c8 x0 x1 hr hw
      · exact bx_c20_10 M c9 ghi Y0 d1 c8 x0 x1 hr hw
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c10 | c10
      · exact bx_c20_11 M glo c10 Y0 c8 d2 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/64) : ℚ) : ℝ) with c11 | c11
        · exact bx_c20_12 M c10 ghi Y0 c8 c11 x0 x1 hr hw
        · exact bx_c20_13 M c10 ghi Y0 c11 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c12 | c12
    · exact bx_c20_14 M glo c12 Y0 d2 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c13 | c13
      · exact bx_c20_15 M c12 ghi Y0 d2 c13 x0 x1 hr hw
      · exact bx_c20_16 M c12 ghi Y0 c13 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c14 | c14
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c15 | c15
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c16 | c16
        · exact bx_c20_17 M glo c14 Y0 d3 c16 x0 x1 hr hw
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c17 | c17
          · exact bx_c20_18 M glo c17 Y0 c16 c15 x0 x1 hr hw
          · exact bx_c20_19 M c17 c14 Y0 c16 c15 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c18 | c18
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c19 | c19
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c20 | c20
            · exact bx_c20_20 M glo c20 Y0 c15 c19 x0 x1 hr hw
            · exact bx_c20_21 M c20 c18 Y0 c15 c19 x0 x1 hr hw
          · exact bx_c20_22 M glo c18 Y0 c19 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c21 | c21
          · rcases le_total (Real.exp (-Y)) (((21/64) : ℚ) : ℝ) with c22 | c22
            · exact bx_c20_23 M c18 c14 Y0 c15 c22 x0 x1 hr hw
            · exact bx_c20_24 M c18 c14 Y0 c22 c21 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c23 | c23
            · exact bx_c20_25 M c18 c23 Y0 c21 d4 x0 x1 hr hw
            · exact bx_c20_26 M c23 c14 Y0 c21 d4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c24 | c24
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c25 | c25
        · exact bx_c20_27 M c14 ghi Y0 d3 c25 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c26 | c26
          · rcases le_total (Real.exp (-Y)) (((19/64) : ℚ) : ℝ) with c27 | c27
            · exact bx_c20_28 M c14 c26 Y0 c25 c27 x0 x1 hr hw
            · exact bx_c20_29 M c14 c26 Y0 c27 c24 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((19/64) : ℚ) : ℝ) with c28 | c28
            · exact bx_c20_30 M c26 ghi Y0 c25 c28 x0 x1 hr hw
            · exact bx_c20_31 M c26 ghi Y0 c28 c24 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c29 | c29
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c30 | c30
          · exact bx_c20_32 M c14 c29 Y0 c24 c30 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c31 | c31
            · exact bx_c20_33 M c14 c31 Y0 c30 d4 x0 x1 hr hw
            · exact bx_c20_34 M c31 c29 Y0 c30 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c32 | c32
          · rcases le_total (Real.exp (-Y)) (((21/64) : ℚ) : ℝ) with c33 | c33
            · exact bx_c20_35 M c29 ghi Y0 c24 c33 x0 x1 hr hw
            · exact bx_c20_36 M c29 ghi Y0 c33 c32 x0 x1 hr hw
          · exact bx_c20_37 M c29 ghi Y0 c32 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c34 | c34
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c35 | c35
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c36 | c36
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c37 | c37
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c38 | c38
            · exact bx_c20_38 M glo c38 Y0 d4 c37 x0 x1 hr hw
            · exact bx_c20_39 M c38 c36 Y0 d4 c37 x0 x1 hr hw
          · exact bx_c20_40 M glo c36 Y0 c37 c35 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c39 | c39
          · exact bx_c20_41 M c36 c34 Y0 d4 c39 x0 x1 hr hw
          · exact bx_c20_42 M c36 c34 Y0 c39 c35 x0 x1 hr hw
      · exact bx_c20_43 M glo c34 Y0 c35 d5 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c40 | c40
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c41 | c41
        · exact bx_c20_44 M c34 c41 Y0 d4 c40 x0 x1 hr hw
        · exact bx_c20_45 M c41 ghi Y0 d4 c40 x0 x1 hr hw
      · exact bx_c20_46 M c34 ghi Y0 c40 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · exact bx_c20_47 M glo ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_c20_48 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_c20_49 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_c20_50 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_r20 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_r20.msg l) : AllHolds Pg T_r20 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c5 | c5
            · exact bx_r20_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_r20_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_r20_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_r20_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_r20_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_r20_5 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · exact bx_r20_6 M glo ghi Y0 d0 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · exact bx_r20_7 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_r20_8 M glo ghi Y0 d2 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · exact bx_r20_9 M glo ghi Y0 d3 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · exact bx_r20_10 M glo ghi Y0 d4 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · exact bx_r20_11 M glo ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_r20_12 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_r20_13 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_r20_14 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_a30 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_a30.msg l) : AllHolds Pg T_a30 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c5 | c5
            · rcases le_total (Real.exp (-Y)) (((1/1024) : ℚ) : ℝ) with c6 | c6
              · exact bx_a30_0 M glo ghi Y0 c6 x0 x1 hr hw
              · exact bx_a30_1 M glo ghi Y0 c6 c5 x0 x1 hr hw
            · exact bx_a30_2 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_a30_3 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_a30_4 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_a30_5 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_a30_6 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c7 | c7
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c8 | c8
      · exact bx_a30_7 M glo ghi Y0 d0 c8 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c9 | c9
        · exact bx_a30_8 M glo ghi Y0 c8 c9 x0 x1 hr hw
        · exact bx_a30_9 M glo ghi Y0 c9 c7 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c10 | c10
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c11 | c11
        · exact bx_a30_10 M glo c11 Y0 c7 c10 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c12 | c12
          · exact bx_a30_11 M c11 ghi Y0 c7 c12 x0 x1 hr hw
          · exact bx_a30_12 M c11 ghi Y0 c12 c10 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c13 | c13
        · exact bx_a30_13 M glo c13 Y0 c10 d1 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/128) : ℚ) : ℝ) with c14 | c14
          · exact bx_a30_14 M c13 ghi Y0 c10 c14 x0 x1 hr hw
          · exact bx_a30_15 M c13 ghi Y0 c14 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c15 | c15
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c16 | c16
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c17 | c17
        · exact bx_a30_16 M glo c16 Y0 d1 c17 x0 x1 hr hw
        · exact bx_a30_17 M glo c16 Y0 c17 c15 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c18 | c18
        · exact bx_a30_18 M c16 ghi Y0 d1 c18 x0 x1 hr hw
        · exact bx_a30_19 M c16 ghi Y0 c18 c15 x0 x1 hr hw
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c19 | c19
      · exact bx_a30_20 M glo c19 Y0 c15 d2 x0 x1 hr hw
      · exact bx_a30_21 M c19 ghi Y0 c15 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c20 | c20
    · exact bx_a30_22 M glo c20 Y0 d2 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c21 | c21
      · exact bx_a30_23 M c20 ghi Y0 d2 c21 x0 x1 hr hw
      · exact bx_a30_24 M c20 ghi Y0 c21 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · exact bx_a30_25 M glo ghi Y0 d3 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · exact bx_a30_26 M glo ghi Y0 d4 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c22 | c22
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c23 | c23
      · exact bx_a30_27 M glo c23 Y0 d5 d6 x0 x1 hr hw
      · exact bx_a30_28 M c23 c22 Y0 d5 d6 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c24 | c24
      · exact bx_a30_29 M c22 ghi Y0 d5 c24 x0 x1 hr hw
      · exact bx_a30_30 M c22 ghi Y0 c24 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c25 | c25
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c26 | c26
      · rcases le_total (Real.exp (-Y)) (((11/16) : ℚ) : ℝ) with c27 | c27
        · exact bx_a30_31 M glo c26 Y0 d6 c27 x0 x1 hr hw
        · exact bx_a30_32 M glo c26 Y0 c27 d7 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/16) : ℚ) : ℝ) with c28 | c28
        · rcases le_total l (((779/400) : ℚ) : ℝ) with c29 | c29
          · exact bx_a30_33 M c26 c29 Y0 d6 c28 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((21/32) : ℚ) : ℝ) with c30 | c30
            · exact bx_a30_34 M c29 c25 Y0 d6 c30 x0 x1 hr hw
            · exact bx_a30_35 M c29 c25 Y0 c30 c28 x0 x1 hr hw
        · rcases le_total l (((779/400) : ℚ) : ℝ) with c31 | c31
          · rcases le_total (Real.exp (-Y)) (((23/32) : ℚ) : ℝ) with c32 | c32
            · exact bx_a30_36 M c26 c31 Y0 c28 c32 x0 x1 hr hw
            · exact bx_a30_37 M c26 c31 Y0 c32 d7 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((23/32) : ℚ) : ℝ) with c33 | c33
            · exact bx_a30_38 M c31 c25 Y0 c28 c33 x0 x1 hr hw
            · exact bx_a30_39 M c31 c25 Y0 c33 d7 x0 x1 hr hw
    · rcases le_total l (((457/200) : ℚ) : ℝ) with c34 | c34
      · rcases le_total (Real.exp (-Y)) (((11/16) : ℚ) : ℝ) with c35 | c35
        · exact bx_a30_40 M c25 c34 Y0 d6 c35 x0 x1 hr hw
        · exact bx_a30_41 M c25 c34 Y0 c35 d7 x0 x1 hr hw
      · exact bx_a30_42 M c34 ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c36 | c36
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c37 | c37
      · rcases le_total (Real.exp (-Y)) (((13/16) : ℚ) : ℝ) with c38 | c38
        · exact bx_a30_43 M glo c37 Y0 d7 c38 x0 x1 hr hw
        · exact bx_a30_44 M glo c37 Y0 c38 d8 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((13/16) : ℚ) : ℝ) with c39 | c39
        · rcases le_total l (((779/400) : ℚ) : ℝ) with c40 | c40
          · rcases le_total (Real.exp (-Y)) (((25/32) : ℚ) : ℝ) with c41 | c41
            · exact bx_a30_45 M c37 c40 Y0 d7 c41 x0 x1 hr hw
            · exact bx_a30_46 M c37 c40 Y0 c41 c39 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((25/32) : ℚ) : ℝ) with c42 | c42
            · exact bx_a30_47 M c40 c36 Y0 d7 c42 x0 x1 hr hw
            · exact bx_a30_48 M c40 c36 Y0 c42 c39 x0 x1 hr hw
        · exact bx_a30_49 M c37 c36 Y0 c39 d8 x0 x1 hr hw
    · rcases le_total l (((457/200) : ℚ) : ℝ) with c43 | c43
      · rcases le_total (Real.exp (-Y)) (((13/16) : ℚ) : ℝ) with c44 | c44
        · exact bx_a30_50 M c36 c43 Y0 d7 c44 x0 x1 hr hw
        · exact bx_a30_51 M c36 c43 Y0 c44 d8 x0 x1 hr hw
      · exact bx_a30_52 M c43 ghi Y0 d7 d8 x0 x1 hr hw
  rcases le_total l (((103/50) : ℚ) : ℝ) with c45 | c45
  · exact bx_a30_53 M glo c45 Y0 d8 h1 x0 x1 hr hw
  · exact bx_a30_54 M c45 ghi Y0 d8 h1 x0 x1 hr hw
theorem all_b30 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_b30.msg l) : AllHolds Pg T_b30 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c5 | c5
            · rcases le_total (Real.exp (-Y)) (((1/1024) : ℚ) : ℝ) with c6 | c6
              · exact bx_b30_0 M glo ghi Y0 c6 x0 x1 hr hw
              · exact bx_b30_1 M glo ghi Y0 c6 c5 x0 x1 hr hw
            · exact bx_b30_2 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_b30_3 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_b30_4 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_b30_5 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((3/64) : ℚ) : ℝ) with c7 | c7
      · exact bx_b30_6 M glo ghi Y0 c1 c7 x0 x1 hr hw
      · exact bx_b30_7 M glo ghi Y0 c7 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c8 | c8
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c9 | c9
      · rcases le_total (Real.exp (-Y)) (((9/128) : ℚ) : ℝ) with c10 | c10
        · exact bx_b30_8 M glo ghi Y0 d0 c10 x0 x1 hr hw
        · exact bx_b30_9 M glo ghi Y0 c10 c9 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c11 | c11
        · exact bx_b30_10 M glo ghi Y0 c9 c11 x0 x1 hr hw
        · exact bx_b30_11 M glo ghi Y0 c11 c8 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c12 | c12
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c13 | c13
        · exact bx_b30_12 M glo c13 Y0 c8 c12 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c14 | c14
          · exact bx_b30_13 M c13 ghi Y0 c8 c14 x0 x1 hr hw
          · rcases le_total l (((457/200) : ℚ) : ℝ) with c15 | c15
            · exact bx_b30_14 M c13 c15 Y0 c14 c12 x0 x1 hr hw
            · exact bx_b30_15 M c15 ghi Y0 c14 c12 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c16 | c16
        · exact bx_b30_16 M glo c16 Y0 c12 d1 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/128) : ℚ) : ℝ) with c17 | c17
          · rcases le_total l (((457/200) : ℚ) : ℝ) with c18 | c18
            · exact bx_b30_17 M c16 c18 Y0 c12 c17 x0 x1 hr hw
            · exact bx_b30_18 M c18 ghi Y0 c12 c17 x0 x1 hr hw
          · rcases le_total l (((457/200) : ℚ) : ℝ) with c19 | c19
            · exact bx_b30_19 M c16 c19 Y0 c17 d1 x0 x1 hr hw
            · exact bx_b30_20 M c19 ghi Y0 c17 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c20 | c20
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c21 | c21
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c22 | c22
        · rcases le_total (Real.exp (-Y)) (((17/128) : ℚ) : ℝ) with c23 | c23
          · exact bx_b30_21 M glo c21 Y0 d1 c23 x0 x1 hr hw
          · exact bx_b30_22 M glo c21 Y0 c23 c22 x0 x1 hr hw
        · exact bx_b30_23 M glo c21 Y0 c22 c20 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c24 | c24
        · rcases le_total (Real.exp (-Y)) (((17/128) : ℚ) : ℝ) with c25 | c25
          · exact bx_b30_24 M c21 ghi Y0 d1 c25 x0 x1 hr hw
          · exact bx_b30_25 M c21 ghi Y0 c25 c24 x0 x1 hr hw
        · exact bx_b30_26 M c21 ghi Y0 c24 c20 x0 x1 hr hw
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c26 | c26
      · exact bx_b30_27 M glo c26 Y0 c20 d2 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/64) : ℚ) : ℝ) with c27 | c27
        · exact bx_b30_28 M c26 ghi Y0 c20 c27 x0 x1 hr hw
        · exact bx_b30_29 M c26 ghi Y0 c27 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c28 | c28
    · exact bx_b30_30 M glo c28 Y0 d2 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c29 | c29
      · exact bx_b30_31 M c28 ghi Y0 d2 c29 x0 x1 hr hw
      · exact bx_b30_32 M c28 ghi Y0 c29 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c30 | c30
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c31 | c31
      · exact bx_b30_33 M glo c30 Y0 d3 c31 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c32 | c32
        · exact bx_b30_34 M glo c32 Y0 c31 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c33 | c33
          · exact bx_b30_35 M c32 c30 Y0 c31 c33 x0 x1 hr hw
          · exact bx_b30_36 M c32 c30 Y0 c33 d4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c34 | c34
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c35 | c35
        · exact bx_b30_37 M c30 ghi Y0 d3 c35 x0 x1 hr hw
        · exact bx_b30_38 M c30 ghi Y0 c35 c34 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c36 | c36
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c37 | c37
          · exact bx_b30_39 M c30 c36 Y0 c34 c37 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c38 | c38
            · rcases le_total (Real.exp (-Y)) (((23/64) : ℚ) : ℝ) with c39 | c39
              · exact bx_b30_40 M c30 c38 Y0 c37 c39 x0 x1 hr hw
              · exact bx_b30_41 M c30 c38 Y0 c39 d4 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((23/64) : ℚ) : ℝ) with c40 | c40
              · exact bx_b30_42 M c38 c36 Y0 c37 c40 x0 x1 hr hw
              · exact bx_b30_43 M c38 c36 Y0 c40 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c41 | c41
          · exact bx_b30_44 M c36 ghi Y0 c34 c41 x0 x1 hr hw
          · rcases le_total l (((959/400) : ℚ) : ℝ) with c42 | c42
            · rcases le_total (Real.exp (-Y)) (((23/64) : ℚ) : ℝ) with c43 | c43
              · exact bx_b30_45 M c36 c42 Y0 c41 c43 x0 x1 hr hw
              · exact bx_b30_46 M c36 c42 Y0 c43 d4 x0 x1 hr hw
            · exact bx_b30_47 M c42 ghi Y0 c41 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c44 | c44
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c45 | c45
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c46 | c46
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c47 | c47
          · exact bx_b30_48 M glo c46 Y0 d4 c47 x0 x1 hr hw
          · exact bx_b30_49 M glo c46 Y0 c47 c45 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c48 | c48
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c49 | c49
            · exact bx_b30_50 M c46 c49 Y0 d4 c48 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c50 | c50
              · exact bx_b30_51 M c49 c44 Y0 d4 c50 x0 x1 hr hw
              · exact bx_b30_52 M c49 c44 Y0 c50 c48 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c51 | c51
            · exact bx_b30_53 M c46 c51 Y0 c48 c45 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((27/64) : ℚ) : ℝ) with c52 | c52
              · exact bx_b30_54 M c51 c44 Y0 c48 c52 x0 x1 hr hw
              · exact bx_b30_55 M c51 c44 Y0 c52 c45 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c53 | c53
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c54 | c54
          · exact bx_b30_56 M glo c53 Y0 c45 c54 x0 x1 hr hw
          · exact bx_b30_57 M glo c53 Y0 c54 d5 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c55 | c55
          · exact bx_b30_58 M c53 c44 Y0 c45 c55 x0 x1 hr hw
          · exact bx_b30_59 M c53 c44 Y0 c55 d5 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c56 | c56
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c57 | c57
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c58 | c58
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c59 | c59
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c60 | c60
              · exact bx_b30_60 M c44 c59 Y0 d4 c60 x0 x1 hr hw
              · rcases le_total l (((1693/800) : ℚ) : ℝ) with c61 | c61
                · exact bx_b30_61 M c44 c61 Y0 c60 c58 x0 x1 hr hw
                · exact bx_b30_62 M c61 c59 Y0 c60 c58 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c62 | c62
              · rcases le_total l (((1783/800) : ℚ) : ℝ) with c63 | c63
                · exact bx_b30_63 M c59 c63 Y0 d4 c62 x0 x1 hr hw
                · exact bx_b30_64 M c63 c57 Y0 d4 c62 x0 x1 hr hw
              · exact bx_b30_65 M c59 c57 Y0 c62 c58 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c64 | c64
            · rcases le_total (Real.exp (-Y)) (((27/64) : ℚ) : ℝ) with c65 | c65
              · exact bx_b30_66 M c44 c64 Y0 c58 c65 x0 x1 hr hw
              · exact bx_b30_67 M c44 c64 Y0 c65 c56 x0 x1 hr hw
            · exact bx_b30_68 M c64 c57 Y0 c58 c56 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c66 | c66
          · rcases le_total l (((959/400) : ℚ) : ℝ) with c67 | c67
            · rcases le_total (Real.exp (-Y)) (((25/64) : ℚ) : ℝ) with c68 | c68
              · exact bx_b30_69 M c57 c67 Y0 d4 c68 x0 x1 hr hw
              · exact bx_b30_70 M c57 c67 Y0 c68 c66 x0 x1 hr hw
            · exact bx_b30_71 M c67 ghi Y0 d4 c66 x0 x1 hr hw
          · exact bx_b30_72 M c57 ghi Y0 c66 c56 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c69 | c69
        · exact bx_b30_73 M c44 c69 Y0 c56 d5 x0 x1 hr hw
        · exact bx_b30_74 M c69 ghi Y0 c56 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c70 | c70
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c71 | c71
      · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c72 | c72
        · exact bx_b30_75 M glo c71 Y0 d5 c72 x0 x1 hr hw
        · exact bx_b30_76 M glo c71 Y0 c72 d6 x0 x1 hr hw
      · exact bx_b30_77 M c71 c70 Y0 d5 d6 x0 x1 hr hw
    · exact bx_b30_78 M c70 ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_b30_79 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_b30_80 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_b30_81 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_c21 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c21.msg l) : AllHolds Pg T_c21 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c5 | c5
            · exact bx_c21_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_c21_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_c21_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_c21_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_c21_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_c21_5 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c6 | c6
    · exact bx_c21_6 M glo ghi Y0 d0 c6 x0 x1 hr hw
    · exact bx_c21_7 M glo ghi Y0 c6 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c7 | c7
    · exact bx_c21_8 M glo ghi Y0 d1 c7 x0 x1 hr hw
    · exact bx_c21_9 M glo ghi Y0 c7 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_c21_10 M glo ghi Y0 d2 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c8 | c8
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c9 | c9
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c10 | c10
        · exact bx_c21_11 M glo c8 Y0 d3 c10 x0 x1 hr hw
        · exact bx_c21_12 M glo c8 Y0 c10 c9 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c11 | c11
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c12 | c12
          · exact bx_c21_13 M glo c11 Y0 c9 c12 x0 x1 hr hw
          · exact bx_c21_14 M glo c11 Y0 c12 d4 x0 x1 hr hw
        · exact bx_c21_15 M c11 c8 Y0 c9 d4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c13 | c13
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c14 | c14
        · exact bx_c21_16 M c8 ghi Y0 d3 c14 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c15 | c15
          · exact bx_c21_17 M c8 c15 Y0 c14 c13 x0 x1 hr hw
          · exact bx_c21_18 M c15 ghi Y0 c14 c13 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c16 | c16
        · exact bx_c21_19 M c8 c16 Y0 c13 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c17 | c17
          · exact bx_c21_20 M c16 ghi Y0 c13 c17 x0 x1 hr hw
          · exact bx_c21_21 M c16 ghi Y0 c17 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c18 | c18
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c19 | c19
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c20 | c20
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c21 | c21
          · exact bx_c21_22 M glo c20 Y0 d4 c21 x0 x1 hr hw
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c22 | c22
            · exact bx_c21_23 M glo c22 Y0 c21 c19 x0 x1 hr hw
            · exact bx_c21_24 M c22 c20 Y0 c21 c19 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c23 | c23
          · exact bx_c21_25 M c20 c18 Y0 d4 c23 x0 x1 hr hw
          · exact bx_c21_26 M c20 c18 Y0 c23 c19 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c24 | c24
        · exact bx_c21_27 M glo c24 Y0 c19 d5 x0 x1 hr hw
        · exact bx_c21_28 M c24 c18 Y0 c19 d5 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c25 | c25
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c26 | c26
        · exact bx_c21_29 M c18 c26 Y0 d4 c25 x0 x1 hr hw
        · exact bx_c21_30 M c26 ghi Y0 d4 c25 x0 x1 hr hw
      · exact bx_c21_31 M c18 ghi Y0 c25 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c27 | c27
    · exact bx_c21_32 M glo c27 Y0 d5 d6 x0 x1 hr hw
    · exact bx_c21_33 M c27 ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_c21_34 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_c21_35 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_c21_36 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_r21 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_r21.msg l) : AllHolds Pg T_r21 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c5 | c5
            · exact bx_r21_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_r21_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_r21_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_r21_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_r21_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_r21_5 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · exact bx_r21_6 M glo ghi Y0 d0 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · exact bx_r21_7 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_r21_8 M glo ghi Y0 d2 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · exact bx_r21_9 M glo ghi Y0 d3 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · exact bx_r21_10 M glo ghi Y0 d4 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · exact bx_r21_11 M glo ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_r21_12 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_r21_13 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_r21_14 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_a31 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_a31.msg l) : AllHolds Pg T_a31 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c5 | c5
            · exact bx_a31_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_a31_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_a31_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_a31_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_a31_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_a31_5 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c6 | c6
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c7 | c7
      · exact bx_a31_6 M glo ghi Y0 d0 c7 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c8 | c8
        · exact bx_a31_7 M glo ghi Y0 c7 c8 x0 x1 hr hw
        · exact bx_a31_8 M glo ghi Y0 c8 c6 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c9 | c9
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c10 | c10
        · exact bx_a31_9 M glo c10 Y0 c6 c9 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c11 | c11
          · exact bx_a31_10 M c10 ghi Y0 c6 c11 x0 x1 hr hw
          · exact bx_a31_11 M c10 ghi Y0 c11 c9 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c12 | c12
        · exact bx_a31_12 M glo c12 Y0 c9 d1 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/128) : ℚ) : ℝ) with c13 | c13
          · exact bx_a31_13 M c12 ghi Y0 c9 c13 x0 x1 hr hw
          · exact bx_a31_14 M c12 ghi Y0 c13 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c14 | c14
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c15 | c15
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c16 | c16
        · exact bx_a31_15 M glo c15 Y0 d1 c16 x0 x1 hr hw
        · exact bx_a31_16 M glo c15 Y0 c16 c14 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c17 | c17
        · exact bx_a31_17 M c15 ghi Y0 d1 c17 x0 x1 hr hw
        · exact bx_a31_18 M c15 ghi Y0 c17 c14 x0 x1 hr hw
    · exact bx_a31_19 M glo ghi Y0 c14 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c18 | c18
    · exact bx_a31_20 M glo c18 Y0 d2 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c19 | c19
      · exact bx_a31_21 M c18 ghi Y0 d2 c19 x0 x1 hr hw
      · exact bx_a31_22 M c18 ghi Y0 c19 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · exact bx_a31_23 M glo ghi Y0 d3 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · exact bx_a31_24 M glo ghi Y0 d4 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · exact bx_a31_25 M glo ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_a31_26 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_a31_27 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_a31_28 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_b31 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_b31.msg l) : AllHolds Pg T_b31 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c5 | c5
            · exact bx_b31_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_b31_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_b31_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_b31_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_b31_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_b31_5 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c6 | c6
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c7 | c7
      · exact bx_b31_6 M glo ghi Y0 d0 c7 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c8 | c8
        · exact bx_b31_7 M glo ghi Y0 c7 c8 x0 x1 hr hw
        · exact bx_b31_8 M glo ghi Y0 c8 c6 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c9 | c9
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c10 | c10
        · exact bx_b31_9 M glo c10 Y0 c6 c9 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c11 | c11
          · exact bx_b31_10 M c10 ghi Y0 c6 c11 x0 x1 hr hw
          · exact bx_b31_11 M c10 ghi Y0 c11 c9 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c12 | c12
        · exact bx_b31_12 M glo c12 Y0 c9 d1 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/128) : ℚ) : ℝ) with c13 | c13
          · exact bx_b31_13 M c12 ghi Y0 c9 c13 x0 x1 hr hw
          · exact bx_b31_14 M c12 ghi Y0 c13 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c14 | c14
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c15 | c15
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c16 | c16
        · exact bx_b31_15 M glo c15 Y0 d1 c16 x0 x1 hr hw
        · exact bx_b31_16 M glo c15 Y0 c16 c14 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c17 | c17
        · exact bx_b31_17 M c15 ghi Y0 d1 c17 x0 x1 hr hw
        · exact bx_b31_18 M c15 ghi Y0 c17 c14 x0 x1 hr hw
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c18 | c18
      · exact bx_b31_19 M glo c18 Y0 c14 d2 x0 x1 hr hw
      · exact bx_b31_20 M c18 ghi Y0 c14 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c19 | c19
    · exact bx_b31_21 M glo c19 Y0 d2 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c20 | c20
      · exact bx_b31_22 M c19 ghi Y0 d2 c20 x0 x1 hr hw
      · exact bx_b31_23 M c19 ghi Y0 c20 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · exact bx_b31_24 M glo ghi Y0 d3 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · exact bx_b31_25 M glo ghi Y0 d4 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · exact bx_b31_26 M glo ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_b31_27 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_b31_28 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_b31_29 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_c23 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c23.msg l) : AllHolds Pg T_c23 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c4 | c4
          · exact bx_c23_0 M glo ghi Y0 c4 x0 x1 hr hw
          · exact bx_c23_1 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_c23_2 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_c23_3 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_c23_4 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c5 | c5
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c6 | c6
      · exact bx_c23_5 M glo ghi Y0 d0 c6 x0 x1 hr hw
      · exact bx_c23_6 M glo ghi Y0 c6 c5 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c7 | c7
      · exact bx_c23_7 M glo ghi Y0 c5 c7 x0 x1 hr hw
      · exact bx_c23_8 M glo ghi Y0 c7 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c8 | c8
    · exact bx_c23_9 M glo ghi Y0 d1 c8 x0 x1 hr hw
    · exact bx_c23_10 M glo ghi Y0 c8 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_c23_11 M glo ghi Y0 d2 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c9 | c9
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c10 | c10
      · exact bx_c23_12 M glo c9 Y0 d3 c10 x0 x1 hr hw
      · exact bx_c23_13 M glo c9 Y0 c10 d4 x0 x1 hr hw
    · exact bx_c23_14 M c9 ghi Y0 d3 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c11 | c11
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c12 | c12
      · exact bx_c23_15 M glo c11 Y0 d4 c12 x0 x1 hr hw
      · exact bx_c23_16 M glo c11 Y0 c12 d5 x0 x1 hr hw
    · exact bx_c23_17 M c11 ghi Y0 d4 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · exact bx_c23_18 M glo ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_c23_19 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_c23_20 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_c23_21 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_r23 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_r23.msg l) : AllHolds Pg T_r23 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · exact bx_r23_0 M glo ghi Y0 c3 x0 x1 hr hw
        · exact bx_r23_1 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_r23_2 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_r23_3 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · exact bx_r23_4 M glo ghi Y0 d0 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · exact bx_r23_5 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_r23_6 M glo ghi Y0 d2 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · exact bx_r23_7 M glo ghi Y0 d3 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · exact bx_r23_8 M glo ghi Y0 d4 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · exact bx_r23_9 M glo ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_r23_10 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_r23_11 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_r23_12 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_a33 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_a33.msg l) : AllHolds Pg T_a33 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · exact bx_a33_0 M glo ghi Y0 c3 x0 x1 hr hw
        · exact bx_a33_1 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_a33_2 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_a33_3 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c4 | c4
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c5 | c5
      · exact bx_a33_4 M glo ghi Y0 d0 c5 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c6 | c6
        · exact bx_a33_5 M glo ghi Y0 c5 c6 x0 x1 hr hw
        · exact bx_a33_6 M glo ghi Y0 c6 c4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c7 | c7
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c8 | c8
        · exact bx_a33_7 M glo c8 Y0 c4 c7 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c9 | c9
          · exact bx_a33_8 M c8 ghi Y0 c4 c9 x0 x1 hr hw
          · exact bx_a33_9 M c8 ghi Y0 c9 c7 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c10 | c10
        · exact bx_a33_10 M glo c10 Y0 c7 d1 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/128) : ℚ) : ℝ) with c11 | c11
          · exact bx_a33_11 M c10 ghi Y0 c7 c11 x0 x1 hr hw
          · exact bx_a33_12 M c10 ghi Y0 c11 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c12 | c12
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c13 | c13
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c14 | c14
        · exact bx_a33_13 M glo c13 Y0 d1 c14 x0 x1 hr hw
        · exact bx_a33_14 M glo c13 Y0 c14 c12 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c15 | c15
        · exact bx_a33_15 M c13 ghi Y0 d1 c15 x0 x1 hr hw
        · exact bx_a33_16 M c13 ghi Y0 c15 c12 x0 x1 hr hw
    · exact bx_a33_17 M glo ghi Y0 c12 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c16 | c16
    · exact bx_a33_18 M glo c16 Y0 d2 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c17 | c17
      · exact bx_a33_19 M c16 ghi Y0 d2 c17 x0 x1 hr hw
      · exact bx_a33_20 M c16 ghi Y0 c17 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c18 | c18
    · exact bx_a33_21 M glo c18 Y0 d3 d4 x0 x1 hr hw
    · exact bx_a33_22 M c18 ghi Y0 d3 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · exact bx_a33_23 M glo ghi Y0 d4 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · exact bx_a33_24 M glo ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_a33_25 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_a33_26 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_a33_27 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_b33 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_b33.msg l) : AllHolds Pg T_b33 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · exact bx_b33_0 M glo ghi Y0 c3 x0 x1 hr hw
        · exact bx_b33_1 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_b33_2 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_b33_3 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c4 | c4
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c5 | c5
      · exact bx_b33_4 M glo ghi Y0 d0 c5 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c6 | c6
        · exact bx_b33_5 M glo ghi Y0 c5 c6 x0 x1 hr hw
        · exact bx_b33_6 M glo ghi Y0 c6 c4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c7 | c7
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c8 | c8
        · exact bx_b33_7 M glo c8 Y0 c4 c7 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c9 | c9
          · exact bx_b33_8 M c8 ghi Y0 c4 c9 x0 x1 hr hw
          · exact bx_b33_9 M c8 ghi Y0 c9 c7 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c10 | c10
        · exact bx_b33_10 M glo c10 Y0 c7 d1 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/128) : ℚ) : ℝ) with c11 | c11
          · exact bx_b33_11 M c10 ghi Y0 c7 c11 x0 x1 hr hw
          · exact bx_b33_12 M c10 ghi Y0 c11 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c12 | c12
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c13 | c13
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c14 | c14
        · exact bx_b33_13 M glo c13 Y0 d1 c14 x0 x1 hr hw
        · exact bx_b33_14 M glo c13 Y0 c14 c12 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c15 | c15
        · exact bx_b33_15 M c13 ghi Y0 d1 c15 x0 x1 hr hw
        · exact bx_b33_16 M c13 ghi Y0 c15 c12 x0 x1 hr hw
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c16 | c16
      · exact bx_b33_17 M glo c16 Y0 c12 d2 x0 x1 hr hw
      · exact bx_b33_18 M c16 ghi Y0 c12 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c17 | c17
    · exact bx_b33_19 M glo c17 Y0 d2 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c18 | c18
      · exact bx_b33_20 M c17 ghi Y0 d2 c18 x0 x1 hr hw
      · exact bx_b33_21 M c17 ghi Y0 c18 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c19 | c19
    · exact bx_b33_22 M glo c19 Y0 d3 d4 x0 x1 hr hw
    · exact bx_b33_23 M c19 ghi Y0 d3 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · exact bx_b33_24 M glo ghi Y0 d4 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · exact bx_b33_25 M glo ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_b33_26 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_b33_27 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_b33_28 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_c24 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_c24.msg l) : AllHolds Pg T_c24 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · rcases le_total (Real.exp (-Y)) (((1/256) : ℚ) : ℝ) with c4 | c4
          · rcases le_total (Real.exp (-Y)) (((1/512) : ℚ) : ℝ) with c5 | c5
            · exact bx_c24_0 M glo ghi Y0 c5 x0 x1 hr hw
            · exact bx_c24_1 M glo ghi Y0 c5 c4 x0 x1 hr hw
          · exact bx_c24_2 M glo ghi Y0 c4 c3 x0 x1 hr hw
        · exact bx_c24_3 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_c24_4 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_c24_5 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c6 | c6
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c7 | c7
      · exact bx_c24_6 M glo ghi Y0 d0 c7 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c8 | c8
        · exact bx_c24_7 M glo ghi Y0 c7 c8 x0 x1 hr hw
        · exact bx_c24_8 M glo ghi Y0 c8 c6 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c9 | c9
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c10 | c10
        · exact bx_c24_9 M glo c10 Y0 c6 c9 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c11 | c11
          · exact bx_c24_10 M c10 ghi Y0 c6 c11 x0 x1 hr hw
          · exact bx_c24_11 M c10 ghi Y0 c11 c9 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c12 | c12
        · rcases le_total (Real.exp (-Y)) (((15/128) : ℚ) : ℝ) with c13 | c13
          · exact bx_c24_12 M glo c12 Y0 c9 c13 x0 x1 hr hw
          · exact bx_c24_13 M glo c12 Y0 c13 d1 x0 x1 hr hw
        · exact bx_c24_14 M c12 ghi Y0 c9 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c14 | c14
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c15 | c15
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c16 | c16
        · exact bx_c24_15 M glo c15 Y0 d1 c16 x0 x1 hr hw
        · exact bx_c24_16 M glo c15 Y0 c16 c14 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c17 | c17
        · exact bx_c24_17 M c15 ghi Y0 d1 c17 x0 x1 hr hw
        · exact bx_c24_18 M c15 ghi Y0 c17 c14 x0 x1 hr hw
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c18 | c18
      · rcases le_total (Real.exp (-Y)) (((11/64) : ℚ) : ℝ) with c19 | c19
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c20 | c20
          · exact bx_c24_19 M glo c20 Y0 c14 c19 x0 x1 hr hw
          · exact bx_c24_20 M c20 c18 Y0 c14 c19 x0 x1 hr hw
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c21 | c21
          · exact bx_c24_21 M glo c21 Y0 c19 d2 x0 x1 hr hw
          · exact bx_c24_22 M c21 c18 Y0 c19 d2 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/64) : ℚ) : ℝ) with c22 | c22
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c23 | c23
          · exact bx_c24_23 M c18 c23 Y0 c14 c22 x0 x1 hr hw
          · exact bx_c24_24 M c23 ghi Y0 c14 c22 x0 x1 hr hw
        · exact bx_c24_25 M c18 ghi Y0 c22 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c24 | c24
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c25 | c25
      · rcases le_total (Real.exp (-Y)) (((13/64) : ℚ) : ℝ) with c26 | c26
        · exact bx_c24_26 M glo c24 Y0 d2 c26 x0 x1 hr hw
        · exact bx_c24_27 M glo c24 Y0 c26 c25 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c27 | c27
        · exact bx_c24_28 M glo c27 Y0 c25 d3 x0 x1 hr hw
        · exact bx_c24_29 M c27 c24 Y0 c25 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c28 | c28
      · rcases le_total (Real.exp (-Y)) (((13/64) : ℚ) : ℝ) with c29 | c29
        · exact bx_c24_30 M c24 ghi Y0 d2 c29 x0 x1 hr hw
        · exact bx_c24_31 M c24 ghi Y0 c29 c28 x0 x1 hr hw
      · exact bx_c24_32 M c24 ghi Y0 c28 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c30 | c30
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c31 | c31
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c32 | c32
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c33 | c33
          · exact bx_c24_33 M glo c33 Y0 d3 c32 x0 x1 hr hw
          · exact bx_c24_34 M c33 c30 Y0 d3 c32 x0 x1 hr hw
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c34 | c34
          · rcases le_total (Real.exp (-Y)) (((19/64) : ℚ) : ℝ) with c35 | c35
            · exact bx_c24_35 M glo c34 Y0 c32 c35 x0 x1 hr hw
            · exact bx_c24_36 M glo c34 Y0 c35 c31 x0 x1 hr hw
          · exact bx_c24_37 M c34 c30 Y0 c32 c31 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c36 | c36
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c37 | c37
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c38 | c38
            · exact bx_c24_38 M glo c38 Y0 c31 c37 x0 x1 hr hw
            · exact bx_c24_39 M c38 c36 Y0 c31 c37 x0 x1 hr hw
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c39 | c39
            · exact bx_c24_40 M glo c39 Y0 c37 d4 x0 x1 hr hw
            · exact bx_c24_41 M c39 c36 Y0 c37 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c40 | c40
          · exact bx_c24_42 M c36 c30 Y0 c31 c40 x0 x1 hr hw
          · exact bx_c24_43 M c36 c30 Y0 c40 d4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c41 | c41
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c42 | c42
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c43 | c43
          · exact bx_c24_44 M c30 c43 Y0 d3 c42 x0 x1 hr hw
          · exact bx_c24_45 M c43 ghi Y0 d3 c42 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c44 | c44
          · exact bx_c24_46 M c30 c44 Y0 c42 c41 x0 x1 hr hw
          · exact bx_c24_47 M c44 ghi Y0 c42 c41 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c45 | c45
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c46 | c46
          · exact bx_c24_48 M c30 c45 Y0 c41 c46 x0 x1 hr hw
          · exact bx_c24_49 M c30 c45 Y0 c46 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c47 | c47
          · rcases le_total (Real.exp (-Y)) (((21/64) : ℚ) : ℝ) with c48 | c48
            · exact bx_c24_50 M c45 ghi Y0 c41 c48 x0 x1 hr hw
            · exact bx_c24_51 M c45 ghi Y0 c48 c47 x0 x1 hr hw
          · rcases le_total l (((959/400) : ℚ) : ℝ) with c49 | c49
            · exact bx_c24_52 M c45 c49 Y0 c47 d4 x0 x1 hr hw
            · exact bx_c24_53 M c49 ghi Y0 c47 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c50 | c50
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c51 | c51
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c52 | c52
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c53 | c53
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c54 | c54
            · exact bx_c24_54 M glo c54 Y0 d4 c53 x0 x1 hr hw
            · exact bx_c24_55 M c54 c52 Y0 d4 c53 x0 x1 hr hw
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c55 | c55
            · exact bx_c24_56 M glo c55 Y0 c53 c51 x0 x1 hr hw
            · exact bx_c24_57 M c55 c52 Y0 c53 c51 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c56 | c56
          · exact bx_c24_58 M c52 c50 Y0 d4 c56 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c57 | c57
            · exact bx_c24_59 M c52 c57 Y0 c56 c51 x0 x1 hr hw
            · exact bx_c24_60 M c57 c50 Y0 c56 c51 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c58 | c58
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c59 | c59
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c60 | c60
            · exact bx_c24_61 M glo c60 Y0 c51 c59 x0 x1 hr hw
            · exact bx_c24_62 M c60 c58 Y0 c51 c59 x0 x1 hr hw
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c61 | c61
            · exact bx_c24_63 M glo c61 Y0 c59 d5 x0 x1 hr hw
            · exact bx_c24_64 M c61 c58 Y0 c59 d5 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c62 | c62
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c63 | c63
            · exact bx_c24_65 M c58 c63 Y0 c51 c62 x0 x1 hr hw
            · exact bx_c24_66 M c63 c50 Y0 c51 c62 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c64 | c64
            · exact bx_c24_67 M c58 c64 Y0 c62 d5 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((31/64) : ℚ) : ℝ) with c65 | c65
              · exact bx_c24_68 M c64 c50 Y0 c62 c65 x0 x1 hr hw
              · exact bx_c24_69 M c64 c50 Y0 c65 d5 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c66 | c66
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c67 | c67
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c68 | c68
          · exact bx_c24_70 M c50 c67 Y0 d4 c68 x0 x1 hr hw
          · exact bx_c24_71 M c50 c67 Y0 c68 c66 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c69 | c69
          · exact bx_c24_72 M c67 ghi Y0 d4 c69 x0 x1 hr hw
          · exact bx_c24_73 M c67 ghi Y0 c69 c66 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c70 | c70
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c71 | c71
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c72 | c72
            · rcases le_total (Real.exp (-Y)) (((29/64) : ℚ) : ℝ) with c73 | c73
              · exact bx_c24_74 M c50 c72 Y0 c66 c73 x0 x1 hr hw
              · exact bx_c24_75 M c50 c72 Y0 c73 c71 x0 x1 hr hw
            · exact bx_c24_76 M c72 c70 Y0 c66 c71 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c74 | c74
            · rcases le_total (Real.exp (-Y)) (((31/64) : ℚ) : ℝ) with c75 | c75
              · exact bx_c24_77 M c50 c74 Y0 c71 c75 x0 x1 hr hw
              · exact bx_c24_78 M c50 c74 Y0 c75 d5 x0 x1 hr hw
            · exact bx_c24_79 M c74 c70 Y0 c71 d5 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c76 | c76
          · exact bx_c24_80 M c70 ghi Y0 c66 c76 x0 x1 hr hw
          · exact bx_c24_81 M c70 ghi Y0 c76 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c77 | c77
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c78 | c78
      · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c79 | c79
        · rcases le_total l (((689/400) : ℚ) : ℝ) with c80 | c80
          · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c81 | c81
            · exact bx_c24_82 M glo c80 Y0 d5 c81 x0 x1 hr hw
            · exact bx_c24_83 M glo c80 Y0 c81 c79 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c82 | c82
            · exact bx_c24_84 M c80 c78 Y0 d5 c82 x0 x1 hr hw
            · exact bx_c24_85 M c80 c78 Y0 c82 c79 x0 x1 hr hw
        · exact bx_c24_86 M glo c78 Y0 c79 d6 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c83 | c83
        · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c84 | c84
          · exact bx_c24_87 M c78 c77 Y0 d5 c84 x0 x1 hr hw
          · exact bx_c24_88 M c78 c77 Y0 c84 c83 x0 x1 hr hw
        · exact bx_c24_89 M c78 c77 Y0 c83 d6 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c85 | c85
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c86 | c86
        · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c87 | c87
          · exact bx_c24_90 M c77 c86 Y0 d5 c87 x0 x1 hr hw
          · exact bx_c24_91 M c77 c86 Y0 c87 c85 x0 x1 hr hw
        · exact bx_c24_92 M c86 ghi Y0 d5 c85 x0 x1 hr hw
      · exact bx_c24_93 M c77 ghi Y0 c85 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_c24_94 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_c24_95 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_c24_96 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_r24 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_r24.msg l) : AllHolds Pg T_r24 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · exact bx_r24_0 M glo ghi Y0 c3 x0 x1 hr hw
        · exact bx_r24_1 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_r24_2 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_r24_3 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · exact bx_r24_4 M glo ghi Y0 d0 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · exact bx_r24_5 M glo ghi Y0 d1 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · exact bx_r24_6 M glo ghi Y0 d2 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · exact bx_r24_7 M glo ghi Y0 d3 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · exact bx_r24_8 M glo ghi Y0 d4 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · exact bx_r24_9 M glo ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_r24_10 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_r24_11 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_r24_12 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_a34 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_a34.msg l) : AllHolds Pg T_a34 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · exact bx_a34_0 M glo ghi Y0 c3 x0 x1 hr hw
        · exact bx_a34_1 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_a34_2 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_a34_3 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c4 | c4
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c5 | c5
      · exact bx_a34_4 M glo ghi Y0 d0 c5 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c6 | c6
        · exact bx_a34_5 M glo ghi Y0 c5 c6 x0 x1 hr hw
        · exact bx_a34_6 M glo ghi Y0 c6 c4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c7 | c7
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c8 | c8
        · exact bx_a34_7 M glo c8 Y0 c4 c7 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c9 | c9
          · exact bx_a34_8 M c8 ghi Y0 c4 c9 x0 x1 hr hw
          · exact bx_a34_9 M c8 ghi Y0 c9 c7 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c10 | c10
        · exact bx_a34_10 M glo c10 Y0 c7 d1 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/128) : ℚ) : ℝ) with c11 | c11
          · exact bx_a34_11 M c10 ghi Y0 c7 c11 x0 x1 hr hw
          · exact bx_a34_12 M c10 ghi Y0 c11 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c12 | c12
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c13 | c13
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c14 | c14
        · exact bx_a34_13 M glo c13 Y0 d1 c14 x0 x1 hr hw
        · exact bx_a34_14 M glo c13 Y0 c14 c12 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c15 | c15
        · exact bx_a34_15 M c13 ghi Y0 d1 c15 x0 x1 hr hw
        · exact bx_a34_16 M c13 ghi Y0 c15 c12 x0 x1 hr hw
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c16 | c16
      · exact bx_a34_17 M glo c16 Y0 c12 d2 x0 x1 hr hw
      · exact bx_a34_18 M c16 ghi Y0 c12 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c17 | c17
    · exact bx_a34_19 M glo c17 Y0 d2 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c18 | c18
      · exact bx_a34_20 M c17 ghi Y0 d2 c18 x0 x1 hr hw
      · exact bx_a34_21 M c17 ghi Y0 c18 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c19 | c19
    · exact bx_a34_22 M glo c19 Y0 d3 d4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c20 | c20
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c21 | c21
        · exact bx_a34_23 M c19 ghi Y0 d3 c21 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c22 | c22
          · exact bx_a34_24 M c19 c22 Y0 c21 c20 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((19/64) : ℚ) : ℝ) with c23 | c23
            · exact bx_a34_25 M c22 ghi Y0 c21 c23 x0 x1 hr hw
            · exact bx_a34_26 M c22 ghi Y0 c23 c20 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c24 | c24
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c25 | c25
          · exact bx_a34_27 M c19 c24 Y0 c20 c25 x0 x1 hr hw
          · exact bx_a34_28 M c19 c24 Y0 c25 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c26 | c26
          · rcases le_total (Real.exp (-Y)) (((21/64) : ℚ) : ℝ) with c27 | c27
            · exact bx_a34_29 M c24 ghi Y0 c20 c27 x0 x1 hr hw
            · exact bx_a34_30 M c24 ghi Y0 c27 c26 x0 x1 hr hw
          · exact bx_a34_31 M c24 ghi Y0 c26 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c28 | c28
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c29 | c29
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c30 | c30
        · exact bx_a34_32 M glo c30 Y0 d4 c29 x0 x1 hr hw
        · exact bx_a34_33 M c30 c28 Y0 d4 c29 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c31 | c31
        · exact bx_a34_34 M glo c31 Y0 c29 d5 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c32 | c32
          · exact bx_a34_35 M c31 c28 Y0 c29 c32 x0 x1 hr hw
          · exact bx_a34_36 M c31 c28 Y0 c32 d5 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c33 | c33
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c34 | c34
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c35 | c35
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c36 | c36
            · exact bx_a34_37 M c28 c36 Y0 d4 c35 x0 x1 hr hw
            · exact bx_a34_38 M c36 c34 Y0 d4 c35 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c37 | c37
            · exact bx_a34_39 M c28 c37 Y0 c35 c33 x0 x1 hr hw
            · exact bx_a34_40 M c37 c34 Y0 c35 c33 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c38 | c38
          · exact bx_a34_41 M c34 ghi Y0 d4 c38 x0 x1 hr hw
          · rcases le_total l (((959/400) : ℚ) : ℝ) with c39 | c39
            · exact bx_a34_42 M c34 c39 Y0 c38 c33 x0 x1 hr hw
            · exact bx_a34_43 M c39 ghi Y0 c38 c33 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c40 | c40
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c41 | c41
          · exact bx_a34_44 M c28 c40 Y0 c33 c41 x0 x1 hr hw
          · exact bx_a34_45 M c28 c40 Y0 c41 d5 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c42 | c42
          · rcases le_total l (((959/400) : ℚ) : ℝ) with c43 | c43
            · exact bx_a34_46 M c40 c43 Y0 c33 c42 x0 x1 hr hw
            · exact bx_a34_47 M c43 ghi Y0 c33 c42 x0 x1 hr hw
          · exact bx_a34_48 M c40 ghi Y0 c42 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c44 | c44
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c45 | c45
      · exact bx_a34_49 M glo c45 Y0 d5 d6 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c46 | c46
        · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c47 | c47
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c48 | c48
            · exact bx_a34_50 M c45 c48 Y0 d5 c47 x0 x1 hr hw
            · exact bx_a34_51 M c48 c44 Y0 d5 c47 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c49 | c49
            · exact bx_a34_52 M c45 c49 Y0 c47 c46 x0 x1 hr hw
            · exact bx_a34_53 M c49 c44 Y0 c47 c46 x0 x1 hr hw
        · rcases le_total l (((779/400) : ℚ) : ℝ) with c50 | c50
          · exact bx_a34_54 M c45 c50 Y0 c46 d6 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((19/32) : ℚ) : ℝ) with c51 | c51
            · exact bx_a34_55 M c50 c44 Y0 c46 c51 x0 x1 hr hw
            · exact bx_a34_56 M c50 c44 Y0 c51 d6 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c52 | c52
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c53 | c53
        · rcases le_total (Real.exp (-Y)) (((17/32) : ℚ) : ℝ) with c54 | c54
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c55 | c55
            · exact bx_a34_57 M c44 c55 Y0 d5 c54 x0 x1 hr hw
            · exact bx_a34_58 M c55 c53 Y0 d5 c54 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c56 | c56
            · exact bx_a34_59 M c44 c56 Y0 c54 c52 x0 x1 hr hw
            · exact bx_a34_60 M c56 c53 Y0 c54 c52 x0 x1 hr hw
        · exact bx_a34_61 M c53 ghi Y0 d5 c52 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c57 | c57
        · rcases le_total (Real.exp (-Y)) (((19/32) : ℚ) : ℝ) with c58 | c58
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c59 | c59
            · exact bx_a34_62 M c44 c59 Y0 c52 c58 x0 x1 hr hw
            · exact bx_a34_63 M c59 c57 Y0 c52 c58 x0 x1 hr hw
          · rcases le_total l (((869/400) : ℚ) : ℝ) with c60 | c60
            · exact bx_a34_64 M c44 c60 Y0 c58 d6 x0 x1 hr hw
            · exact bx_a34_65 M c60 c57 Y0 c58 d6 x0 x1 hr hw
        · exact bx_a34_66 M c57 ghi Y0 c52 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c61 | c61
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c62 | c62
      · exact bx_a34_67 M glo c62 Y0 d6 d7 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/16) : ℚ) : ℝ) with c63 | c63
        · rcases le_total l (((779/400) : ℚ) : ℝ) with c64 | c64
          · exact bx_a34_68 M c62 c64 Y0 d6 c63 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((21/32) : ℚ) : ℝ) with c65 | c65
            · exact bx_a34_69 M c64 c61 Y0 d6 c65 x0 x1 hr hw
            · exact bx_a34_70 M c64 c61 Y0 c65 c63 x0 x1 hr hw
        · rcases le_total l (((779/400) : ℚ) : ℝ) with c66 | c66
          · exact bx_a34_71 M c62 c66 Y0 c63 d7 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((23/32) : ℚ) : ℝ) with c67 | c67
            · exact bx_a34_72 M c66 c61 Y0 c63 c67 x0 x1 hr hw
            · exact bx_a34_73 M c66 c61 Y0 c67 d7 x0 x1 hr hw
    · rcases le_total l (((457/200) : ℚ) : ℝ) with c68 | c68
      · rcases le_total (Real.exp (-Y)) (((11/16) : ℚ) : ℝ) with c69 | c69
        · rcases le_total l (((869/400) : ℚ) : ℝ) with c70 | c70
          · rcases le_total (Real.exp (-Y)) (((21/32) : ℚ) : ℝ) with c71 | c71
            · exact bx_a34_74 M c61 c70 Y0 d6 c71 x0 x1 hr hw
            · exact bx_a34_75 M c61 c70 Y0 c71 c69 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((21/32) : ℚ) : ℝ) with c72 | c72
            · exact bx_a34_76 M c70 c68 Y0 d6 c72 x0 x1 hr hw
            · exact bx_a34_77 M c70 c68 Y0 c72 c69 x0 x1 hr hw
        · rcases le_total l (((869/400) : ℚ) : ℝ) with c73 | c73
          · rcases le_total (Real.exp (-Y)) (((23/32) : ℚ) : ℝ) with c74 | c74
            · exact bx_a34_78 M c61 c73 Y0 c69 c74 x0 x1 hr hw
            · exact bx_a34_79 M c61 c73 Y0 c74 d7 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((23/32) : ℚ) : ℝ) with c75 | c75
            · exact bx_a34_80 M c73 c68 Y0 c69 c75 x0 x1 hr hw
            · exact bx_a34_81 M c73 c68 Y0 c75 d7 x0 x1 hr hw
      · exact bx_a34_82 M c68 ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c76 | c76
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c77 | c77
      · exact bx_a34_83 M glo c77 Y0 d7 d8 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((13/16) : ℚ) : ℝ) with c78 | c78
        · exact bx_a34_84 M c77 c76 Y0 d7 c78 x0 x1 hr hw
        · exact bx_a34_85 M c77 c76 Y0 c78 d8 x0 x1 hr hw
    · rcases le_total l (((457/200) : ℚ) : ℝ) with c79 | c79
      · rcases le_total (Real.exp (-Y)) (((13/16) : ℚ) : ℝ) with c80 | c80
        · exact bx_a34_86 M c76 c79 Y0 d7 c80 x0 x1 hr hw
        · exact bx_a34_87 M c76 c79 Y0 c80 d8 x0 x1 hr hw
      · exact bx_a34_88 M c79 ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_a34_89 M glo ghi Y0 d8 h1 x0 x1 hr hw
theorem all_b34 (M : ∀ l : ℝ, (Pg.lo:ℝ) ≤ l → l ≤ (Pg.hi:ℝ) → MsgOk T_b34.msg l) : AllHolds Pg T_b34 := by
  intro l Y x w1 w2 lo hi Y0 x0 x1 hr hw
  replace M := M l lo hi
  have h1 : Real.exp (-Y) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have glo : (((161/100) : ℚ) : ℝ) ≤ l := lo
  have ghi : l ≤ (((251/100) : ℚ) : ℝ) := hi
  rcases le_total (Real.exp (-Y)) (((1/16) : ℚ) : ℝ) with d0 | d0
  · rcases le_total (Real.exp (-Y)) (((1/32) : ℚ) : ℝ) with c1 | c1
    · rcases le_total (Real.exp (-Y)) (((1/64) : ℚ) : ℝ) with c2 | c2
      · rcases le_total (Real.exp (-Y)) (((1/128) : ℚ) : ℝ) with c3 | c3
        · exact bx_b34_0 M glo ghi Y0 c3 x0 x1 hr hw
        · exact bx_b34_1 M glo ghi Y0 c3 c2 x0 x1 hr hw
      · exact bx_b34_2 M glo ghi Y0 c2 c1 x0 x1 hr hw
    · exact bx_b34_3 M glo ghi Y0 c1 d0 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/8) : ℚ) : ℝ) with d1 | d1
  · rcases le_total (Real.exp (-Y)) (((3/32) : ℚ) : ℝ) with c4 | c4
    · rcases le_total (Real.exp (-Y)) (((5/64) : ℚ) : ℝ) with c5 | c5
      · exact bx_b34_4 M glo ghi Y0 d0 c5 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/128) : ℚ) : ℝ) with c6 | c6
        · exact bx_b34_5 M glo ghi Y0 c5 c6 x0 x1 hr hw
        · exact bx_b34_6 M glo ghi Y0 c6 c4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/64) : ℚ) : ℝ) with c7 | c7
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c8 | c8
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c9 | c9
          · exact bx_b34_7 M glo c8 Y0 c4 c9 x0 x1 hr hw
          · exact bx_b34_8 M glo c8 Y0 c9 c7 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/128) : ℚ) : ℝ) with c10 | c10
          · exact bx_b34_9 M c8 ghi Y0 c4 c10 x0 x1 hr hw
          · exact bx_b34_10 M c8 ghi Y0 c10 c7 x0 x1 hr hw
      · rcases le_total l (((103/50) : ℚ) : ℝ) with c11 | c11
        · exact bx_b34_11 M glo c11 Y0 c7 d1 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/128) : ℚ) : ℝ) with c12 | c12
          · rcases le_total l (((457/200) : ℚ) : ℝ) with c13 | c13
            · exact bx_b34_12 M c11 c13 Y0 c7 c12 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((29/256) : ℚ) : ℝ) with c14 | c14
              · exact bx_b34_13 M c13 ghi Y0 c7 c14 x0 x1 hr hw
              · exact bx_b34_14 M c13 ghi Y0 c14 c12 x0 x1 hr hw
          · rcases le_total l (((457/200) : ℚ) : ℝ) with c15 | c15
            · exact bx_b34_15 M c11 c15 Y0 c12 d1 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((31/256) : ℚ) : ℝ) with c16 | c16
              · exact bx_b34_16 M c15 ghi Y0 c12 c16 x0 x1 hr hw
              · exact bx_b34_17 M c15 ghi Y0 c16 d1 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/16) : ℚ) : ℝ) with d2 | d2
  · rcases le_total (Real.exp (-Y)) (((5/32) : ℚ) : ℝ) with c17 | c17
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c18 | c18
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c19 | c19
        · exact bx_b34_18 M glo c18 Y0 d1 c19 x0 x1 hr hw
        · exact bx_b34_19 M glo c18 Y0 c19 c17 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((9/64) : ℚ) : ℝ) with c20 | c20
        · rcases le_total (Real.exp (-Y)) (((17/128) : ℚ) : ℝ) with c21 | c21
          · rcases le_total l (((457/200) : ℚ) : ℝ) with c22 | c22
            · exact bx_b34_20 M c18 c22 Y0 d1 c21 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((33/256) : ℚ) : ℝ) with c23 | c23
              · exact bx_b34_21 M c22 ghi Y0 d1 c23 x0 x1 hr hw
              · exact bx_b34_22 M c22 ghi Y0 c23 c21 x0 x1 hr hw
          · rcases le_total l (((457/200) : ℚ) : ℝ) with c24 | c24
            · exact bx_b34_23 M c18 c24 Y0 c21 c20 x0 x1 hr hw
            · rcases le_total (Real.exp (-Y)) (((35/256) : ℚ) : ℝ) with c25 | c25
              · exact bx_b34_24 M c24 ghi Y0 c21 c25 x0 x1 hr hw
              · exact bx_b34_25 M c24 ghi Y0 c25 c20 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c26 | c26
          · exact bx_b34_26 M c18 c26 Y0 c20 c17 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((19/128) : ℚ) : ℝ) with c27 | c27
            · rcases le_total (Real.exp (-Y)) (((37/256) : ℚ) : ℝ) with c28 | c28
              · exact bx_b34_27 M c26 ghi Y0 c20 c28 x0 x1 hr hw
              · exact bx_b34_28 M c26 ghi Y0 c28 c27 x0 x1 hr hw
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c29 | c29
              · exact bx_b34_29 M c26 c29 Y0 c27 c17 x0 x1 hr hw
              · rcases le_total (Real.exp (-Y)) (((39/256) : ℚ) : ℝ) with c30 | c30
                · exact bx_b34_30 M c29 ghi Y0 c27 c30 x0 x1 hr hw
                · exact bx_b34_31 M c29 ghi Y0 c30 c17 x0 x1 hr hw
    · rcases le_total l (((103/50) : ℚ) : ℝ) with c31 | c31
      · exact bx_b34_32 M glo c31 Y0 c17 d2 x0 x1 hr hw
      · rcases le_total (Real.exp (-Y)) (((11/64) : ℚ) : ℝ) with c32 | c32
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c33 | c33
          · exact bx_b34_33 M c31 c33 Y0 c17 c32 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((21/128) : ℚ) : ℝ) with c34 | c34
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c35 | c35
              · exact bx_b34_34 M c33 c35 Y0 c17 c34 x0 x1 hr hw
              · rcases le_total (Real.exp (-Y)) (((41/256) : ℚ) : ℝ) with c36 | c36
                · exact bx_b34_35 M c35 ghi Y0 c17 c36 x0 x1 hr hw
                · exact bx_b34_36 M c35 ghi Y0 c36 c34 x0 x1 hr hw
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c37 | c37
              · exact bx_b34_37 M c33 c37 Y0 c34 c32 x0 x1 hr hw
              · rcases le_total (Real.exp (-Y)) (((43/256) : ℚ) : ℝ) with c38 | c38
                · exact bx_b34_38 M c37 ghi Y0 c34 c38 x0 x1 hr hw
                · exact bx_b34_39 M c37 ghi Y0 c38 c32 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c39 | c39
          · exact bx_b34_40 M c31 c39 Y0 c32 d2 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((23/128) : ℚ) : ℝ) with c40 | c40
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c41 | c41
              · exact bx_b34_41 M c39 c41 Y0 c32 c40 x0 x1 hr hw
              · exact bx_b34_42 M c41 ghi Y0 c32 c40 x0 x1 hr hw
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c42 | c42
              · exact bx_b34_43 M c39 c42 Y0 c40 d2 x0 x1 hr hw
              · rcases le_total (Real.exp (-Y)) (((47/256) : ℚ) : ℝ) with c43 | c43
                · exact bx_b34_44 M c42 ghi Y0 c40 c43 x0 x1 hr hw
                · exact bx_b34_45 M c42 ghi Y0 c43 d2 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/4) : ℚ) : ℝ) with d3 | d3
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c44 | c44
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c45 | c45
      · exact bx_b34_46 M glo c44 Y0 d2 c45 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c46 | c46
        · exact bx_b34_47 M glo c46 Y0 c45 d3 x0 x1 hr hw
        · exact bx_b34_48 M c46 c44 Y0 c45 d3 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/32) : ℚ) : ℝ) with c47 | c47
      · rcases le_total (Real.exp (-Y)) (((13/64) : ℚ) : ℝ) with c48 | c48
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c49 | c49
          · exact bx_b34_49 M c44 c49 Y0 d2 c48 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((25/128) : ℚ) : ℝ) with c50 | c50
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c51 | c51
              · exact bx_b34_50 M c49 c51 Y0 d2 c50 x0 x1 hr hw
              · rcases le_total (Real.exp (-Y)) (((49/256) : ℚ) : ℝ) with c52 | c52
                · exact bx_b34_51 M c51 ghi Y0 d2 c52 x0 x1 hr hw
                · exact bx_b34_52 M c51 ghi Y0 c52 c50 x0 x1 hr hw
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c53 | c53
              · exact bx_b34_53 M c49 c53 Y0 c50 c48 x0 x1 hr hw
              · rcases le_total (Real.exp (-Y)) (((51/256) : ℚ) : ℝ) with c54 | c54
                · exact bx_b34_54 M c53 ghi Y0 c50 c54 x0 x1 hr hw
                · exact bx_b34_55 M c53 ghi Y0 c54 c48 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c55 | c55
          · exact bx_b34_56 M c44 c55 Y0 c48 c47 x0 x1 hr hw
          · rcases le_total (Real.exp (-Y)) (((27/128) : ℚ) : ℝ) with c56 | c56
            · rcases le_total l (((959/400) : ℚ) : ℝ) with c57 | c57
              · exact bx_b34_57 M c55 c57 Y0 c48 c56 x0 x1 hr hw
              · exact bx_b34_58 M c57 ghi Y0 c48 c56 x0 x1 hr hw
            · exact bx_b34_59 M c55 ghi Y0 c56 c47 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c58 | c58
        · exact bx_b34_60 M c44 c58 Y0 c47 d3 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/64) : ℚ) : ℝ) with c59 | c59
          · rcases le_total (Real.exp (-Y)) (((29/128) : ℚ) : ℝ) with c60 | c60
            · exact bx_b34_61 M c58 ghi Y0 c47 c60 x0 x1 hr hw
            · exact bx_b34_62 M c58 ghi Y0 c60 c59 x0 x1 hr hw
          · exact bx_b34_63 M c58 ghi Y0 c59 d3 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/8) : ℚ) : ℝ) with d4 | d4
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c61 | c61
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c62 | c62
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c63 | c63
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c64 | c64
          · rcases le_total (Real.exp (-Y)) (((17/64) : ℚ) : ℝ) with c65 | c65
            · exact bx_b34_64 M glo c64 Y0 d3 c65 x0 x1 hr hw
            · exact bx_b34_65 M glo c64 Y0 c65 c63 x0 x1 hr hw
          · exact bx_b34_66 M c64 c61 Y0 d3 c63 x0 x1 hr hw
        · rcases le_total l (((367/200) : ℚ) : ℝ) with c66 | c66
          · rcases le_total (Real.exp (-Y)) (((19/64) : ℚ) : ℝ) with c67 | c67
            · exact bx_b34_67 M glo c66 Y0 c63 c67 x0 x1 hr hw
            · exact bx_b34_68 M glo c66 Y0 c67 c62 x0 x1 hr hw
          · exact bx_b34_69 M c66 c61 Y0 c63 c62 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c68 | c68
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c69 | c69
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c70 | c70
            · exact bx_b34_70 M glo c70 Y0 c62 c69 x0 x1 hr hw
            · exact bx_b34_71 M c70 c68 Y0 c62 c69 x0 x1 hr hw
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c71 | c71
            · exact bx_b34_72 M glo c71 Y0 c69 d4 x0 x1 hr hw
            · exact bx_b34_73 M c71 c68 Y0 c69 d4 x0 x1 hr hw
        · exact bx_b34_74 M c68 c61 Y0 c62 d4 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((5/16) : ℚ) : ℝ) with c72 | c72
      · rcases le_total (Real.exp (-Y)) (((9/32) : ℚ) : ℝ) with c73 | c73
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c74 | c74
          · exact bx_b34_75 M c61 c74 Y0 d3 c73 x0 x1 hr hw
          · exact bx_b34_76 M c74 ghi Y0 d3 c73 x0 x1 hr hw
        · rcases le_total l (((457/200) : ℚ) : ℝ) with c75 | c75
          · exact bx_b34_77 M c61 c75 Y0 c73 c72 x0 x1 hr hw
          · exact bx_b34_78 M c75 ghi Y0 c73 c72 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c76 | c76
        · exact bx_b34_79 M c61 c76 Y0 c72 d4 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((11/32) : ℚ) : ℝ) with c77 | c77
          · exact bx_b34_80 M c76 ghi Y0 c72 c77 x0 x1 hr hw
          · exact bx_b34_81 M c76 ghi Y0 c77 d4 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((1/2) : ℚ) : ℝ) with d5 | d5
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c78 | c78
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c79 | c79
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c80 | c80
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c81 | c81
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c82 | c82
            · exact bx_b34_82 M glo c82 Y0 d4 c81 x0 x1 hr hw
            · exact bx_b34_83 M c82 c80 Y0 d4 c81 x0 x1 hr hw
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c83 | c83
            · exact bx_b34_84 M glo c83 Y0 c81 c79 x0 x1 hr hw
            · exact bx_b34_85 M c83 c80 Y0 c81 c79 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c84 | c84
          · exact bx_b34_86 M c80 c78 Y0 d4 c84 x0 x1 hr hw
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c85 | c85
            · exact bx_b34_87 M c80 c85 Y0 c84 c79 x0 x1 hr hw
            · exact bx_b34_88 M c85 c78 Y0 c84 c79 x0 x1 hr hw
      · rcases le_total l (((367/200) : ℚ) : ℝ) with c86 | c86
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c87 | c87
          · rcases le_total l (((689/400) : ℚ) : ℝ) with c88 | c88
            · exact bx_b34_89 M glo c88 Y0 c79 c87 x0 x1 hr hw
            · exact bx_b34_90 M c88 c86 Y0 c79 c87 x0 x1 hr hw
          · exact bx_b34_91 M glo c86 Y0 c87 d5 x0 x1 hr hw
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c89 | c89
          · rcases le_total l (((779/400) : ℚ) : ℝ) with c90 | c90
            · exact bx_b34_92 M c86 c90 Y0 c79 c89 x0 x1 hr hw
            · exact bx_b34_93 M c90 c78 Y0 c79 c89 x0 x1 hr hw
          · exact bx_b34_94 M c86 c78 Y0 c89 d5 x0 x1 hr hw
    · rcases le_total (Real.exp (-Y)) (((7/16) : ℚ) : ℝ) with c91 | c91
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c92 | c92
        · rcases le_total (Real.exp (-Y)) (((13/32) : ℚ) : ℝ) with c93 | c93
          · exact bx_b34_95 M c78 c92 Y0 d4 c93 x0 x1 hr hw
          · exact bx_b34_96 M c78 c92 Y0 c93 c91 x0 x1 hr hw
        · exact bx_b34_97 M c92 ghi Y0 d4 c91 x0 x1 hr hw
      · rcases le_total l (((457/200) : ℚ) : ℝ) with c94 | c94
        · rcases le_total (Real.exp (-Y)) (((15/32) : ℚ) : ℝ) with c95 | c95
          · exact bx_b34_98 M c78 c94 Y0 c91 c95 x0 x1 hr hw
          · exact bx_b34_99 M c78 c94 Y0 c95 d5 x0 x1 hr hw
        · exact bx_b34_100 M c94 ghi Y0 c91 d5 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((5/8) : ℚ) : ℝ) with d6 | d6
  · rcases le_total l (((103/50) : ℚ) : ℝ) with c96 | c96
    · rcases le_total l (((367/200) : ℚ) : ℝ) with c97 | c97
      · rcases le_total (Real.exp (-Y)) (((9/16) : ℚ) : ℝ) with c98 | c98
        · exact bx_b34_101 M glo c97 Y0 d5 c98 x0 x1 hr hw
        · exact bx_b34_102 M glo c97 Y0 c98 d6 x0 x1 hr hw
      · exact bx_b34_103 M c97 c96 Y0 d5 d6 x0 x1 hr hw
    · exact bx_b34_104 M c96 ghi Y0 d5 d6 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((3/4) : ℚ) : ℝ) with d7 | d7
  · exact bx_b34_105 M glo ghi Y0 d6 d7 x0 x1 hr hw
  rcases le_total (Real.exp (-Y)) (((7/8) : ℚ) : ℝ) with d8 | d8
  · exact bx_b34_106 M glo ghi Y0 d7 d8 x0 x1 hr hw
  exact bx_b34_107 M glo ghi Y0 d8 h1 x0 x1 hr hw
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

lemma Bf_eq (l : ℝ) : Bf Pg l = ((324689:ℝ)/500000) + (l - 2) * (((72309:ℝ)/1000000) + (l - 2) * ((260071:ℝ)/1000000)) - 1 / (4 * (1 + l)) := by
  have e : Pg.B = [(324689/500000), (72309/1000000), (260071/1000000)] := rfl
  unfold Bf
  rw [e]
  simp only [Lp.ev]
  push_cast
  ring

/-- **(M) on the whole window.** -/
theorem mixed_window {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V)
    {l : ℝ} (h0 : ((161:ℝ)/100) ≤ l) (h1 : l ≤ ((251:ℝ)/100)) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A + 7 / 50 * omega G l A - 1 / 4 * RR G l A
      ≤ ((324689:ℝ)/500000) + (l - 2) * (((72309:ℝ)/1000000) + (l - 2) * ((260071:ℝ)/1000000)) - 1 / (4 * (1 + l)) := by
  have lo : (Pg.lo : ℝ) ≤ l := le_trans (le_of_eq (by norm_num [Pg, P0])) h0
  have hi : l ≤ (Pg.hi : ℝ) := le_trans h1 (le_of_eq (by norm_num [Pg, P0]))
  have pos : ∀ t : ℝ, (Pg.lo:ℝ) ≤ t → t ≤ (Pg.hi:ℝ) → 0 ≤ Bf Pg t := by
    intro t a b
    have a' : ((161:ℝ)/100) ≤ t := le_trans (le_of_eq (by norm_num [Pg, P0])) a
    have c : 1 / (4 * (1 + t)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [Bf_eq]
    nlinarith [sq_nonneg (t - 2)]
  have h := mixed_of_cells (P := Pg) (d := d) sides conds lohi pos (by norm_num [Pg, P0]) G hG hn lo hi A hA
  rwa [Bf_eq] at h

end FPL.Disp.Mixed.Window
#print axioms FPL.Disp.Mixed.Window.mixed_window
