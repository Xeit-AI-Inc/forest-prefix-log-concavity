import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 032

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c24_71 : Iv := ⟨(13/32), (7/16), (30403/50000), (34649/50000), (8143/12500), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c24_71 : okI P3 I_c24_71 = true := by decide +kernel
theorem w0_c24_71 : (iP1 P3 I_c24_71 T_c24).wf = true := by decide +kernel
theorem k0_c24_71 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c24_71 T_c24) = true := by decide +kernel
theorem w1_c24_71 : (iP2 P3 I_c24_71 T_c24).wf = true := by decide +kernel
theorem k1_c24_71 : check .leaf (iP2 P3 I_c24_71 T_c24) = true := by decide +kernel
theorem w2_c24_71 : (iP3 P3 I_c24_71 T_c24).wf = true := by decide +kernel
theorem k2_c24_71 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP3 P3 I_c24_71 T_c24) = true := by decide +kernel
theorem w3_c24_71 : (iP4 P3 I_c24_71 T_c24).wf = true := by decide +kernel
theorem k3_c24_71 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P3 I_c24_71 T_c24) = true := by decide +kernel
theorem bx_c24_71 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_71.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_71.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_71 w0_c24_71 w1_c24_71 w2_c24_71 w3_c24_71 k0_c24_71 k1_c24_71 k2_c24_71 k3_c24_71 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_72 : Iv := ⟨(3/8), (13/32), (61889/100000), (35147/50000), (66181/100000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c24_72 : okI P4 I_c24_72 = true := by decide +kernel
theorem w0_c24_72 : (iP1 P4 I_c24_72 T_c24).wf = true := by decide +kernel
theorem k0_c24_72 : check (.cut 2 .leaf .leaf) (iP1 P4 I_c24_72 T_c24) = true := by decide +kernel
theorem w1_c24_72 : (iP2 P4 I_c24_72 T_c24).wf = true := by decide +kernel
theorem k1_c24_72 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c24_72 T_c24) = true := by decide +kernel
theorem w2_c24_72 : (iP3 P4 I_c24_72 T_c24).wf = true := by decide +kernel
theorem k2_c24_72 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P4 I_c24_72 T_c24) = true := by decide +kernel
theorem w3_c24_72 : (iP4 P4 I_c24_72 T_c24).wf = true := by decide +kernel
theorem k3_c24_72 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P4 I_c24_72 T_c24) = true := by decide +kernel
theorem bx_c24_72 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_72.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_72.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_72 w0_c24_72 w1_c24_72 w2_c24_72 w3_c24_72 k0_c24_72 k1_c24_72 k2_c24_72 k3_c24_72 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_73 : Iv := ⟨(13/32), (7/16), (32831/50000), (9263/12500), (69973/100000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c24_73 : okI P4 I_c24_73 = true := by decide +kernel
theorem w0_c24_73 : (iP1 P4 I_c24_73 T_c24).wf = true := by decide +kernel
theorem k0_c24_73 : check (.cut 2 .leaf .leaf) (iP1 P4 I_c24_73 T_c24) = true := by decide +kernel
theorem w1_c24_73 : (iP2 P4 I_c24_73 T_c24).wf = true := by decide +kernel
theorem k1_c24_73 : check .leaf (iP2 P4 I_c24_73 T_c24) = true := by decide +kernel
theorem w2_c24_73 : (iP3 P4 I_c24_73 T_c24).wf = true := by decide +kernel
theorem k2_c24_73 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP3 P4 I_c24_73 T_c24) = true := by decide +kernel
theorem w3_c24_73 : (iP4 P4 I_c24_73 T_c24).wf = true := by decide +kernel
theorem k3_c24_73 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P4 I_c24_73 T_c24) = true := by decide +kernel
theorem bx_c24_73 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_73.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_73.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_73 w0_c24_73 w1_c24_73 w2_c24_73 w3_c24_73 k0_c24_73 k1_c24_73 k2_c24_73 k3_c24_73 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_74 : Iv := ⟨(7/16), (29/64), (257/400), (17133/25000), (13283/20000), (82669/100000), (79159/100000), (80897/100000), (57/128)⟩
theorem ok_c24_74 : okI P11 I_c24_74 = true := by decide +kernel
theorem w0_c24_74 : (iP1 P11 I_c24_74 T_c24).wf = true := by decide +kernel
theorem k0_c24_74 : check .leaf (iP1 P11 I_c24_74 T_c24) = true := by decide +kernel
theorem w1_c24_74 : (iP2 P11 I_c24_74 T_c24).wf = true := by decide +kernel
theorem k1_c24_74 : check .leaf (iP2 P11 I_c24_74 T_c24) = true := by decide +kernel
theorem w2_c24_74 : (iP3 P11 I_c24_74 T_c24).wf = true := by decide +kernel
theorem k2_c24_74 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_c24_74 T_c24) = true := by decide +kernel
theorem w3_c24_74 : (iP4 P11 I_c24_74 T_c24).wf = true := by decide +kernel
theorem k3_c24_74 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c24_74 T_c24) = true := by decide +kernel
theorem bx_c24_74 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_74.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_74.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_74 w0_c24_74 w1_c24_74 w2_c24_74 w3_c24_74 k0_c24_74 k1_c24_74 k2_c24_74 k3_c24_74 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_75 : Iv := ⟨(29/64), (15/32), (65929/100000), (17557/25000), (68103/100000), (79159/100000), (75769/100000), (77449/100000), (59/128)⟩
theorem ok_c24_75 : okI P11 I_c24_75 = true := by decide +kernel
theorem w0_c24_75 : (iP1 P11 I_c24_75 T_c24).wf = true := by decide +kernel
theorem k0_c24_75 : check .leaf (iP1 P11 I_c24_75 T_c24) = true := by decide +kernel
theorem w1_c24_75 : (iP2 P11 I_c24_75 T_c24).wf = true := by decide +kernel
theorem k1_c24_75 : check .leaf (iP2 P11 I_c24_75 T_c24) = true := by decide +kernel
theorem w2_c24_75 : (iP3 P11 I_c24_75 T_c24).wf = true := by decide +kernel
theorem k2_c24_75 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_c24_75 T_c24) = true := by decide +kernel
theorem w3_c24_75 : (iP4 P11 I_c24_75 T_c24).wf = true := by decide +kernel
theorem k3_c24_75 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c24_75 T_c24) = true := by decide +kernel
theorem bx_c24_75 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_75.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_75.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_75 w0_c24_75 w1_c24_75 w2_c24_75 w3_c24_75 k0_c24_75 k1_c24_75 k2_c24_75 k3_c24_75 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_76 : Iv := ⟨(7/16), (15/32), (33403/50000), (72807/100000), (69853/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_c24_76 : okI P12 I_c24_76 = true := by decide +kernel
theorem w0_c24_76 : (iP1 P12 I_c24_76 T_c24).wf = true := by decide +kernel
theorem k0_c24_76 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c24_76 T_c24) = true := by decide +kernel
theorem w1_c24_76 : (iP2 P12 I_c24_76 T_c24).wf = true := by decide +kernel
theorem k1_c24_76 : check .leaf (iP2 P12 I_c24_76 T_c24) = true := by decide +kernel
theorem w2_c24_76 : (iP3 P12 I_c24_76 T_c24).wf = true := by decide +kernel
theorem k2_c24_76 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P12 I_c24_76 T_c24) = true := by decide +kernel
theorem w3_c24_76 : (iP4 P12 I_c24_76 T_c24).wf = true := by decide +kernel
theorem k3_c24_76 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c24_76 T_c24) = true := by decide +kernel
theorem bx_c24_76 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_76.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_76.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_76 w0_c24_76 w1_c24_76 w2_c24_76 w3_c24_76 k0_c24_76 k1_c24_76 k2_c24_76 k3_c24_76 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_77 : Iv := ⟨(15/32), (31/64), (3379/5000), (8987/12500), (69763/100000), (75769/100000), (7249/10000), (14823/20000), (61/128)⟩
theorem ok_c24_77 : okI P11 I_c24_77 = true := by decide +kernel
theorem w0_c24_77 : (iP1 P11 I_c24_77 T_c24).wf = true := by decide +kernel
theorem k0_c24_77 : check .leaf (iP1 P11 I_c24_77 T_c24) = true := by decide +kernel
theorem w1_c24_77 : (iP2 P11 I_c24_77 T_c24).wf = true := by decide +kernel
theorem k1_c24_77 : check .leaf (iP2 P11 I_c24_77 T_c24) = true := by decide +kernel
theorem w2_c24_77 : (iP3 P11 I_c24_77 T_c24).wf = true := by decide +kernel
theorem k2_c24_77 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_c24_77 T_c24) = true := by decide +kernel
theorem w3_c24_77 : (iP4 P11 I_c24_77 T_c24).wf = true := by decide +kernel
theorem k3_c24_77 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c24_77 T_c24) = true := by decide +kernel
theorem bx_c24_77 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_77.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_77.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_77 w0_c24_77 w1_c24_77 w2_c24_77 w3_c24_77 k0_c24_77 k1_c24_77 k2_c24_77 k3_c24_77 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_78 : Iv := ⟨(31/64), (1/2), (13841/20000), (2298/3125), (14279/20000), (7249/10000), (13863/20000), (70889/100000), (63/128)⟩
theorem ok_c24_78 : okI P11 I_c24_78 = true := by decide +kernel
theorem w0_c24_78 : (iP1 P11 I_c24_78 T_c24).wf = true := by decide +kernel
theorem k0_c24_78 : check .leaf (iP1 P11 I_c24_78 T_c24) = true := by decide +kernel
theorem w1_c24_78 : (iP2 P11 I_c24_78 T_c24).wf = true := by decide +kernel
theorem k1_c24_78 : check .leaf (iP2 P11 I_c24_78 T_c24) = true := by decide +kernel
theorem w2_c24_78 : (iP3 P11 I_c24_78 T_c24).wf = true := by decide +kernel
theorem k2_c24_78 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_c24_78 T_c24) = true := by decide +kernel
theorem w3_c24_78 : (iP4 P11 I_c24_78 T_c24).wf = true := by decide +kernel
theorem k3_c24_78 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c24_78 T_c24) = true := by decide +kernel
theorem bx_c24_78 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_78.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_78.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_78 w0_c24_78 w1_c24_78 w2_c24_78 w3_c24_78 k0_c24_78 k1_c24_78 k2_c24_78 k3_c24_78 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_79 : Iv := ⟨(15/32), (1/2), (17557/25000), (76197/100000), (36629/50000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c24_79 : okI P12 I_c24_79 = true := by decide +kernel
theorem w0_c24_79 : (iP1 P12 I_c24_79 T_c24).wf = true := by decide +kernel
theorem k0_c24_79 : check .leaf (iP1 P12 I_c24_79 T_c24) = true := by decide +kernel
theorem w1_c24_79 : (iP2 P12 I_c24_79 T_c24).wf = true := by decide +kernel
theorem k1_c24_79 : check .leaf (iP2 P12 I_c24_79 T_c24) = true := by decide +kernel
theorem w2_c24_79 : (iP3 P12 I_c24_79 T_c24).wf = true := by decide +kernel
theorem k2_c24_79 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P12 I_c24_79 T_c24) = true := by decide +kernel
theorem w3_c24_79 : (iP4 P12 I_c24_79 T_c24).wf = true := by decide +kernel
theorem k3_c24_79 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c24_79 T_c24) = true := by decide +kernel
theorem bx_c24_79 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_79.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_79.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_79 w0_c24_79 w1_c24_79 w2_c24_79 w3_c24_79 k0_c24_79 k1_c24_79 k2_c24_79 k3_c24_79 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_80 : Iv := ⟨(7/16), (15/32), (34649/50000), (38887/50000), (73627/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_c24_80 : okI P4 I_c24_80 = true := by decide +kernel
theorem w0_c24_80 : (iP1 P4 I_c24_80 T_c24).wf = true := by decide +kernel
theorem k0_c24_80 : check (.cut 2 .leaf .leaf) (iP1 P4 I_c24_80 T_c24) = true := by decide +kernel
theorem w1_c24_80 : (iP2 P4 I_c24_80 T_c24).wf = true := by decide +kernel
theorem k1_c24_80 : check .leaf (iP2 P4 I_c24_80 T_c24) = true := by decide +kernel
theorem w2_c24_80 : (iP3 P4 I_c24_80 T_c24).wf = true := by decide +kernel
theorem k2_c24_80 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P4 I_c24_80 T_c24) = true := by decide +kernel
theorem w3_c24_80 : (iP4 P4 I_c24_80 T_c24).wf = true := by decide +kernel
theorem k3_c24_80 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P4 I_c24_80 T_c24) = true := by decide +kernel
theorem bx_c24_80 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_80.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_80.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_80 w0_c24_80 w1_c24_80 w2_c24_80 w3_c24_80 k0_c24_80 k1_c24_80 k2_c24_80 k3_c24_80 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_81 : Iv := ⟨(15/32), (1/2), (72807/100000), (40657/50000), (2411/3125), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c24_81 : okI P4 I_c24_81 = true := by decide +kernel
theorem w0_c24_81 : (iP1 P4 I_c24_81 T_c24).wf = true := by decide +kernel
theorem k0_c24_81 : check (.cut 2 .leaf .leaf) (iP1 P4 I_c24_81 T_c24) = true := by decide +kernel
theorem w1_c24_81 : (iP2 P4 I_c24_81 T_c24).wf = true := by decide +kernel
theorem k1_c24_81 : check .leaf (iP2 P4 I_c24_81 T_c24) = true := by decide +kernel
theorem w2_c24_81 : (iP3 P4 I_c24_81 T_c24).wf = true := by decide +kernel
theorem k2_c24_81 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P4 I_c24_81 T_c24) = true := by decide +kernel
theorem w3_c24_81 : (iP4 P4 I_c24_81 T_c24).wf = true := by decide +kernel
theorem k3_c24_81 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P4 I_c24_81 T_c24) = true := by decide +kernel
theorem bx_c24_81 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_81.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_81.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_81 w0_c24_81 w1_c24_81 w2_c24_81 w3_c24_81 k0_c24_81 k1_c24_81 k2_c24_81 k3_c24_81 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_82 : Iv := ⟨(1/2), (17/32), (11811/20000), (2599/4000), (3103/5000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c24_82 : okI P9 I_c24_82 = true := by decide +kernel
theorem w0_c24_82 : (iP1 P9 I_c24_82 T_c24).wf = true := by decide +kernel
theorem k0_c24_82 : check .leaf (iP1 P9 I_c24_82 T_c24) = true := by decide +kernel
theorem w1_c24_82 : (iP2 P9 I_c24_82 T_c24).wf = true := by decide +kernel
theorem k1_c24_82 : check .leaf (iP2 P9 I_c24_82 T_c24) = true := by decide +kernel
theorem w2_c24_82 : (iP3 P9 I_c24_82 T_c24).wf = true := by decide +kernel
theorem k2_c24_82 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P9 I_c24_82 T_c24) = true := by decide +kernel
theorem w3_c24_82 : (iP4 P9 I_c24_82 T_c24).wf = true := by decide +kernel
theorem k3_c24_82 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P9 I_c24_82 T_c24) = true := by decide +kernel
theorem bx_c24_82 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_82.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_82.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_82 w0_c24_82 w1_c24_82 w2_c24_82 w3_c24_82 k0_c24_82 k1_c24_82 k2_c24_82 k3_c24_82 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_83 : Iv := ⟨(17/32), (9/16), (12361/20000), (67747/100000), (64821/100000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c24_83 : okI P9 I_c24_83 = true := by decide +kernel
theorem w0_c24_83 : (iP1 P9 I_c24_83 T_c24).wf = true := by decide +kernel
theorem k0_c24_83 : check .leaf (iP1 P9 I_c24_83 T_c24) = true := by decide +kernel
theorem w1_c24_83 : (iP2 P9 I_c24_83 T_c24).wf = true := by decide +kernel
theorem k1_c24_83 : check .leaf (iP2 P9 I_c24_83 T_c24) = true := by decide +kernel
theorem w2_c24_83 : (iP3 P9 I_c24_83 T_c24).wf = true := by decide +kernel
theorem k2_c24_83 : check (.cut 2 .leaf .leaf) (iP3 P9 I_c24_83 T_c24) = true := by decide +kernel
theorem w3_c24_83 : (iP4 P9 I_c24_83 T_c24).wf = true := by decide +kernel
theorem k3_c24_83 : check (.cut 2 .leaf .leaf) (iP4 P9 I_c24_83 T_c24) = true := by decide +kernel
theorem bx_c24_83 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_83.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_83.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_83 w0_c24_83 w1_c24_83 w2_c24_83 w3_c24_83 k0_c24_83 k1_c24_83 k2_c24_83 k3_c24_83 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_84 : Iv := ⟨(1/2), (17/32), (15531/25000), (4253/6250), (65131/100000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c24_84 : okI P10 I_c24_84 = true := by decide +kernel
theorem w0_c24_84 : (iP1 P10 I_c24_84 T_c24).wf = true := by decide +kernel
theorem k0_c24_84 : check .leaf (iP1 P10 I_c24_84 T_c24) = true := by decide +kernel
theorem w1_c24_84 : (iP2 P10 I_c24_84 T_c24).wf = true := by decide +kernel
theorem k1_c24_84 : check .leaf (iP2 P10 I_c24_84 T_c24) = true := by decide +kernel
theorem w2_c24_84 : (iP3 P10 I_c24_84 T_c24).wf = true := by decide +kernel
theorem k2_c24_84 : check (.cut 2 .leaf .leaf) (iP3 P10 I_c24_84 T_c24) = true := by decide +kernel
theorem w3_c24_84 : (iP4 P10 I_c24_84 T_c24).wf = true := by decide +kernel
theorem k3_c24_84 : check (.cut 2 .leaf .leaf) (iP4 P10 I_c24_84 T_c24) = true := by decide +kernel
theorem bx_c24_84 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_84.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_84.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_84 w0_c24_84 w1_c24_84 w2_c24_84 w3_c24_84 k0_c24_84 k1_c24_84 k2_c24_84 k3_c24_84 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_85 : Iv := ⟨(17/32), (9/16), (2599/4000), (70911/100000), (16997/25000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c24_85 : okI P10 I_c24_85 = true := by decide +kernel
theorem w0_c24_85 : (iP1 P10 I_c24_85 T_c24).wf = true := by decide +kernel
theorem k0_c24_85 : check .leaf (iP1 P10 I_c24_85 T_c24) = true := by decide +kernel
theorem w1_c24_85 : (iP2 P10 I_c24_85 T_c24).wf = true := by decide +kernel
theorem k1_c24_85 : check .leaf (iP2 P10 I_c24_85 T_c24) = true := by decide +kernel
theorem w2_c24_85 : (iP3 P10 I_c24_85 T_c24).wf = true := by decide +kernel
theorem k2_c24_85 : check (.cut 2 .leaf .leaf) (iP3 P10 I_c24_85 T_c24) = true := by decide +kernel
theorem w3_c24_85 : (iP4 P10 I_c24_85 T_c24).wf = true := by decide +kernel
theorem k3_c24_85 : check (.cut 2 .leaf .leaf) (iP4 P10 I_c24_85 T_c24) = true := by decide +kernel
theorem bx_c24_85 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_85.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_85.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_85 w0_c24_85 w1_c24_85 w2_c24_85 w3_c24_85 k0_c24_85 k1_c24_85 k2_c24_85 k3_c24_85 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_86 : Iv := ⟨(9/16), (5/8), (403/625), (76401/100000), (70619/100000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_c24_86 : okI P5 I_c24_86 = true := by decide +kernel
theorem w0_c24_86 : (iP1 P5 I_c24_86 T_c24).wf = true := by decide +kernel
theorem k0_c24_86 : check .leaf (iP1 P5 I_c24_86 T_c24) = true := by decide +kernel
theorem w1_c24_86 : (iP2 P5 I_c24_86 T_c24).wf = true := by decide +kernel
theorem k1_c24_86 : check .leaf (iP2 P5 I_c24_86 T_c24) = true := by decide +kernel
theorem w2_c24_86 : (iP3 P5 I_c24_86 T_c24).wf = true := by decide +kernel
theorem k2_c24_86 : check (.cut 2 .leaf .leaf) (iP3 P5 I_c24_86 T_c24) = true := by decide +kernel
theorem w3_c24_86 : (iP4 P5 I_c24_86 T_c24).wf = true := by decide +kernel
theorem k3_c24_86 : check (.cut 2 .leaf .leaf) (iP4 P5 I_c24_86 T_c24) = true := by decide +kernel
theorem bx_c24_86 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_86.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_86.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_86 w0_c24_86 w1_c24_86 w2_c24_86 w3_c24_86 k0_c24_86 k1_c24_86 k2_c24_86 k3_c24_86 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_87 : Iv := ⟨(1/2), (17/32), (32551/50000), (2957/4000), (17403/25000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c24_87 : okI P6 I_c24_87 = true := by decide +kernel
theorem w0_c24_87 : (iP1 P6 I_c24_87 T_c24).wf = true := by decide +kernel
theorem k0_c24_87 : check .leaf (iP1 P6 I_c24_87 T_c24) = true := by decide +kernel
theorem w1_c24_87 : (iP2 P6 I_c24_87 T_c24).wf = true := by decide +kernel
theorem k1_c24_87 : check .leaf (iP2 P6 I_c24_87 T_c24) = true := by decide +kernel
theorem w2_c24_87 : (iP3 P6 I_c24_87 T_c24).wf = true := by decide +kernel
theorem k2_c24_87 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) .leaf) (iP3 P6 I_c24_87 T_c24) = true := by decide +kernel
theorem w3_c24_87 : (iP4 P6 I_c24_87 T_c24).wf = true := by decide +kernel
theorem k3_c24_87 : check (.cut 2 .leaf .leaf) (iP4 P6 I_c24_87 T_c24) = true := by decide +kernel
theorem bx_c24_87 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_87.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_87.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_87 w0_c24_87 w1_c24_87 w2_c24_87 w3_c24_87 k0_c24_87 k1_c24_87 k2_c24_87 k3_c24_87 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_88 : Iv := ⟨(17/32), (9/16), (4253/6250), (9619/12500), (72601/100000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c24_88 : okI P6 I_c24_88 = true := by decide +kernel
theorem w0_c24_88 : (iP1 P6 I_c24_88 T_c24).wf = true := by decide +kernel
theorem k0_c24_88 : check .leaf (iP1 P6 I_c24_88 T_c24) = true := by decide +kernel
theorem w1_c24_88 : (iP2 P6 I_c24_88 T_c24).wf = true := by decide +kernel
theorem k1_c24_88 : check .leaf (iP2 P6 I_c24_88 T_c24) = true := by decide +kernel
theorem w2_c24_88 : (iP3 P6 I_c24_88 T_c24).wf = true := by decide +kernel
theorem k2_c24_88 : check (.cut 2 .leaf .leaf) (iP3 P6 I_c24_88 T_c24) = true := by decide +kernel
theorem w3_c24_88 : (iP4 P6 I_c24_88 T_c24).wf = true := by decide +kernel
theorem k3_c24_88 : check (.cut 2 .leaf .leaf) (iP4 P6 I_c24_88 T_c24) = true := by decide +kernel
theorem bx_c24_88 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_88.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_88.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_88 w0_c24_88 w1_c24_88 w2_c24_88 w3_c24_88 k0_c24_88 k1_c24_88 k2_c24_88 k3_c24_88 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_89 : Iv := ⟨(9/16), (5/8), (70911/100000), (16549/20000), (19251/25000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_c24_89 : okI P6 I_c24_89 = true := by decide +kernel
theorem w0_c24_89 : (iP1 P6 I_c24_89 T_c24).wf = true := by decide +kernel
theorem k0_c24_89 : check .leaf (iP1 P6 I_c24_89 T_c24) = true := by decide +kernel
theorem w1_c24_89 : (iP2 P6 I_c24_89 T_c24).wf = true := by decide +kernel
theorem k1_c24_89 : check .leaf (iP2 P6 I_c24_89 T_c24) = true := by decide +kernel
theorem w2_c24_89 : (iP3 P6 I_c24_89 T_c24).wf = true := by decide +kernel
theorem k2_c24_89 : check .leaf (iP3 P6 I_c24_89 T_c24) = true := by decide +kernel
theorem w3_c24_89 : (iP4 P6 I_c24_89 T_c24).wf = true := by decide +kernel
theorem k3_c24_89 : check .leaf (iP4 P6 I_c24_89 T_c24) = true := by decide +kernel
theorem bx_c24_89 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_89.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_89.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_89 w0_c24_89 w1_c24_89 w2_c24_89 w3_c24_89 k0_c24_89 k1_c24_89 k2_c24_89 k3_c24_89 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_90 : Iv := ⟨(1/2), (17/32), (70803/100000), (3179/4000), (37617/50000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c24_90 : okI P3 I_c24_90 = true := by decide +kernel
theorem w0_c24_90 : (iP1 P3 I_c24_90 T_c24).wf = true := by decide +kernel
theorem k0_c24_90 : check .leaf (iP1 P3 I_c24_90 T_c24) = true := by decide +kernel
theorem w1_c24_90 : (iP2 P3 I_c24_90 T_c24).wf = true := by decide +kernel
theorem k1_c24_90 : check .leaf (iP2 P3 I_c24_90 T_c24) = true := by decide +kernel
theorem w2_c24_90 : (iP3 P3 I_c24_90 T_c24).wf = true := by decide +kernel
theorem k2_c24_90 : check (.cut 2 .leaf .leaf) (iP3 P3 I_c24_90 T_c24) = true := by decide +kernel
theorem w3_c24_90 : (iP4 P3 I_c24_90 T_c24).wf = true := by decide +kernel
theorem k3_c24_90 : check (.cut 2 .leaf .leaf) (iP4 P3 I_c24_90 T_c24) = true := by decide +kernel
theorem bx_c24_90 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_90.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_90.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_90 w0_c24_90 w1_c24_90 w2_c24_90 w3_c24_90 k0_c24_90 k1_c24_90 k2_c24_90 k3_c24_90 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_91 : Iv := ⟨(17/32), (9/16), (2957/4000), (1653/2000), (4899/6250), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c24_91 : okI P3 I_c24_91 = true := by decide +kernel
theorem w0_c24_91 : (iP1 P3 I_c24_91 T_c24).wf = true := by decide +kernel
theorem k0_c24_91 : check .leaf (iP1 P3 I_c24_91 T_c24) = true := by decide +kernel
theorem w1_c24_91 : (iP2 P3 I_c24_91 T_c24).wf = true := by decide +kernel
theorem k1_c24_91 : check .leaf (iP2 P3 I_c24_91 T_c24) = true := by decide +kernel
theorem w2_c24_91 : (iP3 P3 I_c24_91 T_c24).wf = true := by decide +kernel
theorem k2_c24_91 : check (.cut 2 .leaf .leaf) (iP3 P3 I_c24_91 T_c24) = true := by decide +kernel
theorem w3_c24_91 : (iP4 P3 I_c24_91 T_c24).wf = true := by decide +kernel
theorem k3_c24_91 : check (.cut 2 .leaf .leaf) (iP4 P3 I_c24_91 T_c24) = true := by decide +kernel
theorem bx_c24_91 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_91.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_91.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_91 w0_c24_91 w1_c24_91 w2_c24_91 w3_c24_91 k0_c24_91 k1_c24_91 k2_c24_91 k3_c24_91 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_92 : Iv := ⟨(1/2), (9/16), (76197/100000), (2201/2500), (16459/20000), (13863/20000), (57537/100000), (15813/25000), (17/32)⟩
theorem ok_c24_92 : okI P4 I_c24_92 = true := by decide +kernel
theorem w0_c24_92 : (iP1 P4 I_c24_92 T_c24).wf = true := by decide +kernel
theorem k0_c24_92 : check .leaf (iP1 P4 I_c24_92 T_c24) = true := by decide +kernel
theorem w1_c24_92 : (iP2 P4 I_c24_92 T_c24).wf = true := by decide +kernel
theorem k1_c24_92 : check .leaf (iP2 P4 I_c24_92 T_c24) = true := by decide +kernel
theorem w2_c24_92 : (iP3 P4 I_c24_92 T_c24).wf = true := by decide +kernel
theorem k2_c24_92 : check (.cut 2 .leaf .leaf) (iP3 P4 I_c24_92 T_c24) = true := by decide +kernel
theorem w3_c24_92 : (iP4 P4 I_c24_92 T_c24).wf = true := by decide +kernel
theorem k3_c24_92 : check (.cut 2 .leaf .leaf) (iP4 P4 I_c24_92 T_c24) = true := by decide +kernel
theorem bx_c24_92 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_92.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_92.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_92 w0_c24_92 w1_c24_92 w2_c24_92 w3_c24_92 k0_c24_92 k1_c24_92 k2_c24_92 k3_c24_92 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_93 : Iv := ⟨(9/16), (5/8), (9619/12500), (94341/100000), (43013/50000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_c24_93 : okI P2 I_c24_93 = true := by decide +kernel
theorem w0_c24_93 : (iP1 P2 I_c24_93 T_c24).wf = true := by decide +kernel
theorem k0_c24_93 : check .leaf (iP1 P2 I_c24_93 T_c24) = true := by decide +kernel
theorem w1_c24_93 : (iP2 P2 I_c24_93 T_c24).wf = true := by decide +kernel
theorem k1_c24_93 : check .leaf (iP2 P2 I_c24_93 T_c24) = true := by decide +kernel
theorem w2_c24_93 : (iP3 P2 I_c24_93 T_c24).wf = true := by decide +kernel
theorem k2_c24_93 : check .leaf (iP3 P2 I_c24_93 T_c24) = true := by decide +kernel
theorem w3_c24_93 : (iP4 P2 I_c24_93 T_c24).wf = true := by decide +kernel
theorem k3_c24_93 : check .leaf (iP4 P2 I_c24_93 T_c24) = true := by decide +kernel
theorem bx_c24_93 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_93.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_93.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_93 w0_c24_93 w1_c24_93 w2_c24_93 w3_c24_93 k0_c24_93 k1_c24_93 k2_c24_93 k3_c24_93 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_94 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_c24_94 : okI P0 I_c24_94 = true := by decide +kernel
theorem w0_c24_94 : (iP1 P0 I_c24_94 T_c24).wf = true := by decide +kernel
theorem k0_c24_94 : check .leaf (iP1 P0 I_c24_94 T_c24) = true := by decide +kernel
theorem w1_c24_94 : (iP2 P0 I_c24_94 T_c24).wf = true := by decide +kernel
theorem k1_c24_94 : check .leaf (iP2 P0 I_c24_94 T_c24) = true := by decide +kernel
theorem w2_c24_94 : (iP3 P0 I_c24_94 T_c24).wf = true := by decide +kernel
theorem k2_c24_94 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c24_94 T_c24) = true := by decide +kernel
theorem w3_c24_94 : (iP4 P0 I_c24_94 T_c24).wf = true := by decide +kernel
theorem k3_c24_94 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c24_94 T_c24) = true := by decide +kernel
theorem bx_c24_94 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_94.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_94.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_94 w0_c24_94 w1_c24_94 w2_c24_94 w3_c24_94 k0_c24_94 k1_c24_94 k2_c24_94 k3_c24_94 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_95 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_c24_95 : okI P0 I_c24_95 = true := by decide +kernel
theorem w0_c24_95 : (iP1 P0 I_c24_95 T_c24).wf = true := by decide +kernel
theorem k0_c24_95 : check .leaf (iP1 P0 I_c24_95 T_c24) = true := by decide +kernel
theorem w1_c24_95 : (iP2 P0 I_c24_95 T_c24).wf = true := by decide +kernel
theorem k1_c24_95 : check .leaf (iP2 P0 I_c24_95 T_c24) = true := by decide +kernel
theorem w2_c24_95 : (iP3 P0 I_c24_95 T_c24).wf = true := by decide +kernel
theorem k2_c24_95 : check .leaf (iP3 P0 I_c24_95 T_c24) = true := by decide +kernel
theorem w3_c24_95 : (iP4 P0 I_c24_95 T_c24).wf = true := by decide +kernel
theorem k3_c24_95 : check .leaf (iP4 P0 I_c24_95 T_c24) = true := by decide +kernel
theorem bx_c24_95 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_95.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_95.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_95 w0_c24_95 w1_c24_95 w2_c24_95 w3_c24_95 k0_c24_95 k1_c24_95 k2_c24_95 k3_c24_95 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_96 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_c24_96 : okI P0 I_c24_96 = true := by decide +kernel
theorem w0_c24_96 : (iP1 P0 I_c24_96 T_c24).wf = true := by decide +kernel
theorem k0_c24_96 : check .leaf (iP1 P0 I_c24_96 T_c24) = true := by decide +kernel
theorem w1_c24_96 : (iP2 P0 I_c24_96 T_c24).wf = true := by decide +kernel
theorem k1_c24_96 : check .leaf (iP2 P0 I_c24_96 T_c24) = true := by decide +kernel
theorem w2_c24_96 : (iP3 P0 I_c24_96 T_c24).wf = true := by decide +kernel
theorem k2_c24_96 : check .leaf (iP3 P0 I_c24_96 T_c24) = true := by decide +kernel
theorem w3_c24_96 : (iP4 P0 I_c24_96 T_c24).wf = true := by decide +kernel
theorem k3_c24_96 : check .leaf (iP4 P0 I_c24_96 T_c24) = true := by decide +kernel
theorem bx_c24_96 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_96.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_96.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_96 w0_c24_96 w1_c24_96 w2_c24_96 w3_c24_96 k0_c24_96 k1_c24_96 k2_c24_96 k3_c24_96 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_0 : Iv := ⟨(0), (1/128), (0), (1941/100000), (61/6250), (0), (121301/25000), (242601/50000), (1)⟩
theorem ok_r24_0 : okT P0 I_r24_0 = true := by decide +kernel
theorem w0_r24_0 : (tP1 P0 I_r24_0 T_r24).wf = true := by decide +kernel
theorem k0_r24_0 : check .leaf (tP1 P0 I_r24_0 T_r24) = true := by decide +kernel
theorem w1_r24_0 : (tP2 P0 I_r24_0 T_r24).wf = true := by decide +kernel
theorem k1_r24_0 : check .leaf (tP2 P0 I_r24_0 T_r24) = true := by decide +kernel
theorem w2_r24_0 : (tP3 P0 I_r24_0 T_r24).wf = true := by decide +kernel
theorem k2_r24_0 : check .leaf (tP3 P0 I_r24_0 T_r24) = true := by decide +kernel
theorem w3_r24_0 : (tP4 P0 I_r24_0 T_r24).wf = true := by decide +kernel
theorem k3_r24_0 : check .leaf (tP4 P0 I_r24_0 T_r24) = true := by decide +kernel
theorem bx_r24_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_r24_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  tail_sound ok_r24_0 w0_r24_0 w1_r24_0 w2_r24_0 w3_r24_0 k0_r24_0 k1_r24_0 k2_r24_0 k3_r24_0 M lo hi Y0 he1 x0 x1 hr
def I_r24_1 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_r24_1 : okI P0 I_r24_1 = true := by decide +kernel
theorem w0_r24_1 : (iP1 P0 I_r24_1 T_r24).wf = true := by decide +kernel
theorem k0_r24_1 : check .leaf (iP1 P0 I_r24_1 T_r24) = true := by decide +kernel
theorem w1_r24_1 : (iP2 P0 I_r24_1 T_r24).wf = true := by decide +kernel
theorem k1_r24_1 : check .leaf (iP2 P0 I_r24_1 T_r24) = true := by decide +kernel
theorem w2_r24_1 : (iP3 P0 I_r24_1 T_r24).wf = true := by decide +kernel
theorem k2_r24_1 : check .leaf (iP3 P0 I_r24_1 T_r24) = true := by decide +kernel
theorem w3_r24_1 : (iP4 P0 I_r24_1 T_r24).wf = true := by decide +kernel
theorem k3_r24_1 : check .leaf (iP4 P0 I_r24_1 T_r24) = true := by decide +kernel
theorem bx_r24_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_1 w0_r24_1 w1_r24_1 w2_r24_1 w3_r24_1 k0_r24_1 k1_r24_1 k2_r24_1 k3_r24_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_2 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_r24_2 : okI P0 I_r24_2 = true := by decide +kernel
theorem w0_r24_2 : (iP1 P0 I_r24_2 T_r24).wf = true := by decide +kernel
theorem k0_r24_2 : check .leaf (iP1 P0 I_r24_2 T_r24) = true := by decide +kernel
theorem w1_r24_2 : (iP2 P0 I_r24_2 T_r24).wf = true := by decide +kernel
theorem k1_r24_2 : check .leaf (iP2 P0 I_r24_2 T_r24) = true := by decide +kernel
theorem w2_r24_2 : (iP3 P0 I_r24_2 T_r24).wf = true := by decide +kernel
theorem k2_r24_2 : check .leaf (iP3 P0 I_r24_2 T_r24) = true := by decide +kernel
theorem w3_r24_2 : (iP4 P0 I_r24_2 T_r24).wf = true := by decide +kernel
theorem k3_r24_2 : check .leaf (iP4 P0 I_r24_2 T_r24) = true := by decide +kernel
theorem bx_r24_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_2 w0_r24_2 w1_r24_2 w2_r24_2 w3_r24_2 k0_r24_2 k1_r24_2 k2_r24_2 k3_r24_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_3 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_r24_3 : okI P0 I_r24_3 = true := by decide +kernel
theorem w0_r24_3 : (iP1 P0 I_r24_3 T_r24).wf = true := by decide +kernel
theorem k0_r24_3 : check .leaf (iP1 P0 I_r24_3 T_r24) = true := by decide +kernel
theorem w1_r24_3 : (iP2 P0 I_r24_3 T_r24).wf = true := by decide +kernel
theorem k1_r24_3 : check .leaf (iP2 P0 I_r24_3 T_r24) = true := by decide +kernel
theorem w2_r24_3 : (iP3 P0 I_r24_3 T_r24).wf = true := by decide +kernel
theorem k2_r24_3 : check .leaf (iP3 P0 I_r24_3 T_r24) = true := by decide +kernel
theorem w3_r24_3 : (iP4 P0 I_r24_3 T_r24).wf = true := by decide +kernel
theorem k3_r24_3 : check .leaf (iP4 P0 I_r24_3 T_r24) = true := by decide +kernel
theorem bx_r24_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_3 w0_r24_3 w1_r24_3 w2_r24_3 w3_r24_3 k0_r24_3 k1_r24_3 k2_r24_3 k3_r24_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_4 : Iv := ⟨(1/16), (1/8), (9587/100000), (3411/12500), (1883/10000), (13863/5000), (41589/20000), (29589/12500), (3/32)⟩
theorem ok_r24_4 : okI P0 I_r24_4 = true := by decide +kernel
theorem w0_r24_4 : (iP1 P0 I_r24_4 T_r24).wf = true := by decide +kernel
theorem k0_r24_4 : check .leaf (iP1 P0 I_r24_4 T_r24) = true := by decide +kernel
theorem w1_r24_4 : (iP2 P0 I_r24_4 T_r24).wf = true := by decide +kernel
theorem k1_r24_4 : check .leaf (iP2 P0 I_r24_4 T_r24) = true := by decide +kernel
theorem w2_r24_4 : (iP3 P0 I_r24_4 T_r24).wf = true := by decide +kernel
theorem k2_r24_4 : check .leaf (iP3 P0 I_r24_4 T_r24) = true := by decide +kernel
theorem w3_r24_4 : (iP4 P0 I_r24_4 T_r24).wf = true := by decide +kernel
theorem k3_r24_4 : check .leaf (iP4 P0 I_r24_4 T_r24) = true := by decide +kernel
theorem bx_r24_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_4 w0_r24_4 w1_r24_4 w2_r24_4 w3_r24_4 k0_r24_4 k1_r24_4 k2_r24_4 k3_r24_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_5 : Iv := ⟨(1/8), (3/16), (573/3125), (4821/12500), (7241/25000), (41589/20000), (83699/50000), (185629/100000), (5/32)⟩
theorem ok_r24_5 : okI P0 I_r24_5 = true := by decide +kernel
theorem w0_r24_5 : (iP1 P0 I_r24_5 T_r24).wf = true := by decide +kernel
theorem k0_r24_5 : check .leaf (iP1 P0 I_r24_5 T_r24) = true := by decide +kernel
theorem w1_r24_5 : (iP2 P0 I_r24_5 T_r24).wf = true := by decide +kernel
theorem k1_r24_5 : check .leaf (iP2 P0 I_r24_5 T_r24) = true := by decide +kernel
theorem w2_r24_5 : (iP3 P0 I_r24_5 T_r24).wf = true := by decide +kernel
theorem k2_r24_5 : check .leaf (iP3 P0 I_r24_5 T_r24) = true := by decide +kernel
theorem w3_r24_5 : (iP4 P0 I_r24_5 T_r24).wf = true := by decide +kernel
theorem k3_r24_5 : check .leaf (iP4 P0 I_r24_5 T_r24) = true := by decide +kernel
theorem bx_r24_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_5 w0_r24_5 w1_r24_5 w2_r24_5 w3_r24_5 k0_r24_5 k1_r24_5 k2_r24_5 k3_r24_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_6 : Iv := ⟨(3/16), (1/4), (1319/5000), (1522/3125), (7633/20000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_r24_6 : okI P0 I_r24_6 = true := by decide +kernel
theorem w0_r24_6 : (iP1 P0 I_r24_6 T_r24).wf = true := by decide +kernel
theorem k0_r24_6 : check .leaf (iP1 P0 I_r24_6 T_r24) = true := by decide +kernel
theorem w1_r24_6 : (iP2 P0 I_r24_6 T_r24).wf = true := by decide +kernel
theorem k1_r24_6 : check .leaf (iP2 P0 I_r24_6 T_r24) = true := by decide +kernel
theorem w2_r24_6 : (iP3 P0 I_r24_6 T_r24).wf = true := by decide +kernel
theorem k2_r24_6 : check .leaf (iP3 P0 I_r24_6 T_r24) = true := by decide +kernel
theorem w3_r24_6 : (iP4 P0 I_r24_6 T_r24).wf = true := by decide +kernel
theorem k3_r24_6 : check .leaf (iP4 P0 I_r24_6 T_r24) = true := by decide +kernel
theorem bx_r24_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_6 w0_r24_6 w1_r24_6 w2_r24_6 w3_r24_6 k0_r24_6 k1_r24_6 k2_r24_6 k3_r24_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_7 : Iv := ⟨(1/4), (3/8), (1353/4000), (66333/100000), (10279/20000), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_r24_7 : okI P0 I_r24_7 = true := by decide +kernel
theorem w0_r24_7 : (iP1 P0 I_r24_7 T_r24).wf = true := by decide +kernel
theorem k0_r24_7 : check .leaf (iP1 P0 I_r24_7 T_r24) = true := by decide +kernel
theorem w1_r24_7 : (iP2 P0 I_r24_7 T_r24).wf = true := by decide +kernel
theorem k1_r24_7 : check .leaf (iP2 P0 I_r24_7 T_r24) = true := by decide +kernel
theorem w2_r24_7 : (iP3 P0 I_r24_7 T_r24).wf = true := by decide +kernel
theorem k2_r24_7 : check .leaf (iP3 P0 I_r24_7 T_r24) = true := by decide +kernel
theorem w3_r24_7 : (iP4 P0 I_r24_7 T_r24).wf = true := by decide +kernel
theorem k3_r24_7 : check .leaf (iP4 P0 I_r24_7 T_r24) = true := by decide +kernel
theorem bx_r24_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_7 w0_r24_7 w1_r24_7 w2_r24_7 w3_r24_7 k0_r24_7 k1_r24_7 k2_r24_7 k3_r24_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_8 : Iv := ⟨(3/8), (1/2), (23617/50000), (40657/50000), (1643/2500), (24521/25000), (13863/20000), (82667/100000), (7/16)⟩
theorem ok_r24_8 : okI P0 I_r24_8 = true := by decide +kernel
theorem w0_r24_8 : (iP1 P0 I_r24_8 T_r24).wf = true := by decide +kernel
theorem k0_r24_8 : check .leaf (iP1 P0 I_r24_8 T_r24) = true := by decide +kernel
theorem w1_r24_8 : (iP2 P0 I_r24_8 T_r24).wf = true := by decide +kernel
theorem k1_r24_8 : check .leaf (iP2 P0 I_r24_8 T_r24) = true := by decide +kernel
theorem w2_r24_8 : (iP3 P0 I_r24_8 T_r24).wf = true := by decide +kernel
theorem k2_r24_8 : check .leaf (iP3 P0 I_r24_8 T_r24) = true := by decide +kernel
theorem w3_r24_8 : (iP4 P0 I_r24_8 T_r24).wf = true := by decide +kernel
theorem k3_r24_8 : check .leaf (iP4 P0 I_r24_8 T_r24) = true := by decide +kernel
theorem bx_r24_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_8 w0_r24_8 w1_r24_8 w2_r24_8 w3_r24_8 k0_r24_8 k1_r24_8 k2_r24_8 k3_r24_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_9 : Iv := ⟨(1/2), (5/8), (11811/20000), (94341/100000), (9781/12500), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_r24_9 : okI P0 I_r24_9 = true := by decide +kernel
theorem w0_r24_9 : (iP1 P0 I_r24_9 T_r24).wf = true := by decide +kernel
theorem k0_r24_9 : check .leaf (iP1 P0 I_r24_9 T_r24) = true := by decide +kernel
theorem w1_r24_9 : (iP2 P0 I_r24_9 T_r24).wf = true := by decide +kernel
theorem k1_r24_9 : check .leaf (iP2 P0 I_r24_9 T_r24) = true := by decide +kernel
theorem w2_r24_9 : (iP3 P0 I_r24_9 T_r24).wf = true := by decide +kernel
theorem k2_r24_9 : check .leaf (iP3 P0 I_r24_9 T_r24) = true := by decide +kernel
theorem w3_r24_9 : (iP4 P0 I_r24_9 T_r24).wf = true := by decide +kernel
theorem k3_r24_9 : check .leaf (iP4 P0 I_r24_9 T_r24) = true := by decide +kernel
theorem bx_r24_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_9 w0_r24_9 w1_r24_9 w2_r24_9 w3_r24_9 k0_r24_9 k1_r24_9 k2_r24_9 k3_r24_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_10 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_r24_10 : okI P0 I_r24_10 = true := by decide +kernel
theorem w0_r24_10 : (iP1 P0 I_r24_10 T_r24).wf = true := by decide +kernel
theorem k0_r24_10 : check .leaf (iP1 P0 I_r24_10 T_r24) = true := by decide +kernel
theorem w1_r24_10 : (iP2 P0 I_r24_10 T_r24).wf = true := by decide +kernel
theorem k1_r24_10 : check .leaf (iP2 P0 I_r24_10 T_r24) = true := by decide +kernel
theorem w2_r24_10 : (iP3 P0 I_r24_10 T_r24).wf = true := by decide +kernel
theorem k2_r24_10 : check .leaf (iP3 P0 I_r24_10 T_r24) = true := by decide +kernel
theorem w3_r24_10 : (iP4 P0 I_r24_10 T_r24).wf = true := by decide +kernel
theorem k3_r24_10 : check .leaf (iP4 P0 I_r24_10 T_r24) = true := by decide +kernel
theorem bx_r24_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_10 w0_r24_10 w1_r24_10 w2_r24_10 w3_r24_10 k0_r24_10 k1_r24_10 k2_r24_10 k3_r24_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_11 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_r24_11 : okI P0 I_r24_11 = true := by decide +kernel
theorem w0_r24_11 : (iP1 P0 I_r24_11 T_r24).wf = true := by decide +kernel
theorem k0_r24_11 : check .leaf (iP1 P0 I_r24_11 T_r24) = true := by decide +kernel
theorem w1_r24_11 : (iP2 P0 I_r24_11 T_r24).wf = true := by decide +kernel
theorem k1_r24_11 : check .leaf (iP2 P0 I_r24_11 T_r24) = true := by decide +kernel
theorem w2_r24_11 : (iP3 P0 I_r24_11 T_r24).wf = true := by decide +kernel
theorem k2_r24_11 : check .leaf (iP3 P0 I_r24_11 T_r24) = true := by decide +kernel
theorem w3_r24_11 : (iP4 P0 I_r24_11 T_r24).wf = true := by decide +kernel
theorem k3_r24_11 : check .leaf (iP4 P0 I_r24_11 T_r24) = true := by decide +kernel
theorem bx_r24_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_11 w0_r24_11 w1_r24_11 w2_r24_11 w3_r24_11 k0_r24_11 k1_r24_11 k2_r24_11 k3_r24_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_12 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_r24_12 : okI P0 I_r24_12 = true := by decide +kernel
theorem w0_r24_12 : (iP1 P0 I_r24_12 T_r24).wf = true := by decide +kernel
theorem k0_r24_12 : check .leaf (iP1 P0 I_r24_12 T_r24) = true := by decide +kernel
theorem w1_r24_12 : (iP2 P0 I_r24_12 T_r24).wf = true := by decide +kernel
theorem k1_r24_12 : check .leaf (iP2 P0 I_r24_12 T_r24) = true := by decide +kernel
theorem w2_r24_12 : (iP3 P0 I_r24_12 T_r24).wf = true := by decide +kernel
theorem k2_r24_12 : check .leaf (iP3 P0 I_r24_12 T_r24) = true := by decide +kernel
theorem w3_r24_12 : (iP4 P0 I_r24_12 T_r24).wf = true := by decide +kernel
theorem k3_r24_12 : check .leaf (iP4 P0 I_r24_12 T_r24) = true := by decide +kernel
theorem bx_r24_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_12 w0_r24_12 w1_r24_12 w2_r24_12 w3_r24_12 k0_r24_12 k1_r24_12 k2_r24_12 k3_r24_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_0 : Iv := ⟨(0), (1/128), (0), (1941/100000), (61/6250), (0), (121301/25000), (242601/50000), (1)⟩
theorem ok_a34_0 : okT P0 I_a34_0 = true := by decide +kernel
theorem w0_a34_0 : (tP1 P0 I_a34_0 T_a34).wf = true := by decide +kernel
theorem k0_a34_0 : check (.cut 2 .leaf .leaf) (tP1 P0 I_a34_0 T_a34) = true := by decide +kernel
theorem w1_a34_0 : (tP2 P0 I_a34_0 T_a34).wf = true := by decide +kernel
theorem k1_a34_0 : check .leaf (tP2 P0 I_a34_0 T_a34) = true := by decide +kernel
theorem w2_a34_0 : (tP3 P0 I_a34_0 T_a34).wf = true := by decide +kernel
theorem k2_a34_0 : check .leaf (tP3 P0 I_a34_0 T_a34) = true := by decide +kernel
theorem w3_a34_0 : (tP4 P0 I_a34_0 T_a34).wf = true := by decide +kernel
theorem k3_a34_0 : check .leaf (tP4 P0 I_a34_0 T_a34) = true := by decide +kernel
theorem bx_a34_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_a34_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  tail_sound ok_a34_0 w0_a34_0 w1_a34_0 w2_a34_0 w3_a34_0 k0_a34_0 k1_a34_0 k2_a34_0 k3_a34_0 M lo hi Y0 he1 x0 x1 hr
def I_a34_1 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_a34_1 : okI P0 I_a34_1 = true := by decide +kernel
theorem w0_a34_1 : (iP1 P0 I_a34_1 T_a34).wf = true := by decide +kernel
theorem k0_a34_1 : check .leaf (iP1 P0 I_a34_1 T_a34) = true := by decide +kernel
theorem w1_a34_1 : (iP2 P0 I_a34_1 T_a34).wf = true := by decide +kernel
theorem k1_a34_1 : check .leaf (iP2 P0 I_a34_1 T_a34) = true := by decide +kernel
theorem w2_a34_1 : (iP3 P0 I_a34_1 T_a34).wf = true := by decide +kernel
theorem k2_a34_1 : check .leaf (iP3 P0 I_a34_1 T_a34) = true := by decide +kernel
theorem w3_a34_1 : (iP4 P0 I_a34_1 T_a34).wf = true := by decide +kernel
theorem k3_a34_1 : check .leaf (iP4 P0 I_a34_1 T_a34) = true := by decide +kernel
theorem bx_a34_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_1 w0_a34_1 w1_a34_1 w2_a34_1 w3_a34_1 k0_a34_1 k1_a34_1 k2_a34_1 k3_a34_1 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
