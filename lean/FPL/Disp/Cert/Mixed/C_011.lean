import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 011

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1b_51 : Iv := ⟨(3/8), (13/32), (52361/100000), (30403/50000), (28337/50000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c1b_51 : okI P6 I_c1b_51 = true := by decide +kernel
theorem w0_c1b_51 : (iP1 P6 I_c1b_51 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_51 : check .leaf (iP1 P6 I_c1b_51 T_c1b) = true := by decide +kernel
theorem w1_c1b_51 : (iP2 P6 I_c1b_51 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_51 : check .leaf (iP2 P6 I_c1b_51 T_c1b) = true := by decide +kernel
theorem w2_c1b_51 : (iP3 P6 I_c1b_51 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_51 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P6 I_c1b_51 T_c1b) = true := by decide +kernel
theorem w3_c1b_51 : (iP4 P6 I_c1b_51 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_51 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P6 I_c1b_51 T_c1b) = true := by decide +kernel
theorem bx_c1b_51 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_51.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_51.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_51 w0_c1b_51 w1_c1b_51 w2_c1b_51 w3_c1b_51 k0_c1b_51 k1_c1b_51 k2_c1b_51 k3_c1b_51 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_52 : Iv := ⟨(13/32), (7/16), (27851/50000), (15407/25000), (5871/10000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c1b_52 : okI P7 I_c1b_52 = true := by decide +kernel
theorem w0_c1b_52 : (iP1 P7 I_c1b_52 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_52 : check .leaf (iP1 P7 I_c1b_52 T_c1b) = true := by decide +kernel
theorem w1_c1b_52 : (iP2 P7 I_c1b_52 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_52 : check .leaf (iP2 P7 I_c1b_52 T_c1b) = true := by decide +kernel
theorem w2_c1b_52 : (iP3 P7 I_c1b_52 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_52 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_c1b_52 T_c1b) = true := by decide +kernel
theorem w3_c1b_52 : (iP4 P7 I_c1b_52 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_52 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_c1b_52 T_c1b) = true := by decide +kernel
theorem bx_c1b_52 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_52.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_52.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_52 w0_c1b_52 w1_c1b_52 w2_c1b_52 w3_c1b_52 k0_c1b_52 k1_c1b_52 k2_c1b_52 k3_c1b_52 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_53 : Iv := ⟨(13/32), (7/16), (29143/50000), (257/400), (30657/50000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c1b_53 : okI P8 I_c1b_53 = true := by decide +kernel
theorem w0_c1b_53 : (iP1 P8 I_c1b_53 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_53 : check .leaf (iP1 P8 I_c1b_53 T_c1b) = true := by decide +kernel
theorem w1_c1b_53 : (iP2 P8 I_c1b_53 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_53 : check .leaf (iP2 P8 I_c1b_53 T_c1b) = true := by decide +kernel
theorem w2_c1b_53 : (iP3 P8 I_c1b_53 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_53 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P8 I_c1b_53 T_c1b) = true := by decide +kernel
theorem w3_c1b_53 : (iP4 P8 I_c1b_53 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_53 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P8 I_c1b_53 T_c1b) = true := by decide +kernel
theorem bx_c1b_53 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_53.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_53.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_53 w0_c1b_53 w1_c1b_53 w2_c1b_53 w3_c1b_53 k0_c1b_53 k1_c1b_53 k2_c1b_53 k3_c1b_53 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_54 : Iv := ⟨(7/16), (1/2), (53319/100000), (32551/50000), (11877/20000), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_c1b_54 : okI P5 I_c1b_54 = true := by decide +kernel
theorem w0_c1b_54 : (iP1 P5 I_c1b_54 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_54 : check .leaf (iP1 P5 I_c1b_54 T_c1b) = true := by decide +kernel
theorem w1_c1b_54 : (iP2 P5 I_c1b_54 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_54 : check .leaf (iP2 P5 I_c1b_54 T_c1b) = true := by decide +kernel
theorem w2_c1b_54 : (iP3 P5 I_c1b_54 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_54 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c1b_54 T_c1b) = true := by decide +kernel
theorem w3_c1b_54 : (iP4 P5 I_c1b_54 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_54 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c1b_54 T_c1b) = true := by decide +kernel
theorem bx_c1b_54 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_54.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_54.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_54 w0_c1b_54 w1_c1b_54 w2_c1b_54 w3_c1b_54 k0_c1b_54 k1_c1b_54 k2_c1b_54 k3_c1b_54 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_55 : Iv := ⟨(7/16), (15/32), (29467/50000), (64861/100000), (61943/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_c1b_55 : okI P7 I_c1b_55 = true := by decide +kernel
theorem w0_c1b_55 : (iP1 P7 I_c1b_55 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_55 : check .leaf (iP1 P7 I_c1b_55 T_c1b) = true := by decide +kernel
theorem w1_c1b_55 : (iP2 P7 I_c1b_55 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_55 : check .leaf (iP2 P7 I_c1b_55 T_c1b) = true := by decide +kernel
theorem w2_c1b_55 : (iP3 P7 I_c1b_55 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_55 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_c1b_55 T_c1b) = true := by decide +kernel
theorem w3_c1b_55 : (iP4 P7 I_c1b_55 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_55 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_c1b_55 T_c1b) = true := by decide +kernel
theorem bx_c1b_55 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_55.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_55.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_55 w0_c1b_55 w1_c1b_55 w2_c1b_55 w3_c1b_55 k0_c1b_55 k1_c1b_55 k2_c1b_55 k3_c1b_55 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_56 : Iv := ⟨(7/16), (15/32), (15407/25000), (3379/5000), (1293/2000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_c1b_56 : okI P8 I_c1b_56 = true := by decide +kernel
theorem w0_c1b_56 : (iP1 P8 I_c1b_56 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_56 : check .leaf (iP1 P8 I_c1b_56 T_c1b) = true := by decide +kernel
theorem w1_c1b_56 : (iP2 P8 I_c1b_56 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_56 : check .leaf (iP2 P8 I_c1b_56 T_c1b) = true := by decide +kernel
theorem w2_c1b_56 : (iP3 P8 I_c1b_56 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_56 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P8 I_c1b_56 T_c1b) = true := by decide +kernel
theorem w3_c1b_56 : (iP4 P8 I_c1b_56 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_56 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P8 I_c1b_56 T_c1b) = true := by decide +kernel
theorem bx_c1b_56 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_56.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_56.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_56 w0_c1b_56 w1_c1b_56 w2_c1b_56 w3_c1b_56 k0_c1b_56 k1_c1b_56 k2_c1b_56 k3_c1b_56 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_57 : Iv := ⟨(15/32), (1/2), (12413/20000), (67993/100000), (32537/50000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c1b_57 : okI P7 I_c1b_57 = true := by decide +kernel
theorem w0_c1b_57 : (iP1 P7 I_c1b_57 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_57 : check .leaf (iP1 P7 I_c1b_57 T_c1b) = true := by decide +kernel
theorem w1_c1b_57 : (iP2 P7 I_c1b_57 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_57 : check .leaf (iP2 P7 I_c1b_57 T_c1b) = true := by decide +kernel
theorem w2_c1b_57 : (iP3 P7 I_c1b_57 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_57 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_c1b_57 T_c1b) = true := by decide +kernel
theorem w3_c1b_57 : (iP4 P7 I_c1b_57 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_57 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_c1b_57 T_c1b) = true := by decide +kernel
theorem bx_c1b_57 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_57.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_57.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_57 w0_c1b_57 w1_c1b_57 w2_c1b_57 w3_c1b_57 k0_c1b_57 k1_c1b_57 k2_c1b_57 k3_c1b_57 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_58 : Iv := ⟨(15/32), (1/2), (64861/100000), (70803/100000), (67877/100000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c1b_58 : okI P8 I_c1b_58 = true := by decide +kernel
theorem w0_c1b_58 : (iP1 P8 I_c1b_58 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_58 : check .leaf (iP1 P8 I_c1b_58 T_c1b) = true := by decide +kernel
theorem w1_c1b_58 : (iP2 P8 I_c1b_58 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_58 : check .leaf (iP2 P8 I_c1b_58 T_c1b) = true := by decide +kernel
theorem w2_c1b_58 : (iP3 P8 I_c1b_58 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_58 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P8 I_c1b_58 T_c1b) = true := by decide +kernel
theorem w3_c1b_58 : (iP4 P8 I_c1b_58 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_58 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP4 P8 I_c1b_58 T_c1b) = true := by decide +kernel
theorem bx_c1b_58 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_58.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_58.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_58 w0_c1b_58 w1_c1b_58 w2_c1b_58 w3_c1b_58 k0_c1b_58 k1_c1b_58 k2_c1b_58 k3_c1b_58 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_59 : Iv := ⟨(3/8), (13/32), (28619/50000), (32831/50000), (3077/5000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c1b_59 : okI P3 I_c1b_59 = true := by decide +kernel
theorem w0_c1b_59 : (iP1 P3 I_c1b_59 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_59 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c1b_59 T_c1b) = true := by decide +kernel
theorem w1_c1b_59 : (iP2 P3 I_c1b_59 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_59 : check .leaf (iP2 P3 I_c1b_59 T_c1b) = true := by decide +kernel
theorem w2_c1b_59 : (iP3 P3 I_c1b_59 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_59 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P3 I_c1b_59 T_c1b) = true := by decide +kernel
theorem w3_c1b_59 : (iP4 P3 I_c1b_59 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_59 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P3 I_c1b_59 T_c1b) = true := by decide +kernel
theorem bx_c1b_59 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_59.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_59.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_59 w0_c1b_59 w1_c1b_59 w2_c1b_59 w3_c1b_59 k0_c1b_59 k1_c1b_59 k2_c1b_59 k3_c1b_59 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_60 : Iv := ⟨(13/32), (7/16), (30403/50000), (34649/50000), (8143/12500), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c1b_60 : okI P3 I_c1b_60 = true := by decide +kernel
theorem w0_c1b_60 : (iP1 P3 I_c1b_60 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_60 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c1b_60 T_c1b) = true := by decide +kernel
theorem w1_c1b_60 : (iP2 P3 I_c1b_60 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_60 : check .leaf (iP2 P3 I_c1b_60 T_c1b) = true := by decide +kernel
theorem w2_c1b_60 : (iP3 P3 I_c1b_60 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_60 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P3 I_c1b_60 T_c1b) = true := by decide +kernel
theorem w3_c1b_60 : (iP4 P3 I_c1b_60 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_60 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 0 .leaf .leaf) .leaf) .leaf))) (iP4 P3 I_c1b_60 T_c1b) = true := by decide +kernel
theorem bx_c1b_60 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_60.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_60.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_60 w0_c1b_60 w1_c1b_60 w2_c1b_60 w3_c1b_60 k0_c1b_60 k1_c1b_60 k2_c1b_60 k3_c1b_60 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_61 : Iv := ⟨(3/8), (7/16), (61889/100000), (9263/12500), (8523/12500), (24521/25000), (82669/100000), (45039/50000), (13/32)⟩
theorem ok_c1b_61 : okI P4 I_c1b_61 = true := by decide +kernel
theorem w0_c1b_61 : (iP1 P4 I_c1b_61 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_61 : check (.cut 2 .leaf .leaf) (iP1 P4 I_c1b_61 T_c1b) = true := by decide +kernel
theorem w1_c1b_61 : (iP2 P4 I_c1b_61 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_61 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c1b_61 T_c1b) = true := by decide +kernel
theorem w2_c1b_61 : (iP3 P4 I_c1b_61 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_61 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P4 I_c1b_61 T_c1b) = true := by decide +kernel
theorem w3_c1b_61 : (iP4 P4 I_c1b_61 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_61 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P4 I_c1b_61 T_c1b) = true := by decide +kernel
theorem bx_c1b_61 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_61.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_61.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_61 w0_c1b_61 w1_c1b_61 w2_c1b_61 w3_c1b_61 k0_c1b_61 k1_c1b_61 k2_c1b_61 k3_c1b_61 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_62 : Iv := ⟨(7/16), (15/32), (257/400), (17557/25000), (13457/20000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_c1b_62 : okI P11 I_c1b_62 = true := by decide +kernel
theorem w0_c1b_62 : (iP1 P11 I_c1b_62 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_62 : check .leaf (iP1 P11 I_c1b_62 T_c1b) = true := by decide +kernel
theorem w1_c1b_62 : (iP2 P11 I_c1b_62 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_62 : check .leaf (iP2 P11 I_c1b_62 T_c1b) = true := by decide +kernel
theorem w2_c1b_62 : (iP3 P11 I_c1b_62 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_62 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P11 I_c1b_62 T_c1b) = true := by decide +kernel
theorem w3_c1b_62 : (iP4 P11 I_c1b_62 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_62 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P11 I_c1b_62 T_c1b) = true := by decide +kernel
theorem bx_c1b_62 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_62.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_62.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_62 w0_c1b_62 w1_c1b_62 w2_c1b_62 w3_c1b_62 k0_c1b_62 k1_c1b_62 k2_c1b_62 k3_c1b_62 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_63 : Iv := ⟨(7/16), (15/32), (33403/50000), (72807/100000), (69853/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_c1b_63 : okI P12 I_c1b_63 = true := by decide +kernel
theorem w0_c1b_63 : (iP1 P12 I_c1b_63 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_63 : check .leaf (iP1 P12 I_c1b_63 T_c1b) = true := by decide +kernel
theorem w1_c1b_63 : (iP2 P12 I_c1b_63 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_63 : check .leaf (iP2 P12 I_c1b_63 T_c1b) = true := by decide +kernel
theorem w2_c1b_63 : (iP3 P12 I_c1b_63 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_63 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P12 I_c1b_63 T_c1b) = true := by decide +kernel
theorem w3_c1b_63 : (iP4 P12 I_c1b_63 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_63 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P12 I_c1b_63 T_c1b) = true := by decide +kernel
theorem bx_c1b_63 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_63.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_63.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_63 w0_c1b_63 w1_c1b_63 w2_c1b_63 w3_c1b_63 k0_c1b_63 k1_c1b_63 k2_c1b_63 k3_c1b_63 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_64 : Iv := ⟨(15/32), (1/2), (3379/5000), (2298/3125), (17651/25000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c1b_64 : okI P11 I_c1b_64 = true := by decide +kernel
theorem w0_c1b_64 : (iP1 P11 I_c1b_64 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_64 : check .leaf (iP1 P11 I_c1b_64 T_c1b) = true := by decide +kernel
theorem w1_c1b_64 : (iP2 P11 I_c1b_64 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_64 : check .leaf (iP2 P11 I_c1b_64 T_c1b) = true := by decide +kernel
theorem w2_c1b_64 : (iP3 P11 I_c1b_64 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_64 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P11 I_c1b_64 T_c1b) = true := by decide +kernel
theorem w3_c1b_64 : (iP4 P11 I_c1b_64 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_64 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P11 I_c1b_64 T_c1b) = true := by decide +kernel
theorem bx_c1b_64 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_64.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_64.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_64 w0_c1b_64 w1_c1b_64 w2_c1b_64 w3_c1b_64 k0_c1b_64 k1_c1b_64 k2_c1b_64 k3_c1b_64 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_65 : Iv := ⟨(15/32), (1/2), (17557/25000), (76197/100000), (36629/50000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c1b_65 : okI P12 I_c1b_65 = true := by decide +kernel
theorem w0_c1b_65 : (iP1 P12 I_c1b_65 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_65 : check .leaf (iP1 P12 I_c1b_65 T_c1b) = true := by decide +kernel
theorem w1_c1b_65 : (iP2 P12 I_c1b_65 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_65 : check .leaf (iP2 P12 I_c1b_65 T_c1b) = true := by decide +kernel
theorem w2_c1b_65 : (iP3 P12 I_c1b_65 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_65 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P12 I_c1b_65 T_c1b) = true := by decide +kernel
theorem w3_c1b_65 : (iP4 P12 I_c1b_65 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_65 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P12 I_c1b_65 T_c1b) = true := by decide +kernel
theorem bx_c1b_65 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_65.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_65.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_65 w0_c1b_65 w1_c1b_65 w2_c1b_65 w3_c1b_65 k0_c1b_65 k1_c1b_65 k2_c1b_65 k3_c1b_65 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_66 : Iv := ⟨(7/16), (1/2), (34649/50000), (40657/50000), (2359/3125), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_c1b_66 : okI P4 I_c1b_66 = true := by decide +kernel
theorem w0_c1b_66 : (iP1 P4 I_c1b_66 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_66 : check (.cut 2 .leaf .leaf) (iP1 P4 I_c1b_66 T_c1b) = true := by decide +kernel
theorem w1_c1b_66 : (iP2 P4 I_c1b_66 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_66 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c1b_66 T_c1b) = true := by decide +kernel
theorem w2_c1b_66 : (iP3 P4 I_c1b_66 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_66 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c1b_66 T_c1b) = true := by decide +kernel
theorem w3_c1b_66 : (iP4 P4 I_c1b_66 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_66 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c1b_66 T_c1b) = true := by decide +kernel
theorem bx_c1b_66 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_66.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_66.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_66 w0_c1b_66 w1_c1b_66 w2_c1b_66 w3_c1b_66 k0_c1b_66 k1_c1b_66 k2_c1b_66 k3_c1b_66 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_67 : Iv := ⟨(1/2), (5/8), (11811/20000), (76401/100000), (13621/20000), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_c1b_67 : okI P5 I_c1b_67 = true := by decide +kernel
theorem w0_c1b_67 : (iP1 P5 I_c1b_67 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_67 : check .leaf (iP1 P5 I_c1b_67 T_c1b) = true := by decide +kernel
theorem w1_c1b_67 : (iP2 P5 I_c1b_67 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_67 : check .leaf (iP2 P5 I_c1b_67 T_c1b) = true := by decide +kernel
theorem w2_c1b_67 : (iP3 P5 I_c1b_67 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_67 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P5 I_c1b_67 T_c1b) = true := by decide +kernel
theorem w3_c1b_67 : (iP4 P5 I_c1b_67 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_67 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c1b_67 T_c1b) = true := by decide +kernel
theorem bx_c1b_67 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_67.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_67.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_67 w0_c1b_67 w1_c1b_67 w2_c1b_67 w3_c1b_67 k0_c1b_67 k1_c1b_67 k2_c1b_67 k3_c1b_67 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_68 : Iv := ⟨(1/2), (17/32), (32551/50000), (7103/10000), (68111/100000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c1b_68 : okI P7 I_c1b_68 = true := by decide +kernel
theorem w0_c1b_68 : (iP1 P7 I_c1b_68 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_68 : check .leaf (iP1 P7 I_c1b_68 T_c1b) = true := by decide +kernel
theorem w1_c1b_68 : (iP2 P7 I_c1b_68 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_68 : check .leaf (iP2 P7 I_c1b_68 T_c1b) = true := by decide +kernel
theorem w2_c1b_68 : (iP3 P7 I_c1b_68 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_68 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_c1b_68 T_c1b) = true := by decide +kernel
theorem w3_c1b_68 : (iP4 P7 I_c1b_68 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_68 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_c1b_68 T_c1b) = true := by decide +kernel
theorem bx_c1b_68 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_68.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_68.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_68 w0_c1b_68 w1_c1b_68 w2_c1b_68 w3_c1b_68 k0_c1b_68 k1_c1b_68 k2_c1b_68 k3_c1b_68 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_69 : Iv := ⟨(1/2), (33/64), (67993/100000), (9047/12500), (7021/10000), (13863/20000), (33119/50000), (16941/25000), (65/128)⟩
theorem ok_c1b_69 : okI P8 I_c1b_69 = true := by decide +kernel
theorem w0_c1b_69 : (iP1 P8 I_c1b_69 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_69 : check .leaf (iP1 P8 I_c1b_69 T_c1b) = true := by decide +kernel
theorem w1_c1b_69 : (iP2 P8 I_c1b_69 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_69 : check .leaf (iP2 P8 I_c1b_69 T_c1b) = true := by decide +kernel
theorem w2_c1b_69 : (iP3 P8 I_c1b_69 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_69 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P8 I_c1b_69 T_c1b) = true := by decide +kernel
theorem w3_c1b_69 : (iP4 P8 I_c1b_69 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_69 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P8 I_c1b_69 T_c1b) = true := by decide +kernel
theorem bx_c1b_69 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_69.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_69.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_69 w0_c1b_69 w1_c1b_69 w2_c1b_69 w3_c1b_69 k0_c1b_69 k1_c1b_69 k2_c1b_69 k3_c1b_69 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_70 : Iv := ⟨(33/64), (17/32), (69523/100000), (2957/4000), (71749/100000), (33119/50000), (63253/100000), (64733/100000), (67/128)⟩
theorem ok_c1b_70 : okI P8 I_c1b_70 = true := by decide +kernel
theorem w0_c1b_70 : (iP1 P8 I_c1b_70 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_70 : check .leaf (iP1 P8 I_c1b_70 T_c1b) = true := by decide +kernel
theorem w1_c1b_70 : (iP2 P8 I_c1b_70 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_70 : check .leaf (iP2 P8 I_c1b_70 T_c1b) = true := by decide +kernel
theorem w2_c1b_70 : (iP3 P8 I_c1b_70 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_70 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P8 I_c1b_70 T_c1b) = true := by decide +kernel
theorem w3_c1b_70 : (iP4 P8 I_c1b_70 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_70 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P8 I_c1b_70 T_c1b) = true := by decide +kernel
theorem bx_c1b_70 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_70.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_70.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_70 w0_c1b_70 w1_c1b_70 w2_c1b_70 w3_c1b_70 k0_c1b_70 k1_c1b_70 k2_c1b_70 k3_c1b_70 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_71 : Iv := ⟨(17/32), (9/16), (4253/6250), (73977/100000), (35529/50000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c1b_71 : okI P7 I_c1b_71 = true := by decide +kernel
theorem w0_c1b_71 : (iP1 P7 I_c1b_71 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_71 : check .leaf (iP1 P7 I_c1b_71 T_c1b) = true := by decide +kernel
theorem w1_c1b_71 : (iP2 P7 I_c1b_71 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_71 : check .leaf (iP2 P7 I_c1b_71 T_c1b) = true := by decide +kernel
theorem w2_c1b_71 : (iP3 P7 I_c1b_71 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_71 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P7 I_c1b_71 T_c1b) = true := by decide +kernel
theorem w3_c1b_71 : (iP4 P7 I_c1b_71 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_71 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P7 I_c1b_71 T_c1b) = true := by decide +kernel
theorem bx_c1b_71 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_71.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_71.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_71 w0_c1b_71 w1_c1b_71 w2_c1b_71 w3_c1b_71 k0_c1b_71 k1_c1b_71 k2_c1b_71 k3_c1b_71 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_72 : Iv := ⟨(17/32), (35/64), (7103/10000), (1509/2000), (36633/50000), (63253/100000), (30177/50000), (1931/3125), (69/128)⟩
theorem ok_c1b_72 : okI P8 I_c1b_72 = true := by decide +kernel
theorem w0_c1b_72 : (iP1 P8 I_c1b_72 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_72 : check .leaf (iP1 P8 I_c1b_72 T_c1b) = true := by decide +kernel
theorem w1_c1b_72 : (iP2 P8 I_c1b_72 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_72 : check .leaf (iP2 P8 I_c1b_72 T_c1b) = true := by decide +kernel
theorem w2_c1b_72 : (iP3 P8 I_c1b_72 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_72 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P8 I_c1b_72 T_c1b) = true := by decide +kernel
theorem w3_c1b_72 : (iP4 P8 I_c1b_72 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_72 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P8 I_c1b_72 T_c1b) = true := by decide +kernel
theorem bx_c1b_72 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_72.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_72.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_72 w0_c1b_72 w1_c1b_72 w2_c1b_72 w3_c1b_72 k0_c1b_72 k1_c1b_72 k2_c1b_72 k3_c1b_72 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_73 : Iv := ⟨(35/64), (9/16), (36257/50000), (9619/12500), (74759/100000), (30177/50000), (57537/100000), (29467/50000), (71/128)⟩
theorem ok_c1b_73 : okI P8 I_c1b_73 = true := by decide +kernel
theorem w0_c1b_73 : (iP1 P8 I_c1b_73 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_73 : check .leaf (iP1 P8 I_c1b_73 T_c1b) = true := by decide +kernel
theorem w1_c1b_73 : (iP2 P8 I_c1b_73 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_73 : check .leaf (iP2 P8 I_c1b_73 T_c1b) = true := by decide +kernel
theorem w2_c1b_73 : (iP3 P8 I_c1b_73 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_73 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P8 I_c1b_73 T_c1b) = true := by decide +kernel
theorem w3_c1b_73 : (iP4 P8 I_c1b_73 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_73 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P8 I_c1b_73 T_c1b) = true := by decide +kernel
theorem bx_c1b_73 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_73.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_73.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_73 w0_c1b_73 w1_c1b_73 w2_c1b_73 w3_c1b_73 k0_c1b_73 k1_c1b_73 k2_c1b_73 k3_c1b_73 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
