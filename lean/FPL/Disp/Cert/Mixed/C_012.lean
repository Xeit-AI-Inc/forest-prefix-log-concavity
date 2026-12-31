import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 012

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1b_74 : Iv := ⟨(9/16), (5/8), (70911/100000), (79623/100000), (75363/100000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_c1b_74 : okI P7 I_c1b_74 = true := by decide +kernel
theorem w0_c1b_74 : (iP1 P7 I_c1b_74 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_74 : check .leaf (iP1 P7 I_c1b_74 T_c1b) = true := by decide +kernel
theorem w1_c1b_74 : (iP2 P7 I_c1b_74 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_74 : check .leaf (iP2 P7 I_c1b_74 T_c1b) = true := by decide +kernel
theorem w2_c1b_74 : (iP3 P7 I_c1b_74 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_74 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P7 I_c1b_74 T_c1b) = true := by decide +kernel
theorem w3_c1b_74 : (iP4 P7 I_c1b_74 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_74 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P7 I_c1b_74 T_c1b) = true := by decide +kernel
theorem bx_c1b_74 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_74.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_74.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_74 w0_c1b_74 w1_c1b_74 w2_c1b_74 w3_c1b_74 k0_c1b_74 k1_c1b_74 k2_c1b_74 k3_c1b_74 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_75 : Iv := ⟨(9/16), (19/32), (73977/100000), (78377/100000), (76203/100000), (57537/100000), (5213/10000), (13699/25000), (37/64)⟩
theorem ok_c1b_75 : okI P15 I_c1b_75 = true := by decide +kernel
theorem w0_c1b_75 : (iP1 P15 I_c1b_75 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_75 : check .leaf (iP1 P15 I_c1b_75 T_c1b) = true := by decide +kernel
theorem w1_c1b_75 : (iP2 P15 I_c1b_75 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_75 : check .leaf (iP2 P15 I_c1b_75 T_c1b) = true := by decide +kernel
theorem w2_c1b_75 : (iP3 P15 I_c1b_75 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_75 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P15 I_c1b_75 T_c1b) = true := by decide +kernel
theorem w3_c1b_75 : (iP4 P15 I_c1b_75 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_75 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P15 I_c1b_75 T_c1b) = true := by decide +kernel
theorem bx_c1b_75 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P15.lo:ℝ) ≤ l) (hi : l ≤ (P15.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_75.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_75.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_75 w0_c1b_75 w1_c1b_75 w2_c1b_75 w3_c1b_75 k0_c1b_75 k1_c1b_75 k2_c1b_75 k3_c1b_75 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_76 : Iv := ⟨(9/16), (19/32), (18869/25000), (79891/100000), (77709/100000), (57537/100000), (5213/10000), (13699/25000), (37/64)⟩
theorem ok_c1b_76 : okI P16 I_c1b_76 = true := by decide +kernel
theorem w0_c1b_76 : (iP1 P16 I_c1b_76 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_76 : check .leaf (iP1 P16 I_c1b_76 T_c1b) = true := by decide +kernel
theorem w1_c1b_76 : (iP2 P16 I_c1b_76 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_76 : check .leaf (iP2 P16 I_c1b_76 T_c1b) = true := by decide +kernel
theorem w2_c1b_76 : (iP3 P16 I_c1b_76 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_76 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P16 I_c1b_76 T_c1b) = true := by decide +kernel
theorem w3_c1b_76 : (iP4 P16 I_c1b_76 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_76 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P16 I_c1b_76 T_c1b) = true := by decide +kernel
theorem bx_c1b_76 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P16.lo:ℝ) ≤ l) (hi : l ≤ (P16.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_76.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_76.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_76 w0_c1b_76 w1_c1b_76 w2_c1b_76 w3_c1b_76 k0_c1b_76 k1_c1b_76 k2_c1b_76 k3_c1b_76 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_77 : Iv := ⟨(19/32), (5/8), (1921/2500), (20299/25000), (79043/100000), (5213/10000), (47001/100000), (49531/100000), (39/64)⟩
theorem ok_c1b_77 : okI P15 I_c1b_77 = true := by decide +kernel
theorem w0_c1b_77 : (iP1 P15 I_c1b_77 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_77 : check .leaf (iP1 P15 I_c1b_77 T_c1b) = true := by decide +kernel
theorem w1_c1b_77 : (iP2 P15 I_c1b_77 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_77 : check .leaf (iP2 P15 I_c1b_77 T_c1b) = true := by decide +kernel
theorem w2_c1b_77 : (iP3 P15 I_c1b_77 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_77 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P15 I_c1b_77 T_c1b) = true := by decide +kernel
theorem w3_c1b_77 : (iP4 P15 I_c1b_77 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_77 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P15 I_c1b_77 T_c1b) = true := by decide +kernel
theorem bx_c1b_77 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P15.lo:ℝ) ≤ l) (hi : l ≤ (P15.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_77.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_77.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_77 w0_c1b_77 w1_c1b_77 w2_c1b_77 w3_c1b_77 k0_c1b_77 k1_c1b_77 k2_c1b_77 k3_c1b_77 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_78 : Iv := ⟨(19/32), (5/8), (78377/100000), (16549/20000), (40293/50000), (5213/10000), (47001/100000), (49531/100000), (39/64)⟩
theorem ok_c1b_78 : okI P16 I_c1b_78 = true := by decide +kernel
theorem w0_c1b_78 : (iP1 P16 I_c1b_78 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_78 : check .leaf (iP1 P16 I_c1b_78 T_c1b) = true := by decide +kernel
theorem w1_c1b_78 : (iP2 P16 I_c1b_78 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_78 : check .leaf (iP2 P16 I_c1b_78 T_c1b) = true := by decide +kernel
theorem w2_c1b_78 : (iP3 P16 I_c1b_78 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_78 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P16 I_c1b_78 T_c1b) = true := by decide +kernel
theorem w3_c1b_78 : (iP4 P16 I_c1b_78 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_78 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P16 I_c1b_78 T_c1b) = true := by decide +kernel
theorem bx_c1b_78 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P16.lo:ℝ) ≤ l) (hi : l ≤ (P16.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_78.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_78.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_78 w0_c1b_78 w1_c1b_78 w2_c1b_78 w3_c1b_78 k0_c1b_78 k1_c1b_78 k2_c1b_78 k3_c1b_78 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_79 : Iv := ⟨(1/2), (17/32), (70803/100000), (38369/50000), (9227/12500), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c1b_79 : okI P11 I_c1b_79 = true := by decide +kernel
theorem w0_c1b_79 : (iP1 P11 I_c1b_79 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_79 : check .leaf (iP1 P11 I_c1b_79 T_c1b) = true := by decide +kernel
theorem w1_c1b_79 : (iP2 P11 I_c1b_79 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_79 : check .leaf (iP2 P11 I_c1b_79 T_c1b) = true := by decide +kernel
theorem w2_c1b_79 : (iP3 P11 I_c1b_79 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_79 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P11 I_c1b_79 T_c1b) = true := by decide +kernel
theorem w3_c1b_79 : (iP4 P11 I_c1b_79 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_79 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP4 P11 I_c1b_79 T_c1b) = true := by decide +kernel
theorem bx_c1b_79 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_79.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_79.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_79 w0_c1b_79 w1_c1b_79 w2_c1b_79 w3_c1b_79 k0_c1b_79 k1_c1b_79 k2_c1b_79 k3_c1b_79 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_80 : Iv := ⟨(1/2), (17/32), (2298/3125), (3179/4000), (76551/100000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_c1b_80 : okI P12 I_c1b_80 = true := by decide +kernel
theorem w0_c1b_80 : (iP1 P12 I_c1b_80 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_80 : check .leaf (iP1 P12 I_c1b_80 T_c1b) = true := by decide +kernel
theorem w1_c1b_80 : (iP2 P12 I_c1b_80 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_80 : check .leaf (iP2 P12 I_c1b_80 T_c1b) = true := by decide +kernel
theorem w2_c1b_80 : (iP3 P12 I_c1b_80 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_80 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P12 I_c1b_80 T_c1b) = true := by decide +kernel
theorem w3_c1b_80 : (iP4 P12 I_c1b_80 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_80 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P12 I_c1b_80 T_c1b) = true := by decide +kernel
theorem bx_c1b_80 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_80.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_80.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_80 w0_c1b_80 w1_c1b_80 w2_c1b_80 w3_c1b_80 k0_c1b_80 k1_c1b_80 k2_c1b_80 k3_c1b_80 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_81 : Iv := ⟨(17/32), (35/64), (2957/4000), (39151/50000), (76139/100000), (63253/100000), (30177/50000), (1931/3125), (69/128)⟩
theorem ok_c1b_81 : okI P11 I_c1b_81 = true := by decide +kernel
theorem w0_c1b_81 : (iP1 P11 I_c1b_81 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_81 : check .leaf (iP1 P11 I_c1b_81 T_c1b) = true := by decide +kernel
theorem w1_c1b_81 : (iP2 P11 I_c1b_81 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_81 : check .leaf (iP2 P11 I_c1b_81 T_c1b) = true := by decide +kernel
theorem w2_c1b_81 : (iP3 P11 I_c1b_81 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_81 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P11 I_c1b_81 T_c1b) = true := by decide +kernel
theorem w3_c1b_81 : (iP4 P11 I_c1b_81 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_81 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P11 I_c1b_81 T_c1b) = true := by decide +kernel
theorem bx_c1b_81 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_81.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_81.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_81 w0_c1b_81 w1_c1b_81 w2_c1b_81 w3_c1b_81 k0_c1b_81 k1_c1b_81 k2_c1b_81 k3_c1b_81 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_82 : Iv := ⟨(35/64), (9/16), (1509/2000), (79841/100000), (77671/100000), (30177/50000), (57537/100000), (29467/50000), (71/128)⟩
theorem ok_c1b_82 : okI P11 I_c1b_82 = true := by decide +kernel
theorem w0_c1b_82 : (iP1 P11 I_c1b_82 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_82 : check .leaf (iP1 P11 I_c1b_82 T_c1b) = true := by decide +kernel
theorem w1_c1b_82 : (iP2 P11 I_c1b_82 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_82 : check .leaf (iP2 P11 I_c1b_82 T_c1b) = true := by decide +kernel
theorem w2_c1b_82 : (iP3 P11 I_c1b_82 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_82 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P11 I_c1b_82 T_c1b) = true := by decide +kernel
theorem w3_c1b_82 : (iP4 P11 I_c1b_82 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_82 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P11 I_c1b_82 T_c1b) = true := by decide +kernel
theorem bx_c1b_82 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_82.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_82.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_82 w0_c1b_82 w1_c1b_82 w2_c1b_82 w3_c1b_82 k0_c1b_82 k1_c1b_82 k2_c1b_82 k3_c1b_82 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_83 : Iv := ⟨(17/32), (9/16), (38369/50000), (1653/2000), (79739/100000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_c1b_83 : okI P12 I_c1b_83 = true := by decide +kernel
theorem w0_c1b_83 : (iP1 P12 I_c1b_83 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_83 : check .leaf (iP1 P12 I_c1b_83 T_c1b) = true := by decide +kernel
theorem w1_c1b_83 : (iP2 P12 I_c1b_83 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_83 : check .leaf (iP2 P12 I_c1b_83 T_c1b) = true := by decide +kernel
theorem w2_c1b_83 : (iP3 P12 I_c1b_83 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_83 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P12 I_c1b_83 T_c1b) = true := by decide +kernel
theorem w3_c1b_83 : (iP4 P12 I_c1b_83 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_83 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P12 I_c1b_83 T_c1b) = true := by decide +kernel
theorem bx_c1b_83 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_83.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_83.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_83 w0_c1b_83 w1_c1b_83 w2_c1b_83 w3_c1b_83 k0_c1b_83 k1_c1b_83 k2_c1b_83 k3_c1b_83 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_84 : Iv := ⟨(1/2), (9/16), (76197/100000), (2201/2500), (16459/20000), (13863/20000), (57537/100000), (15813/25000), (17/32)⟩
theorem ok_c1b_84 : okI P4 I_c1b_84 = true := by decide +kernel
theorem w0_c1b_84 : (iP1 P4 I_c1b_84 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_84 : check .leaf (iP1 P4 I_c1b_84 T_c1b) = true := by decide +kernel
theorem w1_c1b_84 : (iP2 P4 I_c1b_84 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_84 : check .leaf (iP2 P4 I_c1b_84 T_c1b) = true := by decide +kernel
theorem w2_c1b_84 : (iP3 P4 I_c1b_84 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_84 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c1b_84 T_c1b) = true := by decide +kernel
theorem w3_c1b_84 : (iP4 P4 I_c1b_84 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_84 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c1b_84 T_c1b) = true := by decide +kernel
theorem bx_c1b_84 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_84.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_84.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_84 w0_c1b_84 w1_c1b_84 w2_c1b_84 w3_c1b_84 k0_c1b_84 k1_c1b_84 k2_c1b_84 k3_c1b_84 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_85 : Iv := ⟨(9/16), (37/64), (9619/12500), (40679/50000), (79181/100000), (57537/100000), (54797/100000), (14039/25000), (73/128)⟩
theorem ok_c1b_85 : okI P11 I_c1b_85 = true := by decide +kernel
theorem w0_c1b_85 : (iP1 P11 I_c1b_85 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_85 : check .leaf (iP1 P11 I_c1b_85 T_c1b) = true := by decide +kernel
theorem w1_c1b_85 : (iP2 P11 I_c1b_85 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_85 : check .leaf (iP2 P11 I_c1b_85 T_c1b) = true := by decide +kernel
theorem w2_c1b_85 : (iP3 P11 I_c1b_85 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_85 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P11 I_c1b_85 T_c1b) = true := by decide +kernel
theorem w3_c1b_85 : (iP4 P11 I_c1b_85 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_85 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P11 I_c1b_85 T_c1b) = true := by decide +kernel
theorem bx_c1b_85 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_85.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_85.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_85 w0_c1b_85 w1_c1b_85 w2_c1b_85 w3_c1b_85 k0_c1b_85 k1_c1b_85 k2_c1b_85 k3_c1b_85 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_86 : Iv := ⟨(37/64), (19/32), (2451/3125), (82851/100000), (80667/100000), (54797/100000), (5213/10000), (26727/50000), (75/128)⟩
theorem ok_c1b_86 : okI P11 I_c1b_86 = true := by decide +kernel
theorem w0_c1b_86 : (iP1 P11 I_c1b_86 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_86 : check .leaf (iP1 P11 I_c1b_86 T_c1b) = true := by decide +kernel
theorem w1_c1b_86 : (iP2 P11 I_c1b_86 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_86 : check .leaf (iP2 P11 I_c1b_86 T_c1b) = true := by decide +kernel
theorem w2_c1b_86 : (iP3 P11 I_c1b_86 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_86 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P11 I_c1b_86 T_c1b) = true := by decide +kernel
theorem w3_c1b_86 : (iP4 P11 I_c1b_86 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_86 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P11 I_c1b_86 T_c1b) = true := by decide +kernel
theorem bx_c1b_86 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_86.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_86.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_86 w0_c1b_86 w1_c1b_86 w2_c1b_86 w3_c1b_86 k0_c1b_86 k1_c1b_86 k2_c1b_86 k3_c1b_86 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_87 : Iv := ⟨(9/16), (19/32), (79841/100000), (42863/50000), (82829/100000), (57537/100000), (5213/10000), (13699/25000), (37/64)⟩
theorem ok_c1b_87 : okI P12 I_c1b_87 = true := by decide +kernel
theorem w0_c1b_87 : (iP1 P12 I_c1b_87 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_87 : check .leaf (iP1 P12 I_c1b_87 T_c1b) = true := by decide +kernel
theorem w1_c1b_87 : (iP2 P12 I_c1b_87 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_87 : check .leaf (iP2 P12 I_c1b_87 T_c1b) = true := by decide +kernel
theorem w2_c1b_87 : (iP3 P12 I_c1b_87 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_87 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P12 I_c1b_87 T_c1b) = true := by decide +kernel
theorem w3_c1b_87 : (iP4 P12 I_c1b_87 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_87 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P12 I_c1b_87 T_c1b) = true := by decide +kernel
theorem bx_c1b_87 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_87.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_87.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_87 w0_c1b_87 w1_c1b_87 w2_c1b_87 w3_c1b_87 k0_c1b_87 k1_c1b_87 k2_c1b_87 k3_c1b_87 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_88 : Iv := ⟨(19/32), (5/8), (79891/100000), (8427/10000), (41053/50000), (5213/10000), (47001/100000), (49531/100000), (39/64)⟩
theorem ok_c1b_88 : okI P17 I_c1b_88 = true := by decide +kernel
theorem w0_c1b_88 : (iP1 P17 I_c1b_88 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_88 : check .leaf (iP1 P17 I_c1b_88 T_c1b) = true := by decide +kernel
theorem w1_c1b_88 : (iP2 P17 I_c1b_88 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_88 : check .leaf (iP2 P17 I_c1b_88 T_c1b) = true := by decide +kernel
theorem w2_c1b_88 : (iP3 P17 I_c1b_88 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_88 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P17 I_c1b_88 T_c1b) = true := by decide +kernel
theorem w3_c1b_88 : (iP4 P17 I_c1b_88 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_88 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P17 I_c1b_88 T_c1b) = true := by decide +kernel
theorem bx_c1b_88 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P17.lo:ℝ) ≤ l) (hi : l ≤ (P17.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_88.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_88.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_88 w0_c1b_88 w1_c1b_88 w2_c1b_88 w3_c1b_88 k0_c1b_88 k1_c1b_88 k2_c1b_88 k3_c1b_88 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_89 : Iv := ⟨(19/32), (5/8), (40691/50000), (85773/100000), (83603/100000), (5213/10000), (47001/100000), (49531/100000), (39/64)⟩
theorem ok_c1b_89 : okI P18 I_c1b_89 = true := by decide +kernel
theorem w0_c1b_89 : (iP1 P18 I_c1b_89 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_89 : check .leaf (iP1 P18 I_c1b_89 T_c1b) = true := by decide +kernel
theorem w1_c1b_89 : (iP2 P18 I_c1b_89 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_89 : check .leaf (iP2 P18 I_c1b_89 T_c1b) = true := by decide +kernel
theorem w2_c1b_89 : (iP3 P18 I_c1b_89 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_89 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P18 I_c1b_89 T_c1b) = true := by decide +kernel
theorem w3_c1b_89 : (iP4 P18 I_c1b_89 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_89 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P18 I_c1b_89 T_c1b) = true := by decide +kernel
theorem bx_c1b_89 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P18.lo:ℝ) ≤ l) (hi : l ≤ (P18.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_89.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_89.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_89 w0_c1b_89 w1_c1b_89 w2_c1b_89 w3_c1b_89 k0_c1b_89 k1_c1b_89 k2_c1b_89 k3_c1b_89 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_90 : Iv := ⟨(19/32), (5/8), (82851/100000), (88711/100000), (3433/4000), (5213/10000), (47001/100000), (49531/100000), (39/64)⟩
theorem ok_c1b_90 : okI P12 I_c1b_90 = true := by decide +kernel
theorem w0_c1b_90 : (iP1 P12 I_c1b_90 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_90 : check .leaf (iP1 P12 I_c1b_90 T_c1b) = true := by decide +kernel
theorem w1_c1b_90 : (iP2 P12 I_c1b_90 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_90 : check .leaf (iP2 P12 I_c1b_90 T_c1b) = true := by decide +kernel
theorem w2_c1b_90 : (iP3 P12 I_c1b_90 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_90 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P12 I_c1b_90 T_c1b) = true := by decide +kernel
theorem w3_c1b_90 : (iP4 P12 I_c1b_90 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_90 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P12 I_c1b_90 T_c1b) = true := by decide +kernel
theorem bx_c1b_90 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_90.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_90.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_90 w0_c1b_90 w1_c1b_90 w2_c1b_90 w3_c1b_90 k0_c1b_90 k1_c1b_90 k2_c1b_90 k3_c1b_90 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_91 : Iv := ⟨(9/16), (5/8), (1653/2000), (94341/100000), (22167/25000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_c1b_91 : okI P4 I_c1b_91 = true := by decide +kernel
theorem w0_c1b_91 : (iP1 P4 I_c1b_91 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_91 : check .leaf (iP1 P4 I_c1b_91 T_c1b) = true := by decide +kernel
theorem w1_c1b_91 : (iP2 P4 I_c1b_91 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_91 : check .leaf (iP2 P4 I_c1b_91 T_c1b) = true := by decide +kernel
theorem w2_c1b_91 : (iP3 P4 I_c1b_91 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_91 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c1b_91 T_c1b) = true := by decide +kernel
theorem w3_c1b_91 : (iP4 P4 I_c1b_91 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_91 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c1b_91 T_c1b) = true := by decide +kernel
theorem bx_c1b_91 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_91.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_91.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_91 w0_c1b_91 w1_c1b_91 w2_c1b_91 w3_c1b_91 k0_c1b_91 k1_c1b_91 k2_c1b_91 k3_c1b_91 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_92 : Iv := ⟨(5/8), (3/4), (34813/50000), (10819/12500), (4903/6250), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_c1b_92 : okI P5 I_c1b_92 = true := by decide +kernel
theorem w0_c1b_92 : (iP1 P5 I_c1b_92 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_92 : check .leaf (iP1 P5 I_c1b_92 T_c1b) = true := by decide +kernel
theorem w1_c1b_92 : (iP2 P5 I_c1b_92 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_92 : check .leaf (iP2 P5 I_c1b_92 T_c1b) = true := by decide +kernel
theorem w2_c1b_92 : (iP3 P5 I_c1b_92 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_92 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c1b_92 T_c1b) = true := by decide +kernel
theorem w3_c1b_92 : (iP4 P5 I_c1b_92 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_92 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c1b_92 T_c1b) = true := by decide +kernel
theorem bx_c1b_92 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_92.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_92.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_92 w0_c1b_92 w1_c1b_92 w2_c1b_92 w3_c1b_92 k0_c1b_92 k1_c1b_92 k2_c1b_92 k3_c1b_92 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_93 : Iv := ⟨(5/8), (11/16), (76401/100000), (10621/12500), (80777/100000), (47001/100000), (3747/10000), (42121/100000), (21/32)⟩
theorem ok_c1b_93 : okI P7 I_c1b_93 = true := by decide +kernel
theorem w0_c1b_93 : (iP1 P7 I_c1b_93 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_93 : check .leaf (iP1 P7 I_c1b_93 T_c1b) = true := by decide +kernel
theorem w1_c1b_93 : (iP2 P7 I_c1b_93 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_93 : check .leaf (iP2 P7 I_c1b_93 T_c1b) = true := by decide +kernel
theorem w2_c1b_93 : (iP3 P7 I_c1b_93 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_93 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P7 I_c1b_93 T_c1b) = true := by decide +kernel
theorem w3_c1b_93 : (iP4 P7 I_c1b_93 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_93 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P7 I_c1b_93 T_c1b) = true := by decide +kernel
theorem bx_c1b_93 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_93.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_93.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_93 w0_c1b_93 w1_c1b_93 w2_c1b_93 w3_c1b_93 k0_c1b_93 k1_c1b_93 k2_c1b_93 k3_c1b_93 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_94 : Iv := ⟨(5/8), (21/32), (79623/100000), (83939/100000), (40903/50000), (47001/100000), (21061/50000), (4453/10000), (41/64)⟩
theorem ok_c1b_94 : okI P15 I_c1b_94 = true := by decide +kernel
theorem w0_c1b_94 : (iP1 P15 I_c1b_94 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_94 : check .leaf (iP1 P15 I_c1b_94 T_c1b) = true := by decide +kernel
theorem w1_c1b_94 : (iP2 P15 I_c1b_94 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_94 : check .leaf (iP2 P15 I_c1b_94 T_c1b) = true := by decide +kernel
theorem w2_c1b_94 : (iP3 P15 I_c1b_94 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_94 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P15 I_c1b_94 T_c1b) = true := by decide +kernel
theorem w3_c1b_94 : (iP4 P15 I_c1b_94 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_94 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P15 I_c1b_94 T_c1b) = true := by decide +kernel
theorem bx_c1b_94 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P15.lo:ℝ) ≤ l) (hi : l ≤ (P15.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_94.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_94.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_94 w0_c1b_94 w1_c1b_94 w2_c1b_94 w3_c1b_94 k0_c1b_94 k1_c1b_94 k2_c1b_94 k3_c1b_94 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_95 : Iv := ⟨(5/8), (21/32), (20299/25000), (85521/100000), (83383/100000), (47001/100000), (21061/50000), (4453/10000), (41/64)⟩
theorem ok_c1b_95 : okI P16 I_c1b_95 = true := by decide +kernel
theorem w0_c1b_95 : (iP1 P16 I_c1b_95 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_95 : check .leaf (iP1 P16 I_c1b_95 T_c1b) = true := by decide +kernel
theorem w1_c1b_95 : (iP2 P16 I_c1b_95 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_95 : check .leaf (iP2 P16 I_c1b_95 T_c1b) = true := by decide +kernel
theorem w2_c1b_95 : (iP3 P16 I_c1b_95 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_95 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P16 I_c1b_95 T_c1b) = true := by decide +kernel
theorem w3_c1b_95 : (iP4 P16 I_c1b_95 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_95 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P16 I_c1b_95 T_c1b) = true := by decide +kernel
theorem bx_c1b_95 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P16.lo:ℝ) ≤ l) (hi : l ≤ (P16.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_95.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_95.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_95 w0_c1b_95 w1_c1b_95 w2_c1b_95 w3_c1b_95 k0_c1b_95 k1_c1b_95 k2_c1b_95 k3_c1b_95 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_96 : Iv := ⟨(21/32), (11/16), (82331/100000), (88221/100000), (85321/100000), (21061/50000), (3747/10000), (4971/12500), (43/64)⟩
theorem ok_c1b_96 : okI P8 I_c1b_96 = true := by decide +kernel
theorem w0_c1b_96 : (iP1 P8 I_c1b_96 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_96 : check .leaf (iP1 P8 I_c1b_96 T_c1b) = true := by decide +kernel
theorem w1_c1b_96 : (iP2 P8 I_c1b_96 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_96 : check .leaf (iP2 P8 I_c1b_96 T_c1b) = true := by decide +kernel
theorem w2_c1b_96 : (iP3 P8 I_c1b_96 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_96 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P8 I_c1b_96 T_c1b) = true := by decide +kernel
theorem w3_c1b_96 : (iP4 P8 I_c1b_96 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_96 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P8 I_c1b_96 T_c1b) = true := by decide +kernel
theorem bx_c1b_96 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_96.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_96.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_96 w0_c1b_96 w1_c1b_96 w2_c1b_96 w3_c1b_96 k0_c1b_96 k1_c1b_96 k2_c1b_96 k3_c1b_96 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
