import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 035

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_a34_56 : Iv := ⟨(19/32), (5/8), (1921/2500), (16549/20000), (39919/50000), (5213/10000), (47001/100000), (49531/100000), (39/64)⟩
theorem ok_a34_56 : okI P8 I_a34_56 = true := by decide +kernel
theorem w0_a34_56 : (iP1 P8 I_a34_56 T_a34).wf = true := by decide +kernel
theorem k0_a34_56 : check .leaf (iP1 P8 I_a34_56 T_a34) = true := by decide +kernel
theorem w1_a34_56 : (iP2 P8 I_a34_56 T_a34).wf = true := by decide +kernel
theorem k1_a34_56 : check .leaf (iP2 P8 I_a34_56 T_a34) = true := by decide +kernel
theorem w2_a34_56 : (iP3 P8 I_a34_56 T_a34).wf = true := by decide +kernel
theorem k2_a34_56 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P8 I_a34_56 T_a34) = true := by decide +kernel
theorem w3_a34_56 : (iP4 P8 I_a34_56 T_a34).wf = true := by decide +kernel
theorem k3_a34_56 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P8 I_a34_56 T_a34) = true := by decide +kernel
theorem bx_a34_56 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_56.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_56.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_56 w0_a34_56 w1_a34_56 w2_a34_56 w3_a34_56 k0_a34_56 k1_a34_56 k2_a34_56 k3_a34_56 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_57 : Iv := ⟨(1/2), (17/32), (70803/100000), (38369/50000), (9227/12500), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_a34_57 : okI P11 I_a34_57 = true := by decide +kernel
theorem w0_a34_57 : (iP1 P11 I_a34_57 T_a34).wf = true := by decide +kernel
theorem k0_a34_57 : check .leaf (iP1 P11 I_a34_57 T_a34) = true := by decide +kernel
theorem w1_a34_57 : (iP2 P11 I_a34_57 T_a34).wf = true := by decide +kernel
theorem k1_a34_57 : check .leaf (iP2 P11 I_a34_57 T_a34) = true := by decide +kernel
theorem w2_a34_57 : (iP3 P11 I_a34_57 T_a34).wf = true := by decide +kernel
theorem k2_a34_57 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P11 I_a34_57 T_a34) = true := by decide +kernel
theorem w3_a34_57 : (iP4 P11 I_a34_57 T_a34).wf = true := by decide +kernel
theorem k3_a34_57 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P11 I_a34_57 T_a34) = true := by decide +kernel
theorem bx_a34_57 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_57.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_57.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_57 w0_a34_57 w1_a34_57 w2_a34_57 w3_a34_57 k0_a34_57 k1_a34_57 k2_a34_57 k3_a34_57 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_58 : Iv := ⟨(1/2), (17/32), (2298/3125), (3179/4000), (76551/100000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_a34_58 : okI P12 I_a34_58 = true := by decide +kernel
theorem w0_a34_58 : (iP1 P12 I_a34_58 T_a34).wf = true := by decide +kernel
theorem k0_a34_58 : check .leaf (iP1 P12 I_a34_58 T_a34) = true := by decide +kernel
theorem w1_a34_58 : (iP2 P12 I_a34_58 T_a34).wf = true := by decide +kernel
theorem k1_a34_58 : check .leaf (iP2 P12 I_a34_58 T_a34) = true := by decide +kernel
theorem w2_a34_58 : (iP3 P12 I_a34_58 T_a34).wf = true := by decide +kernel
theorem k2_a34_58 : check (.cut 2 .leaf .leaf) (iP3 P12 I_a34_58 T_a34) = true := by decide +kernel
theorem w3_a34_58 : (iP4 P12 I_a34_58 T_a34).wf = true := by decide +kernel
theorem k3_a34_58 : check (.cut 2 .leaf .leaf) (iP4 P12 I_a34_58 T_a34) = true := by decide +kernel
theorem bx_a34_58 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_58.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_58.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_58 w0_a34_58 w1_a34_58 w2_a34_58 w3_a34_58 k0_a34_58 k1_a34_58 k2_a34_58 k3_a34_58 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_59 : Iv := ⟨(17/32), (9/16), (2957/4000), (79841/100000), (2404/3125), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_a34_59 : okI P11 I_a34_59 = true := by decide +kernel
theorem w0_a34_59 : (iP1 P11 I_a34_59 T_a34).wf = true := by decide +kernel
theorem k0_a34_59 : check .leaf (iP1 P11 I_a34_59 T_a34) = true := by decide +kernel
theorem w1_a34_59 : (iP2 P11 I_a34_59 T_a34).wf = true := by decide +kernel
theorem k1_a34_59 : check .leaf (iP2 P11 I_a34_59 T_a34) = true := by decide +kernel
theorem w2_a34_59 : (iP3 P11 I_a34_59 T_a34).wf = true := by decide +kernel
theorem k2_a34_59 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P11 I_a34_59 T_a34) = true := by decide +kernel
theorem w3_a34_59 : (iP4 P11 I_a34_59 T_a34).wf = true := by decide +kernel
theorem k3_a34_59 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P11 I_a34_59 T_a34) = true := by decide +kernel
theorem bx_a34_59 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_59.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_59.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_59 w0_a34_59 w1_a34_59 w2_a34_59 w3_a34_59 k0_a34_59 k1_a34_59 k2_a34_59 k3_a34_59 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_60 : Iv := ⟨(17/32), (9/16), (38369/50000), (1653/2000), (79739/100000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_a34_60 : okI P12 I_a34_60 = true := by decide +kernel
theorem w0_a34_60 : (iP1 P12 I_a34_60 T_a34).wf = true := by decide +kernel
theorem k0_a34_60 : check .leaf (iP1 P12 I_a34_60 T_a34) = true := by decide +kernel
theorem w1_a34_60 : (iP2 P12 I_a34_60 T_a34).wf = true := by decide +kernel
theorem k1_a34_60 : check .leaf (iP2 P12 I_a34_60 T_a34) = true := by decide +kernel
theorem w2_a34_60 : (iP3 P12 I_a34_60 T_a34).wf = true := by decide +kernel
theorem k2_a34_60 : check (.cut 2 .leaf .leaf) (iP3 P12 I_a34_60 T_a34) = true := by decide +kernel
theorem w3_a34_60 : (iP4 P12 I_a34_60 T_a34).wf = true := by decide +kernel
theorem k3_a34_60 : check (.cut 2 .leaf .leaf) (iP4 P12 I_a34_60 T_a34) = true := by decide +kernel
theorem bx_a34_60 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_60.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_60.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_60 w0_a34_60 w1_a34_60 w2_a34_60 w3_a34_60 k0_a34_60 k1_a34_60 k2_a34_60 k3_a34_60 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_61 : Iv := ⟨(1/2), (9/16), (76197/100000), (2201/2500), (16459/20000), (13863/20000), (57537/100000), (15813/25000), (17/32)⟩
theorem ok_a34_61 : okI P4 I_a34_61 = true := by decide +kernel
theorem w0_a34_61 : (iP1 P4 I_a34_61 T_a34).wf = true := by decide +kernel
theorem k0_a34_61 : check .leaf (iP1 P4 I_a34_61 T_a34) = true := by decide +kernel
theorem w1_a34_61 : (iP2 P4 I_a34_61 T_a34).wf = true := by decide +kernel
theorem k1_a34_61 : check .leaf (iP2 P4 I_a34_61 T_a34) = true := by decide +kernel
theorem w2_a34_61 : (iP3 P4 I_a34_61 T_a34).wf = true := by decide +kernel
theorem k2_a34_61 : check .leaf (iP3 P4 I_a34_61 T_a34) = true := by decide +kernel
theorem w3_a34_61 : (iP4 P4 I_a34_61 T_a34).wf = true := by decide +kernel
theorem k3_a34_61 : check .leaf (iP4 P4 I_a34_61 T_a34) = true := by decide +kernel
theorem bx_a34_61 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_61.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_61.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_61 w0_a34_61 w1_a34_61 w2_a34_61 w3_a34_61 k0_a34_61 k1_a34_61 k2_a34_61 k3_a34_61 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_62 : Iv := ⟨(9/16), (19/32), (9619/12500), (82851/100000), (79947/100000), (57537/100000), (5213/10000), (13699/25000), (37/64)⟩
theorem ok_a34_62 : okI P11 I_a34_62 = true := by decide +kernel
theorem w0_a34_62 : (iP1 P11 I_a34_62 T_a34).wf = true := by decide +kernel
theorem k0_a34_62 : check .leaf (iP1 P11 I_a34_62 T_a34) = true := by decide +kernel
theorem w1_a34_62 : (iP2 P11 I_a34_62 T_a34).wf = true := by decide +kernel
theorem k1_a34_62 : check .leaf (iP2 P11 I_a34_62 T_a34) = true := by decide +kernel
theorem w2_a34_62 : (iP3 P11 I_a34_62 T_a34).wf = true := by decide +kernel
theorem k2_a34_62 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P11 I_a34_62 T_a34) = true := by decide +kernel
theorem w3_a34_62 : (iP4 P11 I_a34_62 T_a34).wf = true := by decide +kernel
theorem k3_a34_62 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P11 I_a34_62 T_a34) = true := by decide +kernel
theorem bx_a34_62 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_62.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_62.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_62 w0_a34_62 w1_a34_62 w2_a34_62 w3_a34_62 k0_a34_62 k1_a34_62 k2_a34_62 k3_a34_62 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_63 : Iv := ⟨(9/16), (19/32), (79841/100000), (42863/50000), (82829/100000), (57537/100000), (5213/10000), (13699/25000), (37/64)⟩
theorem ok_a34_63 : okI P12 I_a34_63 = true := by decide +kernel
theorem w0_a34_63 : (iP1 P12 I_a34_63 T_a34).wf = true := by decide +kernel
theorem k0_a34_63 : check .leaf (iP1 P12 I_a34_63 T_a34) = true := by decide +kernel
theorem w1_a34_63 : (iP2 P12 I_a34_63 T_a34).wf = true := by decide +kernel
theorem k1_a34_63 : check .leaf (iP2 P12 I_a34_63 T_a34) = true := by decide +kernel
theorem w2_a34_63 : (iP3 P12 I_a34_63 T_a34).wf = true := by decide +kernel
theorem k2_a34_63 : check (.cut 2 .leaf .leaf) (iP3 P12 I_a34_63 T_a34) = true := by decide +kernel
theorem w3_a34_63 : (iP4 P12 I_a34_63 T_a34).wf = true := by decide +kernel
theorem k3_a34_63 : check (.cut 2 .leaf .leaf) (iP4 P12 I_a34_63 T_a34) = true := by decide +kernel
theorem bx_a34_63 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_63.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_63.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_63 w0_a34_63 w1_a34_63 w2_a34_63 w3_a34_63 k0_a34_63 k1_a34_63 k2_a34_63 k3_a34_63 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_64 : Iv := ⟨(19/32), (5/8), (79891/100000), (85773/100000), (20719/25000), (5213/10000), (47001/100000), (49531/100000), (39/64)⟩
theorem ok_a34_64 : okI P11 I_a34_64 = true := by decide +kernel
theorem w0_a34_64 : (iP1 P11 I_a34_64 T_a34).wf = true := by decide +kernel
theorem k0_a34_64 : check .leaf (iP1 P11 I_a34_64 T_a34) = true := by decide +kernel
theorem w1_a34_64 : (iP2 P11 I_a34_64 T_a34).wf = true := by decide +kernel
theorem k1_a34_64 : check .leaf (iP2 P11 I_a34_64 T_a34) = true := by decide +kernel
theorem w2_a34_64 : (iP3 P11 I_a34_64 T_a34).wf = true := by decide +kernel
theorem k2_a34_64 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P11 I_a34_64 T_a34) = true := by decide +kernel
theorem w3_a34_64 : (iP4 P11 I_a34_64 T_a34).wf = true := by decide +kernel
theorem k3_a34_64 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P11 I_a34_64 T_a34) = true := by decide +kernel
theorem bx_a34_64 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_64.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_64.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_64 w0_a34_64 w1_a34_64 w2_a34_64 w3_a34_64 k0_a34_64 k1_a34_64 k2_a34_64 k3_a34_64 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_65 : Iv := ⟨(19/32), (5/8), (82851/100000), (88711/100000), (3433/4000), (5213/10000), (47001/100000), (49531/100000), (39/64)⟩
theorem ok_a34_65 : okI P12 I_a34_65 = true := by decide +kernel
theorem w0_a34_65 : (iP1 P12 I_a34_65 T_a34).wf = true := by decide +kernel
theorem k0_a34_65 : check .leaf (iP1 P12 I_a34_65 T_a34) = true := by decide +kernel
theorem w1_a34_65 : (iP2 P12 I_a34_65 T_a34).wf = true := by decide +kernel
theorem k1_a34_65 : check .leaf (iP2 P12 I_a34_65 T_a34) = true := by decide +kernel
theorem w2_a34_65 : (iP3 P12 I_a34_65 T_a34).wf = true := by decide +kernel
theorem k2_a34_65 : check (.cut 2 .leaf .leaf) (iP3 P12 I_a34_65 T_a34) = true := by decide +kernel
theorem w3_a34_65 : (iP4 P12 I_a34_65 T_a34).wf = true := by decide +kernel
theorem k3_a34_65 : check (.cut 2 .leaf .leaf) (iP4 P12 I_a34_65 T_a34) = true := by decide +kernel
theorem bx_a34_65 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_65.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_65.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_65 w0_a34_65 w1_a34_65 w2_a34_65 w3_a34_65 k0_a34_65 k1_a34_65 k2_a34_65 k3_a34_65 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_66 : Iv := ⟨(9/16), (5/8), (1653/2000), (94341/100000), (22167/25000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_a34_66 : okI P4 I_a34_66 = true := by decide +kernel
theorem w0_a34_66 : (iP1 P4 I_a34_66 T_a34).wf = true := by decide +kernel
theorem k0_a34_66 : check .leaf (iP1 P4 I_a34_66 T_a34) = true := by decide +kernel
theorem w1_a34_66 : (iP2 P4 I_a34_66 T_a34).wf = true := by decide +kernel
theorem k1_a34_66 : check .leaf (iP2 P4 I_a34_66 T_a34) = true := by decide +kernel
theorem w2_a34_66 : (iP3 P4 I_a34_66 T_a34).wf = true := by decide +kernel
theorem k2_a34_66 : check .leaf (iP3 P4 I_a34_66 T_a34) = true := by decide +kernel
theorem w3_a34_66 : (iP4 P4 I_a34_66 T_a34).wf = true := by decide +kernel
theorem k3_a34_66 : check .leaf (iP4 P4 I_a34_66 T_a34) = true := by decide +kernel
theorem bx_a34_66 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_66.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_66.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_66 w0_a34_66 w1_a34_66 w2_a34_66 w3_a34_66 k0_a34_66 k1_a34_66 k2_a34_66 k3_a34_66 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_67 : Iv := ⟨(5/8), (3/4), (34813/50000), (10819/12500), (4903/6250), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_a34_67 : okI P5 I_a34_67 = true := by decide +kernel
theorem w0_a34_67 : (iP1 P5 I_a34_67 T_a34).wf = true := by decide +kernel
theorem k0_a34_67 : check .leaf (iP1 P5 I_a34_67 T_a34) = true := by decide +kernel
theorem w1_a34_67 : (iP2 P5 I_a34_67 T_a34).wf = true := by decide +kernel
theorem k1_a34_67 : check .leaf (iP2 P5 I_a34_67 T_a34) = true := by decide +kernel
theorem w2_a34_67 : (iP3 P5 I_a34_67 T_a34).wf = true := by decide +kernel
theorem k2_a34_67 : check (.cut 2 .leaf .leaf) (iP3 P5 I_a34_67 T_a34) = true := by decide +kernel
theorem w3_a34_67 : (iP4 P5 I_a34_67 T_a34).wf = true := by decide +kernel
theorem k3_a34_67 : check (.cut 2 .leaf .leaf) (iP4 P5 I_a34_67 T_a34) = true := by decide +kernel
theorem bx_a34_67 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_67.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_67.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_67 w0_a34_67 w1_a34_67 w2_a34_67 w3_a34_67 k0_a34_67 k1_a34_67 k2_a34_67 k3_a34_67 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_68 : Iv := ⟨(5/8), (11/16), (76401/100000), (10621/12500), (80777/100000), (47001/100000), (3747/10000), (42121/100000), (21/32)⟩
theorem ok_a34_68 : okI P7 I_a34_68 = true := by decide +kernel
theorem w0_a34_68 : (iP1 P7 I_a34_68 T_a34).wf = true := by decide +kernel
theorem k0_a34_68 : check .leaf (iP1 P7 I_a34_68 T_a34) = true := by decide +kernel
theorem w1_a34_68 : (iP2 P7 I_a34_68 T_a34).wf = true := by decide +kernel
theorem k1_a34_68 : check .leaf (iP2 P7 I_a34_68 T_a34) = true := by decide +kernel
theorem w2_a34_68 : (iP3 P7 I_a34_68 T_a34).wf = true := by decide +kernel
theorem k2_a34_68 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_a34_68 T_a34) = true := by decide +kernel
theorem w3_a34_68 : (iP4 P7 I_a34_68 T_a34).wf = true := by decide +kernel
theorem k3_a34_68 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_a34_68 T_a34) = true := by decide +kernel
theorem bx_a34_68 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_68.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_68.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_68 w0_a34_68 w1_a34_68 w2_a34_68 w3_a34_68 k0_a34_68 k1_a34_68 k2_a34_68 k3_a34_68 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_69 : Iv := ⟨(5/8), (21/32), (79623/100000), (85521/100000), (82617/100000), (47001/100000), (21061/50000), (4453/10000), (41/64)⟩
theorem ok_a34_69 : okI P8 I_a34_69 = true := by decide +kernel
theorem w0_a34_69 : (iP1 P8 I_a34_69 T_a34).wf = true := by decide +kernel
theorem k0_a34_69 : check .leaf (iP1 P8 I_a34_69 T_a34) = true := by decide +kernel
theorem w1_a34_69 : (iP2 P8 I_a34_69 T_a34).wf = true := by decide +kernel
theorem k1_a34_69 : check .leaf (iP2 P8 I_a34_69 T_a34) = true := by decide +kernel
theorem w2_a34_69 : (iP3 P8 I_a34_69 T_a34).wf = true := by decide +kernel
theorem k2_a34_69 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P8 I_a34_69 T_a34) = true := by decide +kernel
theorem w3_a34_69 : (iP4 P8 I_a34_69 T_a34).wf = true := by decide +kernel
theorem k3_a34_69 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 0 .leaf .leaf))) (iP4 P8 I_a34_69 T_a34) = true := by decide +kernel
theorem bx_a34_69 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_69.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_69.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_69 w0_a34_69 w1_a34_69 w2_a34_69 w3_a34_69 k0_a34_69 k1_a34_69 k2_a34_69 k3_a34_69 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_70 : Iv := ⟨(21/32), (11/16), (82331/100000), (88221/100000), (85321/100000), (21061/50000), (3747/10000), (4971/12500), (43/64)⟩
theorem ok_a34_70 : okI P8 I_a34_70 = true := by decide +kernel
theorem w0_a34_70 : (iP1 P8 I_a34_70 T_a34).wf = true := by decide +kernel
theorem k0_a34_70 : check .leaf (iP1 P8 I_a34_70 T_a34) = true := by decide +kernel
theorem w1_a34_70 : (iP2 P8 I_a34_70 T_a34).wf = true := by decide +kernel
theorem k1_a34_70 : check .leaf (iP2 P8 I_a34_70 T_a34) = true := by decide +kernel
theorem w2_a34_70 : (iP3 P8 I_a34_70 T_a34).wf = true := by decide +kernel
theorem k2_a34_70 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P8 I_a34_70 T_a34) = true := by decide +kernel
theorem w3_a34_70 : (iP4 P8 I_a34_70 T_a34).wf = true := by decide +kernel
theorem k3_a34_70 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P8 I_a34_70 T_a34) = true := by decide +kernel
theorem bx_a34_70 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_70.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_70.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_70 w0_a34_70 w1_a34_70 w2_a34_70 w3_a34_70 k0_a34_70 k1_a34_70 k2_a34_70 k3_a34_70 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_71 : Iv := ⟨(11/16), (3/4), (16321/20000), (90041/100000), (85913/100000), (3747/10000), (28769/100000), (33023/100000), (23/32)⟩
theorem ok_a34_71 : okI P7 I_a34_71 = true := by decide +kernel
theorem w0_a34_71 : (iP1 P7 I_a34_71 T_a34).wf = true := by decide +kernel
theorem k0_a34_71 : check .leaf (iP1 P7 I_a34_71 T_a34) = true := by decide +kernel
theorem w1_a34_71 : (iP2 P7 I_a34_71 T_a34).wf = true := by decide +kernel
theorem k1_a34_71 : check .leaf (iP2 P7 I_a34_71 T_a34) = true := by decide +kernel
theorem w2_a34_71 : (iP3 P7 I_a34_71 T_a34).wf = true := by decide +kernel
theorem k2_a34_71 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_a34_71 T_a34) = true := by decide +kernel
theorem w3_a34_71 : (iP4 P7 I_a34_71 T_a34).wf = true := by decide +kernel
theorem k3_a34_71 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_a34_71 T_a34) = true := by decide +kernel
theorem bx_a34_71 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_71.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_71.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_71 w0_a34_71 w1_a34_71 w2_a34_71 w3_a34_71 k0_a34_71 k1_a34_71 k2_a34_71 k3_a34_71 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_72 : Iv := ⟨(11/16), (23/32), (10621/12500), (1817/2000), (43977/50000), (3747/10000), (1321/4000), (35221/100000), (45/64)⟩
theorem ok_a34_72 : okI P8 I_a34_72 = true := by decide +kernel
theorem w0_a34_72 : (iP1 P8 I_a34_72 T_a34).wf = true := by decide +kernel
theorem k0_a34_72 : check .leaf (iP1 P8 I_a34_72 T_a34) = true := by decide +kernel
theorem w1_a34_72 : (iP2 P8 I_a34_72 T_a34).wf = true := by decide +kernel
theorem k1_a34_72 : check .leaf (iP2 P8 I_a34_72 T_a34) = true := by decide +kernel
theorem w2_a34_72 : (iP3 P8 I_a34_72 T_a34).wf = true := by decide +kernel
theorem k2_a34_72 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P8 I_a34_72 T_a34) = true := by decide +kernel
theorem w3_a34_72 : (iP4 P8 I_a34_72 T_a34).wf = true := by decide +kernel
theorem k3_a34_72 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P8 I_a34_72 T_a34) = true := by decide +kernel
theorem bx_a34_72 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_72.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_72.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_72 w0_a34_72 w1_a34_72 w2_a34_72 w3_a34_72 k0_a34_72 k1_a34_72 k2_a34_72 k3_a34_72 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_73 : Iv := ⟨(23/32), (3/4), (5471/6250), (23353/25000), (90519/100000), (1321/4000), (28769/100000), (30873/100000), (47/64)⟩
theorem ok_a34_73 : okI P8 I_a34_73 = true := by decide +kernel
theorem w0_a34_73 : (iP1 P8 I_a34_73 T_a34).wf = true := by decide +kernel
theorem k0_a34_73 : check .leaf (iP1 P8 I_a34_73 T_a34) = true := by decide +kernel
theorem w1_a34_73 : (iP2 P8 I_a34_73 T_a34).wf = true := by decide +kernel
theorem k1_a34_73 : check .leaf (iP2 P8 I_a34_73 T_a34) = true := by decide +kernel
theorem w2_a34_73 : (iP3 P8 I_a34_73 T_a34).wf = true := by decide +kernel
theorem k2_a34_73 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P8 I_a34_73 T_a34) = true := by decide +kernel
theorem w3_a34_73 : (iP4 P8 I_a34_73 T_a34).wf = true := by decide +kernel
theorem k3_a34_73 : check (.cut 2 .leaf .leaf) (iP4 P8 I_a34_73 T_a34) = true := by decide +kernel
theorem bx_a34_73 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_73.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_73.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_73 w0_a34_73 w1_a34_73 w2_a34_73 w3_a34_73 k0_a34_73 k1_a34_73 k2_a34_73 k3_a34_73 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_74 : Iv := ⟨(5/8), (21/32), (16549/20000), (88611/100000), (85723/100000), (47001/100000), (21061/50000), (4453/10000), (41/64)⟩
theorem ok_a34_74 : okI P11 I_a34_74 = true := by decide +kernel
theorem w0_a34_74 : (iP1 P11 I_a34_74 T_a34).wf = true := by decide +kernel
theorem k0_a34_74 : check .leaf (iP1 P11 I_a34_74 T_a34) = true := by decide +kernel
theorem w1_a34_74 : (iP2 P11 I_a34_74 T_a34).wf = true := by decide +kernel
theorem k1_a34_74 : check .leaf (iP2 P11 I_a34_74 T_a34) = true := by decide +kernel
theorem w2_a34_74 : (iP3 P11 I_a34_74 T_a34).wf = true := by decide +kernel
theorem k2_a34_74 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P11 I_a34_74 T_a34) = true := by decide +kernel
theorem w3_a34_74 : (iP4 P11 I_a34_74 T_a34).wf = true := by decide +kernel
theorem k3_a34_74 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P11 I_a34_74 T_a34) = true := by decide +kernel
theorem bx_a34_74 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_74.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_74.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_74 w0_a34_74 w1_a34_74 w2_a34_74 w3_a34_74 k0_a34_74 k1_a34_74 k2_a34_74 k3_a34_74 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_75 : Iv := ⟨(21/32), (11/16), (85521/100000), (22843/25000), (8849/10000), (21061/50000), (3747/10000), (4971/12500), (43/64)⟩
theorem ok_a34_75 : okI P11 I_a34_75 = true := by decide +kernel
theorem w0_a34_75 : (iP1 P11 I_a34_75 T_a34).wf = true := by decide +kernel
theorem k0_a34_75 : check .leaf (iP1 P11 I_a34_75 T_a34) = true := by decide +kernel
theorem w1_a34_75 : (iP2 P11 I_a34_75 T_a34).wf = true := by decide +kernel
theorem k1_a34_75 : check .leaf (iP2 P11 I_a34_75 T_a34) = true := by decide +kernel
theorem w2_a34_75 : (iP3 P11 I_a34_75 T_a34).wf = true := by decide +kernel
theorem k2_a34_75 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P11 I_a34_75 T_a34) = true := by decide +kernel
theorem w3_a34_75 : (iP4 P11 I_a34_75 T_a34).wf = true := by decide +kernel
theorem k3_a34_75 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P11 I_a34_75 T_a34) = true := by decide +kernel
theorem bx_a34_75 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_75.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_75.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_75 w0_a34_75 w1_a34_75 w2_a34_75 w3_a34_75 k0_a34_75 k1_a34_75 k2_a34_75 k3_a34_75 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_76 : Iv := ⟨(5/8), (21/32), (85773/100000), (9161/10000), (17747/20000), (47001/100000), (21061/50000), (4453/10000), (41/64)⟩
theorem ok_a34_76 : okI P12 I_a34_76 = true := by decide +kernel
theorem w0_a34_76 : (iP1 P12 I_a34_76 T_a34).wf = true := by decide +kernel
theorem k0_a34_76 : check .leaf (iP1 P12 I_a34_76 T_a34) = true := by decide +kernel
theorem w1_a34_76 : (iP2 P12 I_a34_76 T_a34).wf = true := by decide +kernel
theorem k1_a34_76 : check .leaf (iP2 P12 I_a34_76 T_a34) = true := by decide +kernel
theorem w2_a34_76 : (iP3 P12 I_a34_76 T_a34).wf = true := by decide +kernel
theorem k2_a34_76 : check (.cut 2 .leaf .leaf) (iP3 P12 I_a34_76 T_a34) = true := by decide +kernel
theorem w3_a34_76 : (iP4 P12 I_a34_76 T_a34).wf = true := by decide +kernel
theorem k3_a34_76 : check (.cut 2 .leaf .leaf) (iP4 P12 I_a34_76 T_a34) = true := by decide +kernel
theorem bx_a34_76 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_76.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_76.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_76 w0_a34_76 w1_a34_76 w2_a34_76 w3_a34_76 k0_a34_76 k1_a34_76 k2_a34_76 k3_a34_76 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_77 : Iv := ⟨(21/32), (11/16), (88611/100000), (47213/50000), (91563/100000), (21061/50000), (3747/10000), (4971/12500), (43/64)⟩
theorem ok_a34_77 : okI P12 I_a34_77 = true := by decide +kernel
theorem w0_a34_77 : (iP1 P12 I_a34_77 T_a34).wf = true := by decide +kernel
theorem k0_a34_77 : check .leaf (iP1 P12 I_a34_77 T_a34) = true := by decide +kernel
theorem w1_a34_77 : (iP2 P12 I_a34_77 T_a34).wf = true := by decide +kernel
theorem k1_a34_77 : check .leaf (iP2 P12 I_a34_77 T_a34) = true := by decide +kernel
theorem w2_a34_77 : (iP3 P12 I_a34_77 T_a34).wf = true := by decide +kernel
theorem k2_a34_77 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_a34_77 T_a34) = true := by decide +kernel
theorem w3_a34_77 : (iP4 P12 I_a34_77 T_a34).wf = true := by decide +kernel
theorem k3_a34_77 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_a34_77 T_a34) = true := by decide +kernel
theorem bx_a34_77 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_77.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_77.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_77 w0_a34_77 w1_a34_77 w2_a34_77 w3_a34_77 k0_a34_77 k1_a34_77 k2_a34_77 k3_a34_77 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_78 : Iv := ⟨(11/16), (23/32), (88221/100000), (47029/50000), (91183/100000), (3747/10000), (1321/4000), (35221/100000), (45/64)⟩
theorem ok_a34_78 : okI P11 I_a34_78 = true := by decide +kernel
theorem w0_a34_78 : (iP1 P11 I_a34_78 T_a34).wf = true := by decide +kernel
theorem k0_a34_78 : check .leaf (iP1 P11 I_a34_78 T_a34) = true := by decide +kernel
theorem w1_a34_78 : (iP2 P11 I_a34_78 T_a34).wf = true := by decide +kernel
theorem k1_a34_78 : check .leaf (iP2 P11 I_a34_78 T_a34) = true := by decide +kernel
theorem w2_a34_78 : (iP3 P11 I_a34_78 T_a34).wf = true := by decide +kernel
theorem k2_a34_78 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P11 I_a34_78 T_a34) = true := by decide +kernel
theorem w3_a34_78 : (iP4 P11 I_a34_78 T_a34).wf = true := by decide +kernel
theorem k3_a34_78 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P11 I_a34_78 T_a34) = true := by decide +kernel
theorem bx_a34_78 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_78.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_78.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_78 w0_a34_78 w1_a34_78 w2_a34_78 w3_a34_78 k0_a34_78 k1_a34_78 k2_a34_78 k3_a34_78 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_79 : Iv := ⟨(23/32), (3/4), (1817/2000), (48337/50000), (46903/50000), (1321/4000), (28769/100000), (30873/100000), (47/64)⟩
theorem ok_a34_79 : okI P11 I_a34_79 = true := by decide +kernel
theorem w0_a34_79 : (iP1 P11 I_a34_79 T_a34).wf = true := by decide +kernel
theorem k0_a34_79 : check .leaf (iP1 P11 I_a34_79 T_a34) = true := by decide +kernel
theorem w1_a34_79 : (iP2 P11 I_a34_79 T_a34).wf = true := by decide +kernel
theorem k1_a34_79 : check .leaf (iP2 P11 I_a34_79 T_a34) = true := by decide +kernel
theorem w2_a34_79 : (iP3 P11 I_a34_79 T_a34).wf = true := by decide +kernel
theorem k2_a34_79 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_a34_79 T_a34) = true := by decide +kernel
theorem w3_a34_79 : (iP4 P11 I_a34_79 T_a34).wf = true := by decide +kernel
theorem k3_a34_79 : check (.cut 2 .leaf .leaf) (iP4 P11 I_a34_79 T_a34) = true := by decide +kernel
theorem bx_a34_79 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_79.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_79.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_79 w0_a34_79 w1_a34_79 w2_a34_79 w3_a34_79 k0_a34_79 k1_a34_79 k2_a34_79 k3_a34_79 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_80 : Iv := ⟨(11/16), (23/32), (22843/25000), (48583/50000), (11789/12500), (3747/10000), (1321/4000), (35221/100000), (45/64)⟩
theorem ok_a34_80 : okI P12 I_a34_80 = true := by decide +kernel
theorem w0_a34_80 : (iP1 P12 I_a34_80 T_a34).wf = true := by decide +kernel
theorem k0_a34_80 : check .leaf (iP1 P12 I_a34_80 T_a34) = true := by decide +kernel
theorem w1_a34_80 : (iP2 P12 I_a34_80 T_a34).wf = true := by decide +kernel
theorem k1_a34_80 : check .leaf (iP2 P12 I_a34_80 T_a34) = true := by decide +kernel
theorem w2_a34_80 : (iP3 P12 I_a34_80 T_a34).wf = true := by decide +kernel
theorem k2_a34_80 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_a34_80 T_a34) = true := by decide +kernel
theorem w3_a34_80 : (iP4 P12 I_a34_80 T_a34).wf = true := by decide +kernel
theorem k3_a34_80 : check (.cut 2 .leaf .leaf) (iP4 P12 I_a34_80 T_a34) = true := by decide +kernel
theorem bx_a34_80 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_80.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_80.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_80 w0_a34_80 w1_a34_80 w2_a34_80 w3_a34_80 k0_a34_80 k1_a34_80 k2_a34_80 k3_a34_80 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_81 : Iv := ⟨(23/32), (3/4), (47029/50000), (12479/12500), (24247/25000), (1321/4000), (28769/100000), (30873/100000), (47/64)⟩
theorem ok_a34_81 : okI P12 I_a34_81 = true := by decide +kernel
theorem w0_a34_81 : (iP1 P12 I_a34_81 T_a34).wf = true := by decide +kernel
theorem k0_a34_81 : check .leaf (iP1 P12 I_a34_81 T_a34) = true := by decide +kernel
theorem w1_a34_81 : (iP2 P12 I_a34_81 T_a34).wf = true := by decide +kernel
theorem k1_a34_81 : check .leaf (iP2 P12 I_a34_81 T_a34) = true := by decide +kernel
theorem w2_a34_81 : (iP3 P12 I_a34_81 T_a34).wf = true := by decide +kernel
theorem k2_a34_81 : check (.cut 2 .leaf .leaf) (iP3 P12 I_a34_81 T_a34) = true := by decide +kernel
theorem w3_a34_81 : (iP4 P12 I_a34_81 T_a34).wf = true := by decide +kernel
theorem k3_a34_81 : check (.cut 2 .leaf .leaf) (iP4 P12 I_a34_81 T_a34) = true := by decide +kernel
theorem bx_a34_81 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_81.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_81.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_81 w0_a34_81 w1_a34_81 w2_a34_81 w3_a34_81 k0_a34_81 k1_a34_81 k2_a34_81 k3_a34_81 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_82 : Iv := ⟨(5/8), (3/4), (88711/100000), (21173/20000), (97657/100000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_a34_82 : okI P4 I_a34_82 = true := by decide +kernel
theorem w0_a34_82 : (iP1 P4 I_a34_82 T_a34).wf = true := by decide +kernel
theorem k0_a34_82 : check .leaf (iP1 P4 I_a34_82 T_a34) = true := by decide +kernel
theorem w1_a34_82 : (iP2 P4 I_a34_82 T_a34).wf = true := by decide +kernel
theorem k1_a34_82 : check .leaf (iP2 P4 I_a34_82 T_a34) = true := by decide +kernel
theorem w2_a34_82 : (iP3 P4 I_a34_82 T_a34).wf = true := by decide +kernel
theorem k2_a34_82 : check (.cut 2 (.cut 1 .leaf .leaf) .leaf) (iP3 P4 I_a34_82 T_a34) = true := by decide +kernel
theorem w3_a34_82 : (iP4 P4 I_a34_82 T_a34).wf = true := by decide +kernel
theorem k3_a34_82 : check (.cut 2 .leaf .leaf) (iP4 P4 I_a34_82 T_a34) = true := by decide +kernel
theorem bx_a34_82 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_82.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_82.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_82 w0_a34_82 w1_a34_82 w2_a34_82 w3_a34_82 k0_a34_82 k1_a34_82 k2_a34_82 k3_a34_82 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_83 : Iv := ⟨(3/4), (7/8), (15837/20000), (95767/100000), (87821/100000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_a34_83 : okI P5 I_a34_83 = true := by decide +kernel
theorem w0_a34_83 : (iP1 P5 I_a34_83 T_a34).wf = true := by decide +kernel
theorem k0_a34_83 : check .leaf (iP1 P5 I_a34_83 T_a34) = true := by decide +kernel
theorem w1_a34_83 : (iP2 P5 I_a34_83 T_a34).wf = true := by decide +kernel
theorem k1_a34_83 : check .leaf (iP2 P5 I_a34_83 T_a34) = true := by decide +kernel
theorem w2_a34_83 : (iP3 P5 I_a34_83 T_a34).wf = true := by decide +kernel
theorem k2_a34_83 : check .leaf (iP3 P5 I_a34_83 T_a34) = true := by decide +kernel
theorem w3_a34_83 : (iP4 P5 I_a34_83 T_a34).wf = true := by decide +kernel
theorem k3_a34_83 : check .leaf (iP4 P5 I_a34_83 T_a34) = true := by decide +kernel
theorem bx_a34_83 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_83.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_83.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_83 w0_a34_83 w1_a34_83 w2_a34_83 w3_a34_83 k0_a34_83 k1_a34_83 k2_a34_83 k3_a34_83 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_84 : Iv := ⟨(3/4), (13/16), (10819/12500), (98347/100000), (741/800), (28769/100000), (4153/20000), (4937/20000), (25/32)⟩
theorem ok_a34_84 : okI P6 I_a34_84 = true := by decide +kernel
theorem w0_a34_84 : (iP1 P6 I_a34_84 T_a34).wf = true := by decide +kernel
theorem k0_a34_84 : check .leaf (iP1 P6 I_a34_84 T_a34) = true := by decide +kernel
theorem w1_a34_84 : (iP2 P6 I_a34_84 T_a34).wf = true := by decide +kernel
theorem k1_a34_84 : check .leaf (iP2 P6 I_a34_84 T_a34) = true := by decide +kernel
theorem w2_a34_84 : (iP3 P6 I_a34_84 T_a34).wf = true := by decide +kernel
theorem k2_a34_84 : check (.cut 2 .leaf .leaf) (iP3 P6 I_a34_84 T_a34) = true := by decide +kernel
theorem w3_a34_84 : (iP4 P6 I_a34_84 T_a34).wf = true := by decide +kernel
theorem k3_a34_84 : check (.cut 2 .leaf .leaf) (iP4 P6 I_a34_84 T_a34) = true := by decide +kernel
theorem bx_a34_84 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_84.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_84.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_84 w0_a34_84 w1_a34_84 w2_a34_84 w3_a34_84 k0_a34_84 k1_a34_84 k2_a34_84 k3_a34_84 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_85 : Iv := ⟨(13/16), (7/8), (18253/20000), (2061/2000), (97333/100000), (4153/20000), (6677/50000), (16989/100000), (27/32)⟩
theorem ok_a34_85 : okI P6 I_a34_85 = true := by decide +kernel
theorem w0_a34_85 : (iP1 P6 I_a34_85 T_a34).wf = true := by decide +kernel
theorem k0_a34_85 : check .leaf (iP1 P6 I_a34_85 T_a34) = true := by decide +kernel
theorem w1_a34_85 : (iP2 P6 I_a34_85 T_a34).wf = true := by decide +kernel
theorem k1_a34_85 : check .leaf (iP2 P6 I_a34_85 T_a34) = true := by decide +kernel
theorem w2_a34_85 : (iP3 P6 I_a34_85 T_a34).wf = true := by decide +kernel
theorem k2_a34_85 : check .leaf (iP3 P6 I_a34_85 T_a34) = true := by decide +kernel
theorem w3_a34_85 : (iP4 P6 I_a34_85 T_a34).wf = true := by decide +kernel
theorem k3_a34_85 : check .leaf (iP4 P6 I_a34_85 T_a34) = true := by decide +kernel
theorem bx_a34_85 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_85.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_85.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_85 w0_a34_85 w1_a34_85 w2_a34_85 w3_a34_85 k0_a34_85 k1_a34_85 k2_a34_85 k3_a34_85 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_86 : Iv := ⟨(3/4), (13/16), (23353/25000), (104961/100000), (19871/20000), (28769/100000), (4153/20000), (4937/20000), (25/32)⟩
theorem ok_a34_86 : okI P3 I_a34_86 = true := by decide +kernel
theorem w0_a34_86 : (iP1 P3 I_a34_86 T_a34).wf = true := by decide +kernel
theorem k0_a34_86 : check .leaf (iP1 P3 I_a34_86 T_a34) = true := by decide +kernel
theorem w1_a34_86 : (iP2 P3 I_a34_86 T_a34).wf = true := by decide +kernel
theorem k1_a34_86 : check .leaf (iP2 P3 I_a34_86 T_a34) = true := by decide +kernel
theorem w2_a34_86 : (iP3 P3 I_a34_86 T_a34).wf = true := by decide +kernel
theorem k2_a34_86 : check (.cut 2 .leaf .leaf) (iP3 P3 I_a34_86 T_a34) = true := by decide +kernel
theorem w3_a34_86 : (iP4 P3 I_a34_86 T_a34).wf = true := by decide +kernel
theorem k3_a34_86 : check (.cut 2 .leaf .leaf) (iP4 P3 I_a34_86 T_a34) = true := by decide +kernel
theorem bx_a34_86 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_86.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_86.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_86 w0_a34_86 w1_a34_86 w2_a34_86 w3_a34_86 k0_a34_86 k1_a34_86 k2_a34_86 k3_a34_86 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_87 : Iv := ⟨(13/16), (7/8), (98347/100000), (1373/1250), (5213/5000), (4153/20000), (6677/50000), (16989/100000), (27/32)⟩
theorem ok_a34_87 : okI P3 I_a34_87 = true := by decide +kernel
theorem w0_a34_87 : (iP1 P3 I_a34_87 T_a34).wf = true := by decide +kernel
theorem k0_a34_87 : check .leaf (iP1 P3 I_a34_87 T_a34) = true := by decide +kernel
theorem w1_a34_87 : (iP2 P3 I_a34_87 T_a34).wf = true := by decide +kernel
theorem k1_a34_87 : check .leaf (iP2 P3 I_a34_87 T_a34) = true := by decide +kernel
theorem w2_a34_87 : (iP3 P3 I_a34_87 T_a34).wf = true := by decide +kernel
theorem k2_a34_87 : check .leaf (iP3 P3 I_a34_87 T_a34) = true := by decide +kernel
theorem w3_a34_87 : (iP4 P3 I_a34_87 T_a34).wf = true := by decide +kernel
theorem k3_a34_87 : check .leaf (iP4 P3 I_a34_87 T_a34) = true := by decide +kernel
theorem bx_a34_87 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_87.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_87.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_87 w0_a34_87 w1_a34_87 w2_a34_87 w3_a34_87 k0_a34_87 k1_a34_87 k2_a34_87 k3_a34_87 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_88 : Iv := ⟨(3/4), (7/8), (12479/12500), (116197/100000), (108351/100000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_a34_88 : okI P4 I_a34_88 = true := by decide +kernel
theorem w0_a34_88 : (iP1 P4 I_a34_88 T_a34).wf = true := by decide +kernel
theorem k0_a34_88 : check .leaf (iP1 P4 I_a34_88 T_a34) = true := by decide +kernel
theorem w1_a34_88 : (iP2 P4 I_a34_88 T_a34).wf = true := by decide +kernel
theorem k1_a34_88 : check .leaf (iP2 P4 I_a34_88 T_a34) = true := by decide +kernel
theorem w2_a34_88 : (iP3 P4 I_a34_88 T_a34).wf = true := by decide +kernel
theorem k2_a34_88 : check .leaf (iP3 P4 I_a34_88 T_a34) = true := by decide +kernel
theorem w3_a34_88 : (iP4 P4 I_a34_88 T_a34).wf = true := by decide +kernel
theorem k3_a34_88 : check .leaf (iP4 P4 I_a34_88 T_a34) = true := by decide +kernel
theorem bx_a34_88 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_88.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_88.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_88 w0_a34_88 w1_a34_88 w2_a34_88 w3_a34_88 k0_a34_88 k1_a34_88 k2_a34_88 k3_a34_88 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_89 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_a34_89 : okI P0 I_a34_89 = true := by decide +kernel
theorem w0_a34_89 : (iP1 P0 I_a34_89 T_a34).wf = true := by decide +kernel
theorem k0_a34_89 : check .leaf (iP1 P0 I_a34_89 T_a34) = true := by decide +kernel
theorem w1_a34_89 : (iP2 P0 I_a34_89 T_a34).wf = true := by decide +kernel
theorem k1_a34_89 : check .leaf (iP2 P0 I_a34_89 T_a34) = true := by decide +kernel
theorem w2_a34_89 : (iP3 P0 I_a34_89 T_a34).wf = true := by decide +kernel
theorem k2_a34_89 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a34_89 T_a34) = true := by decide +kernel
theorem w3_a34_89 : (iP4 P0 I_a34_89 T_a34).wf = true := by decide +kernel
theorem k3_a34_89 : check (.cut 0 .leaf .leaf) (iP4 P0 I_a34_89 T_a34) = true := by decide +kernel
theorem bx_a34_89 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_89.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_89.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_89 w0_a34_89 w1_a34_89 w2_a34_89 w3_a34_89 k0_a34_89 k1_a34_89 k2_a34_89 k3_a34_89 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_0 : Iv := ⟨(0), (1/128), (0), (1941/100000), (61/6250), (0), (121301/25000), (242601/50000), (1)⟩
theorem ok_b34_0 : okT P0 I_b34_0 = true := by decide +kernel
theorem w0_b34_0 : (tP1 P0 I_b34_0 T_b34).wf = true := by decide +kernel
theorem k0_b34_0 : check (.cut 2 .leaf .leaf) (tP1 P0 I_b34_0 T_b34) = true := by decide +kernel
theorem w1_b34_0 : (tP2 P0 I_b34_0 T_b34).wf = true := by decide +kernel
theorem k1_b34_0 : check .leaf (tP2 P0 I_b34_0 T_b34) = true := by decide +kernel
theorem w2_b34_0 : (tP3 P0 I_b34_0 T_b34).wf = true := by decide +kernel
theorem k2_b34_0 : check .leaf (tP3 P0 I_b34_0 T_b34) = true := by decide +kernel
theorem w3_b34_0 : (tP4 P0 I_b34_0 T_b34).wf = true := by decide +kernel
theorem k3_b34_0 : check .leaf (tP4 P0 I_b34_0 T_b34) = true := by decide +kernel
theorem bx_b34_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_b34_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  tail_sound ok_b34_0 w0_b34_0 w1_b34_0 w2_b34_0 w3_b34_0 k0_b34_0 k1_b34_0 k2_b34_0 k3_b34_0 M lo hi Y0 he1 x0 x1 hr
def I_b34_1 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_b34_1 : okI P0 I_b34_1 = true := by decide +kernel
theorem w0_b34_1 : (iP1 P0 I_b34_1 T_b34).wf = true := by decide +kernel
theorem k0_b34_1 : check .leaf (iP1 P0 I_b34_1 T_b34) = true := by decide +kernel
theorem w1_b34_1 : (iP2 P0 I_b34_1 T_b34).wf = true := by decide +kernel
theorem k1_b34_1 : check .leaf (iP2 P0 I_b34_1 T_b34) = true := by decide +kernel
theorem w2_b34_1 : (iP3 P0 I_b34_1 T_b34).wf = true := by decide +kernel
theorem k2_b34_1 : check .leaf (iP3 P0 I_b34_1 T_b34) = true := by decide +kernel
theorem w3_b34_1 : (iP4 P0 I_b34_1 T_b34).wf = true := by decide +kernel
theorem k3_b34_1 : check .leaf (iP4 P0 I_b34_1 T_b34) = true := by decide +kernel
theorem bx_b34_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_1 w0_b34_1 w1_b34_1 w2_b34_1 w3_b34_1 k0_b34_1 k1_b34_1 k2_b34_1 k3_b34_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_2 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_b34_2 : okI P0 I_b34_2 = true := by decide +kernel
theorem w0_b34_2 : (iP1 P0 I_b34_2 T_b34).wf = true := by decide +kernel
theorem k0_b34_2 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b34_2 T_b34) = true := by decide +kernel
theorem w1_b34_2 : (iP2 P0 I_b34_2 T_b34).wf = true := by decide +kernel
theorem k1_b34_2 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b34_2 T_b34) = true := by decide +kernel
theorem w2_b34_2 : (iP3 P0 I_b34_2 T_b34).wf = true := by decide +kernel
theorem k2_b34_2 : check .leaf (iP3 P0 I_b34_2 T_b34) = true := by decide +kernel
theorem w3_b34_2 : (iP4 P0 I_b34_2 T_b34).wf = true := by decide +kernel
theorem k3_b34_2 : check .leaf (iP4 P0 I_b34_2 T_b34) = true := by decide +kernel
theorem bx_b34_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_2 w0_b34_2 w1_b34_2 w2_b34_2 w3_b34_2 k0_b34_2 k1_b34_2 k2_b34_2 k3_b34_2 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
