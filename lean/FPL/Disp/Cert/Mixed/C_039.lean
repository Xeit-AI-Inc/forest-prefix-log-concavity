import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 039

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b34_58 : Iv := ⟨(13/64), (27/128), (1587/4000), (4249/10000), (20547/50000), (79697/50000), (7781/5000), (9843/6250), (53/256)⟩
theorem ok_b34_58 : okI P14 I_b34_58 = true := by decide +kernel
theorem w0_b34_58 : (iP1 P14 I_b34_58 T_b34).wf = true := by decide +kernel
theorem k0_b34_58 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_58 T_b34) = true := by decide +kernel
theorem w1_b34_58 : (iP2 P14 I_b34_58 T_b34).wf = true := by decide +kernel
theorem k1_b34_58 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_58 T_b34) = true := by decide +kernel
theorem w2_b34_58 : (iP3 P14 I_b34_58 T_b34).wf = true := by decide +kernel
theorem k2_b34_58 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P14 I_b34_58 T_b34) = true := by decide +kernel
theorem w3_b34_58 : (iP4 P14 I_b34_58 T_b34).wf = true := by decide +kernel
theorem k3_b34_58 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) .leaf) .leaf) (iP4 P14 I_b34_58 T_b34) = true := by decide +kernel
theorem bx_b34_58 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_58.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_58.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_58 w0_b34_58 w1_b34_58 w2_b34_58 w3_b34_58 k0_b34_58 k1_b34_58 k2_b34_58 k3_b34_58 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_59 : Iv := ⟨(27/128), (7/32), (19669/50000), (10941/25000), (41577/100000), (7781/5000), (151983/100000), (19223/12500), (55/256)⟩
theorem ok_b34_59 : okI P4 I_b34_59 = true := by decide +kernel
theorem w0_b34_59 : (iP1 P4 I_b34_59 T_b34).wf = true := by decide +kernel
theorem k0_b34_59 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_59 T_b34) = true := by decide +kernel
theorem w1_b34_59 : (iP2 P4 I_b34_59 T_b34).wf = true := by decide +kernel
theorem k1_b34_59 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_59 T_b34) = true := by decide +kernel
theorem w2_b34_59 : (iP3 P4 I_b34_59 T_b34).wf = true := by decide +kernel
theorem k2_b34_59 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P4 I_b34_59 T_b34) = true := by decide +kernel
theorem w3_b34_59 : (iP4 P4 I_b34_59 T_b34).wf = true := by decide +kernel
theorem k3_b34_59 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) .leaf) .leaf) (iP4 P4 I_b34_59 T_b34) = true := by decide +kernel
theorem bx_b34_59 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_59.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_59.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_59 w0_b34_59 w1_b34_59 w2_b34_59 w3_b34_59 k0_b34_59 k1_b34_59 k2_b34_59 k3_b34_59 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_60 : Iv := ⟨(7/32), (1/4), (37199/100000), (22593/50000), (20637/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_b34_60 : okI P3 I_b34_60 = true := by decide +kernel
theorem w0_b34_60 : (iP1 P3 I_b34_60 T_b34).wf = true := by decide +kernel
theorem k0_b34_60 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_60 T_b34) = true := by decide +kernel
theorem w1_b34_60 : (iP2 P3 I_b34_60 T_b34).wf = true := by decide +kernel
theorem k1_b34_60 : check (.cut 2 .leaf .leaf) (iP2 P3 I_b34_60 T_b34) = true := by decide +kernel
theorem w2_b34_60 : (iP3 P3 I_b34_60 T_b34).wf = true := by decide +kernel
theorem k2_b34_60 : check (.cut 2 .leaf .leaf) (iP3 P3 I_b34_60 T_b34) = true := by decide +kernel
theorem w3_b34_60 : (iP4 P3 I_b34_60 T_b34).wf = true := by decide +kernel
theorem k3_b34_60 : check (.cut 2 .leaf .leaf) (iP4 P3 I_b34_60 T_b34) = true := by decide +kernel
theorem bx_b34_60 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_60.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_60.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_60 w0_b34_60 w1_b34_60 w2_b34_60 w3_b34_60 k0_b34_60 k1_b34_60 k2_b34_60 k3_b34_60 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_61 : Iv := ⟨(7/32), (29/128), (8107/20000), (22511/50000), (8561/20000), (151983/100000), (74237/50000), (37553/25000), (57/256)⟩
theorem ok_b34_61 : okI P4 I_b34_61 = true := by decide +kernel
theorem w0_b34_61 : (iP1 P4 I_b34_61 T_b34).wf = true := by decide +kernel
theorem k0_b34_61 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_61 T_b34) = true := by decide +kernel
theorem w1_b34_61 : (iP2 P4 I_b34_61 T_b34).wf = true := by decide +kernel
theorem k1_b34_61 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_61 T_b34) = true := by decide +kernel
theorem w2_b34_61 : (iP3 P4 I_b34_61 T_b34).wf = true := by decide +kernel
theorem k2_b34_61 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P4 I_b34_61 T_b34) = true := by decide +kernel
theorem w3_b34_61 : (iP4 P4 I_b34_61 T_b34).wf = true := by decide +kernel
theorem k3_b34_61 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P4 I_b34_61 T_b34) = true := by decide +kernel
theorem bx_b34_61 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_61.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_61.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_61 w0_b34_61 w1_b34_61 w2_b34_61 w3_b34_61 k0_b34_61 k1_b34_61 k2_b34_61 k3_b34_61 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_62 : Iv := ⟨(29/128), (15/64), (41719/100000), (9253/20000), (44019/100000), (74237/50000), (36271/25000), (146763/100000), (59/256)⟩
theorem ok_b34_62 : okI P4 I_b34_62 = true := by decide +kernel
theorem w0_b34_62 : (iP1 P4 I_b34_62 T_b34).wf = true := by decide +kernel
theorem k0_b34_62 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_62 T_b34) = true := by decide +kernel
theorem w1_b34_62 : (iP2 P4 I_b34_62 T_b34).wf = true := by decide +kernel
theorem k1_b34_62 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_62 T_b34) = true := by decide +kernel
theorem w2_b34_62 : (iP3 P4 I_b34_62 T_b34).wf = true := by decide +kernel
theorem k2_b34_62 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P4 I_b34_62 T_b34) = true := by decide +kernel
theorem w3_b34_62 : (iP4 P4 I_b34_62 T_b34).wf = true := by decide +kernel
theorem k3_b34_62 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P4 I_b34_62 T_b34) = true := by decide +kernel
theorem bx_b34_62 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_62.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_62.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_62 w0_b34_62 w1_b34_62 w2_b34_62 w3_b34_62 k0_b34_62 k1_b34_62 k2_b34_62 k3_b34_62 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_63 : Iv := ⟨(15/64), (1/4), (5361/12500), (1522/3125), (573/1250), (36271/25000), (13863/10000), (35451/25000), (31/128)⟩
theorem ok_b34_63 : okI P4 I_b34_63 = true := by decide +kernel
theorem w0_b34_63 : (iP1 P4 I_b34_63 T_b34).wf = true := by decide +kernel
theorem k0_b34_63 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_63 T_b34) = true := by decide +kernel
theorem w1_b34_63 : (iP2 P4 I_b34_63 T_b34).wf = true := by decide +kernel
theorem k1_b34_63 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_63 T_b34) = true := by decide +kernel
theorem w2_b34_63 : (iP3 P4 I_b34_63 T_b34).wf = true := by decide +kernel
theorem k2_b34_63 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P4 I_b34_63 T_b34) = true := by decide +kernel
theorem w3_b34_63 : (iP4 P4 I_b34_63 T_b34).wf = true := by decide +kernel
theorem k3_b34_63 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P4 I_b34_63 T_b34) = true := by decide +kernel
theorem bx_b34_63 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_63.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_63.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_63 w0_b34_63 w1_b34_63 w2_b34_63 w3_b34_63 k0_b34_63 k1_b34_63 k2_b34_63 k3_b34_63 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_64 : Iv := ⟨(1/4), (17/64), (1353/4000), (4963/12500), (36809/100000), (13863/10000), (16571/12500), (4236/3125), (33/128)⟩
theorem ok_b34_64 : okI P5 I_b34_64 = true := by decide +kernel
theorem w0_b34_64 : (iP1 P5 I_b34_64 T_b34).wf = true := by decide +kernel
theorem k0_b34_64 : check (.cut 2 .leaf .leaf) (iP1 P5 I_b34_64 T_b34) = true := by decide +kernel
theorem w1_b34_64 : (iP2 P5 I_b34_64 T_b34).wf = true := by decide +kernel
theorem k1_b34_64 : check (.cut 2 .leaf .leaf) (iP2 P5 I_b34_64 T_b34) = true := by decide +kernel
theorem w2_b34_64 : (iP3 P5 I_b34_64 T_b34).wf = true := by decide +kernel
theorem k2_b34_64 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_b34_64 T_b34) = true := by decide +kernel
theorem w3_b34_64 : (iP4 P5 I_b34_64 T_b34).wf = true := by decide +kernel
theorem k3_b34_64 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_b34_64 T_b34) = true := by decide +kernel
theorem bx_b34_64 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_64.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_64.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_64 w0_b34_64 w1_b34_64 w2_b34_64 w3_b34_64 k0_b34_64 k1_b34_64 k2_b34_64 k3_b34_64 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_65 : Iv := ⟨(17/64), (9/32), (35603/100000), (41613/100000), (19327/50000), (16571/12500), (31713/25000), (32417/25000), (35/128)⟩
theorem ok_b34_65 : okI P5 I_b34_65 = true := by decide +kernel
theorem w0_b34_65 : (iP1 P5 I_b34_65 T_b34).wf = true := by decide +kernel
theorem k0_b34_65 : check (.cut 2 .leaf .leaf) (iP1 P5 I_b34_65 T_b34) = true := by decide +kernel
theorem w1_b34_65 : (iP2 P5 I_b34_65 T_b34).wf = true := by decide +kernel
theorem k1_b34_65 : check (.cut 2 .leaf .leaf) (iP2 P5 I_b34_65 T_b34) = true := by decide +kernel
theorem w2_b34_65 : (iP3 P5 I_b34_65 T_b34).wf = true := by decide +kernel
theorem k2_b34_65 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_b34_65 T_b34) = true := by decide +kernel
theorem w3_b34_65 : (iP4 P5 I_b34_65 T_b34).wf = true := by decide +kernel
theorem k3_b34_65 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_b34_65 T_b34) = true := by decide +kernel
theorem bx_b34_65 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_65.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_65.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_65 w0_b34_65 w1_b34_65 w2_b34_65 w3_b34_65 k0_b34_65 k1_b34_65 k2_b34_65 k3_b34_65 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_66 : Iv := ⟨(1/4), (9/32), (37757/100000), (22851/50000), (4181/10000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_b34_66 : okI P6 I_b34_66 = true := by decide +kernel
theorem w0_b34_66 : (iP1 P6 I_b34_66 T_b34).wf = true := by decide +kernel
theorem k0_b34_66 : check (.cut 2 .leaf .leaf) (iP1 P6 I_b34_66 T_b34) = true := by decide +kernel
theorem w1_b34_66 : (iP2 P6 I_b34_66 T_b34).wf = true := by decide +kernel
theorem k1_b34_66 : check (.cut 2 .leaf .leaf) (iP2 P6 I_b34_66 T_b34) = true := by decide +kernel
theorem w2_b34_66 : (iP3 P6 I_b34_66 T_b34).wf = true := by decide +kernel
theorem k2_b34_66 : check (.cut 2 .leaf .leaf) (iP3 P6 I_b34_66 T_b34) = true := by decide +kernel
theorem w3_b34_66 : (iP4 P6 I_b34_66 T_b34).wf = true := by decide +kernel
theorem k3_b34_66 : check (.cut 2 .leaf .leaf) (iP4 P6 I_b34_66 T_b34) = true := by decide +kernel
theorem bx_b34_66 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_66.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_66.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_66 w0_b34_66 w1_b34_66 w2_b34_66 w3_b34_66 k0_b34_66 k1_b34_66 k2_b34_66 k3_b34_66 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_67 : Iv := ⟨(9/32), (19/64), (37349/100000), (43487/100000), (20233/50000), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_b34_67 : okI P5 I_b34_67 = true := by decide +kernel
theorem w0_b34_67 : (iP1 P5 I_b34_67 T_b34).wf = true := by decide +kernel
theorem k0_b34_67 : check (.cut 2 .leaf .leaf) (iP1 P5 I_b34_67 T_b34) = true := by decide +kernel
theorem w1_b34_67 : (iP2 P5 I_b34_67 T_b34).wf = true := by decide +kernel
theorem k1_b34_67 : check (.cut 2 .leaf .leaf) (iP2 P5 I_b34_67 T_b34) = true := by decide +kernel
theorem w2_b34_67 : (iP3 P5 I_b34_67 T_b34).wf = true := by decide +kernel
theorem k2_b34_67 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_b34_67 T_b34) = true := by decide +kernel
theorem w3_b34_67 : (iP4 P5 I_b34_67 T_b34).wf = true := by decide +kernel
theorem k3_b34_67 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P5 I_b34_67 T_b34) = true := by decide +kernel
theorem bx_b34_67 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_67.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_67.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_67 w0_b34_67 w1_b34_67 w2_b34_67 w3_b34_67 k0_b34_67 k1_b34_67 k2_b34_67 k3_b34_67 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_68 : Iv := ⟨(19/64), (5/16), (19533/50000), (22663/50000), (21123/50000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_b34_68 : okI P5 I_b34_68 = true := by decide +kernel
theorem w0_b34_68 : (iP1 P5 I_b34_68 T_b34).wf = true := by decide +kernel
theorem k0_b34_68 : check (.cut 2 .leaf .leaf) (iP1 P5 I_b34_68 T_b34) = true := by decide +kernel
theorem w1_b34_68 : (iP2 P5 I_b34_68 T_b34).wf = true := by decide +kernel
theorem k1_b34_68 : check (.cut 2 .leaf .leaf) (iP2 P5 I_b34_68 T_b34) = true := by decide +kernel
theorem w2_b34_68 : (iP3 P5 I_b34_68 T_b34).wf = true := by decide +kernel
theorem k2_b34_68 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_b34_68 T_b34) = true := by decide +kernel
theorem w3_b34_68 : (iP4 P5 I_b34_68 T_b34).wf = true := by decide +kernel
theorem k3_b34_68 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P5 I_b34_68 T_b34) = true := by decide +kernel
theorem bx_b34_68 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_68.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_68.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_68 w0_b34_68 w1_b34_68 w2_b34_68 w3_b34_68 k0_b34_68 k1_b34_68 k2_b34_68 k3_b34_68 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_69 : Iv := ⟨(9/32), (5/16), (41613/100000), (49697/100000), (22869/50000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_b34_69 : okI P6 I_b34_69 = true := by decide +kernel
theorem w0_b34_69 : (iP1 P6 I_b34_69 T_b34).wf = true := by decide +kernel
theorem k0_b34_69 : check (.cut 2 .leaf .leaf) (iP1 P6 I_b34_69 T_b34) = true := by decide +kernel
theorem w1_b34_69 : (iP2 P6 I_b34_69 T_b34).wf = true := by decide +kernel
theorem k1_b34_69 : check (.cut 2 .leaf .leaf) (iP2 P6 I_b34_69 T_b34) = true := by decide +kernel
theorem w2_b34_69 : (iP3 P6 I_b34_69 T_b34).wf = true := by decide +kernel
theorem k2_b34_69 : check (.cut 2 .leaf .leaf) (iP3 P6 I_b34_69 T_b34) = true := by decide +kernel
theorem w3_b34_69 : (iP4 P6 I_b34_69 T_b34).wf = true := by decide +kernel
theorem k3_b34_69 : check (.cut 2 .leaf .leaf) (iP4 P6 I_b34_69 T_b34) = true := by decide +kernel
theorem bx_b34_69 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_69.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_69.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_69 w0_b34_69 w1_b34_69 w2_b34_69 w3_b34_69 k0_b34_69 k1_b34_69 k2_b34_69 k3_b34_69 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_70 : Iv := ⟨(5/16), (11/32), (20377/50000), (9301/20000), (5459/12500), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_b34_70 : okI P9 I_b34_70 = true := by decide +kernel
theorem w0_b34_70 : (iP1 P9 I_b34_70 T_b34).wf = true := by decide +kernel
theorem k0_b34_70 : check (.cut 2 .leaf .leaf) (iP1 P9 I_b34_70 T_b34) = true := by decide +kernel
theorem w1_b34_70 : (iP2 P9 I_b34_70 T_b34).wf = true := by decide +kernel
theorem k1_b34_70 : check (.cut 2 .leaf .leaf) (iP2 P9 I_b34_70 T_b34) = true := by decide +kernel
theorem w2_b34_70 : (iP3 P9 I_b34_70 T_b34).wf = true := by decide +kernel
theorem k2_b34_70 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P9 I_b34_70 T_b34) = true := by decide +kernel
theorem w3_b34_70 : (iP4 P9 I_b34_70 T_b34).wf = true := by decide +kernel
theorem k3_b34_70 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_b34_70 T_b34) = true := by decide +kernel
theorem bx_b34_70 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_70.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_70.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_70 w0_b34_70 w1_b34_70 w2_b34_70 w3_b34_70 k0_b34_70 k1_b34_70 k2_b34_70 k3_b34_70 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_71 : Iv := ⟨(5/16), (11/32), (21533/50000), (9781/20000), (4603/10000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_b34_71 : okI P10 I_b34_71 = true := by decide +kernel
theorem w0_b34_71 : (iP1 P10 I_b34_71 T_b34).wf = true := by decide +kernel
theorem k0_b34_71 : check (.cut 2 .leaf .leaf) (iP1 P10 I_b34_71 T_b34) = true := by decide +kernel
theorem w1_b34_71 : (iP2 P10 I_b34_71 T_b34).wf = true := by decide +kernel
theorem k1_b34_71 : check (.cut 2 .leaf .leaf) (iP2 P10 I_b34_71 T_b34) = true := by decide +kernel
theorem w2_b34_71 : (iP3 P10 I_b34_71 T_b34).wf = true := by decide +kernel
theorem k2_b34_71 : check (.cut 2 .leaf .leaf) (iP3 P10 I_b34_71 T_b34) = true := by decide +kernel
theorem w3_b34_71 : (iP4 P10 I_b34_71 T_b34).wf = true := by decide +kernel
theorem k3_b34_71 : check (.cut 2 .leaf .leaf) (iP4 P10 I_b34_71 T_b34) = true := by decide +kernel
theorem bx_b34_71 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_71.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_71.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_71 w0_b34_71 w1_b34_71 w2_b34_71 w3_b34_71 k0_b34_71 k1_b34_71 k2_b34_71 k3_b34_71 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_72 : Iv := ⟨(11/32), (3/8), (22023/50000), (4983/10000), (23491/50000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_b34_72 : okI P9 I_b34_72 = true := by decide +kernel
theorem w0_b34_72 : (iP1 P9 I_b34_72 T_b34).wf = true := by decide +kernel
theorem k0_b34_72 : check (.cut 2 .leaf .leaf) (iP1 P9 I_b34_72 T_b34) = true := by decide +kernel
theorem w1_b34_72 : (iP2 P9 I_b34_72 T_b34).wf = true := by decide +kernel
theorem k1_b34_72 : check .leaf (iP2 P9 I_b34_72 T_b34) = true := by decide +kernel
theorem w2_b34_72 : (iP3 P9 I_b34_72 T_b34).wf = true := by decide +kernel
theorem k2_b34_72 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P9 I_b34_72 T_b34) = true := by decide +kernel
theorem w3_b34_72 : (iP4 P9 I_b34_72 T_b34).wf = true := by decide +kernel
theorem k3_b34_72 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_b34_72 T_b34) = true := by decide +kernel
theorem bx_b34_72 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_72.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_72.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_72 w0_b34_72 w1_b34_72 w2_b34_72 w3_b34_72 k0_b34_72 k1_b34_72 k2_b34_72 k3_b34_72 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_73 : Iv := ⟨(11/32), (3/8), (9301/20000), (52361/100000), (49477/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_b34_73 : okI P10 I_b34_73 = true := by decide +kernel
theorem w0_b34_73 : (iP1 P10 I_b34_73 T_b34).wf = true := by decide +kernel
theorem k0_b34_73 : check (.cut 2 .leaf .leaf) (iP1 P10 I_b34_73 T_b34) = true := by decide +kernel
theorem w1_b34_73 : (iP2 P10 I_b34_73 T_b34).wf = true := by decide +kernel
theorem k1_b34_73 : check .leaf (iP2 P10 I_b34_73 T_b34) = true := by decide +kernel
theorem w2_b34_73 : (iP3 P10 I_b34_73 T_b34).wf = true := by decide +kernel
theorem k2_b34_73 : check (.cut 2 .leaf .leaf) (iP3 P10 I_b34_73 T_b34) = true := by decide +kernel
theorem w3_b34_73 : (iP4 P10 I_b34_73 T_b34).wf = true := by decide +kernel
theorem k3_b34_73 : check (.cut 2 .leaf .leaf) (iP4 P10 I_b34_73 T_b34) = true := by decide +kernel
theorem bx_b34_73 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_73.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_73.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_73 w0_b34_73 w1_b34_73 w2_b34_73 w3_b34_73 k0_b34_73 k1_b34_73 k2_b34_73 k3_b34_73 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_74 : Iv := ⟨(5/16), (3/8), (22663/50000), (28619/50000), (51461/100000), (29079/25000), (24521/25000), (106783/100000), (11/32)⟩
theorem ok_b34_74 : okI P6 I_b34_74 = true := by decide +kernel
theorem w0_b34_74 : (iP1 P6 I_b34_74 T_b34).wf = true := by decide +kernel
theorem k0_b34_74 : check (.cut 2 .leaf .leaf) (iP1 P6 I_b34_74 T_b34) = true := by decide +kernel
theorem w1_b34_74 : (iP2 P6 I_b34_74 T_b34).wf = true := by decide +kernel
theorem k1_b34_74 : check (.cut 2 .leaf .leaf) (iP2 P6 I_b34_74 T_b34) = true := by decide +kernel
theorem w2_b34_74 : (iP3 P6 I_b34_74 T_b34).wf = true := by decide +kernel
theorem k2_b34_74 : check (.cut 2 .leaf .leaf) (iP3 P6 I_b34_74 T_b34) = true := by decide +kernel
theorem w3_b34_74 : (iP4 P6 I_b34_74 T_b34).wf = true := by decide +kernel
theorem k3_b34_74 : check (.cut 2 .leaf .leaf) (iP4 P6 I_b34_74 T_b34) = true := by decide +kernel
theorem bx_b34_74 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_74.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_74.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_74 w0_b34_74 w1_b34_74 w2_b34_74 w3_b34_74 k0_b34_74 k1_b34_74 k2_b34_74 k3_b34_74 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_75 : Iv := ⟨(1/4), (9/32), (41541/100000), (49631/100000), (45669/100000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_b34_75 : okI P3 I_b34_75 = true := by decide +kernel
theorem w0_b34_75 : (iP1 P3 I_b34_75 T_b34).wf = true := by decide +kernel
theorem k0_b34_75 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_75 T_b34) = true := by decide +kernel
theorem w1_b34_75 : (iP2 P3 I_b34_75 T_b34).wf = true := by decide +kernel
theorem k1_b34_75 : check (.cut 2 .leaf .leaf) (iP2 P3 I_b34_75 T_b34) = true := by decide +kernel
theorem w2_b34_75 : (iP3 P3 I_b34_75 T_b34).wf = true := by decide +kernel
theorem k2_b34_75 : check (.cut 2 .leaf .leaf) (iP3 P3 I_b34_75 T_b34) = true := by decide +kernel
theorem w3_b34_75 : (iP4 P3 I_b34_75 T_b34).wf = true := by decide +kernel
theorem k3_b34_75 : check (.cut 2 .leaf .leaf) (iP4 P3 I_b34_75 T_b34) = true := by decide +kernel
theorem bx_b34_75 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_75.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_75.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_75 w0_b34_75 w1_b34_75 w2_b34_75 w3_b34_75 k0_b34_75 k1_b34_75 k2_b34_75 k3_b34_75 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_76 : Iv := ⟨(1/4), (9/32), (22593/50000), (53411/100000), (9877/20000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_b34_76 : okI P4 I_b34_76 = true := by decide +kernel
theorem w0_b34_76 : (iP1 P4 I_b34_76 T_b34).wf = true := by decide +kernel
theorem k0_b34_76 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_76 T_b34) = true := by decide +kernel
theorem w1_b34_76 : (iP2 P4 I_b34_76 T_b34).wf = true := by decide +kernel
theorem k1_b34_76 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_76 T_b34) = true := by decide +kernel
theorem w2_b34_76 : (iP3 P4 I_b34_76 T_b34).wf = true := by decide +kernel
theorem k2_b34_76 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P4 I_b34_76 T_b34) = true := by decide +kernel
theorem w3_b34_76 : (iP4 P4 I_b34_76 T_b34).wf = true := by decide +kernel
theorem k3_b34_76 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P4 I_b34_76 T_b34) = true := by decide +kernel
theorem bx_b34_76 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_76.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_76.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_76 w0_b34_76 w1_b34_76 w2_b34_76 w3_b34_76 k0_b34_76 k1_b34_76 k2_b34_76 k3_b34_76 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_77 : Iv := ⟨(9/32), (5/16), (22851/50000), (26943/50000), (49879/100000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_b34_77 : okI P3 I_b34_77 = true := by decide +kernel
theorem w0_b34_77 : (iP1 P3 I_b34_77 T_b34).wf = true := by decide +kernel
theorem k0_b34_77 : check (.cut 2 .leaf .leaf) (iP1 P3 I_b34_77 T_b34) = true := by decide +kernel
theorem w1_b34_77 : (iP2 P3 I_b34_77 T_b34).wf = true := by decide +kernel
theorem k1_b34_77 : check (.cut 2 .leaf .leaf) (iP2 P3 I_b34_77 T_b34) = true := by decide +kernel
theorem w2_b34_77 : (iP3 P3 I_b34_77 T_b34).wf = true := by decide +kernel
theorem k2_b34_77 : check (.cut 2 .leaf .leaf) (iP3 P3 I_b34_77 T_b34) = true := by decide +kernel
theorem w3_b34_77 : (iP4 P3 I_b34_77 T_b34).wf = true := by decide +kernel
theorem k3_b34_77 : check (.cut 2 .leaf .leaf) (iP4 P3 I_b34_77 T_b34) = true := by decide +kernel
theorem bx_b34_77 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_77.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_77.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_77 w0_b34_77 w1_b34_77 w2_b34_77 w3_b34_77 k0_b34_77 k1_b34_77 k2_b34_77 k3_b34_77 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_78 : Iv := ⟨(9/32), (5/16), (49631/100000), (28953/50000), (10771/20000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_b34_78 : okI P4 I_b34_78 = true := by decide +kernel
theorem w0_b34_78 : (iP1 P4 I_b34_78 T_b34).wf = true := by decide +kernel
theorem k0_b34_78 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_78 T_b34) = true := by decide +kernel
theorem w1_b34_78 : (iP2 P4 I_b34_78 T_b34).wf = true := by decide +kernel
theorem k1_b34_78 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_78 T_b34) = true := by decide +kernel
theorem w2_b34_78 : (iP3 P4 I_b34_78 T_b34).wf = true := by decide +kernel
theorem k2_b34_78 : check (.cut 2 .leaf .leaf) (iP3 P4 I_b34_78 T_b34) = true := by decide +kernel
theorem w3_b34_78 : (iP4 P4 I_b34_78 T_b34).wf = true := by decide +kernel
theorem k3_b34_78 : check (.cut 2 .leaf (.cut 2 (.cut 1 .leaf .leaf) .leaf)) (iP4 P4 I_b34_78 T_b34) = true := by decide +kernel
theorem bx_b34_78 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_78.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_78.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_78 w0_b34_78 w1_b34_78 w2_b34_78 w3_b34_78 k0_b34_78 k1_b34_78 k2_b34_78 k3_b34_78 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_79 : Iv := ⟨(5/16), (3/8), (49697/100000), (61889/100000), (2799/5000), (29079/25000), (24521/25000), (106783/100000), (11/32)⟩
theorem ok_b34_79 : okI P3 I_b34_79 = true := by decide +kernel
theorem w0_b34_79 : (iP1 P3 I_b34_79 T_b34).wf = true := by decide +kernel
theorem k0_b34_79 : check (.cut 2 .leaf .leaf) (iP1 P3 I_b34_79 T_b34) = true := by decide +kernel
theorem w1_b34_79 : (iP2 P3 I_b34_79 T_b34).wf = true := by decide +kernel
theorem k1_b34_79 : check (.cut 2 .leaf .leaf) (iP2 P3 I_b34_79 T_b34) = true := by decide +kernel
theorem w2_b34_79 : (iP3 P3 I_b34_79 T_b34).wf = true := by decide +kernel
theorem k2_b34_79 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b34_79 T_b34) = true := by decide +kernel
theorem w3_b34_79 : (iP4 P3 I_b34_79 T_b34).wf = true := by decide +kernel
theorem k3_b34_79 : check (.cut 2 .leaf .leaf) (iP4 P3 I_b34_79 T_b34) = true := by decide +kernel
theorem bx_b34_79 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_79.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_79.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_79 w0_b34_79 w1_b34_79 w2_b34_79 w3_b34_79 k0_b34_79 k1_b34_79 k2_b34_79 k3_b34_79 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_80 : Iv := ⟨(5/16), (11/32), (26943/50000), (1944/3125), (11627/20000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_b34_80 : okI P4 I_b34_80 = true := by decide +kernel
theorem w0_b34_80 : (iP1 P4 I_b34_80 T_b34).wf = true := by decide +kernel
theorem k0_b34_80 : check (.cut 2 .leaf .leaf) (iP1 P4 I_b34_80 T_b34) = true := by decide +kernel
theorem w1_b34_80 : (iP2 P4 I_b34_80 T_b34).wf = true := by decide +kernel
theorem k1_b34_80 : check (.cut 2 .leaf .leaf) (iP2 P4 I_b34_80 T_b34) = true := by decide +kernel
theorem w2_b34_80 : (iP3 P4 I_b34_80 T_b34).wf = true := by decide +kernel
theorem k2_b34_80 : check (.cut 2 .leaf .leaf) (iP3 P4 I_b34_80 T_b34) = true := by decide +kernel
theorem w3_b34_80 : (iP4 P4 I_b34_80 T_b34).wf = true := by decide +kernel
theorem k3_b34_80 : check (.cut 2 .leaf .leaf) (iP4 P4 I_b34_80 T_b34) = true := by decide +kernel
theorem bx_b34_80 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_80.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_80.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_80 w0_b34_80 w1_b34_80 w2_b34_80 w3_b34_80 k0_b34_80 k1_b34_80 k2_b34_80 k3_b34_80 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_81 : Iv := ⟨(11/32), (3/8), (57967/100000), (66333/100000), (62239/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_b34_81 : okI P4 I_b34_81 = true := by decide +kernel
theorem w0_b34_81 : (iP1 P4 I_b34_81 T_b34).wf = true := by decide +kernel
theorem k0_b34_81 : check (.cut 2 .leaf .leaf) (iP1 P4 I_b34_81 T_b34) = true := by decide +kernel
theorem w1_b34_81 : (iP2 P4 I_b34_81 T_b34).wf = true := by decide +kernel
theorem k1_b34_81 : check (.cut 2 .leaf .leaf) (iP2 P4 I_b34_81 T_b34) = true := by decide +kernel
theorem w2_b34_81 : (iP3 P4 I_b34_81 T_b34).wf = true := by decide +kernel
theorem k2_b34_81 : check (.cut 2 .leaf .leaf) (iP3 P4 I_b34_81 T_b34) = true := by decide +kernel
theorem w3_b34_81 : (iP4 P4 I_b34_81 T_b34).wf = true := by decide +kernel
theorem k3_b34_81 : check (.cut 2 .leaf .leaf) (iP4 P4 I_b34_81 T_b34) = true := by decide +kernel
theorem bx_b34_81 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_81.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_81.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_81 w0_b34_81 w1_b34_81 w2_b34_81 w3_b34_81 k0_b34_81 k1_b34_81 k2_b34_81 k3_b34_81 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
