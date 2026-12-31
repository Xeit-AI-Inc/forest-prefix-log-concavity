import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 002

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1a_39 : Iv := ⟨(15/64), (1/4), (6403/20000), (37757/100000), (34929/100000), (36271/25000), (13863/10000), (35451/25000), (31/128)⟩
theorem ok_c1a_39 : okI P5 I_c1a_39 = true := by decide +kernel
theorem w0_c1a_39 : (iP1 P5 I_c1a_39 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_39 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1a_39 T_c1a) = true := by decide +kernel
theorem w1_c1a_39 : (iP2 P5 I_c1a_39 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_39 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1a_39 T_c1a) = true := by decide +kernel
theorem w2_c1a_39 : (iP3 P5 I_c1a_39 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_39 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P5 I_c1a_39 T_c1a) = true := by decide +kernel
theorem w3_c1a_39 : (iP4 P5 I_c1a_39 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_39 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP4 P5 I_c1a_39 T_c1a) = true := by decide +kernel
theorem bx_c1a_39 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_39.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_39.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_39 w0_c1a_39 w1_c1a_39 w2_c1a_39 w3_c1a_39 k0_c1a_39 k1_c1a_39 k2_c1a_39 k3_c1a_39 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_40 : Iv := ⟨(7/32), (1/4), (33747/100000), (41541/100000), (37721/100000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_c1a_40 : okI P6 I_c1a_40 = true := by decide +kernel
theorem w0_c1a_40 : (iP1 P6 I_c1a_40 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_40 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1a_40 T_c1a) = true := by decide +kernel
theorem w1_c1a_40 : (iP2 P6 I_c1a_40 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_40 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1a_40 T_c1a) = true := by decide +kernel
theorem w2_c1a_40 : (iP3 P6 I_c1a_40 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_40 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P6 I_c1a_40 T_c1a) = true := by decide +kernel
theorem w3_c1a_40 : (iP4 P6 I_c1a_40 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_40 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) .leaf) (iP4 P6 I_c1a_40 T_c1a) = true := by decide +kernel
theorem bx_c1a_40 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_40.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_40.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_40 w0_c1a_40 w1_c1a_40 w2_c1a_40 w3_c1a_40 k0_c1a_40 k1_c1a_40 k2_c1a_40 k3_c1a_40 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_41 : Iv := ⟨(3/16), (13/64), (1633/5000), (19063/50000), (4429/12500), (83699/50000), (79697/50000), (32663/20000), (25/128)⟩
theorem ok_c1a_41 : okI P3 I_c1a_41 = true := by decide +kernel
theorem w0_c1a_41 : (iP1 P3 I_c1a_41 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_41 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1a_41 T_c1a) = true := by decide +kernel
theorem w1_c1a_41 : (iP2 P3 I_c1a_41 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_41 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1a_41 T_c1a) = true := by decide +kernel
theorem w2_c1a_41 : (iP3 P3 I_c1a_41 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_41 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP3 P3 I_c1a_41 T_c1a) = true := by decide +kernel
theorem w3_c1a_41 : (iP4 P3 I_c1a_41 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_41 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P3 I_c1a_41 T_c1a) = true := by decide +kernel
theorem bx_c1a_41 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_41.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_41.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_41 w0_c1a_41 w1_c1a_41 w2_c1a_41 w3_c1a_41 k0_c1a_41 k1_c1a_41 k2_c1a_41 k3_c1a_41 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_42 : Iv := ⟨(3/16), (13/64), (35657/100000), (103/250), (9617/25000), (83699/50000), (79697/50000), (32663/20000), (25/128)⟩
theorem ok_c1a_42 : okI P4 I_c1a_42 = true := by decide +kernel
theorem w0_c1a_42 : (iP1 P4 I_c1a_42 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_42 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1a_42 T_c1a) = true := by decide +kernel
theorem w1_c1a_42 : (iP2 P4 I_c1a_42 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_42 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1a_42 T_c1a) = true := by decide +kernel
theorem w2_c1a_42 : (iP3 P4 I_c1a_42 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_42 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P4 I_c1a_42 T_c1a) = true := by decide +kernel
theorem w3_c1a_42 : (iP4 P4 I_c1a_42 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_42 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP4 P4 I_c1a_42 T_c1a) = true := by decide +kernel
theorem bx_c1a_42 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_42.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_42.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_42 w0_c1a_42 w1_c1a_42 w2_c1a_42 w3_c1a_42 k0_c1a_42 k1_c1a_42 k2_c1a_42 k3_c1a_42 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_43 : Iv := ⟨(13/64), (7/32), (6991/20000), (8107/20000), (7557/20000), (79697/50000), (151983/100000), (155619/100000), (27/128)⟩
theorem ok_c1a_43 : okI P3 I_c1a_43 = true := by decide +kernel
theorem w0_c1a_43 : (iP1 P3 I_c1a_43 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_43 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1a_43 T_c1a) = true := by decide +kernel
theorem w1_c1a_43 : (iP2 P3 I_c1a_43 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_43 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1a_43 T_c1a) = true := by decide +kernel
theorem w2_c1a_43 : (iP3 P3 I_c1a_43 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_43 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP3 P3 I_c1a_43 T_c1a) = true := by decide +kernel
theorem w3_c1a_43 : (iP4 P3 I_c1a_43 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_43 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P3 I_c1a_43 T_c1a) = true := by decide +kernel
theorem bx_c1a_43 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_43.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_43.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_43 w0_c1a_43 w1_c1a_43 w2_c1a_43 w3_c1a_43 k0_c1a_43 k1_c1a_43 k2_c1a_43 k3_c1a_43 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_44 : Iv := ⟨(13/64), (7/32), (19063/50000), (10941/25000), (20493/50000), (79697/50000), (151983/100000), (155619/100000), (27/128)⟩
theorem ok_c1a_44 : okI P4 I_c1a_44 = true := by decide +kernel
theorem w0_c1a_44 : (iP1 P4 I_c1a_44 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_44 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1a_44 T_c1a) = true := by decide +kernel
theorem w1_c1a_44 : (iP2 P4 I_c1a_44 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_44 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1a_44 T_c1a) = true := by decide +kernel
theorem w2_c1a_44 : (iP3 P4 I_c1a_44 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_44 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP3 P4 I_c1a_44 T_c1a) = true := by decide +kernel
theorem w3_c1a_44 : (iP4 P4 I_c1a_44 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_44 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP4 P4 I_c1a_44 T_c1a) = true := by decide +kernel
theorem bx_c1a_44 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_44.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_44.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_44 w0_c1a_44 w1_c1a_44 w2_c1a_44 w3_c1a_44 k0_c1a_44 k1_c1a_44 k2_c1a_44 k3_c1a_44 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_45 : Iv := ⟨(7/32), (15/64), (37199/100000), (5361/12500), (8017/20000), (151983/100000), (36271/25000), (148473/100000), (29/128)⟩
theorem ok_c1a_45 : okI P3 I_c1a_45 = true := by decide +kernel
theorem w0_c1a_45 : (iP1 P3 I_c1a_45 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_45 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1a_45 T_c1a) = true := by decide +kernel
theorem w1_c1a_45 : (iP2 P3 I_c1a_45 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_45 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1a_45 T_c1a) = true := by decide +kernel
theorem w2_c1a_45 : (iP3 P3 I_c1a_45 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_45 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_c1a_45 T_c1a) = true := by decide +kernel
theorem w3_c1a_45 : (iP4 P3 I_c1a_45 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_45 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_c1a_45 T_c1a) = true := by decide +kernel
theorem bx_c1a_45 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_45.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_45.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_45 w0_c1a_45 w1_c1a_45 w2_c1a_45 w3_c1a_45 k0_c1a_45 k1_c1a_45 k2_c1a_45 k3_c1a_45 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_46 : Iv := ⟨(15/64), (1/4), (39393/100000), (22593/50000), (42333/100000), (36271/25000), (13863/10000), (35451/25000), (31/128)⟩
theorem ok_c1a_46 : okI P3 I_c1a_46 = true := by decide +kernel
theorem w0_c1a_46 : (iP1 P3 I_c1a_46 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_46 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1a_46 T_c1a) = true := by decide +kernel
theorem w1_c1a_46 : (iP2 P3 I_c1a_46 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_46 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1a_46 T_c1a) = true := by decide +kernel
theorem w2_c1a_46 : (iP3 P3 I_c1a_46 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_46 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P3 I_c1a_46 T_c1a) = true := by decide +kernel
theorem w3_c1a_46 : (iP4 P3 I_c1a_46 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_46 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P3 I_c1a_46 T_c1a) = true := by decide +kernel
theorem bx_c1a_46 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_46.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_46.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_46 w0_c1a_46 w1_c1a_46 w2_c1a_46 w3_c1a_46 k0_c1a_46 k1_c1a_46 k2_c1a_46 k3_c1a_46 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_47 : Iv := ⟨(7/32), (15/64), (8107/20000), (9253/20000), (21721/50000), (151983/100000), (36271/25000), (148473/100000), (29/128)⟩
theorem ok_c1a_47 : okI P4 I_c1a_47 = true := by decide +kernel
theorem w0_c1a_47 : (iP1 P4 I_c1a_47 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_47 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1a_47 T_c1a) = true := by decide +kernel
theorem w1_c1a_47 : (iP2 P4 I_c1a_47 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_47 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1a_47 T_c1a) = true := by decide +kernel
theorem w2_c1a_47 : (iP3 P4 I_c1a_47 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_47 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) .leaf) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP3 P4 I_c1a_47 T_c1a) = true := by decide +kernel
theorem w3_c1a_47 : (iP4 P4 I_c1a_47 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_47 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP4 P4 I_c1a_47 T_c1a) = true := by decide +kernel
theorem bx_c1a_47 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_47.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_47.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_47 w0_c1a_47 w1_c1a_47 w2_c1a_47 w3_c1a_47 k0_c1a_47 k1_c1a_47 k2_c1a_47 k3_c1a_47 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_48 : Iv := ⟨(15/64), (1/4), (5361/12500), (1522/3125), (573/1250), (36271/25000), (13863/10000), (35451/25000), (31/128)⟩
theorem ok_c1a_48 : okI P4 I_c1a_48 = true := by decide +kernel
theorem w0_c1a_48 : (iP1 P4 I_c1a_48 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_48 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1a_48 T_c1a) = true := by decide +kernel
theorem w1_c1a_48 : (iP2 P4 I_c1a_48 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_48 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1a_48 T_c1a) = true := by decide +kernel
theorem w2_c1a_48 : (iP3 P4 I_c1a_48 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_48 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P4 I_c1a_48 T_c1a) = true := by decide +kernel
theorem w3_c1a_48 : (iP4 P4 I_c1a_48 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_48 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP4 P4 I_c1a_48 T_c1a) = true := by decide +kernel
theorem bx_c1a_48 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_48.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_48.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_48 w0_c1a_48 w1_c1a_48 w2_c1a_48 w3_c1a_48 k0_c1a_48 k1_c1a_48 k2_c1a_48 k3_c1a_48 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_49 : Iv := ⟨(1/4), (17/64), (1353/4000), (4963/12500), (36809/100000), (13863/10000), (16571/12500), (4236/3125), (33/128)⟩
theorem ok_c1a_49 : okI P5 I_c1a_49 = true := by decide +kernel
theorem w0_c1a_49 : (iP1 P5 I_c1a_49 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_49 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1a_49 T_c1a) = true := by decide +kernel
theorem w1_c1a_49 : (iP2 P5 I_c1a_49 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_49 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1a_49 T_c1a) = true := by decide +kernel
theorem w2_c1a_49 : (iP3 P5 I_c1a_49 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_49 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P5 I_c1a_49 T_c1a) = true := by decide +kernel
theorem w3_c1a_49 : (iP4 P5 I_c1a_49 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_49 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P5 I_c1a_49 T_c1a) = true := by decide +kernel
theorem bx_c1a_49 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_49.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_49.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_49 w0_c1a_49 w1_c1a_49 w2_c1a_49 w3_c1a_49 k0_c1a_49 k1_c1a_49 k2_c1a_49 k3_c1a_49 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_50 : Iv := ⟨(17/64), (9/32), (35603/100000), (41613/100000), (19327/50000), (16571/12500), (31713/25000), (32417/25000), (35/128)⟩
theorem ok_c1a_50 : okI P5 I_c1a_50 = true := by decide +kernel
theorem w0_c1a_50 : (iP1 P5 I_c1a_50 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_50 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1a_50 T_c1a) = true := by decide +kernel
theorem w1_c1a_50 : (iP2 P5 I_c1a_50 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_50 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1a_50 T_c1a) = true := by decide +kernel
theorem w2_c1a_50 : (iP3 P5 I_c1a_50 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_50 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P5 I_c1a_50 T_c1a) = true := by decide +kernel
theorem w3_c1a_50 : (iP4 P5 I_c1a_50 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_50 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P5 I_c1a_50 T_c1a) = true := by decide +kernel
theorem bx_c1a_50 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_50.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_50.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_50 w0_c1a_50 w1_c1a_50 w2_c1a_50 w3_c1a_50 k0_c1a_50 k1_c1a_50 k2_c1a_50 k3_c1a_50 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_51 : Iv := ⟨(1/4), (17/64), (37757/100000), (43643/100000), (8149/20000), (13863/10000), (16571/12500), (4236/3125), (33/128)⟩
theorem ok_c1a_51 : okI P6 I_c1a_51 = true := by decide +kernel
theorem w0_c1a_51 : (iP1 P6 I_c1a_51 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_51 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1a_51 T_c1a) = true := by decide +kernel
theorem w1_c1a_51 : (iP2 P6 I_c1a_51 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_51 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1a_51 T_c1a) = true := by decide +kernel
theorem w2_c1a_51 : (iP3 P6 I_c1a_51 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_51 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P6 I_c1a_51 T_c1a) = true := by decide +kernel
theorem w3_c1a_51 : (iP4 P6 I_c1a_51 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_51 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P6 I_c1a_51 T_c1a) = true := by decide +kernel
theorem bx_c1a_51 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_51.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_51.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_51 w0_c1a_51 w1_c1a_51 w2_c1a_51 w3_c1a_51 k0_c1a_51 k1_c1a_51 k2_c1a_51 k3_c1a_51 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_52 : Iv := ⟨(17/64), (9/32), (4963/12500), (22851/50000), (42749/100000), (16571/12500), (31713/25000), (32417/25000), (35/128)⟩
theorem ok_c1a_52 : okI P6 I_c1a_52 = true := by decide +kernel
theorem w0_c1a_52 : (iP1 P6 I_c1a_52 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_52 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1a_52 T_c1a) = true := by decide +kernel
theorem w1_c1a_52 : (iP2 P6 I_c1a_52 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_52 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1a_52 T_c1a) = true := by decide +kernel
theorem w2_c1a_52 : (iP3 P6 I_c1a_52 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_52 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P6 I_c1a_52 T_c1a) = true := by decide +kernel
theorem w3_c1a_52 : (iP4 P6 I_c1a_52 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_52 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P6 I_c1a_52 T_c1a) = true := by decide +kernel
theorem bx_c1a_52 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_52.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_52.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_52 w0_c1a_52 w1_c1a_52 w2_c1a_52 w3_c1a_52 k0_c1a_52 k1_c1a_52 k2_c1a_52 k3_c1a_52 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_53 : Iv := ⟨(9/32), (19/64), (37349/100000), (43487/100000), (20233/50000), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_c1a_53 : okI P5 I_c1a_53 = true := by decide +kernel
theorem w0_c1a_53 : (iP1 P5 I_c1a_53 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_53 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1a_53 T_c1a) = true := by decide +kernel
theorem w1_c1a_53 : (iP2 P5 I_c1a_53 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_53 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1a_53 T_c1a) = true := by decide +kernel
theorem w2_c1a_53 : (iP3 P5 I_c1a_53 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_53 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P5 I_c1a_53 T_c1a) = true := by decide +kernel
theorem w3_c1a_53 : (iP4 P5 I_c1a_53 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_53 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P5 I_c1a_53 T_c1a) = true := by decide +kernel
theorem bx_c1a_53 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_53.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_53.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_53 w0_c1a_53 w1_c1a_53 w2_c1a_53 w3_c1a_53 k0_c1a_53 k1_c1a_53 k2_c1a_53 k3_c1a_53 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_54 : Iv := ⟨(19/64), (5/16), (19533/50000), (22663/50000), (21123/50000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_c1a_54 : okI P5 I_c1a_54 = true := by decide +kernel
theorem w0_c1a_54 : (iP1 P5 I_c1a_54 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_54 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1a_54 T_c1a) = true := by decide +kernel
theorem w1_c1a_54 : (iP2 P5 I_c1a_54 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_54 : check .leaf (iP2 P5 I_c1a_54 T_c1a) = true := by decide +kernel
theorem w2_c1a_54 : (iP3 P5 I_c1a_54 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_54 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P5 I_c1a_54 T_c1a) = true := by decide +kernel
theorem w3_c1a_54 : (iP4 P5 I_c1a_54 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_54 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P5 I_c1a_54 T_c1a) = true := by decide +kernel
theorem bx_c1a_54 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_54.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_54.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_54 w0_c1a_54 w1_c1a_54 w2_c1a_54 w3_c1a_54 k0_c1a_54 k1_c1a_54 k2_c1a_54 k3_c1a_54 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
