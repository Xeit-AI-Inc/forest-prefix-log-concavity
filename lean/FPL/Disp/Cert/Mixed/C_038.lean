import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 038

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b34_39 : Iv := ⟨(43/256), (11/64), (423/1250), (7173/20000), (34859/100000), (89199/50000), (176099/100000), (177241/100000), (87/512)⟩
theorem ok_b34_39 : okI P14 I_b34_39 = true := by decide +kernel
theorem w0_b34_39 : (iP1 P14 I_b34_39 T_b34).wf = true := by decide +kernel
theorem k0_b34_39 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_39 T_b34) = true := by decide +kernel
theorem w1_b34_39 : (iP2 P14 I_b34_39 T_b34).wf = true := by decide +kernel
theorem k1_b34_39 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_39 T_b34) = true := by decide +kernel
theorem w2_b34_39 : (iP3 P14 I_b34_39 T_b34).wf = true := by decide +kernel
theorem k2_b34_39 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P14 I_b34_39 T_b34) = true := by decide +kernel
theorem w3_b34_39 : (iP4 P14 I_b34_39 T_b34).wf = true := by decide +kernel
theorem k3_b34_39 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P14 I_b34_39 T_b34) = true := by decide +kernel
theorem bx_b34_39 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_39.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_39.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_39 w0_b34_39 w1_b34_39 w2_b34_39 w3_b34_39 k0_b34_39 k1_b34_39 k2_b34_39 k3_b34_39 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_40 : Iv := ⟨(11/64), (3/16), (3031/10000), (35657/100000), (33021/100000), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_b34_40 : okI P3 I_b34_40 = true := by decide +kernel
theorem w0_b34_40 : (iP1 P3 I_b34_40 T_b34).wf = true := by decide +kernel
theorem k0_b34_40 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_40 T_b34) = true := by decide +kernel
theorem w1_b34_40 : (iP2 P3 I_b34_40 T_b34).wf = true := by decide +kernel
theorem k1_b34_40 : check (.cut 2 .leaf .leaf) (iP2 P3 I_b34_40 T_b34) = true := by decide +kernel
theorem w2_b34_40 : (iP3 P3 I_b34_40 T_b34).wf = true := by decide +kernel
theorem k2_b34_40 : check (.cut 2 .leaf .leaf) (iP3 P3 I_b34_40 T_b34) = true := by decide +kernel
theorem w3_b34_40 : (iP4 P3 I_b34_40 T_b34).wf = true := by decide +kernel
theorem k3_b34_40 : check (.cut 2 .leaf .leaf) (iP4 P3 I_b34_40 T_b34) = true := by decide +kernel
theorem bx_b34_40 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_40.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_40.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_40 w0_b34_40 w1_b34_40 w2_b34_40 w3_b34_40 k0_b34_40 k1_b34_40 k2_b34_40 k3_b34_40 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_41 : Iv := ⟨(11/64), (23/128), (16563/50000), (35823/100000), (6897/20000), (176099/100000), (85827/50000), (173851/100000), (45/256)⟩
theorem ok_b34_41 : okI P13 I_b34_41 = true := by decide +kernel
theorem w0_b34_41 : (iP1 P13 I_b34_41 T_b34).wf = true := by decide +kernel
theorem k0_b34_41 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_b34_41 T_b34) = true := by decide +kernel
theorem w1_b34_41 : (iP2 P13 I_b34_41 T_b34).wf = true := by decide +kernel
theorem k1_b34_41 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P13 I_b34_41 T_b34) = true := by decide +kernel
theorem w2_b34_41 : (iP3 P13 I_b34_41 T_b34).wf = true := by decide +kernel
theorem k2_b34_41 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b34_41 T_b34) = true := by decide +kernel
theorem w3_b34_41 : (iP4 P13 I_b34_41 T_b34).wf = true := by decide +kernel
theorem k3_b34_41 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b34_41 T_b34) = true := by decide +kernel
theorem bx_b34_41 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_41.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_41.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_41 w0_b34_41 w1_b34_41 w2_b34_41 w3_b34_41 k0_b34_41 k1_b34_41 k2_b34_41 k3_b34_41 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_42 : Iv := ⟨(11/64), (23/128), (6901/20000), (18613/50000), (8969/25000), (176099/100000), (85827/50000), (173851/100000), (45/256)⟩
theorem ok_b34_42 : okI P14 I_b34_42 = true := by decide +kernel
theorem w0_b34_42 : (iP1 P14 I_b34_42 T_b34).wf = true := by decide +kernel
theorem k0_b34_42 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_42 T_b34) = true := by decide +kernel
theorem w1_b34_42 : (iP2 P14 I_b34_42 T_b34).wf = true := by decide +kernel
theorem k1_b34_42 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_42 T_b34) = true := by decide +kernel
theorem w2_b34_42 : (iP3 P14 I_b34_42 T_b34).wf = true := by decide +kernel
theorem k2_b34_42 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P14 I_b34_42 T_b34) = true := by decide +kernel
theorem w3_b34_42 : (iP4 P14 I_b34_42 T_b34).wf = true := by decide +kernel
theorem k3_b34_42 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 1 .leaf .leaf) .leaf)))) .leaf) .leaf) (iP4 P14 I_b34_42 T_b34) = true := by decide +kernel
theorem bx_b34_42 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_42.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_42.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_42 w0_b34_42 w1_b34_42 w2_b34_42 w3_b34_42 k0_b34_42 k1_b34_42 k2_b34_42 k3_b34_42 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_43 : Iv := ⟨(23/128), (3/16), (43/125), (37123/100000), (8943/25000), (85827/50000), (83699/50000), (84751/50000), (47/256)⟩
theorem ok_b34_43 : okI P13 I_b34_43 = true := by decide +kernel
theorem w0_b34_43 : (iP1 P13 I_b34_43 T_b34).wf = true := by decide +kernel
theorem k0_b34_43 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_b34_43 T_b34) = true := by decide +kernel
theorem w1_b34_43 : (iP2 P13 I_b34_43 T_b34).wf = true := by decide +kernel
theorem k1_b34_43 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P13 I_b34_43 T_b34) = true := by decide +kernel
theorem w2_b34_43 : (iP3 P13 I_b34_43 T_b34).wf = true := by decide +kernel
theorem k2_b34_43 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b34_43 T_b34) = true := by decide +kernel
theorem w3_b34_43 : (iP4 P13 I_b34_43 T_b34).wf = true := by decide +kernel
theorem k3_b34_43 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b34_43 T_b34) = true := by decide +kernel
theorem bx_b34_43 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_43.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_43.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_43 w0_b34_43 w1_b34_43 w2_b34_43 w3_b34_43 k0_b34_43 k1_b34_43 k2_b34_43 k3_b34_43 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_44 : Iv := ⟨(23/128), (47/256), (35823/100000), (37899/100000), (9217/25000), (85827/50000), (5297/3125), (42643/25000), (93/512)⟩
theorem ok_b34_44 : okI P14 I_b34_44 = true := by decide +kernel
theorem w0_b34_44 : (iP1 P14 I_b34_44 T_b34).wf = true := by decide +kernel
theorem k0_b34_44 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_44 T_b34) = true := by decide +kernel
theorem w1_b34_44 : (iP2 P14 I_b34_44 T_b34).wf = true := by decide +kernel
theorem k1_b34_44 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_44 T_b34) = true := by decide +kernel
theorem w2_b34_44 : (iP3 P14 I_b34_44 T_b34).wf = true := by decide +kernel
theorem k2_b34_44 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P14 I_b34_44 T_b34) = true := by decide +kernel
theorem w3_b34_44 : (iP4 P14 I_b34_44 T_b34).wf = true := by decide +kernel
theorem k3_b34_44 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P14 I_b34_44 T_b34) = true := by decide +kernel
theorem bx_b34_44 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_44.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_44.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_44 w0_b34_44 w1_b34_44 w2_b34_44 w3_b34_44 k0_b34_44 k1_b34_44 k2_b34_44 k3_b34_44 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_45 : Iv := ⟨(47/256), (3/16), (1459/4000), (4821/12500), (4691/12500), (5297/3125), (83699/50000), (42111/25000), (95/512)⟩
theorem ok_b34_45 : okI P14 I_b34_45 = true := by decide +kernel
theorem w0_b34_45 : (iP1 P14 I_b34_45 T_b34).wf = true := by decide +kernel
theorem k0_b34_45 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_45 T_b34) = true := by decide +kernel
theorem w1_b34_45 : (iP2 P14 I_b34_45 T_b34).wf = true := by decide +kernel
theorem k1_b34_45 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_45 T_b34) = true := by decide +kernel
theorem w2_b34_45 : (iP3 P14 I_b34_45 T_b34).wf = true := by decide +kernel
theorem k2_b34_45 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P14 I_b34_45 T_b34) = true := by decide +kernel
theorem w3_b34_45 : (iP4 P14 I_b34_45 T_b34).wf = true := by decide +kernel
theorem k3_b34_45 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P14 I_b34_45 T_b34) = true := by decide +kernel
theorem bx_b34_45 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_45.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_45.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_45 w0_b34_45 w1_b34_45 w2_b34_45 w3_b34_45 k0_b34_45 k1_b34_45 k2_b34_45 k3_b34_45 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_46 : Iv := ⟨(3/16), (7/32), (1319/5000), (37199/100000), (31937/100000), (83699/50000), (151983/100000), (159393/100000), (13/64)⟩
theorem ok_b34_46 : okI P1 I_b34_46 = true := by decide +kernel
theorem w0_b34_46 : (iP1 P1 I_b34_46 T_b34).wf = true := by decide +kernel
theorem k0_b34_46 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b34_46 T_b34) = true := by decide +kernel
theorem w1_b34_46 : (iP2 P1 I_b34_46 T_b34).wf = true := by decide +kernel
theorem k1_b34_46 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b34_46 T_b34) = true := by decide +kernel
theorem w2_b34_46 : (iP3 P1 I_b34_46 T_b34).wf = true := by decide +kernel
theorem k2_b34_46 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b34_46 T_b34) = true := by decide +kernel
theorem w3_b34_46 : (iP4 P1 I_b34_46 T_b34).wf = true := by decide +kernel
theorem k3_b34_46 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P1 I_b34_46 T_b34) = true := by decide +kernel
theorem bx_b34_46 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_46.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_46.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_46 w0_b34_46 w1_b34_46 w2_b34_46 w3_b34_46 k0_b34_46 k1_b34_46 k2_b34_46 k3_b34_46 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_47 : Iv := ⟨(7/32), (1/4), (7543/25000), (37757/100000), (17019/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_b34_47 : okI P5 I_b34_47 = true := by decide +kernel
theorem w0_b34_47 : (iP1 P5 I_b34_47 T_b34).wf = true := by decide +kernel
theorem k0_b34_47 : check (.cut 2 .leaf .leaf) (iP1 P5 I_b34_47 T_b34) = true := by decide +kernel
theorem w1_b34_47 : (iP2 P5 I_b34_47 T_b34).wf = true := by decide +kernel
theorem k1_b34_47 : check (.cut 2 .leaf .leaf) (iP2 P5 I_b34_47 T_b34) = true := by decide +kernel
theorem w2_b34_47 : (iP3 P5 I_b34_47 T_b34).wf = true := by decide +kernel
theorem k2_b34_47 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_b34_47 T_b34) = true := by decide +kernel
theorem w3_b34_47 : (iP4 P5 I_b34_47 T_b34).wf = true := by decide +kernel
theorem k3_b34_47 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P5 I_b34_47 T_b34) = true := by decide +kernel
theorem bx_b34_47 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_47.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_47.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_47 w0_b34_47 w1_b34_47 w2_b34_47 w3_b34_47 k0_b34_47 k1_b34_47 k2_b34_47 k3_b34_47 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_48 : Iv := ⟨(7/32), (1/4), (33747/100000), (41541/100000), (37721/100000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_b34_48 : okI P6 I_b34_48 = true := by decide +kernel
theorem w0_b34_48 : (iP1 P6 I_b34_48 T_b34).wf = true := by decide +kernel
theorem k0_b34_48 : check (.cut 2 .leaf .leaf) (iP1 P6 I_b34_48 T_b34) = true := by decide +kernel
theorem w1_b34_48 : (iP2 P6 I_b34_48 T_b34).wf = true := by decide +kernel
theorem k1_b34_48 : check (.cut 2 .leaf .leaf) (iP2 P6 I_b34_48 T_b34) = true := by decide +kernel
theorem w2_b34_48 : (iP3 P6 I_b34_48 T_b34).wf = true := by decide +kernel
theorem k2_b34_48 : check (.cut 2 .leaf .leaf) (iP3 P6 I_b34_48 T_b34) = true := by decide +kernel
theorem w3_b34_48 : (iP4 P6 I_b34_48 T_b34).wf = true := by decide +kernel
theorem k3_b34_48 : check (.cut 2 .leaf .leaf) (iP4 P6 I_b34_48 T_b34) = true := by decide +kernel
theorem bx_b34_48 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_48.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_48.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_48 w0_b34_48 w1_b34_48 w2_b34_48 w3_b34_48 k0_b34_48 k1_b34_48 k2_b34_48 k3_b34_48 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_49 : Iv := ⟨(3/16), (13/64), (1633/5000), (19063/50000), (4429/12500), (83699/50000), (79697/50000), (32663/20000), (25/128)⟩
theorem ok_b34_49 : okI P3 I_b34_49 = true := by decide +kernel
theorem w0_b34_49 : (iP1 P3 I_b34_49 T_b34).wf = true := by decide +kernel
theorem k0_b34_49 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_49 T_b34) = true := by decide +kernel
theorem w1_b34_49 : (iP2 P3 I_b34_49 T_b34).wf = true := by decide +kernel
theorem k1_b34_49 : check (.cut 2 .leaf .leaf) (iP2 P3 I_b34_49 T_b34) = true := by decide +kernel
theorem w2_b34_49 : (iP3 P3 I_b34_49 T_b34).wf = true := by decide +kernel
theorem k2_b34_49 : check (.cut 2 .leaf .leaf) (iP3 P3 I_b34_49 T_b34) = true := by decide +kernel
theorem w3_b34_49 : (iP4 P3 I_b34_49 T_b34).wf = true := by decide +kernel
theorem k3_b34_49 : check (.cut 2 .leaf .leaf) (iP4 P3 I_b34_49 T_b34) = true := by decide +kernel
theorem bx_b34_49 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_49.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_49.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_49 w0_b34_49 w1_b34_49 w2_b34_49 w3_b34_49 k0_b34_49 k1_b34_49 k2_b34_49 k3_b34_49 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_50 : Iv := ⟨(3/16), (25/128), (35657/100000), (38407/100000), (37043/100000), (83699/50000), (40829/25000), (33067/20000), (49/256)⟩
theorem ok_b34_50 : okI P13 I_b34_50 = true := by decide +kernel
theorem w0_b34_50 : (iP1 P13 I_b34_50 T_b34).wf = true := by decide +kernel
theorem k0_b34_50 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_b34_50 T_b34) = true := by decide +kernel
theorem w1_b34_50 : (iP2 P13 I_b34_50 T_b34).wf = true := by decide +kernel
theorem k1_b34_50 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P13 I_b34_50 T_b34) = true := by decide +kernel
theorem w2_b34_50 : (iP3 P13 I_b34_50 T_b34).wf = true := by decide +kernel
theorem k2_b34_50 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b34_50 T_b34) = true := by decide +kernel
theorem w3_b34_50 : (iP4 P13 I_b34_50 T_b34).wf = true := by decide +kernel
theorem k3_b34_50 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b34_50 T_b34) = true := by decide +kernel
theorem bx_b34_50 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_50.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_50.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_50 w0_b34_50 w1_b34_50 w2_b34_50 w3_b34_50 k0_b34_50 k1_b34_50 k2_b34_50 k3_b34_50 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_51 : Iv := ⟨(3/16), (49/256), (37123/100000), (39233/100000), (7637/20000), (83699/50000), (20667/12500), (166361/100000), (97/512)⟩
theorem ok_b34_51 : okI P14 I_b34_51 = true := by decide +kernel
theorem w0_b34_51 : (iP1 P14 I_b34_51 T_b34).wf = true := by decide +kernel
theorem k0_b34_51 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_51 T_b34) = true := by decide +kernel
theorem w1_b34_51 : (iP2 P14 I_b34_51 T_b34).wf = true := by decide +kernel
theorem k1_b34_51 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_51 T_b34) = true := by decide +kernel
theorem w2_b34_51 : (iP3 P14 I_b34_51 T_b34).wf = true := by decide +kernel
theorem k2_b34_51 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P14 I_b34_51 T_b34) = true := by decide +kernel
theorem w3_b34_51 : (iP4 P14 I_b34_51 T_b34).wf = true := by decide +kernel
theorem k3_b34_51 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P14 I_b34_51 T_b34) = true := by decide +kernel
theorem bx_b34_51 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_51.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_51.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_51 w0_b34_51 w1_b34_51 w2_b34_51 w3_b34_51 k0_b34_51 k1_b34_51 k2_b34_51 k3_b34_51 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_52 : Iv := ⟨(49/256), (25/128), (37767/100000), (39893/100000), (38837/100000), (20667/12500), (40829/25000), (1027/625), (99/512)⟩
theorem ok_b34_52 : okI P14 I_b34_52 = true := by decide +kernel
theorem w0_b34_52 : (iP1 P14 I_b34_52 T_b34).wf = true := by decide +kernel
theorem k0_b34_52 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_52 T_b34) = true := by decide +kernel
theorem w1_b34_52 : (iP2 P14 I_b34_52 T_b34).wf = true := by decide +kernel
theorem k1_b34_52 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_52 T_b34) = true := by decide +kernel
theorem w2_b34_52 : (iP3 P14 I_b34_52 T_b34).wf = true := by decide +kernel
theorem k2_b34_52 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P14 I_b34_52 T_b34) = true := by decide +kernel
theorem w3_b34_52 : (iP4 P14 I_b34_52 T_b34).wf = true := by decide +kernel
theorem k3_b34_52 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P14 I_b34_52 T_b34) = true := by decide +kernel
theorem bx_b34_52 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_52.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_52.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_52 w0_b34_52 w1_b34_52 w2_b34_52 w3_b34_52 k0_b34_52 k1_b34_52 k2_b34_52 k3_b34_52 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_53 : Iv := ⟨(25/128), (13/64), (36899/100000), (1587/4000), (19149/50000), (40829/25000), (79697/50000), (80667/50000), (51/256)⟩
theorem ok_b34_53 : okI P13 I_b34_53 = true := by decide +kernel
theorem w0_b34_53 : (iP1 P13 I_b34_53 T_b34).wf = true := by decide +kernel
theorem k0_b34_53 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_b34_53 T_b34) = true := by decide +kernel
theorem w1_b34_53 : (iP2 P13 I_b34_53 T_b34).wf = true := by decide +kernel
theorem k1_b34_53 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P13 I_b34_53 T_b34) = true := by decide +kernel
theorem w2_b34_53 : (iP3 P13 I_b34_53 T_b34).wf = true := by decide +kernel
theorem k2_b34_53 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b34_53 T_b34) = true := by decide +kernel
theorem w3_b34_53 : (iP4 P13 I_b34_53 T_b34).wf = true := by decide +kernel
theorem k3_b34_53 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b34_53 T_b34) = true := by decide +kernel
theorem bx_b34_53 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_53.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_53.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_53 w0_b34_53 w1_b34_53 w2_b34_53 w3_b34_53 k0_b34_53 k1_b34_53 k2_b34_53 k3_b34_53 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_54 : Iv := ⟨(25/128), (51/256), (38407/100000), (10137/25000), (7897/20000), (40829/25000), (20167/12500), (2029/1250), (101/512)⟩
theorem ok_b34_54 : okI P14 I_b34_54 = true := by decide +kernel
theorem w0_b34_54 : (iP1 P14 I_b34_54 T_b34).wf = true := by decide +kernel
theorem k0_b34_54 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_54 T_b34) = true := by decide +kernel
theorem w1_b34_54 : (iP2 P14 I_b34_54 T_b34).wf = true := by decide +kernel
theorem k1_b34_54 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_54 T_b34) = true := by decide +kernel
theorem w2_b34_54 : (iP3 P14 I_b34_54 T_b34).wf = true := by decide +kernel
theorem k2_b34_54 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P14 I_b34_54 T_b34) = true := by decide +kernel
theorem w3_b34_54 : (iP4 P14 I_b34_54 T_b34).wf = true := by decide +kernel
theorem k3_b34_54 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P14 I_b34_54 T_b34) = true := by decide +kernel
theorem bx_b34_54 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_54.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_54.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_54 w0_b34_54 w1_b34_54 w2_b34_54 w3_b34_54 k0_b34_54 k1_b34_54 k2_b34_54 k3_b34_54 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_55 : Iv := ⟨(51/256), (13/64), (39043/100000), (103/250), (40129/100000), (20167/12500), (79697/50000), (160359/100000), (103/512)⟩
theorem ok_b34_55 : okI P14 I_b34_55 = true := by decide +kernel
theorem w0_b34_55 : (iP1 P14 I_b34_55 T_b34).wf = true := by decide +kernel
theorem k0_b34_55 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_55 T_b34) = true := by decide +kernel
theorem w1_b34_55 : (iP2 P14 I_b34_55 T_b34).wf = true := by decide +kernel
theorem k1_b34_55 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_55 T_b34) = true := by decide +kernel
theorem w2_b34_55 : (iP3 P14 I_b34_55 T_b34).wf = true := by decide +kernel
theorem k2_b34_55 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP3 P14 I_b34_55 T_b34) = true := by decide +kernel
theorem w3_b34_55 : (iP4 P14 I_b34_55 T_b34).wf = true := by decide +kernel
theorem k3_b34_55 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P14 I_b34_55 T_b34) = true := by decide +kernel
theorem bx_b34_55 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_55.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_55.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_55 w0_b34_55 w1_b34_55 w2_b34_55 w3_b34_55 k0_b34_55 k1_b34_55 k2_b34_55 k3_b34_55 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_56 : Iv := ⟨(13/64), (7/32), (6991/20000), (8107/20000), (7557/20000), (79697/50000), (151983/100000), (155619/100000), (27/128)⟩
theorem ok_b34_56 : okI P3 I_b34_56 = true := by decide +kernel
theorem w0_b34_56 : (iP1 P3 I_b34_56 T_b34).wf = true := by decide +kernel
theorem k0_b34_56 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_56 T_b34) = true := by decide +kernel
theorem w1_b34_56 : (iP2 P3 I_b34_56 T_b34).wf = true := by decide +kernel
theorem k1_b34_56 : check (.cut 2 .leaf .leaf) (iP2 P3 I_b34_56 T_b34) = true := by decide +kernel
theorem w2_b34_56 : (iP3 P3 I_b34_56 T_b34).wf = true := by decide +kernel
theorem k2_b34_56 : check (.cut 2 .leaf .leaf) (iP3 P3 I_b34_56 T_b34) = true := by decide +kernel
theorem w3_b34_56 : (iP4 P3 I_b34_56 T_b34).wf = true := by decide +kernel
theorem k3_b34_56 : check (.cut 2 .leaf .leaf) (iP4 P3 I_b34_56 T_b34) = true := by decide +kernel
theorem bx_b34_56 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_56.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_56.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_56 w0_b34_56 w1_b34_56 w2_b34_56 w3_b34_56 k0_b34_56 k1_b34_56 k2_b34_56 k3_b34_56 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_57 : Iv := ⟨(13/64), (27/128), (19063/50000), (40927/100000), (19769/50000), (79697/50000), (7781/5000), (9843/6250), (53/256)⟩
theorem ok_b34_57 : okI P13 I_b34_57 = true := by decide +kernel
theorem w0_b34_57 : (iP1 P13 I_b34_57 T_b34).wf = true := by decide +kernel
theorem k0_b34_57 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_b34_57 T_b34) = true := by decide +kernel
theorem w1_b34_57 : (iP2 P13 I_b34_57 T_b34).wf = true := by decide +kernel
theorem k1_b34_57 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P13 I_b34_57 T_b34) = true := by decide +kernel
theorem w2_b34_57 : (iP3 P13 I_b34_57 T_b34).wf = true := by decide +kernel
theorem k2_b34_57 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b34_57 T_b34) = true := by decide +kernel
theorem w3_b34_57 : (iP4 P13 I_b34_57 T_b34).wf = true := by decide +kernel
theorem k3_b34_57 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b34_57 T_b34) = true := by decide +kernel
theorem bx_b34_57 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_57.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_57.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_57 w0_b34_57 w1_b34_57 w2_b34_57 w3_b34_57 k0_b34_57 k1_b34_57 k2_b34_57 k3_b34_57 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
