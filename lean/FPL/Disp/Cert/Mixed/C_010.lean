import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 010

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1b_32 : Iv := ⟨(15/64), (1/4), (39393/100000), (22593/50000), (42333/100000), (36271/25000), (13863/10000), (35451/25000), (31/128)⟩
theorem ok_c1b_32 : okI P3 I_c1b_32 = true := by decide +kernel
theorem w0_c1b_32 : (iP1 P3 I_c1b_32 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1b_32 T_c1b) = true := by decide +kernel
theorem w1_c1b_32 : (iP2 P3 I_c1b_32 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_32 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1b_32 T_c1b) = true := by decide +kernel
theorem w2_c1b_32 : (iP3 P3 I_c1b_32 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_32 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P3 I_c1b_32 T_c1b) = true := by decide +kernel
theorem w3_c1b_32 : (iP4 P3 I_c1b_32 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_32 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 0 .leaf .leaf)) .leaf))) (iP4 P3 I_c1b_32 T_c1b) = true := by decide +kernel
theorem bx_c1b_32 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_32.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_32.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_32 w0_c1b_32 w1_c1b_32 w2_c1b_32 w3_c1b_32 k0_c1b_32 k1_c1b_32 k2_c1b_32 k3_c1b_32 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_33 : Iv := ⟨(7/32), (15/64), (8107/20000), (9253/20000), (21721/50000), (151983/100000), (36271/25000), (148473/100000), (29/128)⟩
theorem ok_c1b_33 : okI P4 I_c1b_33 = true := by decide +kernel
theorem w0_c1b_33 : (iP1 P4 I_c1b_33 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_33 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1b_33 T_c1b) = true := by decide +kernel
theorem w1_c1b_33 : (iP2 P4 I_c1b_33 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_33 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1b_33 T_c1b) = true := by decide +kernel
theorem w2_c1b_33 : (iP3 P4 I_c1b_33 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_33 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P4 I_c1b_33 T_c1b) = true := by decide +kernel
theorem w3_c1b_33 : (iP4 P4 I_c1b_33 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_33 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P4 I_c1b_33 T_c1b) = true := by decide +kernel
theorem bx_c1b_33 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_33.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_33.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_33 w0_c1b_33 w1_c1b_33 w2_c1b_33 w3_c1b_33 k0_c1b_33 k1_c1b_33 k2_c1b_33 k3_c1b_33 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_34 : Iv := ⟨(15/64), (1/4), (5361/12500), (1522/3125), (573/1250), (36271/25000), (13863/10000), (35451/25000), (31/128)⟩
theorem ok_c1b_34 : okI P4 I_c1b_34 = true := by decide +kernel
theorem w0_c1b_34 : (iP1 P4 I_c1b_34 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_34 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1b_34 T_c1b) = true := by decide +kernel
theorem w1_c1b_34 : (iP2 P4 I_c1b_34 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_34 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1b_34 T_c1b) = true := by decide +kernel
theorem w2_c1b_34 : (iP3 P4 I_c1b_34 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_34 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P4 I_c1b_34 T_c1b) = true := by decide +kernel
theorem w3_c1b_34 : (iP4 P4 I_c1b_34 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_34 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P4 I_c1b_34 T_c1b) = true := by decide +kernel
theorem bx_c1b_34 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_34.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_34.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_34 w0_c1b_34 w1_c1b_34 w2_c1b_34 w3_c1b_34 k0_c1b_34 k1_c1b_34 k2_c1b_34 k3_c1b_34 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_35 : Iv := ⟨(1/4), (9/32), (1353/4000), (41613/100000), (9449/25000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c1b_35 : okI P5 I_c1b_35 = true := by decide +kernel
theorem w0_c1b_35 : (iP1 P5 I_c1b_35 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_35 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1b_35 T_c1b) = true := by decide +kernel
theorem w1_c1b_35 : (iP2 P5 I_c1b_35 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_35 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1b_35 T_c1b) = true := by decide +kernel
theorem w2_c1b_35 : (iP3 P5 I_c1b_35 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_35 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c1b_35 T_c1b) = true := by decide +kernel
theorem w3_c1b_35 : (iP4 P5 I_c1b_35 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_35 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c1b_35 T_c1b) = true := by decide +kernel
theorem bx_c1b_35 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_35.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_35.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_35 w0_c1b_35 w1_c1b_35 w2_c1b_35 w3_c1b_35 k0_c1b_35 k1_c1b_35 k2_c1b_35 k3_c1b_35 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_36 : Iv := ⟨(1/4), (9/32), (37757/100000), (22851/50000), (4181/10000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c1b_36 : okI P6 I_c1b_36 = true := by decide +kernel
theorem w0_c1b_36 : (iP1 P6 I_c1b_36 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_36 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1b_36 T_c1b) = true := by decide +kernel
theorem w1_c1b_36 : (iP2 P6 I_c1b_36 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_36 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1b_36 T_c1b) = true := by decide +kernel
theorem w2_c1b_36 : (iP3 P6 I_c1b_36 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_36 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P6 I_c1b_36 T_c1b) = true := by decide +kernel
theorem w3_c1b_36 : (iP4 P6 I_c1b_36 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_36 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P6 I_c1b_36 T_c1b) = true := by decide +kernel
theorem bx_c1b_36 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_36.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_36.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_36 w0_c1b_36 w1_c1b_36 w2_c1b_36 w3_c1b_36 k0_c1b_36 k1_c1b_36 k2_c1b_36 k3_c1b_36 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_37 : Iv := ⟨(9/32), (5/16), (37349/100000), (22663/50000), (20709/50000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c1b_37 : okI P5 I_c1b_37 = true := by decide +kernel
theorem w0_c1b_37 : (iP1 P5 I_c1b_37 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_37 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1b_37 T_c1b) = true := by decide +kernel
theorem w1_c1b_37 : (iP2 P5 I_c1b_37 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_37 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1b_37 T_c1b) = true := by decide +kernel
theorem w2_c1b_37 : (iP3 P5 I_c1b_37 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_37 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c1b_37 T_c1b) = true := by decide +kernel
theorem w3_c1b_37 : (iP4 P5 I_c1b_37 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_37 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c1b_37 T_c1b) = true := by decide +kernel
theorem bx_c1b_37 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_37.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_37.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_37 w0_c1b_37 w1_c1b_37 w2_c1b_37 w3_c1b_37 k0_c1b_37 k1_c1b_37 k2_c1b_37 k3_c1b_37 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_38 : Iv := ⟨(9/32), (5/16), (41613/100000), (49697/100000), (22869/50000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c1b_38 : okI P6 I_c1b_38 = true := by decide +kernel
theorem w0_c1b_38 : (iP1 P6 I_c1b_38 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_38 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1b_38 T_c1b) = true := by decide +kernel
theorem w1_c1b_38 : (iP2 P6 I_c1b_38 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_38 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1b_38 T_c1b) = true := by decide +kernel
theorem w2_c1b_38 : (iP3 P6 I_c1b_38 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_38 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P6 I_c1b_38 T_c1b) = true := by decide +kernel
theorem w3_c1b_38 : (iP4 P6 I_c1b_38 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_38 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P6 I_c1b_38 T_c1b) = true := by decide +kernel
theorem bx_c1b_38 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_38.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_38.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_38 w0_c1b_38 w1_c1b_38 w2_c1b_38 w3_c1b_38 k0_c1b_38 k1_c1b_38 k2_c1b_38 k3_c1b_38 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_39 : Iv := ⟨(5/16), (3/8), (20377/50000), (52361/100000), (46727/100000), (29079/25000), (24521/25000), (106783/100000), (11/32)⟩
theorem ok_c1b_39 : okI P5 I_c1b_39 = true := by decide +kernel
theorem w0_c1b_39 : (iP1 P5 I_c1b_39 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_39 : check .leaf (iP1 P5 I_c1b_39 T_c1b) = true := by decide +kernel
theorem w1_c1b_39 : (iP2 P5 I_c1b_39 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_39 : check .leaf (iP2 P5 I_c1b_39 T_c1b) = true := by decide +kernel
theorem w2_c1b_39 : (iP3 P5 I_c1b_39 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_39 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c1b_39 T_c1b) = true := by decide +kernel
theorem w3_c1b_39 : (iP4 P5 I_c1b_39 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_39 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c1b_39 T_c1b) = true := by decide +kernel
theorem bx_c1b_39 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_39.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_39.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_39 w0_c1b_39 w1_c1b_39 w2_c1b_39 w3_c1b_39 k0_c1b_39 k1_c1b_39 k2_c1b_39 k3_c1b_39 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_40 : Iv := ⟨(5/16), (11/32), (22663/50000), (53539/100000), (24759/50000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c1b_40 : okI P6 I_c1b_40 = true := by decide +kernel
theorem w0_c1b_40 : (iP1 P6 I_c1b_40 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_40 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1b_40 T_c1b) = true := by decide +kernel
theorem w1_c1b_40 : (iP2 P6 I_c1b_40 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_40 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1b_40 T_c1b) = true := by decide +kernel
theorem w2_c1b_40 : (iP3 P6 I_c1b_40 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_40 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P6 I_c1b_40 T_c1b) = true := by decide +kernel
theorem w3_c1b_40 : (iP4 P6 I_c1b_40 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_40 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P6 I_c1b_40 T_c1b) = true := by decide +kernel
theorem bx_c1b_40 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_40.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_40.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_40 w0_c1b_40 w1_c1b_40 w2_c1b_40 w3_c1b_40 k0_c1b_40 k1_c1b_40 k2_c1b_40 k3_c1b_40 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_41 : Iv := ⟨(11/32), (3/8), (9781/20000), (28619/50000), (1329/2500), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c1b_41 : okI P6 I_c1b_41 = true := by decide +kernel
theorem w0_c1b_41 : (iP1 P6 I_c1b_41 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_41 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1b_41 T_c1b) = true := by decide +kernel
theorem w1_c1b_41 : (iP2 P6 I_c1b_41 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_41 : check .leaf (iP2 P6 I_c1b_41 T_c1b) = true := by decide +kernel
theorem w2_c1b_41 : (iP3 P6 I_c1b_41 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_41 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P6 I_c1b_41 T_c1b) = true := by decide +kernel
theorem w3_c1b_41 : (iP4 P6 I_c1b_41 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_41 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P6 I_c1b_41 T_c1b) = true := by decide +kernel
theorem bx_c1b_41 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_41.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_41.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_41 w0_c1b_41 w1_c1b_41 w2_c1b_41 w3_c1b_41 k0_c1b_41 k1_c1b_41 k2_c1b_41 k3_c1b_41 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_42 : Iv := ⟨(1/4), (17/64), (41541/100000), (47433/100000), (11133/25000), (13863/10000), (16571/12500), (4236/3125), (33/128)⟩
theorem ok_c1b_42 : okI P3 I_c1b_42 = true := by decide +kernel
theorem w0_c1b_42 : (iP1 P3 I_c1b_42 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_42 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1b_42 T_c1b) = true := by decide +kernel
theorem w1_c1b_42 : (iP2 P3 I_c1b_42 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_42 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1b_42 T_c1b) = true := by decide +kernel
theorem w2_c1b_42 : (iP3 P3 I_c1b_42 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_42 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P3 I_c1b_42 T_c1b) = true := by decide +kernel
theorem w3_c1b_42 : (iP4 P3 I_c1b_42 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_42 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P3 I_c1b_42 T_c1b) = true := by decide +kernel
theorem bx_c1b_42 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_42.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_42.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_42 w0_c1b_42 w1_c1b_42 w2_c1b_42 w3_c1b_42 k0_c1b_42 k1_c1b_42 k2_c1b_42 k3_c1b_42 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_43 : Iv := ⟨(17/64), (9/32), (43643/100000), (49631/100000), (46683/100000), (16571/12500), (31713/25000), (32417/25000), (35/128)⟩
theorem ok_c1b_43 : okI P3 I_c1b_43 = true := by decide +kernel
theorem w0_c1b_43 : (iP1 P3 I_c1b_43 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_43 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c1b_43 T_c1b) = true := by decide +kernel
theorem w1_c1b_43 : (iP2 P3 I_c1b_43 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_43 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1b_43 T_c1b) = true := by decide +kernel
theorem w2_c1b_43 : (iP3 P3 I_c1b_43 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_43 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P3 I_c1b_43 T_c1b) = true := by decide +kernel
theorem w3_c1b_43 : (iP4 P3 I_c1b_43 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_43 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P3 I_c1b_43 T_c1b) = true := by decide +kernel
theorem bx_c1b_43 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_43.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_43.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_43 w0_c1b_43 w1_c1b_43 w2_c1b_43 w3_c1b_43 k0_c1b_43 k1_c1b_43 k2_c1b_43 k3_c1b_43 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_44 : Iv := ⟨(1/4), (9/32), (22593/50000), (53411/100000), (9877/20000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c1b_44 : okI P4 I_c1b_44 = true := by decide +kernel
theorem w0_c1b_44 : (iP1 P4 I_c1b_44 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_44 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1b_44 T_c1b) = true := by decide +kernel
theorem w1_c1b_44 : (iP2 P4 I_c1b_44 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_44 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c1b_44 T_c1b) = true := by decide +kernel
theorem w2_c1b_44 : (iP3 P4 I_c1b_44 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_44 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P4 I_c1b_44 T_c1b) = true := by decide +kernel
theorem w3_c1b_44 : (iP4 P4 I_c1b_44 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_44 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P4 I_c1b_44 T_c1b) = true := by decide +kernel
theorem bx_c1b_44 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_44.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_44.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_44 w0_c1b_44 w1_c1b_44 w2_c1b_44 w3_c1b_44 k0_c1b_44 k1_c1b_44 k2_c1b_44 k3_c1b_44 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_45 : Iv := ⟨(9/32), (5/16), (22851/50000), (26943/50000), (49879/100000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c1b_45 : okI P3 I_c1b_45 = true := by decide +kernel
theorem w0_c1b_45 : (iP1 P3 I_c1b_45 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_45 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c1b_45 T_c1b) = true := by decide +kernel
theorem w1_c1b_45 : (iP2 P3 I_c1b_45 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_45 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1b_45 T_c1b) = true := by decide +kernel
theorem w2_c1b_45 : (iP3 P3 I_c1b_45 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_45 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P3 I_c1b_45 T_c1b) = true := by decide +kernel
theorem w3_c1b_45 : (iP4 P3 I_c1b_45 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_45 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf))) (iP4 P3 I_c1b_45 T_c1b) = true := by decide +kernel
theorem bx_c1b_45 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_45.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_45.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_45 w0_c1b_45 w1_c1b_45 w2_c1b_45 w3_c1b_45 k0_c1b_45 k1_c1b_45 k2_c1b_45 k3_c1b_45 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_46 : Iv := ⟨(9/32), (5/16), (49631/100000), (28953/50000), (10771/20000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c1b_46 : okI P4 I_c1b_46 = true := by decide +kernel
theorem w0_c1b_46 : (iP1 P4 I_c1b_46 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_46 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1b_46 T_c1b) = true := by decide +kernel
theorem w1_c1b_46 : (iP2 P4 I_c1b_46 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_46 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c1b_46 T_c1b) = true := by decide +kernel
theorem w2_c1b_46 : (iP3 P4 I_c1b_46 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_46 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P4 I_c1b_46 T_c1b) = true := by decide +kernel
theorem w3_c1b_46 : (iP4 P4 I_c1b_46 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_46 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P4 I_c1b_46 T_c1b) = true := by decide +kernel
theorem bx_c1b_46 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_46.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_46.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_46 w0_c1b_46 w1_c1b_46 w2_c1b_46 w3_c1b_46 k0_c1b_46 k1_c1b_46 k2_c1b_46 k3_c1b_46 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_47 : Iv := ⟨(5/16), (11/32), (49697/100000), (57967/100000), (53919/100000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c1b_47 : okI P3 I_c1b_47 = true := by decide +kernel
theorem w0_c1b_47 : (iP1 P3 I_c1b_47 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_47 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c1b_47 T_c1b) = true := by decide +kernel
theorem w1_c1b_47 : (iP2 P3 I_c1b_47 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_47 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1b_47 T_c1b) = true := by decide +kernel
theorem w2_c1b_47 : (iP3 P3 I_c1b_47 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_47 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P3 I_c1b_47 T_c1b) = true := by decide +kernel
theorem w3_c1b_47 : (iP4 P3 I_c1b_47 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_47 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P3 I_c1b_47 T_c1b) = true := by decide +kernel
theorem bx_c1b_47 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_47.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_47.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_47 w0_c1b_47 w1_c1b_47 w2_c1b_47 w3_c1b_47 k0_c1b_47 k1_c1b_47 k2_c1b_47 k3_c1b_47 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_48 : Iv := ⟨(11/32), (3/8), (53539/100000), (61889/100000), (28901/50000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c1b_48 : okI P3 I_c1b_48 = true := by decide +kernel
theorem w0_c1b_48 : (iP1 P3 I_c1b_48 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_48 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c1b_48 T_c1b) = true := by decide +kernel
theorem w1_c1b_48 : (iP2 P3 I_c1b_48 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_48 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1b_48 T_c1b) = true := by decide +kernel
theorem w2_c1b_48 : (iP3 P3 I_c1b_48 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_48 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P3 I_c1b_48 T_c1b) = true := by decide +kernel
theorem w3_c1b_48 : (iP4 P3 I_c1b_48 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_48 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P3 I_c1b_48 T_c1b) = true := by decide +kernel
theorem bx_c1b_48 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_48.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_48.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_48 w0_c1b_48 w1_c1b_48 w2_c1b_48 w3_c1b_48 k0_c1b_48 k1_c1b_48 k2_c1b_48 k3_c1b_48 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_49 : Iv := ⟨(5/16), (3/8), (26943/50000), (66333/100000), (3769/6250), (29079/25000), (24521/25000), (106783/100000), (11/32)⟩
theorem ok_c1b_49 : okI P4 I_c1b_49 = true := by decide +kernel
theorem w0_c1b_49 : (iP1 P4 I_c1b_49 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_49 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1b_49 T_c1b) = true := by decide +kernel
theorem w1_c1b_49 : (iP2 P4 I_c1b_49 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_49 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c1b_49 T_c1b) = true := by decide +kernel
theorem w2_c1b_49 : (iP3 P4 I_c1b_49 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_49 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P4 I_c1b_49 T_c1b) = true := by decide +kernel
theorem w3_c1b_49 : (iP4 P4 I_c1b_49 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_49 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P4 I_c1b_49 T_c1b) = true := by decide +kernel
theorem bx_c1b_49 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_49.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_49.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_49 w0_c1b_49 w1_c1b_49 w2_c1b_49 w3_c1b_49 k0_c1b_49 k1_c1b_49 k2_c1b_49 k3_c1b_49 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_50 : Iv := ⟨(3/8), (7/16), (23617/50000), (29467/50000), (6657/12500), (24521/25000), (82669/100000), (45039/50000), (13/32)⟩
theorem ok_c1b_50 : okI P5 I_c1b_50 = true := by decide +kernel
theorem w0_c1b_50 : (iP1 P5 I_c1b_50 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_50 : check .leaf (iP1 P5 I_c1b_50 T_c1b) = true := by decide +kernel
theorem w1_c1b_50 : (iP2 P5 I_c1b_50 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_50 : check .leaf (iP2 P5 I_c1b_50 T_c1b) = true := by decide +kernel
theorem w2_c1b_50 : (iP3 P5 I_c1b_50 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_50 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c1b_50 T_c1b) = true := by decide +kernel
theorem w3_c1b_50 : (iP4 P5 I_c1b_50 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_50 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c1b_50 T_c1b) = true := by decide +kernel
theorem bx_c1b_50 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_50.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_50.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_50 w0_c1b_50 w1_c1b_50 w2_c1b_50 w3_c1b_50 k0_c1b_50 k1_c1b_50 k2_c1b_50 k3_c1b_50 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
