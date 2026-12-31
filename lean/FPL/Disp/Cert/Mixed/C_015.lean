import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 015

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c20_27 : Iv := ⟨(1/4), (9/32), (41541/100000), (53411/100000), (47653/100000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c20_27 : okI P2 I_c20_27 = true := by decide +kernel
theorem w0_c20_27 : (iP1 P2 I_c20_27 T_c20).wf = true := by decide +kernel
theorem k0_c20_27 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c20_27 T_c20) = true := by decide +kernel
theorem w1_c20_27 : (iP2 P2 I_c20_27 T_c20).wf = true := by decide +kernel
theorem k1_c20_27 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c20_27 T_c20) = true := by decide +kernel
theorem w2_c20_27 : (iP3 P2 I_c20_27 T_c20).wf = true := by decide +kernel
theorem k2_c20_27 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P2 I_c20_27 T_c20) = true := by decide +kernel
theorem w3_c20_27 : (iP4 P2 I_c20_27 T_c20).wf = true := by decide +kernel
theorem k3_c20_27 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P2 I_c20_27 T_c20) = true := by decide +kernel
theorem bx_c20_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_27 w0_c20_27 w1_c20_27 w2_c20_27 w3_c20_27 k0_c20_27 k1_c20_27 k2_c20_27 k3_c20_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_28 : Iv := ⟨(9/32), (19/64), (22851/50000), (51781/100000), (48789/100000), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_c20_28 : okI P3 I_c20_28 = true := by decide +kernel
theorem w0_c20_28 : (iP1 P3 I_c20_28 T_c20).wf = true := by decide +kernel
theorem k0_c20_28 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c20_28 T_c20) = true := by decide +kernel
theorem w1_c20_28 : (iP2 P3 I_c20_28 T_c20).wf = true := by decide +kernel
theorem k1_c20_28 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c20_28 T_c20) = true := by decide +kernel
theorem w2_c20_28 : (iP3 P3 I_c20_28 T_c20).wf = true := by decide +kernel
theorem k2_c20_28 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c20_28 T_c20) = true := by decide +kernel
theorem w3_c20_28 : (iP4 P3 I_c20_28 T_c20).wf = true := by decide +kernel
theorem k3_c20_28 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c20_28 T_c20) = true := by decide +kernel
theorem bx_c20_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_28 w0_c20_28 w1_c20_28 w2_c20_28 w3_c20_28 k0_c20_28 k1_c20_28 k2_c20_28 k3_c20_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_29 : Iv := ⟨(19/64), (5/16), (1193/2500), (26943/50000), (12713/25000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_c20_29 : okI P3 I_c20_29 = true := by decide +kernel
theorem w0_c20_29 : (iP1 P3 I_c20_29 T_c20).wf = true := by decide +kernel
theorem k0_c20_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c20_29 T_c20) = true := by decide +kernel
theorem w1_c20_29 : (iP2 P3 I_c20_29 T_c20).wf = true := by decide +kernel
theorem k1_c20_29 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c20_29 T_c20) = true := by decide +kernel
theorem w2_c20_29 : (iP3 P3 I_c20_29 T_c20).wf = true := by decide +kernel
theorem k2_c20_29 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P3 I_c20_29 T_c20) = true := by decide +kernel
theorem w3_c20_29 : (iP4 P3 I_c20_29 T_c20).wf = true := by decide +kernel
theorem k3_c20_29 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P3 I_c20_29 T_c20) = true := by decide +kernel
theorem bx_c20_29 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_29.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_29.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_29 w0_c20_29 w1_c20_29 w2_c20_29 w3_c20_29 k0_c20_29 k1_c20_29 k2_c20_29 k3_c20_29 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_30 : Iv := ⟨(9/32), (19/64), (49631/100000), (13921/25000), (1647/3125), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_c20_30 : okI P4 I_c20_30 = true := by decide +kernel
theorem w0_c20_30 : (iP1 P4 I_c20_30 T_c20).wf = true := by decide +kernel
theorem k0_c20_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c20_30 T_c20) = true := by decide +kernel
theorem w1_c20_30 : (iP2 P4 I_c20_30 T_c20).wf = true := by decide +kernel
theorem k1_c20_30 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c20_30 T_c20) = true := by decide +kernel
theorem w2_c20_30 : (iP3 P4 I_c20_30 T_c20).wf = true := by decide +kernel
theorem k2_c20_30 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c20_30 T_c20) = true := by decide +kernel
theorem w3_c20_30 : (iP4 P4 I_c20_30 T_c20).wf = true := by decide +kernel
theorem k3_c20_30 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c20_30 T_c20) = true := by decide +kernel
theorem bx_c20_30 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_30.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_30.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_30 w0_c20_30 w1_c20_30 w2_c20_30 w3_c20_30 k0_c20_30 k1_c20_30 k2_c20_30 k3_c20_30 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_31 : Iv := ⟨(19/64), (5/16), (51781/100000), (28953/50000), (13723/25000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_c20_31 : okI P4 I_c20_31 = true := by decide +kernel
theorem w0_c20_31 : (iP1 P4 I_c20_31 T_c20).wf = true := by decide +kernel
theorem k0_c20_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c20_31 T_c20) = true := by decide +kernel
theorem w1_c20_31 : (iP2 P4 I_c20_31 T_c20).wf = true := by decide +kernel
theorem k1_c20_31 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c20_31 T_c20) = true := by decide +kernel
theorem w2_c20_31 : (iP3 P4 I_c20_31 T_c20).wf = true := by decide +kernel
theorem k2_c20_31 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c20_31 T_c20) = true := by decide +kernel
theorem w3_c20_31 : (iP4 P4 I_c20_31 T_c20).wf = true := by decide +kernel
theorem k3_c20_31 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c20_31 T_c20) = true := by decide +kernel
theorem bx_c20_31 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_31.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_31.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_31 w0_c20_31 w1_c20_31 w2_c20_31 w3_c20_31 k0_c20_31 k1_c20_31 k2_c20_31 k3_c20_31 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_32 : Iv := ⟨(5/16), (11/32), (49697/100000), (57967/100000), (53919/100000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c20_32 : okI P3 I_c20_32 = true := by decide +kernel
theorem w0_c20_32 : (iP1 P3 I_c20_32 T_c20).wf = true := by decide +kernel
theorem k0_c20_32 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c20_32 T_c20) = true := by decide +kernel
theorem w1_c20_32 : (iP2 P3 I_c20_32 T_c20).wf = true := by decide +kernel
theorem k1_c20_32 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c20_32 T_c20) = true := by decide +kernel
theorem w2_c20_32 : (iP3 P3 I_c20_32 T_c20).wf = true := by decide +kernel
theorem k2_c20_32 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P3 I_c20_32 T_c20) = true := by decide +kernel
theorem w3_c20_32 : (iP4 P3 I_c20_32 T_c20).wf = true := by decide +kernel
theorem k3_c20_32 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P3 I_c20_32 T_c20) = true := by decide +kernel
theorem bx_c20_32 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_32.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_32.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_32 w0_c20_32 w1_c20_32 w2_c20_32 w3_c20_32 k0_c20_32 k1_c20_32 k2_c20_32 k3_c20_32 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_33 : Iv := ⟨(11/32), (3/8), (53539/100000), (59591/100000), (14153/25000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c20_33 : okI P11 I_c20_33 = true := by decide +kernel
theorem w0_c20_33 : (iP1 P11 I_c20_33 T_c20).wf = true := by decide +kernel
theorem k0_c20_33 : check (.cut 2 .leaf .leaf) (iP1 P11 I_c20_33 T_c20) = true := by decide +kernel
theorem w1_c20_33 : (iP2 P11 I_c20_33 T_c20).wf = true := by decide +kernel
theorem k1_c20_33 : check (.cut 2 .leaf .leaf) (iP2 P11 I_c20_33 T_c20) = true := by decide +kernel
theorem w2_c20_33 : (iP3 P11 I_c20_33 T_c20).wf = true := by decide +kernel
theorem k2_c20_33 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P11 I_c20_33 T_c20) = true := by decide +kernel
theorem w3_c20_33 : (iP4 P11 I_c20_33 T_c20).wf = true := by decide +kernel
theorem k3_c20_33 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P11 I_c20_33 T_c20) = true := by decide +kernel
theorem bx_c20_33 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_33.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_33.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_33 w0_c20_33 w1_c20_33 w2_c20_33 w3_c20_33 k0_c20_33 k1_c20_33 k2_c20_33 k3_c20_33 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_34 : Iv := ⟨(11/32), (3/8), (27889/50000), (61889/100000), (58881/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c20_34 : okI P12 I_c20_34 = true := by decide +kernel
theorem w0_c20_34 : (iP1 P12 I_c20_34 T_c20).wf = true := by decide +kernel
theorem k0_c20_34 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c20_34 T_c20) = true := by decide +kernel
theorem w1_c20_34 : (iP2 P12 I_c20_34 T_c20).wf = true := by decide +kernel
theorem k1_c20_34 : check (.cut 2 .leaf .leaf) (iP2 P12 I_c20_34 T_c20) = true := by decide +kernel
theorem w2_c20_34 : (iP3 P12 I_c20_34 T_c20).wf = true := by decide +kernel
theorem k2_c20_34 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P12 I_c20_34 T_c20) = true := by decide +kernel
theorem w3_c20_34 : (iP4 P12 I_c20_34 T_c20).wf = true := by decide +kernel
theorem k3_c20_34 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P12 I_c20_34 T_c20) = true := by decide +kernel
theorem bx_c20_34 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_34.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_34.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_34 w0_c20_34 w1_c20_34 w2_c20_34 w3_c20_34 k0_c20_34 k1_c20_34 k2_c20_34 k3_c20_34 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_35 : Iv := ⟨(5/16), (21/64), (26943/50000), (751/1250), (7129/12500), (29079/25000), (111437/100000), (22769/20000), (41/128)⟩
theorem ok_c20_35 : okI P4 I_c20_35 = true := by decide +kernel
theorem w0_c20_35 : (iP1 P4 I_c20_35 T_c20).wf = true := by decide +kernel
theorem k0_c20_35 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c20_35 T_c20) = true := by decide +kernel
theorem w1_c20_35 : (iP2 P4 I_c20_35 T_c20).wf = true := by decide +kernel
theorem k1_c20_35 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c20_35 T_c20) = true := by decide +kernel
theorem w2_c20_35 : (iP3 P4 I_c20_35 T_c20).wf = true := by decide +kernel
theorem k2_c20_35 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P4 I_c20_35 T_c20) = true := by decide +kernel
theorem w3_c20_35 : (iP4 P4 I_c20_35 T_c20).wf = true := by decide +kernel
theorem k3_c20_35 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P4 I_c20_35 T_c20) = true := by decide +kernel
theorem bx_c20_35 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_35.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_35.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_35 w0_c20_35 w1_c20_35 w2_c20_35 w3_c20_35 k0_c20_35 k1_c20_35 k2_c20_35 k3_c20_35 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_36 : Iv := ⟨(21/64), (11/32), (55947/100000), (1944/3125), (7391/12500), (111437/100000), (21357/20000), (54541/50000), (43/128)⟩
theorem ok_c20_36 : okI P4 I_c20_36 = true := by decide +kernel
theorem w0_c20_36 : (iP1 P4 I_c20_36 T_c20).wf = true := by decide +kernel
theorem k0_c20_36 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c20_36 T_c20) = true := by decide +kernel
theorem w1_c20_36 : (iP2 P4 I_c20_36 T_c20).wf = true := by decide +kernel
theorem k1_c20_36 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c20_36 T_c20) = true := by decide +kernel
theorem w2_c20_36 : (iP3 P4 I_c20_36 T_c20).wf = true := by decide +kernel
theorem k2_c20_36 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c20_36 T_c20) = true := by decide +kernel
theorem w3_c20_36 : (iP4 P4 I_c20_36 T_c20).wf = true := by decide +kernel
theorem k3_c20_36 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c20_36 T_c20) = true := by decide +kernel
theorem bx_c20_36 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_36.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_36.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_36 w0_c20_36 w1_c20_36 w2_c20_36 w3_c20_36 k0_c20_36 k1_c20_36 k2_c20_36 k3_c20_36 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_37 : Iv := ⟨(11/32), (3/8), (57967/100000), (66333/100000), (62239/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c20_37 : okI P4 I_c20_37 = true := by decide +kernel
theorem w0_c20_37 : (iP1 P4 I_c20_37 T_c20).wf = true := by decide +kernel
theorem k0_c20_37 : check (.cut 2 .leaf .leaf) (iP1 P4 I_c20_37 T_c20) = true := by decide +kernel
theorem w1_c20_37 : (iP2 P4 I_c20_37 T_c20).wf = true := by decide +kernel
theorem k1_c20_37 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c20_37 T_c20) = true := by decide +kernel
theorem w2_c20_37 : (iP3 P4 I_c20_37 T_c20).wf = true := by decide +kernel
theorem k2_c20_37 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c20_37 T_c20) = true := by decide +kernel
theorem w3_c20_37 : (iP4 P4 I_c20_37 T_c20).wf = true := by decide +kernel
theorem k3_c20_37 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c20_37 T_c20) = true := by decide +kernel
theorem bx_c20_37 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_37.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_37.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_37 w0_c20_37 w1_c20_37 w2_c20_37 w3_c20_37 k0_c20_37 k1_c20_37 k2_c20_37 k3_c20_37 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_38 : Iv := ⟨(3/8), (13/32), (23617/50000), (6631/12500), (10037/20000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c20_38 : okI P9 I_c20_38 = true := by decide +kernel
theorem w0_c20_38 : (iP1 P9 I_c20_38 T_c20).wf = true := by decide +kernel
theorem k0_c20_38 : check .leaf (iP1 P9 I_c20_38 T_c20) = true := by decide +kernel
theorem w1_c20_38 : (iP2 P9 I_c20_38 T_c20).wf = true := by decide +kernel
theorem k1_c20_38 : check .leaf (iP2 P9 I_c20_38 T_c20) = true := by decide +kernel
theorem w2_c20_38 : (iP3 P9 I_c20_38 T_c20).wf = true := by decide +kernel
theorem k2_c20_38 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P9 I_c20_38 T_c20) = true := by decide +kernel
theorem w3_c20_38 : (iP4 P9 I_c20_38 T_c20).wf = true := by decide +kernel
theorem k3_c20_38 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P9 I_c20_38 T_c20) = true := by decide +kernel
theorem bx_c20_38 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_38.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_38.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_38 w0_c20_38 w1_c20_38 w2_c20_38 w3_c20_38 k0_c20_38 k1_c20_38 k2_c20_38 k3_c20_38 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_39 : Iv := ⟨(3/8), (13/32), (4983/10000), (27851/50000), (5281/10000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c20_39 : okI P10 I_c20_39 = true := by decide +kernel
theorem w0_c20_39 : (iP1 P10 I_c20_39 T_c20).wf = true := by decide +kernel
theorem k0_c20_39 : check .leaf (iP1 P10 I_c20_39 T_c20) = true := by decide +kernel
theorem w1_c20_39 : (iP2 P10 I_c20_39 T_c20).wf = true := by decide +kernel
theorem k1_c20_39 : check .leaf (iP2 P10 I_c20_39 T_c20) = true := by decide +kernel
theorem w2_c20_39 : (iP3 P10 I_c20_39 T_c20).wf = true := by decide +kernel
theorem k2_c20_39 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P10 I_c20_39 T_c20) = true := by decide +kernel
theorem w3_c20_39 : (iP4 P10 I_c20_39 T_c20).wf = true := by decide +kernel
theorem k3_c20_39 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P10 I_c20_39 T_c20) = true := by decide +kernel
theorem bx_c20_39 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_39.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_39.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_39 w0_c20_39 w1_c20_39 w2_c20_39 w3_c20_39 k0_c20_39 k1_c20_39 k2_c20_39 k3_c20_39 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_40 : Iv := ⟨(13/32), (7/16), (50323/100000), (29467/50000), (27361/50000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c20_40 : okI P5 I_c20_40 = true := by decide +kernel
theorem w0_c20_40 : (iP1 P5 I_c20_40 T_c20).wf = true := by decide +kernel
theorem k0_c20_40 : check .leaf (iP1 P5 I_c20_40 T_c20) = true := by decide +kernel
theorem w1_c20_40 : (iP2 P5 I_c20_40 T_c20).wf = true := by decide +kernel
theorem k1_c20_40 : check .leaf (iP2 P5 I_c20_40 T_c20) = true := by decide +kernel
theorem w2_c20_40 : (iP3 P5 I_c20_40 T_c20).wf = true := by decide +kernel
theorem k2_c20_40 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c20_40 T_c20) = true := by decide +kernel
theorem w3_c20_40 : (iP4 P5 I_c20_40 T_c20).wf = true := by decide +kernel
theorem k3_c20_40 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c20_40 T_c20) = true := by decide +kernel
theorem bx_c20_40 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_40.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_40.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_40 w0_c20_40 w1_c20_40 w2_c20_40 w3_c20_40 k0_c20_40 k1_c20_40 k2_c20_40 k3_c20_40 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_41 : Iv := ⟨(3/8), (13/32), (52361/100000), (30403/50000), (28337/50000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c20_41 : okI P6 I_c20_41 = true := by decide +kernel
theorem w0_c20_41 : (iP1 P6 I_c20_41 T_c20).wf = true := by decide +kernel
theorem k0_c20_41 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c20_41 T_c20) = true := by decide +kernel
theorem w1_c20_41 : (iP2 P6 I_c20_41 T_c20).wf = true := by decide +kernel
theorem k1_c20_41 : check .leaf (iP2 P6 I_c20_41 T_c20) = true := by decide +kernel
theorem w2_c20_41 : (iP3 P6 I_c20_41 T_c20).wf = true := by decide +kernel
theorem k2_c20_41 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P6 I_c20_41 T_c20) = true := by decide +kernel
theorem w3_c20_41 : (iP4 P6 I_c20_41 T_c20).wf = true := by decide +kernel
theorem k3_c20_41 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P6 I_c20_41 T_c20) = true := by decide +kernel
theorem bx_c20_41 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_41.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_41.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_41 w0_c20_41 w1_c20_41 w2_c20_41 w3_c20_41 k0_c20_41 k1_c20_41 k2_c20_41 k3_c20_41 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_42 : Iv := ⟨(13/32), (7/16), (27851/50000), (257/400), (60069/100000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c20_42 : okI P6 I_c20_42 = true := by decide +kernel
theorem w0_c20_42 : (iP1 P6 I_c20_42 T_c20).wf = true := by decide +kernel
theorem k0_c20_42 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c20_42 T_c20) = true := by decide +kernel
theorem w1_c20_42 : (iP2 P6 I_c20_42 T_c20).wf = true := by decide +kernel
theorem k1_c20_42 : check .leaf (iP2 P6 I_c20_42 T_c20) = true := by decide +kernel
theorem w2_c20_42 : (iP3 P6 I_c20_42 T_c20).wf = true := by decide +kernel
theorem k2_c20_42 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c20_42 T_c20) = true := by decide +kernel
theorem w3_c20_42 : (iP4 P6 I_c20_42 T_c20).wf = true := by decide +kernel
theorem k3_c20_42 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c20_42 T_c20) = true := by decide +kernel
theorem bx_c20_42 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_42.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_42.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_42 w0_c20_42 w1_c20_42 w2_c20_42 w3_c20_42 k0_c20_42 k1_c20_42 k2_c20_42 k3_c20_42 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_43 : Iv := ⟨(7/16), (1/2), (53319/100000), (70803/100000), (15611/25000), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_c20_43 : okI P1 I_c20_43 = true := by decide +kernel
theorem w0_c20_43 : (iP1 P1 I_c20_43 T_c20).wf = true := by decide +kernel
theorem k0_c20_43 : check .leaf (iP1 P1 I_c20_43 T_c20) = true := by decide +kernel
theorem w1_c20_43 : (iP2 P1 I_c20_43 T_c20).wf = true := by decide +kernel
theorem k1_c20_43 : check .leaf (iP2 P1 I_c20_43 T_c20) = true := by decide +kernel
theorem w2_c20_43 : (iP3 P1 I_c20_43 T_c20).wf = true := by decide +kernel
theorem k2_c20_43 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P1 I_c20_43 T_c20) = true := by decide +kernel
theorem w3_c20_43 : (iP4 P1 I_c20_43 T_c20).wf = true := by decide +kernel
theorem k3_c20_43 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P1 I_c20_43 T_c20) = true := by decide +kernel
theorem bx_c20_43 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_43.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_43.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_43 w0_c20_43 w1_c20_43 w2_c20_43 w3_c20_43 k0_c20_43 k1_c20_43 k2_c20_43 k3_c20_43 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_44 : Iv := ⟨(3/8), (7/16), (28619/50000), (34649/50000), (63451/100000), (24521/25000), (82669/100000), (45039/50000), (13/32)⟩
theorem ok_c20_44 : okI P3 I_c20_44 = true := by decide +kernel
theorem w0_c20_44 : (iP1 P3 I_c20_44 T_c20).wf = true := by decide +kernel
theorem k0_c20_44 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c20_44 T_c20) = true := by decide +kernel
theorem w1_c20_44 : (iP2 P3 I_c20_44 T_c20).wf = true := by decide +kernel
theorem k1_c20_44 : check .leaf (iP2 P3 I_c20_44 T_c20) = true := by decide +kernel
theorem w2_c20_44 : (iP3 P3 I_c20_44 T_c20).wf = true := by decide +kernel
theorem k2_c20_44 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c20_44 T_c20) = true := by decide +kernel
theorem w3_c20_44 : (iP4 P3 I_c20_44 T_c20).wf = true := by decide +kernel
theorem k3_c20_44 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c20_44 T_c20) = true := by decide +kernel
theorem bx_c20_44 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_44.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_44.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_44 w0_c20_44 w1_c20_44 w2_c20_44 w3_c20_44 k0_c20_44 k1_c20_44 k2_c20_44 k3_c20_44 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_45 : Iv := ⟨(3/8), (7/16), (61889/100000), (9263/12500), (8523/12500), (24521/25000), (82669/100000), (45039/50000), (13/32)⟩
theorem ok_c20_45 : okI P4 I_c20_45 = true := by decide +kernel
theorem w0_c20_45 : (iP1 P4 I_c20_45 T_c20).wf = true := by decide +kernel
theorem k0_c20_45 : check (.cut 2 .leaf .leaf) (iP1 P4 I_c20_45 T_c20) = true := by decide +kernel
theorem w1_c20_45 : (iP2 P4 I_c20_45 T_c20).wf = true := by decide +kernel
theorem k1_c20_45 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c20_45 T_c20) = true := by decide +kernel
theorem w2_c20_45 : (iP3 P4 I_c20_45 T_c20).wf = true := by decide +kernel
theorem k2_c20_45 : check (.cut 2 .leaf .leaf) (iP3 P4 I_c20_45 T_c20) = true := by decide +kernel
theorem w3_c20_45 : (iP4 P4 I_c20_45 T_c20).wf = true := by decide +kernel
theorem k3_c20_45 : check (.cut 2 .leaf .leaf) (iP4 P4 I_c20_45 T_c20) = true := by decide +kernel
theorem bx_c20_45 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_45.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_45.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_45 w0_c20_45 w1_c20_45 w2_c20_45 w3_c20_45 k0_c20_45 k1_c20_45 k2_c20_45 k3_c20_45 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_46 : Iv := ⟨(7/16), (1/2), (257/400), (40657/50000), (73147/100000), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_c20_46 : okI P2 I_c20_46 = true := by decide +kernel
theorem w0_c20_46 : (iP1 P2 I_c20_46 T_c20).wf = true := by decide +kernel
theorem k0_c20_46 : check (.cut 2 .leaf .leaf) (iP1 P2 I_c20_46 T_c20) = true := by decide +kernel
theorem w1_c20_46 : (iP2 P2 I_c20_46 T_c20).wf = true := by decide +kernel
theorem k1_c20_46 : check .leaf (iP2 P2 I_c20_46 T_c20) = true := by decide +kernel
theorem w2_c20_46 : (iP3 P2 I_c20_46 T_c20).wf = true := by decide +kernel
theorem k2_c20_46 : check (.cut 2 .leaf .leaf) (iP3 P2 I_c20_46 T_c20) = true := by decide +kernel
theorem w3_c20_46 : (iP4 P2 I_c20_46 T_c20).wf = true := by decide +kernel
theorem k3_c20_46 : check (.cut 2 .leaf .leaf) (iP4 P2 I_c20_46 T_c20) = true := by decide +kernel
theorem bx_c20_46 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_46.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_46.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_46 w0_c20_46 w1_c20_46 w2_c20_46 w3_c20_46 k0_c20_46 k1_c20_46 k2_c20_46 k3_c20_46 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_47 : Iv := ⟨(1/2), (5/8), (11811/20000), (94341/100000), (9781/12500), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_c20_47 : okI P0 I_c20_47 = true := by decide +kernel
theorem w0_c20_47 : (iP1 P0 I_c20_47 T_c20).wf = true := by decide +kernel
theorem k0_c20_47 : check .leaf (iP1 P0 I_c20_47 T_c20) = true := by decide +kernel
theorem w1_c20_47 : (iP2 P0 I_c20_47 T_c20).wf = true := by decide +kernel
theorem k1_c20_47 : check .leaf (iP2 P0 I_c20_47 T_c20) = true := by decide +kernel
theorem w2_c20_47 : (iP3 P0 I_c20_47 T_c20).wf = true := by decide +kernel
theorem k2_c20_47 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P0 I_c20_47 T_c20) = true := by decide +kernel
theorem w3_c20_47 : (iP4 P0 I_c20_47 T_c20).wf = true := by decide +kernel
theorem k3_c20_47 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c20_47 T_c20) = true := by decide +kernel
theorem bx_c20_47 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_47.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_47.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_47 w0_c20_47 w1_c20_47 w2_c20_47 w3_c20_47 k0_c20_47 k1_c20_47 k2_c20_47 k3_c20_47 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_48 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_c20_48 : okI P0 I_c20_48 = true := by decide +kernel
theorem w0_c20_48 : (iP1 P0 I_c20_48 T_c20).wf = true := by decide +kernel
theorem k0_c20_48 : check .leaf (iP1 P0 I_c20_48 T_c20) = true := by decide +kernel
theorem w1_c20_48 : (iP2 P0 I_c20_48 T_c20).wf = true := by decide +kernel
theorem k1_c20_48 : check .leaf (iP2 P0 I_c20_48 T_c20) = true := by decide +kernel
theorem w2_c20_48 : (iP3 P0 I_c20_48 T_c20).wf = true := by decide +kernel
theorem k2_c20_48 : check .leaf (iP3 P0 I_c20_48 T_c20) = true := by decide +kernel
theorem w3_c20_48 : (iP4 P0 I_c20_48 T_c20).wf = true := by decide +kernel
theorem k3_c20_48 : check .leaf (iP4 P0 I_c20_48 T_c20) = true := by decide +kernel
theorem bx_c20_48 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_48.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_48.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_48 w0_c20_48 w1_c20_48 w2_c20_48 w3_c20_48 k0_c20_48 k1_c20_48 k2_c20_48 k3_c20_48 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_49 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_c20_49 : okI P0 I_c20_49 = true := by decide +kernel
theorem w0_c20_49 : (iP1 P0 I_c20_49 T_c20).wf = true := by decide +kernel
theorem k0_c20_49 : check .leaf (iP1 P0 I_c20_49 T_c20) = true := by decide +kernel
theorem w1_c20_49 : (iP2 P0 I_c20_49 T_c20).wf = true := by decide +kernel
theorem k1_c20_49 : check .leaf (iP2 P0 I_c20_49 T_c20) = true := by decide +kernel
theorem w2_c20_49 : (iP3 P0 I_c20_49 T_c20).wf = true := by decide +kernel
theorem k2_c20_49 : check .leaf (iP3 P0 I_c20_49 T_c20) = true := by decide +kernel
theorem w3_c20_49 : (iP4 P0 I_c20_49 T_c20).wf = true := by decide +kernel
theorem k3_c20_49 : check .leaf (iP4 P0 I_c20_49 T_c20) = true := by decide +kernel
theorem bx_c20_49 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_49.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_49.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_49 w0_c20_49 w1_c20_49 w2_c20_49 w3_c20_49 k0_c20_49 k1_c20_49 k2_c20_49 k3_c20_49 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_50 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_c20_50 : okI P0 I_c20_50 = true := by decide +kernel
theorem w0_c20_50 : (iP1 P0 I_c20_50 T_c20).wf = true := by decide +kernel
theorem k0_c20_50 : check .leaf (iP1 P0 I_c20_50 T_c20) = true := by decide +kernel
theorem w1_c20_50 : (iP2 P0 I_c20_50 T_c20).wf = true := by decide +kernel
theorem k1_c20_50 : check .leaf (iP2 P0 I_c20_50 T_c20) = true := by decide +kernel
theorem w2_c20_50 : (iP3 P0 I_c20_50 T_c20).wf = true := by decide +kernel
theorem k2_c20_50 : check .leaf (iP3 P0 I_c20_50 T_c20) = true := by decide +kernel
theorem w3_c20_50 : (iP4 P0 I_c20_50 T_c20).wf = true := by decide +kernel
theorem k3_c20_50 : check .leaf (iP4 P0 I_c20_50 T_c20) = true := by decide +kernel
theorem bx_c20_50 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_50.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_50.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_50 w0_c20_50 w1_c20_50 w2_c20_50 w3_c20_50 k0_c20_50 k1_c20_50 k2_c20_50 k3_c20_50 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r20_0 : Iv := ⟨(0), (1/512), (0), (61/12500), (123/50000), (0), (623833/100000), (77979/12500), (1)⟩
theorem ok_r20_0 : okT P0 I_r20_0 = true := by decide +kernel
theorem w0_r20_0 : (tP1 P0 I_r20_0 T_r20).wf = true := by decide +kernel
theorem k0_r20_0 : check .leaf (tP1 P0 I_r20_0 T_r20) = true := by decide +kernel
theorem w1_r20_0 : (tP2 P0 I_r20_0 T_r20).wf = true := by decide +kernel
theorem k1_r20_0 : check .leaf (tP2 P0 I_r20_0 T_r20) = true := by decide +kernel
theorem w2_r20_0 : (tP3 P0 I_r20_0 T_r20).wf = true := by decide +kernel
theorem k2_r20_0 : check .leaf (tP3 P0 I_r20_0 T_r20) = true := by decide +kernel
theorem w3_r20_0 : (tP4 P0 I_r20_0 T_r20).wf = true := by decide +kernel
theorem k3_r20_0 : check .leaf (tP4 P0 I_r20_0 T_r20) = true := by decide +kernel
theorem bx_r20_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_r20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_r20_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r20 l Y x w1 w2 :=
  tail_sound ok_r20_0 w0_r20_0 w1_r20_0 w2_r20_0 w3_r20_0 k0_r20_0 k1_r20_0 k2_r20_0 k3_r20_0 M lo hi Y0 he1 x0 x1 hr
def I_r20_1 : Iv := ⟨(1/512), (1/256), (313/100000), (39/4000), (323/50000), (623833/100000), (277259/50000), (116657/20000), (3/1024)⟩
theorem ok_r20_1 : okI P0 I_r20_1 = true := by decide +kernel
theorem w0_r20_1 : (iP1 P0 I_r20_1 T_r20).wf = true := by decide +kernel
theorem k0_r20_1 : check .leaf (iP1 P0 I_r20_1 T_r20) = true := by decide +kernel
theorem w1_r20_1 : (iP2 P0 I_r20_1 T_r20).wf = true := by decide +kernel
theorem k1_r20_1 : check .leaf (iP2 P0 I_r20_1 T_r20) = true := by decide +kernel
theorem w2_r20_1 : (iP3 P0 I_r20_1 T_r20).wf = true := by decide +kernel
theorem k2_r20_1 : check .leaf (iP3 P0 I_r20_1 T_r20) = true := by decide +kernel
theorem w3_r20_1 : (iP4 P0 I_r20_1 T_r20).wf = true := by decide +kernel
theorem k3_r20_1 : check .leaf (iP4 P0 I_r20_1 T_r20) = true := by decide +kernel
theorem bx_r20_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_r20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r20_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r20_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r20 l Y x w1 w2 :=
  int_sound ok_r20_1 w0_r20_1 w1_r20_1 w2_r20_1 w3_r20_1 k0_r20_1 k1_r20_1 k2_r20_1 k3_r20_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r20_2 : Iv := ⟨(1/256), (1/128), (313/50000), (1941/100000), (1287/100000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_r20_2 : okI P0 I_r20_2 = true := by decide +kernel
theorem w0_r20_2 : (iP1 P0 I_r20_2 T_r20).wf = true := by decide +kernel
theorem k0_r20_2 : check .leaf (iP1 P0 I_r20_2 T_r20) = true := by decide +kernel
theorem w1_r20_2 : (iP2 P0 I_r20_2 T_r20).wf = true := by decide +kernel
theorem k1_r20_2 : check .leaf (iP2 P0 I_r20_2 T_r20) = true := by decide +kernel
theorem w2_r20_2 : (iP3 P0 I_r20_2 T_r20).wf = true := by decide +kernel
theorem k2_r20_2 : check .leaf (iP3 P0 I_r20_2 T_r20) = true := by decide +kernel
theorem w3_r20_2 : (iP4 P0 I_r20_2 T_r20).wf = true := by decide +kernel
theorem k3_r20_2 : check .leaf (iP4 P0 I_r20_2 T_r20) = true := by decide +kernel
theorem bx_r20_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_r20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r20_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r20_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r20 l Y x w1 w2 :=
  int_sound ok_r20_2 w0_r20_2 w1_r20_2 w2_r20_2 w3_r20_2 k0_r20_2 k1_r20_2 k2_r20_2 k3_r20_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r20_3 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_r20_3 : okI P0 I_r20_3 = true := by decide +kernel
theorem w0_r20_3 : (iP1 P0 I_r20_3 T_r20).wf = true := by decide +kernel
theorem k0_r20_3 : check .leaf (iP1 P0 I_r20_3 T_r20) = true := by decide +kernel
theorem w1_r20_3 : (iP2 P0 I_r20_3 T_r20).wf = true := by decide +kernel
theorem k1_r20_3 : check .leaf (iP2 P0 I_r20_3 T_r20) = true := by decide +kernel
theorem w2_r20_3 : (iP3 P0 I_r20_3 T_r20).wf = true := by decide +kernel
theorem k2_r20_3 : check .leaf (iP3 P0 I_r20_3 T_r20) = true := by decide +kernel
theorem w3_r20_3 : (iP4 P0 I_r20_3 T_r20).wf = true := by decide +kernel
theorem k3_r20_3 : check .leaf (iP4 P0 I_r20_3 T_r20) = true := by decide +kernel
theorem bx_r20_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_r20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r20_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r20_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r20 l Y x w1 w2 :=
  int_sound ok_r20_3 w0_r20_3 w1_r20_3 w2_r20_3 w3_r20_3 k0_r20_3 k1_r20_3 k2_r20_3 k3_r20_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r20_4 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_r20_4 : okI P0 I_r20_4 = true := by decide +kernel
theorem w0_r20_4 : (iP1 P0 I_r20_4 T_r20).wf = true := by decide +kernel
theorem k0_r20_4 : check .leaf (iP1 P0 I_r20_4 T_r20) = true := by decide +kernel
theorem w1_r20_4 : (iP2 P0 I_r20_4 T_r20).wf = true := by decide +kernel
theorem k1_r20_4 : check .leaf (iP2 P0 I_r20_4 T_r20) = true := by decide +kernel
theorem w2_r20_4 : (iP3 P0 I_r20_4 T_r20).wf = true := by decide +kernel
theorem k2_r20_4 : check .leaf (iP3 P0 I_r20_4 T_r20) = true := by decide +kernel
theorem w3_r20_4 : (iP4 P0 I_r20_4 T_r20).wf = true := by decide +kernel
theorem k3_r20_4 : check .leaf (iP4 P0 I_r20_4 T_r20) = true := by decide +kernel
theorem bx_r20_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_r20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r20_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r20_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r20 l Y x w1 w2 :=
  int_sound ok_r20_4 w0_r20_4 w1_r20_4 w2_r20_4 w3_r20_4 k0_r20_4 k1_r20_4 k2_r20_4 k3_r20_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r20_5 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_r20_5 : okI P0 I_r20_5 = true := by decide +kernel
theorem w0_r20_5 : (iP1 P0 I_r20_5 T_r20).wf = true := by decide +kernel
theorem k0_r20_5 : check .leaf (iP1 P0 I_r20_5 T_r20) = true := by decide +kernel
theorem w1_r20_5 : (iP2 P0 I_r20_5 T_r20).wf = true := by decide +kernel
theorem k1_r20_5 : check .leaf (iP2 P0 I_r20_5 T_r20) = true := by decide +kernel
theorem w2_r20_5 : (iP3 P0 I_r20_5 T_r20).wf = true := by decide +kernel
theorem k2_r20_5 : check .leaf (iP3 P0 I_r20_5 T_r20) = true := by decide +kernel
theorem w3_r20_5 : (iP4 P0 I_r20_5 T_r20).wf = true := by decide +kernel
theorem k3_r20_5 : check .leaf (iP4 P0 I_r20_5 T_r20) = true := by decide +kernel
theorem bx_r20_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_r20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r20_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r20_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r20 l Y x w1 w2 :=
  int_sound ok_r20_5 w0_r20_5 w1_r20_5 w2_r20_5 w3_r20_5 k0_r20_5 k1_r20_5 k2_r20_5 k3_r20_5 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
