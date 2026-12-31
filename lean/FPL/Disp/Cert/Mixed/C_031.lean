import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 031

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c24_47 : Iv := ⟨(9/32), (5/16), (49631/100000), (28953/50000), (10771/20000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c24_47 : okI P4 I_c24_47 = true := by decide +kernel
theorem w0_c24_47 : (iP1 P4 I_c24_47 T_c24).wf = true := by decide +kernel
theorem k0_c24_47 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c24_47 T_c24) = true := by decide +kernel
theorem w1_c24_47 : (iP2 P4 I_c24_47 T_c24).wf = true := by decide +kernel
theorem k1_c24_47 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c24_47 T_c24) = true := by decide +kernel
theorem w2_c24_47 : (iP3 P4 I_c24_47 T_c24).wf = true := by decide +kernel
theorem k2_c24_47 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c24_47 T_c24) = true := by decide +kernel
theorem w3_c24_47 : (iP4 P4 I_c24_47 T_c24).wf = true := by decide +kernel
theorem k3_c24_47 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P4 I_c24_47 T_c24) = true := by decide +kernel
theorem bx_c24_47 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_47.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_47.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_47 w0_c24_47 w1_c24_47 w2_c24_47 w3_c24_47 k0_c24_47 k1_c24_47 k2_c24_47 k3_c24_47 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_48 : Iv := ⟨(5/16), (11/32), (49697/100000), (57967/100000), (53919/100000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c24_48 : okI P3 I_c24_48 = true := by decide +kernel
theorem w0_c24_48 : (iP1 P3 I_c24_48 T_c24).wf = true := by decide +kernel
theorem k0_c24_48 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c24_48 T_c24) = true := by decide +kernel
theorem w1_c24_48 : (iP2 P3 I_c24_48 T_c24).wf = true := by decide +kernel
theorem k1_c24_48 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c24_48 T_c24) = true := by decide +kernel
theorem w2_c24_48 : (iP3 P3 I_c24_48 T_c24).wf = true := by decide +kernel
theorem k2_c24_48 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c24_48 T_c24) = true := by decide +kernel
theorem w3_c24_48 : (iP4 P3 I_c24_48 T_c24).wf = true := by decide +kernel
theorem k3_c24_48 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c24_48 T_c24) = true := by decide +kernel
theorem bx_c24_48 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_48.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_48.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_48 w0_c24_48 w1_c24_48 w2_c24_48 w3_c24_48 k0_c24_48 k1_c24_48 k2_c24_48 k3_c24_48 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_49 : Iv := ⟨(11/32), (3/8), (53539/100000), (61889/100000), (28901/50000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c24_49 : okI P3 I_c24_49 = true := by decide +kernel
theorem w0_c24_49 : (iP1 P3 I_c24_49 T_c24).wf = true := by decide +kernel
theorem k0_c24_49 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c24_49 T_c24) = true := by decide +kernel
theorem w1_c24_49 : (iP2 P3 I_c24_49 T_c24).wf = true := by decide +kernel
theorem k1_c24_49 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c24_49 T_c24) = true := by decide +kernel
theorem w2_c24_49 : (iP3 P3 I_c24_49 T_c24).wf = true := by decide +kernel
theorem k2_c24_49 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P3 I_c24_49 T_c24) = true := by decide +kernel
theorem w3_c24_49 : (iP4 P3 I_c24_49 T_c24).wf = true := by decide +kernel
theorem k3_c24_49 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P3 I_c24_49 T_c24) = true := by decide +kernel
theorem bx_c24_49 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_49.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_49.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_49 w0_c24_49 w1_c24_49 w2_c24_49 w3_c24_49 k0_c24_49 k1_c24_49 k2_c24_49 k3_c24_49 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_50 : Iv := ⟨(5/16), (21/64), (26943/50000), (751/1250), (7129/12500), (29079/25000), (111437/100000), (22769/20000), (41/128)⟩
theorem ok_c24_50 : okI P4 I_c24_50 = true := by decide +kernel
theorem w0_c24_50 : (iP1 P4 I_c24_50 T_c24).wf = true := by decide +kernel
theorem k0_c24_50 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c24_50 T_c24) = true := by decide +kernel
theorem w1_c24_50 : (iP2 P4 I_c24_50 T_c24).wf = true := by decide +kernel
theorem k1_c24_50 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c24_50 T_c24) = true := by decide +kernel
theorem w2_c24_50 : (iP3 P4 I_c24_50 T_c24).wf = true := by decide +kernel
theorem k2_c24_50 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P4 I_c24_50 T_c24) = true := by decide +kernel
theorem w3_c24_50 : (iP4 P4 I_c24_50 T_c24).wf = true := by decide +kernel
theorem k3_c24_50 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P4 I_c24_50 T_c24) = true := by decide +kernel
theorem bx_c24_50 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_50.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_50.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_50 w0_c24_50 w1_c24_50 w2_c24_50 w3_c24_50 k0_c24_50 k1_c24_50 k2_c24_50 k3_c24_50 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_51 : Iv := ⟨(21/64), (11/32), (55947/100000), (1944/3125), (7391/12500), (111437/100000), (21357/20000), (54541/50000), (43/128)⟩
theorem ok_c24_51 : okI P4 I_c24_51 = true := by decide +kernel
theorem w0_c24_51 : (iP1 P4 I_c24_51 T_c24).wf = true := by decide +kernel
theorem k0_c24_51 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c24_51 T_c24) = true := by decide +kernel
theorem w1_c24_51 : (iP2 P4 I_c24_51 T_c24).wf = true := by decide +kernel
theorem k1_c24_51 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c24_51 T_c24) = true := by decide +kernel
theorem w2_c24_51 : (iP3 P4 I_c24_51 T_c24).wf = true := by decide +kernel
theorem k2_c24_51 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P4 I_c24_51 T_c24) = true := by decide +kernel
theorem w3_c24_51 : (iP4 P4 I_c24_51 T_c24).wf = true := by decide +kernel
theorem k3_c24_51 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP4 P4 I_c24_51 T_c24) = true := by decide +kernel
theorem bx_c24_51 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_51.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_51.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_51 w0_c24_51 w1_c24_51 w2_c24_51 w3_c24_51 k0_c24_51 k1_c24_51 k2_c24_51 k3_c24_51 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_52 : Iv := ⟨(11/32), (3/8), (57967/100000), (12827/20000), (611/1000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c24_52 : okI P13 I_c24_52 = true := by decide +kernel
theorem w0_c24_52 : (iP1 P13 I_c24_52 T_c24).wf = true := by decide +kernel
theorem k0_c24_52 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c24_52 T_c24) = true := by decide +kernel
theorem w1_c24_52 : (iP2 P13 I_c24_52 T_c24).wf = true := by decide +kernel
theorem k1_c24_52 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c24_52 T_c24) = true := by decide +kernel
theorem w2_c24_52 : (iP3 P13 I_c24_52 T_c24).wf = true := by decide +kernel
theorem k2_c24_52 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P13 I_c24_52 T_c24) = true := by decide +kernel
theorem w3_c24_52 : (iP4 P13 I_c24_52 T_c24).wf = true := by decide +kernel
theorem k3_c24_52 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P13 I_c24_52 T_c24) = true := by decide +kernel
theorem bx_c24_52 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_52.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_52.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_52 w0_c24_52 w1_c24_52 w2_c24_52 w3_c24_52 k0_c24_52 k1_c24_52 k2_c24_52 k3_c24_52 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_53 : Iv := ⟨(11/32), (3/8), (6011/10000), (66333/100000), (63271/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c24_53 : okI P14 I_c24_53 = true := by decide +kernel
theorem w0_c24_53 : (iP1 P14 I_c24_53 T_c24).wf = true := by decide +kernel
theorem k0_c24_53 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c24_53 T_c24) = true := by decide +kernel
theorem w1_c24_53 : (iP2 P14 I_c24_53 T_c24).wf = true := by decide +kernel
theorem k1_c24_53 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c24_53 T_c24) = true := by decide +kernel
theorem w2_c24_53 : (iP3 P14 I_c24_53 T_c24).wf = true := by decide +kernel
theorem k2_c24_53 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P14 I_c24_53 T_c24) = true := by decide +kernel
theorem w3_c24_53 : (iP4 P14 I_c24_53 T_c24).wf = true := by decide +kernel
theorem k3_c24_53 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P14 I_c24_53 T_c24) = true := by decide +kernel
theorem bx_c24_53 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_53.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_53.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_53 w0_c24_53 w1_c24_53 w2_c24_53 w3_c24_53 k0_c24_53 k1_c24_53 k2_c24_53 k3_c24_53 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_54 : Iv := ⟨(3/8), (13/32), (23617/50000), (6631/12500), (10037/20000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c24_54 : okI P9 I_c24_54 = true := by decide +kernel
theorem w0_c24_54 : (iP1 P9 I_c24_54 T_c24).wf = true := by decide +kernel
theorem k0_c24_54 : check .leaf (iP1 P9 I_c24_54 T_c24) = true := by decide +kernel
theorem w1_c24_54 : (iP2 P9 I_c24_54 T_c24).wf = true := by decide +kernel
theorem k1_c24_54 : check .leaf (iP2 P9 I_c24_54 T_c24) = true := by decide +kernel
theorem w2_c24_54 : (iP3 P9 I_c24_54 T_c24).wf = true := by decide +kernel
theorem k2_c24_54 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P9 I_c24_54 T_c24) = true := by decide +kernel
theorem w3_c24_54 : (iP4 P9 I_c24_54 T_c24).wf = true := by decide +kernel
theorem k3_c24_54 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P9 I_c24_54 T_c24) = true := by decide +kernel
theorem bx_c24_54 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_54.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_54.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_54 w0_c24_54 w1_c24_54 w2_c24_54 w3_c24_54 k0_c24_54 k1_c24_54 k2_c24_54 k3_c24_54 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_55 : Iv := ⟨(3/8), (13/32), (4983/10000), (27851/50000), (5281/10000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c24_55 : okI P10 I_c24_55 = true := by decide +kernel
theorem w0_c24_55 : (iP1 P10 I_c24_55 T_c24).wf = true := by decide +kernel
theorem k0_c24_55 : check .leaf (iP1 P10 I_c24_55 T_c24) = true := by decide +kernel
theorem w1_c24_55 : (iP2 P10 I_c24_55 T_c24).wf = true := by decide +kernel
theorem k1_c24_55 : check .leaf (iP2 P10 I_c24_55 T_c24) = true := by decide +kernel
theorem w2_c24_55 : (iP3 P10 I_c24_55 T_c24).wf = true := by decide +kernel
theorem k2_c24_55 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P10 I_c24_55 T_c24) = true := by decide +kernel
theorem w3_c24_55 : (iP4 P10 I_c24_55 T_c24).wf = true := by decide +kernel
theorem k3_c24_55 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P10 I_c24_55 T_c24) = true := by decide +kernel
theorem bx_c24_55 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_55.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_55.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_55 w0_c24_55 w1_c24_55 w2_c24_55 w3_c24_55 k0_c24_55 k1_c24_55 k2_c24_55 k3_c24_55 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_56 : Iv := ⟨(13/32), (7/16), (50323/100000), (28083/50000), (6661/12500), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c24_56 : okI P9 I_c24_56 = true := by decide +kernel
theorem w0_c24_56 : (iP1 P9 I_c24_56 T_c24).wf = true := by decide +kernel
theorem k0_c24_56 : check .leaf (iP1 P9 I_c24_56 T_c24) = true := by decide +kernel
theorem w1_c24_56 : (iP2 P9 I_c24_56 T_c24).wf = true := by decide +kernel
theorem k1_c24_56 : check .leaf (iP2 P9 I_c24_56 T_c24) = true := by decide +kernel
theorem w2_c24_56 : (iP3 P9 I_c24_56 T_c24).wf = true := by decide +kernel
theorem k2_c24_56 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P9 I_c24_56 T_c24) = true := by decide +kernel
theorem w3_c24_56 : (iP4 P9 I_c24_56 T_c24).wf = true := by decide +kernel
theorem k3_c24_56 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_c24_56 T_c24) = true := by decide +kernel
theorem bx_c24_56 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_56.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_56.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_56 w0_c24_56 w1_c24_56 w2_c24_56 w3_c24_56 k0_c24_56 k1_c24_56 k2_c24_56 k3_c24_56 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_57 : Iv := ⟨(13/32), (7/16), (6631/12500), (29467/50000), (14009/25000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c24_57 : okI P10 I_c24_57 = true := by decide +kernel
theorem w0_c24_57 : (iP1 P10 I_c24_57 T_c24).wf = true := by decide +kernel
theorem k0_c24_57 : check .leaf (iP1 P10 I_c24_57 T_c24) = true := by decide +kernel
theorem w1_c24_57 : (iP2 P10 I_c24_57 T_c24).wf = true := by decide +kernel
theorem k1_c24_57 : check .leaf (iP2 P10 I_c24_57 T_c24) = true := by decide +kernel
theorem w2_c24_57 : (iP3 P10 I_c24_57 T_c24).wf = true := by decide +kernel
theorem k2_c24_57 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P10 I_c24_57 T_c24) = true := by decide +kernel
theorem w3_c24_57 : (iP4 P10 I_c24_57 T_c24).wf = true := by decide +kernel
theorem k3_c24_57 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P10 I_c24_57 T_c24) = true := by decide +kernel
theorem bx_c24_57 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_57.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_57.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_57 w0_c24_57 w1_c24_57 w2_c24_57 w3_c24_57 k0_c24_57 k1_c24_57 k2_c24_57 k3_c24_57 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_58 : Iv := ⟨(3/8), (13/32), (52361/100000), (30403/50000), (28337/50000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c24_58 : okI P6 I_c24_58 = true := by decide +kernel
theorem w0_c24_58 : (iP1 P6 I_c24_58 T_c24).wf = true := by decide +kernel
theorem k0_c24_58 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c24_58 T_c24) = true := by decide +kernel
theorem w1_c24_58 : (iP2 P6 I_c24_58 T_c24).wf = true := by decide +kernel
theorem k1_c24_58 : check .leaf (iP2 P6 I_c24_58 T_c24) = true := by decide +kernel
theorem w2_c24_58 : (iP3 P6 I_c24_58 T_c24).wf = true := by decide +kernel
theorem k2_c24_58 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P6 I_c24_58 T_c24) = true := by decide +kernel
theorem w3_c24_58 : (iP4 P6 I_c24_58 T_c24).wf = true := by decide +kernel
theorem k3_c24_58 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P6 I_c24_58 T_c24) = true := by decide +kernel
theorem bx_c24_58 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_58.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_58.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_58 w0_c24_58 w1_c24_58 w2_c24_58 w3_c24_58 k0_c24_58 k1_c24_58 k2_c24_58 k3_c24_58 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_59 : Iv := ⟨(13/32), (7/16), (27851/50000), (15407/25000), (5871/10000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c24_59 : okI P7 I_c24_59 = true := by decide +kernel
theorem w0_c24_59 : (iP1 P7 I_c24_59 T_c24).wf = true := by decide +kernel
theorem k0_c24_59 : check .leaf (iP1 P7 I_c24_59 T_c24) = true := by decide +kernel
theorem w1_c24_59 : (iP2 P7 I_c24_59 T_c24).wf = true := by decide +kernel
theorem k1_c24_59 : check .leaf (iP2 P7 I_c24_59 T_c24) = true := by decide +kernel
theorem w2_c24_59 : (iP3 P7 I_c24_59 T_c24).wf = true := by decide +kernel
theorem k2_c24_59 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P7 I_c24_59 T_c24) = true := by decide +kernel
theorem w3_c24_59 : (iP4 P7 I_c24_59 T_c24).wf = true := by decide +kernel
theorem k3_c24_59 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P7 I_c24_59 T_c24) = true := by decide +kernel
theorem bx_c24_59 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_59.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_59.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_59 w0_c24_59 w1_c24_59 w2_c24_59 w3_c24_59 k0_c24_59 k1_c24_59 k2_c24_59 k3_c24_59 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_60 : Iv := ⟨(13/32), (7/16), (29143/50000), (257/400), (30657/50000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c24_60 : okI P8 I_c24_60 = true := by decide +kernel
theorem w0_c24_60 : (iP1 P8 I_c24_60 T_c24).wf = true := by decide +kernel
theorem k0_c24_60 : check (.cut 2 .leaf .leaf) (iP1 P8 I_c24_60 T_c24) = true := by decide +kernel
theorem w1_c24_60 : (iP2 P8 I_c24_60 T_c24).wf = true := by decide +kernel
theorem k1_c24_60 : check .leaf (iP2 P8 I_c24_60 T_c24) = true := by decide +kernel
theorem w2_c24_60 : (iP3 P8 I_c24_60 T_c24).wf = true := by decide +kernel
theorem k2_c24_60 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P8 I_c24_60 T_c24) = true := by decide +kernel
theorem w3_c24_60 : (iP4 P8 I_c24_60 T_c24).wf = true := by decide +kernel
theorem k3_c24_60 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P8 I_c24_60 T_c24) = true := by decide +kernel
theorem bx_c24_60 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_60.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_60.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_60 w0_c24_60 w1_c24_60 w2_c24_60 w3_c24_60 k0_c24_60 k1_c24_60 k2_c24_60 k3_c24_60 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_61 : Iv := ⟨(7/16), (15/32), (53319/100000), (59189/100000), (56299/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_c24_61 : okI P9 I_c24_61 = true := by decide +kernel
theorem w0_c24_61 : (iP1 P9 I_c24_61 T_c24).wf = true := by decide +kernel
theorem k0_c24_61 : check .leaf (iP1 P9 I_c24_61 T_c24) = true := by decide +kernel
theorem w1_c24_61 : (iP2 P9 I_c24_61 T_c24).wf = true := by decide +kernel
theorem k1_c24_61 : check .leaf (iP2 P9 I_c24_61 T_c24) = true := by decide +kernel
theorem w2_c24_61 : (iP3 P9 I_c24_61 T_c24).wf = true := by decide +kernel
theorem k2_c24_61 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P9 I_c24_61 T_c24) = true := by decide +kernel
theorem w3_c24_61 : (iP4 P9 I_c24_61 T_c24).wf = true := by decide +kernel
theorem k3_c24_61 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_c24_61 T_c24) = true := by decide +kernel
theorem bx_c24_61 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_61.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_61.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_61 w0_c24_61 w1_c24_61 w2_c24_61 w3_c24_61 k0_c24_61 k1_c24_61 k2_c24_61 k3_c24_61 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_62 : Iv := ⟨(7/16), (15/32), (28083/50000), (12413/20000), (59161/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_c24_62 : okI P10 I_c24_62 = true := by decide +kernel
theorem w0_c24_62 : (iP1 P10 I_c24_62 T_c24).wf = true := by decide +kernel
theorem k0_c24_62 : check .leaf (iP1 P10 I_c24_62 T_c24) = true := by decide +kernel
theorem w1_c24_62 : (iP2 P10 I_c24_62 T_c24).wf = true := by decide +kernel
theorem k1_c24_62 : check .leaf (iP2 P10 I_c24_62 T_c24) = true := by decide +kernel
theorem w2_c24_62 : (iP3 P10 I_c24_62 T_c24).wf = true := by decide +kernel
theorem k2_c24_62 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P10 I_c24_62 T_c24) = true := by decide +kernel
theorem w3_c24_62 : (iP4 P10 I_c24_62 T_c24).wf = true := by decide +kernel
theorem k3_c24_62 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P10 I_c24_62 T_c24) = true := by decide +kernel
theorem bx_c24_62 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_62.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_62.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_62 w0_c24_62 w1_c24_62 w2_c24_62 w3_c24_62 k0_c24_62 k1_c24_62 k2_c24_62 k3_c24_62 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_63 : Iv := ⟨(15/32), (1/2), (14057/25000), (15531/25000), (59221/100000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c24_63 : okI P9 I_c24_63 = true := by decide +kernel
theorem w0_c24_63 : (iP1 P9 I_c24_63 T_c24).wf = true := by decide +kernel
theorem k0_c24_63 : check .leaf (iP1 P9 I_c24_63 T_c24) = true := by decide +kernel
theorem w1_c24_63 : (iP2 P9 I_c24_63 T_c24).wf = true := by decide +kernel
theorem k1_c24_63 : check .leaf (iP2 P9 I_c24_63 T_c24) = true := by decide +kernel
theorem w2_c24_63 : (iP3 P9 I_c24_63 T_c24).wf = true := by decide +kernel
theorem k2_c24_63 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P9 I_c24_63 T_c24) = true := by decide +kernel
theorem w3_c24_63 : (iP4 P9 I_c24_63 T_c24).wf = true := by decide +kernel
theorem k3_c24_63 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_c24_63 T_c24) = true := by decide +kernel
theorem bx_c24_63 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_63.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_63.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_63 w0_c24_63 w1_c24_63 w2_c24_63 w3_c24_63 k0_c24_63 k1_c24_63 k2_c24_63 k3_c24_63 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_64 : Iv := ⟨(15/32), (1/2), (59189/100000), (32551/50000), (62191/100000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c24_64 : okI P10 I_c24_64 = true := by decide +kernel
theorem w0_c24_64 : (iP1 P10 I_c24_64 T_c24).wf = true := by decide +kernel
theorem k0_c24_64 : check .leaf (iP1 P10 I_c24_64 T_c24) = true := by decide +kernel
theorem w1_c24_64 : (iP2 P10 I_c24_64 T_c24).wf = true := by decide +kernel
theorem k1_c24_64 : check .leaf (iP2 P10 I_c24_64 T_c24) = true := by decide +kernel
theorem w2_c24_64 : (iP3 P10 I_c24_64 T_c24).wf = true := by decide +kernel
theorem k2_c24_64 : check (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) (iP3 P10 I_c24_64 T_c24) = true := by decide +kernel
theorem w3_c24_64 : (iP4 P10 I_c24_64 T_c24).wf = true := by decide +kernel
theorem k3_c24_64 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P10 I_c24_64 T_c24) = true := by decide +kernel
theorem bx_c24_64 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_64.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_64.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_64 w0_c24_64 w1_c24_64 w2_c24_64 w3_c24_64 k0_c24_64 k1_c24_64 k2_c24_64 k3_c24_64 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_65 : Iv := ⟨(7/16), (15/32), (29467/50000), (64861/100000), (61943/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_c24_65 : okI P7 I_c24_65 = true := by decide +kernel
theorem w0_c24_65 : (iP1 P7 I_c24_65 T_c24).wf = true := by decide +kernel
theorem k0_c24_65 : check .leaf (iP1 P7 I_c24_65 T_c24) = true := by decide +kernel
theorem w1_c24_65 : (iP2 P7 I_c24_65 T_c24).wf = true := by decide +kernel
theorem k1_c24_65 : check .leaf (iP2 P7 I_c24_65 T_c24) = true := by decide +kernel
theorem w2_c24_65 : (iP3 P7 I_c24_65 T_c24).wf = true := by decide +kernel
theorem k2_c24_65 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P7 I_c24_65 T_c24) = true := by decide +kernel
theorem w3_c24_65 : (iP4 P7 I_c24_65 T_c24).wf = true := by decide +kernel
theorem k3_c24_65 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P7 I_c24_65 T_c24) = true := by decide +kernel
theorem bx_c24_65 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_65.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_65.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_65 w0_c24_65 w1_c24_65 w2_c24_65 w3_c24_65 k0_c24_65 k1_c24_65 k2_c24_65 k3_c24_65 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_66 : Iv := ⟨(7/16), (15/32), (15407/25000), (3379/5000), (1293/2000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_c24_66 : okI P8 I_c24_66 = true := by decide +kernel
theorem w0_c24_66 : (iP1 P8 I_c24_66 T_c24).wf = true := by decide +kernel
theorem k0_c24_66 : check .leaf (iP1 P8 I_c24_66 T_c24) = true := by decide +kernel
theorem w1_c24_66 : (iP2 P8 I_c24_66 T_c24).wf = true := by decide +kernel
theorem k1_c24_66 : check .leaf (iP2 P8 I_c24_66 T_c24) = true := by decide +kernel
theorem w2_c24_66 : (iP3 P8 I_c24_66 T_c24).wf = true := by decide +kernel
theorem k2_c24_66 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P8 I_c24_66 T_c24) = true := by decide +kernel
theorem w3_c24_66 : (iP4 P8 I_c24_66 T_c24).wf = true := by decide +kernel
theorem k3_c24_66 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P8 I_c24_66 T_c24) = true := by decide +kernel
theorem bx_c24_66 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_66.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_66.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_66 w0_c24_66 w1_c24_66 w2_c24_66 w3_c24_66 k0_c24_66 k1_c24_66 k2_c24_66 k3_c24_66 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_67 : Iv := ⟨(15/32), (1/2), (12413/20000), (67993/100000), (32537/50000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_c24_67 : okI P7 I_c24_67 = true := by decide +kernel
theorem w0_c24_67 : (iP1 P7 I_c24_67 T_c24).wf = true := by decide +kernel
theorem k0_c24_67 : check .leaf (iP1 P7 I_c24_67 T_c24) = true := by decide +kernel
theorem w1_c24_67 : (iP2 P7 I_c24_67 T_c24).wf = true := by decide +kernel
theorem k1_c24_67 : check .leaf (iP2 P7 I_c24_67 T_c24) = true := by decide +kernel
theorem w2_c24_67 : (iP3 P7 I_c24_67 T_c24).wf = true := by decide +kernel
theorem k2_c24_67 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P7 I_c24_67 T_c24) = true := by decide +kernel
theorem w3_c24_67 : (iP4 P7 I_c24_67 T_c24).wf = true := by decide +kernel
theorem k3_c24_67 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_c24_67 T_c24) = true := by decide +kernel
theorem bx_c24_67 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_67.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_67.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_67 w0_c24_67 w1_c24_67 w2_c24_67 w3_c24_67 k0_c24_67 k1_c24_67 k2_c24_67 k3_c24_67 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_68 : Iv := ⟨(15/32), (31/64), (64861/100000), (13841/20000), (33529/50000), (75769/100000), (7249/10000), (14823/20000), (61/128)⟩
theorem ok_c24_68 : okI P8 I_c24_68 = true := by decide +kernel
theorem w0_c24_68 : (iP1 P8 I_c24_68 T_c24).wf = true := by decide +kernel
theorem k0_c24_68 : check .leaf (iP1 P8 I_c24_68 T_c24) = true := by decide +kernel
theorem w1_c24_68 : (iP2 P8 I_c24_68 T_c24).wf = true := by decide +kernel
theorem k1_c24_68 : check .leaf (iP2 P8 I_c24_68 T_c24) = true := by decide +kernel
theorem w2_c24_68 : (iP3 P8 I_c24_68 T_c24).wf = true := by decide +kernel
theorem k2_c24_68 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P8 I_c24_68 T_c24) = true := by decide +kernel
theorem w3_c24_68 : (iP4 P8 I_c24_68 T_c24).wf = true := by decide +kernel
theorem k3_c24_68 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_c24_68 T_c24) = true := by decide +kernel
theorem bx_c24_68 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_68.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_68.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_68 w0_c24_68 w1_c24_68 w2_c24_68 w3_c24_68 k0_c24_68 k1_c24_68 k2_c24_68 k3_c24_68 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_69 : Iv := ⟨(31/64), (1/2), (66439/100000), (70803/100000), (34323/50000), (7249/10000), (13863/20000), (70889/100000), (63/128)⟩
theorem ok_c24_69 : okI P8 I_c24_69 = true := by decide +kernel
theorem w0_c24_69 : (iP1 P8 I_c24_69 T_c24).wf = true := by decide +kernel
theorem k0_c24_69 : check .leaf (iP1 P8 I_c24_69 T_c24) = true := by decide +kernel
theorem w1_c24_69 : (iP2 P8 I_c24_69 T_c24).wf = true := by decide +kernel
theorem k1_c24_69 : check .leaf (iP2 P8 I_c24_69 T_c24) = true := by decide +kernel
theorem w2_c24_69 : (iP3 P8 I_c24_69 T_c24).wf = true := by decide +kernel
theorem k2_c24_69 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P8 I_c24_69 T_c24) = true := by decide +kernel
theorem w3_c24_69 : (iP4 P8 I_c24_69 T_c24).wf = true := by decide +kernel
theorem k3_c24_69 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_c24_69 T_c24) = true := by decide +kernel
theorem bx_c24_69 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_69.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_69.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_69 w0_c24_69 w1_c24_69 w2_c24_69 w3_c24_69 k0_c24_69 k1_c24_69 k2_c24_69 k3_c24_69 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_70 : Iv := ⟨(3/8), (13/32), (28619/50000), (32831/50000), (3077/5000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c24_70 : okI P3 I_c24_70 = true := by decide +kernel
theorem w0_c24_70 : (iP1 P3 I_c24_70 T_c24).wf = true := by decide +kernel
theorem k0_c24_70 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c24_70 T_c24) = true := by decide +kernel
theorem w1_c24_70 : (iP2 P3 I_c24_70 T_c24).wf = true := by decide +kernel
theorem k1_c24_70 : check .leaf (iP2 P3 I_c24_70 T_c24) = true := by decide +kernel
theorem w2_c24_70 : (iP3 P3 I_c24_70 T_c24).wf = true := by decide +kernel
theorem k2_c24_70 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c24_70 T_c24) = true := by decide +kernel
theorem w3_c24_70 : (iP4 P3 I_c24_70 T_c24).wf = true := by decide +kernel
theorem k3_c24_70 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P3 I_c24_70 T_c24) = true := by decide +kernel
theorem bx_c24_70 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_70.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_70.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_70 w0_c24_70 w1_c24_70 w2_c24_70 w3_c24_70 k0_c24_70 k1_c24_70 k2_c24_70 k3_c24_70 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
