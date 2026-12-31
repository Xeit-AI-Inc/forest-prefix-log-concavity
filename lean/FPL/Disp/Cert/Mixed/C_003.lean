import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 003

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1a_55 : Iv := ⟨(9/32), (19/64), (41613/100000), (1193/2500), (22357/50000), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_c1a_55 : okI P6 I_c1a_55 = true := by decide +kernel
theorem w0_c1a_55 : (iP1 P6 I_c1a_55 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_55 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1a_55 T_c1a) = true := by decide +kernel
theorem w1_c1a_55 : (iP2 P6 I_c1a_55 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_55 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1a_55 T_c1a) = true := by decide +kernel
theorem w2_c1a_55 : (iP3 P6 I_c1a_55 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_55 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 0 .leaf .leaf) (.cut 0 .leaf .leaf))))) .leaf) .leaf) (iP3 P6 I_c1a_55 T_c1a) = true := by decide +kernel
theorem w3_c1a_55 : (iP4 P6 I_c1a_55 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_55 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P6 I_c1a_55 T_c1a) = true := by decide +kernel
theorem bx_c1a_55 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_55.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_55.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_55 w0_c1a_55 w1_c1a_55 w2_c1a_55 w3_c1a_55 k0_c1a_55 k1_c1a_55 k2_c1a_55 k3_c1a_55 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_56 : Iv := ⟨(19/64), (5/16), (43487/100000), (9507/20000), (45533/100000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_c1a_56 : okI P7 I_c1a_56 = true := by decide +kernel
theorem w0_c1a_56 : (iP1 P7 I_c1a_56 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_56 : check (.cut 2 .leaf .leaf) (iP1 P7 I_c1a_56 T_c1a) = true := by decide +kernel
theorem w1_c1a_56 : (iP2 P7 I_c1a_56 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_56 : check (.cut 2 .leaf .leaf) (iP2 P7 I_c1a_56 T_c1a) = true := by decide +kernel
theorem w2_c1a_56 : (iP3 P7 I_c1a_56 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_56 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_56 T_c1a) = true := by decide +kernel
theorem w3_c1a_56 : (iP4 P7 I_c1a_56 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_56 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_56 T_c1a) = true := by decide +kernel
theorem bx_c1a_56 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_56.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_56.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_56 w0_c1a_56 w1_c1a_56 w2_c1a_56 w3_c1a_56 k0_c1a_56 k1_c1a_56 k2_c1a_56 k3_c1a_56 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_57 : Iv := ⟨(19/64), (5/16), (22813/50000), (49697/100000), (11921/25000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_c1a_57 : okI P8 I_c1a_57 = true := by decide +kernel
theorem w0_c1a_57 : (iP1 P8 I_c1a_57 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_57 : check (.cut 2 .leaf .leaf) (iP1 P8 I_c1a_57 T_c1a) = true := by decide +kernel
theorem w1_c1a_57 : (iP2 P8 I_c1a_57 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_57 : check (.cut 2 .leaf .leaf) (iP2 P8 I_c1a_57 T_c1a) = true := by decide +kernel
theorem w2_c1a_57 : (iP3 P8 I_c1a_57 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_57 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P8 I_c1a_57 T_c1a) = true := by decide +kernel
theorem w3_c1a_57 : (iP4 P8 I_c1a_57 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_57 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P8 I_c1a_57 T_c1a) = true := by decide +kernel
theorem bx_c1a_57 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_57.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_57.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_57 w0_c1a_57 w1_c1a_57 w2_c1a_57 w3_c1a_57 k0_c1a_57 k1_c1a_57 k2_c1a_57 k3_c1a_57 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_58 : Iv := ⟨(5/16), (11/32), (20377/50000), (9301/20000), (5459/12500), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c1a_58 : okI P9 I_c1a_58 = true := by decide +kernel
theorem w0_c1a_58 : (iP1 P9 I_c1a_58 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_58 : check .leaf (iP1 P9 I_c1a_58 T_c1a) = true := by decide +kernel
theorem w1_c1a_58 : (iP2 P9 I_c1a_58 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_58 : check .leaf (iP2 P9 I_c1a_58 T_c1a) = true := by decide +kernel
theorem w2_c1a_58 : (iP3 P9 I_c1a_58 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_58 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P9 I_c1a_58 T_c1a) = true := by decide +kernel
theorem w3_c1a_58 : (iP4 P9 I_c1a_58 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_58 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_c1a_58 T_c1a) = true := by decide +kernel
theorem bx_c1a_58 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_58.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_58.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_58 w0_c1a_58 w1_c1a_58 w2_c1a_58 w3_c1a_58 k0_c1a_58 k1_c1a_58 k2_c1a_58 k3_c1a_58 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_59 : Iv := ⟨(5/16), (11/32), (21533/50000), (9781/20000), (4603/10000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c1a_59 : okI P10 I_c1a_59 = true := by decide +kernel
theorem w0_c1a_59 : (iP1 P10 I_c1a_59 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_59 : check .leaf (iP1 P10 I_c1a_59 T_c1a) = true := by decide +kernel
theorem w1_c1a_59 : (iP2 P10 I_c1a_59 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_59 : check .leaf (iP2 P10 I_c1a_59 T_c1a) = true := by decide +kernel
theorem w2_c1a_59 : (iP3 P10 I_c1a_59 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_59 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 .leaf .leaf)) (iP3 P10 I_c1a_59 T_c1a) = true := by decide +kernel
theorem w3_c1a_59 : (iP4 P10 I_c1a_59 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_59 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P10 I_c1a_59 T_c1a) = true := by decide +kernel
theorem bx_c1a_59 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_59.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_59.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_59 w0_c1a_59 w1_c1a_59 w2_c1a_59 w3_c1a_59 k0_c1a_59 k1_c1a_59 k2_c1a_59 k3_c1a_59 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_60 : Iv := ⟨(11/32), (3/8), (22023/50000), (4983/10000), (23491/50000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c1a_60 : okI P9 I_c1a_60 = true := by decide +kernel
theorem w0_c1a_60 : (iP1 P9 I_c1a_60 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_60 : check .leaf (iP1 P9 I_c1a_60 T_c1a) = true := by decide +kernel
theorem w1_c1a_60 : (iP2 P9 I_c1a_60 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_60 : check .leaf (iP2 P9 I_c1a_60 T_c1a) = true := by decide +kernel
theorem w2_c1a_60 : (iP3 P9 I_c1a_60 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_60 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) (iP3 P9 I_c1a_60 T_c1a) = true := by decide +kernel
theorem w3_c1a_60 : (iP4 P9 I_c1a_60 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_60 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_c1a_60 T_c1a) = true := by decide +kernel
theorem bx_c1a_60 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_60.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_60.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_60 w0_c1a_60 w1_c1a_60 w2_c1a_60 w3_c1a_60 k0_c1a_60 k1_c1a_60 k2_c1a_60 k3_c1a_60 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_61 : Iv := ⟨(11/32), (3/8), (9301/20000), (52361/100000), (49477/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c1a_61 : okI P10 I_c1a_61 = true := by decide +kernel
theorem w0_c1a_61 : (iP1 P10 I_c1a_61 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_61 : check .leaf (iP1 P10 I_c1a_61 T_c1a) = true := by decide +kernel
theorem w1_c1a_61 : (iP2 P10 I_c1a_61 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_61 : check .leaf (iP2 P10 I_c1a_61 T_c1a) = true := by decide +kernel
theorem w2_c1a_61 : (iP3 P10 I_c1a_61 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_61 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P10 I_c1a_61 T_c1a) = true := by decide +kernel
theorem w3_c1a_61 : (iP4 P10 I_c1a_61 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_61 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P10 I_c1a_61 T_c1a) = true := by decide +kernel
theorem bx_c1a_61 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_61.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_61.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_61 w0_c1a_61 w1_c1a_61 w2_c1a_61 w3_c1a_61 k0_c1a_61 k1_c1a_61 k2_c1a_61 k3_c1a_61 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_62 : Iv := ⟨(5/16), (21/64), (22663/50000), (49409/100000), (4739/10000), (29079/25000), (111437/100000), (22769/20000), (41/128)⟩
theorem ok_c1a_62 : okI P7 I_c1a_62 = true := by decide +kernel
theorem w0_c1a_62 : (iP1 P7 I_c1a_62 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_62 : check (.cut 2 .leaf .leaf) (iP1 P7 I_c1a_62 T_c1a) = true := by decide +kernel
theorem w1_c1a_62 : (iP2 P7 I_c1a_62 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_62 : check .leaf (iP2 P7 I_c1a_62 T_c1a) = true := by decide +kernel
theorem w2_c1a_62 : (iP3 P7 I_c1a_62 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_62 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_62 T_c1a) = true := by decide +kernel
theorem w3_c1a_62 : (iP4 P7 I_c1a_62 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_62 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_62 T_c1a) = true := by decide +kernel
theorem bx_c1a_62 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_62.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_62.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_62 w0_c1a_62 w1_c1a_62 w2_c1a_62 w3_c1a_62 k0_c1a_62 k1_c1a_62 k2_c1a_62 k3_c1a_62 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_63 : Iv := ⟨(5/16), (21/64), (9507/20000), (51637/100000), (6201/12500), (29079/25000), (111437/100000), (22769/20000), (41/128)⟩
theorem ok_c1a_63 : okI P8 I_c1a_63 = true := by decide +kernel
theorem w0_c1a_63 : (iP1 P8 I_c1a_63 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_63 : check (.cut 2 .leaf .leaf) (iP1 P8 I_c1a_63 T_c1a) = true := by decide +kernel
theorem w1_c1a_63 : (iP2 P8 I_c1a_63 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_63 : check (.cut 2 .leaf .leaf) (iP2 P8 I_c1a_63 T_c1a) = true := by decide +kernel
theorem w2_c1a_63 : (iP3 P8 I_c1a_63 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_63 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P8 I_c1a_63 T_c1a) = true := by decide +kernel
theorem w3_c1a_63 : (iP4 P8 I_c1a_63 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_63 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P8 I_c1a_63 T_c1a) = true := by decide +kernel
theorem bx_c1a_63 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_63.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_63.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_63 w0_c1a_63 w1_c1a_63 w2_c1a_63 w3_c1a_63 k0_c1a_63 k1_c1a_63 k2_c1a_63 k3_c1a_63 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_64 : Iv := ⟨(21/64), (11/32), (47131/100000), (51249/100000), (49213/100000), (111437/100000), (21357/20000), (54541/50000), (43/128)⟩
theorem ok_c1a_64 : okI P7 I_c1a_64 = true := by decide +kernel
theorem w0_c1a_64 : (iP1 P7 I_c1a_64 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_64 : check (.cut 2 .leaf .leaf) (iP1 P7 I_c1a_64 T_c1a) = true := by decide +kernel
theorem w1_c1a_64 : (iP2 P7 I_c1a_64 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_64 : check .leaf (iP2 P7 I_c1a_64 T_c1a) = true := by decide +kernel
theorem w2_c1a_64 : (iP3 P7 I_c1a_64 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_64 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_64 T_c1a) = true := by decide +kernel
theorem w3_c1a_64 : (iP4 P7 I_c1a_64 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_64 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_64 T_c1a) = true := by decide +kernel
theorem bx_c1a_64 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_64.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_64.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_64 w0_c1a_64 w1_c1a_64 w2_c1a_64 w3_c1a_64 k0_c1a_64 k1_c1a_64 k2_c1a_64 k3_c1a_64 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_65 : Iv := ⟨(21/64), (11/32), (49409/100000), (53539/100000), (51497/100000), (111437/100000), (21357/20000), (54541/50000), (43/128)⟩
theorem ok_c1a_65 : okI P8 I_c1a_65 = true := by decide +kernel
theorem w0_c1a_65 : (iP1 P8 I_c1a_65 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_65 : check (.cut 2 .leaf .leaf) (iP1 P8 I_c1a_65 T_c1a) = true := by decide +kernel
theorem w1_c1a_65 : (iP2 P8 I_c1a_65 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_65 : check .leaf (iP2 P8 I_c1a_65 T_c1a) = true := by decide +kernel
theorem w2_c1a_65 : (iP3 P8 I_c1a_65 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_65 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P8 I_c1a_65 T_c1a) = true := by decide +kernel
theorem w3_c1a_65 : (iP4 P8 I_c1a_65 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_65 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P8 I_c1a_65 T_c1a) = true := by decide +kernel
theorem bx_c1a_65 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_65.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_65.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_65 w0_c1a_65 w1_c1a_65 w2_c1a_65 w3_c1a_65 k0_c1a_65 k1_c1a_65 k2_c1a_65 k3_c1a_65 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_66 : Iv := ⟨(11/32), (23/64), (9781/20000), (10611/20000), (51003/100000), (21357/20000), (5117/5000), (13067/12500), (45/128)⟩
theorem ok_c1a_66 : okI P7 I_c1a_66 = true := by decide +kernel
theorem w0_c1a_66 : (iP1 P7 I_c1a_66 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_66 : check .leaf (iP1 P7 I_c1a_66 T_c1a) = true := by decide +kernel
theorem w1_c1a_66 : (iP2 P7 I_c1a_66 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_66 : check .leaf (iP2 P7 I_c1a_66 T_c1a) = true := by decide +kernel
theorem w2_c1a_66 : (iP3 P7 I_c1a_66 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_66 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_66 T_c1a) = true := by decide +kernel
theorem w3_c1a_66 : (iP4 P7 I_c1a_66 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_66 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_66 T_c1a) = true := by decide +kernel
theorem bx_c1a_66 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_66.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_66.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_66 w0_c1a_66 w1_c1a_66 w2_c1a_66 w3_c1a_66 k0_c1a_66 k1_c1a_66 k2_c1a_66 k3_c1a_66 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_67 : Iv := ⟨(23/64), (3/8), (6331/12500), (5483/10000), (26381/50000), (5117/5000), (24521/25000), (25047/25000), (47/128)⟩
theorem ok_c1a_67 : okI P7 I_c1a_67 = true := by decide +kernel
theorem w0_c1a_67 : (iP1 P7 I_c1a_67 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_67 : check .leaf (iP1 P7 I_c1a_67 T_c1a) = true := by decide +kernel
theorem w1_c1a_67 : (iP2 P7 I_c1a_67 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_67 : check .leaf (iP2 P7 I_c1a_67 T_c1a) = true := by decide +kernel
theorem w2_c1a_67 : (iP3 P7 I_c1a_67 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_67 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_67 T_c1a) = true := by decide +kernel
theorem w3_c1a_67 : (iP4 P7 I_c1a_67 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_67 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_67 T_c1a) = true := by decide +kernel
theorem bx_c1a_67 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_67.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_67.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_67 w0_c1a_67 w1_c1a_67 w2_c1a_67 w3_c1a_67 k0_c1a_67 k1_c1a_67 k2_c1a_67 k3_c1a_67 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_68 : Iv := ⟨(11/32), (23/64), (51249/100000), (27703/50000), (1067/2000), (21357/20000), (5117/5000), (13067/12500), (45/128)⟩
theorem ok_c1a_68 : okI P8 I_c1a_68 = true := by decide +kernel
theorem w0_c1a_68 : (iP1 P8 I_c1a_68 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_68 : check (.cut 2 .leaf .leaf) (iP1 P8 I_c1a_68 T_c1a) = true := by decide +kernel
theorem w1_c1a_68 : (iP2 P8 I_c1a_68 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_68 : check .leaf (iP2 P8 I_c1a_68 T_c1a) = true := by decide +kernel
theorem w2_c1a_68 : (iP3 P8 I_c1a_68 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_68 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P8 I_c1a_68 T_c1a) = true := by decide +kernel
theorem w3_c1a_68 : (iP4 P8 I_c1a_68 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_68 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_c1a_68 T_c1a) = true := by decide +kernel
theorem bx_c1a_68 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_68.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_68.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_68 w0_c1a_68 w1_c1a_68 w2_c1a_68 w3_c1a_68 k0_c1a_68 k1_c1a_68 k2_c1a_68 k3_c1a_68 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_69 : Iv := ⟨(23/64), (3/8), (10611/20000), (28619/50000), (5517/10000), (5117/5000), (24521/25000), (25047/25000), (47/128)⟩
theorem ok_c1a_69 : okI P8 I_c1a_69 = true := by decide +kernel
theorem w0_c1a_69 : (iP1 P8 I_c1a_69 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_69 : check (.cut 2 .leaf .leaf) (iP1 P8 I_c1a_69 T_c1a) = true := by decide +kernel
theorem w1_c1a_69 : (iP2 P8 I_c1a_69 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_69 : check .leaf (iP2 P8 I_c1a_69 T_c1a) = true := by decide +kernel
theorem w2_c1a_69 : (iP3 P8 I_c1a_69 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_69 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P8 I_c1a_69 T_c1a) = true := by decide +kernel
theorem w3_c1a_69 : (iP4 P8 I_c1a_69 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_69 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_c1a_69 T_c1a) = true := by decide +kernel
theorem bx_c1a_69 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_69.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_69.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_69 w0_c1a_69 w1_c1a_69 w2_c1a_69 w3_c1a_69 k0_c1a_69 k1_c1a_69 k2_c1a_69 k3_c1a_69 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_70 : Iv := ⟨(1/4), (17/64), (41541/100000), (47433/100000), (11133/25000), (13863/10000), (16571/12500), (4236/3125), (33/128)⟩
theorem ok_c1a_70 : okI P3 I_c1a_70 = true := by decide +kernel
theorem w0_c1a_70 : (iP1 P3 I_c1a_70 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_70 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1a_70 T_c1a) = true := by decide +kernel
theorem w1_c1a_70 : (iP2 P3 I_c1a_70 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_70 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1a_70 T_c1a) = true := by decide +kernel
theorem w2_c1a_70 : (iP3 P3 I_c1a_70 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_70 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) .leaf) .leaf) (iP3 P3 I_c1a_70 T_c1a) = true := by decide +kernel
theorem w3_c1a_70 : (iP4 P3 I_c1a_70 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_70 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P3 I_c1a_70 T_c1a) = true := by decide +kernel
theorem bx_c1a_70 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_70.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_70.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_70 w0_c1a_70 w1_c1a_70 w2_c1a_70 w3_c1a_70 k0_c1a_70 k1_c1a_70 k2_c1a_70 k3_c1a_70 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_71 : Iv := ⟨(17/64), (9/32), (43643/100000), (23843/50000), (22843/50000), (16571/12500), (31713/25000), (32417/25000), (35/128)⟩
theorem ok_c1a_71 : okI P11 I_c1a_71 = true := by decide +kernel
theorem w0_c1a_71 : (iP1 P11 I_c1a_71 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_71 : check (.cut 2 .leaf .leaf) (iP1 P11 I_c1a_71 T_c1a) = true := by decide +kernel
theorem w1_c1a_71 : (iP2 P11 I_c1a_71 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_71 : check (.cut 2 .leaf .leaf) (iP2 P11 I_c1a_71 T_c1a) = true := by decide +kernel
theorem w2_c1a_71 : (iP3 P11 I_c1a_71 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_71 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P11 I_c1a_71 T_c1a) = true := by decide +kernel
theorem w3_c1a_71 : (iP4 P11 I_c1a_71 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_71 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c1a_71 T_c1a) = true := by decide +kernel
theorem bx_c1a_71 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_71.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_71.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_71 w0_c1a_71 w1_c1a_71 w2_c1a_71 w3_c1a_71 k0_c1a_71 k1_c1a_71 k2_c1a_71 k3_c1a_71 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_72 : Iv := ⟨(17/64), (9/32), (11389/25000), (49631/100000), (1488/3125), (16571/12500), (31713/25000), (32417/25000), (35/128)⟩
theorem ok_c1a_72 : okI P12 I_c1a_72 = true := by decide +kernel
theorem w0_c1a_72 : (iP1 P12 I_c1a_72 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_72 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c1a_72 T_c1a) = true := by decide +kernel
theorem w1_c1a_72 : (iP2 P12 I_c1a_72 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_72 : check (.cut 2 .leaf .leaf) (iP2 P12 I_c1a_72 T_c1a) = true := by decide +kernel
theorem w2_c1a_72 : (iP3 P12 I_c1a_72 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_72 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P12 I_c1a_72 T_c1a) = true := by decide +kernel
theorem w3_c1a_72 : (iP4 P12 I_c1a_72 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_72 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P12 I_c1a_72 T_c1a) = true := by decide +kernel
theorem bx_c1a_72 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_72.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_72.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_72 w0_c1a_72 w1_c1a_72 w2_c1a_72 w3_c1a_72 k0_c1a_72 k1_c1a_72 k2_c1a_72 k3_c1a_72 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_73 : Iv := ⟨(1/4), (17/64), (22593/50000), (12319/25000), (47253/100000), (13863/10000), (16571/12500), (4236/3125), (33/128)⟩
theorem ok_c1a_73 : okI P13 I_c1a_73 = true := by decide +kernel
theorem w0_c1a_73 : (iP1 P13 I_c1a_73 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_73 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_c1a_73 T_c1a) = true := by decide +kernel
theorem w1_c1a_73 : (iP2 P13 I_c1a_73 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_73 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c1a_73 T_c1a) = true := by decide +kernel
theorem w2_c1a_73 : (iP3 P13 I_c1a_73 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_73 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP3 P13 I_c1a_73 T_c1a) = true := by decide +kernel
theorem w3_c1a_73 : (iP4 P13 I_c1a_73 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_73 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P13 I_c1a_73 T_c1a) = true := by decide +kernel
theorem bx_c1a_73 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_73.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_73.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_73 w0_c1a_73 w1_c1a_73 w2_c1a_73 w3_c1a_73 k0_c1a_73 k1_c1a_73 k2_c1a_73 k3_c1a_73 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_74 : Iv := ⟨(1/4), (17/64), (46961/100000), (10217/20000), (9809/20000), (13863/10000), (16571/12500), (4236/3125), (33/128)⟩
theorem ok_c1a_74 : okI P14 I_c1a_74 = true := by decide +kernel
theorem w0_c1a_74 : (iP1 P14 I_c1a_74 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_74 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_c1a_74 T_c1a) = true := by decide +kernel
theorem w1_c1a_74 : (iP2 P14 I_c1a_74 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_74 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_74 T_c1a) = true := by decide +kernel
theorem w2_c1a_74 : (iP3 P14 I_c1a_74 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_74 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P14 I_c1a_74 T_c1a) = true := by decide +kernel
theorem w3_c1a_74 : (iP4 P14 I_c1a_74 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_74 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P14 I_c1a_74 T_c1a) = true := by decide +kernel
theorem bx_c1a_74 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_74.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_74.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_74 w0_c1a_74 w1_c1a_74 w2_c1a_74 w3_c1a_74 k0_c1a_74 k1_c1a_74 k2_c1a_74 k3_c1a_74 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_75 : Iv := ⟨(17/64), (9/32), (47433/100000), (51539/100000), (12377/25000), (16571/12500), (31713/25000), (32417/25000), (35/128)⟩
theorem ok_c1a_75 : okI P13 I_c1a_75 = true := by decide +kernel
theorem w0_c1a_75 : (iP1 P13 I_c1a_75 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_75 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_c1a_75 T_c1a) = true := by decide +kernel
theorem w1_c1a_75 : (iP2 P13 I_c1a_75 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_75 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c1a_75 T_c1a) = true := by decide +kernel
theorem w2_c1a_75 : (iP3 P13 I_c1a_75 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_75 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 .leaf .leaf)) (iP3 P13 I_c1a_75 T_c1a) = true := by decide +kernel
theorem w3_c1a_75 : (iP4 P13 I_c1a_75 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_75 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P13 I_c1a_75 T_c1a) = true := by decide +kernel
theorem bx_c1a_75 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_75.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_75.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_75 w0_c1a_75 w1_c1a_75 w2_c1a_75 w3_c1a_75 k0_c1a_75 k1_c1a_75 k2_c1a_75 k3_c1a_75 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
