import FPL.Setting

/-!
# 7.2: the shape of a row

A table is a list of rows; a row is a record of rational numbers.  This file fixes the shape of a low row and holds no
data.  The low table is `FPL.Rows.Low.lowTable` (`FPL/Rows/Low/Table.lean`).

S is claimed, not established.
-/

namespace FPL

/-- A low row (activity below `1/4`): a rectangle `[qa,qb] × [Xa,Xb]` and the multipliers of the certificate. -/
structure LowRow where
  qa : ℚ
  qb : ℚ
  Xa : ℚ
  Xb : ℚ
  X0 : ℚ
  v : ℚ
  b : ℚ
  J : ℚ
  A : ℚ
  Λ : ℚ
  C : ℚ

end FPL
