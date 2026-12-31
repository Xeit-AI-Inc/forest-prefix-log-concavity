import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 5

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 561 search nodes. -/
theorem piece12 : loopN (df chkTree 12) 12 5 1209018056149790439571457 1 1 (items.drop 3) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece17 : loopN (df chkTree 11) 9 8 316936829329778534990406483969 4295098369 467 (items.drop 1) = true := by
  decide +kernel

/-- 698 search nodes. -/
theorem piece64 : loopN (df chkTree 14) 14 3 281487861809153 1 4 (items.drop 24) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece100 : loopN (df chkTree 14) 11 6 55343047022435762177 4295163905 157 (items.drop 4) = true := by
  decide +kernel

/-- 471 search nodes. -/
theorem piece115 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 15) = true := by
  decide +kernel

/-- 459 search nodes. -/
theorem piece124 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 24) = true := by
  decide +kernel

/-- 457 search nodes. -/
theorem piece126 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 26) = true := by
  decide +kernel

/-- 453 search nodes. -/
theorem piece130 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 30) = true := by
  decide +kernel

/-- 449 search nodes. -/
theorem piece134 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 34) = true := by
  decide +kernel

/-- 626 search nodes. -/
theorem piece138 : loopN (df chkTree 15) 15 2 4295098369 1 4 (items.drop 42) = true := by
  decide +kernel

/-- 498 search nodes. -/
theorem piece188 : loopN (df chkTree 15) 13 4 281492156841985 131073 1 (items.drop 6) = true := by
  decide +kernel

/-- 660 search nodes. -/
theorem piece193 : loopN (df chkTree 15) 13 4 281492156841985 131073 11 (items.drop 21) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece219 : loopN (df chkTree 15) 12 5 18447870003681492993 281487861809153 280 (items.drop 14) = true := by
  decide +kernel

/-- 463 search nodes. -/
theorem piece233 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 20) = true := by
  decide +kernel

/-- 443 search nodes. -/
theorem piece253 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 40) = true := by
  decide +kernel

/-- 434 search nodes. -/
theorem piece262 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 49) = true := by
  decide +kernel

/-- 427 search nodes. -/
theorem piece269 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 56) = true := by
  decide +kernel

/-- 418 search nodes. -/
theorem piece278 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 65) = true := by
  decide +kernel

/-- 415 search nodes. -/
theorem piece281 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 68) = true := by
  decide +kernel

/-- 628 search nodes. -/
theorem piece297 : loopN (df chkTree 16) 16 1 65537 1 3 (items.drop 84) = true := by
  decide +kernel

/-- 655 search nodes. -/
theorem piece304 : loopN (df chkTree 16) 16 1 65537 1 10 (items.drop 130) = true := by
  decide +kernel

/-- 37 search nodes. -/
theorem piece317 : loopN (df chkTree 14) 10 7 73791479967480479745 18447869999386460161 37 (items.drop 445) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece334 : loopN (df chkTree 15) 12 5 562980018520065 281487861809153 1 (items.drop 3) = true := by
  decide +kernel

/-- 468 search nodes. -/
theorem piece355 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 16) = true := by
  decide +kernel

/-- 600 search nodes. -/
theorem piece385 : loopN (df chkTree 16) 15 2 131073 65537 5 (items.drop 78) = true := by
  decide +kernel

/-- 683 search nodes. -/
theorem piece390 : loopN (df chkTree 15) 11 6 18448432970814849025 562971428519937 10 (items.drop 3) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece411 : loopN (df chkTree 16) 14 3 4295163905 131073 35 (items.drop 49) = true := by
  decide +kernel

/-- 534 search nodes. -/
theorem piece429 : loopN (df chkTree 16) 14 3 4295163905 4295098369 3 (items.drop 21) = true := by
  decide +kernel

/-- 570 search nodes. -/
theorem piece440 : loopN (df chkTree 16) 13 4 12885164033 4295163905 3 (items.drop 9) = true := by
  decide +kernel

/-- 498 search nodes. -/
theorem piece455 : loopN (df chkTree 16) 13 4 281487861874689 4295163905 1 (items.drop 6) = true := by
  decide +kernel

/-- 5 search nodes. -/
theorem piece469 : loopN (df chkTree 16) 13 4 281487861874689 281487861809153 5 (items.drop 477) = true := by
  decide +kernel

/-- 188 search nodes. -/
theorem piece483 : loopN (df chkTree 16) 12 5 562975723552769 562971428519937 188 (items.drop 294) = true := by
  decide +kernel

/-- 403 search nodes. -/
theorem piece551 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 80) = true := by
  decide +kernel

/-- 398 search nodes. -/
theorem piece556 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 85) = true := by
  decide +kernel

/-- 383 search nodes. -/
theorem piece571 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 100) = true := by
  decide +kernel

/-- 366 search nodes. -/
theorem piece588 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 117) = true := by
  decide +kernel

/-- 351 search nodes. -/
theorem piece603 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 132) = true := by
  decide +kernel

/-- 675 search nodes. -/
theorem piece610 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 145) = true := by
  decide +kernel

/-- 647 search nodes. -/
theorem piece617 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 159) = true := by
  decide +kernel

/-- 611 search nodes. -/
theorem piece626 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 177) = true := by
  decide +kernel

end FPL.Sparse.Census
