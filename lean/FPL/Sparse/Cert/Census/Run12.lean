import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 12

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 700 search nodes. -/
theorem piece45 : loopN (df chkTree 13) 11 6 1209036503738301964222465 131073 318 (items.drop 6) = true := by
  decide +kernel

/-- 158 search nodes. -/
theorem piece46 : loopN (df chkTree 13) 11 6 1209036503738301964222465 131073 158 (items.drop 324) = true := by
  decide +kernel

/-- 583 search nodes. -/
theorem piece51 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 6) = true := by
  decide +kernel

/-- 473 search nodes. -/
theorem piece55 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 10) = true := by
  decide +kernel

/-- 486 search nodes. -/
theorem piece112 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 12) = true := by
  decide +kernel

/-- 465 search nodes. -/
theorem piece118 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 18) = true := by
  decide +kernel

/-- 417 search nodes. -/
theorem piece149 : loopN (df chkTree 13) 10 7 147579582166520496129 281487861809153 417 (items.drop 65) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece151 : loopN (df chkTree 14) 12 5 1125934266908673 4295098369 1 (items.drop 3) = true := by
  decide +kernel

/-- 647 search nodes. -/
theorem piece153 : loopN (df chkTree 14) 12 5 1125934266908673 4295098369 7 (items.drop 7) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece157 : loopN (df chkTree 14) 11 6 36896021473749499905 8590131201 318 (items.drop 6) = true := by
  decide +kernel

/-- 616 search nodes. -/
theorem piece162 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 5) = true := by
  decide +kernel

/-- 511 search nodes. -/
theorem piece199 : loopN (df chkTree 15) 13 4 281492156841985 4295098369 1 (items.drop 5) = true := by
  decide +kernel

/-- 678 search nodes. -/
theorem piece201 : loopN (df chkTree 15) 13 4 281492156841985 4295098369 2 (items.drop 7) = true := by
  decide +kernel

/-- 461 search nodes. -/
theorem piece235 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 22) = true := by
  decide +kernel

/-- 456 search nodes. -/
theorem piece240 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 27) = true := by
  decide +kernel

/-- 454 search nodes. -/
theorem piece242 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 29) = true := by
  decide +kernel

/-- 448 search nodes. -/
theorem piece248 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 35) = true := by
  decide +kernel

/-- 412 search nodes. -/
theorem piece284 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 71) = true := by
  decide +kernel

/-- 663 search nodes. -/
theorem piece298 : loopN (df chkTree 16) 16 1 65537 1 6 (items.drop 87) = true := by
  decide +kernel

/-- 132 search nodes. -/
theorem piece315 : loopN (df chkTree 14) 10 7 73791479967480479745 562971428519937 132 (items.drop 350) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece326 : loopN (df chkTree 15) 13 4 17180131329 4295098369 445 (items.drop 32) = true := by
  decide +kernel

/-- 520 search nodes. -/
theorem piece347 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 8) = true := by
  decide +kernel

/-- 650 search nodes. -/
theorem piece383 : loopN (df chkTree 16) 15 2 131073 65537 5 (items.drop 68) = true := by
  decide +kernel

/-- 559 search nodes. -/
theorem piece391 : loopN (df chkTree 15) 11 6 18448432970814849025 562971428519937 469 (items.drop 13) = true := by
  decide +kernel

/-- 470 search nodes. -/
theorem piece401 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 13) = true := by
  decide +kernel

/-- 686 search nodes. -/
theorem piece410 : loopN (df chkTree 16) 14 3 4295163905 131073 13 (items.drop 36) = true := by
  decide +kernel

/-- 616 search nodes. -/
theorem piece416 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 5) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece478 : loopN (df chkTree 16) 12 5 562975723552769 281487861874689 135 (items.drop 12) = true := by
  decide +kernel

/-- 445 search nodes. -/
theorem piece509 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 38) = true := by
  decide +kernel

/-- 432 search nodes. -/
theorem piece522 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 51) = true := by
  decide +kernel

/-- 429 search nodes. -/
theorem piece525 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 54) = true := by
  decide +kernel

/-- 406 search nodes. -/
theorem piece548 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 77) = true := by
  decide +kernel

/-- 395 search nodes. -/
theorem piece559 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 88) = true := by
  decide +kernel

/-- 386 search nodes. -/
theorem piece568 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 97) = true := by
  decide +kernel

/-- 363 search nodes. -/
theorem piece591 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 120) = true := by
  decide +kernel

/-- 354 search nodes. -/
theorem piece600 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 129) = true := by
  decide +kernel

/-- 691 search nodes. -/
theorem piece606 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 137) = true := by
  decide +kernel

/-- 639 search nodes. -/
theorem piece619 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 163) = true := by
  decide +kernel

/-- 591 search nodes. -/
theorem piece631 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 187) = true := by
  decide +kernel

end FPL.Sparse.Census
