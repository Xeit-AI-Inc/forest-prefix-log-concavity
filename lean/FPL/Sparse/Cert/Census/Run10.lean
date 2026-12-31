import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 10

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 158 search nodes. -/
theorem piece21 : loopN (df chkTree 12) 11 6 2418017664429581492682753 65537 158 (items.drop 324) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece36 : loopN (df chkTree 12) 10 7 4835998433400652074254337 4295098369 64 (items.drop 1) = true := by
  decide +kernel

/-- 470 search nodes. -/
theorem piece58 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 13) = true := by
  decide +kernel

/-- 525 search nodes. -/
theorem piece79 : loopN (df chkTree 14) 13 4 562971428519937 65537 1 (items.drop 4) = true := by
  decide +kernel

/-- 647 search nodes. -/
theorem piece92 : loopN (df chkTree 14) 12 5 18448151482953170945 131073 7 (items.drop 7) = true := by
  decide +kernel

/-- 480 search nodes. -/
theorem piece113 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 13) = true := by
  decide +kernel

/-- 458 search nodes. -/
theorem piece125 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 25) = true := by
  decide +kernel

/-- 452 search nodes. -/
theorem piece131 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 31) = true := by
  decide +kernel

/-- 450 search nodes. -/
theorem piece133 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 33) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece148 : loopN (df chkTree 13) 10 7 147579582166520496129 281487861809153 64 (items.drop 1) = true := by
  decide +kernel

/-- 683 search nodes. -/
theorem piece159 : loopN (df chkTree 14) 11 6 36896021473749499905 281487861809153 10 (items.drop 3) = true := by
  decide +kernel

/-- 650 search nodes. -/
theorem piece161 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 4) = true := by
  decide +kernel

/-- 132 search nodes. -/
theorem piece183 : loopN (df chkTree 14) 10 7 1209054951608292760551425 17180131329 132 (items.drop 350) = true := by
  decide +kernel

/-- 462 search nodes. -/
theorem piece234 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 21) = true := by
  decide +kernel

/-- 441 search nodes. -/
theorem piece255 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 42) = true := by
  decide +kernel

/-- 436 search nodes. -/
theorem piece260 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 47) = true := by
  decide +kernel

/-- 425 search nodes. -/
theorem piece271 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 58) = true := by
  decide +kernel

/-- 420 search nodes. -/
theorem piece276 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 63) = true := by
  decide +kernel

/-- 413 search nodes. -/
theorem piece283 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 70) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece314 : loopN (df chkTree 14) 10 7 73791479967480479745 562971428519937 348 (items.drop 2) = true := by
  decide +kernel

/-- 511 search nodes. -/
theorem piece319 : loopN (df chkTree 15) 13 4 17180131329 4295098369 1 (items.drop 5) = true := by
  decide +kernel

/-- 570 search nodes. -/
theorem piece322 : loopN (df chkTree 15) 13 4 17180131329 4295098369 3 (items.drop 9) = true := by
  decide +kernel

/-- 466 search nodes. -/
theorem piece356 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 17) = true := by
  decide +kernel

/-- 610 search nodes. -/
theorem piece375 : loopN (df chkTree 16) 15 2 131073 65537 2 (items.drop 36) = true := by
  decide +kernel

/-- 474 search nodes. -/
theorem piece397 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 9) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece450 : loopN (df chkTree 16) 13 4 12885164033 8590131201 3 (items.drop 12) = true := by
  decide +kernel

/-- 639 search nodes. -/
theorem piece459 : loopN (df chkTree 16) 13 4 281487861874689 4295163905 6 (items.drop 15) = true := by
  decide +kernel

/-- 660 search nodes. -/
theorem piece460 : loopN (df chkTree 16) 13 4 281487861874689 4295163905 11 (items.drop 21) = true := by
  decide +kernel

/-- 678 search nodes. -/
theorem piece463 : loopN (df chkTree 16) 13 4 281487861874689 281487861809153 2 (items.drop 7) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece468 : loopN (df chkTree 16) 13 4 281487861874689 281487861809153 445 (items.drop 32) = true := by
  decide +kernel

/-- 564 search nodes. -/
theorem piece473 : loopN (df chkTree 16) 12 5 281500746842113 17180131329 459 (items.drop 23) = true := by
  decide +kernel

/-- 697 search nodes. -/
theorem piece474 : loopN (df chkTree 16) 12 5 281500746842113 281492156841985 19 (items.drop 10) = true := by
  decide +kernel

/-- 405 search nodes. -/
theorem piece549 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 78) = true := by
  decide +kernel

/-- 396 search nodes. -/
theorem piece558 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 87) = true := by
  decide +kernel

/-- 385 search nodes. -/
theorem piece569 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 98) = true := by
  decide +kernel

/-- 364 search nodes. -/
theorem piece590 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 119) = true := by
  decide +kernel

/-- 353 search nodes. -/
theorem piece601 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 130) = true := by
  decide +kernel

/-- 619 search nodes. -/
theorem piece624 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 173) = true := by
  decide +kernel

/-- 599 search nodes. -/
theorem piece629 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 183) = true := by
  decide +kernel

end FPL.Sparse.Census
