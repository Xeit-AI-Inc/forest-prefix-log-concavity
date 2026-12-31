import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 1

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 700 search nodes. -/
theorem piece4 : loopN (df chkTree 10) 9 8 1030009635029527513285186289665 65537 467 (items.drop 1) = true := by
  decide +kernel

/-- 417 search nodes. -/
theorem piece10 : loopN (df chkTree 11) 10 7 158469623673721482285949583361 65537 417 (items.drop 65) = true := by
  decide +kernel

/-- 604 search nodes. -/
theorem piece13 : loopN (df chkTree 12) 12 5 1209018056149790439571457 1 3 (items.drop 4) = true := by
  decide +kernel

/-- 188 search nodes. -/
theorem piece16 : loopN (df chkTree 12) 12 5 1209018056149790439571457 1 188 (items.drop 294) = true := by
  decide +kernel

/-- 511 search nodes. -/
theorem piece27 : loopN (df chkTree 13) 13 4 18447869999386460161 1 1 (items.drop 5) = true := by
  decide +kernel

/-- 570 search nodes. -/
theorem piece30 : loopN (df chkTree 13) 13 4 18447869999386460161 1 3 (items.drop 9) = true := by
  decide +kernel

/-- 188 search nodes. -/
theorem piece43 : loopN (df chkTree 13) 12 5 36895458510911111169 65537 188 (items.drop 294) = true := by
  decide +kernel

/-- 621 search nodes. -/
theorem piece44 : loopN (df chkTree 13) 11 6 1209036503738301964222465 131073 4 (items.drop 2) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece77 : loopN (df chkTree 13) 10 7 2418054559325120975273985 281487861809153 442 (items.drop 3) = true := by
  decide +kernel

/-- 511 search nodes. -/
theorem piece80 : loopN (df chkTree 14) 13 4 562971428519937 65537 1 (items.drop 5) = true := by
  decide +kernel

/-- 472 search nodes. -/
theorem piece168 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 11) = true := by
  decide +kernel

/-- 639 search nodes. -/
theorem piece192 : loopN (df chkTree 15) 13 4 281492156841985 131073 6 (items.drop 15) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece196 : loopN (df chkTree 14) 10 7 1209054951608292760551425 18447869999386460161 442 (items.drop 3) = true := by
  decide +kernel

/-- 37 search nodes. -/
theorem piece197 : loopN (df chkTree 14) 10 7 1209054951608292760551425 18447869999386460161 37 (items.drop 445) = true := by
  decide +kernel

/-- 660 search nodes. -/
theorem piece205 : loopN (df chkTree 15) 13 4 281492156841985 4295098369 11 (items.drop 21) = true := by
  decide +kernel

/-- 401 search nodes. -/
theorem piece295 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 82) = true := by
  decide +kernel

/-- 498 search nodes. -/
theorem piece320 : loopN (df chkTree 15) 13 4 17180131329 4295098369 1 (items.drop 6) = true := by
  decide +kernel

/-- 678 search nodes. -/
theorem piece321 : loopN (df chkTree 15) 13 4 17180131329 4295098369 2 (items.drop 7) = true := by
  decide +kernel

/-- 5 search nodes. -/
theorem piece327 : loopN (df chkTree 15) 13 4 17180131329 4295098369 5 (items.drop 477) = true := by
  decide +kernel

/-- 604 search nodes. -/
theorem piece330 : loopN (df chkTree 15) 12 5 562980018520065 8590131201 3 (items.drop 4) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece343 : loopN (df chkTree 15) 11 6 36895458519501111297 281492156841985 318 (items.drop 6) = true := by
  decide +kernel

/-- 158 search nodes. -/
theorem piece344 : loopN (df chkTree 15) 11 6 36895458519501111297 281492156841985 158 (items.drop 324) = true := by
  decide +kernel

/-- 464 search nodes. -/
theorem piece358 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 19) = true := by
  decide +kernel

/-- 642 search nodes. -/
theorem piece376 : loopN (df chkTree 16) 15 2 131073 65537 4 (items.drop 38) = true := by
  decide +kernel

/-- 559 search nodes. -/
theorem piece414 : loopN (df chkTree 15) 11 6 18448432970814849025 18447869999386460161 469 (items.drop 13) = true := by
  decide +kernel

/-- 469 search nodes. -/
theorem piece425 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 14) = true := by
  decide +kernel

/-- 570 search nodes. -/
theorem piece449 : loopN (df chkTree 16) 13 4 12885164033 8590131201 3 (items.drop 9) = true := by
  decide +kernel

/-- 461 search nodes. -/
theorem piece493 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 22) = true := by
  decide +kernel

/-- 456 search nodes. -/
theorem piece498 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 27) = true := by
  decide +kernel

/-- 454 search nodes. -/
theorem piece500 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 29) = true := by
  decide +kernel

/-- 448 search nodes. -/
theorem piece506 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 35) = true := by
  decide +kernel

/-- 444 search nodes. -/
theorem piece510 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 39) = true := by
  decide +kernel

/-- 433 search nodes. -/
theorem piece521 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 50) = true := by
  decide +kernel

/-- 428 search nodes. -/
theorem piece526 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 55) = true := by
  decide +kernel

/-- 416 search nodes. -/
theorem piece538 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 67) = true := by
  decide +kernel

/-- 401 search nodes. -/
theorem piece553 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 82) = true := by
  decide +kernel

/-- 375 search nodes. -/
theorem piece579 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 108) = true := by
  decide +kernel

/-- 374 search nodes. -/
theorem piece580 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 109) = true := by
  decide +kernel

/-- 679 search nodes. -/
theorem piece609 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 143) = true := by
  decide +kernel

/-- 655 search nodes. -/
theorem piece615 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 155) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece636 : loopN (df chkTree 17) 17 0 1 1 131 (items.drop 197) = true := by
  decide +kernel

end FPL.Sparse.Census
