import FPL.Size.RayForm

namespace FPL.Size.Ray
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem cell13 (u : Bool) : check (rect true u 217 238 226 236) = true := by
  cases u <;> decide +kernel

theorem cell14 (u : Bool) : check (rect true u 217 238 236 271) = true := by
  cases u <;> decide +kernel

theorem cell15 (u : Bool) : check (rect true u 238 304 163 223) = true := by
  cases u <;> decide +kernel

theorem cell16 (u : Bool) : check (rect true u 238 304 223 271) = true := by
  cases u <;> decide +kernel

theorem cell17 (u : Bool) : check (rect true u 304 347 163 219) = true := by
  cases u <;> decide +kernel

theorem cell18 (u : Bool) : check (rect true u 304 347 219 271) = true := by
  cases u <;> decide +kernel

theorem cell19 (u : Bool) : check (rect true u 347 472 163 204) = true := by
  cases u <;> decide +kernel

theorem cell20 (u : Bool) : check (rect true u 347 472 204 271) = true := by
  cases u <;> decide +kernel

theorem cell21 (u : Bool) : check (rect true u 472 1000 163 271) = true := by
  cases u <;> decide +kernel

end FPL.Size.Ray
