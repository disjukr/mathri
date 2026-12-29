/-
The strips of the oscillating form's certificate (`Strip`) by packed boxes.
-/
module

public import Mathri.Special.BesselJV.OscRes
public import Mathri.Special.BesselJV.BoxUnit
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.BesselJV

theorem Strip.unit {m r : ℕ} {S E : List ℤ} {M : List (List ℤ)} (h : bxU m 15 S E r M = true) : Strip r M 0 15 := fun _ _ a0 a1 b0 b1 => by
  push_cast at b0 b1
  exact bxU_spec h a0 a1 (by linarith only [b0]) (by linarith only [b1])

end Mathri.Special.BesselJV
