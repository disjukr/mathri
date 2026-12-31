/-
The uniform path `x = a·λ(z/√a, 1/a)` for real numbers, one theorem for all the pieces of a row (`up_near`, `un_near`).
-/
module

public import Mathri.Special.GammaIncInv.UNear
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb FloatLib.Numerics Set

/-- Every check of a row. -/
def URow.Ok (r : URow) : Prop := r.ok = true ∧ ∀ S ∈ r.P :: r.Ps, S.ok r.un r.I r.C 39 = true

/-- `Q(a, x) = Φ(-z)`, `-1/50 ≤ z ≤ 71/5`: `x = a·R(z/√a, 1/a)` within `3/2^32`. -/
theorem up_near {r : URow} (h : r.Ok) (hu : r.un = false) {a w z x : ℝ} (ha : 1 ≤ a) (hw : |w| ≤ 2) (hi : 1 / a = (r.I.am + r.I.ah * w) / r.I.q1)
    (z0 : -(1 / 50) ≤ z) (z1 : z ≤ 71 / 5) (hx : 0 < x) (hp : igammac a x = ndtr (-z)) {S : UP} (hS : S ∈ r.P :: r.Ps) (hη : z / √a ∈ Icc S.lo S.hi) :
    |x - a * S.R w (z / √a)| ≤ 3 / 2 ^ 32 * x := by
  have e : sg (!r.un) * -z / √a = z / √a := by simp [hu, sg]
  have k := URow.near h.1 h.2 ha hw hi (y := -z) (by linarith only [z1]) (by linarith only [z0]) hx (by simpa [hu, tl] using hp) hS (by rw [e]; exact hη)
  rw [e] at k; simpa [hu, lamU] using k

/-- `P(a, x) = Φ(z)`, `-71/5 ≤ z ≤ 1/50`: `x = a·R(z/√a, 1/a)^4` within `3/2^32`. -/
theorem un_near {r : URow} (h : r.Ok) (hu : r.un = true) {a w z x : ℝ} (ha : 1 ≤ a) (hw : |w| ≤ 2) (hi : 1 / a = (r.I.am + r.I.ah * w) / r.I.q1)
    (z0 : -(71 / 5) ≤ z) (z1 : z ≤ 1 / 50) (hx : 0 < x) (hp : igamma a x = ndtr z) {S : UP} (hS : S ∈ r.P :: r.Ps) (hη : z / √a ∈ Icc S.lo S.hi) :
    |x - a * S.R w (z / √a) ^ 4| ≤ 3 / 2 ^ 32 * x := by
  have e : sg (!r.un) * z / √a = z / √a := by simp [hu, sg]
  have k := URow.near h.1 h.2 ha hw hi (y := z) z0 z1 hx (by simpa [hu, tl] using hp) hS (by rw [e]; exact hη)
  rw [e] at k; simpa [hu, lamU] using k

theorem up_cover {r : URow} (h : r.Ok) (hu : r.un = false) {a w z : ℝ} (ha : 1 ≤ a) (hw : |w| ≤ 2) (hi : 1 / a = (r.I.am + r.I.ah * w) / r.I.q1)
    (z0 : -(1 / 50) ≤ z) (z1 : z ≤ 71 / 5) : ∃ S ∈ r.P :: r.Ps, z / √a ∈ Icc S.lo S.hi := by
  have k := URow.cover h.1 ha hw hi (y := -z) (by linarith only [z1]) (by linarith only [z0])
  simpa [hu, sg] using k

theorem un_cover {r : URow} (h : r.Ok) (hu : r.un = true) {a w z : ℝ} (ha : 1 ≤ a) (hw : |w| ≤ 2) (hi : 1 / a = (r.I.am + r.I.ah * w) / r.I.q1)
    (z0 : -(71 / 5) ≤ z) (z1 : z ≤ 1 / 50) : ∃ S ∈ r.P :: r.Ps, z / √a ∈ Icc S.lo S.hi := by
  have k := URow.cover h.1 ha hw hi (y := z) z0 z1
  simpa [hu, sg] using k

end Mathri.Special.GammaIncInv
