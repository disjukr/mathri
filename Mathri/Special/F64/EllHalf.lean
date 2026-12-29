/-
The last angle of the slow path of the incomplete elliptic integrals: `θ = 8·arctan T`, `T` from `tan(θ/2) = as/(U + C)` by two
halvings in pairs (`tHalf`, `thP`, `thP_near`).
-/
module

public import Mathri.Special.F64.EllAt8
public import Mathri.Special.F64.EllPoly
public import Mathri.Special.F64.DqDiv
public import Mathri.Special.F64.EllFast
public import Mathri.Special.F64.EllStep
public import Mathri.Special.Real.EllGaussRatio
import Mathri.Special.F64.Plain
import Mathri.Real.Atan
import Mathri.Real.ArcTiny
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real _root_.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {K t X : ℝ} {p q : Pair} {n : ℕ}

/-- **The last angle**, `|θ̂ - θ| ≤ 0.23·2^-53·θ`. -/
theorem thP_near (b : Bool) {ps pa pU pC : Pair} {s a B U V C : ℝ} (z : GSt s a B U V C) (hs : Prn 0 62 ps s) (ha : Prn (2 ^ 26) 28 pa a) (hU : Prn (2 ^ 26) 28 pU U)
    (hC : Pr (2 ^ 26) 62 pC C) (a0 : 1 / 16 ≤ a) (U1 : U ≤ 9 / 8) :
    Fin64 (thP b ps pa pU pC).1 ∧ Fin64 (thP b ps pa pU pC).2 ∧ |val (thP b ps pa pU pC).1 + val (thP b ps pa pU pC).2 - gAng s a U| ≤ 23 / 100 / 2 ^ 53 * gAng s a U ∧
      |val (thP b ps pa pU pC).2| ≤ 1 / 2 ^ 50 * gAng s a U ∧ 0 < gAng s a U := by
  have C0 := hC.pos
  have s0 := hs.pos
  have U0 := z.U0
  have D0 : 0 < U + C := by linarith only [U0, C0]
  have SU : a * s ≤ U := by have := z.sin_le; rwa [div_le_one U0] at this
  have as : a * s ≤ 9 / 8 := SU.trans U1
  have D3 : U + C ≤ 9 / 4 := by linarith only [U1, z.CU]
  have t1 : a * s / (U + C) ≤ 1 := by rw [div_le_one D0]; linarith only [SU, C0]
  have m := ha.toPr.mul b hs.toPr (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by linarith only [as])
  have d := hU.toPr.ad2 hC (by norm_num) (by norm_num) (by linarith only [D3])
  have q := Pr.div b m d (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [t1])
  have q := q.low (m := 68) (by
    rw [le_div_iff₀ D0]
    have e := mul_le_mul a0 hs.lo (by positivity) (by linarith only [a0])
    refine le_trans ?_ e
    have := mul_le_mul_of_nonneg_left D3 (show (0 : ℝ) ≤ 1 / 2 ^ 68 by positivity)
    exact this.trans (by norm_num))
  have q := q.nrm (by norm_num) (by norm_num)
  have h1 := tHalf_pr b q (by norm_num) (by norm_num) (by norm_num) t1
  have t0 := q.pos
  obtain ⟨e1, p1, l1⟩ := arctan_halve t0.le
  have b1 := half_le (c := 4143 / 10000) t0.le (by norm_num) (by norm_num; linarith only [t1])
  have h2 := tHalf_pr b h1 (by norm_num) (by norm_num) (by norm_num) (by linarith only [b1])
  obtain ⟨e2, p2, l2⟩ := arctan_halve p1
  have b2 := half_le (c := 199 / 1000) p1 (by norm_num) (by norm_num; linarith only [b1])
  obtain ⟨g1, g2, g3, g4, g5⟩ := at8_near b h2 (by norm_num) (by norm_num) b2
  have e : gAng s a U = 8 * arctan (a * s / (U + C) / (1 + √(1 + (a * s / (U + C)) ^ 2)) / (1 + √(1 + (a * s / (U + C) / (1 + √(1 + (a * s / (U + C)) ^ 2))) ^ 2))) := by
    rw [z.ang_half C0, e1, e2]; ring
  rw [← e] at g3 g4
  exact ⟨g1, g2, g3, g4, by rw [e]; linarith only [g5]⟩

end Mathri.Special.F64
