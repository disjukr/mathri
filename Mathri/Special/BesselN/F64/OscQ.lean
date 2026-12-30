/-
The rounding errors of the rest of `geoO` (`Mathri.Special.BesselN.F64.OscFn`): `z = t²` (`z_ok`) and `q = -1/3 + z(1/5 + z·p)` (`q_ok`) as pairs, against the
value of the polynomial `p` as computed (`pA_ok` bounds its error).
-/
module

public import Mathri.Special.BesselN.F64.OscVal
public import Mathri.Special.BesselN.F64.PairErr
import Mathri.F64.TwoSum
import Mathri.F64.EFT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- **`z`**, in proportion to it. -/
theorem z_ok (b : Bool) {T : Binary64 × Binary64} {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 57736 / 100000)
    (h : Pb T t (t * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 140) (t / 2 ^ 51 + 1 / 2 ^ 140) (t / 2 ^ 94 + 1 / 2 ^ 140)) :
    Pb (oZ b T) (t ^ 2) (t ^ 2 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) (t ^ 2 / 2 ^ 53 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) (t ^ 2 / 2 ^ 90 + 1 / 2 ^ 135) := by
  obtain ⟨z, hz⟩ : ∃ z, z = t ^ 2 := ⟨_, rfl⟩
  have z0 : 0 < z := hz ▸ by positivity
  have z1 : z ≤ 1 := by rw [hz]; exact pow_le_one₀ t0.le (by linarith only [t1])
  have m := h.mdd b h (by norm_num; linarith only [t1]) (by norm_num; linarith only [t1]) (by norm_num; linarith only [t1]) (by norm_num; linarith only [t1])
  have m := m.mono (H' := z * (1 + 1 / 2 ^ 38) + 1 / 2 ^ 138) (L' := z / 2 ^ 48 + 1 / 2 ^ 138) (e' := z / 2 ^ 92 + 1 / 2 ^ 138)
    (by ring_nf; rw [← hz]; norm_num; linarith only [t1, t0, z0, z1]) (by ring_nf; rw [← hz]; norm_num; linarith only [t1, t0, z0, z1])
    (by ring_nf; rw [← hz]; norm_num; linarith only [t1, t0, z0, z1])
  rw [show t * t = z by rw [hz]; ring] at m
  have w := m.nrm2 (S := z * (1 + 1 / 2 ^ 90) + 1 / 2 ^ 138) (by norm_num; linarith only [z1]) (by norm_num; linarith only [z1]) (by rw [abs_of_pos z0]; linarith only [z0])
  rw [← hz]
  exact w.mono (by norm_num; linarith only [z0, z1]) (by norm_num; linarith only [z0, z1]) (by norm_num; linarith only [z0, z1])

private theorem c5 : Pb (word 0x3fc999999999999a, word 0xbc6999999999999a) (1 / 5) (21 / 100) (1 / 2 ^ 55) (1 / 2 ^ 105) := by
  have a := of_decodes (w := 0x3fc999999999999a) (q := mkRat 0x1999999999999a (2 ^ 55)) (by decide +kernel)
  have c := of_decodes (w := 0xbc6999999999999a) (q := mkRat (-0x1999999999999a) (2 ^ 109)) (by decide +kernel)
  have va : val (word 0x3fc999999999999a) = 0x1999999999999a / 2 ^ 55 := a.2.trans (by norm_num [Rat.mkRat_eq_div])
  have vc : val (word 0xbc6999999999999a) = -0x1999999999999a / 2 ^ 109 := c.2.trans (by norm_num [Rat.mkRat_eq_div])
  refine ⟨a.1, c.1, ?_, ?_, ?_⟩ <;> simp only [va, vc] <;> rw [abs_le] <;> constructor <;> norm_num

private theorem c3 : Pb (word 0xbfd5555555555555, word 0xbc75555555555555) (-1 / 3) (34 / 100) (1 / 2 ^ 55) (1 / 2 ^ 105) := by
  have a := of_decodes (w := 0xbfd5555555555555) (q := mkRat (-0x15555555555555) (2 ^ 54)) (by decide +kernel)
  have c := of_decodes (w := 0xbc75555555555555) (q := mkRat (-0x15555555555555) (2 ^ 108)) (by decide +kernel)
  have va : val (word 0xbfd5555555555555) = -0x15555555555555 / 2 ^ 54 := a.2.trans (by norm_num [Rat.mkRat_eq_div])
  have vc : val (word 0xbc75555555555555) = -0x15555555555555 / 2 ^ 108 := c.2.trans (by norm_num [Rat.mkRat_eq_div])
  refine ⟨a.1, c.1, ?_, ?_, ?_⟩ <;> simp only [va, vc] <;> rw [abs_le] <;> constructor <;> norm_num

/-- **`q`.** -/
theorem q_ok (b : Bool) {Z : Binary64 × Binary64} {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 33335 / 100000) (h : Pb Z z (34 / 100) (1 / 2 ^ 54) (1 / 2 ^ 91))
    (fp : Fin64 (oP b Z)) (hp : |val (oP b Z)| ≤ 26 / 100) :
    Pb (oQ b Z) (-1 / 3 + z * (1 / 5 + z * val (oP b Z))) (45 / 100) (1 / 2 ^ 53) (1 / 2 ^ 91) ∧ -1 / 3 ≤ -1 / 3 + z * (1 / 5 + z * val (oP b Z)) ∧ -1 / 3 + z * (1 / 5 + z * val (oP b Z)) ≤ -1 / 5 := by
  obtain ⟨P, hP⟩ : ∃ P, P = val (oP b Z) := ⟨_, rfl⟩
  have p := abs_le.1 hp
  rw [← hP] at p ⊢
  have zp1 : z * P ≤ 33335 / 100000 * (26 / 100) := (mul_le_mul_of_nonneg_left p.2 z0).trans (mul_le_mul_of_nonneg_right z1 (by norm_num))
  have zp0 : -(33335 / 100000 * (26 / 100)) ≤ z * P := by
    have := (mul_le_mul_of_nonneg_left p.1 z0); linarith only [this, z1]
  have m := (h.mds b fp hp (by norm_num) (by norm_num) (by norm_num)).mono (H' := 9 / 100) (L' := 1 / 2 ^ 55) (e' := 1 / 2 ^ 92) (by norm_num) (by norm_num) (by norm_num)
  rw [← hP] at m
  have a := c5.addP m (S := 31 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((abs_add_le _ _).trans ((add_le_add c5.h m.h).trans (by norm_num))) (by norm_num)
  have a := a.nrm2 (S := 30 / 100) (by norm_num) (by norm_num) (by
    have : |1 / 5 + z * P| ≤ 29 / 100 := abs_le.2 ⟨by linarith only [zp0], by linarith only [zp1]⟩
    exact (add_le_add this le_rfl).trans (by norm_num))
  have a := a.mono (H' := 31 / 100) (L' := 1 / 2 ^ 54) (e' := 1 / 2 ^ 91) (by norm_num) (by norm_num) (by norm_num)
  have y0 : 0 ≤ z * (1 / 5 + z * P) := mul_nonneg z0 (by linarith only [zp0])
  have y1 : z * (1 / 5 + z * P) ≤ 1 / 3 - 1 / 5 := by
    have := mul_le_mul_of_nonneg_left (show 1 / 5 + z * P ≤ 29 / 100 by linarith only [zp1]) z0
    linarith only [this, z1]
  have k := (h.mdd b a (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono (H' := 11 / 100) (L' := 1 / 2 ^ 54) (e' := 3 / 4 / 2 ^ 91) (by norm_num) (by norm_num) (by norm_num)
  have c := c3.addP k (S := 45 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((abs_add_le _ _).trans ((add_le_add c3.h k.h).trans (by norm_num))) (by norm_num)
  have c := c.nrm2 (S := 34 / 100) (by norm_num) (by norm_num) (by
    have : |-1 / 3 + z * (1 / 5 + z * P)| ≤ 1 / 3 := abs_le.2 ⟨by linarith only [y0], by linarith only [y1]⟩
    exact (add_le_add this le_rfl).trans (by norm_num))
  exact ⟨c.mono (by norm_num) (by norm_num) (by norm_num), by linarith only [y0], by linarith only [y1]⟩

end Mathri.Special.BesselN.F64
