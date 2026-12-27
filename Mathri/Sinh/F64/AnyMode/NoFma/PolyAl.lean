/-
For the error of `Mathri.Sinh.shaPoly` (`PolySpec`): the term `al·w/6`, with `w = ah² + a(a + ah)`.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.PolyFn
public import Mathri.F64.Mode
import Mathri.Sinh.F64.AnyMode.NoFma.PolyOps
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.NoFma Finset
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

open Poly

namespace Poly

/-- `al·w/6`, with `w = ah² + a(a + ah)`. -/
theorem al_spec (m : Mode) {a ah dl sh : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a)
    (h2 : val a ≤ 1 / 2) (fah : Fin64 ah) (ah0 : 0 ≤ val ah) (fal : Fin64 dl)
    (vl : val dl = val a - val ah) (al0 : 0 ≤ val a - val ah)
    (al1 : val a - val ah ≤ val a / 2 ^ 11) (fsh : Fin64 sh) (vsh : val sh = val ah * val ah) :
    let m2 := ExecFloat.Binary.mul (ExecFloat.Binary.mul dl (ExecFloat.Binary.add sh
      (ExecFloat.Binary.mul a (ExecFloat.Binary.add a ah m) m) m) m) (d64 wNfC6) m
    Fin64 m2 ∧ |val m2 - (val a - val ah) * (val ah * val ah + val a * (val a + val ah)) / 6| ≤
        7 * (1 / 2 ^ 52) * (val a * val a ^ 2) / 4000 ∧
      |val m2| ≤ 51 / 100 * (val a * val a ^ 2) / 2 ^ 11 := by
  intro m2'
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h1
  set A2 := val a ^ 2 with hA2
  clear_value A2
  have A0 : 0 ≤ A2 := hA2 ▸ sq_nonneg _
  have A1 : A2 ≤ 1 / 4 := by
    rw [hA2]; exact (pow_le_pow_left₀ ha0.le h2 2).trans (by norm_num)
  have Alo : 1 / 2 ^ 52 ≤ A2 := by
    rw [hA2]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) h1 2)
  have aA : 1 / 2 ^ 78 ≤ val a * A2 :=
    le_trans (by norm_num) (mul_le_mul h1 Alo (by positivity) ha0.le)
  have aA0 : 0 ≤ val a * A2 := le_trans (by positivity) aA
  have aA4 : val a * A2 ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left A1 ha0.le
    linarith only [this, h2]
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := big1
  have W0' : (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 := by positivity
  have tiny : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 := by norm_num
  obtain ⟨f6, v6⟩ := c6
  set al := val a - val ah with hal
  clear_value al
  have aha : val ah ≤ val a := by linarith only [al0, hal]
  have ahl : val a / 2 ≤ val ah := by linarith only [al1, hal, ha0]
  have ah20 : 0 ≤ val ah * val ah := mul_self_nonneg _
  have sm {r x : ℝ} (h : |r - x| ≤ 1001 / 1000 / 2 ^ 52 * |x| + 1 / 2 ^ 400)
      (hx : 1 / 2 ^ 200 ≤ x) : |r - x| ≤ 1002 / 1000 / 2 ^ 52 * x := by
    have x0 : 0 ≤ x := le_trans (by positivity) hx
    rw [abs_of_nonneg x0] at h
    have k : (1 : ℝ) / 2 ^ 400 ≤ 1 / 1000 / 2 ^ 52 * (1 / 2 ^ 200) := by norm_num
    have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 1 / 1000 / 2 ^ 52)
    linarith only [h, k, this]
  have apb0 : 0 ≤ val a + val ah := add_nonneg ha0.le ah0
  obtain ⟨fq1, eq1⟩ := add_op m ha fah (by rw [abs_of_nonneg apb0]; linarith only [aha, h2])
  set q1 := ExecFloat.Binary.add a ah m with hq1
  clear_value q1
  have eq1' := sm eq1 (le_trans (le_trans (by norm_num) h1) (le_add_of_nonneg_right ah0))
  have q1b := abs_le.1 eq1'
  have q10 : 0 ≤ val q1 := by
    have := mul_le_mul_of_nonneg_left (show (1002 / 1000 / 2 ^ 52 : ℝ) ≤ 1 by norm_num) apb0
    linarith only [q1b.1, this]
  have q1u : val q1 ≤ 2 * val a * (1 + 1002 / 1000 / 2 ^ 52) := by
    have := mul_le_mul_of_nonneg_right (show val a + val ah ≤ 2 * val a by linarith only [aha])
      (show (0 : ℝ) ≤ 1 + 1002 / 1000 / 2 ^ 52 by positivity)
    linarith only [q1b.2, this]
  have aq0 : 0 ≤ val a * val q1 := mul_nonneg ha0.le q10
  have aqu : val a * val q1 ≤ A2 * (2 * (1 + 1002 / 1000 / 2 ^ 52)) :=
    (mul_le_mul_of_nonneg_left q1u ha0.le).trans (le_of_eq (by rw [hA2]; ring))
  have aql : A2 ≤ val a * val q1 := by
    have k : val a ≤ val q1 := by
      have := mul_le_mul_of_nonneg_left (show (1002 / 1000 / 2 ^ 52 : ℝ) ≤ 1 / 4 by norm_num) apb0
      linarith only [q1b.1, this, ahl, ha0]
    have := mul_le_mul_of_nonneg_left k ha0.le
    rw [hA2, sq]; exact this
  obtain ⟨fq2, eq2⟩ := mul_op m ha fq1 (by
    rw [abs_of_nonneg aq0]
    have := mul_le_mul_of_nonneg_right A1
      (show (0 : ℝ) ≤ 2 * (1 + 1002 / 1000 / 2 ^ 52) by positivity)
    linarith only [aqu, this])
  set q2 := ExecFloat.Binary.mul a q1 m with hq2
  clear_value q2
  have eq2' := sm eq2 (le_trans (le_trans (by norm_num) Alo) aql)
  set W0 := val ah * val ah + val a * (val a + val ah) with hW0
  clear_value W0
  have W0u : W0 ≤ 3 * A2 := by
    have k1 := mul_le_mul aha aha ah0 ha0.le
    have k2 := mul_le_mul_of_nonneg_left (show val a + val ah ≤ 2 * val a by linarith only [aha])
      ha0.le
    rw [hA2]; linarith only [k1, k2, hW0]
  have W00 : 0 ≤ W0 := hW0 ▸ add_nonneg ah20 (mul_nonneg ha0.le apb0)
  -- `q2` within `2.01` roundings of `a (a + ah)`
  have q2e : |val q2 - val a * (val a + val ah)| ≤ 61 / 10 / 2 ^ 52 * A2 := by
    have k1 : |val a * val q1 - val a * (val a + val ah)| ≤
        1002 / 1000 / 2 ^ 52 * (2 * A2) := by
      rw [← mul_sub, abs_mul, abs_of_pos ha0]
      refine (mul_le_mul_of_nonneg_left eq1' ha0.le).trans ?_
      have := mul_le_mul_of_nonneg_left (show val a + val ah ≤ 2 * val a by linarith only [aha])
        (mul_nonneg ha0.le (by positivity : (0 : ℝ) ≤ 1002 / 1000 / 2 ^ 52))
      rw [hA2]; linarith only [this]
    have k2 : |val q2 - val a * val q1| ≤ 1002 / 1000 / 2 ^ 52 * (201 / 100 * A2) := by
      refine eq2'.trans (mul_le_mul_of_nonneg_left (aqu.trans ?_) (by positivity))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by norm_num) A0
    have tri := abs_sub_le (val q2) (val a * val q1) (val a * (val a + val ah))
    linarith only [tri, k1, k2, A0]
  have q20 : 0 ≤ val q2 := by
    have := abs_le.1 eq2'
    have k := mul_le_mul_of_nonneg_left (show (1002 / 1000 / 2 ^ 52 : ℝ) ≤ 1 by norm_num) aq0
    linarith only [this.1, k]
  have shq : |val sh + val q2 - W0| ≤ 61 / 10 / 2 ^ 52 * A2 := by
    have e : val sh + val q2 - W0 = val q2 - val a * (val a + val ah) := by rw [vsh, hW0]; ring
    rw [e]; exact q2e
  have shq0 : 0 ≤ val sh + val q2 := add_nonneg (by rw [vsh]; exact ah20) q20
  have shqu : val sh + val q2 ≤ 301 / 100 * A2 := by
    have := abs_le.1 shq
    have k := mul_le_mul_of_nonneg_right (show (61 / 10 / 2 ^ 52 : ℝ) ≤ 1 / 100 by norm_num) A0
    linarith only [this.2, k, W0u]
  obtain ⟨fw, ew⟩ := add_op m fsh fq2 (by rw [abs_of_nonneg shq0]; linarith only [shqu, A1])
  set w := ExecFloat.Binary.add sh q2 m with hw
  clear_value w
  rw [abs_of_nonneg shq0] at ew
  have we : |val w - W0| ≤ 92 / 10 / 2 ^ 52 * A2 := by
    have k := ew.trans (add_le_add (mul_le_mul_of_nonneg_left shqu W0') tiny)
    have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 100 / 2 ^ 52 * (1 / 2 ^ 52) := by norm_num
    have t' := mul_le_mul_of_nonneg_left Alo (by positivity : (0 : ℝ) ≤ 1 / 100 / 2 ^ 52)
    have tri := abs_sub_le (val w) (val sh + val q2) W0
    linarith only [tri, k, shq, t, t', A0]
  have w0 : 0 ≤ val w := by
    have k := mul_nonneg W0' shq0
    have := abs_le.1 ew
    have lo : A2 / 4 ≤ val sh + val q2 := by
      have k1 := (abs_le.1 shq).1
      have k2 := mul_le_mul_of_nonneg_right (show (61 / 10 / 2 ^ 52 : ℝ) ≤ 1 / 4 by norm_num) A0
      have k3 : A2 ≤ W0 := by
        have := mul_le_mul_of_nonneg_left (show val a ≤ val a + val ah by linarith only [ah0])
          ha0.le
        rw [hA2, sq]; linarith only [this, hW0, ah20]
      linarith only [k1, k2, k3]
    have k4 := mul_le_mul_of_nonneg_right (show (1001 / 1000 / 2 ^ 52 : ℝ) ≤ 1 / 2 by norm_num)
      shq0
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 52 / 8 := by norm_num
    linarith only [this.1, lo, k4, t, Alo]
  have wu : val w ≤ 302 / 100 * A2 := by
    have := (abs_le.1 we).2
    have k := mul_le_mul_of_nonneg_right (show (92 / 10 / 2 ^ 52 : ℝ) ≤ 2 / 100 by norm_num) A0
    linarith only [this, k, W0u]
  -- `al·w/6`
  have alw0 : 0 ≤ al * val w := mul_nonneg al0 w0
  have alwu : al * val w ≤ 302 / 100 * (val a * A2) / 2 ^ 11 :=
    (mul_le_mul al1 wu w0 (by positivity)).trans (le_of_eq (by ring))
  have aA4 : val a * A2 ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left A1 ha0.le
    linarith only [this, h2]
  obtain ⟨fm1, em1⟩ := mul_op m fal fw (by
    rw [vl, abs_of_nonneg alw0]; linarith only [alwu, aA4])
  set m1 := ExecFloat.Binary.mul dl w m with hm1
  clear_value m1
  rw [vl, abs_of_nonneg alw0] at em1
  have m1b : |val m1| ≤ 303 / 100 * (val a * A2) / 2 ^ 11 := by
    have k := abs_le_of_sub em1
    rw [abs_of_nonneg alw0] at k
    have k2 := mul_le_mul_of_nonneg_right
      (show (1001 / 1000 / 2 ^ 52 : ℝ) ≤ 1 / 1000 by norm_num) alw0
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 1000 / 2 ^ 11 * (1 / 2 ^ 78) := by norm_num
    have t' := mul_le_mul_of_nonneg_left aA (by positivity : (0 : ℝ) ≤ 1 / 1000 / 2 ^ 11)
    linarith only [k, k2, t, t', alwu, aA0]
  have v6b : |val (d64 wNfC6)| ≤ 1667 / 10000 := by
    rw [v6, abs_of_nonneg (by positivity)]; norm_num
  have v66 : |val (d64 wNfC6) - 1 / 6| ≤ 1 / 2 ^ 56 := by
    rw [v6, abs_le]; constructor <;> norm_num
  have m1c : |val m1 * val (d64 wNfC6)| ≤ 506 / 1000 * (val a * A2) / 2 ^ 11 := by
    rw [abs_mul]
    refine (mul_le_mul m1b v6b (abs_nonneg _) (by positivity)).trans ?_
    linarith only [aA0]
  obtain ⟨fm2, em2⟩ := mul_op m fm1 f6 (m1c.trans (by linarith only [aA4]))
  set m2 := ExecFloat.Binary.mul m1 (d64 wNfC6) m with hm2
  clear_value m2
  have m2e : |val m2 - al * W0 / 6| ≤ 7 * (1 / 2 ^ 52) * (val a * A2) / 4000 := by
    have k1 := em2.trans (add_le_add (mul_le_mul_of_nonneg_left m1c W0') le_rfl)
    have k2 : |val m1 * val (d64 wNfC6) - al * val w * val (d64 wNfC6)| ≤
        (1001 / 1000 / 2 ^ 52 * (302 / 100 * (val a * A2) / 2 ^ 11) + 1 / 2 ^ 400) *
          (1667 / 10000) := by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (em1.trans (add_le_add (mul_le_mul_of_nonneg_left alwu W0') le_rfl)) v6b
        (abs_nonneg _) (by positivity)
    have k3 : |al * val w * val (d64 wNfC6) - al * val w * (1 / 6)| ≤
        302 / 100 * (val a * A2) / 2 ^ 11 * (1 / 2 ^ 56) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg alw0]
      exact mul_le_mul alwu v66 (abs_nonneg _) (by positivity)
    have k4 : |al * val w * (1 / 6) - al * W0 / 6| ≤
        val a / 2 ^ 11 * (92 / 10 / 2 ^ 52 * A2) / 6 := by
      have e : al * val w * (1 / 6) - al * W0 / 6 = al * (val w - W0) / 6 := by ring
      rw [e, abs_div, abs_mul, abs_of_nonneg al0, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact div_le_div_of_nonneg_right (mul_le_mul al1 we (abs_nonneg _) (by positivity))
        (by norm_num)
    have tri := abs_sub_le (val m2) (val m1 * val (d64 wNfC6)) (al * W0 / 6)
    have tri2 := abs_sub_le (val m1 * val (d64 wNfC6)) (al * val w * val (d64 wNfC6)) (al * W0 / 6)
    have tri3 := abs_sub_le (al * val w * val (d64 wNfC6)) (al * val w * (1 / 6)) (al * W0 / 6)
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 52 / 2 ^ 20 * (1 / 2 ^ 78) := by norm_num
    have t' := mul_le_mul_of_nonneg_left aA (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52 / 2 ^ 20)
    linarith only [tri, tri2, tri3, k1, k2, k3, k4, t, t', aA0]
  have m2b : |val m2| ≤ 51 / 100 * (val a * A2) / 2 ^ 11 := by
    have k := abs_le_of_sub em2
    have k2 := mul_le_mul_of_nonneg_right
      (show (1001 / 1000 / 2 ^ 52 : ℝ) ≤ 1 / 1000 by norm_num) (abs_nonneg (val m1 * val (d64 wNfC6)))
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 1000 / 2 ^ 11 * (1 / 2 ^ 78) := by norm_num
    have t' := mul_le_mul_of_nonneg_left aA (by positivity : (0 : ℝ) ≤ 1 / 1000 / 2 ^ 11)
    linarith only [k, k2, t, t', m1c, aA0]
  subst_vars
  exact ⟨fm2, m2e, m2b⟩

end Poly

end Mathri.Sinh
