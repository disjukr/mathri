/-
The square of the kernel's double-double without FMA in any mode (`sqNf_pl`): `p + l` within `2^-56` of
`(th + fl)^2`, for the end of `expm1` next to overflow.
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Fn
import Mathri.F64.Mode
import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Sign
import Mathri.F64.Abs
import Mathri.F64.ModeDD
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The square of the double-double `th + fl` of the kernel, as `p + l`. -/
theorem sqNf_pl (m : Mode) {th fl : Binary64} (fth : Fin64 th) (ffl : Fin64 fl)
    (t1 : 1 ≤ val th) (t2 : val th ≤ 2) (hfl' : |val fl| ≤ 1 / 2 ^ 11) :
    let p := ExecFloat.Binary.mul th th m
    let l := ExecFloat.Binary.add (peM m false th th p)
      (ExecFloat.Binary.mul fl (ExecFloat.Binary.add (ExecFloat.Binary.add th th m) fl m) m) m
    Fin64 p ∧ Fin64 l ∧ |val p + val l - (val th + val fl) ^ 2| ≤ 1 / 2 ^ 56 ∧
      |val l| ≤ 1 / 2 ^ 5 ∧ 99 / 100 ≤ val p ∧ val p ≤ 5 := by
  intro p' l'
  have big : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- the square
  have hta : |val th| ≤ 2 := by rw [abs_of_nonneg (by linarith only [t1])]; exact t2
  have htt : val th * val th ≤ 4 :=
    (mul_le_mul t2 t2 (by linarith only [t1]) (by norm_num)).trans (by norm_num)
  have htt1 : 1 ≤ val th * val th := one_le_mul_of_one_le_of_one_le t1 t1
  have htta : |val th * val th| ≤ 4 := by
    rw [abs_of_nonneg (by linarith only [htt1])]; exact htt
  have h484 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val th| := by
    refine le_trans (b := (1 : ℝ)) (le_trans (zpow_le_zpow_right₀ (by norm_num)
      (by norm_num : (-484 : ℤ) ≤ 0)) (zpow_zero (2 : ℝ)).le) ?_
    rw [abs_of_nonneg (by linarith only [t1])]; exact t1
  have h500 : |val th| ≤ 2 ^ (500 : ℤ) := by
    refine hta.trans (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fp, fe, ve⟩ := peM_spec m false fth fth (Or.inr h484) h500 (Or.inr h484) h500
  obtain ⟨-, ep⟩ := mulM_err m fth fth (htta.trans (le_trans (by norm_num) big))
  set p := ExecFloat.Binary.mul th th m with hpd
  set e := peM m false th th p with hed
  have hη : η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have ep' : |val p - val th * val th| ≤ 1 / 2 ^ 49 := by
    refine ep.trans ?_
    rw [hu]
    have := mul_le_mul_of_nonneg_left htta (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [this, hη, show 2 * (1 / 2 ^ 53) * 4 + 2 * (1 / 2 ^ 1000) ≤ (1 : ℝ) / 2 ^ 49
      by norm_num]
  obtain ⟨fw, vw⟩ := addM_spec m fth fth (by
    have := (abs_add_le (val th) (val th)).trans (add_le_add hta hta)
    exact this.trans (le_trans (by norm_num) big))
  have vw' : val (ExecFloat.Binary.add th th m) = 2 * val th := by
    rw [vw, ← two_mul]
    refine roundAtM_of_onGrid m ?_
    exact onGrid_two_mul (onGrid_val fth)
  set w := ExecFloat.Binary.add th th m with hwd
  have hwa : |val w + val fl| ≤ 401 / 100 := by
    rw [vw']
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith only [hta, hfl', show (1 : ℝ) / 2 ^ 11 ≤ 1 / 100 by norm_num]
  obtain ⟨fa, ea⟩ := addM_err m fw ffl (hwa.trans (le_trans (by norm_num) big))
  set a := ExecFloat.Binary.add w fl m with had
  have ea' : |val a - (2 * val th + val fl)| ≤ 1 / 2 ^ 49 := by
    rw [vw'] at ea hwa
    refine ea.trans ?_
    rw [hu]
    have := mul_le_mul_of_nonneg_left hwa (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [this, hη, show 2 * (1 / 2 ^ 53) * (401 / 100) + 2 * (1 / 2 ^ 1000) ≤
      (1 : ℝ) / 2 ^ 49 by norm_num]
  have haa : |val a| ≤ 402 / 100 := by
    have h1' := abs_le_of_sub ea'
    have h2' : |2 * val th + val fl| ≤ 401 / 100 := by rw [← vw']; exact hwa
    linarith only [h1', h2', show (1 : ℝ) / 2 ^ 49 ≤ 1 / 100 by norm_num]
  have hfa : |val fl * val a| ≤ 1 / 2 ^ 8 := by
    rw [abs_mul]
    exact (mul_le_mul hfl' haa (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fb, eb⟩ := mulM_err m ffl fa (hfa.trans (le_trans (by norm_num) big))
  set b := ExecFloat.Binary.mul fl a m with hbd
  have eb' : |val b - val fl * val a| ≤ 1 / 2 ^ 59 := by
    refine eb.trans ?_
    rw [hu]
    have := mul_le_mul_of_nonneg_left hfa (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [this, hη, show 2 * (1 / 2 ^ 53) * (1 / 2 ^ 8) + 2 * (1 / 2 ^ 1000) ≤
      (1 : ℝ) / 2 ^ 59 by norm_num]
  have hba : |val b| ≤ 1 / 2 ^ 7 := by
    have := abs_le_of_sub eb'
    linarith only [this, hfa, show (1 : ℝ) / 2 ^ 8 + 1 / 2 ^ 59 ≤ 1 / 2 ^ 7 by norm_num]
  have hea : |val e| ≤ 1 / 2 ^ 49 := by rw [ve, abs_sub_comm]; exact ep'
  have heb : |val e + val b| ≤ 1 / 2 ^ 6 :=
    (abs_add_le _ _).trans ((add_le_add hea hba).trans (by norm_num))
  obtain ⟨fL, eL⟩ := addM_err m fe fb (heb.trans (le_trans (by norm_num) big))
  set l := ExecFloat.Binary.add e b m with hld
  have eL' : |val l - (val e + val b)| ≤ 1 / 2 ^ 57 := by
    refine eL.trans ?_
    rw [hu]
    have := mul_le_mul_of_nonneg_left heb (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [this, hη, show 2 * (1 / 2 ^ 53) * (1 / 2 ^ 6) + 2 * (1 / 2 ^ 1000) ≤
      (1 : ℝ) / 2 ^ 57 by norm_num]
  have hla : |val l| ≤ 1 / 2 ^ 5 := by
    have := abs_le_of_sub eL'
    linarith only [this, heb, show (1 : ℝ) / 2 ^ 6 + 1 / 2 ^ 57 ≤ 1 / 2 ^ 5 by norm_num]
  -- `p + l` against the square
  have hsq : |val p + val l - (val th + val fl) ^ 2| ≤ 1 / 2 ^ 56 := by
    have e1 : val p + val l - (val th + val fl) ^ 2 =
        (val l - (val e + val b)) + (val b - val fl * val a) +
          val fl * (val a - (2 * val th + val fl)) := by rw [ve]; ring
    have h3 : |val fl * (val a - (2 * val th + val fl))| ≤ 1 / 2 ^ 60 := by
      rw [abs_mul]
      exact (mul_le_mul hfl' ea' (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add eL' eb')) h3).trans (by norm_num)
  have hp99 : 99 / 100 ≤ val p := by
    have := (abs_le.1 ep').1
    linarith only [this, htt1, show (1 : ℝ) / 2 ^ 49 ≤ 1 / 100 by norm_num]
  have hp5 : val p ≤ 5 := by
    have := (abs_le.1 ep').2
    linarith only [this, htt, show (1 : ℝ) / 2 ^ 49 ≤ 1 by norm_num]
  exact ⟨fp, fL, hsq, hla, hp99, hp5⟩

end Mathri.Expm1
