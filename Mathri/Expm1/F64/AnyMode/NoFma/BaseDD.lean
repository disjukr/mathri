/-
The double-double of `x·λ` without FMA (`ddNf_spec`: `Mathri.Expm1.bxH` and `bxLNf`).
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Base
public import Mathri.Expm1.F64.AnyMode.BaseTiny
import Mathri.F64.ModeZiv
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Expm1.F64.Poly

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem rm1 {m : Mode} {r z Z : ℝ} (h : r = Model.roundAt fmt z m) (hz : |z| ≤ Z) :
    |r - z| ≤ Z / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h1 := roundAtM_err m z
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by
    have : η ≤ 1 / 2 ^ 1001 := by
      unfold η
      rw [show (1 : ℝ) / 2 ^ 1001 = 2 ^ (-1001 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 * (1 / 2 ^ 1001) by ring]
    linarith only [this]
  rw [← h, h2u, show (1 : ℝ) / 2 ^ 52 * |z| = |z| / 2 ^ 52 by ring] at h1
  exact h1.trans (add_le_add (div_le_div_of_nonneg_right hz (by positivity)) hη)

/-- `(yh, yl)` is `x·λ`. -/
theorem ddNf_spec {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : 1 / 2 ^ 484 ≤ |val x|) (h1 : |val x| ≤ 2 ^ 500) :
    Fin64 (bxH B m x) ∧ Fin64 (bxLNf B m x) ∧
      |val (bxH B m x) + val (bxLNf B m x) - val x * lam| ≤ |val x| / 2 ^ 101 ∧
      |val (bxH B m x) - val x * lam| ≤ |val x| * (7 / 2 ^ 52) ∧
      |val (bxLNf B m x)| ≤ |val x| * (8 / 2 ^ 52) := by
  set X := val x with hXd
  set a := |X| with had
  set h := val (d64 B.wH) with hhd
  set l := val (d64 B.wL) with hld
  have hpos : 0 < a := lt_of_lt_of_le (by positivity) h0
  have big : (2 : ℝ) ^ 502 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 502 = 2 ^ (502 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have b502 : a * 4 ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ big
    have e : (2 : ℝ) ^ 502 = 2 ^ 500 * 4 := by
      rw [show (502 : ℕ) = 500 + 2 from rfl, pow_add]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ a / 2 ^ 400 := by
    have := div_le_div_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ 2 ^ 400)
    refine le_trans ?_ this
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hh0 : 0 < h := lt_of_lt_of_le (by norm_num) hB.H_lo
  have aXh : |X * h| = a * h := by rw [abs_mul, ← had, abs_of_pos hh0]
  have aXh' : |X * h| ≤ a * (231 / 100) := by
    rw [aXh]; exact mul_le_mul_of_nonneg_left hB.H_hi hpos.le
  obtain ⟨fy, vy⟩ := mulM_spec m hx hB.fH (by
    rw [← hXd, ← hhd]; linarith only [aXh', b502, hpos])
  rw [← hXd, ← hhd] at vy
  set yh := ExecFloat.Binary.mul x (d64 B.wH) m with hyh
  have ey := rm1 vy aXh'
  have ae : |X * h - val yh| ≤ a * (232 / 100) / 2 ^ 52 := by
    rw [abs_sub_comm]
    refine ey.trans ?_
    linarith only [tiny, hpos, show a / 2 ^ 400 ≤ a / 2 ^ 70 from
      div_le_div_of_nonneg_left hpos.le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by norm_num))]
  have h484 : (2 : ℝ) ^ (-484 : ℤ) ≤ a := by
    rw [show (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 by norm_num]; exact h0
  have h500 : a ≤ 2 ^ (500 : ℤ) := by exact_mod_cast h1
  have hh484 : (2 : ℝ) ^ (-484 : ℤ) ≤ |h| := by
    rw [abs_of_pos hh0]
    refine le_trans (b := (1 : ℝ) / 2) ?_ (by linarith only [hB.H_lo])
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hh500 : |h| ≤ 2 ^ (500 : ℤ) := by
    rw [abs_of_pos hh0]
    refine hB.H_hi.trans (le_trans (by norm_num : (231 : ℝ) / 100 ≤ 2 ^ (2 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨-, fc, vc⟩ := peM_spec m false hx hB.fH (Or.inr h484) h500 (Or.inr hh484) hh500
  rw [← hyh, ← hXd, ← hhd] at vc
  rw [← hyh] at fc
  set c := peM m false x (d64 B.wH) yh with hc
  have aXl : |X * l| ≤ a / 2 ^ 51 := by
    rw [abs_mul, ← had]
    refine (mul_le_mul_of_nonneg_left hB.L_le hpos.le).trans (le_of_eq (by ring))
  obtain ⟨fp, vp⟩ := mulM_spec m hx hB.fL (by
    rw [← hXd, ← hld]; refine aXl.trans (le_trans ?_ b502)
    linarith only [hpos, show a / 2 ^ 51 ≤ a from div_le_self hpos.le (one_le_pow₀ (by norm_num))])
  rw [← hXd, ← hld] at vp
  have ep := rm1 vp aXl
  set p := ExecFloat.Binary.mul x (d64 B.wL) m with hp
  have ap : |val p| ≤ a / 2 ^ 51 * (1001 / 1000) := by
    have := abs_le_of_sub ep
    linarith only [this, aXl, tiny, hpos, show a / 2 ^ 400 ≤ a / 2 ^ 80 from
      div_le_div_of_nonneg_left hpos.le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by norm_num))]
  have az : |val p + val c| ≤ a * (433 / 100) / 2 ^ 52 := by
    refine (abs_add_le _ _).trans ?_
    rw [vc]; linarith only [ap, ae, hpos]
  obtain ⟨fz, vz⟩ := addM_spec m fp fc (az.trans (le_trans (by
    linarith only [hpos, show a * (433 / 100) / 2 ^ 52 ≤ a from by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by norm_num) hpos.le]) b502))
  set yl := ExecFloat.Binary.add p c m with hyl
  have ez := rm1 vz az
  have ep' : |val p - X * l| ≤ a / 2 ^ 103 + 1 / 2 ^ 1000 := ep.trans (le_of_eq (by ring))
  have e1 : |val yh + val yl - X * lam| ≤ a / 2 ^ 101 := by
    have e : val yh + val yl - X * lam =
        (val yl - (val p + val c)) + (val p - X * l) + X * (h + l - lam) := by
      rw [vc]; ring
    have k : |X * (h + l - lam)| ≤ a * (1 / 2 ^ 104) := by
      rw [abs_mul, ← had]; exact mul_le_mul_of_nonneg_left hB.err hpos.le
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have t1 := abs_add_le (val yl - (val p + val c)) (val p - X * l)
    have t2 : a / 2 ^ 400 ≤ a / 2 ^ 110 :=
      div_le_div_of_nonneg_left hpos.le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by norm_num))
    linarith only [t1, ez, ep', k, tiny, t2, hpos]
  have e2 : |val yh - X * lam| ≤ a * (7 / 2 ^ 52) := by
    have e : val yh - X * lam = (val yh - X * h) + X * (h - lam) := by ring
    have k : |h - lam| ≤ 1 / 2 ^ 50 := by
      have e' : h - lam = (h + l - lam) - l := by ring
      rw [e']
      refine (abs_sub _ _).trans ?_
      have := hB.err
      have := hB.L_le
      linarith only [hB.err, hB.L_le, show (1 : ℝ) / 2 ^ 104 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 by norm_num]
    have k' : |X * (h - lam)| ≤ a * (1 / 2 ^ 50) := by
      rw [abs_mul, ← had]; exact mul_le_mul_of_nonneg_left k hpos.le
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm] at ae
    linarith only [ae, k', hpos]
  refine ⟨fy, fz, e1, e2, ?_⟩
  show |val yl| ≤ a * (8 / 2 ^ 52)
  have e : val yl = (val yh + val yl - X * lam) - (val yh - X * lam) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have : a / 2 ^ 101 ≤ a / 2 ^ 52 :=
    div_le_div_of_nonneg_left hpos.le (by positivity) (pow_le_pow_right₀ (by norm_num)
      (by norm_num))
  linarith only [e1, e2, this]

end Mathri.Expm1
