/-
Relative errors of binary64 values of positive reals, for the binary32 programs of the modified Bessel functions:
`Rl x X e` says that `x` is finite and within `e·X` of `X`. A product, a quotient, a square root and a sum of positive
terms add at most `2^-38` to the errors of their operands, in every rounding mode (`Rl.mulM`, `Rl.divM`, `Rl.sqrtM`,
`Rl.addM`; `Rl.mul` … in round-to-nearest); within `2^-26` the rounding to binary32 is within an ulp (`Rl.rnd`, and
`Rl.rndW` for the rounding on the words).
-/
module

public import Mathri.Pow.Spec
public import Mathri.F64.Cvt
public import Mathri.F64.Mode
public import Mathri.F32.RndW
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Exact
import Mathri.F64.Sqrt
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Special.F32.RndClose26
import Mathri.Special.F32.AnyRnd

@[expose] public section

namespace Mathri.Special.BesselI.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `x` is a finite binary64 number within `e·X` of `X`. -/
def Rl (x : Binary64) (X e : ℝ) : Prop := Fin64 x ∧ |val x - X| ≤ e * X

variable {x y : Binary64} {X Y e f : ℝ}

theorem Rl.mono (h : Rl x X e) (h0 : 0 ≤ X) (he : e ≤ f) : Rl x X f :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right he h0)⟩

theorem Rl.exact (h : Fin64 x) : Rl x (val x) 0 := ⟨h, by simp⟩

private theorem big : (2 : ℝ) ^ 901 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem tiny {Z : ℝ} (h : 1 / 2 ^ 900 ≤ Z) : η ≤ 1 / 2 ^ 60 * Z := by
  have : η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 900) := by norm_num [η]
  linarith only [this, h]

/-- One rounding of `z` near `Z`. -/
private theorem step {r z Z d : ℝ} (hr : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : |z - Z| ≤ d * Z) (hd : d ≤ 1)
    (h0 : 1 / 2 ^ 900 ≤ Z) : |r - Z| ≤ (d + 1 / 2 ^ 50) * Z := by
  have hZ : 0 < Z := lt_of_lt_of_le (by positivity) h0
  have h1 := tiny h0
  have h2 : |z| ≤ 2 * Z := by
    have := abs_le_of_sub hz
    rw [abs_of_pos hZ] at this
    have := mul_le_mul_of_nonneg_right hd hZ.le
    linarith only [this, ‹|z| ≤ Z + d * Z›]
  have hu : u = 1 / 2 ^ 53 := u_val
  rw [hu] at hr
  have t := abs_sub_le r z Z
  linarith only [hr, hz, h1, h2, t, hZ]

theorem Rl.mulM (m : Mode) (hx : Rl x X e) (hy : Rl y Y f) (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (he : e ≤ 1 / 2 ^ 20) (hf : f ≤ 1 / 2 ^ 20)
    (hX : 0 < X) (hY : 0 < Y) (h0 : 1 / 2 ^ 900 ≤ X * Y) (h1 : X * Y ≤ 2 ^ 900) :
    Rl (mul64M m x y) (X * Y) (e + f + 1 / 2 ^ 38) := by
  have hz : |val x * val y - X * Y| ≤ (e + f + 1 / 2 ^ 40) * (X * Y) := by
    have e1 : val x * val y - X * Y = (val x - X) * (val y - Y) + (X * (val y - Y) + (val x - X) * Y) := by ring
    rw [e1]
    have a1 := mul_le_mul hx.2 hy.2 (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul_of_nonneg_left hy.2 hX.le
    have a3 := mul_le_mul_of_nonneg_right hx.2 hY.le
    have a4 : e * f ≤ 1 / 2 ^ 40 := (mul_le_mul he hf hf0 (by norm_num)).trans (by norm_num)
    have a5 := mul_le_mul_of_nonneg_right a4 (by positivity : 0 ≤ X * Y)
    refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hX, abs_of_pos hY]
    linarith only [a1, a2, a3, a5]
  have hd : e + f + 1 / 2 ^ 40 ≤ 1 := by norm_num at he hf ⊢; linarith only [he, hf]
  have hP : 0 < X * Y := by positivity
  have hb : |val x * val y| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ big
    have h2 := abs_le_of_sub hz
    rw [abs_of_pos hP] at h2
    have h3 := mul_le_mul_of_nonneg_right hd hP.le
    rw [show (2 : ℝ) ^ 901 = 2 * 2 ^ 900 by rw [pow_succ]; ring]
    linarith only [h1, h2, h3]
  obtain ⟨fm, hr⟩ := mulM_err m hx.1 hy.1 hb
  refine ⟨fm, ?_⟩
  refine (step hr hz hd h0).trans (mul_le_mul_of_nonneg_right ?_ hP.le)
  have : (1 : ℝ) / 2 ^ 40 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 38 := by norm_num
  linarith only [this]

theorem Rl.pos (hx : Rl x X e) (he : e ≤ 1 / 2 ^ 20) (hX : 0 < X) : X / 2 ≤ val x ∧ val x ≤ 2 * X := by
  obtain ⟨a, b⟩ := abs_le.1 hx.2
  have := mul_le_mul_of_nonneg_right he hX.le
  have h : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 := by norm_num
  have := mul_le_mul_of_nonneg_right h hX.le
  constructor <;> linarith only [a, b, this, ‹e * X ≤ 1 / 2 ^ 20 * X›]

theorem Rl.divM (m : Mode) (hx : Rl x X e) (hy : Rl y Y f) (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (he : e ≤ 1 / 2 ^ 20) (hf : f ≤ 1 / 2 ^ 20)
    (hX : 0 < X) (hY : 0 < Y) (h0 : 1 / 2 ^ 900 ≤ X / Y) (h1 : X / Y ≤ 2 ^ 900) :
    Rl (div64M m x y) (X / Y) (e + f + 1 / 2 ^ 38) := by
  obtain ⟨p1, -⟩ := hy.pos hf hY
  have hy0 : 0 < val y := by linarith only [p1, hY]
  have hP : 0 < X / Y := by positivity
  have hyl : (1 - f) * Y ≤ val y := by linarith only [(abs_le.1 hy.2).1]
  have hz : |val x / val y - X / Y| ≤ (e + f + 3 / 2 ^ 40) * (X / Y) := by
    have e1 : val x / val y - X / Y = ((val x - X) * Y - X * (val y - Y)) / (val y * Y) := by
      field_simp; ring
    rw [e1, abs_div, abs_of_pos (by positivity : 0 < val y * Y), div_le_iff₀ (by positivity)]
    have a2 := mul_le_mul_of_nonneg_left hy.2 hX.le
    have a3 := mul_le_mul_of_nonneg_right hx.2 hY.le
    have n1 : |(val x - X) * Y - X * (val y - Y)| ≤ (e + f) * (X * Y) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hX, abs_of_pos hY]; linarith only [a2, a3]
    refine n1.trans ?_
    have e2 : (e + f + 3 / 2 ^ 40) * (X / Y) * (val y * Y) = (e + f + 3 / 2 ^ 40) * X * val y := by field_simp
    rw [e2]
    have n2 := mul_le_mul_of_nonneg_left hyl (by positivity : 0 ≤ (e + f + 3 / 2 ^ 40) * X)
    refine le_trans ?_ n2
    have n3 : (e + f) ≤ (e + f + 3 / 2 ^ 40) * (1 - f) := by
      have : (e + f) * f ≤ 1 / 2 ^ 19 * (1 / 2 ^ 20) := mul_le_mul (by norm_num at he hf ⊢; linarith only [he, hf]) hf hf0 (by norm_num)
      norm_num at this hf ⊢
      linarith only [this, hf]
    have := mul_le_mul_of_nonneg_right n3 (by positivity : 0 ≤ X * Y)
    linarith only [this]
  have hd : e + f + 3 / 2 ^ 40 ≤ 1 := by norm_num at he hf ⊢; linarith only [he, hf]
  have hb : |val x / val y| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ big
    have h2 := abs_le_of_sub hz
    rw [abs_of_pos hP] at h2
    have h3 := mul_le_mul_of_nonneg_right hd hP.le
    rw [show (2 : ℝ) ^ 901 = 2 * 2 ^ 900 by rw [pow_succ]; ring]
    linarith only [h1, h2, h3]
  obtain ⟨fm, hr⟩ := divM_err m hx.1 hy.1 hy0.ne' hb
  refine ⟨fm, ?_⟩
  refine (step hr hz hd h0).trans (mul_le_mul_of_nonneg_right ?_ hP.le)
  have : (3 : ℝ) / 2 ^ 40 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 38 := by norm_num
  linarith only [this]

theorem Rl.sqrtM (m : Mode) (fx : Fin64 x) (h : 1 ≤ val x) :
    Rl (sqrt64M m x) (√(val x)) (1 / 2 ^ 38) := by
  obtain ⟨f, h1⟩ := sqrtM_err m fx (by linarith only [h])
  refine ⟨f, ?_⟩
  have h2 : 1 ≤ √(val x) := Real.one_le_sqrt.2 h
  have h3 := tiny (Z := √(val x)) (le_trans (by norm_num) h2)
  rw [u_val, abs_of_nonneg (by linarith only [h2] : 0 ≤ √(val x))] at h1
  linarith only [h1, h2, h3]

theorem Rl.addM (m : Mode) (hx : Rl x X e) (hy : Rl y Y f) (he : e ≤ 1 / 2 ^ 20) (hf : f ≤ e)
    (hX : 0 < X) (hY : 0 < Y) (h0 : 1 / 2 ^ 900 ≤ X + Y) (h1 : X + Y ≤ 2 ^ 900) :
    Rl (add64M m x y) (X + Y) (e + 1 / 2 ^ 38) := by
  have hP : 0 < X + Y := by positivity
  have hz : |val x + val y - (X + Y)| ≤ e * (X + Y) := by
    rw [show val x + val y - (X + Y) = (val x - X) + (val y - Y) by ring]
    have := mul_le_mul_of_nonneg_right hf hY.le
    refine (abs_add_le _ _).trans ?_
    linarith only [hx.2, hy.2, this]
  have hd : e ≤ 1 := he.trans (by norm_num)
  have hb : |val x + val y| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ big
    have h2 := abs_le_of_sub hz
    rw [abs_of_pos hP] at h2
    have h3 := mul_le_mul_of_nonneg_right hd hP.le
    rw [show (2 : ℝ) ^ 901 = 2 * 2 ^ 900 by rw [pow_succ]; ring]
    linarith only [h1, h2, h3]
  obtain ⟨fm, hr⟩ := addM_err m hx.1 hy.1 hb
  refine ⟨fm, ?_⟩
  refine (step hr hz hd h0).trans (mul_le_mul_of_nonneg_right ?_ hP.le)
  have : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 38 := by norm_num
  linarith only [this]

/-! ### In round-to-nearest -/

theorem Rl.mul (hx : Rl x X e) (hy : Rl y Y f) (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (he : e ≤ 1 / 2 ^ 20) (hf : f ≤ 1 / 2 ^ 20)
    (hX : 0 < X) (hY : 0 < Y) (h0 : 1 / 2 ^ 900 ≤ X * Y) (h1 : X * Y ≤ 2 ^ 900) :
    Rl (x * y) (X * Y) (e + f + 1 / 2 ^ 38) :=
  hx.mulM .nearest hy he0 hf0 he hf hX hY h0 h1

theorem Rl.div (hx : Rl x X e) (hy : Rl y Y f) (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (he : e ≤ 1 / 2 ^ 20) (hf : f ≤ 1 / 2 ^ 20)
    (hX : 0 < X) (hY : 0 < Y) (h0 : 1 / 2 ^ 900 ≤ X / Y) (h1 : X / Y ≤ 2 ^ 900) :
    Rl (x / y) (X / Y) (e + f + 1 / 2 ^ 38) :=
  hx.divM .nearest hy he0 hf0 he hf hX hY h0 h1

theorem Rl.sqrt (fx : Fin64 x) (h : 1 ≤ val x) : Rl (ExecFloat.Binary.sqrt x) (√(val x)) (1 / 2 ^ 38) :=
  Rl.sqrtM .nearest fx h

theorem Rl.add (hx : Rl x X e) (hy : Rl y Y f) (he : e ≤ 1 / 2 ^ 20) (hf : f ≤ e)
    (hX : 0 < X) (hY : 0 < Y) (h0 : 1 / 2 ^ 900 ≤ X + Y) (h1 : X + Y ≤ 2 ^ 900) :
    Rl (x + y) (X + Y) (e + 1 / 2 ^ 38) :=
  hx.addM .nearest hy he hf hX hY h0 h1

/-- **The last rounding.** -/
theorem Rl.rnd (hx : Rl x X e) (hX : 0 ≤ X) (he : e ≤ 1 / 2 ^ 26) : Pow.Close32 (rndF x) X 0 := by
  refine rnd_close26 hx.1 (hx.2.trans ?_)
  rw [abs_of_nonneg hX]
  have := mul_le_mul_of_nonneg_right he hX
  have h2 : (0 : ℝ) ≤ 1 / 2 ^ 152 := by positivity
  linarith only [this, h2]

/-- The last rounding on the words, in any mode, below the largest finite binary32. -/
theorem Rl.rndW (hx : Rl x X e) (he : e ≤ 1 / 2 ^ 26) (h : |val x| ≤ 16777215 * 2 ^ (104 : ℤ))
    (hX : 0 ≤ X) : Pow.Close32 (F32.rndWF x) X 0 := by
  left
  rw [zpow_zero, one_mul]
  refine Mathri.Special.F32.rndW_faithful_max hx.1 h (hx.2.trans ?_)
  rw [abs_of_nonneg hX]
  exact mul_le_mul_of_nonneg_right (he.trans (by norm_num)) hX

end Mathri.Special.BesselI.F32
