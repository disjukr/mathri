/-
`2^t` in binary64 in any rounding mode `m`, for a finite `t` in `[-152, 129]` (`expM`): the core of
the binary32 `exp2` kernel (`Mathri.Exp2.e2CoreM`) behind a reduction as `Mathri.Exp2.e2RedM` does
it, on a binary64 argument,

    s = t + SH          is SH + k/64 with |t - k/64| ≤ 1/64 in every mode
    r = t - (s - SH)    |r| ≤ 1/63, within 2^-56 of t - k/64

`expM_spec`: within `2^-45·2^t` of `2^t`.
-/
module

public import Mathri.Exp2.F32.AnyMode.Fn
public import Mathri.Exp2.F32.Inst
import Mathri.Exp2.F32.AnyMode.Kernel
import Mathri.Exp2.F32.AnyMode.Red
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^t` in the mode `m`. -/
def expM (m : Mode) (t : Binary64) : Binary64 :=
  e2CoreM m Exp2.F32.Inst.W
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m t (f64w wSH))))
    (sub64M m t (sub64M m (add64M m t (f64w wSH)) (f64w wSH)))

private theorem shift_spec : Fin64 (f64w wSH) ∧ val (f64w wSH) = 105553116266496 := by
  have := of_decodes (w := wSH) (q := 105553116266496) (by decide +kernel)
  push_cast at this; exact this

/-- The reduction in any mode. -/
private theorem redT (m : Mode) {t : Binary64} (ft : Fin64 t) (hlo : -152 ≤ val t)
    (hhi : val t ≤ 129) :
    ∃ k : ℤ, -10240 ≤ k ∧ k ≤ 8320 ∧
      Fin64 (sub64M m t (sub64M m (add64M m t (f64w wSH)) (f64w wSH))) ∧
      |val (sub64M m t (sub64M m (add64M m t (f64w wSH)) (f64w wSH)))| ≤ 1 / 63 ∧
      |val (sub64M m t (sub64M m (add64M m t (f64w wSH)) (f64w wSH))) - (val t - k / 64)| ≤
        1 / 2 ^ 56 ∧
      (ExecFloat.Binary.toNatBits (add64M m t (f64w wSH)) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  set X := val t with hXd
  obtain ⟨hSf, hSv⟩ := shift_spec
  set SH : ℝ := 105553116266496 with hSHd
  obtain ⟨hsf, hsv0⟩ := addM_spec m ft hSf (by
    rw [hSv, ← hXd]
    have : (0 : ℝ) ≤ X + SH := by rw [hSHd]; linarith only [hlo]
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    refine le_trans (show X + SH ≤ 2 ^ 60 by rw [hSHd]; linarith only [hhi]) ?_
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [hSv, ← hXd] at hsv0
  set k0 : ℤ := ⌊64 * X⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * X := Int.floor_le _
  have hk0b : 64 * X < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -9800 < k0 := by
    have : (-9800 : ℝ) < k0 := by linarith only [hk0b, hlo]
    exact_mod_cast this
  have hk0hi : k0 < 8300 := by
    have : (k0 : ℝ) < 8300 := by linarith only [hk0a, hhi]
    exact_mod_cast this
  have hg0 : OnGrid (SH + k0 / 64) := by
    refine ⟨6755399441055744 + k0, -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hg1 : OnGrid (SH + (k0 + 1 : ℤ) / 64) := by
    refine ⟨6755399441055744 + (k0 + 1), -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  obtain ⟨hb0, hb1⟩ := roundAtM_between m hg0 hg1 (z := X + SH) (by linarith only [hk0a])
    (by push_cast; linarith only [hk0b])
  rw [← hsv0] at hb0 hb1
  set s := add64M m t (f64w wSH) with hsd
  have hsbig : (2 : ℝ) ^ (46 : ℤ) ≤ |val s| := by
    have h46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
    have : (-9800 : ℝ) < k0 := by exact_mod_cast hk0lo
    rw [h46, abs_of_nonneg (by rw [hSHd] at hb0; linarith only [hb0, this])]
    rw [hSHd] at hb0; linarith only [hb0, this]
  obtain ⟨mm, hm⟩ := exists_int_of_le (onGrid_val hsf) 46 hsbig
  rw [show (46 : ℤ) - 52 = -6 by norm_num] at hm
  have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  set k : ℤ := mm - 6755399441055744 with hkd
  have hsk : val s = SH + k / 64 := by
    rw [hm, h64, hkd, hSHd]; push_cast; ring
  have hkX : |X - k / 64| ≤ 1 / 64 := by
    rw [hsk] at hb0 hb1
    push_cast at hb1
    have h1 : (k0 : ℝ) ≤ k := by linarith only [hb0]
    have h2 : (k : ℝ) ≤ k0 + 1 := by linarith only [hb1]
    rw [abs_le]; constructor <;> linarith only [h1, h2, hk0a, hk0b]
  have hk1 : -9800 ≤ k := by
    have : (-9800 : ℝ) < k := by
      have h1 : (k0 : ℝ) ≤ k := by rw [hsk] at hb0; linarith only [hb0]
      have : (-9800 : ℝ) < k0 := by exact_mod_cast hk0lo
      linarith only [h1, this]
    have : (-9800 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 8300 := by
    have : (k : ℝ) ≤ k0 + 1 := by rw [hsk] at hb1; push_cast at hb1; linarith only [hb1]
    have : k ≤ k0 + 1 := by exact_mod_cast this
    omega
  have hkg : OnGrid ((k : ℝ) / 64) :=
    ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hsSH : val s - val (f64w wSH) = k / 64 := by rw [hsk, hSv, hSHd]; ring
  have k1r : (-9800 : ℝ) ≤ k := by exact_mod_cast hk1
  have k2r : (k : ℝ) ≤ 8300 := by exact_mod_cast hk2
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨hkdf, hkdv0⟩ := subM_exact m hsf hSf (by
    rw [hsSH]
    refine le_trans ?_ big
    rw [abs_le]; constructor <;> linarith only [k1r, k2r]) (by rw [hsSH]; exact hkg)
  set kd := sub64M m s (f64w wSH) with hkdd
  have hkdv : val kd = k / 64 := by rw [hkdv0, hsSH]
  have hXk : |val t - val kd| ≤ 1 / 64 := by rw [hkdv, ← hXd]; exact hkX
  obtain ⟨hrf, er⟩ := subM_err m ft hkdf (hXk.trans (le_trans (by norm_num) big))
  rw [hkdv, ← hXd] at er
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by
    have : (η : ℝ) ≤ 1 / 2 ^ 201 := by
      unfold η
      rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this]
  rw [hu] at er
  set r := sub64M m t kd with hrd
  have er' : |val r - (X - k / 64)| ≤ 1 / 2 ^ 58 + 1 / 2 ^ 200 := by
    have : 1 / 2 ^ 52 * |X - k / 64| ≤ 1 / 2 ^ 52 * (1 / 64) :=
      mul_le_mul_of_nonneg_left hkX (by norm_num)
    have : (1 : ℝ) / 2 ^ 52 * (1 / 64) = 1 / 2 ^ 58 := by norm_num
    linarith only [er, hη, this, ‹1 / 2 ^ 52 * |X - k / 64| ≤ 1 / 2 ^ 52 * (1 / 64)›]
  refine ⟨k, by omega, by omega, hrf, ?_, er'.trans (by norm_num), ?_⟩
  · have a := abs_le_of_sub er'
    have : (1 : ℝ) / 64 + (1 / 2 ^ 58 + 1 / 2 ^ 200) ≤ 1 / 63 := by norm_num
    linarith only [a, hkX, this]
  · have hbits := toNatBits_mod_normal s hsf (6755399441055744 + k) (-6)
      (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
    rw [hbits]; ring

/-- **`2^t` in any mode.** -/
theorem expM_spec (m : Mode) {t : Binary64} (ft : Fin64 t) (hlo : -152 ≤ val t)
    (hhi : val t ≤ 129) :
    Fin64 (expM m t) ∧ |val (expM m t) - (2 : ℝ) ^ val t| ≤ 1 / 2 ^ 45 * (2 : ℝ) ^ val t := by
  obtain ⟨k, k1, k2, fr, br, er, hb⟩ := redT m ft hlo hhi
  obtain ⟨f, e⟩ := e2CoreM_spec m Exp2.F32.Inst.inst Exp2.F32.Inst.poly63
    (toNatBits_lt64 (add64M m t (f64w wSH))) k1 k2 hb fr br
  refine ⟨f, ?_⟩
  change |val (e2CoreM _ _ _ _) - _| ≤ _
  set r := sub64M m t (sub64M m (add64M m t (f64w wSH)) (f64w wSH))
  generalize val (e2CoreM m Exp2.F32.Inst.W _ r) = E at e ⊢
  set d := val r - (val t - k / 64) with hd
  have eX : (2 : ℝ) ^ ((k : ℝ) / 64 + val r) = (2 : ℝ) ^ val t * (2 : ℝ) ^ d := by
    rw [← Mathri.Real.two_rpow_add]; congr 1; rw [hd]; ring
  have ed := two_rpow_sub_one_small56 er
  have p := Mathri.Real.two_rpow_pos (val t)
  rw [eX] at e
  have a1 : |(2 : ℝ) ^ val t * (2 : ℝ) ^ d - (2 : ℝ) ^ val t| ≤
      (2 : ℝ) ^ val t * (14 / 10 / 2 ^ 56) := by
    rw [← mul_sub_one, abs_mul, abs_of_pos p]; exact mul_le_mul_of_nonneg_left ed p.le
  have a2 : (2 : ℝ) ^ val t * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ val t * (101 / 100) := by
    have := abs_le_of_sub a1
    rw [abs_of_pos p] at this
    have b := le_abs_self ((2 : ℝ) ^ val t * (2 : ℝ) ^ d)
    linarith only [this, b, p]
  have t1 := abs_sub_le E ((2 : ℝ) ^ val t * (2 : ℝ) ^ d) ((2 : ℝ) ^ val t)
  linarith only [t1, e, a1, a2, p]

end Mathri.Pow.F32.Any
