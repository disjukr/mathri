/-
**The binary64 `asind`, `acosd` and `atand` are within one ulp** (`asindF_spec`, `acosdF_spec`, `atandF_spec`), with
FMA and without, with no axiom: their cores (`asinD_ok`, `acosD_core`, `atanD_ok`) and, off the cores' ranges,

* `x·RN(180/π)`: `RN(180/π)` is above `180/π` by at most `0.626·2^-54` relative, and `arcsin x` above `x` by at most
  `0.667·2^-54` below `2^-26`, on the other side of the difference; `arctan x` is within `2^-120` of `x` below `2^-60`;
* `90` for a tiny `x` in `acosd` and a huge one in `atand`, within `2^-48`, where an ulp is `2^-46`.
-/
module

public import Mathri.Special.ArcDeg.F64.Shell
public import Mathri.Special.ArcDeg.F64.Spec
import Mathri.Atan.F64.PnShell
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecWord
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.P0.AsinSpec
import Mathri.Atanpi.F64.P0.Spec
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.ArcsinTaylor
import Mathri.Real.Atan
import Mathri.Special.ArcDeg.F64.AsinArc
import Mathri.Special.ArcDeg.F64.AtanKer
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.ArcDeg.F64

open Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The real functions -/

private theorem asR (x : ℝ) : asindR x = Real.arcsin x * (180 / Real.pi) := by unfold asindR asinpiR; ring
private theorem acR (x : ℝ) : acosdR x = Real.arccos x * (180 / Real.pi) := by unfold acosdR acospiR; ring
private theorem atDR (x : ℝ) : atandR x = Real.arctan x * (180 / Real.pi) := by unfold atandR atanpiR; ring

private theorem asR_neg (t : ℝ) : asindR (-t) = -asindR t := by unfold asindR; rw [asinpiR_neg]; ring
private theorem atR_neg (t : ℝ) : atandR (-t) = -atandR t := by unfold atandR; rw [atanpiR_neg]; ring

/-- `RN(180/π)` against `180/π`. -/
private theorem kapD : 5729 / 100 ≤ 180 / Real.pi ∧ 180 / Real.pi ≤ 573 / 10 ∧
    0 ≤ 1007958012753983 / 2 ^ 44 - 180 / Real.pi ∧
      1007958012753983 / 2 ^ 44 - 180 / Real.pi ≤ 626 / 1000 / 2 ^ 54 * (180 / Real.pi) := by
  have h := piQ_near
  have hv : (piQ : ℝ) = 108315241484954818046902227470560947936 / 2 ^ 128 := by unfold piQ; push_cast; ring
  have k := abs_le.1 h
  rw [hv] at k
  rw [show 180 / Real.pi = 180 * (1 / Real.pi) by ring]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [k.1, k.2]

private theorem k180v : Fin64 (d64 wK180) ∧ val (d64 wK180) = 1007958012753983 / 2 ^ 44 := by
  obtain ⟨f, v⟩ := of_decodes (w := wK180) (q := 1007958012753983 / 2 ^ 44) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wK180) = _ from v]; norm_num⟩

private theorem w90 : Fin64 (d64 wD90) ∧ val (d64 wD90) = 90 := by
  obtain ⟨f, v⟩ := of_decodes (w := wD90) (q := 90) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wD90) = _ from v]; norm_num⟩

/-! ## The tiny inputs -/

/-- `t·RN(180/π)` against `s·180/π`, for `s` within `0.667·2^-54` of `t`. -/
private theorem tiny_pos {t s : ℝ} (h0 : 0 < t) (hs : |s - t| ≤ 667 / 1000 / 2 ^ 54 * t) (hs0 : t - 1 / 2 ^ 100 * t ≤ s) :
    |t * (1007958012753983 / 2 ^ 44) - s * (180 / Real.pi)| ≤ 7 / 10 / 2 ^ 54 * (s * (180 / Real.pi)) ∧
      0 ≤ s * (180 / Real.pi) := by
  obtain ⟨i0, i1, d0, d1⟩ := kapD
  generalize 180 / Real.pi = κ at *
  have hκ : 0 ≤ κ := by linarith only [i0]
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have e : t * (1007958012753983 / 2 ^ 44) - s * κ = t * (1007958012753983 / 2 ^ 44 - κ) - (s - t) * κ := by ring
  have g1 := mul_nonneg h0.le d0
  have g2 := mul_le_mul_of_nonneg_left d1 h0.le
  have g3 := mul_le_mul_of_nonneg_right s2 hκ
  have g4 := mul_le_mul_of_nonneg_right hs0 hκ
  have g5 : 0 ≤ t * κ := mul_nonneg h0.le hκ
  rw [e, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith only [g1, g2, g3, g4, g5]

/-- **The tiny path**: `RN(x·RN(180/π))` is faithful for `g = 180/π·f`, `f` odd and close to the identity. -/
private theorem tiny_ok {f g : ℝ → ℝ} (hg : ∀ x, g x = f x * (180 / Real.pi)) (hodd : ∀ t, f (-t) = -f t)
    {X : ℝ} (h0 : f 0 = 0)
    (hf : ∀ t, 0 < t → t ≤ X → |f t - t| ≤ 667 / 1000 / 2 ^ 54 * t ∧ t - 1 / 2 ^ 100 * t ≤ f t)
    {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ X) (hX : X ≤ 1) :
    Fin64 (x * d64 wK180) ∧ |val (x * d64 wK180) - g (val x)| ≤ 2 ^ (0 : ℤ) * ulp (g (val x)) := by
  obtain ⟨fk, vk⟩ := k180v
  obtain ⟨fd, vd⟩ := mul_ok hx fk (by
    rw [vk]
    refine (pm (h.trans hX) (le_refl _)).trans ?_
    norm_num [abs_of_pos])
  refine ⟨fd, ?_⟩
  rw [vd, vk, zpow_zero, one_mul]
  apply faithful
  have hu := ulp_ge (g (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have k : |val x * (1007958012753983 / 2 ^ 44) - g (val x)| ≤ 7 / 10 / 2 ^ 54 * |g (val x)| := by
    rw [hg]
    rcases lt_trichotomy (val x) 0 with hn | hz | hp
    · rw [abs_of_neg hn] at h
      obtain ⟨a1, a2⟩ := hf (-val x) (by linarith only [hn]) h
      obtain ⟨k1, k2⟩ := tiny_pos (by linarith only [hn]) a1 a2
      rw [hodd] at k1 k2
      rw [abs_of_nonpos (a := f (val x) * (180 / Real.pi)) (by linarith only [k2]),
        show val x * (1007958012753983 / 2 ^ 44) - f (val x) * (180 / Real.pi) =
          -(-val x * (1007958012753983 / 2 ^ 44) - -f (val x) * (180 / Real.pi)) by ring, abs_neg]
      linarith only [k1]
    · rw [hz, h0]; norm_num
    · rw [abs_of_pos hp] at h
      obtain ⟨a1, a2⟩ := hf (val x) hp h
      obtain ⟨k1, k2⟩ := tiny_pos hp a1 a2
      rw [abs_of_nonneg k2]; exact k1
  linarith only [k, hu, abs_nonneg (g (val x))]

private theorem asin_near : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 ^ 26 →
    |Real.arcsin t - t| ≤ 667 / 1000 / 2 ^ 54 * t ∧ t - 1 / 2 ^ 100 * t ≤ Real.arcsin t := by
  intro t h0 h1
  obtain ⟨l, u⟩ := Mathri.Real.arcsin_taylor3 h0 (h1.trans (by norm_num))
  have ht2 : t ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  have a3 : t ^ 3 ≤ t * (1 / 2 ^ 52) := by
    rw [show t ^ 3 = t * t ^ 2 by ring]; exact mul_le_mul_of_nonneg_left ht2 h0.le
  have a5 : t ^ 5 ≤ t * (1 / 2 ^ 104) := by
    rw [show t ^ 5 = t * (t ^ 2) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (sq_nonneg t) ht2 2).trans (by norm_num)) h0.le
  have a30 : 0 ≤ t ^ 3 := by positivity
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith only [l, u, a3, a5, a30, h0]

private theorem atan_near : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 ^ 60 →
    |Real.arctan t - t| ≤ 667 / 1000 / 2 ^ 54 * t ∧ t - 1 / 2 ^ 100 * t ≤ Real.arctan t := by
  intro t h0 h1
  have ht2 : t ^ 2 ≤ 1 / 2 ^ 120 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  have hu : Real.arctan t ≤ t := by
    have := Mathri.Real.abs_arctan_le t; rw [abs_of_pos h0] at this; exact (le_abs_self _).trans this
  have hl : t - 1 / 2 ^ 120 * t ≤ Real.arctan t := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan h0.le)
    rw [le_div_iff₀ (by positivity)]
    have k1 := mul_le_mul_of_nonneg_left ht2 h0.le
    have k2 : 0 ≤ t * t ^ 2 := by positivity
    linarith only [k1, k2]
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith only [hu, hl, h0]

/-- `90` against a result within `2^-48` of it. -/
private theorem near90 {f : ℝ} (h : |90 - f| ≤ 1 / 2 ^ 46) : |90 - f| ≤ 2 ^ (0 : ℤ) * ulp f := by
  have h' := abs_le.1 h
  have hu := ulp_ge_pow (v := f) (E := 6) (by rw [abs_of_pos (by linarith only [h'.2])]; norm_num; linarith only [h'.2])
  rw [show (2 : ℝ) ^ ((6 : ℤ) - 52) = 1 / 2 ^ 46 by norm_num] at hu
  rw [zpow_zero, one_mul]; exact h.trans hu

/-! ## The odd functions -/

/-- The core on its range. -/
private theorem odd_core {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {lo len : BitVec 64}
    {K rest : Binary64 → Binary64} {p : ℤ} (h0 : 2 ^ 52 ≤ lo.toNat) (hK : QuickCoreOK g lo len K p) {x : Binary64}
    (hx : Fin64 x) (h : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat) :
    Fin64 (quickOddF lo len K rest x) ∧
      |val (quickOddF lo len K rest x) - g (val x)| ≤ 2 ^ p * ulp (g (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
  have hm := hK _ _ fa ta h.1 h.2 va
  unfold quickOddF
  rw [ite_eq_left (by rw [BitVec.toNat_sub, sp64_absW]; have := lo.isLt; omega)]
  rw [va] at hm
  exact pn_odd hodd hx hn hm.1 hm.2

/-- Off the range the program is `rest`. -/
private theorem odd_out {lo len : BitVec 64} (K rest : Binary64 → Binary64) {x : Binary64}
    (hl : lo.toNat + len.toNat ≤ 2 ^ 63)
    (h : ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat)) :
    quickOddF lo len K rest x = rest x := by
  unfold quickOddF
  refine ite_eq_right (fun hc => h ?_)
  rw [BitVec.toNat_sub, sp64_absW] at hc
  have := lo.isLt
  omega

/-- A zero times `RN(180/π)` is that zero. -/
private theorem zero_out {x : Binary64} (hx : Fin64 x) (hv : val x = 0) : x * d64 wK180 = x := by
  have hw := sp64_zero hx hv
  have hb := toNatBits_lt64 x
  have hxx : x = d64 (ExecFloat.Binary.toNatBits x) := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (show ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 by omega) with h | h <;>
    rw [h] at hxx <;> rw [hxx] <;> decide +kernel

private theorem sgn90 {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h : |90 - g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63))| ≤ 1 / 2 ^ 46) :
    Fin64 (a64Sgn (d64 wD90) x) ∧ |val (a64Sgn (d64 wD90) x) - g (val x)| ≤ 2 ^ (0 : ℤ) * ulp (g (val x)) :=
  pn_odd hodd hx hn w90.1 (by rw [w90.2]; exact near90 h)

/-- **`asind`**. -/
theorem asindF_spec (b : Bool) : AsinDSpec64 (asindF b) 0 := by
  have hw1 : (0x3e50000000000000#64).toNat = 0x3e50000000000000 := rfl
  have hw2 : (0x01a0000000000000#64).toNat = 0x01a0000000000000 := rfl
  have out : ∀ x : Binary64, ¬ (0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000) → asindF b x = asindRest x := fun x hx =>
    odd_out _ _ (by rw [hw1, hw2]; norm_num) (by rw [hw1, hw2]; exact hx)
  refine ⟨fun x hx h1 => ?_, fun x hx hv => ?_, fun x hx => ?_⟩
  · rw [← asR]
    by_cases hc : 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000
    · exact odd_core asR_neg (by rw [hw1]; norm_num) (asinD_ok b) hx (by rw [hw1, hw2]; exact hc)
    rw [out x hc]
    unfold asindRest; rw [sp64_absW]
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
    · rw [ite_eq_left h2]
      have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
      rw [sp64_wa_as, max_eq_left (by norm_num)] at this
      exact tiny_ok asR Real.arcsin_neg Real.arcsin_zero asin_near hx this (by norm_num)
    rw [ite_eq_right h2]
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000001 := by
      by_contra h3
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (show wOne64 + 1 ≤ _ from not_lt.1 h3)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 h1)
    rw [ite_eq_left h3]
    refine sgn90 asR_neg hx hn ?_
    rw [show ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 by unfold wOne64; omega, sp64_wa_one, asR,
      Real.arcsin_one, show 90 - Real.pi / 2 * (180 / Real.pi) = 0 by field_simp; norm_num, abs_zero]
    positivity
  · have hw := sp64_zero hx hv
    rw [out x (by rw [hw]; norm_num)]
    unfold asindRest; rw [sp64_absW, hw, ite_eq_left (by norm_num)]
    exact zero_out hx hv
  · have h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000001 := fun h => hx (sp64_dom h)
    rw [out x (fun hc => h3 (by omega))]
    unfold asindRest; rw [sp64_absW, ite_eq_right (by omega), ite_eq_right h3]
    exact sp64_isNaN_nan

/-- `arctan` from `2^54` on. -/
private theorem atan_huge {t : ℝ} (h : 2 ^ 54 ≤ t) : |90 - atandR t| ≤ 1 / 2 ^ 46 := by
  obtain ⟨i0, i1, -, -⟩ := kapD
  have ht : 0 < t := lt_of_lt_of_le (by positivity) h
  have k1 := Real.arctan_inv_of_pos ht
  have k2 := Mathri.Real.abs_arctan_le t⁻¹
  have k3 : |t⁻¹| ≤ 1 / 2 ^ 54 := by
    rw [abs_of_pos (inv_pos.2 ht), inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h
  have e : 90 - atandR t = Real.arctan t⁻¹ * (180 / Real.pi) := by
    rw [atDR, k1]; field_simp; ring
  rw [e]
  have := pm (k2.trans k3) (show |180 / Real.pi| ≤ 573 / 10 by rw [abs_of_nonneg (by linarith only [i0])]; exact i1)
  linarith only [this]

private theorem wa60 : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by unfold wordAbs; norm_num

set_option maxRecDepth 8000 in
/-- Below the word of `2^-60`. -/
private theorem lt60 {x : Binary64} (hx : Fin64 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000) :
    |val x| ≤ 1 / 2 ^ 60 := by
  by_cases hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
  · have k := sp64_lt hn h
    rw [← (sp64_abs hx hn).2.2.2, wa60] at k
    exact k.le
  · have k := abs_val_lt_of_word (not_le.1 hn)
    have e : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num] at e
    exact k.le.trans e

/-- **`atand`**. -/
theorem atandF_spec (b : Bool) : AtanDSpec64 (atandF b) 0 := by
  have hw1 : (0x3c30000000000000#64).toNat = 0x3c30000000000000 := rfl
  have hw2 : (0x0720000000000000#64).toNat = 0x0720000000000000 := rfl
  have out : ∀ x : Binary64, ¬ (0x3c30000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000) → atandF b x = atandRest x := fun x hx =>
    odd_out _ _ (by rw [hw1, hw2]; norm_num) (by rw [hw1, hw2]; exact hx)
  refine ⟨fun x hx => ?_, fun x hx hv => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [← atDR]
    by_cases hc : 0x3c30000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000
    · exact odd_core atR_neg (by rw [hw1]; norm_num) (atanD_ok b) hx (by rw [hw1, hw2]; exact hc)
    rw [out x hc]
    unfold atandRest; rw [sp64_absW]
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000
    · rw [ite_eq_left h2]
      have hlt := lt60 hx h2
      exact tiny_ok atDR Real.arctan_neg Real.arctan_zero atan_near hx hlt (by norm_num)
    rw [ite_eq_right h2]
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have := sp64_fin_lt hx
    rw [ite_eq_left (by omega)]
    refine sgn90 atR_neg hx hn (atan_huge ?_)
    refine le_trans (by unfold wordAbs; norm_num) (sp64_le (a := 0x4350000000000000) (by norm_num) (by omega))
  · have hw := sp64_zero hx hv
    rw [out x (by rw [hw]; norm_num)]
    unfold atandRest; rw [sp64_absW, hw, ite_eq_left (by norm_num)]
    exact zero_out hx hv
  · rw [out _ (by rw [sp64_inf_val]; norm_num)]; decide +kernel
  · rw [out _ (by rw [sp64_ninf_val]; norm_num)]; decide +kernel
  · have := sp64_nan_word hx
    rw [out x (by omega)]
    unfold atandRest; rw [sp64_absW, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact sp64_isNaN_nan

/-- **`acosd`**. -/
theorem acosdF_spec (b : Bool) : AcosDSpec64 (acosdF b) 0 := by
  obtain ⟨i0, i1, -, -⟩ := kapD
  have hin : ∀ x : Binary64, (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat ↔
      0x3c80000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
    intro x
    rw [BitVec.toNat_sub, sp64_absW]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
  · rw [← acR]
    unfold acosdF quickAcospiF
    by_cases hc : (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat
    · rw [ite_eq_left hc]
      obtain ⟨h0', h1'⟩ := (hin x).1 hc
      obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx (by omega)
      rw [← va] at hxa
      have := acosD_core b hx fa hxa
        (by rw [va, ← sp64_wa_ac]; exact sp64_le (by norm_num) h0')
        (by rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) h1')
      exact ⟨this.1, by rw [zpow_zero, one_mul]; exact this.2⟩
    rw [ite_eq_right hc]
    rw [hin] at hc
    unfold acosdRest; rw [sp64_absW]
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c80000000000000
    · rw [ite_eq_left h2]
      have h := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
      rw [sp64_wa_ac, max_self] at h
      refine ⟨w90.1, ?_⟩
      rw [w90.2]
      refine near90 ?_
      have e : 90 - acosdR (val x) = Real.arcsin (val x) * (180 / Real.pi) := by
        rw [acR, Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp; ring
      rw [e]
      have := pm ((sp64_asin_small (h.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left h (by norm_num)))
        (show |180 / Real.pi| ≤ 573 / 10 by rw [abs_of_nonneg (by linarith only [i0])]; exact i1)
      linarith only [this]
    rw [ite_eq_right h2]
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000001 := by
      by_contra h3
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (show wOne64 + 1 ≤ _ from not_lt.1 h3)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 h1)
    rw [ite_eq_left h3]
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by unfold wOne64; omega
    have hz : ∀ v : ℝ, (0 : ℝ) ≤ 2 ^ (0 : ℤ) * ulp v := fun v =>
      le_trans (by positivity) (mul_le_mul_of_nonneg_left (ulp_ge v) (by positivity))
    have hb : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
    have hvx := sp64_val_sign hx hn
    rw [he, sp64_wa_one, mul_one] at hvx
    rw [sp64_bits, hb]
    by_cases h4 : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left h4] at hvx ⊢
      obtain ⟨fz, vz⟩ := sp64_zero64
      refine ⟨fz, ?_⟩
      rw [vz, hvx, acR, Real.arccos_one, zero_mul, sub_zero, abs_zero]
      exact hz _
    · rw [ite_eq_right h4] at hvx ⊢
      obtain ⟨fz, vz⟩ := d180
      refine ⟨fz, ?_⟩
      rw [vz, hvx, acR, Real.arccos_neg_one, show 180 - Real.pi * (180 / Real.pi) = 0 by field_simp; ring, abs_zero]
      exact hz _
  · have h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000001 := fun h => hx (sp64_dom h)
    unfold acosdF quickAcospiF
    rw [ite_eq_right (fun hc => h3 (by have := (hin x).1 hc; omega))]
    unfold acosdRest; rw [sp64_absW, ite_eq_right (by omega), ite_eq_right h3]
    exact sp64_isNaN_nan

end Mathri.Special.ArcDeg.F64
