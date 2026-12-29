/-
`1/Γ(1+z)` for `0 ≤ z ≤ 8` in binary64: `rgF`, the row of the table by the bits of `z + 16`, within `2^-33` relatively, for an argument
that is itself rounded (`rgF_near`).
-/
module

public import Mathri.Special.BetaincReg.F32.RgData
public import Mathri.Special.GammaInc.F32.Fn
import Mathri.Special.BetaincReg.F32.Cert.Rg
import Mathri.Special.BetaincReg.GamLip
import Mathri.Special.GammaInc.LoopsErr
import Mathri.Special.GammaInc.Words
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.P1.Kernel
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32
open Mathri.Erf (dq)

/-- The rows one after the other, 12 words each, up to 128 words. -/
def rgTab : List (BitVec 64) := (wR.flatten ++ List.replicate 20 0).map (BitVec.ofNat 64)

/-- The row of `w`, the word of `z + 16`. -/
def rgI (w : BitVec 64) : BitVec 32 := ((w >>> 48) &&& 15#64).setWidth 32 * 12#32

/-- `2(z - i) - 1`. -/
def rgT1 (Z : Binary64) (w : BitVec 64) : Binary64 :=
  let D := Z - (ExecFloat.Binary.ofNatBits ((w >>> 48) <<< 48).toNat - cN 16)
  D + D - cN 1

def rgF (Z : Binary64) : Binary64 :=
  let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Z + cN 16))
  let i := rgI w
  estF (sqs (rgT1 Z w) 4) ((List.range 12).map fun j : ℕ => ExecFloat.Binary.ofNatBits (rgTab.getD ((i + BitVec.ofNat 32 j).toNat % rgTab.length) 0).toNat)

private theorem tab_ok : rgTab.length = 128 ∧ ∀ i < 9, (List.range 12).map (fun j : ℕ => (rgTab.getD (12 * i + j) 0).toNat) = wR.getD i [] := by
  decide +kernel

/-- `(i+1)!`. -/
private def fc (i : ℕ) : ℕ := (i + 1).factorial

private theorem row_ok : ∀ i < 9, wsOK 1 (wR.getD i []) = true ∧ wR.getD i [] ≠ [] ∧ (wR.getD i []).length ≤ 2 ^ 4 ∧
    pabs ((wR.getD i []).map dq) 1 * fc i ≤ 16 := by decide +kernel

private theorem rp_le {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : ∀ i : ℕ, 0 ≤ rp f i ∧ rp f i ≤ fc i
  | 0 => by simp [rp, fc]
  | k + 1 => by
    obtain ⟨a, b⟩ := rp_le h0 h1 k
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    refine ⟨by rw [rp]; positivity, ?_⟩
    rw [rp, fc, Nat.factorial_succ]
    push_cast
    exact mul_le_mul (by linarith only [h1]) b a (by linarith only [k0])

private theorem word_val {a : ℕ} (h1 : 2 ^ 52 ≤ a) (h2 : a < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) ∧ val (ExecFloat.Binary.ofNatBits a : Binary64) = wordAbs a := by
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits a : Binary64) = a :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) := (fin_iff_word64 _).2 (by rw [hw]; omega)
  refine ⟨f, ?_⟩
  rw [val_word f (by rw [hw]; omega), hw, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)]

/-- The word of `z + 16`. -/
private theorem word16 {S : Binary64} (fS : Fin64 S) (h0 : 16 ≤ val S) (h1 : val S < 25) : ∃ (i : ℕ) (f : ℝ), i < 9 ∧ 0 ≤ f ∧ f ≤ 1 ∧
    val S = 16 + i + f ∧ (∀ j < 12, (rgI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits S)) + BitVec.ofNat 32 j).toNat = 12 * i + j) ∧
    Fin64 (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits S)) >>> 48) <<< 48).toNat) ∧
    val (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits S)) >>> 48) <<< 48).toNat) = 16 + i := by
  obtain ⟨w1, w2, w3⟩ := Mathri.Log2.l64_word fS (le_trans (by
    rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) (by linarith only [h0] : 1 ≤ val S))
  set w := ExecFloat.Binary.toNatBits S
  have lo : 1027 * 2 ^ 52 ≤ w := by
    by_contra h
    have := wordAbs_lt w1 (not_le.1 h)
    have e : wordAbs (1027 * 2 ^ 52) = 16 := by unfold wordAbs; norm_num
    rw [e, w3] at this; linarith only [this, h0]
  have hi : w < 1027 * 2 ^ 52 + 9 * 2 ^ 48 := by
    by_contra h
    have : wordAbs (1027 * 2 ^ 52 + 9 * 2 ^ 48) ≤ wordAbs w := by
      rcases (not_lt.1 h).eq_or_lt with h | h
      · rw [h]
      · exact (wordAbs_lt (by norm_num) h).le
    have e : wordAbs (1027 * 2 ^ 52 + 9 * 2 ^ 48) = 25 := by unfold wordAbs; norm_num
    rw [e, w3] at this; linarith only [this, h1]
  obtain ⟨i, m, hw, hm, hi9⟩ : ∃ i m, w = 1027 * 2 ^ 52 + i * 2 ^ 48 + m ∧ m < 2 ^ 48 ∧ i < 9 :=
    ⟨(w - 1027 * 2 ^ 52) / 2 ^ 48, (w - 1027 * 2 ^ 52) % 2 ^ 48, by omega, Nat.mod_lt _ (by norm_num), by omega⟩
  have sh : ((BitVec.ofNat 64 w) >>> 48).toNat = 16432 + i := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]; omega
  have sl : (((BitVec.ofNat 64 w) >>> 48) <<< 48).toNat = 1027 * 2 ^ 52 + i * 2 ^ 48 := by
    rw [BitVec.toNat_shiftLeft, sh, Nat.shiftLeft_eq]
    clear sh w1 w2 w3 lo hi hw
    omega
  have m1 : (m : ℝ) ≤ 2 ^ 48 := by exact_mod_cast hm.le
  obtain ⟨g1, g2⟩ := word_val (a := 1027 * 2 ^ 52 + i * 2 ^ 48) (by omega) (by omega)
  refine ⟨i, m / 2 ^ 48, hi9, by positivity, by rw [div_le_one (by positivity)]; exact m1, ?_, ?_, by rw [sl]; exact g1, ?_⟩
  · rw [← w3, hw]; unfold wordAbs
    rw [show (1027 * 2 ^ 52 + i * 2 ^ 48 + m) % 2 ^ 52 = i * 2 ^ 48 + m by omega, show (1027 * 2 ^ 52 + i * 2 ^ 48 + m) / 2 ^ 52 = 1027 by omega]
    push_cast; norm_num; ring
  · intro j hj
    have a : (rgI (BitVec.ofNat 64 w)).toNat = 12 * i := by
      unfold rgI
      rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_and, sh, show (15#64).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        show (12#32).toNat = 12 by decide]
      clear sh sl w1 w2 w3 lo hi hw
      have : (16432 + i) % 2 ^ 4 = i := by omega
      rw [this]; omega
    rw [BitVec.toNat_add, a, BitVec.toNat_ofNat]; omega
  · rw [sl, g2]; unfold wordAbs
    rw [show (1027 * 2 ^ 52 + i * 2 ^ 48) % 2 ^ 52 = i * 2 ^ 48 by omega, show (1027 * 2 ^ 52 + i * 2 ^ 48) / 2 ^ 52 = 1027 by omega]
    push_cast; norm_num; ring

private theorem rnd_abs {z y e M : ℝ} (h : |z - y| ≤ e) (hy : |y| ≤ M) (hM : 1 ≤ M) (he : e ≤ 1) : |Model.roundAt fmt z - y| ≤ e + M / 2 ^ 52 + 1 / 2 ^ 60 := by
  have E := roundAt_err z
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have η1 : η ≤ 1 / 2 ^ 60 := by norm_num [η]
  rw [u0] at E
  have a := abs_sub_le (Model.roundAt fmt z) z y
  have b := abs_sub_abs_le_abs_sub z y
  linarith only [E, η1, a, b, h, hy, he, hM]

private theorem big {z : ℝ} (h : |z| ≤ 100) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (7 : ℤ) ≤ 1023)))

/-- The index and the argument of the polynomial. -/
private theorem idx_near {Z : Binary64} (fZ : Fin64 Z) (h0 : 0 ≤ val Z) (h1 : val Z ≤ 8 + 1 / 2 ^ 40) : ∃ (i : ℕ) (f : ℝ), i < 9 ∧ 0 ≤ f ∧ f ≤ 1 ∧
    |val Z - (i + f)| ≤ 1 / 2 ^ 47 ∧ Ab 128 (rgT1 Z (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Z + cN 16)))) (2 * f - 1) 1 ∧
    ∀ j < 12, (rgI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Z + cN 16))) + BitVec.ofNat 32 j).toNat = 12 * i + j := by
  obtain ⟨f16, v16⟩ := cN_spec (n := 16) (by norm_num)
  obtain ⟨fo, vo⟩ := cN_spec (n := 1) (by norm_num)
  push_cast at v16 vo
  have z9 : val Z ≤ 9 := h1.trans (by norm_num)
  have fS : Fin64 (Z + cN 16) := add_fin fZ f16 (by rw [v16]; exact big (by rw [abs_le]; constructor <;> linarith only [h0, z9]))
  have eS := rnd_abs (z := val Z + 16) (y := val Z + 16) (e := 0) (M := 25) (by simp) (by rw [abs_le]; constructor <;> linarith only [h0, z9]) (by norm_num) (by norm_num)
  have vS := add_val fS
  rw [v16] at vS
  rw [← vS] at eS
  have s16 : 16 ≤ val (Z + cN 16) := by
    have := Model.roundAt_mono fmt (show (16 : ℝ) ≤ val Z + 16 by linarith only [h0])
    rwa [roundAt_of_onGrid (by simpa using onGrid_int 16 (by norm_num)), ← vS] at this
  have s25 : val (Z + cN 16) < 25 := by
    have := (abs_le.1 eS).2; norm_num at this h1 ⊢; linarith only [this, h1]
  obtain ⟨i, f, hi, f0, f1, e, hx, fI, vI⟩ := word16 fS s16 s25
  rw [e] at eS
  have hz : |val Z - (i + f)| ≤ 1 / 2 ^ 47 := by
    rw [abs_sub_comm, show (i : ℝ) + f - val Z = 16 + i + f - (val Z + 16) by ring]; exact eS.trans (by norm_num)
  refine ⟨i, f, hi, f0, f1, hz, ?_, hx⟩
  have i9 : (i : ℝ) ≤ 9 := by exact_mod_cast hi.le
  have i0 : (0 : ℝ) ≤ i := i.cast_nonneg
  unfold rgT1
  set I := (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Z + cN 16))) >>> 48) <<< 48).toNat : Binary64)
  have fJ : Fin64 (I - cN 16) := sub_fin fI f16 (by rw [vI, v16]; exact big (by rw [abs_le]; constructor <;> linarith only [i0, i9]))
  have vJ : val (I - cN 16) = i := by
    rw [sub_exact fJ (by rw [vI, v16, show (16 : ℝ) + i - 16 = ((i : ℤ) : ℝ) by push_cast; ring]; exact onGrid_int _ (by rw [abs_lt]; constructor <;> omega)), vI, v16]; ring
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have p47 : (1 : ℝ) / 2 ^ 47 ≤ 1 / 100 := by norm_num
  have fD : Fin64 (Z - (I - cN 16)) := sub_fin fZ fJ (by rw [vJ]; exact big (by rw [abs_le]; constructor <;> linarith only [z1, z2, f0, f1, p47]))
  have eD := rnd_abs (z := val Z - i) (y := f) (e := 1 / 2 ^ 47) (M := 1) (by rwa [sub_sub]) (by rw [abs_of_nonneg f0]; exact f1) le_rfl (by norm_num)
  rw [← vJ, ← sub_val fD] at eD
  set D := Z - (I - cN 16)
  obtain ⟨d1, d2⟩ := abs_le.1 eD
  have fE : Fin64 (D + D) := add_fin fD fD (big (by
    norm_num at d1 d2; rw [abs_le]; constructor <;> linarith only [d1, d2, f0, f1]))
  have eE := rnd_abs (z := val D + val D) (y := 2 * f) (e := 2 * (1 / 2 ^ 47 + 1 / 2 ^ 52 + 1 / 2 ^ 60)) (M := 2) (by
    rw [show val D + val D - 2 * f = 2 * (val D - f) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left eD (by norm_num)) (by rw [abs_of_nonneg (by linarith only [f0])]; linarith only [f1]) (by norm_num) (by norm_num)
  rw [← add_val fE] at eE
  obtain ⟨d3, d4⟩ := abs_le.1 eE
  have fT : Fin64 (D + D - cN 1) := sub_fin fE fo (by
    rw [vo]; apply big; norm_num at d3 d4; rw [abs_le]; constructor <;> linarith only [d3, d4, f0, f1])
  have b1 : |2 * f - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [f0, f1]
  have eT := rnd_abs (z := val (D + D) - 1) (y := 2 * f - 1) (e := 2 * (1 / 2 ^ 47 + 1 / 2 ^ 52 + 1 / 2 ^ 60) + 2 / 2 ^ 52 + 1 / 2 ^ 60) (M := 1) (by
    rw [show val (D + D) - 1 - (2 * f - 1) = val (D + D) - 2 * f by ring]; exact eE) b1 le_rfl (by norm_num)
  rw [← vo, ← sub_val fT, vo] at eT
  exact ⟨fT, b1, eT.trans (by norm_num)⟩

/-- **`1/Γ(1+z)`.** -/
theorem rgF_near {Z : Binary64} {z : ℝ} (fZ : Fin64 Z) (h0 : 0 ≤ val Z) (h1 : val Z ≤ 8 + 1 / 2 ^ 40) (z0 : 0 ≤ z) (hz : |val Z - z| ≤ 1 / 2 ^ 48) :
    Fin64 (rgF Z) ∧ |val (rgF Z) * Real.Gamma (1 + z) - 1| ≤ 1 / 2 ^ 33 := by
  obtain ⟨i, f, hi, f0, f1, e1, hT, hx⟩ := idx_near fZ h0 h1
  obtain ⟨o1, o2, o3, o4⟩ := row_ok i hi
  obtain ⟨L, tt⟩ := tab_ok
  have tab : ((List.range 12).map fun j : ℕ => (ExecFloat.Binary.ofNatBits (rgTab.getD ((rgI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Z + cN 16))) +
      BitVec.ofNat 32 j).toNat % rgTab.length) 0).toNat : Binary64)) = (wR.getD i []).map fun w => ExecFloat.Binary.ofNatBits w := by
    rw [← tt i hi, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp only [Function.comp]
    rw [hx j hj, L, Nat.mod_eq_of_lt (by omega)]
  have P := est_words (l := 4) (W := 1) o1 o2 o3 (hT.mono (m := 128) le_rfl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
  rw [← tab, show estC 4 0 128 = 1939 by decide] at P
  change Ab 1939 (rgF Z) _ _ at P
  refine ⟨P.1, ?_⟩
  -- the polynomial at `i + f`, times `Γ`
  have G := rg_near f0 f1 hi
  have i0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have gp : 0 < Real.Gamma (1 + i + f) := Real.Gamma_pos_of_pos (by linarith only [i0, f0])
  have gu : Real.Gamma (1 + i + f) ≤ fc i := by
    obtain ⟨a, b⟩ := rp_le f0 f1 i
    rw [gam_rp f0]
    exact (mul_le_mul (gam_le f0 f1) b a one_pos.le).trans (one_mul _).le
  have o4' : ((pabs ((wR.getD i []).map dq) 1 : ℚ) : ℝ) * fc i ≤ 16 := by have := (Rat.cast_le (K := ℝ)).2 o4; push_cast at this; exact this
  set Q := pv ((wR.getD i []).map dq) (2 * f - 1)
  have pa := (abs_nonneg _).trans P.2.1
  have s1 : |val (rgF Z) * Real.Gamma (1 + i + f) - 1| ≤ 1 / 2 ^ 37 + 1 / 2 ^ 34 := by
    have a := abs_add_le ((val (rgF Z) - Q) * Real.Gamma (1 + i + f)) (Q * Real.Gamma (1 + i + f) - 1)
    rw [show (val (rgF Z) - Q) * Real.Gamma (1 + i + f) + (Q * Real.Gamma (1 + i + f) - 1) = val (rgF Z) * Real.Gamma (1 + i + f) - 1 by ring,
      abs_mul, abs_of_pos gp] at a
    have b := mul_le_mul P.2.2 gu gp.le (by positivity)
    have c := mul_le_mul_of_nonneg_left o4' (by positivity : (0 : ℝ) ≤ (1939 : ℕ) / 2 ^ 52)
    norm_num at a b c G ⊢; linarith only [a, b, c, G]
  -- the argument
  have lip := gam_lip (u := 1 + i + f) (v := 1 + z) (by linarith only [i0, f0]) (by
      have : (i : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ hi
      linarith only [this, f1]) (by linarith only [z0]) (by
      have := (abs_le.1 hz).1; norm_num at this h1; linarith only [this, h1])
  have dz : |1 + z - (1 + i + f)| ≤ 1 / 2 ^ 46 := by
    have a := abs_sub_le z (val Z) (i + f)
    rw [abs_sub_comm z (val Z)] at a
    rw [show 1 + z - (1 + i + f) = z - (i + f) by ring]; norm_num at a hz e1 ⊢; linarith only [a, hz, e1]
  have gz : 0 < Real.Gamma (1 + z) := Real.Gamma_pos_of_pos (by linarith only [z0])
  have q := Real.abs_exp_sub_one_le (x := Real.log (Real.Gamma (1 + z)) - Real.log (Real.Gamma (1 + i + f))) (by norm_num at dz; linarith only [lip, dz])
  rw [Real.exp_sub, Real.exp_log gz, Real.exp_log gp] at q
  have q' : |Real.Gamma (1 + z) / Real.Gamma (1 + i + f) - 1| ≤ 1 / 2 ^ 42 := by norm_num at dz ⊢; linarith only [q, lip, dz]
  set ρ := Real.Gamma (1 + z) / Real.Gamma (1 + i + f) with hρ
  have e2 : val (rgF Z) * Real.Gamma (1 + z) = val (rgF Z) * Real.Gamma (1 + i + f) * ρ := by rw [hρ]; field_simp
  rw [e2]
  set V := val (rgF Z) * Real.Gamma (1 + i + f)
  have a := abs_add_le (V * (ρ - 1)) (V - 1)
  rw [show V * (ρ - 1) + (V - 1) = V * ρ - 1 by ring, abs_mul] at a
  have b := abs_sub_abs_le_abs_sub V 1
  rw [abs_one] at b
  have c := mul_le_mul (show |V| ≤ 2 by norm_num at s1; linarith only [b, s1]) q' (abs_nonneg _) (by norm_num)
  norm_num at a c s1 ⊢; linarith only [a, c, s1]

end Mathri.Special.BetaincReg.F32
