/-
The binary64 `log` without FMA in every rounding mode, on the arguments that a binary32 program gives
it: normal ones, where `Mathri.Log.F64.AnyMode.NoFma.Inst.any` is faithful in the directed modes and
within `16` ulp in round-to-nearest (`logAt_any`), so that a program in the caller's mode can call it.
-/
module

public import Mathri.Log.F64.AnyMode.NoFma.Inst
public import Mathri.Special.F32.LogAt
import Mathri.Log.F64.AnyMode.NoFma.Fns
import Mathri.Log.F64.AnyMode.NoFma.Sizes
import Mathri.Log.F64.AnyMode.NoFma.Spec
import Mathri.Log.F64.CR.FastData
import Mathri.F64.ModeDD
import Mathri.F64.Mode

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.Special.F32

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.F64.AnyMode.NoFma.Inst (P N hP hcE)

/-- `fixDD`'s value in round-to-nearest stays near `v`. -/
private theorem fixR_near (m : Mode) {V v : ℝ} (hv : 1 / 2 ^ 500 ≤ |v|) (hV : |V - v| ≤ 1 / 2 ^ 54 * |v|) :
    |fixR m V - v| ≤ 1 / 2 ^ 49 * |v| := by
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 900 := by norm_num [η]
  have htiny : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 300 * |v| :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left hv (by positivity))
  have err : ∀ z : ℝ, |Model.roundAt fmt z m - z| ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 900 := by
    intro z; have := roundAtM_err m z; rw [hu] at this; exact this.trans (add_le_add le_rfl hη)
  unfold fixR
  set y := Model.roundAt fmt V m with hy
  set e := Model.roundAt fmt (V - y) m with he
  set r := Model.roundAt fmt (y + 2 * e) m with hr
  have h1 : |y - V| ≤ 1 / 2 ^ 52 * |V| + 1 / 2 ^ 900 := err V
  have h2 : |e - (V - y)| ≤ 1 / 2 ^ 52 * |V - y| + 1 / 2 ^ 900 := err _
  have h3 : |r - (y + 2 * e)| ≤ 1 / 2 ^ 52 * |y + 2 * e| + 1 / 2 ^ 900 := err _
  have v0 := abs_nonneg v
  have Vb : |V| ≤ 101 / 100 * |v| := by
    have := abs_sub_abs_le_abs_sub V v
    norm_num at hV ⊢; linarith only [this, hV, v0]
  have d1 : |y - V| ≤ 102 / 100 / 2 ^ 52 * |v| := by
    linarith only [h1, Vb, htiny, v0]
  have d1' : |V - y| = |y - V| := abs_sub_comm _ _
  have eb : |e| ≤ 104 / 100 / 2 ^ 52 * |v| := by
    have := abs_sub_abs_le_abs_sub e (V - y)
    rw [d1'] at this h2
    linarith only [this, h2, d1, htiny, v0]
  have s : |y + 2 * e| ≤ 102 / 100 * |v| := by
    have e1 : y + 2 * e = V + (y - V) + 2 * e := by ring
    rw [e1]
    have a := abs_add_le (V + (y - V)) (2 * e)
    have b := abs_add_le V (y - V)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at a
    linarith only [a, b, Vb, d1, eb, v0]
  have t : |r - v| ≤ |r - (y + 2 * e)| + |y - V| + 2 * |e| + |V - v| := by
    have e1 : r - v = (r - (y + 2 * e)) + (y - V) + 2 * e + (V - v) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [t, h3, s, d1, eb, hV, htiny, v0]

/-- **The `log` of every mode**, from `2^-1000` up. -/
theorem log_any_norm (name : String) (m : Mode) :
    ∀ z : Binary64, Fin64 z → 1 / 2 ^ 1000 ≤ val z →
      Fin64 ((Mathri.Log.F64.AnyMode.NoFma.Inst.any name).runM m z) ∧
        |val ((Mathri.Log.F64.AnyMode.NoFma.Inst.any name).runM m z) - Real.log (val z)| ≤
          2 ^ 4 * ulp (Real.log (val z)) := by
  by_cases hd : m = .down ∨ m = .up ∨ m = .towardZero
  · have h := Mathri.Log.F64.AnyMode.NoFma.Inst.any_spec name hd
    intro z fz hz
    have hz0 : 0 < val z := lt_of_lt_of_le (by positivity) hz
    obtain ⟨f, e⟩ := h.1 z fz hz0
    have u0 : 0 ≤ ulp (Real.log (val z)) := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
    exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) u0)⟩
  intro z fz hz
  have hz0 : 0 < val z := lt_of_lt_of_le (by positivity) hz
  have u0 : 0 ≤ ulp (Real.log (val z)) := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  have hnorm : (2 : ℝ) ^ (-1022 : ℤ) ≤ val z := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 := by rw [zpow_neg, one_div]; norm_cast
    exact h1.trans (h2.le.trans hz)
  have hN : LnaNorm z := by
    have hs : ExecFloat.Binary.toNatBits z < 2 ^ 63 := by
      by_contra c
      exact absurd ((val_word_sign z fz).2.1 (by omega)) (not_le.2 hz0)
    have big : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits z := by
      by_contra c
      have h := (word_cmp fz (c := 2 ^ 52) (by norm_num)).1 (by rw [Nat.mod_eq_of_lt hs]; omega)
      rw [show wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) by unfold wordAbs; norm_num, abs_of_pos hz0] at h
      linarith only [h, hnorm]
    have w := (fin_iff_word64 z).1 fz
    rw [lna_norm_iff]
    omega
  rw [show (Mathri.Log.F64.AnyMode.NoFma.Inst.any name).runM m z = lnaPNF m true P N z
    from lnaPNFn_runM _ _ _ _ _ _]
  unfold lnaPNF
  rw [ite_eq_left hN]
  by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) = 0x3ff0000000000000#64
  · have one : val z = 1 := by
      have e : ExecFloat.Binary.toNatBits z = 0x3ff0000000000000 := by
        have := congrArg BitVec.toNat h1
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 z),
          show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl] at this
      rw [← ExecFloat.Binary.ofNatBits_toNatBits z, e]
      obtain ⟨-, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      rw [v, Rat.cast_one]
    rw [ite_eq_left h1, one, Real.log_one]
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨f, ?_⟩
    rw [v, Rat.cast_zero, sub_zero, abs_zero]
    have := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge 0)
    positivity
  rw [ite_eq_right h1]
  obtain ⟨E, hV⟩ := Mathri.Log.lna_end m Mathri.Log.F64.CR.FastData.poly hcE
    (Mathri.Log.lna_front m (e := true) hP (fun _ => rfl) fz hnorm (lna_ne_one fz h1)).1
  have hV := hV (by push_cast; norm_num)
  simp only [div_one] at hV E
  have t1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 62 := by
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t2 : (2 : ℝ) ^ 11 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have M0 := E.hM0
  have h1h : 1 / 2 ^ 62 ≤ |val (lnaH m true P N z)| := by
    have := E.hh
    change _ ≤ |val (lnaHi m (lnaS m P z) (lnaT m true P N z))|
    linarith only [this, M0]
  have hY : 1 / 2 ^ 500 ≤ |Real.log (val z)| :=
    le_trans (by norm_num : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 62) (by have := E.hY; linarith only [this, M0])
  have fh : Fin64 (lnaH m true P N z) := E.fh
  have fl : Fin64 (lnaL m true P N z) := E.fl
  have hlh : |val (lnaL m true P N z)| ≤ |val (lnaH m true P N z)| / 4 := E.hlh
  have hH : |val (lnaH m true P N z)| ≤ 2 ^ 11 := E.hH
  have hV' : |val (lnaH m true P N z) + val (lnaL m true P N z) - Real.log (val z)| ≤
      (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.log (val z)| := hV
  obtain ⟨f, v⟩ := fixDD_val m fh fl (t1.trans h1h) (hH.trans t2) hlh
  refine ⟨f, ?_⟩
  have key := fixR_near m hY (hV'.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  rw [v]
  refine key.trans ?_
  have := ulp_ge (Real.log (val z))
  norm_num only at this ⊢
  linarith only [this, abs_nonneg (Real.log (val z))]

/-- **The `log` of every mode**, on the arguments of a binary32 program. -/
theorem logAt_any (name : String) (m : Mode) :
    LogAt ((Mathri.Log.F64.AnyMode.NoFma.Inst.any name).runM m) := fun z fz hz =>
  log_any_norm name m z fz (le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hz)

end Mathri.Special.F32
