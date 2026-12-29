/-
The binary32 `i0e`, `i1e` and `i2` (`iFn`) keep their promises at one ulp, with FMA and without: the binary64 value that
is rounded is within `2^-26` relatively (`Mathri.Special.BesselIn.F32.ker_spec`), and from `|x| = 96` on `I₂` is beyond
`2^128`.
-/
module

public import Mathri.Special.BesselIn.F32.Ker
public import Mathri.Special.BesselIn.Spec
import Mathri.Exp2.F64.AnyMode.Data
import Mathri.Special.F32.RndClose26
import Mathri.F64.Exact
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Grid
import Mathri.F32.EFT
import Mathri.F32.Decode
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.BesselIn.F32

open Mathri.F64 Mathri.Special.BesselI Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Exp2.F64.AnyMode.Data (T512)

set_option exponentiation.threshold 2000
set_option maxRecDepth 2000

/-! ## The functions by the kernel -/

theorem iR_abs (n : ℕ) (x : ℝ) : iR n x = x ^ n * (Real.exp |x| * lapI n 0 |x|) := by
  have h1 := iR_eq_lap n |x|
  rw [iR_eq, sq_abs] at h1
  rw [iR_eq]
  by_cases h0 : x = 0
  · subst h0
    rw [abs_zero] at h1 ⊢
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h1
    · rw [zero_div, zero_pow hn.ne', zero_mul, zero_mul]
  · have ha : |x| ^ n ≠ 0 := pow_ne_zero _ (abs_ne_zero.2 h0)
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc] at h1
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc, mul_left_cancel₀ ha h1]

theorem i0eR_eq (x : ℝ) : i0eR x = lapN 0 |x| := by
  rw [i0eR, iR_abs, pow_zero, one_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; rfl

theorem i1eR_eq (x : ℝ) : i1eR x = x * lapN 1 |x| := by
  rw [i1eR, iR_abs, pow_one, mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rfl

theorem i2R_eq (x : ℝ) : iR 2 x = lapN 2 |x| * Real.exp |x| := by
  rw [iR_abs, lapN, sq_abs]; simp only [ite_true]; ring

/-! ## The words -/

/-- `|x|` and its word. -/
theorem abs_word {x : Binary32} (hx : F32.Fin32 x) :
    let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
    let a := extF (ExecFloat.Binary.ofNatBits ax.toNat)
    Fin64 a ∧ val a = |F32.val x| ∧ F32.OnGrid (val a) ∧ ax.toNat < (0x7f800000#32).toNat ∧
      val a < 2 ^ 128 ∧ ∀ c : ℕ, 2 ^ 23 ≤ c → (ax.toNat < c → val a < F32.wordAbs32 c) ∧ (¬ ax.toNat < c → F32.wordAbs32 c ≤ val a) := by
  intro ax a
  have e : (ExecFloat.Binary.ofNatBits ax.toNat : Binary32) = ExecFloat.Binary.abs x := by
    rw [show ax.toNat = ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) from (F32.toNatBits_abs x).symm,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have ha := F32.abs_fin hx
  obtain ⟨f, v⟩ := ext_spec ha
  have hv : val a = |F32.val x| := by rw [show a = extF (ExecFloat.Binary.abs x) from congrArg extF e, v, F32.val_abs hx]
  have hf : Fin64 a := by rw [show a = extF (ExecFloat.Binary.abs x) from congrArg extF e]; exact f
  refine ⟨hf, hv, ?_, F32.fin_ax hx, ?_, fun c hc => ?_⟩
  · rw [hv, ← F32.val_abs hx]; exact F32.onGrid_val ha
  · have := F32.abs_val_lt x hx
    rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) from rfl, zpow_natCast] at this
    rw [hv]; exact this
  · obtain ⟨c1, c2, c3⟩ := F32.word_cmp32 hx hc
    rw [show ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 from F32.ax_toNat x, hv]
    refine ⟨c1, fun h => ?_⟩
    rcases (not_lt.1 h).eq_or_lt with h' | h'
    · exact (c2 h'.symm).ge
    · exact (c3 h').le

theorem w31 : F32.wordAbs32 (0x41f80000#32).toNat = 31 := by
  rw [show (0x41f80000#32).toNat = 0x41f80000 from rfl]; unfold F32.wordAbs32; norm_num
theorem w96 : F32.wordAbs32 (0x42c00000#32).toNat = 96 := by
  rw [show (0x42c00000#32).toNat = 0x42c00000 from rfl]; unfold F32.wordAbs32; norm_num

theorem le_31 : 2 ^ 23 ≤ (0x41f80000#32).toNat := by decide +kernel
theorem le_96 : 2 ^ 23 ≤ (0x42c00000#32).toNat := by decide +kernel

/-- The least positive value. -/
theorem least {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) : 1 / 2 ^ 149 ≤ |F32.val x| := by
  obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hx
  rw [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  have hm : m ≠ 0 := by rintro rfl; rw [Int.cast_zero, zero_mul] at hv; exact h0 hv
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h2 : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
  rw [h2]
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left (by positivity) h1)

/-- The two zeros. -/
theorem zeros {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have h := F32.word_zero hx h0
  have hb := F32.bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with e | e
  · left; rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
  · right; rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## Beyond 96 -/

theorem i2_big {a : Binary64} (fa : Fin64 a) (h : 96 ≤ val a) (h1 : val a ≤ 2 ^ 128) :
    2 ^ 128 ≤ lapN 2 (val a) * Real.exp (val a) := by
  have hs := i2_low fa (by linarith only [h]) h1
  rw [lapN]; simp only [ite_true]
  set x := val a
  set L := x ^ 2 * lapI 2 0 x
  have a0 : 0 < x := by linarith only [h]
  have r : √x ≤ x := Real.sqrt_le_iff.2 ⟨a0.le, by nlinarith only [h]⟩
  have r0 : 0 < √x := Real.sqrt_pos.2 a0
  have L0 : 0 < L := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos r0.le (not_lt.1 hc); linarith only [this, hs]
  have h2 : 1 / 8 ≤ x * L := hs.trans (mul_le_mul_of_nonneg_right r L0.le)
  have e1 : 768 * 2 ^ 128 ≤ Real.exp 96 := by
    have a1 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 96
    rw [← Real.exp_nat_mul, mul_one] at a1
    refine le_trans ?_ (a1.trans (le_of_eq (by norm_num)))
    norm_num
  have e2 : Real.exp 96 * (x / 96) ≤ Real.exp x := by
    have a1 := Real.add_one_le_exp (x - 96)
    have a2 := mul_le_mul_of_nonneg_left (show x / 96 ≤ Real.exp (x - 96) by linarith only [a1, h]) (Real.exp_pos 96).le
    rwa [← Real.exp_add, add_sub_cancel] at a2
  have e3 : 8 * 2 ^ 128 * x ≤ Real.exp x := by
    refine le_trans ?_ e2
    have := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ x / 96)
    linarith only [this]
  have e4 := mul_le_mul_of_nonneg_left e3 L0.le
  have e5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * 2 ^ 128)
  linarith only [e4, e5]

/-! ## The programs -/

/-- `|x| < 2^128`, by the kernel. -/
private theorem ker_at (fma : Bool) {n : ℕ} (hn : n ≤ 2) {x : Binary32} (hx : F32.Fin32 x) (h2 : n = 2 → F32.val x ≠ 0) :
    let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
    let a := extF (ExecFloat.Binary.ofNatBits ax.toNat)
    Rl (ker fma n a ax) (lapN n |F32.val x|) (1 / 2 ^ 27 + 1 / 2 ^ 35) ∧ 1 / 2 ^ 400 ≤ lapN n |F32.val x| ∧
      lapN n |F32.val x| ≤ 2 ^ 32 := by
  intro ax a
  obtain ⟨fa, va, hg, hax, kinf, hc⟩ := abs_word hx
  have k31 := hc (0x41f80000#32).toNat le_31
  rw [w31] at k31
  have := ker_spec fma hn fa hg (by rw [va]; exact abs_nonneg _) kinf.le (fun h => by rw [va]; exact least hx (h2 h)) k31.1 k31.2
  rwa [va] at this

theorem i0_near (fma : Bool) : Near32 i0eR (iF fma 0) 0 := fun x hx => by
  obtain ⟨-, -, -, hax, -, -⟩ := abs_word hx
  obtain ⟨k, k1, -⟩ := ker_at fma (n := 0) (by norm_num) hx (by norm_num)
  unfold iF
  dsimp only
  rw [show cut 0 = 0x7f800000#32 from rfl, ite_eq_left hax, i0eR_eq]
  simp only [ite_true]
  exact k.rnd (le_trans (by positivity) k1) (by norm_num)

theorem i1_near (fma : Bool) : Near32 i1eR (iF fma 1) 0 := fun x hx => by
  obtain ⟨-, va, -, hax, hm, -⟩ := abs_word hx
  obtain ⟨k, k1, k2⟩ := ker_at fma (n := 1) (by norm_num) hx (by norm_num)
  rw [va] at hm
  unfold iF
  dsimp only
  rw [show cut 1 = 0x7f800000#32 from rfl, ite_eq_left hax, i1eR_eq]
  simp only [ite_true, one_ne_zero, ite_false]
  obtain ⟨fx, vx⟩ := ext_spec hx
  set y := ker fma 1 _ _
  set F := lapN 1 |F32.val x|
  set X := F32.val x
  have F0 : 0 < F := lt_of_lt_of_le (by positivity) k1
  obtain ⟨p0, p1⟩ := k.pos (by norm_num) F0
  have k3 := k.2
  have hb : |X * val y| ≤ 2 ^ 161 := by
    rw [abs_mul, abs_of_pos (by linarith only [p0, F0] : 0 < val y)]
    have := mul_le_mul hm.le (p1.trans (mul_le_mul_of_nonneg_left k2 (by norm_num))) (by linarith only [p0, F0]) (by positivity)
    norm_num at this ⊢; exact this
  have fm := mul_fin fx k.1 (by
    rw [vx]; refine hb.trans ?_
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have e := rn_err (val (extF x) * val y)
  rw [← mul_val fm, vx] at e
  refine rnd_close26 fm ?_
  have t := abs_sub_le (val (extF x * y)) (X * val y) (X * F)
  have e2 : |X * val y - X * F| ≤ |X * F| * (1 / 2 ^ 27 + 1 / 2 ^ 35) := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos F0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [k3]) (abs_nonneg _)
  have e3 := abs_le_of_sub e2
  have e4 := abs_nonneg (X * F)
  norm_num [-abs_mul] at t e e2 e3 ⊢
  linarith only [t, e, e2, e3, e4]

theorem i2_near (fma : Bool) : Near32 (iR 2) (iF fma 2) 0 := fun x hx => by
  by_cases h0 : F32.val x = 0
  · have hz : iF fma 2 x = F32.zero32 := by
      rcases zeros hx h0 with rfl | rfl <;> cases fma <;> decide +kernel
    rw [hz, h0, iR_abs, zero_pow two_ne_zero, zero_mul]
    obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    left
    refine ⟨zf, ?_⟩
    rw [show F32.val F32.zero32 = 0 by rw [F32.zero32, zv, Rat.cast_zero], sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (by positivity) (F32.ulp_ge _))
  obtain ⟨fa, va, -, hax, hm, hc⟩ := abs_word hx
  obtain ⟨k, k1, k2⟩ := ker_at fma (n := 2) le_rfl hx (fun _ => h0)
  have h96 := hc (0x42c00000#32).toNat le_96
  rw [w96, va] at h96
  rw [va] at hm
  unfold iF
  dsimp only
  rw [i2R_eq, show cut 2 = 0x42c00000#32 from rfl]
  by_cases h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x42c00000#32).toNat
  · rw [ite_eq_left h]
    simp only [two_ne_zero, ite_false, OfNat.ofNat_ne_one]
    have h9 := h96.1 h
    have p := abs_nonneg (F32.val x)
    obtain ⟨fe, ee, -⟩ := Mathri.Exp.expE_spec Mathri.Exp2.F64.AnyMode.Data.tab512OK .nearest fa
      (by rw [va, abs_abs]; linarith only [h9])
    rw [va] at ee
    have e0 : 1 ≤ Real.exp |F32.val x| := Real.one_le_exp p
    have e1 : Real.exp |F32.val x| ≤ 2 ^ 192 := by
      have a1 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 96
      rw [← Real.exp_nat_mul, mul_one] at a1
      refine (Real.exp_le_exp.2 h9.le).trans (le_trans (le_of_eq (by norm_num)) (a1.trans ?_))
      norm_num
    have F0 : 0 < lapN 2 |F32.val x| := lt_of_lt_of_le (by positivity) k1
    have m := k.mul (show Rl _ _ (5 / 2 ^ 54) from ⟨fe, ee⟩) (by positivity) (by positivity) (by norm_num) (by norm_num) F0
      (Real.exp_pos _) (by
        have := mul_le_mul k1 e0 (by norm_num) F0.le
        exact le_trans (by norm_num) this) ((mul_le_mul k2 e1 (Real.exp_pos _).le (by positivity)).trans (by norm_num))
    exact m.rnd (by positivity) (by norm_num)
  · rw [ite_eq_right h]
    have b := i2_big fa (by rw [va]; exact h96.2 h) (by rw [va]; exact hm.le)
    rw [va] at b
    have b0 := lt_of_lt_of_le (by positivity) b
    right
    refine ⟨?_, ?_⟩
    · have hn : ¬ (0x7f800000#32).toNat < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat :=
        not_lt.2 hax.le
      unfold coldI
      rw [ite_eq_right hn, Pow.infOf32, ite_eq_right (not_lt.2 b0.le)]
      rfl
    · rw [Pow.max32, abs_of_pos b0]
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (0 : ℤ)) (le_trans (by positivity) (F32.ulp_ge (lapN 2 |F32.val x| * Real.exp |F32.val x|)))
      have h104 : (0 : ℝ) < 2 ^ 104 := by positivity
      exact (sub_lt_self _ h104).trans_le (b.trans (le_add_of_nonneg_right this))

theorem ends (fma : Bool) (n : ℕ) : Ends32 (iF fma n) (ExecFloat.Binary.ofNatBits (coldI n 0x7f800000#32 0x7f800000#32).toNat)
    (ExecFloat.Binary.ofNatBits (coldI n 0xff800000#32 0x7f800000#32).toNat) := by
  have hcut : (cut n).toNat ≤ (0x7f800000#32).toNat := by unfold cut; split_ifs <;> decide
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have h : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = (0x7f800000#32).toNat + 1 from rfl] at h
    unfold iF
    dsimp only
    rw [ite_eq_right (by omega), coldI, ite_eq_left (by omega)]
    decide
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.inf32) = 0x7f800000#32 := by decide +kernel
    unfold iF
    dsimp only
    rw [e, show 0x7f800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 from rfl, ite_eq_right (not_lt.2 hcut)]
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.ninf32) = 0xff800000#32 := by decide +kernel
    unfold iF
    dsimp only
    rw [e, show 0xff800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 from rfl, ite_eq_right (not_lt.2 hcut)]

theorem i0e_spec (fma : Bool) (name : String) : I0eSpec32 (iFn fma 0 name).run 0 := by
  rw [show (iFn fma 0 name).run = iF fma 0 from funext (iFn_run fma 0 name)]
  exact ⟨i0_near fma, ends fma 0⟩

theorem i1e_spec (fma : Bool) (name : String) : I1eSpec32 (iFn fma 1 name).run 0 := by
  rw [show (iFn fma 1 name).run = iF fma 1 from funext (iFn_run fma 1 name)]
  refine ⟨i1_near fma, ends fma 1, fun x hx h0 => ?_⟩
  rcases zeros hx h0 with rfl | rfl <;> cases fma <;> decide +kernel

theorem i2_spec (fma : Bool) (name : String) : I2Spec32 (iFn fma 2 name).run 0 := by
  rw [show (iFn fma 2 name).run = iF fma 2 from funext (iFn_run fma 2 name)]
  exact ⟨i2_near fma, ends fma 2⟩

end Mathri.Special.BesselIn.F32
