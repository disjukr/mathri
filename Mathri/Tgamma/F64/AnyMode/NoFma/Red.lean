/-
The reduction of the quick kernel of `tgamma` without FMA in any rounding mode: `z` (`redM`) and the
divisor (`divM_red`).
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.Ker
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Abs
import Mathri.F64.FastSum
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma Mathri.Tgamma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Lgamma.F64.QuickData (tgT)

set_option maxRecDepth 10000

/-! ## The reduction -/

private theorem one_spec : Fin64 (fw 0x3ff0000000000000) ∧ val (fw 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold fw; rw [v]; norm_num⟩

theorem big64 : ∀ x : ℝ, x ≤ 2 ^ 64 → x ≤ 2 ^ (1023 : ℤ) := fun x h => h.trans (by
  rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- The double with the word of the `n`th center. -/
private theorem shVal (n : ℕ) (hn : n < 128) :
    let c0 := (ExecFloat.Binary.ofNatBits (wQ47 - 51 + n) : Binary64)
    Fin64 c0 ∧ val c0 = ((6755399441055744 + ((n : ℤ) - 51) : ℤ) : ℝ) * 2 ^ (-5 : ℤ) := by
  intro c0
  have hs : ExecFloat.Binary.toNatBits c0 = wQ47 - 51 + n :=
    toNatBits_ofNatBits_lt _ (by unfold wQ47; omega)
  have hsf : Fin64 c0 := (fin_iff_word64 _).2 (by rw [hs]; unfold wQ47; omega)
  refine ⟨hsf, ?_⟩
  have hv := val_word hsf (by rw [hs]; unfold wQ47; omega)
  rw [hs, ite_eq_left (by unfold wQ47; omega), one_mul,
    Nat.mod_eq_of_lt (by unfold wQ47; omega)] at hv
  rw [hv]
  unfold wordAbs wQ47
  rw [show (0x42e8000000000000 - 51 + n) / 2 ^ 52 = 1070 by omega,
    show 2 ^ 52 + (0x42e8000000000000 - 51 + n) % 2 ^ 52 = 6755399441055744 - 51 + n by omega,
    show (((1070 : ℕ) : ℤ) - 1075) = -5 by norm_num]
  congr 1
  have : ((6755399441055744 - 51 + n : ℕ) : ℤ) = 6755399441055744 + ((n : ℤ) - 51) := by omega
  exact_mod_cast this

/-- **The reduction**: `x` is finite, `z` is `x` less the center of the cell, exactly. -/
theorem redM (m : Mode) {x : Binary64} (h : domM m x) :
    let n := (jM m x).toNat
    n < 128 ∧ Fin64 x ∧ |val x - ((n : ℝ) - 51) / 32| ≤ 1 / 64 ∧ Fin64 (zM m x) ∧
      |val (zM m x)| ≤ 1 / 64 ∧ val (zM m x) = val x - ((n : ℝ) - 51) / 32 := by
  intro n
  obtain ⟨hj, hx, hz, -⟩ := h
  have hn : (jM m x).toNat = n := rfl
  clear_value n
  rw [hn] at hj
  rw [word64_abs_toNat] at hx
  have hx' : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4010000000000000 := hx
  have fx : Fin64 x := fin_of_magword (by omega)
  have x4 : |val x| < 4 := by
    have := abs_lt_of_word fx (T := 1025) (by norm_num) (by omega)
    exact this.trans_le (by norm_num)
  have p7 : (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 := by norm_num
  -- the center
  have hw : (jM m x + BitVec.ofNat 64 (wQ47 - 51)).toNat = wQ47 - 51 + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hn]
    unfold wQ47; omega
  obtain ⟨hsf, hsv⟩ := shVal n hj
  rw [← hw] at hsf hsv
  set c0 := (ExecFloat.Binary.ofNatBits
    (jM m x + BitVec.ofNat 64 (wQ47 - 51)).toNat : Binary64) with hc0
  obtain ⟨hMf, hMv⟩ : Fin64 (fw wQ47) ∧ val (fw wQ47) = 6755399441055744 * 2 ^ (-5 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wQ47) (q := 6755399441055744 / 32) (by decide +kernel)
    exact ⟨f, by unfold fw; rw [v, p7]; push_cast; ring⟩
  set k : ℤ := (n : ℤ) - 51 with hk
  have kb : |k| ≤ 128 := by rw [abs_le]; omega
  obtain ⟨fc, vc⟩ := sub_intM m hsf hMf k (-5) (by rw [hsv, hMv]; push_cast; ring)
    (kb.trans (by norm_num)) (by norm_num) (by norm_num)
  set c := ExecFloat.Binary.sub c0 (fw wQ47) m with hc
  have ez : zM m x = ExecFloat.Binary.sub x c m := rfl
  have kr : |(k : ℝ)| ≤ 128 := by rw [← Int.cast_abs]; exact_mod_cast kb
  have cb : |val c| ≤ 4 := by
    rw [vc, abs_mul, p7, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
    linarith only [kr]
  have d8 : |val x - val c| ≤ 8 := (abs_sub _ _).trans (by linarith only [x4, cb])
  obtain ⟨fz, vz⟩ := subM_spec m fx fc (big64 _ (d8.trans (by norm_num)))
  rw [← ez] at fz vz
  have z64 : |val (zM m x)| < 1 / 64 := by
    obtain ⟨tf, tv⟩ : Fin64 (fw 0x3f90000000000000) ∧ val (fw 0x3f90000000000000) = 1 / 64 := by
      obtain ⟨f, v⟩ := of_decodes (w := 0x3f90000000000000) (q := 1 / 64) (by decide +kernel)
      exact ⟨f, by unfold fw; rw [v]; push_cast; ring⟩
    have := (lt_iff (abs_fin fz) tf).1 hz
    rwa [tv, val_abs fz] at this
  have g64 : OnGrid (1 / 64 : ℝ) := by
    have := onGrid_of_int 1 (-6) (by norm_num) (by norm_num)
    rwa [show ((1 : ℤ) : ℝ) * 2 ^ (-6 : ℤ) = 1 / 64 by norm_num] at this
  have dx : |val x - val c| < 1 / 64 := by
    rw [abs_lt] at z64 ⊢
    rw [vz] at z64
    constructor
    · by_contra hn
      have := Model.roundAt_mono fmt (not_lt.1 hn) m
      rw [roundAtM_of_onGrid m (onGrid_neg g64)] at this
      linarith only [this, z64.1]
    · by_contra hn
      have := Model.roundAt_mono fmt (not_lt.1 hn) m
      rw [roundAtM_of_onGrid m g64] at this
      linarith only [this, z64.2]
  have hg : OnGrid (val x - val c) := by
    refine onGrid_sub_near (onGrid_val fx) (onGrid_val fc) ?_
    by_cases h0 : k = 0
    · left; rw [vc, h0]; simp
    · right
      refine dx.le.trans ?_
      have : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      rw [vc, abs_mul, p7, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
      linarith only [this]
  rw [roundAtM_of_onGrid m hg] at vz
  have ec : val c = ((n : ℝ) - 51) / 32 := by rw [vc, p7, hk]; push_cast; ring
  rw [ec] at vz dx
  exact ⟨hj, fx, dx.le, fz, by rw [vz]; exact dx.le, vz⟩

set_option exponentiation.threshold 2000

/-- `z` is zero or far from it. -/
private theorem z_big (m : Mode) {x : Binary64} (h : domM m x) (hx0 : (jM m x).toNat = 51 →
    1 / 2 ^ 70 ≤ |val x|) : val (zM m x) = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val (zM m x)| := by
  obtain ⟨hj, fx, hd, fz, hz, vz⟩ := redM m h
  set n := (jM m x).toNat with hn
  have low : ∀ t : ℝ, 1 / 2 ^ 70 ≤ t → (2 : ℝ) ^ (-484 : ℤ) ≤ t := fun t ht => le_trans (by
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) ht
  by_cases h0 : val (zM m x) = 0
  · exact .inl h0
  refine .inr (low _ ?_)
  by_cases h51 : n = 51
  · rw [vz, h51]
    have e : ((51 : ℕ) : ℝ) - 51 = 0 := by norm_num
    rw [e, zero_div, sub_zero]
    exact hx0 h51
  · have k1 : (1 : ℝ) ≤ |((n : ℝ) - 51)| := by
      have : (1 : ℤ) ≤ |(n : ℤ) - 51| := Int.one_le_abs (by omega)
      have := (Int.cast_le (R := ℝ)).2 this
      push_cast at this ⊢; exact this
    have xl : (2 : ℝ) ^ (-7 : ℤ) ≤ |val x| := by
      have := abs_sub_abs_le_abs_sub (((n : ℝ) - 51) / 32) (val x)
      rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at this
      rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]
      linarith only [this, hd, k1]
    obtain ⟨a, ha⟩ := exists_int_of_le (onGrid_val fx) (-7) xl
    have e : val (zM m x) = ((a - ((n : ℤ) - 51) * 2 ^ 54 : ℤ) : ℝ) * 2 ^ (-59 : ℤ) := by
      rw [vz, ha, show ((-7 : ℤ) - 52) = -59 by norm_num]
      push_cast
      rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]
      ring
    have ne : a - ((n : ℤ) - 51) * 2 ^ 54 ≠ 0 := fun h => h0 (by rw [e, h, Int.cast_zero, zero_mul])
    have : (1 : ℝ) ≤ |((a - ((n : ℤ) - 51) * 2 ^ 54 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ne
    rw [e, abs_mul, abs_of_pos (two_zpow_pos _)]
    exact le_trans (by rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]; norm_num)
      (mul_le_mul_of_nonneg_right this (two_zpow_pos _).le)

/-- **The divisor**: `x` is no pole, `D + Dl = d₁·d₂`, and `Γ(c_i + z) = Γ(x)·d₁·d₂`. -/
theorem divM_red (m : Mode) {x : Binary64} (h : domM m x) :
    Fin64 (dM m x) ∧ Fin64 (dlM m x) ∧ 1 / 2 ^ 60 ≤ |val (dM m x)| ∧ |val (dM m x)| ≤ 4 ∧
      |val (dlM m x)| ≤ (1 + 1 / 2 ^ 40) * |val (dM m x)| / 2 ^ 52 ∧
      val (dM m x) + val (dlM m x) ≠ 0 ∧
      |val (dM m x)| ≤ (1 + 1 / 2 ^ 40) * |val (dM m x) + val (dlM m x)| ∧
      (∀ n : ℕ, val x ≠ -(n : ℝ)) ∧
      (val (zM m x) = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val (zM m x)|) ∧
      Real.Gamma (((qIx (jM m x) : ℝ) + 13) / 32 + val (zM m x)) =
        Real.Gamma (val x) * (val (dM m x) + val (dlM m x)) := by
  obtain ⟨hj, fx, hd, fz, hz, vz⟩ := redM m h
  have hD := h.2.2.2
  set n := (jM m x).toNat with hn
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨u1, u2⟩ := abs_le.1 hd
  have big := big64
  have low : ∀ t : ℝ, 1 / 2 ^ 70 ≤ t → (2 : ℝ) ^ (-484 : ℤ) ≤ t := fun t ht => le_trans (by
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) ht
  have h500 : ∀ t : ℝ, t ≤ 4 → t ≤ 2 ^ (500 : ℤ) := fun t ht => ht.trans (by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have nle : ∀ k : ℕ, n < k → (n : ℝ) ≤ (k : ℝ) - 1 := fun k hk => by
    have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
    linarith only [this]
  have nge : ∀ k : ℕ, k ≤ n → (k : ℝ) ≤ n := fun k hk => by exact_mod_cast hk
  -- `d₁`
  have P1 : Fin64 (d1M m x) ∧ |val (d1M m x)| ≤ 13 / 8 ∧
      (n < 64 ∧ val (d1M m x) = val x ∨ 64 ≤ n ∧ val (d1M m x) = 1) := by
    unfold d1M
    by_cases c : n < 64
    · rw [ite_eq_left c]
      have := nle 64 c
      push_cast at this
      exact ⟨fx, abs_le.2 ⟨by linarith only [u1, Nat.cast_nonneg (α := ℝ) n],
        by linarith only [u2, this]⟩, .inl ⟨c, rfl⟩⟩
    · rw [ite_eq_right c]
      exact ⟨f1, by rw [v1]; norm_num, .inr ⟨not_lt.1 c, v1⟩⟩
  -- `d₂`
  have P2 : Fin64 (d2M m x) ∧ |val (d2M m x)| ≤ 1 ∧
      (n < 32 ∧ val (d2M m x) = val x + 1 ∨ 32 ≤ n ∧ val (d2M m x) = 1) := by
    unfold d2M
    by_cases c : n < 32
    · rw [ite_eq_left c]
      have := nle 32 c
      push_cast at this
      have xu : val x ≤ -(39 / 64) := by linarith only [u2, this]
      have xl : -(104 / 64) ≤ val x := by linarith only [u1, Nat.cast_nonneg (α := ℝ) n]
      have hg : OnGrid (val x + val (fw 0x3ff0000000000000)) := by
        have g1 : OnGrid (1 : ℝ) := by rw [← v1]; exact onGrid_val f1
        have s := sterbenz g1 (onGrid_neg (onGrid_val fx)) (by linarith only [xu])
          (by linarith only [xl])
        rw [v1, show val x + 1 = 1 - -val x by ring, ← s]
        exact onGrid_roundAt _
      have b : |val x + 1| ≤ 1 := abs_le.2 ⟨by linarith only [xl], by linarith only [xu]⟩
      obtain ⟨f, v⟩ := addM_exact m fx f1 (big _ (by
        rw [v1]; exact b.trans (by norm_num))) hg
      rw [v1] at v
      exact ⟨f, by rw [v]; exact b, .inl ⟨c, v⟩⟩
    · rw [ite_eq_right c]
      exact ⟨f1, by rw [v1]; norm_num, .inr ⟨not_lt.1 c, v1⟩⟩
  obtain ⟨fd1, b1, s1⟩ := P1
  obtain ⟨fd2, b2, s2⟩ := P2
  set d1 := d1M m x with hd1
  set d2 := d2M m x with hd2
  have b12 : |val d1 * val d2| ≤ 13 / 8 := by
    rw [abs_mul]; exact (mul_le_mul b1 b2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have eD0 : dM m x = ExecFloat.Binary.mul d1 d2 m := rfl
  obtain ⟨fD, eD⟩ := mulM_err m fd1 fd2 (big _ (b12.trans (by norm_num)))
  rw [show 2 * u = 1 / 2 ^ 52 by norm_num [u], ← eD0] at eD
  rw [← eD0] at fD
  set D := dM m x with hDd
  have e0 : 2 * η ≤ 1 / 2 ^ 70 * (1 / 2 ^ 60) := by norm_num [η]
  have hD0 : 1 / 2 ^ 60 < |val D| := by
    obtain ⟨tf, tv⟩ : Fin64 (fw 0x3c30000000000000) ∧ val (fw 0x3c30000000000000) = 1 / 2 ^ 60 := by
      obtain ⟨f, v⟩ := of_decodes (w := 0x3c30000000000000) (q := 1 / 2 ^ 60) (by decide +kernel)
      exact ⟨f, by unfold fw; rw [v]; push_cast; ring⟩
    have := (lt_iff tf (abs_fin fD)).1 hD
    rwa [tv, val_abs fD] at this
  have eD1 := abs_le_of_sub eD
  have hDu : |val D| ≤ 4 := by
    have n' : (1 : ℝ) / 2 ^ 52 * (13 / 8) + 1 / 2 ^ 70 * (1 / 2 ^ 60) ≤ 1 := by norm_num
    linarith only [eD1, b12, n', e0]
  have h12 : 1 / 2 ^ 61 ≤ |val d1 * val d2| := by
    have m' := mul_le_mul_of_nonneg_left (abs_nonneg (val d1 * val d2))
      (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
    have n' : (1 : ℝ) / 2 ^ 70 * (1 / 2 ^ 60) ≤ 1 / 2 ^ 70 := by norm_num
    by_contra c
    rw [not_le] at c
    have a := mul_le_mul_of_nonneg_left c.le (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
    have q : (1 : ℝ) / 2 ^ 61 + 1 / 2 ^ 52 * (1 / 2 ^ 61) + 1 / 2 ^ 70 * (1 / 2 ^ 60) ≤
        1 / 2 ^ 60 := by norm_num
    linarith only [eD1, a, c, q, e0, hD0]
  have d1l : 1 / 2 ^ 70 ≤ |val d1| := by
    rw [abs_mul] at h12
    have := h12.trans (mul_le_mul_of_nonneg_left b2 (abs_nonneg _))
    rw [mul_one] at this
    exact le_trans (by norm_num) this
  have d2l : 1 / 2 ^ 70 ≤ |val d2| := by
    rw [abs_mul] at h12
    have := h12.trans (mul_le_mul_of_nonneg_right b1 (abs_nonneg _))
    have n' : (1 : ℝ) / 2 ^ 70 * (13 / 8) ≤ 1 / 2 ^ 61 := by norm_num
    linarith only [this, n']
  obtain ⟨-, fDl, vDl⟩ := dkPM_spec m fd1 fd2 (.inr (low _ d1l)) (h500 _ (b1.trans (by norm_num)))
    (.inr (low _ d2l)) (h500 _ (b2.trans (by norm_num)))
  rw [← eD0] at fDl vDl
  have eDl : dlM m x = dkPM m d1 d2 D := rfl
  rw [← eDl] at fDl vDl
  set Dl := dlM m x with hDld
  have hDp : |val D| ≤ (1 + 1 / 2 ^ 40) * |val d1 * val d2| := by
    have n' : (1 : ℝ) / 2 ^ 70 * (1 / 2 ^ 60) ≤ 1 / 2 ^ 50 * (1 / 2 ^ 61) := by norm_num
    have a := mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 1 / 2 ^ 50 by norm_num)
    have b := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 40 by
      norm_num) (abs_nonneg (val d1 * val d2))
    linarith only [eD1, n', a, b, e0]
  have hDp' : |val d1 * val d2| ≤ (1 + 1 / 2 ^ 41) * |val D| := by
    have h1 := abs_sub_abs_le_abs_sub (val d1 * val d2) (val D)
    rw [abs_sub_comm (val d1 * val d2)] at h1
    have a := mul_le_mul_of_nonneg_left hD0.le (show (0 : ℝ) ≤ 1 / 2 ^ 70 by norm_num)
    have q : |val d1 * val d2| * (1 - 1 / 2 ^ 52) ≤ |val D| * (1 + 1 / 2 ^ 70) := by
      linarith only [h1, eD, e0, a]
    have r := mul_le_mul_of_nonneg_left q (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 50 by norm_num)
    have s := mul_nonneg (abs_nonneg (val d1 * val d2))
      (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 50) * (1 - 1 / 2 ^ 52) - 1 by norm_num)
    have t := mul_nonneg (abs_nonneg (val D))
      (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 41) - (1 + 1 / 2 ^ 50) * (1 + 1 / 2 ^ 70) by norm_num)
    linarith only [r, s, t]
  have hDl : |val Dl| ≤ (1 + 1 / 2 ^ 40) * |val D| / 2 ^ 52 := by
    rw [vDl, abs_sub_comm]
    have a := mul_le_mul_of_nonneg_left hDp' (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
    have b := mul_le_mul_of_nonneg_left hD0.le (show (0 : ℝ) ≤ 1 / 2 ^ 100 by norm_num)
    have e1 : 2 * η ≤ 1 / 2 ^ 100 * (1 / 2 ^ 60) := by norm_num [η]
    have s := mul_nonneg (abs_nonneg (val D))
      (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 40) / 2 ^ 52 - (1 + 1 / 2 ^ 41) / 2 ^ 52 - 1 / 2 ^ 100 by norm_num)
    linarith only [eD, a, b, s, e1]
  have hDDl : val D + val Dl = val d1 * val d2 := by rw [vDl]; ring
  -- `x` is no pole
  have hreg : ∀ k : ℕ, val x ≠ -(k : ℝ) := by
    intro k hk
    have h0 : val d1 * val d2 = 0 := by
      have j0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      have hxl : -(104 / 64 : ℝ) ≤ val x := by linarith only [u1, j0]
      have hk1 : k < 2 := by
        have : (k : ℝ) < 2 := by linarith only [hk, hxl]
        exact_mod_cast this
      interval_cases k
      · rcases s1 with ⟨-, v⟩ | ⟨c, -⟩
        · rw [v, hk]; push_cast; ring
        · have := nge 64 c
          push_cast at this hk
          exact absurd hk (by linarith only [u1, this])
      · have h32 : n < 32 := by
          by_contra c
          have := nge 32 (not_lt.1 c)
          push_cast at this hk
          linarith only [this, u1, hk]
        rcases s2 with ⟨-, v⟩ | ⟨c, -⟩
        · rw [v, hk]; push_cast; ring
        · omega
    rw [h0, abs_zero] at h12
    exact absurd h12 (not_le.2 (by positivity))
  have n1 : val d1 ≠ 0 := fun h => by
    rw [h, abs_zero] at d1l; exact absurd d1l (not_le.2 (by positivity))
  have n2 : val d2 ≠ 0 := fun h => by
    rw [h, abs_zero] at d2l; exact absurd d2l (not_le.2 (by positivity))
  have hz0 : val (zM m x) = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val (zM m x)| := by
    refine z_big m h fun h51 => ?_
    rw [← hn] at h51
    have v1' : val d1 = val x := by
      rcases s1 with ⟨-, v⟩ | ⟨c, -⟩
      · exact v
      · omega
    rw [← v1']; exact d1l
  -- Gamma
  have hΓ : Real.Gamma (((qIx (jM m x) : ℝ) + 13) / 32 + val (zM m x)) =
      Real.Gamma (val x) * (val d1 * val d2) := by
    have eI : qIx (jM m x) = if n < 32 then n else if n < 64 then n - 32 else n - 64 := by
      unfold qIx qI
      rw [← hn]
      simp only [BitVec.toNat_add, apply_ite BitVec.toNat, BitVec.toNat_ofNat, ← hn]
      split_ifs <;> omega
    have x0 : ∀ k : ℕ, val x ≠ -(k : ℝ) := hreg
    have xne : val x ≠ 0 := by have := x0 0; simpa using this
    have x1ne : val x + 1 ≠ 0 := fun h => by
      have := x0 1; push_cast at this; exact this (by linarith only [h])
    by_cases c32 : n < 32
    · have v1' : val d1 = val x := by
        rcases s1 with ⟨-, v⟩ | ⟨c, -⟩
        · exact v
        · omega
      have v2' : val d2 = val x + 1 := by
        rcases s2 with ⟨-, v⟩ | ⟨c, -⟩
        · exact v
        · omega
      have e : ((qIx (jM m x) : ℝ) + 13) / 32 + val (zM m x) = (val x + 1) + 1 := by
        rw [eI, ite_eq_left c32, vz]; ring
      rw [e, Real.Gamma_add_one x1ne, Real.Gamma_add_one xne, v1', v2']; ring
    · have v2' : val d2 = 1 := by
        rcases s2 with ⟨c, -⟩ | ⟨-, v⟩
        · omega
        · exact v
      by_cases c64 : n < 64
      · have v1' : val d1 = val x := by
          rcases s1 with ⟨-, v⟩ | ⟨c, -⟩
          · exact v
          · omega
        have e : ((qIx (jM m x) : ℝ) + 13) / 32 + val (zM m x) = val x + 1 := by
          rw [eI, ite_eq_right c32, ite_eq_left c64, vz, Nat.cast_sub (not_lt.1 c32)]
          push_cast; ring
        rw [e, Real.Gamma_add_one xne, v1', v2']; ring
      · have v1' : val d1 = 1 := by
          rcases s1 with ⟨c, -⟩ | ⟨-, v⟩
          · omega
          · exact v
        have e : ((qIx (jM m x) : ℝ) + 13) / 32 + val (zM m x) = val x := by
          rw [eI, ite_eq_right c32, ite_eq_right c64, vz, Nat.cast_sub (not_lt.1 c64)]
          push_cast; ring
        rw [e, v1', v2']; ring
  refine ⟨fD, fDl, hD0.le, hDu, hDl, ?_, ?_, hreg, hz0, ?_⟩
  · rw [hDDl]; exact mul_ne_zero n1 n2
  · rw [hDDl]; exact hDp
  · rw [hDDl]; exact hΓ

end Mathri.Tgamma.F64.AnyMode.NoFma
