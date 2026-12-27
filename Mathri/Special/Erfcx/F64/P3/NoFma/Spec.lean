/-
The FMA-free `erfcx_p3` keeps its promise in every rounding mode (`Mathri.Special.Erfcx.F64.P3.NoFma.spec`).
-/
module

public import Mathri.Special.Erfcx.Spec
public import Mathri.Special.Erfcx.F64.P3.NoFma.Fn
import Mathri.Special.Erfcx.F64.P3.NoFma.Neg
import Mathri.Special.Erfcx.F64.P3.NoFma.Far
import Mathri.Special.Erfcx.F64.P3.NoFma.Huge
import Mathri.Special.Erfcx.F64.Range
import Mathri.Special.Ndtr.F64.ExpDD
import Mathri.Erf.F64.Kernel
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Erfcx.F64.P3.NoFma

open Mathri.IR Mathri.F64 Mathri.Special.Erfcx FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Ndtr (sqDDM sqDDIR sqDDM_spec)
open Mathri.Exp (expE expEIR expEIR_evalM expE_spec)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)
open Mathri.Erf (e64KerIR e64KerIR_evalM e64KerM)
open Mathri.Erfc (c64CellM c64CellIR c64CellIR_evalM c64Cell_spec xB c64Tiny c64Small PairC
  c64Tiny_spec c64Small_spec wC1H)

set_option exponentiation.threshold 2000

/-- `|x| < 7/16`. -/
private theorem small_spec (m : Mode) {x : Binary64} (fx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < Mathri.Erf.wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Mathri.Erf.wBig64) (hx : |val x| < 7 / 16) :
    Fin64 (smallM m x) ∧ |val (smallM m x) - erfcx (val x)| ≤
      79 / 10 / 2 ^ 53 * erfcx (val x) := by
  have hx' : val x < 7 / 16 := (le_abs_self _).trans_lt hx
  have hZ := erfc_range hx'
  have hp := c64Small_spec m fx h1 h2 hx'
  obtain ⟨fz, ez⟩ := pair_sum m (le_trans (by norm_num) hZ.1) hZ.2 hp
  have hs : val x ^ 2 ≤ 49 / 256 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx.le 2
    rw [sq_abs] at this; norm_num at this ⊢; linarith only [this]
  have hs0 : 0 ≤ val x ^ 2 := sq_nonneg _
  have big : (5 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨fw, ew⟩ := mulM_err m fx fx (by
    rw [← pow_two, abs_of_nonneg hs0]; linarith only [hs, big])
  rw [← pow_two, abs_of_nonneg hs0, show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at ew
  have hη : 2 * η ≤ 1 / 2 ^ 900 := by norm_num [η]
  have dw : |val (mul64M m x x) - val x ^ 2| ≤ 4 / 10 / 2 ^ 53 := by
    refine ew.trans ?_
    have e : (1 : ℝ) / 2 ^ 900 ≤ 1 / 100 / 2 ^ 53 := by norm_num
    norm_num at hs e hη ⊢
    linarith only [hs, e, hη]
  have wa : |val (mul64M m x x)| < 690 := by
    have := abs_sub_abs_le_abs_sub (val (mul64M m x x)) (val x ^ 2)
    rw [abs_of_nonneg hs0] at this
    have e : (4 : ℝ) / 10 / 2 ^ 53 ≤ 1 := by norm_num
    linarith only [this, dw, e, hs]
  obtain ⟨fE, eE, -⟩ := expE_spec tab512OK m fw wa
  have en := exp_near dw (by norm_num)
  have eS : |val (expE T512 m (mul64M m x x)) - Real.exp (val x ^ 2)| ≤
      291 / 100 / 2 ^ 53 * Real.exp (val x ^ 2) := by
    have r := rel_mul (X := 1) (Y := Real.exp (val x ^ 2)) zero_le_one (Real.exp_pos _).le
      (a := 5 / 2 ^ 54) (b := 4 / 10 / 2 ^ 53 * (1 + 4 / 10 / 2 ^ 53))
      (x := val (expE T512 m (mul64M m x x)) / Real.exp (val (mul64M m x x)))
      (y := Real.exp (val (mul64M m x x))) (by norm_num) (by
        have e0 := Real.exp_pos (val (mul64M m x x))
        rw [div_sub_one e0.ne', abs_div, abs_of_pos e0, div_le_iff₀ e0, mul_one]
        exact eE) en
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne', one_mul] at r
    exact r.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
  have h := prod m fE fz (Real.one_le_exp hs0) (exp_big (by linarith only [hs]))
    (le_trans (by norm_num) hZ.1) (le_trans hZ.2 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) eS ez (by norm_num)
  exact h

/-- `7/16 ≤ x`: the cells. -/
private theorem cell_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 0 ≤ val x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (h1 : 0x3fdc000000000000 ≤ A)
    (h2 : A < 0x403b400000000000) :
    Fin64 (cellM m (BitVec.ofNat 64 A)) ∧
      |val (cellM m (BitVec.ofNat 64 A)) - erfcx (val x)| ≤ 79 / 10 / 2 ^ 53 * erfcx (val x) := by
  obtain ⟨f1, f2, e, hl, hH, hH1⟩ := c64Cell_spec m fx hA h1 h2
  rw [abs_of_nonneg h0] at e
  unfold cellM
  set H := (c64CellM m Mathri.Erfc.F64.Data.words (BitVec.ofNat 64 A)).1
  set L := (c64CellM m Mathri.Erfc.F64.Data.words (BitVec.ofNat 64 A)).2
  set V := erfcx (val x)
  have hV0 : 0 < V := erfcx_pos _
  have hB : (xB : ℝ) ≤ 1 / 2 ^ 57 := by unfold xB; push_cast; norm_num
  have e' : |val H + val L - V| ≤ 1 / 2 ^ 57 * V := e.trans (mul_le_mul_of_nonneg_right hB hV0.le)
  have hHL : |val H + val L| ≤ 3 := by
    have a1 := abs_add_le (val H) (val L)
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hH)] at a1
    linarith only [a1, hl, hH1]
  have hVl : 1 / 2 ^ 10 ≤ V := by
    obtain ⟨-, a2⟩ := abs_le.1 e'
    obtain ⟨a3, -⟩ := abs_le.1 hl
    have e1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 57 ≤ 1 / 1000 by norm_num) hV0.le
    norm_num at hH ⊢
    linarith only [a2, a3, e1, hH]
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨f, ee⟩ := addM_err m f1 f2 (hHL.trans (le_trans (by norm_num) big))
  have r := rel_rnd (le_trans (by norm_num) hVl) e' ee
  exact ⟨f, r.trans (mul_le_mul_of_nonneg_right (by norm_num) hV0.le)⟩

/-- `|x| < 2^-30`. -/
private theorem tiny_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 1 / 2 ^ 30) :
    Fin64 (add64M m (c64Tiny m x).1 (c64Tiny m x).2) ∧
      |val (add64M m (c64Tiny m x).1 (c64Tiny m x).2) - erfcx (val x)| ≤
        79 / 10 / 2 ^ 53 * erfcx (val x) := by
  have hx' : val x < 7 / 16 := (le_abs_self _).trans_lt (hx.trans_lt (by norm_num))
  have hZ := erfc_range hx'
  have hp := c64Tiny_spec m fx (by
    rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]; exact hx)
  obtain ⟨fz, ez⟩ := pair_sum m (le_trans (by norm_num) hZ.1) hZ.2 hp
  refine ⟨fz, ?_⟩
  set z := add64M m (c64Tiny m x).1 (c64Tiny m x).2
  set Z := erfc (val x)
  have hZ0 : 0 < Z := lt_of_lt_of_le (by norm_num) hZ.1
  have hs : val x ^ 2 ≤ 1 / 2 ^ 60 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at this; norm_num at this ⊢; linarith only [this]
  have hQ1 : 1 ≤ Real.exp (val x ^ 2) := Real.one_le_exp (sq_nonneg _)
  set Q := Real.exp (val x ^ 2) with hQ
  have hQ2 : Q - 1 ≤ 1 / 2 ^ 59 := by
    have h1 := Real.abs_exp_sub_one_le (x := val x ^ 2) (by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hs.trans (by norm_num))
    rw [abs_of_nonneg (sq_nonneg (val x))] at h1
    have h2 := (le_abs_self _).trans h1
    rw [← hQ] at h2
    norm_num at hs h2 ⊢; linarith only [h2, hs]
  have hV : erfcx (val x) = Q * Z := rfl
  rw [hV]
  have d : |Z - Q * Z| ≤ Z * (1 / 2 ^ 59) := by
    rw [show Z - Q * Z = -(Z * (Q - 1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hZ0.le (by linarith only [hQ1]))]
    exact mul_le_mul_of_nonneg_left hQ2 hZ0.le
  have h := abs_sub_le (val z) Z (Q * Z)
  have hZQ : Z ≤ Q * Z := by
    have := mul_le_mul_of_nonneg_right hQ1 hZ0.le; rwa [one_mul] at this
  have h2 : 26 / 10 / 2 ^ 53 * Z + Z * (1 / 2 ^ 59) ≤ 79 / 10 / 2 ^ 53 * Z := by
    rw [show 26 / 10 / 2 ^ 53 * Z + Z * (1 / 2 ^ 59) = (26 / 10 / 2 ^ 53 + 1 / 2 ^ 59) * Z by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hZ0.le
  have h3 := mul_le_mul_of_nonneg_left hZQ (show (0 : ℝ) ≤ 79 / 10 / 2 ^ 53 by positivity)
  linarith only [h, h2, h3, ez, d]

/-- `|x| < 2^-54`: `1`. -/
private theorem one_spec' {x : Binary64} (hx : |val x| ≤ 1 / 2 ^ 54) :
    Fin64 (f64w Mathri.Erfc.wOne64) ∧ |val (f64w Mathri.Erfc.wOne64) - erfcx (val x)| ≤ 79 / 10 / 2 ^ 53 * erfcx (val x) := by
  obtain ⟨f, v⟩ := of_decodes (w := Mathri.Erfc.wOne64) (q := 1) (by decide +kernel)
  refine ⟨f, ?_⟩
  have v' : val (f64w Mathri.Erfc.wOne64) = 1 := by unfold f64w; rw [v]; norm_num
  have h1 := abs_erf_sub_erf_le (val x) 0
  rw [erf_zero, sub_zero, sub_zero] at h1
  have hpi : 2 / √Real.pi ≤ 12 / 10 := by
    have h : 17 / 10 ≤ √Real.pi :=
      Real.le_sqrt_of_sq_le (le_trans (by norm_num) Real.pi_gt_three.le)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h)]
    linarith only [h]
  have h2 := mul_le_mul hpi hx (abs_nonneg _) (by norm_num)
  have h3 : |erf (val x)| ≤ 12 / 10 / 2 ^ 54 := by
    norm_num at h2 ⊢; linarith only [h1, h2]
  have hs : val x ^ 2 ≤ 1 / 2 ^ 108 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at this; norm_num at this ⊢; linarith only [this]
  have hQ1 : 1 ≤ Real.exp (val x ^ 2) := Real.one_le_exp (sq_nonneg _)
  have hQ2 : Real.exp (val x ^ 2) - 1 ≤ 1 / 2 ^ 107 := by
    have h4 := Real.abs_exp_sub_one_le (x := val x ^ 2) (by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hs.trans (by norm_num))
    rw [abs_of_nonneg (sq_nonneg (val x))] at h4
    have h5 := (le_abs_self _).trans h4
    norm_num at hs h5 ⊢; linarith only [h5, hs]
  have hV : erfcx (val x) = Real.exp (val x ^ 2) * (1 - erf (val x)) := rfl
  rw [hV, v']
  set Q := Real.exp (val x ^ 2)
  set w := erf (val x)
  obtain ⟨a1, a2⟩ := abs_le.1 h3
  have p1 : Q * w ≤ (1 + 1 / 2 ^ 107) * (12 / 10 / 2 ^ 54) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hQ1)]
    exact mul_le_mul (by linarith only [hQ2]) h3 (abs_nonneg _) (by positivity)
  have p2 : -((1 + 1 / 2 ^ 107) * (12 / 10 / 2 ^ 54)) ≤ Q * w := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hQ1)]
    exact mul_le_mul (by linarith only [hQ2]) h3 (abs_nonneg _) (by positivity)
  rw [show Q * (1 - w) = Q - Q * w by ring, abs_le]
  norm_num at p1 p2 hQ2 ⊢
  constructor <;> linarith only [p1, p2, hQ1, hQ2]

/-- A word below `c` bounds `|x|` by the binary64 just below `c`. -/
private theorem word_le_pred {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 < c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : |val x| ≤ wordAbs (c - 1) := by
  obtain ⟨h1, h2, -⟩ := word_cmp hx (c := c - 1) (by omega)
  rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ c - 1 by omega) with h' | h'
  · exact (h1 h').le
  · exact (h2 h').le

/-- **Every finite input.** -/
theorem fin_spec (m : Mode) {x : Binary64} (fx : Fin64 x) :
    (erfcx (val x) < 2 ^ 1024 → Fin64 (ncM m x) ∧
      |val (ncM m x) - erfcx (val x)| ≤ 2 ^ (3 : ℤ) * ulp (erfcx (val x))) ∧
    (2 ^ 1024 ≤ erfcx (val x) → ncM m x = inf64) := by
  have hlt := sp64_fin_lt fx
  have hw := toNatBits_lt64 x
  have hsg := val_word_sign x fx
  have mag : ∀ (c : ℕ), 2 ^ 52 ≤ c → ∀ v : ℝ, wordAbs c = v →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < c → |val x| < v := fun c hc v hv hlt =>
    hv ▸ (word_cmp fx hc).1 hlt
  have mag' : ∀ (c : ℕ), 2 ^ 52 ≤ c → ∀ v : ℝ, wordAbs c = v →
      c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → v ≤ |val x| := fun c hc v hv hle => by
    rcases hle.lt_or_eq with k | k
    · exact (hv ▸ (word_cmp fx hc).2.2 k).le
    · exact (hv ▸ (word_cmp fx hc).2.1 k.symm).ge
  have hux : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat =
    ExecFloat.Binary.toNatBits x % 2 ^ 63 := Mathri.Special.Ndtr.ax_toNat x
  have c1 : w54.toNat = 0x3c90000000000000 := rfl
  have c2 : w30.toNat = 0x3e10000000000000 := rfl
  have c3 : w716.toNat = 0x3fdc000000000000 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have c5 : w95.toNat = 0x4017c00000000000 := rfl
  have c6 : w26.toNat = 0x403a000000000000 := rfl
  have c7 : w230x.toNat = 0x41d0000000000000 := rfl
  have c8 : wOverx.toNat = 0x403aa0f4d2e063cf := rfl
  have hax' : bits64 x &&& 0x7fffffffffffffff#64 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
    apply BitVec.eq_of_toNat_eq
    rw [hax, BitVec.toNat_ofNat]; omega
  obtain ⟨fa, va, -⟩ := Mathri.Special.Ndtr.mag_spec fx
  -- a value within 8 ulp settles both parts, when the result is in range
  have fin : ∀ {y : Binary64}, Fin64 y ∧ |val y - erfcx (val x)| ≤ 2 ^ (3 : ℤ) * ulp (erfcx (val x)) →
      erfcx (val x) < 2 ^ 1024 →
      (erfcx (val x) < 2 ^ 1024 → Fin64 y ∧
        |val y - erfcx (val x)| ≤ 2 ^ (3 : ℤ) * ulp (erfcx (val x))) ∧
      (2 ^ 1024 ≤ erfcx (val x) → y = inf64) :=
    fun h hl => ⟨fun _ => h, fun hg => absurd hl (not_lt.2 hg)⟩
  have rel : ∀ {y : Binary64}, Fin64 y ∧
        |val y - erfcx (val x)| ≤ 79 / 10 / 2 ^ 53 * erfcx (val x) →
      Fin64 y ∧ |val y - erfcx (val x)| ≤ 2 ^ (3 : ℤ) * ulp (erfcx (val x)) :=
    fun h => ⟨h.1, finish (erfcx_pos _) h.2⟩
  have small : -26 < val x → erfcx (val x) < 2 ^ 1024 := by
    intro h
    rcases le_total 0 (val x) with h0 | h0
    · exact (erfcx_le_one h0).trans_lt (by norm_num)
    have hsq : val x ^ 2 ≤ 676 := by
      have := pow_le_pow_left₀ (neg_nonneg.2 h0) (show -val x ≤ 26 by linarith only [h]) 2
      rw [neg_sq] at this; norm_num at this ⊢; linarith only [this]
    have h1 : erfc (val x) ≤ 2 := by
      have := erfc_pos (-val x)
      unfold erfc at this ⊢; rw [erf_neg] at this; linarith only [this]
    have h2 := exp_big (s := val x ^ 2) (by linarith only [hsq])
    have h3 := mul_le_mul h2 h1 (erfc_pos _).le (by positivity)
    refine lt_of_le_of_lt h3 ?_
    norm_num
  unfold ncM
  dsimp only
  rw [hax, ite_eq_left (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000)]
  unfold bodyM
  dsimp only
  rw [hax, hux, c1, c2, c3, c4, c5, c6, c7, c8, hax']
  by_cases k1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c90000000000000
  · rw [ite_eq_left k1]
    have hb := mag 0x3c90000000000000 (by norm_num) (1 / 2 ^ 54) (by unfold wordAbs; norm_num) k1
    have e1 : (1 : ℝ) / 2 ^ 54 < 26 := by norm_num
    exact fin (rel (one_spec' hb.le)) (small (by linarith only [(abs_lt.1 hb).1, e1]))
  rw [ite_eq_right k1]
  by_cases k3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fdc000000000000
  · rw [ite_eq_left k3]
    have hb := mag 0x3fdc000000000000 (by norm_num) (7 / 16) (by unfold wordAbs; norm_num) k3
    have hV := small (by linarith only [(abs_lt.1 hb).1])
    by_cases k2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e10000000000000
    · rw [ite_eq_left k2]
      have hb' := mag 0x3e10000000000000 (by norm_num) (1 / 2 ^ 30) (by unfold wordAbs; norm_num) k2
      exact fin (rel (tiny_spec m fx hb'.le)) hV
    rw [ite_eq_right k2]
    exact fin (rel (small_spec m fx (by unfold Mathri.Erf.wTiny64; omega)
      (by unfold Mathri.Erf.wBig64; omega) hb)) hV
  rw [ite_eq_right k3]
  have hl : 7 / 16 ≤ |val x| := mag' 0x3fdc000000000000 (by norm_num) (7 / 16)
    (by unfold wordAbs; norm_num) (by omega)
  by_cases k4 : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left k4]
    have h0 : 0 ≤ val x := hsg.1 k4
    rw [abs_of_nonneg h0] at mag mag'
    have hV := small (by linarith only [h0])
    by_cases k5 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000
    · rw [ite_eq_left k5]
      exact fin (rel (cell_spec m fx h0 rfl (by omega) (by omega))) hV
    rw [ite_eq_right k5]
    have h26 : 26 ≤ val x := mag' 0x403a000000000000 (by norm_num) 26
      (by unfold wordAbs; norm_num) (by omega)
    by_cases k6 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x41d0000000000000
    · rw [ite_eq_left k6]
      have h30 := mag 0x41d0000000000000 (by norm_num) (2 ^ 30) (by unfold wordAbs; norm_num) k6
      exact fin (rel (asym_spec m fx h26 h30.le)) hV
    · rw [ite_eq_right k6]
      have h30 := mag' 0x41d0000000000000 (by norm_num) (2 ^ 30) (by unfold wordAbs; norm_num)
        (by omega)
      exact fin (far_spec m fx h30) hV
  rw [ite_eq_right k4]
  have hneg : val x ≤ 0 := hsg.2.1 (by omega)
  rw [abs_of_nonpos hneg] at mag mag' hl
  have ha : val (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) = -val x := by
    rw [va, abs_of_nonpos hneg]
  by_cases k7 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403aa0f4d2e063cf
  swap
  · rw [ite_eq_right k7]
    have h9 := mag' 0x403aa0f4d2e063cf (by norm_num) (7495322764862415 / 2 ^ 48)
      (by unfold wordAbs; norm_num) (by omega)
    have := erfcx_over64 (x := val x) (by linarith only [h9])
    exact ⟨fun h => absurd this (not_le.2 h), fun _ => rfl⟩
  rw [ite_eq_left k7]
  by_cases k5 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4017c00000000000
  · rw [ite_eq_left k5]
    have hm := mag 0x4017c00000000000 (by norm_num) (95 / 16) (by unfold wordAbs; norm_num) k5
    exact fin (rel (mid_spec m fx fa ha (by unfold Mathri.Erf.wTiny64; omega)
      (by unfold Mathri.Erf.wBig64; omega) (by rw [ha]; exact hl)
      (by rw [ha]; linarith only [hm]))) (small (by linarith only [hm]))
  rw [ite_eq_right k5]
  have hm := mag' 0x4017c00000000000 (by norm_num) (95 / 16) (by unfold wordAbs; norm_num)
    (by omega)
  by_cases k6 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000
  · rw [ite_eq_left k6]
    have h26 := mag 0x403a000000000000 (by norm_num) 26 (by unfold wordAbs; norm_num) k6
    exact fin (rel (big_spec m fa ha (by rw [ha]; exact hm) (by rw [ha]; exact h26.le)))
      (small (by linarith only [h26]))
  rw [ite_eq_right k6]
  have h26 := mag' 0x403a000000000000 (by norm_num) 26 (by unfold wordAbs; norm_num) (by omega)
  have hb := word_le_pred fx (c := 0x403aa0f4d2e063cf) (by norm_num) k7
  rw [show wordAbs (0x403aa0f4d2e063cf - 1) = 7495322764862414 / 2 ^ 48 by
      unfold wordAbs; norm_num, abs_of_nonpos hneg] at hb
  refine fin (rel (huge_spec m fa ha (by rw [ha]; exact h26) (by rw [ha]; exact hb))) ?_
  have h6 := erfcx_under64 (x := val x) (by linarith only [hb]) (by linarith only [hneg])
  rw [posMax_eq, show (2 : ℝ) ^ (971 : ℤ) = 2 ^ 971 by norm_cast] at h6
  have h7 : (9007199254740991 * 2 ^ 971 : ℝ) < 2 ^ 1024 := by norm_num
  have h8 := mul_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 47) (erfcx_pos (val x))
  linarith only [h6, h7, h8]

/-- **The ends.** -/
private theorem ends (m : Mode) : ErfcxEnds64 (ncM m) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold ncM
    dsimp only
    rw [word64_abs_toNat,
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
    decide
  · unfold ncM inf64
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_inf_val]
    rfl
  · unfold ncM ninf64
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_ninf_val]
    rfl
  · have hz := sp64_zero hx h0
    unfold ncM bodyM
    dsimp only
    rw [word64_abs_toNat, hz, ite_eq_left (by norm_num),
      ite_eq_left (show 0 < w54.toNat by decide)]
    rfl

/-- **The program keeps its promise in every rounding mode.** -/
theorem spec (name : String) (m : Mode) : ErfcxSpec64 ((⟨name, ncIR⟩ : Fn1D).runM m) 3 := by
  have e : (⟨name, ncIR⟩ : Fn1D).runM m = ncM m := funext fun x => fn_runM name m x
  rw [e]
  exact ⟨fun x hx => (fin_spec m hx).1, fun x hx => (fin_spec m hx).2, ends m⟩

end Mathri.Special.Erfcx.F64.P3.NoFma
