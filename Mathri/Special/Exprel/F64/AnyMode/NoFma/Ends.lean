/-
The ends of `Mathri.Special.Exprel.F64.AnyMode.sqF`: `|x| < 2^-18` and `x ≥ 2^104`.
-/
module

public import Mathri.Special.Exprel.F64.AnyMode.NoFmaFn
public import Mathri.Special.Exprel.Promise
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Root
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Main
import Mathri.Special.F64.UlpRel
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDD
import Mathri.F64.ModeFix
import Mathri.F64.ModeOut
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Ops
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic
public import Mathri.Special.Exprel.F64.AnyMode.NoFma.Series

@[expose] public section

namespace Mathri.Special.Exprel.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Special.Exprel Mathri.Special.Logistic
  Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **`|x| < 2^-18`.** -/
theorem small_arm {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (fx : Fin64 x) (hx : |val x| < 2 ^ (-18 : ℤ)) :
    Fin64 (sqSmall m x) ∧ |val (sqSmall m x) - sqrt1pm1 (val x)| ≤ 2 * ulp (sqrt1pm1 (val x)) := by
  rw [show (2 : ℝ) ^ (-18 : ℤ) = 1 / 2 ^ 18 by rw [zpow_neg, one_div]; norm_cast] at hx
  have u0 : ∀ z, 0 ≤ ulp z := fun z => (two_zpow_pos (-1074)).le.trans (ulp64_ge_min z)
  unfold sqSmall
  by_cases z : (bits64 x &&& 0x7fffffffffffffff#64).toNat < 1
  · rw [ite_eq_left (decide_eq_true z)]
    unfold bits64 at z
    rw [word64_abs_toNat] at z
    have v0 := (zero_of_magword (x := x) (by omega)).2
    refine ⟨fx, ?_⟩
    have e : sqrt1pm1 0 = 0 := by unfold sqrt1pm1; rw [add_zero, Real.sqrt_one, sub_self]
    rw [v0, e, sub_zero, abs_zero]
    exact mul_nonneg (by norm_num) (u0 _)
  rw [ite_eq_right (by simpa using z)]
  have x0 : val x ≠ 0 := by
    unfold bits64 at z
    rw [word64_abs_toNat] at z
    exact val_ne_zero_of_word fx (by omega)
  obtain ⟨fh, vh⟩ := cW wHalf (1 / 2) (by decide +kernel)
  obtain ⟨fm, vm⟩ := cW wMHalf (-(1 / 2)) (by decide +kernel)
  push_cast at vh vm
  have small : |val x| ≤ 1 := hx.le.trans (by norm_num)
  have one200 : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
  have hz : val x * val (f64w wHalf) = val x * (1 / 2) := by rw [vh]
  have hza : |val x * (1 / 2)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [small]
  obtain ⟨f1, v1⟩ := mulM_spec m fx fh (by rw [hz]; exact big_le (hza.trans one200))
  obtain ⟨h, hh⟩ : ∃ v, v = ExecFloat.Binary.mul x (f64w wHalf) m := ⟨_, rfl⟩
  rw [← hh] at f1 v1 ⊢
  rw [hz] at v1
  dsimp only
  have V := v_bounds hx.le
  have xa : 0 < |val x| := abs_pos.2 x0
  have tiny_cmp := lt_word fx (c := wTiny.toNat) (by decide) (-900) (by decide) (by decide)
  by_cases t : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wTiny.toNat
  · rw [ite_eq_left (decide_eq_true t)]
    have tx := tiny_cmp.1 t
    refine ⟨f1, ?_⟩
    have a1 := half_round m (onGrid_val fx)
    rw [← v1] at a1
    have a2 := V.2
    have m1 := ulp64_ge_min (sqrt1pm1 (val x))
    have a3 : val x * val x / 4 ≤ ulp (sqrt1pm1 (val x)) := by
      have u := ulp_low' (sqrt1pm1 (val x))
      have q : |val x| ≤ 1 / 2 ^ 100 := by
        refine tx.le.trans ?_
        rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have b := mul_le_mul_of_nonneg_right q (abs_nonneg (val x))
      rw [abs_mul_abs_self] at b
      have c : (1 : ℝ) / 2 ^ 100 / 4 ≤ 1 / 2 ^ 53 / 3 := by norm_num
      have d := mul_le_mul_of_nonneg_right c (abs_nonneg (val x))
      have e := mul_le_mul_of_nonneg_left V.1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [u, b, d, e]
    have a4 := abs_sub_le (val h) (val x * (1 / 2)) (sqrt1pm1 (val x))
    have a5 : |val x * (1 / 2) - sqrt1pm1 (val x)| ≤ val x * val x / 4 := by
      rw [abs_sub_comm, mul_one_div]; exact a2
    exact a4.trans ((add_le_add (a1.trans m1) (a5.trans a3)).trans (two_mul _).ge)
  · rw [ite_eq_right (by simpa using t)]
    have tx := tiny_cmp.2 t
    rw [show (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 by rw [zpow_neg, one_div]; norm_cast] at tx
    have hv : val h = val x * (1 / 2) := by
      rw [v1]
      refine roundAtM_of_onGrid m ?_
      rw [mul_one_div]
      refine onGrid_half (onGrid_val fx) (le_trans ?_ tx)
      rw [show (1 : ℝ) / 2 ^ 900 = 2 ^ (-900 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have ha : |val h| ≤ 1 / 2 ^ 19 := by
      rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have : (1 : ℝ) / 2 ^ 18 * (1 / 2) = 1 / 2 ^ 19 := by norm_num
      linarith only [hx, this]
    have hb : 1 / 2 ^ 901 ≤ |val h| := by
      rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have : (1 : ℝ) / 2 ^ 900 * (1 / 2) = 1 / 2 ^ 901 := by
        rw [div_mul_div_comm, one_mul, ← pow_succ]
      linarith only [tx, this]
    have h1 : |val h| ≤ 1 := ha.trans (by norm_num)
    -- `l = h * (h * (h / 2 - 1/2))`
    obtain ⟨fq, vq⟩ := mulM_spec m f1 fh (by
      rw [vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact big_le (by linarith only [h1, one200]))
    obtain ⟨q, hq⟩ : ∃ v, v = ExecFloat.Binary.mul h (f64w wHalf) m := ⟨_, rfl⟩
    rw [← hq] at fq vq ⊢
    rw [vh] at vq
    have tn : ∀ z : ℝ, |Model.roundAt fmt z m - z| ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 1000 := qm_err m
    have eq1 : |val q - val h * (1 / 2)| ≤ 1 / 2 ^ 71 := by
      rw [vq]
      refine (tn _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have a : |val h| * (1 / 2) ≤ 1 / 2 ^ 20 := by
        have : (1 : ℝ) / 2 ^ 19 * (1 / 2) = 1 / 2 ^ 20 := by norm_num
        linarith only [ha, this]
      have b := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have c : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 20) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 71 := by
        have h1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        have h2 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 20) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 71 := by norm_num
        linarith only [h1, h2]
      linarith only [b, c]
    have qa : |val q| ≤ 1 / 2 ^ 19 := by
      have a := abs_add_le (val h * (1 / 2)) (val q - val h * (1 / 2))
      rw [add_sub_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at a
      have c : (1 : ℝ) / 2 ^ 19 * (1 / 2) + 1 / 2 ^ 71 ≤ 1 / 2 ^ 19 := by norm_num
      linarith only [a, eq1, ha, c]
    have s1 : |val q + val (f64w wMHalf)| ≤ 1 := by
      rw [vm]
      have a := abs_add_le (val q) (-(1 / 2))
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at a
      have c : (1 : ℝ) / 2 ^ 19 + 1 / 2 ≤ 1 := by norm_num
      linarith only [a, qa, c]
    obtain ⟨fa, va⟩ := addM_spec m fq fm (big_le (s1.trans one200))
    obtain ⟨a, haa⟩ : ∃ v, v = ExecFloat.Binary.add q (f64w wMHalf) m := ⟨_, rfl⟩
    rw [← haa] at fa va ⊢
    have eq2 : |val a - (val h * (1 / 2) - 1 / 2)| ≤ 1 / 2 ^ 51 := by
      have r : |val a - (val q + val (f64w wMHalf))| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 1000 := by
        rw [va]
        refine (tn _).trans ?_
        have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
        linarith only [this]
      rw [vm] at r
      have e : val a - (val h * (1 / 2) - 1 / 2) = (val a - (val q + -(1 / 2))) +
          (val q - val h * (1 / 2)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have c : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 + 1 / 2 ^ 71 ≤ 1 / 2 ^ 51 := by
        have h1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        have h2 : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 200 + 1 / 2 ^ 71 ≤ 1 / 2 ^ 51 := by norm_num
        linarith only [h1, h2]
      linarith only [r, eq1, c]
    have aa : |val a| ≤ 3 / 4 := by
      have b := abs_add_le (val h * (1 / 2) - 1 / 2) (val a - (val h * (1 / 2) - 1 / 2))
      rw [add_sub_cancel] at b
      have d := abs_sub (val h * (1 / 2)) (1 / 2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at d
      have c : (1 : ℝ) / 2 ^ 19 * (1 / 2) + 1 / 2 + 1 / 2 ^ 51 ≤ 3 / 4 := by norm_num
      linarith only [b, d, eq2, ha, c]
    have p1 : |val h * val a| ≤ |val h| * (3 / 4) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left aa (abs_nonneg _)
    obtain ⟨fb, vb⟩ := mulM_spec m f1 fa (big_le (by linarith only [p1, h1, one200]))
    obtain ⟨b, hbb⟩ : ∃ v, v = ExecFloat.Binary.mul h a m := ⟨_, rfl⟩
    rw [← hbb] at fb vb ⊢
    have h0 : 0 < |val h| := lt_of_lt_of_le (by positivity) hb
    have absT : (1 : ℝ) / 2 ^ 1000 ≤ |val h| / 2 ^ 99 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hb (by positivity))
      rw [div_div, ← pow_add]
    have eq3 : |val b - val h * (val h * (1 / 2) - 1 / 2)| ≤ |val h| / 2 ^ 50 := by
      have r : |val b - val h * val a| ≤ |val h| / 2 ^ 52 + 1 / 2 ^ 1000 := by
        rw [vb]
        refine (tn _).trans ?_
        have := mul_le_mul_of_nonneg_left p1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
        have z : (0 : ℝ) ≤ |val h| / 2 ^ 54 := by positivity
        linarith only [this, z]
      have r2 : |val h * val a - val h * (val h * (1 / 2) - 1 / 2)| ≤ |val h| / 2 ^ 51 := by
        rw [← mul_sub, abs_mul]
        refine (mul_le_mul_of_nonneg_left eq2 (abs_nonneg _)).trans (le_of_eq ?_); ring
      refine (abs_sub_le _ (val h * val a) _).trans ?_
      have c : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 99 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
      have := mul_le_mul_of_nonneg_left c (abs_nonneg (val h))
      linarith only [r, r2, this, absT]
    have ba : |val b| ≤ |val h| * (7 / 8) := by
      have p2 : |val h * (val h * (1 / 2) - 1 / 2)| ≤ |val h| * (3 / 4) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have d := abs_sub (val h * (1 / 2)) (1 / 2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at d
        have c : (1 : ℝ) / 2 ^ 19 * (1 / 2) + 1 / 2 ≤ 3 / 4 := by norm_num
        linarith only [d, ha, c]
      have d := abs_add_le (val h * (val h * (1 / 2) - 1 / 2))
        (val b - val h * (val h * (1 / 2) - 1 / 2))
      rw [add_sub_cancel] at d
      have c : (3 : ℝ) / 4 + 1 / 2 ^ 50 ≤ 7 / 8 := by norm_num
      have := mul_le_mul_of_nonneg_left c (abs_nonneg (val h))
      linarith only [d, p2, eq3, this]
    have p3 : |val h * val b| ≤ val h * val h * (7 / 8) := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left ba (abs_nonneg _)).trans (le_of_eq ?_)
      rw [← abs_mul_abs_self (val h)]; ring
    have hh2 : val h * val h ≤ |val h| / 2 ^ 19 := by
      have := mul_le_mul_of_nonneg_left ha (abs_nonneg (val h))
      rw [abs_mul_abs_self] at this
      exact this.trans (le_of_eq (mul_one_div _ _))
    have z2 := mul_self_nonneg (val h)
    have p4 : |val h * val b| ≤ |val h| / 2 ^ 19 := by linarith only [p3, hh2, z2]
    have h19 : |val h| / 2 ^ 19 ≤ |val h| / 4 - 1 / 2 ^ 1000 := by
      have c : (1 : ℝ) / 2 ^ 19 + 1 / 2 ^ 99 ≤ 1 / 4 := by norm_num
      have := mul_le_mul_of_nonneg_left c (abs_nonneg (val h))
      linarith only [this, absT]
    obtain ⟨fl, vl⟩ := mulM_spec m f1 fb (big_le (p4.trans (by
      have : |val h| / 2 ^ 19 ≤ |val h| := div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
      linarith only [this, h1, one200])))
    obtain ⟨l, hl⟩ : ∃ v, v = ExecFloat.Binary.mul h b m := ⟨_, rfl⟩
    rw [← hl] at fl vl ⊢
    have eq4 : |val l - val h * val b| ≤ |val h| / 2 ^ 70 := by
      rw [vl]
      refine (tn _).trans ?_
      have := mul_le_mul_of_nonneg_left p4 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have c : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 19) + 1 / 2 ^ 99 ≤ 1 / 2 ^ 70 := by norm_num
      have := mul_le_mul_of_nonneg_left c (abs_nonneg (val h))
      linarith only [‹1 / 2 ^ 52 * |val h * val b| ≤ 1 / 2 ^ 52 * (|val h| / 2 ^ 19)›, this, absT]
    have e2x : val x = 2 * val h := by rw [hv]; ring
    have S := series ha
    rw [← e2x] at S
    have vlo : |val h| / 2 ≤ |sqrt1pm1 (val x)| := by
      have := V.1
      rw [e2x, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← e2x] at this
      linarith only [this, abs_nonneg (val h)]
    have err : |val h + val l - sqrt1pm1 (val x)| ≤ |val h| / 2 ^ 56 := by
      have e : val h + val l - sqrt1pm1 (val x) =
          -(sqrt1pm1 (val x) - (val h - val h * val h / 2 + val h * val h * val h / 2)) +
          (val l - val h * val b) + val h * (val b - val h * (val h * (1 / 2) - 1 / 2)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have a := abs_add_le (-(sqrt1pm1 (val x) - (val h - val h * val h / 2 + val h * val h * val h / 2)))
        (val l - val h * val b)
      rw [abs_neg] at a
      have b4 : val h * val h * (val h * val h) ≤ |val h| / 2 ^ 57 := by
        have c2 : val h * val h ≤ 1 / 2 ^ 38 := by
          have := mul_le_mul ha ha (abs_nonneg _) (by positivity)
          rw [abs_mul_abs_self] at this
          exact this.trans (by norm_num)
        refine (mul_le_mul hh2 c2 z2 (by positivity)).trans ?_
        rw [div_mul_div_comm, mul_one, ← pow_add]
      have c3 : |val h * (val b - val h * (val h * (1 / 2) - 1 / 2))| ≤ |val h| / 2 ^ 69 := by
        rw [abs_mul]
        refine (mul_le_mul ha eq3 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
        rw [div_mul_div_comm, one_mul, ← pow_add]
      have c : (1 : ℝ) / 2 ^ 57 + 1 / 2 ^ 70 + 1 / 2 ^ 69 ≤ 1 / 2 ^ 56 := by norm_num
      have := mul_le_mul_of_nonneg_left c (abs_nonneg (val h))
      linarith only [a, b4, c3, this, S, eq4]
    have half : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h| := by
      refine tiny1000 (le_trans ?_ hb)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have vt : (2 : ℝ) ^ (-1000 : ℤ) ≤ |sqrt1pm1 (val x)| := by
      refine tiny1000 (le_trans ?_ vlo)
      refine le_trans ?_ (div_le_div_of_nonneg_right hb (by norm_num))
      rw [div_div, ← pow_succ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have F := fixDD_faithful hm f1 fl half (by
      refine h1.trans (one_le_zpow₀ (by norm_num) (by norm_num))) (by
      have a := abs_add_le (val h * val b) (val l - val h * val b)
      rw [add_sub_cancel] at a
      have c : (1 : ℝ) / 2 ^ 19 + 1 / 2 ^ 70 ≤ 1 / 4 := by norm_num
      have := mul_le_mul_of_nonneg_left c (abs_nonneg (val h))
      linarith only [a, p4, eq4, this]) vt (by
      refine err.trans ?_
      have c : (1 : ℝ) / 2 ^ 56 ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) / 2 := by norm_num
      have a := mul_le_mul_of_nonneg_left c (abs_nonneg (val h))
      have d := mul_le_mul_of_nonneg_left vlo
        (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60)
      linarith only [a, d])
    exact ⟨F.1, F.2.trans (by linarith only [u0 (sqrt1pm1 (val x))])⟩

/-- **`x ≥ 2^104`.** -/
theorem big_arm (m : Mode) {x : Binary64} (fx : Fin64 x) (hx : 2 ^ 104 ≤ val x) :
    Fin64 (ExecFloat.Binary.sqrt x m) ∧
      |val (ExecFloat.Binary.sqrt x m) - sqrt1pm1 (val x)| ≤ 4 * ulp (sqrt1pm1 (val x)) := by
  have x0 : 0 ≤ val x := le_trans (by positivity) hx
  obtain ⟨f, v⟩ := sqrtM_spec m fx x0
  refine ⟨f, ?_⟩
  unfold sqrt1pm1
  have q1 := Real.mul_self_sqrt x0
  have q2 := Real.mul_self_sqrt (by linarith only [x0] : 0 ≤ 1 + val x)
  have s0 := Real.sqrt_nonneg (val x)
  have t0 := Real.sqrt_nonneg (1 + val x)
  have s1 : (2 : ℝ) ^ 52 ≤ √(val x) := by
    rw [show (2 : ℝ) ^ 52 = √(2 ^ 104) by
      rw [show (2 : ℝ) ^ 104 = 2 ^ 52 * 2 ^ 52 by rw [← pow_add]]
      exact (Real.sqrt_mul_self (by positivity)).symm]
    exact Real.sqrt_le_sqrt hx
  have s2 := Real.sqrt_le_sqrt (by linarith only : val x ≤ 1 + val x)
  have r := abs_round_le_ulp m (√(val x))
  rw [← v] at r
  generalize √(val x) = s at q1 s0 s1 s2 r ⊢
  generalize √(1 + val x) = t at q2 t0 s2 ⊢
  have c52 : (8 : ℝ) ≤ 2 ^ 52 := by norm_num
  have q3 : (t - s) * (t + s) = 1 := by linarith only [q1, q2]
  have q4 : t - s ≤ 1 := by
    have : (t - s) * 1 ≤ (t - s) * (t + s) :=
      mul_le_mul_of_nonneg_left (by linarith only [s1, s2, c52]) (by linarith only [s2])
    linarith only [this, q3]
  have vlo : s / 2 ≤ t - 1 := by linarith only [s2, s1, c52]
  have v0 : 0 ≤ t - 1 := by linarith only [vlo, s0]
  have u1 : ulp s ≤ 2 * ulp (t - 1) := by
    have a : ulp s ≤ ulp ((t - 1) * 2 ^ (1 : ℤ)) := by
      refine Model.ulpAt_mono fmt ?_
      rw [zpow_one, abs_of_nonneg s0, abs_of_nonneg (by linarith only [v0])]
      linarith only [vlo]
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have b1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |t - 1| := by
      rw [abs_of_nonneg v0]; exact big.trans (by linarith only [vlo, s1, c52])
    have b2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(t - 1) * 2 ^ (1 : ℤ)| := by
      rw [zpow_one, abs_of_nonneg (by linarith only [v0])]
      exact big.trans (by linarith only [vlo, s1, c52])
    rw [ulp_mul_two_zpow 1 b1 b2, zpow_one] at a
    linarith only [a]
  have u2 : 1 / 2 ≤ ulp (t - 1) := by
    obtain ⟨c, -, hu, -, hE⟩ := ulp_spec (t - 1)
    have := hE 51 (by
      rw [abs_of_nonneg v0, show (2 : ℝ) ^ (51 : ℤ) = 2 ^ 51 by norm_num]
      have : (2 : ℝ) ^ 52 / 2 = 2 ^ 51 := by norm_num
      linarith only [vlo, s1, this])
    rw [hu, show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have a := abs_sub_le (val (ExecFloat.Binary.sqrt x m)) s (t - 1)
  have b : |s - (t - 1)| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith only [q4], by linarith only [s2]⟩
  linarith only [a, b, r, u1, u2]

end Mathri.Special.Exprel.F64.AnyMode
