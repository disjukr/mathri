/-
The binary64 `invgd` (`Mathri.Special.Invgd.F64.igF`) is faithful: both arms (`small_spec`, `big_spec`), the
sign, and the inputs outside `(-π/2, π/2)`.
-/
module

public import Mathri.Special.Invgd.F64.Arg
public import Mathri.Special.Invgd.F64.Spec
public import Mathri.Log1p.F64.P0.Kernel
import Mathri.Log1p.F64.P0.Spec
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Invgd.F64

open Mathri.F64 Mathri.Atan Mathri.Real Mathri.Special.Logcosh.F64 Mathri.Log1p FloatLib.Floats
open Mathri.Special.Invgd (invgd)
open FloatLib.Floats.Formats.BinaryInterchange Mathri.Real.Cheb

variable {fu : Bool}

set_option exponentiation.threshold 2000 in
/-- **The arm from `0.79` on is faithful.** -/
theorem big_spec {K : Binary64 → Binary64 → Binary64} (hK : LnAddOK K) {A : Binary64} (fa : Fin64 A)
    (h0 : 7899 / 10000 ≤ val A)
    (h1 : val A = val (d64 wPI2h) ∨ val A ≤ val (d64 wPI2h) - 1 / 2 ^ 52) :
    Fin64 (bigF fu K A) ∧ |val (bigF fu K A) - invgd (val A)| ≤ ulp (invgd (val A)) := by
  obtain ⟨fv, fl, e, lo, hi, el⟩ := v_spec fa h0 h1
  set a := val A with ha
  set u := Real.pi / 2 - a with hu
  have hη : |u - (val (vhF A) + val (vlF A))| ≤ 1 / 2 ^ 107 := by
    rw [e, hu, show Real.pi / 2 - a - (val (d64 wPI2h) - a + val (d64 wPI2l)) =
      Real.pi / 2 - val (d64 wPI2h) - val (d64 wPI2l) by ring]
    exact pi2_sharp
  have v0 : 1 / 2 ^ 54 ≤ val (vhF A) := pi2l_bounds.1.trans lo
  obtain ⟨fm, fc, m0, m1, c1, T0, T2, mv, T3, lg⟩ := big_log fv fl v0 hi el hη
  set v := val (vhF A) with hv
  set m := val (mF fu (vhF A)) with hm
  set c := val (cF fu (vhF A) (vlF A)) with hc
  have vpos : 0 < v := lt_of_lt_of_le (by norm_num) v0
  have mpos : 0 < m := lt_of_lt_of_le (by norm_num) m0
  have lm : Real.log m ≤ -(69 / 100) := by
    have h := Real.log_le_log mpos (m1.trans (show (42 : ℝ) / 100 ≤ 1 / 2 by norm_num))
    rw [one_div, Real.log_inv] at h
    have := Real.log_two_gt_d9
    linarith only [h, this]
  have am : |Real.log m| = -Real.log m := abs_of_nonpos (by linarith only [lm])
  have c1' : |c| ≤ 1 := c1.trans (by norm_num)
  have mlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ m :=
    le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -55))
      ((show (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 by norm_num).le.trans m0)
  obtain ⟨fk, V, vk, bk⟩ := hK (mF fu (vhF A)) (cF fu (vhF A) (vlF A)) fm mlo (by
    rw [← hm, am]; exact le_trans (by norm_num) (show (69 : ℝ) / 100 ≤ -Real.log m by linarith only [lm]))
    fc c1'
  rw [← hm, ← hc, am] at bk
  -- `asinh(tan a) = -log(tan(u/2))`
  have aP : a ≤ val (d64 wPI2h) := by
    rcases h1 with h | h
    · exact h.le
    · have n : (0 : ℝ) ≤ 1 / 2 ^ 52 := by norm_num
      linarith only [h, n]
  have u0 : 0 < u := by
    have := (abs_le.1 hη).1
    rw [e] at this
    have l := pi2l_bounds.1
    have n : (1 : ℝ) / 2 ^ 107 < 1 / 2 ^ 54 := by norm_num
    linarith only [this, l, n, aP]
  have u1 : u < Real.pi := by rw [hu]; linarith only [h0, Real.pi_pos]
  have ff : invgd a = -Real.log (Real.tan (u / 2)) := by
    have := invgd_eq_neg_log u0 u1
    rwa [show Real.pi / 2 - u = a by rw [hu]; ring] at this
  set f := invgd a with hf
  set L := Real.log (Real.tan (u / 2)) with hL
  have half : 69 / 100 ≤ f := by
    have h := Real.log_le_log T0 (T2.trans (show (43 : ℝ) / 100 ≤ 1 / 2 by norm_num))
    rw [one_div, Real.log_inv, ← hL] at h
    have := Real.log_two_gt_d9
    linarith only [h, this, ff]
  have eb : |Real.log m + c - L| ≤ 3 / 2 ^ 54 := by
    refine lg.trans ?_
    have r : 121 / 100 / 2 ^ 107 / v ≤ 25 / 10 / 2 ^ 54 := by
      rw [div_le_iff₀ vpos]
      have := mul_le_mul_of_nonneg_left v0 (show (0 : ℝ) ≤ 25 / 10 / 2 ^ 54 by positivity)
      exact le_trans (by norm_num) this
    refine (add_le_add le_rfl r).trans (by norm_num)
  have eb1 := abs_le.1 eb
  have cb := abs_le.1 c1
  have small : (101 : ℝ) / 100 / 2 ^ 52 * |c| + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 99 := by
    have := mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 101 / 100 / 2 ^ 52 by positivity)
    have n : (101 : ℝ) / 100 / 2 ^ 52 * (1 / 2 ^ 49) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 99 := by norm_num
    linarith only [this, n]
  have logm : -Real.log m ≤ f + 1 / 2 ^ 48 := by
    have n : (3 : ℝ) / 2 ^ 54 + 1 / 2 ^ 49 ≤ 1 / 2 ^ 48 := by norm_num
    linarith only [eb1.1, cb.2, ff, hL, n]
  have main : |V + f| ≤ (f + 1 / 2 ^ 48) * (57 / 100) / 2 ^ 54 + 1 / 2 ^ 99 + |Real.log m + c - L| := by
    have k : -Real.log m * (57 / 50) / 2 ^ 55 ≤ (f + 1 / 2 ^ 48) * (57 / 100) / 2 ^ 54 := by
      have := mul_le_mul_of_nonneg_right logm (show (0 : ℝ) ≤ 57 / 100 / 2 ^ 54 by positivity)
      exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
    have id : V + f = (V - (Real.log m + c)) + (Real.log m + c - L) := by rw [ff, hL]; ring
    rw [id]
    refine (abs_add_le _ _).trans (add_le_add (bk.trans ?_) le_rfl)
    linarith only [k, small]
  have res : bigF fu K A = -(K (mF fu (vhF A)) (cF fu (vhF A) (vlF A))) := rfl
  have vn : val (bigF fu K A) = -Model.roundAt fmt V := by rw [res, val_neg fk, vk]
  refine ⟨res ▸ neg_fin fk, ?_⟩
  rw [vn, show -Model.roundAt fmt V - f = -(Model.roundAt fmt V - -f) by ring, abs_neg,
    ← ulp_neg f]
  have f0 : 0 ≤ f := le_trans (by norm_num) half
  have main' : |V - -f| ≤ (f + 1 / 2 ^ 48) * (57 / 100) / 2 ^ 54 + 1 / 2 ^ 99 + |Real.log m + c - L| := by
    rwa [sub_neg_eq_add]
  by_cases hs : v < 1 / 2 ^ 20
  · have big : 13 ≤ f := by
      have h3 : Real.tan (u / 2) ≤ 1 / 2 ^ 19 := by
        have mv' : m ≤ 1 / 2 ^ 20 := mv.trans hs.le
        exact T3.trans ((mul_le_mul_of_nonneg_left mv' (by norm_num)).trans_eq (by norm_num))
      have h4 := Real.log_le_log T0 h3
      rw [one_div, Real.log_inv, Real.log_pow] at h4
      have := Real.log_two_gt_d9
      push_cast at h4
      linarith only [h4, this, ff, hL]
    refine Mathri.Log1p.rn_faith (main'.trans ?_)
    rw [abs_neg, abs_of_nonneg f0]
    have n : (1 : ℝ) / 2 ^ 48 * (57 / 100) / 2 ^ 54 + 1 / 2 ^ 99 ≤ 1 / 100 / 2 ^ 54 := by norm_num
    have k := mul_le_mul_of_nonneg_right big (show (0 : ℝ) ≤ 43 / 100 / 2 ^ 54 by positivity)
    have n2 : (1 : ℝ) / 100 / 2 ^ 54 + 3 / 2 ^ 54 ≤ 13 * (43 / 100 / 2 ^ 54) := by norm_num
    linarith only [eb, n, k, n2]
  · push Not at hs
    have eb' : |Real.log m + c - L| ≤ 2122 / 10000 / 2 ^ 53 := by
      refine lg.trans ?_
      have r : 121 / 100 / 2 ^ 107 / v ≤ 6 / 10000 / 2 ^ 53 := by
        rw [div_le_iff₀ vpos]
        have := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 6 / 10000 / 2 ^ 53 by positivity)
        exact le_trans (by norm_num) this
      refine (add_le_add le_rfl r).trans (by norm_num)
    have n : (1 : ℝ) / 2 ^ 48 * (57 / 100) / 2 ^ 54 + 1 / 2 ^ 99 ≤ 1 / 10000 / 2 ^ 54 := by norm_num
    by_cases h2 : f < 1
    · refine faithful ?_
      have u : (1 : ℝ) / 2 ^ 53 ≤ ulp (-f) := by
        have := ulp_ge_pow (v := -f) (E := -1) (by
          rw [zpow_neg_one, abs_neg, abs_of_nonneg f0]; exact le_trans (by norm_num) half)
        exact le_trans (le_of_eq (by norm_num)) this
      have hh : (1 : ℝ) / 2 ^ 54 ≤ ulp (-f) / 2 :=
        le_trans (le_of_eq (by norm_num)) (div_le_div_of_nonneg_right u (by norm_num))
      refine main'.trans (le_trans ?_ hh)
      have k := mul_le_mul_of_nonneg_right h2.le (show (0 : ℝ) ≤ 57 / 100 / 2 ^ 54 by positivity)
      have n2 : (1 : ℝ) * (57 / 100 / 2 ^ 54) + 1 / 10000 / 2 ^ 54 + 2122 / 10000 / 2 ^ 53 ≤ 1 / 2 ^ 54 := by
        norm_num
      linarith only [eb', n, k, n2]
    · push Not at h2
      refine Mathri.Log1p.rn_faith (main'.trans ?_)
      rw [abs_neg, abs_of_nonneg f0]
      have k := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 43 / 100 / 2 ^ 54 by positivity)
      have n2 : (1 : ℝ) / 10000 / 2 ^ 54 + 2122 / 10000 / 2 ^ 53 ≤ 1 * (43 / 100 / 2 ^ 54) := by norm_num
      linarith only [eb', n, k, n2]

/-! ## The function -/

/-- **The binary64 `invgd` is faithful.** -/
theorem igF_spec {K : Binary64 → Binary64 → Binary64} (hK : LnAddOK K) : Spec64 (igF fu K) 0 := by
  have nanw : ExecFloat.Binary.isNaN (d64 wNanI) = true := by decide +kernel
  have word : ∀ x : Binary64, Fin64 x → |val x| < Real.pi / 2 →
      Fin64 (igF fu K x) ∧ |val (igF fu K x) - invgd (val x)| ≤ ulp (invgd (val x)) := by
    intro x fx hx
    have fa := abs_fin fx
    have va := val_abs fx
    have ea : d64 (absW x).toNat = ExecFloat.Binary.abs x := Mathri.F64.absW_eq x
    have a0 : 0 ≤ val (ExecFloat.Binary.abs x) := by rw [va]; exact abs_nonneg _
    have wp : wordAbs wPI2h = val (d64 wPI2h) := by
      rw [sp64_PI2h.2]; unfold wordAbs wPI2h; norm_num
    have wn : wordAbs wPiUp = val (d64 wPI2h) + 1 / 2 ^ 52 := by
      rw [sp64_PI2h.2]; unfold wordAbs wPiUp; norm_num
    have wm : wordAbs (wPI2h - 1) = val (d64 wPI2h) - 1 / 2 ^ 52 := by
      rw [sp64_PI2h.2]; unfold wordAbs wPI2h; norm_num
    have wd : wordAbs (wPI2h - 1) < Real.pi / 2 ∧ True := ⟨by
      have := (abs_le.1 pi2_sharp).1
      have l := pi2l_bounds.1
      have n : (1 : ℝ) / 2 ^ 107 < 1 / 2 ^ 54 := by norm_num
      have n2 : (0 : ℝ) ≤ 1 / 2 ^ 52 := by norm_num
      rw [wm]; linarith only [this, l, n, n2], trivial⟩
    have c1 := word_cmp fx (c := wPiUp) (by unfold wPiUp; norm_num)
    have c2 := word_cmp fx (c := wPI2h) (by unfold wPI2h; norm_num)
    have c3 := word_cmp fx (c := wPI2h - 1) (by unfold wPI2h; norm_num)
    have c4 := word_cmp fx (c := wSplit) (by unfold wSplit; norm_num)
    have lt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wPiUp := by
      by_contra h
      have g := word_ge fx (c := wPiUp) (by unfold wPiUp; norm_num) h
      rw [wn] at g
      have := (abs_le.1 pi2_sharp).2
      have l := pi2l_bounds.2
      have n : (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 107 < 1 / 2 ^ 52 := by norm_num
      linarith only [g, hx, this, l, n]
    have dom : val (ExecFloat.Binary.abs x) = val (d64 wPI2h) ∨
        val (ExecFloat.Binary.abs x) ≤ val (d64 wPI2h) - 1 / 2 ^ 52 := by
      rw [va]
      have l : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wPI2h - 1 ∨
          ExecFloat.Binary.toNatBits x % 2 ^ 63 = wPI2h - 1 ∨
          ExecFloat.Binary.toNatBits x % 2 ^ 63 = wPI2h := by
        unfold wPiUp at lt; unfold wPI2h; omega
      rcases l with h | h | h
      · right; rw [← wm]; exact (c3.1 h).le
      · right; rw [← wm]; exact (c3.2.1 h).le
      · left; rw [← wp]; exact c2.2.1 h
    have key : ∀ A : Binary64, A = ExecFloat.Binary.abs x →
        ∀ r : Binary64, r = (if (absW x).toNat < wSplit then smallF fu A else bigF fu K A) →
        Fin64 r ∧ |val r - invgd (val A)| ≤ ulp (invgd (val A)) := by
      intro A eA r er
      subst A r
      rw [sp64_absW]
      have ws : wordAbs wSplit ≤ 79001 / 100000 ∧ 7899 / 10000 ≤ wordAbs wSplit := by
        unfold wordAbs wSplit; constructor <;> norm_num
      by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wSplit
      · rw [ite_eq_left h]
        exact small_spec fa a0 (by rw [va]; exact (c4.1 h).le.trans ws.1)
      · rw [ite_eq_right h]
        have g := word_ge fx (c := wSplit) (by unfold wSplit; norm_num) h
        exact big_spec hK fa (by rw [va]; exact ws.2.trans g) dom
    have r := key _ rfl _ rfl
    have e : igF fu K x = a64Sgn (if (absW x).toNat < wSplit then smallF fu (ExecFloat.Binary.abs x)
        else bigF fu K (ExecFloat.Binary.abs x)) x := by
      unfold igF
      rw [ea, ite_eq_left (by rw [sp64_absW]; exact lt)]
    have sg := val_word_sign x fx
    rw [e, sp64_sgn]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left hs]
      rw [va, abs_of_nonneg (sg.1 hs)] at r
      exact r
    · rw [ite_eq_right hs]
      have h0 : val x ≤ 0 := sg.2.1 (by omega)
      rw [va, abs_of_nonpos h0, invgd_neg, ulp_neg] at r
      refine ⟨neg_fin r.1, ?_⟩
      rw [val_neg r.1]
      refine le_trans (le_of_eq ?_) r.2
      rw [← abs_neg]; congr 1; ring
  have small : ∀ x : Binary64, ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 →
      a64Sgn (smallF fu (d64 0)) x = x → igF fu K x = x := by
    intro x w h
    have e : (absW x).toNat = 0 := by rw [sp64_absW, w]
    unfold igF
    rw [e, ite_eq_left (show 0 < wPiUp by unfold wPiUp; omega),
      ite_eq_left (show 0 < wSplit by unfold wSplit; omega), h]
  refine ⟨fun x fx hx => by simpa using word x fx hx, fun x hx => ?_, ?_, ?_⟩
  · have nlt : ¬ (absW x).toNat < wPiUp := by
      intro h
      rw [sp64_absW] at h
      have fx : Fin64 x := by
        refine (fin_iff_word64 x).2 ?_
        have := toNatBits_lt64 x
        unfold wPiUp at h; omega
      refine hx ⟨fx, ?_⟩
      have l : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wPI2h ∨
          ExecFloat.Binary.toNatBits x % 2 ^ 63 = wPI2h := by
        unfold wPiUp at h; unfold wPI2h; omega
      have c2 := word_cmp fx (c := wPI2h) (by unfold wPI2h; norm_num)
      have wp : wordAbs wPI2h = val (d64 wPI2h) := by
        rw [sp64_PI2h.2]; unfold wordAbs wPI2h; norm_num
      have le : |val x| ≤ val (d64 wPI2h) := by
        rw [← wp]
        rcases l with h | h
        · exact (c2.1 h).le
        · exact (c2.2.1 h).le
      have a := (abs_le.1 pi2_sharp).1
      have b := pi2l_bounds.1
      have n : (1 : ℝ) / 2 ^ 107 < 1 / 2 ^ 54 := by norm_num
      linarith only [le, a, b, n]
    unfold igF
    rw [ite_eq_right nlt]
    exact nanw
  · exact small _ (by cases fu <;> decide +kernel) (by cases fu <;> decide +kernel)
  · exact small _ (by cases fu <;> decide +kernel) (by cases fu <;> decide +kernel)

end Mathri.Special.Invgd.F64
