/-
The product of a faithful `e^x` and a factor of relative error `2^-52`, in any rounding mode: `cexp_pe3` in
round-to-nearest, whose sine and cosine are only faithful, and in the directed modes.
-/
module

public import Mathri.Complex.AnyModeArith
public import Mathri.Complex.Err
public import Mathri.Complex.Exp.Spec
public import Mathri.Exp.Spec
import Mathri.Complex.Exp.Special
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Complex.Exp

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

private theorem ud0 : (0 : ℝ) ≤ ud := by rw [ud_eq]; norm_num

/-- `e^x·G` in any mode, for a faithful `e^x`, subnormal or not. -/
theorem closeM_exp (m : Mode) {a b : Binary64} {X G : ℝ} (fa : Fin64 a) (hX : 0 < X)
    (hX1 : X ≤ 15 * 2 ^ (1019 : ℤ)) (ha : |val a - X| ≤ F64.ulp X) (hb : Rel b G ud) (hG : |G| ≤ 1) :
    F64.Close64 (ExecFloat.Binary.mul a b m) (X * G) 3 := by
  have hg1 : |val b| ≤ (1 + ud) * |G| := by
    have := abs_sub_abs_le_abs_sub (val b) G
    linarith only [this, hb.2]
  have hXG : |X * G| = X * |G| := by rw [abs_mul, abs_of_pos hX]
  have split : |val a * val b - X * G| ≤ |val a - X| * ((1 + ud) * |G|) + X * (ud * |G|) := by
    have e : val a * val b - X * G = (val a - X) * val b + X * (val b - G) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg1 (abs_nonneg _)
    · rw [abs_mul, abs_of_pos hX]; exact mul_le_mul_of_nonneg_left hb.2 hX.le
  have hu := ud0
  have hG0 := abs_nonneg G
  have hdd : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by positivity
  have hu' : 2 * F64.u = ud := by unfold F64.u ud; norm_num
  have he' : 2 * F64.η = 2 ^ (-1074 : ℤ) := by
    unfold F64.η
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  have hudv : ud ≤ 1 / 16 := by rw [ud_eq]; norm_num
  rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) X with hn | hs
  · have hr : |val a - X| ≤ ud * X := by
      have := ulp_le_rel (v := X) (by rwa [abs_of_pos hX])
      rw [abs_of_pos hX] at this
      exact ha.trans this
    have t : |val a * val b - X * G| ≤ (2 * ud + ud * ud) * |X * G| := by
      refine split.trans (le_of_le_of_eq (add_le_add
        (mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith only [hu]) hG0)) le_rfl) ?_)
      rw [hXG]; ring
    have hk : 2 * ud + ud * ud ≤ 1 / 4 := by rw [ud_eq]; norm_num
    have hle : |val a * val b| ≤ (1 + (2 * ud + ud * ud)) * |X * G| := by
      have := abs_sub_abs_le_abs_sub (val a * val b) (X * G)
      linarith only [this, t]
    have hb' : |val a * val b| ≤ 2 ^ (1023 : ℤ) := by
      have h1 : |X * G| ≤ 15 * 2 ^ (1019 : ℤ) := by
        rw [hXG]; exact (mul_le_of_le_one_right hX.le hG).trans hX1
      refine hle.trans ((mul_le_mul (show 1 + (2 * ud + ud * ud) ≤ 17 / 16 by
        rw [ud_eq]; norm_num) h1 (abs_nonneg _) (by norm_num)).trans ?_)
      rw [show (1023 : ℤ) = 4 + 1019 by norm_num, zpow_add₀ (by norm_num)]
      have : (0 : ℝ) ≤ 2 ^ (1019 : ℤ) := by positivity
      generalize (2 : ℝ) ^ (1019 : ℤ) = M at this ⊢
      norm_num
      linarith only [this]
    obtain ⟨f, e⟩ := F64.mulM_err m fa hb.1 hb'
    rw [hu', he'] at e
    refine close64_of_rel f (k := 2 * ud + ud * ud + ud * (1 + (2 * ud + ud * ud))) (j := 1)
      ?_ zero_le_one ?_ ?_
    · rw [ud_eq]; norm_num
    · have h2 := abs_sub_le (val (ExecFloat.Binary.mul a b m)) (val a * val b) (X * G)
      have h3 := mul_le_mul_of_nonneg_left hle hu
      have e1 : (2 * ud + ud * ud + ud * (1 + (2 * ud + ud * ud))) * |X * G| =
          (2 * ud + ud * ud) * |X * G| + ud * ((1 + (2 * ud + ud * ud)) * |X * G|) := by ring
      rw [e1, one_mul]
      linarith only [h2, h3, t, e]
    · rw [ud_eq]; norm_num
  · have hr : |val a - X| ≤ 2 ^ (-1074 : ℤ) := by
      refine ha.trans (F64.ulp_le_of_lt hX.ne' (E := -1021) le_rfl ?_)
      rw [abs_of_pos hX]
      exact hs.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
    have hXu : X * ud ≤ 2 ^ (-1074 : ℤ) := by
      refine (mul_le_mul_of_nonneg_right hs.le hu).trans (le_of_eq ?_)
      unfold ud
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have t : |val a * val b - X * G| ≤ 3 * 2 ^ (-1074 : ℤ) := by
      have h1 := mul_le_mul hr (mul_le_mul_of_nonneg_left hG (show 0 ≤ 1 + ud by linarith only [hu]))
        (mul_nonneg (by linarith only [hu]) hG0) hdd
      have h2 : X * (ud * |G|) ≤ 2 ^ (-1074 : ℤ) := by
        rw [← mul_assoc]
        exact (mul_le_of_le_one_right (mul_nonneg hX.le hu) hG).trans hXu
      have h3 := mul_le_mul_of_nonneg_left hudv hdd
      generalize (2 : ℝ) ^ (-1074 : ℤ) = q at h1 h2 h3 hdd ⊢
      generalize ud = u0 at h1 h2 h3 split ⊢
      linarith only [split, h1, h2, h3, hdd]
    have hXG1 : |X * G| ≤ 2 ^ (-1022 : ℤ) := by
      rw [hXG]; exact (mul_le_of_le_one_right hX.le hG).trans hs.le
    have hle : |val a * val b| ≤ 2 ^ (-1022 : ℤ) * 2 := by
      have := abs_sub_abs_le_abs_sub (val a * val b) (X * G)
      have h3 : 3 * (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-1022 : ℤ) := by
        refine le_trans (mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ 2 ^ (2 : ℤ) by norm_num) hdd) ?_
        rw [← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [this, t, h3, hXG1]
    have hb' : |val a * val b| ≤ 2 ^ (1023 : ℤ) := by
      refine hle.trans ?_
      rw [← zpow_add_one₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨f, e⟩ := F64.mulM_err m fa hb.1 hb'
    rw [hu', he'] at e
    have h4 : ud * |val a * val b| ≤ 2 * 2 ^ (-1074 : ℤ) := by
      refine (mul_le_mul_of_nonneg_left hle hu).trans (le_of_eq ?_)
      unfold ud
      rw [← mul_assoc, ← zpow_add₀ (by norm_num), show (-52 : ℤ) + -1022 = -1074 by norm_num]
      ring
    refine close64_of_rel f (k := 0) (j := 6) le_rfl (by norm_num) ?_ (by norm_num)
    have h2 := abs_sub_le (val (ExecFloat.Binary.mul a b m)) (val a * val b) (X * G)
    rw [zero_mul, zero_add]
    generalize (2 : ℝ) ^ (-1074 : ℤ) = q at h2 e h4 t ⊢
    linarith only [h2, e, h4, t]

/-- A correctly rounded `e^x` is faithful. -/
theorem exp_faith {f : Binary64 → Binary64} (h : Mathri.Exp.ExpSpec64CR f) {x : Binary64}
    (hx : Fin64 x) (hl : val x ≤ 709) :
    Fin64 (f x) ∧ |val (f x) - Real.exp (val x)| ≤ F64.ulp (Real.exp (val x)) := by
  have h1 := h.1 x hx (by linarith only [hl, Real.log_two_gt_d9])
  refine ⟨h1.1, ?_⟩
  rw [h1.2]
  have h2 : FloatLib.Floats.Formats.BinaryInterchange.Model.halfUlpAt F64.fmt (Real.exp (val x)) =
      F64.ulp (Real.exp (val x)) / 2 := rfl
  have h3 := (FloatLib.Floats.Formats.BinaryInterchange.Model.abs_roundAt_sub_le F64.fmt
    (Real.exp (val x))).trans_eq h2
  have h4 := ulp64_nonneg (Real.exp (val x))
  linarith only [h3, h4]

theorem exp709 {x : ℝ} (h : x ≤ 709) : Real.exp x ≤ 15 * 2 ^ (1019 : ℤ) := by
  have h1 : Real.exp 709 * Real.exp (89 / 1000) ≤ 2 ^ 1023 := by
    rw [← Real.exp_add]; exact exp_le_two_pow 1023 (by norm_num)
  have h2 := Real.add_one_le_exp (89 / 1000 : ℝ)
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 709).le
  refine (Real.exp_le_exp.2 h).trans ?_
  have h4 : (2 : ℝ) ^ 1023 = 16 * 2 ^ (1019 : ℤ) := by
    rw [show (1019 : ℤ) = ((1019 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
  have h5 : (0 : ℝ) ≤ 2 ^ (1019 : ℤ) := by positivity
  rw [h4] at h1
  generalize (2 : ℝ) ^ (1019 : ℤ) = M at h1 h5 ⊢
  linarith only [h1, h3, h5]

end Mathri.Complex.Exp
