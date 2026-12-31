/-
**`ci` in binary32** (`cifFn_spec`): the binary64 program, rounded once.
-/
module

public import Mathri.Special.Ci.Spec
public import Mathri.Special.IR.Call1
import Mathri.Special.Ci.F64.HugeReal
import Mathri.Special.F64.CallD
import Mathri.Special.Erfinv.F64.Cast
import Mathri.F32.EFT
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Ci.F32

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv Mathri.Special.SinInt FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `Ci` of the numbers from `2^-149` on is small. -/
private theorem ciR_bd {x : ℝ} (h : 2 ^ (-149 : ℤ) ≤ x) : |ciR x| ≤ 200 := by
  have x0 : 0 < x := (zpow_pos (by norm_num) _).trans_le h
  rcases le_total x 1 with h1 | h1
  · have k1 := tr_series true (n := 0) (X := 1) (ε := 3) (by
      have := Real.exp_one_lt_d9; norm_num; linarith only [this]) x0.le h1
    rw [Finset.sum_range_zero, sub_zero] at k1
    change |ciR x - (Real.eulerMascheroniConstant + Real.log x)| ≤ _ at k1
    have g1 := Real.one_half_lt_eulerMascheroniConstant
    have g2 := Real.eulerMascheroniConstant_lt_two_thirds
    have l1 := Real.log_nonpos x0.le h1
    have l2 := Real.log_le_log (zpow_pos (by norm_num) _) h
    rw [Real.log_zpow] at l2
    have l3 := Mathri.Real.log2_lt
    push_cast at l2
    obtain ⟨a, b⟩ := abs_le.1 k1
    rw [abs_le]; constructor <;> norm_num at a b l3 ⊢ <;> linarith only [a, b, g1, g2, l1, l2, l3, h1, x0]
  · have k := ci_huge x0
    have q : 2 / x ^ 2 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ h1)
    have s : |Real.sin x / x| ≤ 1 := by
      rw [abs_div, abs_of_pos x0]; exact div_le_one_of_le₀ ((Real.abs_sin_le_one x).trans h1) x0.le
    have := abs_sub_abs_le_abs_sub (ciR x) (Real.sin x / x)
    linarith only [this, k, q, s]

/-- The smallest positive number. -/
private theorem val_ge {x : Binary32} (fx : F32.Fin32 x) (h : 0 < F32.val x) : 2 ^ (-149 : ℤ) ≤ F32.val x := by
  obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val fx
  have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  rw [hv] at h ⊢
  have m0 : 0 < (m : ℝ) := by by_contra hc; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) p.le; linarith only [this, h]
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast Int.cast_pos.1 m0
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ ≤ m * 2 ^ e := le_mul_of_one_le_left p.le m1

/-- **The last rounding**, of a value with a relative and an absolute error. -/
private theorem rn_abs {v w δ : ℝ} (h : |w - v| ≤ 1 / 2 ^ 52 * |v| + 1 / 2 ^ 200 + δ) :
    |Model.roundAt F32.fmt w - v| ≤ max (F32.ulp v) (8 * δ) := by
  have hu := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  have v0 := abs_nonneg v
  obtain ⟨c, hc, uc, -, -⟩ := F32.ulp_spec v
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by rw [uc]; exact zpow_le_zpow_right₀ (by norm_num) hc
  rcases le_or_gt δ (F32.ulp v / 4) with h1 | h1
  · exact (F32.faithful (h.trans (by norm_num at hu h2 ⊢; linarith only [h1, hu, v0, h2]))).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have e : |Model.roundAt F32.fmt w - w| ≤ 2 ^ (-24 : ℤ) * |w| + 2 ^ (-150 : ℤ) := F32.round_err w
    have b := abs_le_of_sub h
    have t := abs_add_le (Model.roundAt F32.fmt w - w) (w - v)
    rw [sub_add_sub_cancel] at t
    norm_num at t e b h h1 h2 hu ⊢; linarith only [t, e, b, h, h1, h2, hu, v0]

/-- **The promise.** -/
theorem cifFn_spec (k : String) {f : Fn1D} (h : Strong64 f.run 0) (name : String) : Strong32 (via64 k f name).run 0 := by
  rw [show (via64 k f name).run = fun x => rndF (f.run (extF x)) from funext (via64_run k f name)]
  generalize f.run = g at h
  obtain ⟨p, na, i1, i2, z, n⟩ := h
  refine ⟨fun x fx h0 => ?_, fun x hx => rnd_nan (na _ (ext_nan hx)), ?_, ?_, fun x fx h0 => ?_, fun x fx h0 => ?_⟩
  · obtain ⟨f, e⟩ := ext_spec fx
    have q := p (extF x) f (by rw [e]; exact h0)
    rw [e, zpow_zero, one_mul] at q
    have xl := val_ge fx h0
    have b := ciR_bd xl
    set v := ciR (F32.val x)
    have u := ulp64_le v
    have v0 := abs_nonneg v
    have q0 : 0 < 1 / F32.val x := by positivity
    have T : tol64 (F32.val x) ≤ 1 / 2 ^ 52 * |v| + 1 / 2 ^ 1074 + (if 8 ≤ F32.val x ∧ F32.val x < 2 ^ 120 then 1 / 2 ^ 55 / F32.val x else 0) := by
      unfold tol64
      split_ifs with hc
      · have p1 : 0 ≤ 1 / 2 ^ 52 * |v| + 1 / 2 ^ 1074 := by positivity
        have p2 : 0 ≤ 1 / 2 ^ 55 / F32.val x := by positivity
        exact max_le (by linarith only [u, p2]) (by linarith only [p1])
      · rw [add_zero]; exact u
    have E := q.2.trans T
    have p74 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have E' := E.trans (add_le_add (add_le_add le_rfl p74) le_rfl)
    have h127 : |F64.val (g (extF x))| ≤ 2 ^ (127 : ℤ) := by
      have t := abs_le_of_sub E'
      have s : (if 8 ≤ F32.val x ∧ F32.val x < 2 ^ 120 then 1 / 2 ^ 55 / F32.val x else 0) ≤ 1 := by
        split_ifs with hc
        · rw [div_le_one h0]; norm_num; linarith only [hc.1]
        · norm_num
      norm_num at t b ⊢; linarith only [t, b, s]
    obtain ⟨f32, v32⟩ := rnd_spec q.1 h127
    refine ⟨f32, ?_⟩
    change |F32.val (rndF (g (extF x))) - v| ≤ _
    rw [v32, zpow_zero, one_mul]
    unfold tol32
    split_ifs at E' ⊢ with hc
    · rw [div_eq_mul_one_div (1 / 2 ^ 55 : ℝ)] at E'
      rw [div_eq_mul_one_div (1 / 2 ^ 52 : ℝ)]
      exact (rn_abs E').trans (max_le_max le_rfl (le_of_eq (by ring)))
    · refine F32.faithful (E'.trans ?_)
      have hu := F32.ulp_ge v
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
      obtain ⟨c, hc, uc, -, -⟩ := F32.ulp_spec v
      have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by rw [uc]; exact zpow_le_zpow_right₀ (by norm_num) hc
      rw [add_zero]
      norm_num at hu h2 ⊢; linarith only [hu, h2, v0]
  · change rndF (g (extF _)) = _
    rw [ext_inf]; exact (congrArg rndF i1).trans (by decide +kernel)
  · change ExecFloat.Binary.isNaN (rndF (g (extF _))) = _
    rw [ext_ninf]; exact rnd_nan i2
  · obtain ⟨f, e⟩ := ext_spec fx
    exact (congrArg rndF (z _ f (by rw [e]; exact h0))).trans rnd_ninf64
  · obtain ⟨f, e⟩ := ext_spec fx
    exact rnd_nan (n _ f (by rw [e]; exact h0))

end Mathri.Special.Ci.F32
