/-
**`digamma` in binary32 within an ulp** (`dgfFn_spec`): the binary64 program, rounded once. For `x > 0` the program is
within a binary64 ulp. For `x < 0` it is within a binary64 ulp or `2^-53`, and `|ψ| ≥ 2^-28` there
(`Mathri.Special.Digamma.F32.Neg`), so that the error stays below `2^-25·|ψ|`.
-/
module

public import Mathri.Special.Digamma.F64.P0A.Spec
public import Mathri.Special.Digamma.F32.Neg
public import Mathri.Special.IR.Call1
import Mathri.Special.F32.RndClose26
import Mathri.Special.F64.NearU
import Mathri.Special.Erfinv.F64.Cast
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.HalfUlp

@[expose] public section

namespace Mathri.Special.Digamma.F32

open Mathri.IR Mathri.F64 Mathri.Special.Digamma.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.Erfinv

set_option exponentiation.threshold 2000

/-- The program. -/
def dgfFn (b : Bool) (D : Tabs) (name : String) : Fn1 := via64 (nm b "digamma_f64") (dgFn b D "") name

private theorem rnd_infOf (r : ℝ) : rndF (infOf64 r) = Pow.infOf32 r := by
  unfold infOf64 Pow.infOf32
  split_ifs
  · exact rnd_ninf64
  · exact rnd_inf64

/-- A binary64 value within an ulp, rounded to binary32, is within an ulp. -/
theorem close_rnd {y : Binary64} {v : ℝ} (h : Close64 y v 0) : Pow.Close32 (rndF y) v 0 := by
  have hu : F64.ulp v ≤ 1 / 2 ^ 26 * |v| + 1 / 2 ^ 152 := by
    have a0 := abs_nonneg v
    rcases le_total ((2 : ℝ) ^ (-1000 : ℤ)) |v| with h | h
    · refine (ulp_le_rel h).trans ?_
      norm_num
      linarith only [a0]
    · have h1 : F64.ulp v ≤ 2 ^ (-152 : ℤ) := by
        have e : |(2 : ℝ) ^ (-1000 : ℤ)| = 2 ^ (-1000 : ℤ) := abs_of_pos (by positivity)
        refine (Model.ulpAt_mono F64.fmt (h.trans e.ge)).trans ((ulp_le_rel e.ge).trans ?_)
        rw [e, show (2 : ℝ) ^ (-152 : ℤ) = 2 ^ (-100 : ℤ) / 2 ^ 52 by norm_num]
        exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by positivity)
      norm_num at h1 ⊢
      linarith only [h1, a0]
  rcases h with ⟨f, h⟩ | ⟨h1, h2⟩
  · rw [zpow_zero, one_mul] at h
    exact rnd_close26 f (h.trans hu)
  · refine .inr ⟨by rw [h1, rnd_infOf], ?_⟩
    rw [zpow_zero, one_mul] at h2 ⊢
    have h3 := F32.ulp_ge v
    have a0 := abs_nonneg v
    have h5 : (2 : ℝ) ^ 1000 < max64 := by
      rw [max64_def]
      have e4 : (2 : ℝ) ^ 1024 = 4 * 2 ^ 1022 := by rw [pow_add 2 1022 2]; ring
      have := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (show 971 ≤ 1022 by norm_num)
      have := pow_lt_pow_right₀ (a := (2 : ℝ)) (by norm_num) (show 1000 < 1022 by norm_num)
      have e5 : (0 : ℝ) < 2 ^ 1000 := by positivity
      rw [e4]
      generalize (2 : ℝ) ^ 1022 = A at *
      generalize (2 : ℝ) ^ 1000 = B at *
      generalize (2 : ℝ) ^ 971 = C at *
      linarith only [‹C ≤ A›, ‹B < A›, e5]
    have h6 : Pow.max32 ≤ 2 ^ 128 := by rw [Pow.max32]; linarith only [show (0 : ℝ) < 2 ^ 104 by positivity]
    have h7 : (2 : ℝ) ^ 128 * 4 ≤ 2 ^ 1000 := by
      rw [show (2 : ℝ) ^ 128 * 4 = 2 ^ 130 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h8 : (1 : ℝ) / 2 ^ 152 ≤ 1 := by norm_num
    have h9 : 0 ≤ F32.ulp v := le_trans (by positivity) h3
    have h10 : (1 : ℝ) ≤ 2 ^ 128 := one_le_pow₀ (by norm_num)
    generalize (2 : ℝ) ^ 1000 = B at *
    generalize (2 : ℝ) ^ 128 = C at *
    norm_num at hu h8
    linarith only [h2, hu, h5, h6, h7, h8, h9, h10, a0]

/-- Within `2^-53` of `v`, `|v| ≥ 2^-28`. -/
theorem abs_rnd {y : Binary64} {v : ℝ} (f : Fin64 y) (h : |val y - v| ≤ 1 / 2 ^ 53) (h1 : 1 / 2 ^ 28 ≤ |v|) :
    Pow.Close32 (rndF y) v 0 := by
  rcases le_total |v| 1 with h2 | h2
  · refine .inl ?_
    have hy : |val y| ≤ 2 ^ (127 : ℤ) := by
      have := abs_sub_abs_le_abs_sub (val y) v
      have : (1 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
      have : (2 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
      linarith only [‹|val y| - |v| ≤ _›, ‹(1 : ℝ) / 2 ^ 53 ≤ 1›, this, h, h2]
    obtain ⟨g, e⟩ := rnd_spec f hy
    refine ⟨g, ?_⟩
    rw [e, zpow_zero, one_mul]
    refine F32.faithful (le_trans ?_ (F32.half_ulp_rel v))
    norm_num at h h1 ⊢
    linarith only [h, h1]
  · refine rnd_close26 f ?_
    norm_num at h ⊢
    linarith only [h, h2]

/-- **The promise.** -/
theorem dgfFn_spec (b : Bool) {D : Tabs} (hD : TabsOK D) (name : String) : Spec32 (dgfFn b D name).run 0 := by
  obtain ⟨p, n, z0, z1, ni, i1, i2, na⟩ := dgFn_spec b hD ""
  generalize hg : (dgFn b D "").run = g at *
  rw [show (dgfFn b D name).run = fun x => rndF (g (extF x)) from funext fun x => by rw [← hg]; exact via64_run _ _ _ x]
  refine ⟨fun x fx h0 hn => ?_, ?_, ?_, fun x fx h0 hn => ?_, ?_, ?_, fun x hx => rnd_nan (na _ (ext_nan hx))⟩
  · obtain ⟨f, e⟩ := ext_spec fx
    rcases lt_or_gt_of_ne h0 with h | h
    · have hn := hn h
      have q := n (extF x) f (by rw [e]; exact h) (by rw [e]; exact hn)
      rw [e] at q
      rcases q with q | ⟨q1, q2⟩
      · exact close_rnd q
      · rw [zpow_zero, one_mul] at q2
        exact abs_rnd q1 q2 (neg_low fx h hn)
    · have q := p (extF x) f (by rw [e]; exact h)
      rw [e] at q
      exact close_rnd q
  · have e : extF F32.zero32 = zero64 := by apply Configured.Family.toModel_injective; decide +kernel
    change rndF (g (extF _)) = _
    rw [e, z0]; exact rnd_ninf64
  · have e : extF Mathri.Tgamma.nzero32 = nzero64 := by apply Configured.Family.toModel_injective; decide +kernel
    change rndF (g (extF _)) = _
    rw [e, z1]; exact rnd_inf64
  · obtain ⟨f, e⟩ := ext_spec fx
    exact rnd_nan (ni _ f (by rw [e]; exact h0) (by rw [e]; exact hn))
  · change rndF (g (extF _)) = _
    rw [ext_inf]; exact (congrArg rndF i1).trans rnd_inf64
  · change ExecFloat.Binary.isNaN (rndF (g (extF _))) = _
    rw [ext_ninf]; exact rnd_nan i2

end Mathri.Special.Digamma.F32
