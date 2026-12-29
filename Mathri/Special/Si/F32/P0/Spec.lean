/-
**`si` in binary32 within an ulp** (`sifFn_spec`): the binary64 program, within an ulp too, rounded once.
-/
module

public import Mathri.Special.Si.Spec
public import Mathri.Special.IR.Call1
import Mathri.Special.Si.F64.Far
import Mathri.Special.Digamma.F32.P0.Spec
import Mathri.Special.Erfinv.F64.Cast
import Mathri.Special.F64.CallD

@[expose] public section

namespace Mathri.Special.Si.F32

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv Mathri.Special.SinInt FloatLib.Floats

/-- **The promise.** -/
theorem sifFn_spec (k : String) {f : Fn1D} (h : Spec64 f.run 0) (name : String) : Spec32 (via64 k f name).run 0 := by
  rw [show (via64 k f name).run = fun x => rndF (f.run (extF x)) from funext (via64_run k f name)]
  generalize f.run = g at h
  obtain ⟨p, na, i1, i2, z⟩ := h
  refine ⟨fun x fx => ?_, fun x hx => rnd_nan (na _ (ext_nan hx)), ?_, ?_, fun x fx h0 => ?_⟩
  · obtain ⟨f, e⟩ := ext_spec fx
    have q := p (extF x) f
    rw [e] at q
    have h8 : |F64.val (g (extF x))| ≤ 2 ^ (127 : ℤ) := by
      have b := F64.siR_bd (F32.val x)
      have h := q.2
      rw [zpow_zero, one_mul] at h
      have t := abs_le_of_sub h
      have u := ulp64_le (siR (F32.val x))
      have p : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have k : (100 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
      generalize (1 : ℝ) / 2 ^ 1074 = c at u p
      norm_num at u; linarith only [b, t, u, p, k]
    have fin := (rnd_spec q.1 h8).1
    rcases Digamma.F32.close_rnd (.inl q) with q | ⟨h, -⟩
    · exact q
    · exfalso
      rw [h] at fin
      revert fin
      unfold Pow.infOf32
      split_ifs <;> decide +kernel
  · change rndF (g (extF _)) = _
    rw [ext_inf]; exact (congrArg rndF i1).trans (by decide +kernel)
  · change rndF (g (extF _)) = _
    rw [ext_ninf]; exact (congrArg rndF i2).trans (by decide +kernel)
  · obtain ⟨f, e⟩ := ext_spec fx
    exact (congrArg rndF (z _ f (by rw [e]; exact h0))).trans (rnd_ext_zero fx h0)

end Mathri.Special.Si.F32
