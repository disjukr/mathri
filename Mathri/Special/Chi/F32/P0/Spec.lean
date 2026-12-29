/-
**`chi` in binary32 within an ulp** (`chifFn_spec`): the binary64 program, within an ulp too, rounded once.
-/
module

public import Mathri.Special.Chi.Spec
public import Mathri.Special.IR.Call1
import Mathri.Special.Digamma.F32.P0.Spec
import Mathri.Special.Erfinv.F64.Cast

@[expose] public section

namespace Mathri.Special.Chi.F32

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv FloatLib.Floats

/-- **The promise.** -/
theorem chifFn_spec (k : String) {f : Fn1D} (h : Spec64 f.run 0) (name : String) : Spec32 (via64 k f name).run 0 := by
  rw [show (via64 k f name).run = fun x => rndF (f.run (extF x)) from funext (via64_run k f name)]
  generalize f.run = g at h
  obtain ⟨p, na, i1, i2, z, n⟩ := h
  refine ⟨fun x fx h0 => ?_, fun x hx => rnd_nan (na _ (ext_nan hx)), ?_, ?_, fun x fx h0 => ?_, fun x fx h0 => ?_⟩
  · obtain ⟨f, e⟩ := ext_spec fx
    have q := p (extF x) f (by rw [e]; exact h0)
    rw [e] at q
    exact Digamma.F32.close_rnd q
  · change rndF (g (extF _)) = _
    rw [ext_inf]; exact (congrArg rndF i1).trans rnd_inf64
  · change ExecFloat.Binary.isNaN (rndF (g (extF _))) = _
    rw [ext_ninf]; exact rnd_nan i2
  · obtain ⟨f, e⟩ := ext_spec fx
    exact (congrArg rndF (z _ f (by rw [e]; exact h0))).trans rnd_ninf64
  · obtain ⟨f, e⟩ := ext_spec fx
    exact rnd_nan (n _ f (by rw [e]; exact h0))

end Mathri.Special.Chi.F32
