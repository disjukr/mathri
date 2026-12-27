/-
**The binary64 `atan2pi` without FMA in every rounding mode.** Where `|y/x|` is huge, or tiny with
`x < 0`, `atan2pi` is within `2^-60` of `±1/2` or `±1` (`Mathri.Atanpi.F64.AnyMode.a2Far`); elsewhere
the double-double of the FMA-free `atan2` (`Mathri.Atan2.F64.AnyMode.nfHL`) is multiplied by `1/π`
without FMA (`ivMulN`) and the ending is scaled. NaN, undecided, where `atan2` gives it, for zeros,
infinities and NaNs, and where the factor of the scaling is `2^-1016` or less.
* `nfF` is faithful where it is not NaN: the directed modes of the `_pN` (`Mathri.TryMode`);
* `nfCR` is rounded in the mode where it is not NaN: those of `_cr` (`Mathri.TryDir`).
-/
module

public import Mathri.Atan2.F64.AnyMode.NoFma.Fn
public import Mathri.Atanpi.F64.AnyMode.Atan2Fn
public import Mathri.Atanpi.F64.AnyMode.NoFma.Mul
import all Mathri.Atanpi.F64.AnyMode.Atan2Fn

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Atan2.F64.AnyMode Mathri.Atanpi.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-- Whether the double-double is taken: not `nfBad`, and the factor above `2^-1016`. -/
noncomputable def a2nOk (y x : Binary64) : Bool :=
  decide ((nfBad y x).toNat < (1#64).toNat) &&
    decide ((0x0070000000000000#64).toNat < (bits64 (nfSc y x)).toNat)

/-- The kernel arm with the ending `e`. -/
noncomputable def a2nMain (e : Mode → Binary64 → Binary64 → Binary64) (m : Mode) (y x : Binary64) :
    Binary64 :=
  if nfTny y x = true then nfTnyR m y
  else if a2nOk y x = true then
    ExecFloat.Binary.mul
      (e m (ivMulN m (nfHL m y x).1 (nfHL m y x).2).1 (ivMulN m (nfHL m y x).1 (nfHL m y x).2).2)
      (nfSc y x) m
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The function with the ending `e` of the double-double. -/
noncomputable def a2nG (e : Mode → Binary64 → Binary64 → Binary64) (m : Mode) (y x : Binary64) :
    Binary64 :=
  if aoOk x = true then
    if aoOk y = true then
      if a2FarC y x = true then a2Far m y x else a2nMain e m y x
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The faithful function, or NaN. -/
noncomputable def a2nF : Mode → Binary64 → Binary64 → Binary64 := a2nG fixDD

/-- The rounded function, or NaN. -/
noncomputable def a2nCR : Mode → Binary64 → Binary64 → Binary64 :=
  a2nG fun m => zivDDN m (ExecFloat.Binary.ofNatBits wIvE)

/-- The kernel arm, on `[x, y]`, with the ending `e`. -/
def a2nMainIR (e : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64) : Exp [.f64, .f64] .f64 :=
  nfCall (v# 1) (v# 0)
    (.let_ "r" (.unpack (ts := [.f64, .f64]) (names := ["p", "s"]) ivMulNIR e)
      (nfLastIR (.ite (.ult (v# 5) (.word 1#64))
          (.ult (.word 0x0070000000000000#64) (.bits64 (v# 4))) (.bconst false))))

theorem a2nIR_evalM (name : String) (main : Exp [.f64, .f64] .f64)
    (e : Mode → Binary64 → Binary64 → Binary64)
    (m : Mode) (pool : Nat → Binary32) (y x : Binary64)
    (h : main.evalM m pool (.cons x (.cons y .nil)) = a2nMain e m y x) :
    (a2IR name main).evalM m pool (.cons x (.cons y .nil)) = a2nG e m y x := by
  unfold a2IR a2nG aoOk absW
  simp only [Exp.evalM, Env.get, a2Sel_evalM name main m pool y x _ h, decide_eq_true_eq]

theorem a2nMainIR_evalM (e : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64)
    (f : Mode → Binary64 → Binary64 → Binary64)
    (he : ∀ (Γ : List Ty) (m : Mode) (pool : Nat → Binary32) (s p : Binary64) (ρ : Env Γ),
      (e (Γ := Γ)).evalM m pool (.cons s (.cons p ρ)) = f m p s)
    (m : Mode) (pool : Nat → Binary32) (y x : Binary64) :
    (a2nMainIR e).evalM m pool (.cons x (.cons y .nil)) = a2nMain f m y x := by
  unfold a2nMainIR a2nMain a2nOk
  rw [nfCall_evalM]
  simp only [Exp.evalM, Env.get, ivMulNIR_evalM, Env.pushT, List.reverseAux, he]
  rw [nfLastIR_evalM _ _ _ _ _ _ _ _ _ _ _ rfl]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  by_cases ht : nfTny y x = true
  · rw [ite_eq_left ht, ite_eq_left ht]
  rw [ite_eq_right ht, ite_eq_right ht]
  simp only [Bool.and_eq_true]
  by_cases hb : (nfBad y x).toNat < (1#64).toNat
  · simp only [hb, ↓reduceIte, true_and, decide_eq_true_eq, bits64]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, false_and]

/-- The faithful program. -/
def a2nFn : Fn2D := ⟨"mathri_atan2pi_p0_any_nf", a2IR "atan2pi_main_nf" (a2nMainIR fixDDIR)⟩

theorem a2nFn_runM (m : Mode) (y x : Binary64) : a2nFn.runM m y x = a2nF m y x :=
  a2nIR_evalM _ _ fixDD m _ y x (a2nMainIR_evalM _ fixDD
    (fun _ m pool s p ρ => by simp only [fixDDIR_evalM]) m _ y x)

/-- The rounded program. -/
def a2nCRFn : Fn2D := ⟨"mathri_atan2pi_cr_any_nf", a2IR "atan2pi_cr_main_nf" (a2nMainIR (zivDDNIR wIvE))⟩

theorem a2nCRFn_runM (m : Mode) (y x : Binary64) : a2nCRFn.runM m y x = a2nCR m y x :=
  a2nIR_evalM _ _ (fun m => zivDDN m (ExecFloat.Binary.ofNatBits wIvE)) m _ y x (a2nMainIR_evalM _
    (fun m => zivDDN m (ExecFloat.Binary.ofNatBits wIvE))
    (fun _ m pool s p ρ => by simp only [zivDDNIR_evalM]) m _ y x)

end Mathri.Atanpi.F64.AnyMode.NoFma
