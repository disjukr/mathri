/-
`sin y` and `cos y` of one argument for the complex programs of round-to-nearest: the faithful pair of
`Reals.sincos`, but `(y, 1)` for tiny `y`. Each is within `2^-52` of the exact value, relatively, and exact
at zero.
-/
module

public import Mathri.Complex.AnyModeArith
public import Mathri.Sin.F64.P0.SinCosSpec

@[expose] public section

namespace Mathri.Complex

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

/-- `1`. -/
abbrev cisOne : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- `(sin y, cos y)`. -/
def cisE {Γ : List Ty} (sc : Fn1DI) (y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .ite (tinyE y)
    (.note (.rem "|y| < 2^-27: sin y is y and cos y is 1, to the accuracy kept.") <|
      pairE y (.f64 0x3ff0000000000000))
    (.note (.rem "sin y and cos y, faithful, from one reduction.") <| callPair sc y)

/-- The value of `cisE`. -/
def cis (sc : Fn1DI) (y : Binary64) : Binary64 × Binary64 :=
  if Tiny y then (y, cisOne) else sc.run y

theorem cisE_eval {Γ : List Ty} (sc : Fn1DI) (y : Exp Γ .f64) (ρ : Env Γ) :
    (cisE sc y).eval ρ = ((cis sc (y.eval ρ)).1, (cis sc (y.eval ρ)).2, ()) := by
  have h : (tinyE y).eval ρ = decide (Tiny (y.eval ρ)) := rfl
  change (if (tinyE y).eval ρ = true then _ else _) = _
  rw [h]
  unfold cis
  simp only [decide_eq_true_iff]
  split_ifs <;> rfl

/-- A program that names both parts of a pair. -/
theorem unpack_eval {Γ : List Ty} {t : Ty} {nm : List String} (e : Exp Γ (.tup [.f64, .f64]))
    (k : Exp (.f64 :: .f64 :: Γ) t) (ρ : Env Γ) :
    (Exp.unpack (names := nm) e k).eval ρ =
      k.eval (.cons (e.eval ρ).2.1 (.cons (e.eval ρ).1 ρ)) := rfl

/-- The sine of `sincos`, as a program. -/
private def sinOf (sc : Fn1DI) : Fn1D :=
  ⟨"", .unpack (names := ["sy", "cy"]) (callPair sc (v# 0)) (v# 1)⟩

/-- The cosine of `sincos`, as a program. -/
private def cosOf (sc : Fn1DI) : Fn1D :=
  ⟨"", .unpack (names := ["sy", "cy"]) (callPair sc (v# 0)) (v# 0)⟩

private theorem sinOf_run (sc : Fn1DI) (y : Binary64) : (sinOf sc).run y = (sc.run y).1 := (rfl)

private theorem cosOf_run (sc : Fn1DI) (y : Binary64) : (cosOf sc).run y = (sc.run y).2 := (rfl)

theorem cisOne_spec : Fin64 cisOne ∧ val cisOne = 1 := by
  have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [cisOne, this.2]; norm_num⟩

theorem cis_rel (sc : Sin.CertifiedSinCos64) {y : Binary64} (hy : Fin64 y) :
    Rel (cis sc.fn y).1 (Real.sin (val y)) ud ∧ Rel (cis sc.fn y).2 (Real.cos (val y)) ud := by
  have fs : Faith ((sinOf sc.fn).runM .nearest y) (Real.sin (val y)) := by
    rw [Fn1D.runM_nearest, sinOf_run]
    have := sc.sound.1.1 y hy
    exact ⟨this.1, by simpa using this.2⟩
  have fc : Faith ((cosOf sc.fn).runM .nearest y) (Real.cos (val y)) := by
    rw [Fn1D.runM_nearest, cosOf_run]
    have := sc.sound.2.1 y hy
    exact ⟨this.1, by simpa using this.2⟩
  have gs := rel_gsin_of (n := "") hy fs
  have gc := rel_gcos_of (n := "") hy fc
  rw [gOdd_runM, Fn1D.runM_nearest, sinOf_run] at gs
  rw [gEven_runM, Fn1D.runM_nearest, cosOf_run] at gc
  unfold cis
  split_ifs with c
  · rw [ite_eq_left c] at gs gc; exact ⟨gs, gc⟩
  · rw [ite_eq_right c] at gs gc; exact ⟨gs, gc⟩

/-- At zero the values are exact. -/
theorem cis_zero (sc : Fn1DI) {y : Binary64} (hy : Fin64 y) (h : val y = 0) :
    cis sc y = (y, cisOne) := by
  unfold cis
  rw [ite_eq_left]
  by_contra c
  have := (tiny_iff hy).2 c
  rw [h, abs_zero] at this
  exact absurd this (not_le.2 (by positivity))

end Mathri.Complex
