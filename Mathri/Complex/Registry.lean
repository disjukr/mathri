/-
The certified complex functions, by family. Every program is given for any correctly rounded real
functions (`Reals`): its theorem uses only their promises, so it holds of the program that the public
name `mathri_<func>_cr` runs on each target. `MathriEmitComplex.lean` prints the list.
-/
module

public import Mathri.Complex.Basic
public import Mathri.Complex.Reals
public import Mathri.Complex.OrElse
public import Mathri.Complex.Asin.F64.AnyMode.Spec
public import Mathri.Complex.Asinh.F64.AnyMode.Spec
public import Mathri.Complex.Atanh.F64.AnyMode.Spec
public import Mathri.Complex.Atan.F64.AnyMode.Spec
public import Mathri.Complex.Sinh.F32.AnyMode.Spec
public import Mathri.Complex.Sin.F32.AnyMode.Fn
public import Mathri.Complex.Sqrt.F32.AnyMode.Fn
public import Mathri.Complex.Sqrt.F64.AnyMode.Spec
public import Mathri.Complex.Sin.F64.AnyMode.Fn
public import Mathri.Complex.Exp.F64.AnyMode.Spec
public import Mathri.Complex.Exp.F32.AnyMode.Spec
public import Mathri.Complex.Guard
public import Mathri.Complex.Exp.F32.PE0.Fn
public import Mathri.Complex.Exp.F64.PE3.Fn
public import Mathri.Complex.Log.F32.PE0.Fn
public import Mathri.Complex.Log2.F32.PE0.Fn
public import Mathri.Complex.Log10.F32.PE0.Fn
public import Mathri.Complex.Log1p.F32.PE0.Fn
public import Mathri.Complex.Log2p1.F32.PE0.Fn
public import Mathri.Complex.Log10p1.F32.PE0.Fn
public import Mathri.Complex.Sqrt.F32.PE0.Fn
public import Mathri.Complex.Sinh.F32.PE0.Fn
public import Mathri.Complex.Tanh.F32.PE0.Fn
public import Mathri.Complex.Sinh.F64.PE3.Fn
public import Mathri.Complex.Sin.F32.PE0.Fn
public import Mathri.Complex.Tan.F32.PE0.Fn
public import Mathri.Complex.Sin.F64.PE3.Fn
public import Mathri.Complex.Rsqrt.F32.PE0.Fn
public import Mathri.Complex.Sqrt.F64.PE2.Fn
public import Mathri.Complex.Atanh.F32.PE0.Fn
public import Mathri.Complex.Atan.F32.PE0.Fn
public import Mathri.Complex.Atanh.F64.PE4.Fn
public import Mathri.Complex.Atan.F64.PE4.Fn
public import Mathri.Complex.Tanh.F64.PE4.Fast
public import Mathri.Complex.Tan.F64.PE4.Fn
public import Mathri.Complex.Rootn.F32.PE0.Fn
public import Mathri.Complex.Rootn.F64.PE4.Fn
public import Mathri.Complex.Tanpi.F32.PE0.Fn
public import Mathri.Complex.Asin.F32.PE0.Fn
public import Mathri.Complex.Asinh.F32.PE0.Fn
public import Mathri.Complex.Pi.F32.PE0.Fn
public import Mathri.Complex.Log.F64.PE3.Fn
public import Mathri.Complex.Log2.F64.PE3.Fn
public import Mathri.Complex.Log10.F64.PE3.Fn
public import Mathri.Complex.Log1p.F64.PE3.Fn
public import Mathri.Complex.Log2p1.F64.PE3.Fn
public import Mathri.Complex.Log10p1.F64.PE3.Fn
public import Mathri.Complex.Exp2.F32.PE0.Fn
public import Mathri.Complex.Exp10.F32.PE0.Fn
public import Mathri.Complex.Pi.F64.PE4.Fn
public import Mathri.Complex.Rsqrt.F64.PE3.Fn
public import Mathri.Complex.Exp2.F64.PE3.Fn
public import Mathri.Complex.Exp10.F64.PE3.Fn
public import Mathri.Complex.Atanpi.F32.PE0.Fn
public import Mathri.Complex.Atanpi.F64.PE4.Fn
public import Mathri.Complex.Tanpi.F64.PE5.Fn
public import Mathri.Complex.Asin.F64.PE4.Fn
public import Mathri.Complex.Asinh.F64.PE4.Fn
public import Mathri.Complex.Expm1.F32.PN0.Fn
public import Mathri.Complex.Expm1.F64.PN3.Fn
public import Mathri.Complex.Exp2m1.F32.PN0.Fn
public import Mathri.Complex.Exp2m1.F64.PN4.Fn
public import Mathri.Complex.Exp10m1.F32.PN0.Fn
public import Mathri.Complex.Exp10m1.F64.PN4.Fn
public import Mathri.Complex.Pow.F32.PN0K.Fn
public import Mathri.Complex.Pow.F64.PN5K.Fn
public import Mathri.Complex.Powr.F32.PN0K.Fn
public import Mathri.Complex.Powr.F64.PN5K.Fn
public import Mathri.Complex.Pown.F32.PN0K.Fn
public import Mathri.Complex.Pown.F64.PN5K.Fn
public import Mathri.Complex.Compoundn.F32.PN0K.Fn
public import Mathri.Complex.Compoundn.F64.PN5K.Fn
public import Mathri.Complex.Tgamma.F32.PN0K.Fn
public import Mathri.Complex.Tgamma.F64.PN8K.Fn

@[expose] public section

namespace Mathri.Complex

open Mathri.IR FloatLib.Floats

/-- The shape of a complex function: its C signature and how to reach its body. -/
inductive Shape : Type → Type 1 where
  | z32 : Shape Fn2I
  | z64 : Shape Fn2DI
  | zz32 : Shape Fn4I
  | zz64 : Shape Fn4DI
  | zn32 : Shape Fn3NI
  | zn64 : Shape Fn3NDI

/-- A program of a shape run in a rounding mode. Only the shapes with such programs have it. -/
def Shape.RunTy {Fn : Type} : Shape Fn → Type
  | .z32 => Binary32 → Binary32 → Binary32 × Binary32
  | .z64 => Binary64 → Binary64 → Binary64 × Binary64
  | .zz32 => PUnit
  | .zz64 => PUnit
  | .zn32 => PUnit
  | .zn64 => PUnit

def Shape.runM : {Fn : Type} → (s : Shape Fn) → Mode → Fn → s.RunTy
  | _, .z32, m, f => f.runM m
  | _, .z64, m, f => f.runM m
  | _, .zz32, _, _ => ⟨⟩
  | _, .zz64, _, _ => ⟨⟩
  | _, .zn32, _, _ => ⟨⟩
  | _, .zn64, _, _ => ⟨⟩

/-- What the directed modes compute: `any`, but `rn` on the arguments the guard holds. -/
def Shape.withOut : {Fn : Type} → (s : Shape Fn) → Option Guard → s.RunTy → s.RunTy → s.RunTy
  | _, .z64, some g, rn, any => fun x y => if g.holds x y then rn x y else any x y
  | _, .z64, none, _, any => any
  | _, .z32, _, _, any => any
  | _, .zz32, _, _, any => any
  | _, .zz64, _, _, any => any
  | _, .zn32, _, _, any => any
  | _, .zn64, _, _, any => any

/-- With `tries`, the partial program `any` in front of `rn` (`Mathri.Complex.orElse`). -/
def Shape.withTry : {Fn : Type} → (s : Shape Fn) → Bool → s.RunTy → s.RunTy → s.RunTy
  | _, .z64, true, rn, any => orElse any rn
  | _, .z64, false, _, any => any
  | _, .z32, _, _, any => any
  | _, .zz32, _, _, any => any
  | _, .zz64, _, _, any => any
  | _, .zn32, _, _, any => any
  | _, .zn64, _, _, any => any

/-- A second program of a family at the same accuracy, which the C runs in the directed modes without
changing the mode: `onRun` states the family's promise of a computed function. Where `out` holds, the C
runs the program of round-to-nearest, in that mode, as any program keeping the promise; with `tries`
it does so where a part of the second program's result is NaN. -/
structure Alt {Fn : Type} (shape : Shape Fn) (F : CFamily Fn) (p : ℤ) where
  onRun : shape.RunTy → ℤ → Prop
  promise_iff : ∀ f : Fn, F.promise f p ↔ onRun (shape.runM .nearest f) p
  fn : Fn
  /-- The name of the Lean theorem, for the C header. -/
  theorem_ : String
  out : Option Guard := none
  tries : Bool := false
  anyMode : ∀ m : Mode, m.Dir → ∀ f : Fn, F.promise f p →
    onRun (shape.withOut out (shape.runM .nearest f)
      (shape.withTry tries (shape.runM .nearest f) (shape.runM m fn))) p

/-- The alternative program of the family of that name. -/
structure AltEntry where
  {Fn : Type}
  shape : Shape Fn
  F : CFamily Fn
  p : ℤ
  alt : Alt shape F p

/-- A certified complex function. -/
structure Entry where
  {Fn : Type}
  shape : Shape Fn
  F : CFamily Fn
  impl : CImpl F

/-- The certified complex functions, for the real functions `R`; `M` for the programs that call
faithful ones. -/
def entries (R : Reals) (M : RealsM) : List Entry := [
    ⟨.z32, _, Exp.F32.PE0.impl R.exp R.sin R.cos⟩,
    ⟨.z64, _, Exp.F64.PE3.impl R.exp R.sin R.cos R.sincos⟩,
    ⟨.z32, _, Log.clogfPE0 R.log R.log1p R.atan2⟩,
    ⟨.z32, _, Log2.clog2fPE0 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z32, _, Log10.clog10fPE0 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z32, _, Log1p.clog1pfPE0 R.log R.log1p R.atan2⟩,
    ⟨.z32, _, Log2p1.clog2p1fPE0 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z32, _, Log10p1.clog10p1fPE0 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z32, _, Sqrt.F32.PE0.impl R.hypot⟩,
    ⟨.z32, _, Sinh.csinhfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Sinh.ccoshfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Tanh.F32.PE0.impl R.sin R.cos R.sinh R.cosh⟩,
    ⟨.z64, _, Sinh.csinhImpl R.sinh R.cosh R.sin R.cos R.exp R.sincos⟩,
    ⟨.z64, _, Sinh.ccoshImpl R.sinh R.cosh R.sin R.cos R.exp R.sincos⟩,
    ⟨.z32, _, Sin.csinfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Sin.ccosfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Tan.F32.PE0.impl R.sin R.cos R.sinh R.cosh⟩,
    ⟨.z64, _, Sin.csinImpl R.sinh R.cosh R.sin R.cos R.exp R.sincos⟩,
    ⟨.z64, _, Sin.ccosImpl R.sinh R.cosh R.sin R.cos R.exp R.sincos⟩,
    ⟨.z32, _, Rsqrt.F32.PE0.impl R.hypot⟩,
    ⟨.z64, _, Sqrt.F64.PE2.impl R.hypot⟩,
    ⟨.z32, _, Atanh.F32.PE0.impl R.log1p R.atan2⟩,
    ⟨.z32, _, Atan.F32.PE0.impl R.log1p R.atan2⟩,
    ⟨.z64, _, Atanh.F64.PE4.impl R.log1p R.atan2 R.log R.hypot⟩,
    ⟨.z64, _, Atan.F64.PE4.impl R.log1p R.atan2 R.log R.hypot⟩,
    ⟨.z64, _, Tanh.F64.PE4.fastImpl R.sin R.cos R.sinh R.cosh M⟩,
    ⟨.z64, _, Tan.F64.PE4.impl R.sin R.cos R.sinh R.cosh M⟩,
    ⟨.zn32, _, Rootn.F32.PE0.impl R.hypot R.atan2 R.log R.exp R.sin R.cos⟩,
    ⟨.zn64, _, Rootn.F64.PE4.impl R.hypot R.atan2 R.rootn R.sin R.cos R.rootn_le⟩,
    ⟨.z32, _, Tanpi.F32.PE0.impl R.sinpi R.cospi R.sinh R.cosh R.isSin R.isCos⟩,
    ⟨.z32, _, Asin.F32.PE0.casinfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asin.F32.PE0.cacosfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asin.F32.PE0.casinpifImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asin.F32.PE0.cacospifImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asinh.F32.PE0.casinhfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asinh.F32.PE0.cacoshfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Pi.csinpifImpl R.sinh R.cosh R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Pi.ccospifImpl R.sinh R.cosh R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Log.clogPE3 R.log R.log1p R.atan2⟩,
    ⟨.z64, _, Log2.clog2PE3 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z64, _, Log10.clog10PE3 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z64, _, Log1p.clog1pPE3 R.log R.log1p R.atan2⟩,
    ⟨.z64, _, Log2p1.clog2p1PE3 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z64, _, Log10p1.clog10p1PE3 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z32, _, Exp2.cexp2fImpl R.exp2 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Exp10.cexp10fImpl R.exp10 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Pi.csinpiImpl R.sinh R.cosh R.sinpi R.cospi R.exp R.isSin R.isCos⟩,
    ⟨.z64, _, Pi.ccospiImpl R.sinh R.cosh R.sinpi R.cospi R.exp R.isSin R.isCos⟩,
    ⟨.z64, _, Rsqrt.F64.PE3.impl R.hypot⟩,
    ⟨.z64, _, Exp2.cexp2Impl R.exp2 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Exp10.cexp10Impl R.exp10 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Atanpi.F32.PE0.impl R.log1p R.atan2⟩,
    ⟨.z64, _, Atanpi.F64.PE4.impl R.log1p R.atan2 R.log R.hypot⟩,
    ⟨.z64, _, Tanpi.F64.PE5.impl R.sinpi R.cospi R.sinh R.cosh R.isSin R.isCos⟩,
    ⟨.z64, _, Asin.F64.PE4.casinImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asin.F64.PE4.cacosImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asin.F64.PE4.casinpiImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asin.F64.PE4.cacospiImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asinh.F64.PE4.casinhImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asinh.F64.PE4.cacoshImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Expm1.F32.PN0.impl R.exp R.expm1 R.sin R.cos⟩,
    ⟨.z64, _, Expm1.F64.PN3.impl R.exp R.expm1 R.sin R.cos⟩,
    ⟨.z32, _, Exp2m1.F32.PN0.impl R.exp2 R.exp2m1 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Exp2m1.F64.PN4.impl R.exp2 R.exp2m1 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Exp10m1.F32.PN0.impl R.exp10 R.exp10m1 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Exp10m1.F64.PN4.impl R.exp10 R.exp10m1 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.zz32, _, Pow.F32.PN0K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos R.sincos⟩,
    ⟨.zz64, _, Pow.F64.PN5K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos R.sincos⟩,
    ⟨.zz32, _, Powr.F32.PN0K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos R.sincos⟩,
    ⟨.zz64, _, Powr.F64.PN5K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos R.sincos⟩,
    ⟨.zn32, _, Pown.F32.PN0K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos R.sincos⟩,
    ⟨.zn64, _, Pown.F64.PN5K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos R.sincos⟩,
    ⟨.zn32, _, Compoundn.F32.PN0K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos R.sincos⟩,
    ⟨.zn64, _, Compoundn.F64.PN5K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos R.sincos⟩,
    ⟨.z32, _, Tgamma.F32.PN0K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos R.sincos
      R.sinpi R.cospi R.isSin R.isCos R.sinh R.cosh R.tgamma⟩,
    ⟨.z64, _, Tgamma.F64.PN8K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos R.sincos
      R.sinpi R.cospi R.isSin R.isCos R.sinh R.cosh R.tgamma⟩
  ]

def alt32 {F : CFamily Fn2I} {spec : (Binary32 → Binary32 → Binary32 × Binary32) → ℤ → Prop}
    (h : ∀ f p, F.promise f p ↔ spec f.run p) (fn : Fn2I) (thm : String)
    (ok : ∀ m : Mode, m.Dir → spec (fn.runM m) 0) : AltEntry :=
  ⟨.z32, F, 0, spec, fun f => by
    show _ ↔ spec (f.runM .nearest) 0
    rw [Fn2I.runM_nearest]
    exact h f 0, fn, thm, none, false, fun m hm _ _ => ok m hm⟩

def alt64 {F : CFamily Fn2DI} {spec : (Binary64 → Binary64 → Binary64 × Binary64) → ℤ → Prop}
    {p : ℤ} (h : ∀ f, F.promise f p ↔ spec f.run p) (fn : Fn2DI) (thm : String)
    (ok : ∀ m : Mode, m.Dir → spec (fn.runM m) p) : AltEntry :=
  ⟨.z64, F, p, spec, fun f => by
    show _ ↔ spec (f.runM .nearest) p
    rw [Fn2DI.runM_nearest]
    exact h f, fn, thm, none, false, fun m hm _ _ => ok m hm⟩

/-- As `alt64`, for a program that leaves the arguments of `g` to that of round-to-nearest. -/
def alt64G {F : CFamily Fn2DI} {spec : (Binary64 → Binary64 → Binary64 × Binary64) → ℤ → Prop}
    {p : ℤ} (h : ∀ f, F.promise f p ↔ spec f.run p) (g : Guard) (fn : Fn2DI) (thm : String)
    (ok : ∀ m : Mode, m.Dir → ∀ rn, spec rn p →
      spec (fun x y => if g.holds x y then rn x y else fn.runM m x y) p) : AltEntry :=
  ⟨.z64, F, p, spec, fun f => by
    show _ ↔ spec (f.runM .nearest) p
    rw [Fn2DI.runM_nearest]
    exact h f, fn, thm, some g, false, fun m hm f hf => ok m hm (f.runM .nearest) (by
      rw [Fn2DI.runM_nearest]; exact (h f).1 hf)⟩

/-- As `alt64`, for a partial program, which leaves to that of round-to-nearest the arguments where
a part of its result is NaN. -/
def alt64T {F : CFamily Fn2DI} {spec : (Binary64 → Binary64 → Binary64 × Binary64) → ℤ → Prop}
    {p : ℤ} (h : ∀ f, F.promise f p ↔ spec f.run p) (fn : Fn2DI) (thm : String)
    (ok : ∀ m : Mode, m.Dir → ∀ rn, spec rn p → spec (orElse (fn.runM m) rn) p) : AltEntry :=
  ⟨.z64, F, p, spec, fun f => by
    show _ ↔ spec (f.runM .nearest) p
    rw [Fn2DI.runM_nearest]
    exact h f, fn, thm, none, true, fun m hm f hf => ok m hm (f.runM .nearest) (by
      rw [Fn2DI.runM_nearest]; exact (h f).1 hf)⟩

/-- The programs of the directed modes, for the real functions `M`. -/
def alts (M : RealsM) : List AltEntry := [
    alt64G (F := Tanh.ctanh) (spec := Tanh.Spec64) (p := 4) (fun _ => Iff.rfl)
      (Guard.huge true) (Tanh.F64.PE4.alt M) "Mathri.Complex.Tanh.F64.PE4.alt_sound"
      (fun _ hm _ h => Tanh.F64.PE4.alt_sound M hm h),
    alt64G (F := Tan.ctan) (spec := Tan.Spec64) (p := 4) (fun _ => Iff.rfl)
      (Guard.huge false) (Tan.F64.PE4.alt M) "Mathri.Complex.Tan.F64.PE4.alt_sound"
      (fun _ hm _ h => Tan.F64.PE4.alt_sound M hm h),
    alt32 (F := Sinh.csinhf) (spec := Sinh.CsinhSpec32) (fun _ _ => Iff.rfl) (Sinh.csinhfAlt M)
      "Mathri.Complex.Sinh.csinhfAlt_sound" (fun _ hm => Sinh.csinhfAlt_sound M hm),
    alt32 (F := Sinh.ccoshf) (spec := Sinh.CcoshSpec32) (fun _ _ => Iff.rfl) (Sinh.ccoshfAlt M)
      "Mathri.Complex.Sinh.ccoshfAlt_sound" (fun _ hm => Sinh.ccoshfAlt_sound M hm),
    alt32 (F := Sin.csinf) (spec := Sin.CsinSpec32) (fun _ _ => Iff.rfl) (Sin.csinfAlt M)
      "Mathri.Complex.Sin.csinfAlt_sound" (fun _ hm => Sin.csinfAlt_sound M hm),
    alt32 (F := Sin.ccosf) (spec := Sin.CcosSpec32) (fun _ _ => Iff.rfl) (Sin.ccosfAlt M)
      "Mathri.Complex.Sin.ccosfAlt_sound" (fun _ hm => Sin.ccosfAlt_sound M hm),
    alt32 (F := Sqrt.csqrtf) (spec := Sqrt.CsqrtSpec32) (fun _ _ => Iff.rfl) Sqrt.csqrtfAlt
      "Mathri.Complex.Sqrt.csqrtfAlt_sound" (fun _ hm => Sqrt.csqrtfAlt_sound hm),
    alt32 (F := Exp.cexpf) (spec := Exp.CexpSpec32) (fun _ _ => Iff.rfl) (Exp.cexpfAlt M)
      "Mathri.Complex.Exp.cexpfAlt_sound" (fun _ hm => Exp.cexpfAlt_sound M hm),
    alt64 (F := Sqrt.csqrt) (spec := Sqrt.CsqrtSpec64) (p := 2) (fun _ => Iff.rfl) Sqrt.csqrtAlt
      "Mathri.Complex.Sqrt.csqrtAlt_sound" (fun _ hm => Sqrt.csqrtAlt_sound hm),
    alt64G (F := Sinh.csinh) (spec := Sinh.CsinhSpec64) (p := 3) (fun _ => Iff.rfl)
      (Guard.expBand false) (Sinh.csinhAlt M) "Mathri.Complex.Sinh.csinhAlt_sound"
      (fun _ hm _ h => Sinh.csinhAlt_sound M hm h),
    alt64G (F := Sinh.ccosh) (spec := Sinh.CcoshSpec64) (p := 3) (fun _ => Iff.rfl)
      (Guard.expBand false) (Sinh.ccoshAlt M) "Mathri.Complex.Sinh.ccoshAlt_sound"
      (fun _ hm _ h => Sinh.ccoshAlt_sound M hm h),
    alt64G (F := Sin.csin) (spec := Sin.CsinSpec64) (p := 3) (fun _ => Iff.rfl)
      (Guard.expBand true) (Sin.csinAlt M) "Mathri.Complex.Sin.csinAlt_sound"
      (fun _ hm _ h => Sin.csinAlt_sound M hm h),
    alt64G (F := Sin.ccos) (spec := Sin.CcosSpec64) (p := 3) (fun _ => Iff.rfl)
      (Guard.expBand true) (Sin.ccosAlt M) "Mathri.Complex.Sin.ccosAlt_sound"
      (fun _ hm _ h => Sin.ccosAlt_sound M hm h),
    alt64G (F := Exp.cexp) (spec := Exp.CexpSpec64) (p := 3) (fun _ => Iff.rfl)
      (Guard.expBand false) (Exp.cexpAlt M) "Mathri.Complex.Exp.cexpAlt_sound"
      (fun _ hm _ h => Exp.cexpAlt_sound M hm h),
    alt64T (F := Asin.casin) (spec := Asin.CasinSpec64) (p := 4) (fun _ => Iff.rfl)
      Asin.F64.AnyMode.sinAlt "Mathri.Complex.Asin.F64.AnyMode.sin_ok"
      (fun _ hm _ h => Asin.F64.AnyMode.sin_ok h hm),
    alt64T (F := Asin.cacos) (spec := Asin.CacosSpec64) (p := 4) (fun _ => Iff.rfl)
      Asin.F64.AnyMode.cosAlt "Mathri.Complex.Asin.F64.AnyMode.cos_ok"
      (fun _ hm _ h => Asin.F64.AnyMode.cos_ok h hm),
    alt64T (F := Asinh.casinh) (spec := Asinh.CasinhSpec64) (p := 4) (fun _ => Iff.rfl)
      Asin.F64.AnyMode.sinhAlt "Mathri.Complex.Asinh.F64.AnyMode.sinh_ok"
      (fun _ hm _ h => Asinh.F64.AnyMode.sinh_ok h hm),
    alt64T (F := Asinh.cacosh) (spec := Asinh.CacoshSpec64) (p := 4) (fun _ => Iff.rfl)
      Asin.F64.AnyMode.coshAlt "Mathri.Complex.Asinh.F64.AnyMode.cosh_ok"
      (fun _ hm _ h => Asinh.F64.AnyMode.cosh_ok h hm),
    alt64T (F := Atanh.catanh) (spec := Atanh.Spec64) (p := 4) (fun _ => Iff.rfl)
      Atanh.F64.AnyMode.atanhAlt "Mathri.Complex.Atanh.F64.AnyMode.atanh_ok"
      (fun _ hm _ h => Atanh.F64.AnyMode.atanh_ok h hm),
    alt64T (F := Atan.catan) (spec := Atan.Spec64) (p := 4) (fun _ => Iff.rfl)
      Atanh.F64.AnyMode.atanAlt "Mathri.Complex.Atan.F64.AnyMode.atan_ok"
      (fun _ hm _ h => Atan.F64.AnyMode.atan_ok h hm)
  ]

end Mathri.Complex
