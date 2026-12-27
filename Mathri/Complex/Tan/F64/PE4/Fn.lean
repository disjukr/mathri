/-
`mathri_ctan_pe4`: `mathri_ctanh_pe4` with the parts of the argument and of the result exchanged
(`Mathri.Complex.Tan.tan_swap`).
-/
module

public import Mathri.Complex.Tan.Promise
public import Mathri.Complex.Tanh.F64.PE4.Fast

@[expose] public section

namespace Mathri.Complex.Tan.F64.PE4

open Mathri.IR FloatLib.Floats

/-- `ctanh` on `(y, x)`, its parts exchanged. -/
def body (f : Fn2DI) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "tan(x + iy) is tanh(y + ix) with the parts exchanged.") <|
  .unpack (names := ["re", "im"])
    (.call (ps := [.f64, .f64]) f.name .dontCare f.body (.tcons (v# 0) (.tcons (v# 1) .tnil))
      (params := ["x", "y"]))
    (pairE (v# 0) (v# 1))

variable (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (sh : Sinh.CertifiedSinhCR)
  (ch : Sinh.CertifiedCoshCR) (R : RealsM)

/-- The program of round-to-nearest. -/
def fn : Fn2DI := ⟨"mathri_ctan_pe4", body (Tanh.F64.PE4.fastFn s c sh ch R)⟩

/-- The program of the directed modes, `|x| < 2^1022` or `x` not finite. -/
def alt : Fn2DI := ⟨"mathri_ctan_pe4_any", body (Tanh.F64.PE4.alt R)⟩

private theorem run_swap (f : Fn2DI) (n : String) :
    (⟨n, body f⟩ : Fn2DI).run = fun x y => (f.run y x).swap := rfl

private theorem runM_swap (f : Fn2DI) (n : String) (m : Mode) (x y : Binary64) :
    (⟨n, body f⟩ : Fn2DI).runM m x y = (f.runM m y x).swap := rfl

/-- **`mathri_ctan_pe4`**: each part within 16 ulp, and the special values. -/
theorem fn_spec : Spec64 (fn s c sh ch R).run 4 := by
  rw [fn, run_swap]; exact .of_tanh (Tanh.F64.PE4.fast_spec s c sh ch R)

/-- `mathri_ctan_pe4`. -/
def impl : CImpl ctan :=
  ⟨fn s c sh ch R, 4, "Mathri.Complex.Tan.F64.PE4.fn_spec", fn_spec s c sh ch R⟩

open Classical in
/-- **The program of the directed modes**, and `g`, a program keeping the promise, where
`2^1022 ≤ |x| < ∞`. -/
theorem alt_sound {m : Mode} (hm : m.Dir) {g : Binary64 → Binary64 → Binary64 × Binary64}
    (hg : Spec64 g 4) : Spec64 (fun x y => if (Guard.huge false).holds x y then g x y
      else (alt R).runM m x y) 4 := by
  have h := Spec64.of_tanh (Tanh.F64.PE4.alt_sound R hm (Spec64.to_tanh hg))
  refine (congrArg (Spec64 · 4) ?_).mp h
  funext x y
  by_cases hb : (Guard.huge false).holds x y
  · rw [ite_eq_left (show (Guard.huge true).holds y x from hb), ite_eq_left hb, Prod.swap_swap]
  · rw [ite_eq_right (show ¬ (Guard.huge true).holds y x from hb), ite_eq_right hb, alt, runM_swap]

end Mathri.Complex.Tan.F64.PE4
