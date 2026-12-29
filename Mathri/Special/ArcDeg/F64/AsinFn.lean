/-
The cores of the binary64 `asind` and `acosd`, as Lean models and MathriIR programs, with FMA or without (`b`):
the reduction of `asinpi_p0` (`Mathri.Atanpi.asinpiArcW`, `acospiArcW`) around a kernel in degrees, `akD`. For
`C + (m + ml)·S(w)`, `S(w) = arcsin(√w)/(π·√w)`, the kernel gives 180 times that:

    h = 180·C,  p = mh·K, exact: mh the 26 leading bits of m, K of 27 bits
    s = h + p
    s + (((h - s) + p) + ((m - mh) + ml)·K + m·g(w)),  g(w) near 180·S(w) - K

`K` is in the middle of the range of `180·S`, so that `|g| ≤ 1.36` and its roundings stay small.
-/
module

public import Mathri.Atanpi.F64.P0.NoFma.ArcFn
public import Mathri.Special.ArcDeg.F64.AsinPoly
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Special.ArcDeg.F64

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats

/-- `180`. -/
def wD180 : Nat := 0x4066800000000000

/-- `g(w)`. -/
def geD (b : Bool) (w : Binary64) : Binary64 :=
  ma b (w * w) (AsinPoly.pR b w) (ma b w (d64 AsinPoly.wD1) (d64 AsinPoly.wD0))

/-- The kernel. -/
def akD (b : Bool) : ArcKer := fun w m ml C =>
  let h := C * d64 wD180
  let mh := hi26 m
  let p := mh * d64 AsinPoly.wK
  let s := h + p
  s + ma b m (geD b w) (ma b ((m - mh) + ml) (d64 AsinPoly.wK) ((h - s) + p))

/-- The correction of the square root. -/
def rkMlD (b : Bool) : Binary64 → Binary64 := if b then rkMl else rkMlN

section
variable {Γ : List Ty}

/-- The kernel, on `[C, ml, m, w, …]`. -/
def akDIR (b : Bool) (pname : String) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [g, C, ml, m, w]
  .let_ "g" (.note (.rem "180*C + (m + ml)*K + m*g(w): p = mh*K is exact, mh the leading 26 bits of m, K of 27.")
      (.call (ps := [.f64]) pname .hot (AsinPoly.peB b) (.tcons (v# 3) .tnil)))
  -- [h, g, C, ml, m, w]
  (.let_ "h" (.mul64 (v# 1) (.f64 wD180))
  -- [mh, h, g, C, ml, m, w]
  (.let_ "mh" (.ofBits64 (.and (.bits64 (v# 4)) (.word 0xfffffffff8000000#64)))
  -- [p, mh, h, g, C, ml, m, w]
  (.let_ "p" (.mul64 (v# 0) (.f64 AsinPoly.wK))
  -- [s, p, mh, h, g, C, ml, m, w]
  (.let_ "s" (.add64 (v# 2) (v# 0))
  (.add64 (v# 0) (maIR b (v# 7) (v# 4)
    (maIR b (.add64 (.sub64 (v# 7) (v# 2)) (v# 6)) (.f64 AsinPoly.wK)
      (.add64 (.sub64 (v# 3) (v# 0)) (v# 1)))))))))

/-- The reduction's square root, with its correction. -/
def sqIR (b : Bool) (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: Γ) .f64 :=
  match b with
  | true => rkSqrtIR body
  | false => rkSqrtNIR body

/-- `asind` on `[a, …]`. -/
def asinDIR (b : Bool) (pname : String) : Exp (.f64 :: Γ) .f64 := sqIR b (asinpiSelIR (akDIR b pname))

/-- `acosd` on `[a, x, …]`. -/
def acosDIR (b : Bool) (pname : String) : Exp (.f64 :: .f64 :: Γ) .f64 := sqIR b (acospiSelIR (akDIR b pname))

private theorem maD_eval (b : Bool) (x y z : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (maIR b x y z).evalP pool ρ = ma b (x.evalP pool ρ) (y.evalP pool ρ) (z.evalP pool ρ) := by
  cases b <;> rfl

private theorem akDIR_eval (b : Bool) (n : String) (pool : Nat → Binary32) (w m ml C : Binary64) (ρ : Env Γ) :
    (akDIR b n).evalP pool (.cons C (.cons ml (.cons m (.cons w ρ)))) = akD b w m ml C := by
  unfold akDIR akD hi26 geD
  simp only [Exp.evalP, maD_eval, Env.get, Env.pushT, List.reverseAux, AsinPoly.peB_eval]

theorem asinDIR_eval (b : Bool) (n : String) (pool : Nat → Binary32) (a : Binary64) (ρ : Env Γ) :
    (asinDIR b n).evalP pool (.cons a ρ) = asinpiArcW (rkMlD b) (akD b) a := by
  cases b
  · exact (rkSqrtNIR_eval _ _ _ _).trans (asinpiSelIR_eval (akDIR_eval false n pool) _ _ _ _ _)
  · have e : ∀ (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64), (rkSqrtIR body).evalP pool (.cons a ρ) =
      body.evalP pool (.cons (rkMl a) (.cons (rkM a) (.cons (rkQ a) (.cons (d64 wOne64 - a) (.cons a ρ))))) :=
      fun _ => rfl
    exact (e _).trans (asinpiSelIR_eval (akDIR_eval true n pool) _ _ _ _ _)

theorem acosDIR_eval (b : Bool) (n : String) (pool : Nat → Binary32) (a x : Binary64) (ρ : Env Γ) :
    (acosDIR b n).evalP pool (.cons a (.cons x ρ)) = acospiArcW (rkMlD b) (akD b) a x := by
  cases b
  · exact (rkSqrtNIR_eval _ _ _ _).trans (acospiSelIR_eval (akDIR_eval false n pool) _ _ _ _ _ _)
  · have e : ∀ (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64),
      (rkSqrtIR body).evalP pool (.cons a (.cons x ρ)) = body.evalP pool
        (.cons (rkMl a) (.cons (rkM a) (.cons (rkQ a) (.cons (d64 wOne64 - a) (.cons a (.cons x ρ)))))) :=
      fun _ => rfl
    exact (e _).trans (acospiSelIR_eval (akDIR_eval true n pool) _ _ _ _ _ _)

end

end Mathri.Special.ArcDeg.F64
