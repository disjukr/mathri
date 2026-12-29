/-
The promise and the family of the binary64 `comp_ellint_3` (`Mathri.Promise`), as those of the binary32 one
(`Mathri.Special.CompEllint3.Spec`).
-/
module

public import Mathri.Promise
public import Mathri.F64.Result
public import Mathri.F64.Special
public import Mathri.Special.Real.EllP

@[expose] public section

namespace Mathri.Special.CompEllint3

open FloatLib.Floats

/-- `comp_ellint_3` where it is not a finite integral (binary64). -/
def Ends64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ k n : Binary64, F64.Fin64 k → |F64.val k| ≤ 1 → F64.Fin64 n → F64.val n = 1 → f k n = F64.inf64) ∧
  (∀ k n : Binary64, F64.Fin64 k → |F64.val k| = 1 → F64.Fin64 n → F64.val n < 1 → f k n = F64.inf64) ∧
  (∀ k n : Binary64, F64.Fin64 k → |F64.val k| = 1 → F64.Fin64 n → 1 < F64.val n → f k n = F64.ninf64) ∧
  (∀ k : Binary64, F64.Fin64 k → |F64.val k| < 1 → f k F64.ninf64 = ExecFloat.Binary.ofNatBits 0) ∧
  (∀ k : Binary64, F64.Fin64 k → |F64.val k| < 1 → f k F64.inf64 = ExecFloat.Binary.ofNatBits 0x8000000000000000) ∧
  (∀ k n : Binary64, F64.Fin64 k → |F64.val k| = 1 → ¬F64.Fin64 n → ExecFloat.Binary.isNaN (f k n) = true) ∧
  (∀ k n : Binary64, ¬(F64.Fin64 k ∧ |F64.val k| ≤ 1) ∨ ExecFloat.Binary.isNaN n = true → ExecFloat.Binary.isNaN (f k n) = true)

/-- Within `2^p` binary64 ulp of `Π(n, k)` for finite `|k| < 1` and `n ≠ 1`, and the ends. -/
def Spec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ k n : Binary64, F64.Fin64 k → F64.Fin64 n → |F64.val k| < 1 → F64.val n ≠ 1 →
    F64.Close64 (f k n) (Mathri.Real.incP (F64.val n) (F64.val k ^ 2) (Real.pi / 2)) p) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

/-- The promise of `mathri_comp_ellint_3_<acc>`. -/
def compEllint3Promise (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem compEllint3Promise_weaken {f : IR.Fn2D} : ∀ {a b : Acc}, compEllint3Promise f a → a.le b → compEllint3Promise f b
  | .p _, .p _, h, hmn => ⟨fun k n hk hn h1 hd => (h.1 k n hk hn h1 hd).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def compEllint3 : Family IR.Fn2D where
  name := "comp_ellint_3"
  progs := .f64x2
  promise := compEllint3Promise
  weaken := compEllint3Promise_weaken
  doc := "for binary64 k with |k| < 1 and finite binary64 n other than 1, mathri_comp_ellint_3_pN(k, n) is within 2^N ulp of
   the integral of 1/((1 - n sin(t)^2) sqrt(1 - k^2 sin(t)^2)) from 0 to pi/2, for n > 1 its principal value;
   n = 1 gives +inf, |k| = 1 gives +inf for n < 1 and -inf for n > 1, n = -inf gives +0 and n = +inf gives -0
   for |k| < 1 and NaN for |k| = 1, |k| > 1 and NaN give NaN."
  noCR := some "no correctly rounded program has been written"

def ofCompEllint3 (c : Certified64) : Impl compEllint3 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.CompEllint3
