/-
The promise and the family of the binary64 `ellint_1` (`Mathri.Promise`), as those of the binary32 one
(`Mathri.Special.Ellint1.Spec`).
-/
module

public import Mathri.Promise
public import Mathri.F64.Result
public import Mathri.F64.Special
public import Mathri.Special.Real.EllInc

@[expose] public section

namespace Mathri.Special.Ellint1

open FloatLib.Floats

/-- `ellint_1` where it is not a finite integral, and at a zero `φ` (binary64). -/
def Ends64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ k x : Binary64, F64.Fin64 k → |F64.val k| = 1 → F64.Fin64 x → Real.pi / 2 ≤ |F64.val x| →
    f k x = F64.infOf64 (F64.val x)) ∧
  (∀ k x : Binary64, F64.Fin64 k → |F64.val k| ≤ 1 → (x = F64.inf64 ∨ x = F64.ninf64 ∨ F64.Fin64 x ∧ F64.val x = 0) → f k x = x) ∧
  (∀ k x : Binary64, ¬(F64.Fin64 k ∧ |F64.val k| ≤ 1) ∨ ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f k x) = true)

/-- Within `2^p` binary64 ulp of `F(k, φ)` for finite `|k| < 1` and `φ`, and for `|k| = 1` and `|φ| < π/2` (or `±∞` where a
value within `2^p` ulp of it lies beyond the largest finite binary64: `Mathri.F64.Close64`), and the ends. -/
def Spec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ k x : Binary64, F64.Fin64 k → F64.Fin64 x → |F64.val k| < 1 ∨ |F64.val k| = 1 ∧ |F64.val x| < Real.pi / 2 →
    F64.Close64 (f k x) (Mathri.Real.incF (F64.val k ^ 2) (F64.val x)) p) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

/-- The promise of `mathri_ellint_1_<acc>`. -/
def ellint1Promise (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem ellint1Promise_weaken {f : IR.Fn2D} : ∀ {a b : Acc}, ellint1Promise f a → a.le b → ellint1Promise f b
  | .p _, .p _, h, hmn => ⟨fun k x hk hx hd => (h.1 k x hk hx hd).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def ellint1 : Family IR.Fn2D where
  name := "ellint_1"
  progs := .f64x2
  promise := ellint1Promise
  weaken := ellint1Promise_weaken
  doc := "for binary64 k with |k| <= 1 and finite binary64 phi, mathri_ellint_1_pN(k, phi) is within 2^N ulp of
   the integral of 1/sqrt(1 - k^2 sin(t)^2) from 0 to phi, or +-inf where it is that near to the overflow
   threshold; |k| = 1 with |phi| > pi/2 gives +-inf with the sign of phi, phi = +-0 and +-inf give phi,
   |k| > 1 and NaN give NaN."
  noCR := some "no correctly rounded program has been written"

def ofEllint1 (c : Certified64) : Impl ellint1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Ellint1
