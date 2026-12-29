/-
The `ellint_3f` and `ellint_3` families (`Mathri.Promise`), of the accuracies `_pNk`.
-/
module

public import Mathri.Special.Ellint3.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Ellint3

open FloatLib.Floats

/-- The promise of `mathri_ellint_3f_<acc>k`. -/
def ellint3fPromise (f : IR.Fn3) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem sens_nonneg (k ν φ : ℝ) : 0 ≤ sens k ν φ := by unfold sens sensφ; positivity

theorem ellint3fPromise_weaken {f : IR.Fn3} :
    ∀ {a b : Acc}, ellint3fPromise f a → a.le b → ellint3fPromise f b
  | .p _, .p _, h, hmn => ⟨fun k n x hk hn hx hd hw => (h.1 k n x hk hn hx hd hw).mono (sens_nonneg _ _ _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def ellint3f : Family IR.Fn3 where
  name := "ellint_3f"
  progs := .f32x3
  promise := ellint3fPromise
  weaken := ellint3fPromise_weaken
  doc := "for binary32 k with |k| <= 1 and finite binary32 nu and phi, mathri_ellint_3f_pNk(k, nu, phi) is within 2^N (1 + K) ulp of
   the integral of 1/((1 - nu sin(t)^2) sqrt(1 - k^2 sin(t)^2)) from 0 to phi, a principal value past the poles
   nu sin(t)^2 = 1, with K the condition number |k dP/dk| + |nu dP/dnu| + |phi dP/dphi| over |P|, P the integral;
   where it diverges (|k| = 1 or nu = 1 with |phi| >= pi/2, or phi infinite) the result is infinite, with the
   sign of phi for nu <= 1 and the other for nu > 1 (NaN for phi infinite, nu > 1, k = 0); phi = +-0 gives phi, nu
   infinite a zero, or NaN where the integral diverges for every nu; |k| > 1 and NaN give NaN."
  noCR := some "no bound is known of how near the arguments come to a zero or to a pole"

def ofEllint3f (c : Certified32) : Impl ellint3f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_ellint_3_<acc>k`. -/
def ellint3Promise (f : IR.Fn3D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem ellint3Promise_weaken {f : IR.Fn3D} :
    ∀ {a b : Acc}, ellint3Promise f a → a.le b → ellint3Promise f b
  | .p _, .p _, h, hmn => ⟨fun k n x hk hn hx hd hw => (h.1 k n x hk hn hx hd hw).mono (sens_nonneg _ _ _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def ellint3 : Family IR.Fn3D where
  name := "ellint_3"
  progs := .f64x3
  promise := ellint3Promise
  weaken := ellint3Promise_weaken
  doc := "for binary64 k with |k| <= 1 and finite binary64 nu and phi, mathri_ellint_3_pNk(k, nu, phi) is within 2^N (1 + K) ulp of
   the integral of 1/((1 - nu sin(t)^2) sqrt(1 - k^2 sin(t)^2)) from 0 to phi, a principal value past the poles
   nu sin(t)^2 = 1, with K the condition number |k dP/dk| + |nu dP/dnu| + |phi dP/dphi| over |P|, P the integral;
   where it diverges (|k| = 1 or nu = 1 with |phi| >= pi/2, or phi infinite) the result is infinite, with the
   sign of phi for nu <= 1 and the other for nu > 1 (NaN for phi infinite, nu > 1, k = 0); phi = +-0 gives phi, nu
   infinite a zero, or NaN where the integral diverges for every nu; |k| > 1 and NaN give NaN."
  noCR := some "no bound is known of how near the arguments come to a zero or to a pole"

def ofEllint3 (c : Certified64) : Impl ellint3 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Ellint3
