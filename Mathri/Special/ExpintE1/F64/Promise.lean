/-
The `expint_e1` family in binary64 (`Mathri.Promise`).
-/
module

public import Mathri.Special.ExpintE1.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.ExpintE1.F64

/-- The promise of `mathri_expint_e1_<acc>`. -/
def expintE1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

private theorem ulp_nn (v : ℝ) : 0 ≤ Mathri.F64.ulp v := by
  obtain ⟨c, -, hc, -⟩ := Mathri.F64.ulp_spec v
  exact hc ▸ (zpow_pos (by norm_num) c).le

theorem expintE1Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, expintE1Promise f a → a.le b → expintE1Promise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => ⟨(h.1 x hx h0).1, (h.1 x hx h0).2.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (ulp_nn _))⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def expintE1 : Family IR.Fn1D where
  name := "expint_e1"
  progs := .f64
  promise := expintE1Promise
  weaken := expintE1Promise_weaken
  doc := "for every finite binary64 x > 0, mathri_expint_e1_pN(x) is within 2^N ulp of expint_e1(x) = E1(x) =
   integral of exp(-t)/t from x to inf; +-0 give +inf, +inf gives +0, x < 0 and NaN give NaN."
  noCR := some "no search of the hard cases of expint_e1 was made"

def of64 (c : Certified64) : Impl expintE1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.ExpintE1.F64
