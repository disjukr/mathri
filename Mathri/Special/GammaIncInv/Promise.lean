/-
The `gamma_p_invf` and `gamma_q_invf` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.GammaIncInv.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.GammaIncInv

open FloatLib.Floats

/-- The promise of `mathri_gamma_p_invf_<acc>` and `mathri_gamma_q_invf_<acc>`. -/
def promise32 (c : Bool) (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => Spec32 c f.run n

theorem promise32_weaken {c : Bool} {f : IR.Fn2} :
    ∀ {a b : Acc}, promise32 c f a → a.le b → promise32 c f b
  | .p _, .p _, h, hmn => ⟨fun a q ha hq h1 => by
      obtain ⟨x, x0, hu, hf, he⟩ := h.1 a q ha hq h1
      exact ⟨x, x0, hu, hf, he.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
        (le_trans (by positivity) (F32.ulp_ge _)))⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def gamma_p_invf : Family IR.Fn2 where
  name := "gamma_p_invf"
  progs := .f32x2
  promise := promise32 false
  weaken := promise32_weaken
  doc := "for finite positive binary32 a and 0 < p < 1, mathri_gamma_p_invf_pN(a, p) is within 2^N ulp of the x > 0 with
   P(a, x) = p, P the regularized lower incomplete gamma function (mathri_gamma_pf). It is +0 for p = 0 and +inf for
   p = 1; an a that is not finite and positive, a p outside [0, 1] and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def gamma_q_invf : Family IR.Fn2 where
  name := "gamma_q_invf"
  progs := .f32x2
  promise := promise32 true
  weaken := promise32_weaken
  doc := "for finite positive binary32 a and 0 < q < 1, mathri_gamma_q_invf_pN(a, q) is within 2^N ulp of the x > 0 with
   Q(a, x) = q, Q the regularized upper incomplete gamma function (mathri_gamma_qf). It is +inf for q = 0 and +0 for
   q = 1; an a that is not finite and positive, a q outside [0, 1] and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofP32 (c : Certified32 false) : Impl gamma_p_invf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofQ32 (c : Certified32 true) : Impl gamma_q_invf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.GammaIncInv
