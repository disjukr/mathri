/-
The `logaddexp` family: `log(e^x + e^y)` in binary64.

The result is 0 on a curve, and no search has said how near to it binary64 inputs come. So the promise has a
second term: within `2^N` ulp and `2^-183·|max(x, y)|`. The second term is below an ulp unless the result is below
`2^-130·|max(x, y)|`.

The infinite inputs follow the definition with `e^(+∞) = ∞`, `e^(-∞) = 0`, `log 0 = -∞`, as in the binary32
function: an input `+∞` gives `+∞`, an input `-∞` gives the other input as it is, and a NaN gives NaN, against an
infinity too.
-/
module

public import Mathri.Special.Logaddexp.Spec
public import Mathri.F64.Special
public import Mathri.F64.EFT
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Logaddexp

open FloatLib.Floats Mathri.F64

/-- The special inputs of `logaddexp`. -/
def LogaddexpEnds64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ y : Binary64, ExecFloat.Binary.isNaN y = false → f inf64 y = inf64 ∧ f y inf64 = inf64) ∧
  (∀ y : Binary64, ExecFloat.Binary.isNaN y = false → f ninf64 y = y ∧ f y ninf64 = y)

/-- Within `2^p` binary64 ulp and `2^-183·|max(x, y)|` of `log(e^x + e^y)` on every pair of finite inputs; and the
special inputs. -/
def LogaddexpSpec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, Fin64 x → Fin64 y →
    Fin64 (f x y) ∧
      |val (f x y) - value (val x) (val y)| ≤
        2 ^ p * ulp (value (val x) (val y)) + |max (val x) (val y)| / 2 ^ 183) ∧
  LogaddexpEnds64 f

/-- Correct rounding on every pair of finite inputs; and the special inputs. -/
def LogaddexpSpec64CR (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, Fin64 x → Fin64 y →
    Fin64 (f x y) ∧
      val (f x y) = Formats.BinaryInterchange.Model.roundAt fmt (value (val x) (val y))) ∧
  LogaddexpEnds64 f

/-- A binary64 MathriIR function together with its `LogaddexpSpec64`. -/
structure CertifiedLogaddexp where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : LogaddexpSpec64 fn.run p

/-- The promise of `mathri_logaddexp_<acc>`. -/
def logaddexpPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => LogaddexpSpec64CR f.run
  | .p n => LogaddexpSpec64 f.run n

theorem logaddexpPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, logaddexpPromise f a → a.le b → logaddexpPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hx hy => by
      obtain ⟨a, b⟩ := F64.close_of_rn (h.1 x y hx hy) hn
      exact ⟨a, b.trans (le_add_of_nonneg_right (by positivity))⟩, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hx hy => by
      obtain ⟨a, b⟩ := h.1 x y hx hy
      refine ⟨a, b.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ ?_) _)⟩
      · exact zpow_le_zpow_right₀ (by norm_num) hmn
      · exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _), h.2⟩
  | .p _, .cr, _, h => h.elim

def logaddexp : Family IR.Fn2D where
  name := "logaddexp"
  progs := .f64x2
  promise := logaddexpPromise
  weaken := logaddexpPromise_weaken
  noCR := some "no search has decided the hard cases of its 2^128 pairs of inputs"
  doc := "for every pair of finite binary64 x, y, mathri_logaddexp_pN(x, y) is finite and within
   2^N ulp + 2^-183 |max(x, y)| of log(e^x + e^y). The second term matters only where the result
   cancels to below 2^-130 |max(x, y)|; whether any pair does is not known. A NaN gives NaN; otherwise an input
   +inf gives +inf, and an input -inf gives the other input."

def ofLogaddexp (c : CertifiedLogaddexp) : Impl logaddexp :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Logaddexp
