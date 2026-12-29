/-
The `powm1f` and `powm1` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Powm1.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Powm1

open Mathri.Pow FloatLib.Floats

/-- The promise of `mathri_powm1f_<acc>`. -/
def powm1fPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => Powm1Spec32 f.run n

/-- The promise of `mathri_powm1_<acc>`. -/
def powm1Promise (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => Powm1Spec64 f.run n

private theorem close32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Close32 z r m) (hmn : m ≤ n) : Close32 z r n := by
  have u0 : 0 ≤ F32.ulp r := (mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge r)
  have k := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn) u0
  rcases h with ⟨f, h⟩ | ⟨e, h⟩
  · exact .inl ⟨f, h.trans k⟩
  · exact .inr ⟨e, h.trans_le (by linarith only [k])⟩

theorem powm1fPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, powm1fPromise f a → a.le b → powm1fPromise f b
  | .p _, .p _, h, hmn => ⟨fun x y hd => close32_mono (h.1 x y hd) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

theorem powm1Promise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, powm1Promise f a → a.le b → powm1Promise f b
  | .p _, .p _, h, hmn => ⟨fun x y hd => (h.1 x y hd).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def powm1f : Family IR.Fn2 where
  name := "powm1f"
  progs := .f32x2
  promise := powm1fPromise
  weaken := powm1fPromise_weaken
  noCR := some "no search has decided the hard cases of its 2^64 pairs of inputs"
  doc := "for finite binary32 y and finite x > 0, or finite x < 0 with y an integer,
   mathri_powm1f_pN(x, y) is within 2^N ulp of x^y - 1, or an infinity of its sign where a value
   within 2^N ulp of it exceeds the largest finite one. Any other input gives C's pow(x, y) - 1."

def powm1 : Family IR.Fn2D where
  name := "powm1"
  progs := .f64x2
  promise := powm1Promise
  weaken := powm1Promise_weaken
  noCR := some "no search has decided the hard cases of its 2^128 pairs of inputs"
  doc := "for finite binary64 y and finite x > 0, or finite x < 0 with y an integer,
   mathri_powm1_pN(x, y) is within 2^N ulp of x^y - 1, or an infinity of its sign where a value
   within 2^N ulp of it exceeds the largest finite one. Any other input gives C's pow(x, y) - 1."

def ofPowm1f (c : CertifiedPowm1f) : Impl powm1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofPowm1 (c : CertifiedPowm1) : Impl powm1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Powm1
