/-
The `cathetusf` and `cathetus` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Cathetus.Spec
public import Mathri.Hypot.Promise

@[expose] public section

namespace Mathri.Special.Cathetus

/-- The promise of `mathri_cathetusf_<acc>`. -/
def cathetusfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => Spec32CR f.run
  | .p n => (∀ x y, F32.Fin32 x → F32.Fin32 y → |F32.val y| ≤ |F32.val x| →
      F32.Fin32 (f.run x y) ∧ |F32.val (f.run x y) - cath (F32.val x) (F32.val y)| ≤
        2 ^ n * F32.ulp (cath (F32.val x) (F32.val y))) ∧ Ends32 f.run

theorem cathetusfPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, cathetusfPromise f a → a.le b → cathetusfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => by
      refine ⟨fun x y hx hy hxy => ?_, h.2⟩
      exact F32.close_of_rn (h.1 x y hx hy hxy) hn
  | .p _, .p _, h, hmn =>
      ⟨fun x y hx hy hxy => F32.close_mono (h.1 x y hx hy hxy) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def cathetusf : Family IR.Fn2 where
  name := "cathetusf"
  progs := .f32x2
  promise := cathetusfPromise
  weaken := cathetusfPromise_weaken
  doc := "for finite binary32 x, y with |y| <= |x|, mathri_cathetusf_pN(x, y) is within 2^N ulp of
   sqrt(x^2 - y^2), and mathri_cathetusf_cr(x, y) is it correctly rounded to nearest-even; |x| = |y| gives +0;
   |y| > |x|, a NaN or an infinite y gives NaN; x = +-inf with a finite y gives +inf."

def ofCathetusfCR (c : CertifiedCR32) : Impl cathetusf := ⟨c.fn, .cr, c.theorem_, none, c.sound, none⟩

/-- The interval version of `cathetusf`. -/
def cathetusfIn : InFamily IR.Fn2I where
  name := "cathetusf"
  progs := .f32x2
  promise f := Spec32In f.run
  doc := "for finite binary32 x, y with |y| <= |x|, mathri_cathetusf_in(x, y) is [lo, hi] with
   lo <= sqrt(x^2 - y^2) <= hi and no finite binary32 strictly between lo and hi (lo == hi exactly
   when sqrt(x^2 - y^2) is a binary32); |x| = |y| gives [+0, +0]; |y| > |x|, a NaN or an infinite y
   gives [NaN, NaN]; x = +-inf with a finite y gives [+inf, +inf]."

/-- The interval program, without FMA: it serves every target. -/
def ofCathetusfIn (c : CertifiedIn32) : InImpl cathetusfIn :=
  ⟨c.fn, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_cathetus_<acc>`. -/
def cathetusPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem cathetusPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, cathetusPromise f a → a.le b → cathetusPromise f b
  | .p _, .p _, h, hmn =>
      ⟨fun x y hx hy hxy => ⟨(h.1 x y hx hy hxy).1,
        (F64.close_mono (h.1 x y hx hy hxy) hmn).2⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def cathetus : Family IR.Fn2D where
  name := "cathetus"
  progs := .f64x2
  promise := cathetusPromise
  weaken := cathetusPromise_weaken
  doc := "for finite binary64 x, y with |y| <= |x|, mathri_cathetus_pN(x, y) is within 2^N ulp of
   sqrt(x^2 - y^2); |x| = |y| gives +0; |y| > |x|, a NaN or an infinite y gives NaN; x = +-inf with a
   finite y gives +inf."
  noCR := some "no correctly rounded program has been written"

def ofCathetus (c : Certified64) : Impl cathetus := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Cathetus
