/-
The `hypot3f` and `hypot3` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Hypot3.Spec
public import Mathri.Hypot.Promise

@[expose] public section

namespace Mathri.Special.Hypot3

/-- The promise of `mathri_hypot3f_<acc>`. -/
def hypot3fPromise (f : IR.Fn3) : Acc → Prop
  | .cr => Spec32CR f.run
  | .p n => (∀ x y z, F32.Fin32 x → F32.Fin32 y → F32.Fin32 z →
      norm3 (F32.val x) (F32.val y) (F32.val z) < Mathri.Hypot.ovf32 →
      F32.Fin32 (f.run x y z) ∧
        |F32.val (f.run x y z) - norm3 (F32.val x) (F32.val y) (F32.val z)| ≤
          2 ^ n * F32.ulp (norm3 (F32.val x) (F32.val y) (F32.val z))) ∧
      (∀ x y z, F32.Fin32 x → F32.Fin32 y → F32.Fin32 z →
        Mathri.Hypot.ovf32 ≤ norm3 (F32.val x) (F32.val y) (F32.val z) → f.run x y z = F32.inf32) ∧
      Ends32 f.run

theorem hypot3fPromise_weaken {f : IR.Fn3} :
    ∀ {a b : Acc}, hypot3fPromise f a → a.le b → hypot3fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn =>
      ⟨fun x y z hx hy hz hl =>
        F32.close_of_rn (h.1 x y z hx hy hz hl) hn, h.2.1, h.2.2⟩
  | .p _, .p _, h, hmn =>
      ⟨fun x y z hx hy hz hl => F32.close_mono (h.1 x y z hx hy hz hl) hmn, h.2.1, h.2.2⟩
  | .p _, .cr, _, h => h.elim

def hypot3f : Family IR.Fn3 where
  name := "hypot3f"
  progs := .f32x3
  promise := hypot3fPromise
  weaken := hypot3fPromise_weaken
  doc := "for finite binary32 x, y, z, mathri_hypot3f_pN(x, y, z) is within 2^N ulp of
   sqrt(x^2 + y^2 + z^2), and mathri_hypot3f_cr(x, y, z) is it correctly rounded to nearest-even, +inf past
   the overflow threshold; an infinity gives +inf even with a NaN, otherwise a NaN gives NaN; three zeros
   give +0."

def ofHypot3fCR (c : CertifiedCR32) : Impl hypot3f := ⟨c.fn, .cr, c.theorem_, none, c.sound, none⟩

/-- The interval version of `hypot3f`. -/
def hypot3fIn : InFamily IR.Fn3I where
  name := "hypot3f"
  progs := .f32x3
  promise f := Spec32In f.run
  doc := "for finite binary32 x, y, z, mathri_hypot3f_in(x, y, z) is [lo, hi] with
   lo <= sqrt(x^2 + y^2 + z^2) <= hi and no finite binary32 strictly between lo and hi (lo == hi exactly
   when the root is a binary32); past the largest finite value lo is that value and hi = +inf; an
   infinity gives [+inf, +inf] even with a NaN, otherwise a NaN gives [NaN, NaN]; three zeros give
   [+0, +0]."

/-- The interval program, without FMA: it serves every target. -/
def ofHypot3fIn (c : CertifiedIn32) : InImpl hypot3fIn :=
  ⟨c.fn, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_hypot3_<acc>`. -/
def hypot3Promise (f : IR.Fn3D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem hypot3Promise_weaken {f : IR.Fn3D} :
    ∀ {a b : Acc}, hypot3Promise f a → a.le b → hypot3Promise f b
  | .p _, .p _, h, hmn => by
      refine ⟨fun x y z hx hy hz => ?_, h.2⟩
      rcases h.1 x y z hx hy hz with h1 | ⟨e, hb⟩
      · exact .inl ⟨h1.1, (F64.close_mono h1 hmn).2⟩
      · refine .inr ⟨e, hb.trans_le (add_le_add le_rfl ?_)⟩
        exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (by obtain ⟨c, -, hc, -⟩ := F64.ulp_spec (norm3 (F64.val x) (F64.val y) (F64.val z)); rw [hc]; exact (F64.two_zpow_pos c).le)
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def hypot3 : Family IR.Fn3D where
  name := "hypot3"
  progs := .f64x3
  promise := hypot3Promise
  weaken := hypot3Promise_weaken
  doc := "for finite binary64 x, y, z, mathri_hypot3_pN(x, y, z) is within 2^N ulp of
   sqrt(x^2 + y^2 + z^2), or +inf where a value that close is beyond the largest finite one; an infinity
   gives +inf even with a NaN, otherwise a NaN gives NaN; three zeros give +0."
  noCR := some "no correctly rounded program has been written"

def ofHypot3 (c : Certified64) : Impl hypot3 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Hypot3
