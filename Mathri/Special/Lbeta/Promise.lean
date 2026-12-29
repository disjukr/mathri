/-
The `lbetaf` and `lbeta` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Lbeta.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Lbeta

open FloatLib.Floats

/-- The promise of `mathri_lbetaf_<acc>`. -/
def lbetafPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

private theorem c32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Pow.Close32 z r m) (hmn : m ≤ n) : Pow.Close32 z r n := by
  have hu : 0 ≤ F32.ulp r := by
    obtain ⟨c, -, hc, -⟩ := F32.ulp_spec r
    exact hc ▸ (zpow_pos (by norm_num) c).le
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans hp⟩
  · exact .inr ⟨h1, h2.trans_le (by linarith only [hp])⟩

private theorem abs_mono {a c : ℝ} {m n : ℤ} (hc : 0 ≤ c) (h : a ≤ 2 ^ m * c) (hmn : m ≤ n) : a ≤ 2 ^ n * c :=
  h.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hc)

theorem lbetafPromise_weaken {f : IR.Fn2} : ∀ {a b : Acc}, lbetafPromise f a → a.le b → lbetafPromise f b
  | .p _, .p _, h, hmn => ⟨fun a b ha hb => (h.1 a b ha hb).imp (c32_mono · hmn) fun ⟨h1, h2⟩ => ⟨h1, abs_mono (by positivity) h2 hmn⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def lbetaf : Family IR.Fn2 where
  name := "lbetaf"
  progs := .f32x2
  promise := lbetafPromise
  weaken := lbetafPromise_weaken
  doc := "for finite positive binary32 a and b, mathri_lbetaf_pN(a, b) is within 2^N ulp of log B(a, b),
   B(a, b) = Gamma(a) Gamma(b)/Gamma(a + b), or within 2^(N-51), whichever is larger (an ulp is, from |log B| =
   2^-28 up), or -inf where a value within 2^N ulp of it is beyond the largest finite binary32; a zero gives
   +inf with a zero or a finite positive argument, +inf gives -inf with +inf or a finite positive argument, a
   zero with +inf, a negative argument and NaN give NaN."
  noCR := some "log B is 0 on a curve, and no lower bound of it at the binary32 pairs next to that is known"

def ofLbetaf (c : Certified32) : Impl lbetaf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_lbeta_<acc>`. -/
def lbetaPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem lbetaPromise_weaken {f : IR.Fn2D} : ∀ {a b : Acc}, lbetaPromise f a → a.le b → lbetaPromise f b
  | .p _, .p _, h, hmn => ⟨fun a b ha hb => (h.1 a b ha hb).imp (·.mono hmn) fun ⟨h1, h2⟩ => ⟨h1, abs_mono (by positivity) h2 hmn⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def lbeta : Family IR.Fn2D where
  name := "lbeta"
  progs := .f64x2
  promise := lbetaPromise
  weaken := lbetaPromise_weaken
  doc := "for finite positive binary64 a and b, mathri_lbeta_pN(a, b) is within 2^N ulp of log B(a, b),
   B(a, b) = Gamma(a) Gamma(b)/Gamma(a + b), or within 2^(N-53), whichever is larger (an ulp is, from |log B| =
   1/2 up), or -inf where a value within 2^N ulp of it is beyond the largest finite binary64; a zero gives
   +inf with a zero or a finite positive argument, +inf gives -inf with +inf or a finite positive argument, a
   zero with +inf, a negative argument and NaN give NaN."
  noCR := some "log B is 0 on a curve, and no lower bound of it at the binary64 pairs next to that is known"

def ofLbeta (c : Certified64) : Impl lbeta := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Lbeta
