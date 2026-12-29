/-
The `digammaf` and `digamma` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Digamma.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Digamma

open FloatLib.Floats

/-- The promise of `mathri_digammaf_<acc>`. -/
def digammafPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

private theorem ulp32_nn (v : ℝ) : 0 ≤ F32.ulp v := by
  obtain ⟨c, -, hc, -⟩ := F32.ulp_spec v
  exact hc ▸ (zpow_pos (by norm_num) c).le

private theorem c32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Pow.Close32 z r m) (hmn : m ≤ n) : Pow.Close32 z r n := by
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (ulp32_nn r)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans hp⟩
  · exact .inr ⟨h1, h2.trans_le (by linarith only [hp])⟩

theorem digammafPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, digammafPromise f a → a.le b → digammafPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 hn => c32_mono (h.1 x hx h0 hn) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def digammaf : Family IR.Fn1 where
  name := "digammaf"
  progs := .f32
  promise := digammafPromise
  weaken := digammafPromise_weaken
  doc := "for every finite binary32 x but 0 and the negative integers, mathri_digammaf_pN(x) is within 2^N ulp of
   digamma(x) = Gamma'(x)/Gamma(x), +-inf only where that reaches beyond the largest finite value; +-0 give
   -+inf, +inf gives +inf, the negative integers, -inf and NaN give NaN."
  noCR := some "no correctly rounded program has been written"

def ofDigammaf (c : Certified32) : Impl digammaf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_digamma_<acc>`. -/
def digammaPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem digammaPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, digammaPromise f a → a.le b → digammaPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, fun x hx h0 hn => (h.2.1 x hx h0 hn).imp (·.mono hmn)
      fun ⟨h1, h2⟩ => ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (by positivity))⟩,
      h.2.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def digamma : Family IR.Fn1D where
  name := "digamma"
  progs := .f64
  promise := digammaPromise
  weaken := digammaPromise_weaken
  doc := "for every finite binary64 x > 0, mathri_digamma_pN(x) is within 2^N ulp of digamma(x) = Gamma'(x)/Gamma(x);
   for every other finite x but 0 and the negative integers, within 2^N ulp or within 2^(N-53), whichever is
   larger (next to the zeros between the poles an ulp is smaller than 2^-53); +-inf only where digamma(x)
   reaches beyond the largest finite value; +-0 give -+inf, +inf gives +inf, the negative integers, -inf and
   NaN give NaN."
  noCR := some "digamma has infinitely many zeros, and no relative bound is proved next to those at negative x"

def ofDigamma (c : Certified64) : Impl digamma := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Digamma
