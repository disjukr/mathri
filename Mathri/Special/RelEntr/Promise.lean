/-
The promises of `rel_entrf`, `rel_entr`, `kl_divf` and `kl_div` by accuracy (`Mathri.Promise`), and the
families of the first two.
-/
module

public import Mathri.Special.RelEntr.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.RelEntr

open FloatLib.Floats

private theorem ulp32_nonneg (r : ℝ) : 0 ≤ F32.ulp r := by
  obtain ⟨c, -, hc, -⟩ := F32.ulp_spec r
  exact hc ▸ (zpow_pos (by norm_num) c).le

private theorem mono32 {z : Binary32} {r : ℝ} {m n : ℤ} (h : Pow.Close32 z r m) (hmn : m ≤ n) :
    Pow.Close32 z r n := by
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (ulp32_nonneg r)
  rcases h with h | ⟨hz, hb⟩
  · exact .inl (F32.close_mono h hmn)
  · exact .inr ⟨hz, by linarith only [hb, hp]⟩

private theorem close32 {z : Binary32} {r : ℝ} (h : Pow.RN32 z r) {n : ℤ} (hn : 0 ≤ n) :
    Pow.Close32 z r n := by
  by_cases hr : |r| < Pow.ovf32
  · exact .inl (F32.close_of_rn (h.1 hr) hn)
  · refine .inr ⟨h.2 (not_lt.1 hr), ?_⟩
    have hu : 0 ≤ (2 : ℝ) ^ n * F32.ulp r := mul_nonneg (by positivity) (ulp32_nonneg r)
    have : Pow.max32 < Pow.ovf32 := by rw [Pow.max32_def, Pow.ovf32_def]; norm_num
    linarith only [not_lt.1 hr, hu, this]

/-- The promise of `mathri_rel_entrf_<acc>` and of `mathri_kl_divf_<acc>`. -/
def promise32 (k : Bool) (f : IR.Fn2) : Acc → Prop
  | .cr => Spec32CR k f.run
  | .p n => Spec32 k f.run n

theorem promise32_weaken {k : Bool} {f : IR.Fn2} :
    ∀ {a b : Acc}, promise32 k f a → a.le b → promise32 k f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y fx fy hx hy => close32 (h.1 x y fx fy hx hy) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y fx fy hx hy => mono32 (h.1 x y fx fy hx hy) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The promise of `mathri_rel_entr_<acc>` and of `mathri_kl_div_<acc>`. -/
def promise64 (k : Bool) (f : IR.Fn2D) : Acc → Prop
  | .cr => Spec64CR k f.run
  | .p n => Spec64 k f.run n

theorem promise64_weaken {k : Bool} {f : IR.Fn2D} :
    ∀ {a b : Acc}, promise64 k f a → a.le b → promise64 k f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y fx fy hx hy => (h.1 x y fx fy hx hy).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y fx fy hx hy => (h.1 x y fx fy hx hy).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def rel_entrf : Family IR.Fn2 where
  name := "rel_entrf"
  progs := .f32x2
  promise := promise32 false
  weaken := promise32_weaken
  noCR := some "no search has decided the hard cases of its 2^64 pairs of inputs"
  doc := "rel_entr(x, y) = x log(x/y): for finite binary32 x, y > 0, mathri_rel_entrf_pN(x, y) is within 2^N ulp
   of it, or an infinity where a value within 2^N ulp of it is beyond the largest finite one.
   x = +-0 with y >= 0 (+inf included) gives +0; a negative argument, and x > 0 with y = +-0, give
   +inf; x = +inf gives +inf for finite y > 0, y = +inf gives -inf for finite x > 0; a NaN and
   (+inf, +inf) give NaN."

def ofRel_entrf (c : Certified32 false) : Impl rel_entrf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def rel_entr : Family IR.Fn2D where
  name := "rel_entr"
  progs := .f64x2
  promise := promise64 false
  weaken := promise64_weaken
  noCR := some "no search has decided the hard cases of its 2^128 pairs of inputs"
  doc := "rel_entr(x, y) = x log(x/y): for finite binary64 x, y > 0, mathri_rel_entr_pN(x, y) is within 2^N ulp
   of it, or an infinity where a value within 2^N ulp of it is beyond the largest finite one.
   x = +-0 with y >= 0 (+inf included) gives +0; a negative argument, and x > 0 with y = +-0, give
   +inf; x = +inf gives +inf for finite y > 0, y = +inf gives -inf for finite x > 0; a NaN and
   (+inf, +inf) give NaN."

def ofRel_entr (c : Certified64 false) : Impl rel_entr := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.RelEntr
