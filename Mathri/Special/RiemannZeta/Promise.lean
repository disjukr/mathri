/-
The `riemann_zetaf` and `riemann_zeta` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.RiemannZeta.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.Pow FloatLib.Floats

/-- The promise of `mathri_riemann_zetaf_<acc>`: no program is correctly rounded. -/
def riemannZetafPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => RiemannZetaSpec32 f.run n

private theorem close32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Close32 z r m) (hmn : m ≤ n) : Close32 z r n := by
  have u0 : 0 ≤ F32.ulp r := (mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge r)
  have k := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn) u0
  rcases h with ⟨f, h⟩ | ⟨e, h⟩
  · exact .inl ⟨f, h.trans k⟩
  · exact .inr ⟨e, h.trans_le (by linarith only [k])⟩

theorem riemannZetafPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, riemannZetafPromise f a → a.le b → riemannZetafPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => close32_mono (h.1 x hx h1) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def riemannZetaf : Family IR.Fn1 where
  name := "riemann_zetaf"
  progs := .f32
  promise := riemannZetafPromise
  weaken := riemannZetafPromise_weaken
  noCR := some "no search of its hard cases has been run"
  doc := "for every finite binary32 s other than 1, mathri_riemann_zetaf_pN(s) is within 2^N ulp of the
   Riemann zeta function zeta(s), or an infinity of its sign where a value within 2^N ulp of it exceeds
   the largest finite one. The negative even integers give a zero, of either sign; 1, the pole,
   gives +inf and +inf gives 1; -inf and NaN give NaN."

def ofRiemannZetaf (c : CertifiedRiemannZetaf) : Impl riemannZetaf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_riemann_zeta_<acc>`: no program is correctly rounded. -/
def riemannZetaPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => RiemannZetaSpec64 f.run n

theorem riemannZetaPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, riemannZetaPromise f a → a.le b → riemannZetaPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => (h.1 x hx h1).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def riemannZeta : Family IR.Fn1D where
  name := "riemann_zeta"
  progs := .f64
  promise := riemannZetaPromise
  weaken := riemannZetaPromise_weaken
  noCR := some "its hardest cases are unknown"
  doc := "for every finite binary64 s other than 1, mathri_riemann_zeta_pN(s) is within 2^N ulp of the
   Riemann zeta function zeta(s), or an infinity of its sign where a value within 2^N ulp of it exceeds
   the largest finite one. The negative even integers give a zero, of either sign; 1, the pole,
   gives +inf and +inf gives 1; -inf and NaN give NaN."

def ofRiemannZeta (c : CertifiedRiemannZeta) : Impl riemannZeta :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.RiemannZeta
