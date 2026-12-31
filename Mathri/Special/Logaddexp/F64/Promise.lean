/-
The `logaddexp` family: `log(e^x + e^y)` in binary64.

The result is 0 on a curve, and no search has said how near to it binary64 inputs come. So the promise is `F64.CondClose`
(`_pNk`), within `2^N·(1 + κ)` ulp, with `κ·|f|` the sum of `|x·∂f/∂x|` and `|y·∂f/∂y|` (`sens`). A stronger one holds
(`LogaddexpStrong64`): within `2^N` ulp and `2^-183·|max(x, y)|`, whose second term is below an ulp unless the result is below
`2^-130·|max(x, y)|`. It implies the promise, as `sens ≥ |max(x, y)|/2` (`sens_ge`).

The infinite inputs follow the definition with `e^(+∞) = ∞`, `e^(-∞) = 0`, `log 0 = -∞`, as in the binary32
function: an input `+∞` gives `+∞`, an input `-∞` gives the other input as it is, and a NaN gives NaN, against an
infinity too.
-/
module

public import Mathri.Special.Logaddexp.Spec
public import Mathri.F64.Special
public import Mathri.F64.EFT
public import Mathri.Promise
public import Mathri.Promise.Cond

@[expose] public section

namespace Mathri.Special.Logaddexp

open FloatLib.Floats Mathri.F64

/-- The special inputs of `logaddexp`. -/
def LogaddexpEnds64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ y : Binary64, ExecFloat.Binary.isNaN y = false → f inf64 y = inf64 ∧ f y inf64 = inf64) ∧
  (∀ y : Binary64, ExecFloat.Binary.isNaN y = false → f ninf64 y = y ∧ f y ninf64 = y)

/-- `|x·∂f/∂x| + |y·∂f/∂y|`, `f = log(e^x + e^y)`. -/
noncomputable def sens (x y : ℝ) : ℝ := |x * deriv (fun t => value t y) x| + |y * deriv (fun t => value x t) y|

theorem sens_nonneg (x y : ℝ) : 0 ≤ sens x y := by unfold sens; positivity

private theorem deriv_value (x y : ℝ) : deriv (fun t => value t y) x = Real.exp x / (Real.exp x + Real.exp y) :=
  (((Real.hasDerivAt_exp x).add_const (Real.exp y)).log (add_pos (Real.exp_pos x) (Real.exp_pos y)).ne').deriv

/-- The larger argument has at least half of the weight. -/
private theorem half_le {x y : ℝ} (h : y ≤ x) : |x| / 2 ≤ |x * deriv (fun t => value t y) x| := by
  have hx := Real.exp_pos x
  have hy := Real.exp_pos y
  have hs := add_pos hx hy
  have h1 := Real.exp_le_exp.2 h
  have h2 : 1 / 2 ≤ Real.exp x / (Real.exp x + Real.exp y) := by
    rw [div_le_div_iff₀ (by norm_num) hs]; linarith only [h1]
  rw [deriv_value, abs_mul, abs_of_nonneg (div_nonneg hx.le hs.le)]
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg x)
  linarith only [this]

theorem sens_ge (x y : ℝ) : |max x y| / 2 ≤ sens x y := by
  unfold sens
  rcases le_total y x with h | h
  · rw [max_eq_left h]
    exact (half_le h).trans (le_add_of_nonneg_right (abs_nonneg _))
  · rw [max_eq_right h]
    have k := half_le h
    simp only [show ∀ t, value t x = value x t from fun t => by unfold value; rw [add_comm]] at k
    exact k.trans (le_add_of_nonneg_left (abs_nonneg _))

/-- Finite and within `2^p·(1 + κ)` binary64 ulp of `log(e^x + e^y)` on every pair of finite inputs; and the special
inputs. -/
def LogaddexpSpec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, Fin64 x → Fin64 y →
    Fin64 (f x y) ∧ CondClose (f x y) (value (val x) (val y)) (sens (val x) (val y)) p) ∧
  LogaddexpEnds64 f

/-- Within `2^p` binary64 ulp and `2^-183·|max(x, y)|` of `log(e^x + e^y)` on every pair of finite inputs; and the
special inputs. -/
def LogaddexpStrong64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, Fin64 x → Fin64 y →
    Fin64 (f x y) ∧
      |val (f x y) - value (val x) (val y)| ≤
        2 ^ p * ulp (value (val x) (val y)) + |max (val x) (val y)| / 2 ^ 183) ∧
  LogaddexpEnds64 f

theorem LogaddexpStrong64.spec {f : Binary64 → Binary64 → Binary64} (h : LogaddexpStrong64 f 0) : LogaddexpSpec64 f 0 := by
  refine ⟨fun x y hx hy => ?_, h.2⟩
  obtain ⟨a, b⟩ := h.1 x y hx hy
  refine ⟨a, .inl ⟨a, b.trans ?_⟩⟩
  have k := sens_ge (val x) (val y)
  have k0 := abs_nonneg (max (val x) (val y))
  rw [zpow_zero, one_mul, one_mul, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  linarith only [k, k0]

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

/-- The promise of `mathri_logaddexp_<acc>k`. -/
def logaddexpPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => LogaddexpSpec64CR f.run
  | .p n => LogaddexpSpec64 f.run n

theorem logaddexpPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, logaddexpPromise f a → a.le b → logaddexpPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hx hy => by
      obtain ⟨a, b⟩ := F64.close_of_rn (h.1 x y hx hy) hn
      exact ⟨a, .of_ulp a b (sens_nonneg _ _)⟩, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hx hy =>
      ⟨(h.1 x y hx hy).1, (h.1 x y hx hy).2.mono (sens_nonneg _ _) le_rfl hmn⟩, h.2⟩
  | .p _, .cr, _, h => h.elim

def logaddexp : Family IR.Fn2D where
  name := "logaddexp"
  progs := .f64x2
  promise := logaddexpPromise
  weaken := logaddexpPromise_weaken
  noCR := some "no search has decided the hard cases of its 2^128 pairs of inputs"
  doc := "for every pair of finite binary64 x, y, mathri_logaddexp_pNk(x, y) is finite and within
   2^N (1 + K) ulp of f = log(e^x + e^y), with K the condition number |x df/dx| + |y df/dy| over |f|, which is large only
   next to the curve where f = 0. A NaN gives NaN; otherwise an input
   +inf gives +inf, and an input -inf gives the other input."

def ofLogaddexp (c : CertifiedLogaddexp) : Impl logaddexp :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Logaddexp
