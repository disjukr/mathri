/-
Polynomials in several variables by a given order of evaluation (`Pl`): the binary64 value (`Pl.run`), the MathriIR expression
(`Pl.ir`), the real value (`Pl.re`), the terms (`Pl.tm`, `re_tm`) and the rounding error (`Pl.near`).
-/
module

public import Mathri.Special.BetaincReg.F32.MaAb
public import Mathri.Erf.F32.Poly
public import Mathri.IR
import Mathri.F32.Decode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.BetaincReg.F32
open Mathri.Erf (dq)

/-- A constant by its word, `x·v + z` and `x·v`, `v` one of the variables. -/
inductive Pl
  | k (w : ℕ)
  | fm (x : Pl) (v : ℕ) (z : Pl)
  | ml (x : Pl) (v : ℕ)

namespace Pl

def run (f : Bool) (vs : List Binary64) : Pl → Binary64
  | k w => ExecFloat.Binary.ofNatBits w
  | fm x v z => ma f (x.run f vs) (vs.getD v (ExecFloat.Binary.ofNatBits 0)) (z.run f vs)
  | ml x v => x.run f vs * vs.getD v (ExecFloat.Binary.ofNatBits 0)

def ir (f : Bool) {Γ : List Ty} (vs : List (Exp Γ .f64)) : Pl → Exp Γ .f64
  | k w => .f64 w
  | fm x v z => maIR f (x.ir f vs) (vs.getD v (.f64 0)) (z.ir f vs)
  | ml x v => .mul64 (x.ir f vs) (vs.getD v (.f64 0))

noncomputable def re (xs : List ℝ) : Pl → ℝ
  | k w => (dq w : ℝ)
  | fm x v z => x.re xs * xs.getD v 0 + z.re xs
  | ml x v => x.re xs * xs.getD v 0

/-- The bound, from bounds of the variables. -/
def ab (bs : List ℚ) : Pl → ℚ
  | k w => |dq w|
  | fm x v z => x.ab bs * bs.getD v 0 + z.ab bs
  | ml x v => x.ab bs * bs.getD v 0

/-- The count of errors, from those of the variables. -/
def ct (ns : List ℕ) : Pl → ℕ
  | k _ => 0
  | fm x v z => max (x.ct ns + ns.getD v 0 + 1) (z.ct ns) + 1
  | ml x v => x.ct ns + ns.getD v 0 + 1

/-- The bounds are neither tiny nor huge. -/
def ok (bs : List ℚ) : Pl → Bool
  | k w => decodes w (dq w)
  | fm x v z => x.ok bs && z.ok bs && decide (v < bs.length) && decide (1 / 2 ^ 100 ≤ x.ab bs * bs.getD v 0) && decide (x.ab bs * bs.getD v 0 ≤ 2 ^ 100) &&
      decide (1 / 2 ^ 100 ≤ x.ab bs * bs.getD v 0 + z.ab bs) && decide (x.ab bs * bs.getD v 0 + z.ab bs ≤ 2 ^ 100)
  | ml x v => x.ok bs && decide (v < bs.length) && decide (1 / 2 ^ 100 ≤ x.ab bs * bs.getD v 0) && decide (x.ab bs * bs.getD v 0 ≤ 2 ^ 100)

theorem ir_eval (pool : Nat → Binary32) (f : Bool) {Γ : List Ty} (ρ : Env Γ) (vs : List (Exp Γ .f64)) : ∀ p : Pl,
    (p.ir f vs).evalP pool ρ = p.run f (vs.map fun v => v.evalP pool ρ)
  | k _ => rfl
  | fm x v z => by
    have e : (vs.getD v (.f64 0)).evalP pool ρ = (vs.map fun v => v.evalP pool ρ).getD v (ExecFloat.Binary.ofNatBits 0) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases vs[v]? <;> rfl
    rw [run, ← e, ← ir_eval pool f ρ vs x, ← ir_eval pool f ρ vs z]
    cases f <;> rfl
  | ml x v => by
    have e : (vs.getD v (.f64 0)).evalP pool ρ = (vs.map fun v => v.evalP pool ρ).getD v (ExecFloat.Binary.ofNatBits 0) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases vs[v]? <;> rfl
    rw [run, ← e, ← ir_eval pool f ρ vs x]; rfl

private theorem mid100 {q : ℚ} (h1 : 1 / 2 ^ 100 ≤ q) (h2 : q ≤ 2 ^ 100) : Mid (q : ℝ) := by
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1' h2'
  exact mid_of (n := 100) (by norm_num) h1' h2'

/-- **The error.** -/
theorem near (f : Bool) {vs : List Binary64} {xs : List ℝ} {bs : List ℚ} {ns : List ℕ}
    (h : ∀ i < bs.length, Ab (ns.getD i 0) (vs.getD i (ExecFloat.Binary.ofNatBits 0)) (xs.getD i 0) ((bs.getD i 0 : ℚ) : ℝ)) :
    ∀ p : Pl, p.ok bs = true → p.ct ns ≤ 2 ^ 20 → Ab (p.ct ns) (p.run f vs) (p.re xs) ((p.ab bs : ℚ) : ℝ)
  | k w, hp, _ => by
    obtain ⟨g, v⟩ := of_decodes hp
    refine ⟨g, by rw [re, ab, Rat.cast_abs], ?_⟩
    rw [re, run, v, sub_self, abs_zero, ab, Rat.cast_abs]; positivity
  | fm x v z, hp, hc => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ := hp
    rw [ct] at hc
    have X := near f h x p1 (by omega)
    have Z := near f h z p2 (by omega)
    have r := ab_ma f (N := max (x.ct ns + ns.getD v 0 + 1) (z.ct ns)) X (h v p3) Z (by have := mid100 p4 p5; push_cast at this; exact this)
      (by have := mid100 p6 p7; push_cast at this; exact this) (le_max_left _ _) (le_max_right _ _) (by omega)
    rw [ab]; push_cast; exact r
  | ml x v, hp, hc => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨p1, p3⟩, p4⟩, p5⟩ := hp
    rw [ct] at hc
    have X := near f h x p1 (by omega)
    have r := X.mul (h v p3) (by have := mid100 p4 p5; push_cast at this; exact this) (by omega)
    rw [ab]; push_cast; exact r

/-! ## The terms, for variables that are `m^i·w^j` -/

/-- `(i, j, c)` for `c·m^i·w^j`. -/
def tm (es : List (ℕ × ℕ)) : Pl → List (ℕ × ℕ × ℚ)
  | k w => [(0, 0, dq w)]
  | fm x v z => (x.tm es).map (sh (es.getD v (0, 0))) ++ z.tm es
  | ml x v => (x.tm es).map (sh (es.getD v (0, 0)))
where sh (e : ℕ × ℕ) (t : ℕ × ℕ × ℚ) : ℕ × ℕ × ℚ := (t.1 + e.1, t.2.1 + e.2, t.2.2)

/-- The variables are among the first `n`. -/
def lt (n : ℕ) : Pl → Bool
  | k _ => true
  | fm x v z => x.lt n && z.lt n && decide (v < n)
  | ml x v => x.lt n && decide (v < n)

noncomputable def tv (m w : ℝ) (t : ℕ × ℕ × ℚ) : ℝ := t.2.2 * (m ^ t.1 * w ^ t.2.1)

private theorem sum_sh (m w : ℝ) (e : ℕ × ℕ) : ∀ l : List (ℕ × ℕ × ℚ), ((l.map (tm.sh e)).map (tv m w)).sum = (l.map (tv m w)).sum * (m ^ e.1 * w ^ e.2)
  | [] => by simp
  | t :: l => by simp only [List.map_cons, List.sum_cons, sum_sh m w e l, tv, tm.sh, pow_add]; ring

theorem re_tm {m w : ℝ} {xs : List ℝ} {es : List (ℕ × ℕ)} (h : ∀ i, xs.getD i 0 = m ^ (es.getD i (0, 0)).1 * w ^ (es.getD i (0, 0)).2 ∨ es.length ≤ i) :
    ∀ p : Pl, lt es.length p = true → p.re xs = ((p.tm es).map (tv m w)).sum
  | k q, _ => by simp [re, tm, tv]
  | fm x v z, hv => by
    simp only [lt, Bool.and_eq_true, decide_eq_true_eq] at hv
    rw [re, tm, List.map_append, List.sum_append, sum_sh, re_tm h x hv.1.1, re_tm h z hv.1.2, (h v).resolve_right (by omega)]
  | ml x v, hv => by
    simp only [lt, Bool.and_eq_true, decide_eq_true_eq] at hv
    rw [re, tm, sum_sh, re_tm h x hv.1, (h v).resolve_right (by omega)]
end Pl

end Mathri.Special.BetaincReg
