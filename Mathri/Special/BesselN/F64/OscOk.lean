/-
The oscillating region of the binary64 `jn` and `yn`: `osc_ok`, in the form of `Parts.osc` (`Mathri.Special.BesselN.F64.Wrap`).
-/
module

public import Mathri.Special.BesselN.F64.Wrap
import Mathri.Special.BesselN.F64.OscPhase
import Mathri.Special.BesselN.F64.OsEval
import Mathri.Special.BesselN.F64.OsFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ.F64

/-- The hypotheses of `Parts.osc` as `OIn`. -/
private theorem oin {n : ℕ} {m x : Binary64} (n2 : 2 ≤ n) (n31 : n ≤ 2 ^ 31) (fm : Fin64 m) (vm : val m = n) (fx : Fin64 x) (x0 : 0 < val x) (h : 524 ^ 3 < (val x ^ 2 - n ^ 2) ^ 3)
    (g : (n : ℝ) ^ 4 * 1736 < (val x ^ 2 - n ^ 2) ^ 3) :
    ∃ r, OIn m x r ∧ 524 < r ^ 2 ∧ (n : ℝ) ^ 4 * 1736 < r ^ 6 ∧ 41 * val m ^ 2 ≤ r ^ 3 := by
  have h1 : 524 < val x ^ 2 - (n : ℝ) ^ 2 := by
    by_contra c
    have c := not_lt.1 c
    rcases le_total 0 (val x ^ 2 - (n : ℝ) ^ 2) with d | d
    · exact absurd h (not_lt.2 (pow_le_pow_left₀ d c 3))
    · exact absurd h (not_lt.2 ((Odd.pow_nonpos (by decide) d).trans (by norm_num)))
  have e : √(val x ^ 2 - (n : ℝ) ^ 2) ^ 2 = val x ^ 2 - (n : ℝ) ^ 2 := Real.sq_sqrt (by linarith only [h1])
  obtain ⟨r, hr⟩ : ∃ r, r = √(val x ^ 2 - (n : ℝ) ^ 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  rw [← hr] at e
  have g' : (n : ℝ) ^ 4 * 1736 < r ^ 6 := by rw [show r ^ 6 = (r ^ 2) ^ 3 by ring, e]; exact g
  refine ⟨r, ⟨fm, fx, ⟨n, vm⟩, by rw [vm]; exact_mod_cast n2, by rw [vm]; exact_mod_cast n31, x0, ?_, by rw [e, vm]⟩, by rw [e]; exact h1, g', ?_⟩
  · exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) r0 (by rw [e]; linarith only [h1])
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [vm]
    have : 0 ≤ (n : ℝ) ^ 4 := by positivity
    linarith only [g', this]

/-- **The oscillating region.** -/
theorem osc_ok (b y : Bool) {n : ℕ} {m x : Binary64} (n2 : 2 ≤ n) (n31 : n ≤ 2 ^ 31) (fm : Fin64 m) (vm : val m = n) (fx : Fin64 x) (x0 : 0 < val x)
    (h : 524 ^ 3 < (val x ^ 2 - n ^ 2) ^ 3) (g : (n : ℝ) ^ 4 * 1736 < (val x ^ 2 - n ^ 2) ^ 3) {Γ : List Ty} {en ex : Exp Γ .f64} {em : Exp Γ .u32} {ρ : Env Γ}
    (e1 : en.evalP rw32 ρ = m) (e2 : ex.evalP rw32 ρ = x) (e3 : em.evalP rw32 ρ = BitVec.ofNat 32 n) : Ok ((oscE b y en ex em).evalP rw32 ρ) y n (val x) := by
  obtain ⟨r, i, h1, h2, h3⟩ := oin n2 n31 fm vm fx x0 h g
  obtain ⟨fX, -, X0, -⟩ := i.oX_ok b h3
  rw [osc_eval b y e1 e2 e3 fX X0]
  exact oscV_ok i h1 h2 vm b y

end Mathri.Special.BesselN.F64
