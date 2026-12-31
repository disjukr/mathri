/-
**The step from a point** (`Ep`, `ep_step`): with the step and the slope there, one run of the program's step ends within an ulp of the root and of
its complement, if the run's check holds.
-/
module

public import Mathri.Special.BetaincInv.Real
public import Mathri.Special.BetaincInv.Near
public import Mathri.Special.BetaincInv.F32.AtF
public import Mathri.Special.BetaincInv.F32.StepOk
public import Mathri.Special.BetaincInv.F32.OutI
import Mathri.Special.BetaincReg.F32.Far
import Mathri.Special.BetaincReg.Wt
import Mathri.F64.Scale
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open FloatLib.Numerics (betainc betainc_pos)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- The root of `I_X(a, b) = p`, and two results within an ulp of it and of its complement. -/
def Both (a b p : ℝ) (y y' : Binary32) : Prop := ∃ X, Root a b p X ∧ Ulp1 y X ∧ Ulp1 y' (1 - X)

theorem Both.symm {a b p : ℝ} {y y' : Binary32} (ha : 0 < a) (hb : 0 < b) (h : Both a b p y y') : Both b a (1 - p) y' y := by
  obtain ⟨X, r, h1, h2⟩ := h
  exact ⟨1 - X, r.symm ha hb, h2, by rw [sub_sub_cancel]; exact h1⟩

/-- A point `x` with the step and the slope there: `Z`, `W` for `x`, `1 - x`, `D` for `(a+b) x - a`, `R` for `a+b`. -/
structure Ep (U G Z W D R : Binary64) (a b p x : ℝ) : Prop where
  a0 : 1 / 2 ^ 149 ≤ a
  a1 : a ≤ 2 ^ 128
  b0 : 1 / 2 ^ 149 ≤ b
  b1 : b ≤ 2 ^ 128
  p0 : 0 < p
  x0 : 1 / 2 ^ 150 ≤ x
  y0 : 1 / 2 ^ 150 ≤ 1 - x
  Z : Nr 4 Z x
  W : Nr 4 W (1 - x)
  D : Fin64 D ∧ |val D - ((a + b) * x - a)| ≤ 3 / 2 ^ 53 * |(a + b) * x - a| + 1 / 2 ^ 1000
  R : Nr 1 R (a + b)
  n : -2 ^ 20 ≤ a - (a + b) * x
  g : 1 / 2 ^ 160 ≤ dn a b x / betainc a b x
  E : Evl U G (Real.log p - Real.log (betainc a b x)) (dn a b x / betainc a b x)

/-- The computed `h`. -/
def hhF (G D : Binary64) : Binary64 := -D - G

section
variable {U G Z W D R : Binary64} {a b p x : ℝ}

theorem Ep.step (h : Ep U G Z W D R a b p x) (E : Ev U G (Real.log p - Real.log (betainc a b x)) (dn a b x / betainc a b x)) :
    StepIn U G (hhF G D) (R * Z * W) (W - Z) ((Real.log p - fI a b x 0) / gI a b x 0) (gI a b x 0) (nI a b x 0 - gI a b x 0) (mI a b x 0) (sI x 0) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  have yp : 0 < 1 - x := lt_of_lt_of_le (by positivity) h.y0
  have x1 : x < 1 := by linarith only [yp]
  have I0 := betainc_pos ap bp xp x1.le
  have e1 : fI a b x 0 = Real.log (betainc a b x) := by unfold fI; rw [mv_zero]
  have e2 : gI a b x 0 = dn a b x / betainc a b x := by unfold gI; rw [mv_zero]
  have e3 : nI a b x 0 = a - (a + b) * x := by unfold nI; rw [mv_zero]
  have e4 : mI a b x 0 = (a + b) * (x * (1 - x)) := by unfold mI; rw [mv_zero]
  have e5 : sI x 0 = 1 - 2 * x := by unfold sI; rw [mv_zero]
  rw [e1, e2, e3, e4, e5]
  have g0 := h.g
  have g1 : dn a b x / betainc a b x ≤ a := by rw [div_le_iff₀ I0]; exact dn_le ap bp xp x1
  obtain ⟨fU, fG, kU, kG⟩ := E
  generalize dn a b x / betainc a b x = g at *
  have a1 := h.a1
  have b1 := h.b1
  have ab : 0 < a + b := by positivity
  have gp : 0 < g := lt_of_lt_of_le (by positivity) g0
  have dl : |(a + b) * x - a| ≤ 2 ^ 129 := by
    have k1 := mul_le_mul_of_nonneg_left x1.le ab.le
    have k2 := mul_pos ab xp
    rw [abs_le]; norm_num at a1 b1 ⊢; constructor <;> linarith only [k1, k2, a1, b1, ap, bp]
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 * (1 / 2 ^ 160) := by
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 * g := t0.trans (mul_le_mul_of_nonneg_left g0 (by positivity))
  obtain ⟨fD, kD⟩ := h.D
  -- `h`
  have en : a - (a + b) * x = -((a + b) * x - a) := by ring
  have nb : |(a + b) * x - a| ≤ g + |a - (a + b) * x - g| := by
    have := abs_add_le g (a - (a + b) * x - g)
    rwa [show g + (a - (a + b) * x - g) = -((a + b) * x - a) by ring, abs_neg, abs_of_pos gp] at this
  have hb : |a - (a + b) * x - g| ≤ 2 ^ 130 := by
    rw [en]; obtain ⟨k1, k2⟩ := abs_le.1 dl
    rw [abs_le]; norm_num at a1 k1 k2 ⊢; constructor <;> linarith only [k1, k2, a1, g1, gp]
  have fN := neg_fin fD
  have kH : |val (-D) - val G - (a - (a + b) * x - g)| ≤ 3 / 2 ^ 53 * |(a + b) * x - a| + 1 / 2 ^ 1000 + 1 / 2 ^ 23 * g := by
    rw [val_neg fD, show -val D - val G - (a - (a + b) * x - g) = -((val D - ((a + b) * x - a)) + (val G - g)) by ring, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add kD kG)
  have sz := abs_sub_abs_le_abs_sub (val (-D) - val G) (a - (a + b) * x - g)
  have gb : g ≤ 2 ^ 128 := g1.trans a1
  have zb : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have fH := sub_fin fN fG (big (by
    refine le_trans (b := (2 : ℝ) ^ 140) ?_ (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at kH sz hb dl gb ⊢; linarith only [kH, sz, hb, dl, gb, zb]))
  have rH := rn64 (val (-D) - val G)
  rw [← sub_val fH] at rH
  -- `m`
  have m0 : 0 < (a + b) * (x * (1 - x)) := by positivity
  have r0 : 1 / 2 ^ 149 ≤ a + b := h.a0.trans (by linarith only [bp])
  have r1 : a + b ≤ 2 ^ 129 := by norm_num at a1 b1 ⊢; linarith only [a1, b1]
  have q1 : 1 / 2 ^ 299 ≤ (a + b) * x := by
    have := mul_le_mul r0 h.x0 (by positivity) ab.le; rwa [one_div_mul_one_div, ← pow_add] at this
  have q2 : (a + b) * x ≤ 2 ^ 129 := (mul_le_of_le_one_right ab.le x1.le).trans r1
  have q3 : 1 / 2 ^ 449 ≤ (a + b) * x * (1 - x) := by
    have := mul_le_mul q1 h.y0 (by positivity) (by positivity); rwa [one_div_mul_one_div, ← pow_add] at this
  have q4 : (a + b) * x * (1 - x) ≤ 2 ^ 129 := (mul_le_of_le_one_right (by positivity) (by linarith only [xp])).trans q2
  have M := Ab.mul (Ab.mul h.R h.Z (mid_of (n := 299) (by norm_num) q1 (q2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) (by norm_num)) h.W
    (mid_of (n := 449) (by norm_num) q3 (q4.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) (by norm_num)
  obtain ⟨fM, -, kM⟩ := M
  rw [mul_assoc (a + b)] at kM q4
  -- `s`
  obtain ⟨fZ, -, kZ⟩ := h.Z
  obtain ⟨fW, -, kW⟩ := h.W
  have kS : |val W - val Z - (1 - 2 * x)| ≤ 1 / 2 ^ 50 := by
    have := (abs_sub (val W - (1 - x)) (val Z - x)).trans (add_le_add kW kZ)
    rw [show val W - (1 - x) - (val Z - x) = val W - val Z - (1 - 2 * x) by ring] at this
    refine this.trans (le_of_eq ?_); push_cast; ring
  have s1 : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [xp, yp]
  have sz' := abs_sub_abs_le_abs_sub (val W - val Z) (1 - 2 * x)
  have b2 : |val W - val Z| ≤ 2 := by norm_num at kS ⊢; linarith only [kS, s1, sz']
  have fS := sub_fin fW fZ (big (b2.trans (by norm_num)))
  have rS := rn64 (val W - val Z)
  rw [← sub_val fS] at rS
  refine ⟨fU, kU, fG, kG, g0, gb.trans (by norm_num), fH, ?_, hb.trans (by norm_num), fM, ?_, m0.le, q4.trans (by norm_num), fS, ?_, s1⟩
  · have k := abs_sub_le (val (-D - G)) (val (-D) - val G) (a - (a + b) * x - g)
    change |val (-D - G) - _| ≤ _
    have hn := abs_nonneg (a - (a + b) * x - g)
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at kH rH t ⊢; linarith only [kH, sz, nb, t, rH, k, gp, hn]
  · refine kM.trans ?_
    norm_num; linarith only [m0]
  · have k := abs_sub_le (val (W - Z)) (val W - val Z) (1 - 2 * x)
    have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at kS rS t2 ⊢; linarith only [kS, rS, k, b2, t2]

/-- The step's change of `x`, in the logarithm. -/
def stF (U G H M Sg : Binary64) : Binary64 := dlF (resF U G H M Sg (d1F U G H M)) G H M (d1F U G H M)

/-- `+∞` is not small. -/
theorem inf_sized {G H M : Binary64} : ¬ Sized (c64 wInf) G H M := fun h => by
  exact absurd h.1 (by decide +kernel)

/-- **One step.** -/
theorem ep_step (h : Ep U G Z W D R a b p x) (hc : StepChk U G (hhF G D) (R * Z * W) (W - Z)) :
    let d := stF U G (hhF G D) (R * Z * W) (W - Z)
    Both a b p (rndF (Z * (cN 1 + emF d) / denF Z d)) (rndF (W / denF Z d)) := by
  intro d
  have ap : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  have x1 : x < 1 := by have : (0 : ℝ) < 1 / 2 ^ 150 := by positivity
                        linarith only [this, h.y0]
  rcases h.E with ⟨e, -⟩ | E
  · rw [e] at hc; exact absurd hc.1 inf_sized
  · obtain ⟨fd, hd, t, -, ht, e⟩ := step_ok (flow ap bp xp x1) rfl (h.step E) hc
    obtain ⟨o1, o2⟩ := out_ok h.Z h.W h.x0 h.y0 fd hd ht
    have m0 := mv_pos xp x1 t
    have m1 := mv_lt xp x1 t
    exact ⟨mv x t, ⟨m0, m1, Real.log_injOn_pos (betainc_pos ap bp m0 m1.le) h.p0 e⟩, o1, o2⟩

end

end Mathri.Special.BetaincInv.F32
