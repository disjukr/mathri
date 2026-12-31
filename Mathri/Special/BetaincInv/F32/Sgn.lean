/-
What the sign of the step of the fast path says of the root (`Ep.sgn`): which side of the point it is on, or that it is within `1.45·2^-26` of the
point, relatively.
-/
module

public import Mathri.Special.BetaincInv.F32.Point
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.BetaincReg.F32.Far
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open FloatLib.Numerics (betainc betainc_pos)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- Near one another. -/
def Nb (x X : ℝ) : Prop := ∃ t, |t| ≤ 29 / 20 / 2 ^ 26 ∧ X = mv x t

section
variable {a b p x X : ℝ}

theorem Nb.symm (x0 : 0 < x) (x1 : x < 1) (h : Nb (1 - x) (1 - X)) : Nb x X := by
  obtain ⟨t, h1, h2⟩ := h
  refine ⟨-t, by rwa [abs_neg], ?_⟩
  have e := Real.exp_pos t
  have d1 := (mv_den (by linarith only [x1] : 0 < 1 - x) (by linarith only [x0]) t).ne'
  have d2 := (mv_den x0 x1 (-t)).ne'
  have k : X = 1 - mv (1 - x) t := by linarith only [h2]
  rw [k]
  unfold mv
  rw [Real.exp_neg] at d2 ⊢
  rw [sub_sub_cancel] at d1 ⊢
  field_simp
  ring

theorem Nb.bd (x0 : 0 < x) (x1 : x < 1) (h : Nb x X) : x * (1 - 3 / 2 / 2 ^ 26) ≤ X ∧ X ≤ x * (1 + 3 / 2 / 2 ^ 26) := by
  obtain ⟨t, h1, rfl⟩ := h
  have e := Real.exp_pos t
  have dp := mv_den x0 x1 t
  obtain ⟨t1, t2⟩ := abs_le.1 h1
  have k1 := Real.add_one_le_exp t
  have k2 : Real.exp t ≤ 1 + 3 / 2 / 2 ^ 26 := by
    have := Real.add_one_le_exp (-t)
    rw [Real.exp_neg] at this
    have h : Real.exp t * (-t + 1) ≤ 1 := by have := mul_le_mul_of_nonneg_left this e.le; rwa [mul_inv_cancel₀ e.ne'] at this
    by_contra c
    rw [not_le] at c
    have := mul_lt_mul_of_pos_right c (by norm_num at t2; linarith only [t2] : 0 < -t + 1)
    norm_num at t2 this; linarith only [this, h, t2]
  unfold mv
  rw [le_div_iff₀ dp, div_le_iff₀ dp]
  norm_num at t1 t2 k2 ⊢
  have q : 0 < 1 - x := by linarith only [x1]
  have m1 := mul_le_mul_of_nonneg_left (by linarith only [k1, t1] : 1 - 3 / 134217728 ≤ Real.exp t) (mul_pos x0 q).le
  have m2 := mul_le_mul_of_nonneg_left k2 (mul_pos x0 q).le
  have m3 := mul_pos (mul_pos x0 x0) e
  constructor
  · nlinarith only [m1, m2, m3, x0, q]
  · nlinarith only [m1, m2, m3, x0, q]

/-- What a sign tells. -/
def Le (x X : ℝ) : Prop := X ≤ x ∨ Nb x X
def Ge (x X : ℝ) : Prop := x ≤ X ∨ Nb x X

theorem Le.symm (x0 : 0 < x) (x1 : x < 1) (h : Le (1 - x) (1 - X)) : Ge x X := h.imp (fun h => by linarith only [h]) (Nb.symm x0 x1)
theorem Ge.symm (x0 : 0 < x) (x1 : x < 1) (h : Ge (1 - x) (1 - X)) : Le x X := h.imp (fun h => by linarith only [h]) (Nb.symm x0 x1)

variable {U G Z W D R : Binary64}

/-- **The sign.** -/
theorem Ep.sgn (h : Ep U G Z W D R a b p x) (r : Root a b p X) :
    (U < cN 0 → Le x X) ∧ (¬ U < cN 0 → Ge x X) ∧ (-U < cN 0 → Ge x X) ∧ (¬ -U < cN 0 → Le x X) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  have x1 : x < 1 := by have : (0 : ℝ) < 1 / 2 ^ 150 := by positivity
                        linarith only [h.y0, this]
  have i0 := betainc_pos ap bp xp x1.le
  have g0 : 0 < dn a b x / betainc a b x := lt_of_lt_of_le (by positivity) h.g
  obtain ⟨f0, v0⟩ := cN_val (n := 0) (by norm_num)
  push_cast at v0
  have pos : 0 ≤ Real.log p - Real.log (betainc a b x) → x ≤ X := fun c => by
    by_contra k
    have := Real.log_lt_log h.p0 ((r.lt ap bp xp x1).1.1 (not_le.1 k)); linarith only [this, c]
  have neg : Real.log p - Real.log (betainc a b x) ≤ 0 → X ≤ x := fun c => by
    by_contra k
    have := Real.log_lt_log i0 ((r.lt ap bp xp x1).2.1 (not_le.1 k)); linarith only [this, c]
  rcases h.E with ⟨e, L⟩ | E
  · have ge : x ≤ X := pos L.le
    exact ⟨fun h => absurd (e ▸ h) (by decide +kernel), fun _ => .inl ge, fun _ => .inl ge, fun h => absurd (by rw [e]; decide +kernel) h⟩
  · have hn := h.n
    have k := E.U
    set L := Real.log p - Real.log (betainc a b x) with hL
    set g := dn a b x / betainc a b x with hg
    -- a wrong sign: the root is near
    have near : |val U - L / g| ≥ |L / g| → Nb x X := fun c => by
      have k1 := c.le.trans (k.trans (add_le_add (min_le_left _ _) le_rfl))
      have k2 := c.le.trans (k.trans (add_le_add (min_le_right _ _) le_rfl))
      have q := abs_nonneg (L / g)
      have e1 : 1 / 2 ^ 25 / g * g = 1 / 2 ^ 25 := div_mul_cancel₀ _ g0.ne'
      have k3 := mul_le_mul_of_nonneg_right k2 g0.le
      have gq := mul_nonneg q g0.le
      rw [add_mul, e1, mul_assoc] at k3
      obtain ⟨t, t1, t2⟩ := near_root ap bp xp x1 hn h.p0 q (by norm_num at k1 ⊢; linarith only [k1, q])
        (by rw [← hg, mul_comm]; norm_num at k3 ⊢; linarith only [k3, gq])
        (by rw [← hL, ← hg, abs_div, abs_of_pos g0]; exact (mul_div_cancel₀ _ g0.ne').ge)
      refine ⟨t, t1.trans (by norm_num at k1 ⊢; linarith only [k1, q]), ?_⟩
      exact r.unique ap bp ⟨mv_pos xp x1 t, mv_lt xp x1 t, t2⟩
    have s1 : val U ≤ 0 → Le x X := fun c => by
      rcases le_total L 0 with l | l
      · exact .inl (neg l)
      · refine .inr (near ?_)
        have q := div_nonneg l g0.le
        rw [abs_of_nonneg q, abs_of_nonpos (by linarith only [c, q])]; linarith only [c]
    have s2 : 0 ≤ val U → Ge x X := fun c => by
      rcases le_total 0 L with l | l
      · exact .inl (pos l)
      · refine .inr (near ?_)
        have q := div_nonpos_of_nonpos_of_nonneg l g0.le
        rw [abs_of_nonpos q, abs_of_nonneg (by linarith only [c, q])]; linarith only [c]
    rw [lt_iff E.fU f0, lt_iff (neg_fin E.fU) f0, val_neg E.fU, v0]
    exact ⟨fun c => s1 c.le, fun c => s2 (not_lt.1 c), fun c => s2 (by linarith only [c]), fun c => s1 (by linarith only [c])⟩
end

end Mathri.Special.BetaincInv.F32
