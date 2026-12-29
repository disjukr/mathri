/-
The first quadrant of the binary64 `ellint_3` (`quadP`): `Π = F + X(ν)` for `-k < ν ≤ k`, `Π = T - X(k²/ν)` otherwise. `quadP_near`, `quadP_far`
and `quadP_pole` are its three cases; `quadP_ok` is in `Mathri.Special.Ellint3.F64.QuadOk`.
-/
module

public import Mathri.Special.Ellint3.F64.QuadReal
public import Mathri.Special.Ellint3.F64.QuadArg
public import Mathri.Special.Ellint3.F64.Parm
public import Mathri.Special.Ellint3.F64.Pole
public import Mathri.Special.Ellint3.F64.Sum
import Mathri.Special.Ellint3.F64.PoleX
import Mathri.Special.Real.EllPBnd
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Special.Ellint3.F32 (In0)
open Mathri.Special.CompEllint3.F64 (cSel)

set_option exponentiation.threshold 2000

/-- **The first quadrant.** -/
def quadP (b : Bool) (W : L64Words) (k n : Binary64) (sn cn : Pair) : Pair :=
  let p := parm b k n
  let s2 := pMul b sn sn
  let c2 := pMul b cn cn
  let V2 := pAd2 c2 (pMul b p.q s2)
  let t := cSel p.pole (telL b W p.n1 p.P2 s2 c2 V2 sn cn) (telA b p.n1 p.P2 V2 sn cn)
  let x := core3 b W sn cn p.N p.P2 p.q p.m p.D
  rAdd (cSel p.far t x.2) (cSel p.far (pNeg x.1) x.1)

variable {ν m r N S : ℝ} {p q : Pair}

theorem SCl.le {σ : ℝ} (h : SCl N m σ S) : S ≤ 376 / 1000 ∧ 0 ≤ S := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num

/-- `F + X`. -/
theorem quad_near (h : In0 m r) (n1 : ν < 1) (n2 : -1 ≤ ν) (hm : ν ^ 2 ≤ m) (hF : Wp (773 / 10000 * 2 ^ 47) (9 / 8) 91 p (incF m r))
    (hX : ∀ S, SCl ν m (Real.sin r ^ 2) S → Wp ((S + 601 / 10000) * 2 ^ 47) (9 / 8) 700 q (incX ν m r)) (F0 : incF m r ≠ 0) :
    Fin64 (rAdd p q).1 ∧ Fin64 (rAdd p q).2 ∧ |val (rAdd p q).1| ≤ 2 ^ 800 ∧ |val (rAdd p q).2| ≤ 2 ^ 800 ∧
      |val (rAdd p q).1 + val (rAdd p q).2 - incP ν m r| ≤ 437 / 1000 / 2 ^ 53 * incP ν m r ∧ |val (rAdd p q).2| ≤ 1 / 2 ^ 48 * incP ν m r := by
  have E := incP_F n1 h.toAng
  obtain ⟨u1, u2, u3⟩ := parts_dir h.toAng n1 hm
  have aF := abs_of_nonneg u3
  have P0 := (abs_nonneg _).trans u1
  have key : ∀ S, SCl ν m (Real.sin r ^ 2) S → 773 / 10000 * incF m r + (S + 601 / 10000) * |incX ν m r| + 1 / 2 ^ 38 * incP ν m r ≤ 437 / 1000 * incP ν m r →
      Fin64 (rAdd p q).1 ∧ Fin64 (rAdd p q).2 ∧ |val (rAdd p q).1| ≤ 2 ^ 800 ∧ |val (rAdd p q).2| ≤ 2 ^ 800 ∧
      |val (rAdd p q).1 + val (rAdd p q).2 - incP ν m r| ≤ 437 / 1000 / 2 ^ 53 * incP ν m r ∧ |val (rAdd p q).2| ≤ 1 / 2 ^ 48 * incP ν m r := fun S hS k => by
    have w := hX S hS
    obtain ⟨f1, f2, e, b1, b2⟩ := wp_sum (hF.mono le_rfl le_rfl (by norm_num : 91 ≤ 700)) w (by norm_num) (by have := hS.le.1; norm_num; linarith only [this]) (by norm_num) F0
    have B : |incF m r| + |incX ν m r| ≤ 2 ^ 701 := by
      refine (add_le_add (hF.hi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 91 ≤ 700))) w.hi).trans (le_of_eq ?_); ring
    have B2 : (3 : ℝ) * 2 ^ 701 ≤ 2 ^ 800 := by norm_num
    have M := add_nonneg (abs_nonneg (incF m r)) (abs_nonneg (incX ν m r))
    rw [← E] at e
    refine ⟨f1, f2, b1.trans (by linarith only [B, B2]), b2.trans (by linarith only [B, B2, M]), e.trans ?_, b2.trans ?_⟩
    · rw [aF]; norm_num at k ⊢; linarith only [k, u1, u2, P0]
    · rw [aF]; norm_num at u1 u2 ⊢; linarith only [u1, u2, P0]
  rcases le_total ν 0 with g | g
  · have X0 := abs_of_nonpos (incX_np h.toAng g)
    by_cases c : 499 / 10000 ≤ 1 - m * Real.sin r ^ 2
    · have := F_le h.toAng n2 g c
      exact key _ (.inl ⟨.inl g, rfl⟩) (by rw [X0]; norm_num at this ⊢; linarith only [this, E, u3])
    · exact key _ (.inr (.inr ⟨⟨.inl g, (not_le.1 c).le⟩, rfl⟩)) (by rw [X0]; norm_num at u2 ⊢; linarith only [u2, E, u3])
  · have X0 := incX_nn h.toAng g n1
    rcases le_total ν m with c | c
    · exact key _ (.inr (.inl ⟨⟨g, c⟩, rfl⟩)) (by rw [abs_of_nonneg X0]; norm_num; linarith only [X0, E, u3])
    · exact key _ (.inl ⟨.inr c, rfl⟩) (by rw [abs_of_nonneg X0]; norm_num; linarith only [X0, E, u3])

/-- `T - X`, `ν < 1`. -/
theorem quad_far (h : In0 m r) (n0 : ν ≠ 0) (n1 : ν < 1) (hN : m / ν < 1) (hm : m ≤ ν ^ 2)
    (hT : Wp (637 / 10000 * 2 ^ 47) (9 / 8) 317 p (incP ν m r + incX (m / ν) m r))
    (hX : ∀ S, SCl (m / ν) m (Real.sin r ^ 2) S → Wp ((S + 601 / 10000) * 2 ^ 47) (9 / 8) 700 q (incX (m / ν) m r)) (T0 : incP ν m r + incX (m / ν) m r ≠ 0) :
    Fin64 (rAdd p (pNeg q)).1 ∧ Fin64 (rAdd p (pNeg q)).2 ∧ |val (rAdd p (pNeg q)).1| ≤ 2 ^ 800 ∧ |val (rAdd p (pNeg q)).2| ≤ 2 ^ 800 ∧
      |val (rAdd p (pNeg q)).1 + val (rAdd p (pNeg q)).2 - incP ν m r| ≤ 437 / 1000 / 2 ^ 53 * incP ν m r ∧ |val (rAdd p (pNeg q)).2| ≤ 1 / 2 ^ 48 * incP ν m r := by
  have hb : ν * Real.sin r ^ 2 < 1 := by
    have a := Real.sin_sq_le_one r
    rcases le_total 0 ν with k | k
    · linarith only [mul_le_mul_of_nonneg_left a k, n1]
    · linarith only [mul_nonneg (neg_nonneg.2 k) (sq_nonneg (Real.sin r))]
  have u1 := parts_X h.toAng hb n0 hN hm
  have a1 := abs_le.1 u1
  have aT := abs_of_nonneg (show 0 ≤ incP ν m r + incX (m / ν) m r by linarith only [a1.1])
  have P0 := (abs_nonneg _).trans u1
  have key : ∀ S, SCl (m / ν) m (Real.sin r ^ 2) S → 637 / 10000 * (incP ν m r + incX (m / ν) m r) + (S + 601 / 10000) * |incX (m / ν) m r| + 1 / 2 ^ 38 * incP ν m r ≤ 437 / 1000 * incP ν m r →
      Fin64 (rAdd p (pNeg q)).1 ∧ Fin64 (rAdd p (pNeg q)).2 ∧ |val (rAdd p (pNeg q)).1| ≤ 2 ^ 800 ∧ |val (rAdd p (pNeg q)).2| ≤ 2 ^ 800 ∧
      |val (rAdd p (pNeg q)).1 + val (rAdd p (pNeg q)).2 - incP ν m r| ≤ 437 / 1000 / 2 ^ 53 * incP ν m r ∧ |val (rAdd p (pNeg q)).2| ≤ 1 / 2 ^ 48 * incP ν m r := fun S hS k => by
    have w := (hX S hS).neg
    obtain ⟨f1, f2, e, b1, b2⟩ := wp_sum (hT.mono le_rfl le_rfl (by norm_num : 317 ≤ 700)) w (by norm_num) (by have := hS.le.1; norm_num; linarith only [this]) (by norm_num) T0
    have B : |incP ν m r + incX (m / ν) m r| + |-incX (m / ν) m r| ≤ 2 ^ 701 := by
      refine (add_le_add (hT.hi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 317 ≤ 700))) w.hi).trans (le_of_eq ?_); ring
    have B2 : (3 : ℝ) * 2 ^ 701 ≤ 2 ^ 800 := by norm_num
    have M := add_nonneg (abs_nonneg (incP ν m r + incX (m / ν) m r)) (abs_nonneg (-incX (m / ν) m r))
    rw [add_neg_cancel_right] at e
    refine ⟨f1, f2, b1.trans (by linarith only [B, B2]), b2.trans (by linarith only [B, B2, M]), e.trans ?_, b2.trans ?_⟩
    · rw [aT, abs_neg]; norm_num at k ⊢; linarith only [k, u1, a1.2, P0]
    · rw [aT, abs_neg]; norm_num at u1 ⊢; linarith only [u1, a1.2, P0]
  rcases lt_or_gt_of_ne n0 with g | g
  · have N0 : m / ν ≤ 0 := div_nonpos_of_nonneg_of_nonpos h.m0 g.le
    have X0 := incX_np h.toAng N0
    exact key _ (.inl ⟨.inl N0, rfl⟩) (by rw [abs_of_nonpos X0] at u1 ⊢; norm_num; linarith only [X0, u1, P0])
  · have N0 : 0 ≤ m / ν := div_nonneg h.m0 g.le
    have X0 := incX_nn h.toAng N0 hN
    have mN : m ≤ m / ν := by rw [le_div_iff₀ g]; exact mul_le_of_le_one_right h.m0 n1.le
    by_cases c : 499 / 10000 ≤ 1 - m * Real.sin r ^ 2
    · have := X_le_P h.toAng g hb hN hm c
      exact key _ (.inl ⟨.inr mN, rfl⟩) (by rw [abs_of_nonneg X0]; norm_num at this ⊢; linarith only [this, P0, X0])
    · exact key _ (.inr (.inr ⟨⟨.inr mN, (not_le.1 c).le⟩, rfl⟩)) (by rw [abs_of_nonneg X0]; norm_num; linarith only [a1.2, P0, X0])

end Mathri.Special.Ellint3.F64
