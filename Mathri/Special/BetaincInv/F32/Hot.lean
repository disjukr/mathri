/-
The fast path by the small form or the fraction from any start (`zb_ok`).
-/
module

public import Mathri.Special.BetaincInv.F32.Fin
public import Mathri.Special.BetaincInv.F32.Pt
import Mathri.Special.BetaincInv.F32.Zf
import Mathri.Special.BetaincInv.F32.Eps
import Mathri.Special.BetaincReg.F32.Side
import Mathri.F32.EFT
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open FloatLib.Numerics (betainc betainc_pos)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

section
variable {A B P Q R Z V W K U G : Binary64} {a b p z x : ℝ}

/-- The sign of the step is that of `log p - log I` once it is above the errors. -/
theorem Evl.neg {L g : ℝ} (h : Evl U G L g) (g0 : 0 < g) (hU : U < c64 wm20) : L < 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := wm20) (q := -(1 / 2 ^ 20)) (by decide +kernel)
  rcases h with ⟨e, -⟩ | ⟨fU, -, k, -⟩
  · rw [e] at hU; exact absurd hU (by decide +kernel)
  · rw [lt_iff fU f, v] at hU
    by_contra c
    have q : 0 ≤ L / g := div_nonneg (not_lt.1 c) g0.le
    rw [abs_of_nonneg q] at k
    have := (abs_le.1 (k.trans (add_le_add (min_le_left _ _) le_rfl))).1
    norm_num at this hU; linarith only [this, hU, q]

theorem Evl.pos {L g : ℝ} (h : Evl U G L g) (g0 : 0 < g) (hU : -U < c64 wm20) : 0 < L := by
  obtain ⟨f, v⟩ := of_decodes (w := wm20) (q := -(1 / 2 ^ 20)) (by decide +kernel)
  rcases h with ⟨-, e⟩ | ⟨fU, -, k, -⟩
  · exact e
  · rw [lt_iff (neg_fin fU) f, v, val_neg fU] at hU
    by_contra c
    have q : L / g ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 c) g0.le
    rw [abs_of_nonpos q] at k
    have := (abs_le.1 (k.trans (add_le_add (min_le_left _ _) le_rfl))).2
    norm_num at this hU; linarith only [this, hU, q]

/-- A root below `2^-149`: 0 and 1. -/
theorem tiny_both {X : ℝ} (r : Root a b p X) (h : X ≤ 1 / 2 ^ 149) : Both a b p (rndF (cN 0)) (rndF (cN 1)) := by
  obtain ⟨f0, v0⟩ := cN_val (n := 0) (by norm_num)
  obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
  push_cast at v0 v1
  obtain ⟨g0, w0⟩ := rnd_spec f0 (by rw [v0]; norm_num)
  obtain ⟨g1, w1⟩ := rnd_spec f1 (by rw [v1]; norm_num)
  rw [v0, F32.roundAt_of_onGrid F32.onGrid_zero] at w0
  rw [v1, F32.roundAt_of_onGrid (by simpa using F32.onGrid_of_int 1 0 (by norm_num) (by norm_num))] at w1
  have u : ∀ v : ℝ, 1 / 2 ^ 149 ≤ F32.ulp v := fun v => by
    obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
    rw [hu, show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) hc
  have r0 := r.1
  refine ⟨X, r, ⟨g0, ?_⟩, ⟨g1, ?_⟩⟩
  · rw [w0, zero_sub, abs_neg, abs_of_pos r0, zpow_zero, one_mul]; exact h.trans (u _)
  · rw [w1, sub_sub_cancel, abs_of_pos r0, zpow_zero, one_mul]; exact h.trans (u _)

/-- **The point on its side**, `up` for the second. -/
theorem side_ep (f : Bool) (hZ : Zp Z z) (hA : Ar A a) (hB : Ar B b) (hP : PIn V W p) (hR : Fin64 R ∧ val R = Model.roundAt fmt (a + b))
    (hc : 8 ≤ a → 8 ≤ b → s0F A B Z < c64 w3 * ExecFloat.Binary.abs (lamF A B Z)) (up : Bool) (hu : sideIF A B Z (cN 1 - Z) R (lamF A B Z) = up)
    (hK : (if up then b else a) < 2 → K = kF (if up then B else A) (if up then A else B) (if up then W else V) (if up then V else W)) :
    let A1 := if up then B else A
    let B1 := if up then A else B
    let Z1 := if up then cN 1 - Z else Z
    let W1 := if up then Z else cN 1 - Z
    let D1 := if up then -lamF A B Z else lamF A B Z
    let U := atU f A1 B1 Z1 W1 D1 R (if up then W else V) K
    Ep U (atG f A1 B1 Z1 W1 D1 R) Z1 W1 D1 R (if up then b else a) (if up then a else b) (if up then 1 - p else p) (if up then 1 - z else z) ∧
    (¬ c64 w149 < Z → (if up then -U else U) < c64 wm20 →
      Both (if up then b else a) (if up then a else b) (if up then 1 - p else p) (rndF (if up then cN 1 else cN 0)) (rndF (if up then cN 0 else cN 1))) := by
  have PT := (hZ.at hA hB hR).1
  have S := hZ.side hA hB hR hc
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) hZ.lo
  have z1 : z < 1 := by linarith only [hZ.hi]
  have ap := hA.pos
  have bp := hB.pos
  have small : ¬ c64 w149 < Z → z ≤ 1 / 2 ^ 149 := fun h => by
    rw [lt_iff w149_val.1 hZ.f, w149_val.2, hZ.v] at h; exact not_lt.1 h
  cases up
  · simp only [Bool.false_eq_true, ite_false] at hK ⊢
    have E := at_ep f PT hP (S.2 hu) hK
    refine ⟨E, fun h1 h2 => ?_⟩
    obtain ⟨X, r⟩ := Root.exists ap bp hP.p0 hP.p1
    have L := E.E.neg (lt_of_lt_of_le (by positivity) E.g) h2
    have i0 := betainc_pos ap bp z0 z1.le
    have : p < betainc a b z := (Real.log_lt_log_iff hP.p0 i0).1 (by linarith only [L])
    exact tiny_both r (((r.lt ap bp z0 z1).1.2 this).le.trans (small h1))
  · simp only [ite_true] at hK ⊢
    have E := at_ep f PT.symm hP.symm (S.1 hu) hK
    refine ⟨E, fun h1 h2 => ?_⟩
    obtain ⟨X, r⟩ := Root.exists bp ap hP.symm.p0 hP.symm.p1
    have L := E.E.pos (lt_of_lt_of_le (by positivity) E.g) h2
    have y0 : 0 < 1 - z := by linarith only [z1]
    have y1 : 1 - z < 1 := by linarith only [z0]
    have i0 := betainc_pos bp ap y0 y1.le
    have : betainc b a (1 - z) < 1 - p := (Real.log_lt_log_iff i0 hP.symm.p0).1 (by linarith only [L])
    have k := (r.lt bp ap y0 y1).2.2 this
    have r' := r.symm bp ap
    have e : 1 - (1 - p) = p := by ring
    rw [e] at r'
    exact (tiny_both r' (by linarith only [k, small h1])).symm ap bp

private theorem iteX {α : Sort*} (r s : Bool) (x y : α) :
    (if s then (if r then x else y) else (if r then y else x)) = if xor r s then y else x := by cases r <;> cases s <;> rfl
private theorem iteP (r s : Bool) (p : ℝ) : (if s then 1 - (if r then 1 - p else p) else (if r then 1 - p else p)) = if xor r s then 1 - p else p := by
  cases r <;> cases s <;> simp

/-- **By the small form or the fraction.** -/
theorem zb_ok (f : Bool) (hA : Ar A a) (hB : Ar B b) (hP : PIn P Q p) (hR : Fin64 R ∧ val R = Model.roundAt fmt (a + b)) (X Y K0 : Binary64) (uk sw : Bool)
    {C : Binary32} (hC : SolS sw a b p C)
    (hK : (if uk then b else a) < 2 → K0 = kF (if uk then B else A) (if uk then A else B) (if uk then Q else P) (if uk then P else Q)) :
    SolS sw a b p (zbF f A B P Q R X Y K0 uk sw C) := by
  have ap := hA.pos
  have bp := hB.pos
  obtain ⟨f8, v8⟩ := cN_val (n := 8) (by norm_num)
  push_cast at v8
  unfold zbF
  simp only
  set big := decide (c64 wHalf < X) with hbig
  generalize hZe : zF X Y = Z
  generalize hu : sideIF (if big then B else A) (if big then A else B) Z (cN 1 - Z) R (lamF (if big then B else A) (if big then A else B) Z) = up
  generalize hok : andb (if c64 wHalf < Z then false else true) (orb (decide (A < cN 8))
    (decide (s0F (if big then B else A) (if big then A else B) Z < c64 w3 * ab (lamF (if big then B else A) (if big then A else B) Z)))) = ok
  have key : ok = true → Zp Z (val Z) ∧ (8 ≤ a → 8 ≤ b → s0F (if big then B else A) (if big then A else B) Z <
      c64 w3 * ab (lamF (if big then B else A) (if big then A else B) Z)) := fun h => by
    rw [← hok, andb_iff, orb_iff, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, fun a8 _ => h2.resolve_left fun c => ?_⟩
    · have : ¬ c64 wHalf < Z := fun c => by rw [ite_eq_left c] at h1; exact absurd h1 (by decide)
      rw [← hZe] at this ⊢; exact zF_ok this
    · rw [lt_iff hA.f f8, hA.v, v8] at c; exact absurd c (not_lt.2 a8)
  have SE := fun (k1 : Zp Z (val Z)) (k2 : 8 ≤ a → 8 ≤ b → s0F (if big then B else A) (if big then A else B) Z <
      c64 w3 * ab (lamF (if big then B else A) (if big then A else B) Z)) => by
    have T := side_ep (K := if xor (xor big up) uk then kF (if xor big up then B else A) (if xor big up then A else B) (if xor big up then Q else P)
      (if xor big up then P else Q) else K0) f (z := val Z) (A := if big then B else A) (B := if big then A else B) (a := if big then b else a)
      (b := if big then a else b) (p := if big then 1 - p else p) (V := if big then Q else P) (W := if big then P else Q) (R := R) k1
      (by cases big <;> assumption) (by cases big <;> assumption) (by cases big; exacts [hP, hP.symm])
      (by cases big; exacts [hR, by rw [ite_eq_left rfl, ite_eq_left rfl, add_comm]; exact hR])
      (by revert k2; generalize big = β; cases β; exacts [id, fun k h1 h2 => k h2 h1]) up hu
      (by
        revert hK
        generalize big = β
        cases β <;> cases up <;> cases uk <;> simp)
    simp only [iteX, iteP] at T
    exact T
  rw [← solS_xor (xor big up) sw]
  refine fin_ok (x := if up then 1 - val Z else val Z) (by split_ifs <;> assumption) (by split_ifs <;> assumption) _ _ _ _ ((solS_xor _ _).2 hC) (fun h => ?_) (fun h => ?_)
  · obtain ⟨k1, k2⟩ := key h
    exact (SE k1 k2).1
  · rw [andb_iff, andb_iff, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨k1, k2⟩ := key h1
    have : ¬ c64 w149 < Z := fun c => by rw [ite_eq_left c] at h2; exact absurd h2 (by decide)
    exact (SE k1 k2).2 this h3
end

end Mathri.Special.BetaincInv.F32
