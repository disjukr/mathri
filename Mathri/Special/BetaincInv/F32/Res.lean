/-
The slow path's comparison (`resC`): the sign of `p - I_z(a, b)` by the step of the fast path at a point `z`. It may be wrong only with the root
within `1.45·2^-26` of `z`, relatively (`res_ok`).
-/
module

public import Mathri.Special.BetaincInv.F32.Eps
public import Mathri.Special.BetaincInv.F32.Pt
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.BetaincReg.F32.Far
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.Special.BetaincInv.F32.Sgn
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open FloatLib.Numerics (betainc betainc_pos)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- Does the uniform form serve at `Z`. -/
def runi (A B D Z : Binary64) : Bool :=
  if (if A < B then A else B) < cN 8 then false else if s0F A B Z < c64 w3 * ExecFloat.Binary.abs D then false else true

/-- A number of the sign of `p - I_Z(a, b)`, `V = p`, `W = 1 - p`. -/
def resC (f : Bool) (A B V W Z : Binary64) : Binary64 :=
  let Y := cN 1 - Z
  let D := lamF A B Z
  let R := A + B
  if runi A B D Z then
    let u := ge0 D
    let U := uuF f A B D (s0F A B Z) (if u then W else V)
    if u then -U else U
  else
    let u := sideIF A B Z Y R D
    let A1 := if u then B else A
    let B1 := if u then A else B
    let V1 := if u then W else V
    let W1 := if u then V else W
    let U := atU f A1 B1 (if u then Y else Z) (if u then Z else Y) (if u then -D else D) R V1 (kF A1 B1 V1 W1)
    if u then -U else U

section
variable {a b p x X : ℝ} {Z W D : Binary64}
variable {A B V : Binary64} {z : ℝ}

theorem runi_iff (hA : Ar A a) (hB : Ar B b) :
    runi A B D Z = true ↔ 8 ≤ a ∧ 8 ≤ b ∧ ¬ s0F A B Z < c64 w3 * ExecFloat.Binary.abs D := by
  obtain ⟨f8, v8⟩ := cN_val (n := 8) (by norm_num)
  push_cast at v8
  have L8 : (if A < B then A else B) < cN 8 ↔ ¬(8 ≤ a ∧ 8 ≤ b) := by
    have LAB := lt_iff hA.f hB.f
    rw [hA.v, hB.v] at LAB
    by_cases c : A < B
    · rw [ite_eq_left c, lt_iff hA.f f8, hA.v, v8]
      have := LAB.1 c
      exact ⟨fun h h' => absurd h'.1 (not_le.2 h), fun h => not_le.1 fun h' => h ⟨h', by linarith only [h', this]⟩⟩
    · rw [ite_eq_right c, lt_iff hB.f f8, hB.v, v8]
      have := not_lt.1 fun h => c (LAB.2 h)
      exact ⟨fun h h' => absurd h'.2 (not_le.2 h), fun h => not_le.1 fun h' => h ⟨by linarith only [h', this], h'⟩⟩
  unfold runi
  by_cases c1 : (if A < B then A else B) < cN 8
  · rw [ite_eq_left c1]
    exact ⟨fun h => absurd h (by decide), fun h => absurd ⟨h.1, h.2.1⟩ (L8.1 c1)⟩
  · have := not_not.1 fun h => c1 (L8.2 h)
    rw [ite_eq_right c1]
    by_cases c2 : s0F A B Z < c64 w3 * ExecFloat.Binary.abs D
    · rw [ite_eq_left c2]
      exact ⟨fun h => absurd h (by decide), fun h => absurd c2 h.2.2⟩
    · rw [ite_eq_right c2]
      exact ⟨fun _ => ⟨this.1, this.2, c2⟩, fun _ => rfl⟩

/-- The uniform form at a point that passed the test. -/
theorem Zp.uin (hZ : Zp Z z) (hA : Ar A a) (hB : Ar B b) (a8 : 8 ≤ a) (b8 : 8 ≤ b) (c : ¬ s0F A B Z < c64 w3 * ExecFloat.Binary.abs (lamF A B Z)) :
    UIn A B (lamF A B Z) (s0F A B Z) a b z := by
  obtain ⟨P, z0⟩ := hZ.at hA hB (R := A + B) (by
    have a1 := hA.hi
    have b1 := hB.hi
    have := add_fin hA.f hB.f (big (by rw [hA.v, hB.v, abs_of_pos (add_pos hA.pos hB.pos)]; norm_num at a1 b1 ⊢; linarith only [a1, b1]))
    exact ⟨this, by rw [add_val this, hA.v, hB.v]⟩)
  have G := hZ.grid hA hB
  have S := hZ.s hA hB
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 300) := by
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t400 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 54 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have zp : 0 < z := lt_of_lt_of_le (by positivity) hZ.lo
  have yp : 0 < 1 - z := lt_of_lt_of_le (by norm_num) hZ.y0
  have ap := hA.pos
  have bp := hB.pos
  have a1 := hA.hi
  have b1 := hB.hi
  obtain ⟨fD, kD⟩ := P.D
  generalize lamF A B Z = D at *
  generalize s0F A B Z = S0 at *
  set d := (a + b) * z - a with hd
  have p1 := mul_pos zp bp
  have p2 := mul_pos ap yp
  have kd : d = 0 ∨ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 54 * |d| := G.imp id fun g => t1000.trans (mul_le_mul t400 g (by positivity) (by positivity))
  refine { A := ⟨hA.f, hA.v⟩, B := ⟨hB.f, hB.v⟩, S := S.mono (by norm_num) le_rfl, a8 := a8, a1 := a1, b8 := b8, b1 := b1, x0 := zp, x1 := by linarith only [yp], D := ?_, h3 := ?_ }
  · refine ⟨fD, G.imp (fun h => ⟨h, z0 h⟩) fun g => ⟨g, ?_⟩⟩
    have := t1000.trans (mul_le_mul t400 g (by positivity) (by positivity))
    generalize (1 : ℝ) / 2 ^ 1000 = t at *
    norm_num at this kD ⊢; linarith only [this, kD, abs_nonneg d]
  · rcases kd with h | k4
    · rw [← hd, h, abs_zero, mul_zero]; linarith only [p1, p2]
    · obtain ⟨f3, v3⟩ := of_decodes (w := w3) (q := 3 + 1 / 2 ^ 20) (by decide +kernel)
      have v3' : val (c64 w3) = 3 + 1 / 2 ^ 20 := by rw [v3]; norm_num
      have va : Fin64 (ExecFloat.Binary.abs D) ∧ val (ExecFloat.Binary.abs D) = |val D| := ⟨abs_fin fD, val_abs fD⟩
      have dM : |d| ≤ 2 ^ 130 := by
        have k1 := mul_pos (add_pos ap bp) zp
        have k2 := mul_pos (add_pos ap bp) yp
        rw [abs_le]; norm_num at a1 b1 ⊢; constructor <;> linarith only [k1, k2, a1, b1, ap, bp, hd]
      have t1 := abs_sub_abs_le_abs_sub (val D) d
      have t2 := abs_sub_abs_le_abs_sub d (val D)
      rw [abs_sub_comm d (val D)] at t2
      have b2 : |val (c64 w3) * val (ExecFloat.Binary.abs D)| = (3 + 1 / 2 ^ 20) * |val D| := by
        rw [v3', va.2, abs_mul, abs_abs, abs_of_pos (by norm_num)]
      have fW := mul_fin f3 va.1 (big (by
        rw [b2]; generalize (1 : ℝ) / 2 ^ 1000 = t at *; norm_num at t1 kD k4 dM ⊢; linarith only [t1, kD, k4, dM]))
      have kW := rn64 (val (c64 w3) * val (ExecFloat.Binary.abs D))
      rw [b2, ← mul_val fW, v3', va.2] at kW
      rw [lt_iff S.1 fW, not_lt] at c
      have k1 := (abs_le.1 kW).1
      have k3 := (abs_le.1 S.2.2).2
      have k5 := abs_nonneg d
      by_contra hh
      rw [not_le] at hh
      generalize (1 : ℝ) / 2 ^ 1000 = t at *
      norm_num at k1 k3 k4 kD
      linarith only [k1, k3, k4, k5, c, hh, t2, kD, p1, p2]

/-- **The comparison.** -/
theorem res_ok (f : Bool) (hZ : Zp Z z) (hA : Ar A a) (hB : Ar B b) (hP : PIn V W p) (r : Root a b p X) :
    (resC f A B V W Z < cN 0 → X ≤ z * (1 + 3 / 2 / 2 ^ 26)) ∧ (¬ resC f A B V W Z < cN 0 → z * (1 - 3 / 2 / 2 ^ 26) ≤ X) := by
  have zp : 0 < z := lt_of_lt_of_le (by positivity) hZ.lo
  have yp : 0 < 1 - z := lt_of_lt_of_le (by norm_num) hZ.y0
  have z1 : z < 1 := by linarith only [yp]
  have ap := hA.pos
  have bp := hB.pos
  have hR : Fin64 (A + B) ∧ val (A + B) = Model.roundAt fmt (a + b) := by
    have a1 := hA.hi
    have b1 := hB.hi
    have := add_fin hA.f hB.f (big (by rw [hA.v, hB.v, abs_of_pos (add_pos hA.pos hB.pos)]; norm_num at a1 b1 ⊢; linarith only [a1, b1]))
    exact ⟨this, by rw [add_val this, hA.v, hB.v]⟩
  have le : Le z X → X ≤ z * (1 + 3 / 2 / 2 ^ 26) := fun h => h.elim (fun h => h.trans (by linarith only [zp])) fun h => (h.bd zp z1).2
  have ge : Ge z X → z * (1 - 3 / 2 / 2 ^ 26) ≤ X := fun h => h.elim (fun h => le_trans (by linarith only [zp]) h) fun h => (h.bd zp z1).1
  suffices h : (resC f A B V W Z < cN 0 → Le z X) ∧ (¬ resC f A B V W Z < cN 0 → Ge z X) from ⟨fun c => le (h.1 c), fun c => ge (h.2 c)⟩
  have PT := (hZ.at hA hB hR).1
  have r' := r.symm ap bp
  unfold resC
  simp only
  by_cases hu : runi A B (lamF A B Z) Z = true
  · rw [ite_eq_left hu]
    obtain ⟨a8, b8, c⟩ := (runi_iff hA hB).1 hu
    obtain ⟨E1, E2⟩ := uni_ep f hA hB (hZ.uin hA hB a8 b8 c) ((PT.XY.nr PT.x0).mono (by norm_num) le_rfl) ((PT.XY.symm.nr PT.y0).mono (by norm_num) le_rfl) PT.nR PT.D.2 hP
    cases h : ge0 (lamF A B Z) <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · obtain ⟨s1, s2, -, -⟩ := (E2 h).sgn r; exact ⟨s1, s2⟩
    · obtain ⟨-, -, s1, s2⟩ := (E1 h).sgn r'
      exact ⟨fun c => (s1 c).symm zp z1, fun c => (s2 c).symm zp z1⟩
  · rw [ite_eq_right hu]
    have hc : 8 ≤ a → 8 ≤ b → s0F A B Z < c64 w3 * ExecFloat.Binary.abs (lamF A B Z) := fun a8 b8 =>
      not_not.1 fun c => hu ((runi_iff hA hB).2 ⟨a8, b8, c⟩)
    have S := hZ.side hA hB hR hc
    cases h : sideIF A B Z (cN 1 - Z) (A + B) (lamF A B Z) <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · obtain ⟨s1, s2, -, -⟩ := (at_ep f PT hP (S.2 h) fun _ => rfl).sgn r; exact ⟨s1, s2⟩
    · obtain ⟨-, -, s1, s2⟩ := (at_ep f PT.symm hP.symm (S.1 h) fun _ => rfl).sgn r'
      exact ⟨fun c => (s1 c).symm zp z1, fun c => (s2 c).symm zp z1⟩
end

end Mathri.Special.BetaincInv.F32
