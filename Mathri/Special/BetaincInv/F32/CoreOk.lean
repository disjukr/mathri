/-
The program for arguments in the domain is within an ulp (`core_ok`), whatever the start gives: the fast path by its check (`ub_ok`, `zb_ok`), the
slow one always (`cold_ok`).
-/
module

public import Mathri.Special.BetaincInv.F32.RunC
import Mathri.Special.BetaincInv.F32.Hot
import Mathri.Special.BetaincInv.F32.HotU
import Mathri.Special.BetaincReg.F32.Side
import Mathri.F64.Abs
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

section
variable {A B P Q : Binary64} {a b p : ℝ} {sw : Bool} {C : Binary32}

private theorem regU_ok (hA : Ar A a) (hB : Ar B b) (h : regU A B P Q = true) : 2 ≤ a ∧ 8 ≤ b := by
  obtain ⟨f2, v2⟩ := cN_val (n := 2) (by norm_num)
  obtain ⟨f8, v8⟩ := cN_val (n := 8) (by norm_num)
  push_cast at v2 v8
  unfold regU at h
  simp only [andb_iff] at h
  obtain ⟨h1, h2, -⟩ := h
  constructor
  · by_contra k
    rw [ite_eq_left ((lt_iff hA.f f2).2 (by rw [hA.v, v2]; exact not_le.1 k))] at h1
    exact Bool.false_ne_true h1
  · by_contra k
    rw [ite_eq_left ((lt_iff hB.f f8).2 (by rw [hB.v, v8]; exact not_le.1 k))] at h2
    exact Bool.false_ne_true h2

/-- The start `d` is 0 or not tiny. -/
private theorem d1_ok (n : Nms) (R : Binary64) (s : Prop) [Decidable s] :
    let D := if s then -d1M n A B P Q R else d1M n A B P Q R
    Fin64 D → val D = 0 ∨ 1 / 2 ^ 300 ≤ |val D| := by
  intro D fD
  obtain ⟨f0, v0⟩ := cN_val (n := 0) (by norm_num)
  obtain ⟨fw, vw⟩ := of_decodes (w := wDs) (q := 1 / 2 ^ 60) (by decide +kernel)
  have vw' : val (c64 wDs) = 1 / 2 ^ 60 := by rw [vw]; norm_num
  push_cast at v0
  have key : Fin64 (d1M n A B P Q R) → val (d1M n A B P Q R) = 0 ∨ 1 / 2 ^ 300 ≤ |val (d1M n A B P Q R)| := by
    unfold d1M
    by_cases h : ab (dsM n A B P Q R) < c64 wDs
    · rw [ite_eq_left h]; exact fun _ => .inl v0
    · rw [ite_eq_right h]; intro f
      rw [lt_iff (abs_fin f) fw, val_abs f, vw', not_lt] at h
      exact .inr (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h)
  by_cases h : s
  · have e : D = -d1M n A B P Q R := ite_eq_left h
    rw [e] at fD ⊢
    have f : Fin64 (d1M n A B P Q R) := by unfold Fin64 at fD ⊢; rwa [ExecFloat.Binary.isFinite_neg] at fD
    rw [val_neg f, neg_eq_zero, abs_neg]; exact key f
  · have e : D = d1M n A B P Q R := ite_eq_right h
    rw [e] at fD ⊢; exact key fD

theorem ress_ok (n : Nms) (f : Bool) (hA : Ar A a) (hB : Ar B b) (hP : PIn P Q p) (hC : SolS sw a b p C) :
    SolS sw a b p (ressF f (if regU A B P Q then stUF n A B P Q (A + B) else stLF n A B P Q (A + B)) A B P Q (A + B) sw C) := by
  have hR : Fin64 (A + B) ∧ val (A + B) = Model.roundAt fmt (a + b) := by
    have h1 := hA.hi
    have h2 := hB.hi
    have h3 := hA.pos
    have h4 := hB.pos
    have f := add_fin hA.f hB.f (by
      rw [hA.v, hB.v, abs_of_pos (add_pos h3 h4), show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
      have : (2 : ℝ) ^ 130 ≤ 2 ^ 1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [h1, h2, this])
    exact ⟨f, by rw [add_val f, hA.v, hB.v]⟩
  by_cases h : regU A B P Q = true
  · obtain ⟨a2, b8⟩ := regU_ok hA hB h
    rw [ite_eq_left h]
    unfold ressF stUF restF
    simp only
    set D := if P < Q then -d1M n A B P Q (A + B) else d1M n A B P Q (A + B) with hD
    by_cases u : uokF A B D (A + B) = true
    · rw [ite_eq_left u]
      exact ub_ok f hA hB hP hR b8 sw hC (d1_ok n (A + B) (P < Q)) u
    · rw [ite_eq_right u]
      exact zb_ok f hA hB hP hR _ _ _ false sw hC fun k => absurd (show a < 2 from k) (not_lt.2 a2)
  · rw [ite_eq_right h]
    unfold ressF stLF restF
    simp only
    rw [ite_eq_right Bool.false_ne_true]
    refine zb_ok f hA hB hP hR _ _ _ (ukM A B P Q) sw hC fun k => ite_eq_left ?_
    obtain ⟨f2, v2⟩ := cN_val (n := 2) (by norm_num)
    push_cast at v2
    cases hu : ukM A B P Q <;> rw [hu] at k
    · exact (lt_iff hA.f f2).2 (by rw [hA.v, v2]; exact k)
    · exact (lt_iff hB.f f2).2 (by rw [hB.v, v2]; exact k)

end

/-- **The program is within an ulp of the root.** -/
theorem core_ok (n : Nms) (f : Bool) {A B P Q : Binary64} {a b p : ℝ} (hA : Ar A a) (hB : Ar B b) (hP : PIn P Q p) :
    Sol a b p (coreF n f A B P Q) := by
  have hC := cold_ok f hA hB hP
  unfold coreF
  simp only
  cases decide (B < A)
  · exact ress_ok (sw := false) n f hA hB hP hC
  · have e : ∀ y, SolS true b a (1 - p) y = Sol a b p y := fun y => by
      change Sol a b (1 - (1 - p)) y = _; rw [sub_sub_cancel]
    have := ress_ok (sw := true) n f hB hA hP.symm (C := coldF f A B P Q) (by rw [e]; exact hC)
    rw [e] at this
    exact this

end Mathri.Special.BetaincInv.F32
