/-
The integral from the first state in pairs (`cInit_ok`), by two steps in all (`cjTail_two`) or by six (`cjSix_ok`).
-/
module

public import Mathri.Special.CompEllint3.F64.Tail
public import Mathri.Special.CompEllint3.F64.Pair
public import Mathri.Special.Real.CelRun
import Mathri.Special.F64.EllInit
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {κ R c : ℝ} {j : ℕ} {v : CVars} {s : CS}

/-- The sizes of `CS.Run`. -/
theorem run_mid (h : s.Run R c j) (c1 : 1 ≤ c) (c2 : c ≤ 3 / 2) (hj : j ≤ 8) : SMid s := by
  have a0 := h.a0
  have b0 := h.b0
  have P0 := h.pP c1
  have A0 := h.pA
  have b1 := h.b1
  have ab := h.ab
  have a1 := h.a1
  have P1 : s.P ≤ 3 / 2 := by
    have := mul_le_mul c2 a1 a0.le (by norm_num); linarith only [this, h.hi]
  have bP : s.b ≤ 3 / 2 * s.P := by have := mul_le_mul_of_nonneg_right c2 P0.le; linarith only [this, h.lo]
  have Pa : s.P ≤ 3 / 2 * s.a := by have := mul_le_mul_of_nonneg_right c2 a0.le; linarith only [this, h.hi]
  have Al : 1 / 2 ^ 8 ≤ s.A := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hj)).trans h.A0
  have Ah : s.A ≤ 2 ^ 8 := h.A1.trans (pow_le_pow_right₀ (by norm_num) hj)
  have Wl : 1 / 2 ^ 38 ≤ s.W := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))).trans h.W0
  have E := (abs_le.1 h.def').2
  have WP : s.W ≤ 2 * s.A * s.P := by unfold CS.E at E; linarith only [E]
  have PA : s.P * s.A ≤ 3 / 2 * 2 ^ 8 := mul_le_mul P1 Ah A0.le (by norm_num)
  have gl : 1 / 2 ^ 15 ≤ s.g := by
    unfold CS.g; rw [le_div_iff₀ P0]
    have := mul_le_mul_of_nonneg_left b1 a0.le
    linarith only [this, Pa, a0]
  have gh : s.g ≤ 3 / 2 := by
    unfold CS.g; rw [div_le_iff₀ P0]
    have := mul_le_mul a1 bP b0.le (by norm_num); linarith only [this]
  refine { a := ⟨?_, ?_⟩, b := ⟨?_, ?_⟩, P := ⟨?_, ?_⟩, A := ⟨?_, ?_⟩, W := ⟨?_, ?_⟩, g := ⟨?_, ?_⟩, w := ⟨?_, ?_⟩, t := ⟨?_, ?_⟩ }
  · norm_num at b1 ⊢; linarith only [b1, ab]
  · norm_num; linarith only [a1]
  · norm_num at b1 ⊢; linarith only [b1]
  · norm_num; linarith only [a1, ab]
  · norm_num at b1 ⊢; linarith only [b1, bP]
  · norm_num; linarith only [P1]
  · norm_num at Al ⊢; linarith only [Al]
  · norm_num at Ah ⊢; linarith only [Ah]
  · norm_num at Wl ⊢; linarith only [Wl]
  · norm_num at PA ⊢; linarith only [PA, WP]
  · norm_num at gl ⊢; linarith only [gl]
  · norm_num; linarith only [gh]
  · rw [le_div_iff₀ P0]; norm_num at Wl ⊢; linarith only [Wl, P1]
  · rw [div_le_iff₀ P0]
    have := mul_le_mul_of_nonneg_right Ah P0.le
    norm_num at this ⊢; linarith only [this, WP, P0]
  · refine le_trans ?_ (mul_le_mul Al gl (by positivity) A0.le); norm_num
  · refine (mul_le_mul Ah gh (by linarith only [gl, (by positivity : (0 : ℝ) < 1 / 2 ^ 15)]) (by positivity)).trans ?_; norm_num

/-- **Two steps in all.** -/
theorem cjTail_two (b : Bool) (h : v.Ok (2 ^ 20) s) (r : s.Run 5793 (14143 / 10000) 1) (hδ : s.a ≤ (1 + 489 / 10000) * s.b)
    (G : s.next.Gap (1 + 286 / 1000000) (161 / 10000) (673 / 10000)) :
    Wp (487 / 1000 / 2 ^ 53 * 2 ^ 100) (9 / 8) 83 (cjTail b v) s.J := by
  have r' := r.next (R' := 3807 / 100) (c' := 14142 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (cjTail_ok b h (by norm_num) (by norm_num) (run_mid r (by norm_num) (by norm_num) (by norm_num)) (run_mid r' (by norm_num) (by norm_num) (by norm_num)).toSBox
    r.ab hδ (by norm_num) (by norm_num) G (by norm_num) (by norm_num)).mono (by norm_num) le_rfl le_rfl

/-- **Six steps.** -/
theorem cjSix_ok (b : Bool) (h : v.Ok (2 ^ 20) s) (r : s.Run 5793 (14143 / 10000) 1) :
    Wp (29 / 1000 / 2 ^ 53 * 2 ^ 100) (9 / 8) 83 (cjSix b v) s.J := by
  obtain ⟨r2, r3, r4, r5, r6, G⟩ := cel_slow r
  have m1 := run_mid r (by norm_num) (by norm_num) (by norm_num)
  have m2 := run_mid r2 (by norm_num) (by norm_num) (by norm_num)
  have m3 := run_mid r3 (by norm_num) (by norm_num) (by norm_num)
  have m4 := run_mid r4 (by norm_num) (by norm_num) (by norm_num)
  have m5 := run_mid r5 (by norm_num) (by norm_num) (by norm_num)
  have m6 := run_mid r6 (by norm_num) (by norm_num) (by norm_num)
  have h2 := cjStep_ok b h (by norm_num) (by norm_num) m1 m2.toSBox
  have h3 := cjStep_ok b h2 (by norm_num) (by norm_num) m2 m3.toSBox
  have h4 := cjStep_ok b h3 (by norm_num) (by norm_num) m3 m4.toSBox
  have h5 := cjStep_ok b h4 (by norm_num) (by norm_num) m4 m5.toSBox
  have G' : s.next.next.next.next.next.Gap (1 + 286 / 1000000) (161 / 10000) (33 / 10000) := G.weak (by norm_num) (by norm_num)
  have T := cjTail_ok b h5 (by norm_num) (by norm_num) m5 m6.toSBox r5.ab (δ := 312 / 100000) (r5.gap.trans (le_of_eq (by norm_num))) (by norm_num) (by norm_num) G'
    (by norm_num) (by norm_num)
  have J : s.next.next.next.next.J = s.J := by
    rw [CS.next_J (r4.ok (by norm_num)), CS.next_J (r3.ok (by norm_num)), CS.next_J (r2.ok (by norm_num)), CS.next_J (r.ok (by norm_num))]
  rw [J] at T
  exact T.mono (by norm_num) le_rfl le_rfl

end Mathri.Special.CompEllint3.F64
