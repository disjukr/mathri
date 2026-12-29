/-
**The end of the integral** (`cjTail_ok`): from a state in pairs, one step before the last, the integral as a pair, within
`((6.88ρ + 0.4δ)·2^-53 + 2^-61)` relatively, with `|W - P A| ≤ ρ P A` after the step and `a ≤ (1 + δ) b` before it.
-/
module

public import Mathri.Special.CompEllint3.F64.TailD
import Mathri.Special.Real.AgmIntegralE
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {κ δ ρ A V : ℝ} {v : CVars} {s : CS}

/-- `A (1 + V)` as a pair, `V` a double. -/
theorem addD_ok {p : Pair} {d : Binary64} (hA : Wq κ 4 p A) (hk : κ ≤ 2 ^ 34) (MA : Mid 40 A)
    (D : Nd d A V (61 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 64)) (Vb : |V| ≤ 52 / 100 * ρ) (r0 : 0 ≤ ρ) (r1 : ρ ≤ 7 / 100) :
    Wp ((688 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 63) * 2 ^ 100) (9 / 8) 41 (pF2 p.1 (p.2 + d)) (A * (1 + V)) := by
  have A0 := MA.pos
  have V' := abs_le.1 Vb
  have de := D.err
  have df := D.fin
  have c1 : κ / 2 ^ 100 ≤ 1 / 2 ^ 66 := by rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; exact hk
  have aA := abs_of_pos A0
  have e1 := hA.err.trans (mul_le_mul_of_nonneg_right c1 (abs_nonneg _))
  have e2 := hA.ln
  rw [aA] at e1 e2
  have e3 : |val d| ≤ (52 / 100 * ρ + 1 / 2 ^ 50) * A := by
    have a := abs_sub_abs_le_abs_sub (val d) (A * V)
    rw [abs_mul, aA] at a
    have c := mul_le_mul_of_nonneg_left Vb A0.le
    have f := mul_le_mul_of_nonneg_right (by norm_num; linarith only [r1] : 61 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 64 ≤ 1 / 2 ^ 50) A0.le
    linarith only [a, c, f, de]
  have e4 : |val p.2 + val d| ≤ (52 / 100 * ρ + 1 / 2 ^ 49) * A := by
    have := abs_add_le (val p.2) (val d)
    linarith only [this, e2, e3, A0]
  have MA1 := MA.1
  have MA2 := MA.2
  obtain ⟨fs, -, es⟩ := op_add hA.fl df (e4.trans (by
    have := mul_le_mul_of_nonneg_right (by linarith only [r1] : 52 / 100 * ρ + 1 / 2 ^ 49 ≤ 1) A0.le
    linarith only [this, MA2, (by norm_num : (2 : ℝ) ^ 40 ≤ 2 ^ 1000)]))
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * A := by linarith only [MA1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 40))]
  have X0 : 96 / 100 * A ≤ A * (1 + V) := by
    have := mul_le_mul_of_nonneg_left (by linarith only [V'.1, r1] : 96 / 100 ≤ 1 + V) A0.le; linarith only [this]
  have X1 : A * (1 + V) ≤ 104 / 100 * A := by
    have := mul_le_mul_of_nonneg_left (by linarith only [V'.2, r1] : 1 + V ≤ 104 / 100) A0.le; linarith only [this]
  have es' : |val (p.2 + d) - (val p.2 + val d)| ≤ (52 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 101) * A := by
    refine es.trans ?_
    have := mul_le_mul_of_nonneg_left e4 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    norm_num at t this ⊢; linarith only [this, t, A0]
  refine wp_wide hA.fh fs (by linarith only [X0, A0])
    (by norm_num at MA1 ⊢; linarith only [X0, MA1]) (by norm_num at MA2 ⊢; linarith only [X1, MA2]) (by norm_num) (by
      have a := abs_sub_abs_le_abs_sub (val (p.2 + d)) (val p.2 + val d)
      have c := mul_le_mul_of_nonneg_right (by linarith only [r1] : 52 / 100 * ρ + 1 / 2 ^ 49 ≤ 5 / 100) A0.le
      have f := mul_le_mul_of_nonneg_right (by norm_num; linarith only [r1] : 52 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 101 ≤ 1 / 100) A0.le
      linarith only [a, c, f, es', e4, X0]) ?_ (by norm_num; linarith only [r1])
  rw [show val p.1 + val (p.2 + d) - A * (1 + V) = (val p.1 + val p.2 - A) + (val d - A * V) + (val (p.2 + d) - (val p.2 + val d)) by ring]
  refine (abs_add_three _ _ _).trans ?_
  have k := mul_le_mul_of_nonneg_left (by linarith only [V'.1] : 1 - 52 / 100 * ρ ≤ 1 + V)
    (mul_nonneg (by positivity : 0 ≤ (688 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 63) * 2 ^ 100 / 2 ^ 100) A0.le)
  have m := mul_le_mul_of_nonneg_right (show (662 / 100 * ρ + 7 / 10 ^ 4) / 2 ^ 53 ≤ (688 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 63) * (1 - 52 / 100 * ρ) by
    have := mul_le_mul_of_nonneg_left r1 r0
    norm_num; linarith only [this, r0, r1]) A0.le
  linarith only [k, m, e1, de, es', A0]

/-- **The end.** -/
theorem cjTail_ok (b : Bool) (h : v.Ok κ s) (k0 : 0 ≤ κ) (hk : κ ≤ 2 ^ 31) (B : SMid s) (B' : SBox s.next) (ba : s.b ≤ s.a)
    (hδ : s.a ≤ (1 + δ) * s.b) (_d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 20) (G : s.next.Gap (1 + 286 / 1000000) (161 / 10000) ρ) (r0 : 0 ≤ ρ) (r1 : ρ ≤ 7 / 100) :
    Wp (((688 / 100 * ρ + 4 / 10 * δ) / 2 ^ 53 + 1 / 2 ^ 61) * 2 ^ 100) (9 / 8) 83 (cjTail b v) s.J := by
  have ht := cjStep_ok b h k0 (hk.trans (by norm_num)) B B'
  have k0' : 0 ≤ 4 * κ + 2 ^ 20 := by positivity
  have hk' : 4 * κ + 2 ^ 20 ≤ 2 ^ 34 := by norm_num at hk ⊢; linarith only [hk]
  have o0 : s.Ok (1 + δ) := ⟨B.b.pos, ba, hδ, B.P.pos, B.A.pos.le, B.W.pos.le⟩
  have o1 := CS.next_ok (G.ok (by linarith only [r1])) (R' := 1 + 11 / 10 ^ 9) (by norm_num) (by norm_num) (by norm_num)
  have o2 := CS.next_ok o1 (R' := 1 + 1 / 2 ^ 42) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨θ, hθ, J⟩ := G.tail (by linarith only [r1]) o1 o2
  rw [add_sub_cancel_left] at hθ
  have A0 := G.A0
  have PA := mul_pos G.P0 A0
  have D := cjD_ok b ht hk' B' G r1 hθ
  have Vb := endV_le (gap_rat G) (show |s.next.E / (s.next.P * s.next.A)| ≤ ρ by rw [abs_div, abs_of_pos PA, div_le_iff₀ PA]; exact G.def') hθ
  rw [tail_ratio G.P0 A0 G.b0 G.a0] at J
  have K := cjK_ok b (h.a.mono (by linarith only [k0, (by positivity : (0 : ℝ) ≤ 2 ^ 20)] : κ ≤ 4 * κ + 2 ^ 20) le_rfl le_rfl)
    (h.b.mono (by linarith only [k0, (by positivity : (0 : ℝ) ≤ 2 ^ 20)] : κ ≤ 4 * κ + 2 ^ 20) le_rfl le_rfl) ht.a k0' hk' ba B.b hδ d1
  have KK : s.next.K = gaussI s.a s.b := CS.next_K B.b.pos B.a.pos
  rw [CS.next_J o0, KK] at J
  rw [J, mul_comm (gaussI s.a s.b)]
  have F := addD_ok ht.A hk' B'.A D Vb r0 r1
  have V0 : 0 < 1 + endV (s.next.a / s.next.P) (s.next.b / s.next.P) (s.next.g / s.next.P) (s.next.E / (s.next.P * s.next.A)) θ := by
    linarith only [(abs_le.1 Vb).1, r1]
  refine ((F.rmul b K (by norm_num; linarith only [r1]) (by norm_num; linarith only [d1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_).nrm
    (by norm_num; linarith only [r1, d1]) (by norm_num)).mono ?_ le_rfl (by norm_num)
  · intro z
    have : 0 < gaussI s.a s.b := gaussI_pos B.a.pos B.b.pos
    exact absurd z (by simp [this.ne', (mul_pos A0 V0).ne'])
  · norm_num; linarith only

end Mathri.Special.CompEllint3.F64
