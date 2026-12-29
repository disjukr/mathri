/-
The first state (`cInit_ok`): `cInit` from `k` and a pair of `P²`.
-/
module

public import Mathri.Special.CompEllint3.F64.Chain
import Mathri.Special.F64.EllInit
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {X κ : ℝ} {p : Pair}

theorem zero_val : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- A double as a pair. -/
theorem wp_dbl {x : Binary64} (fx : Fin64 x) {n : ℕ} (h0 : 1 / 2 ^ n ≤ |val x|) (h1 : |val x| ≤ 2 ^ n) : Wp 0 0 n (x, d64 0) (val x) :=
  ⟨fx, zero_val.1, .inr h0, h1, by simp [zero_val.2], by simp [zero_val.2]⟩

theorem wp_one {n : ℕ} : Wp 0 0 n (d64 0x3ff0000000000000, d64 0) 1 := by
  obtain ⟨f, v⟩ := dq_one_ok
  have := wp_dbl f (n := n) (by rw [v, abs_one, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (by rw [v, abs_one]; exact one_le_pow₀ (by norm_num))
  rwa [v] at this

/-- `√(1 - k²)`. -/
theorem kc_ok (b : Bool) {k : Binary64} (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k < 1) :
    Wp (2 ^ 16) (5 / 2 + 1 / 8) 53 (pSqrt b (pOneSub b k)) √(1 - val k ^ 2) ∧ 1 / 2 ^ 27 ≤ √(1 - val k ^ 2) ∧ √(1 - val k ^ 2) ≤ 1 := by
  have O := oneSub_pr b fk k0 k1
  have w := (O.wp (by norm_num)).sqrt b O.pos (by norm_num) (by norm_num) (by norm_num)
  refine ⟨w.mono (by norm_num) (by norm_num) le_rfl, Real.le_sqrt_of_sq_le (le_trans (by norm_num) O.lo), Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩⟩
  linarith only [sq_nonneg (val k)]

/-- **The first state.** -/
theorem cInit_ok (b far : Bool) {k : Binary64} (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k < 1) (hp : Wp κ (11 / 2) 55 p X) (hκ : κ ≤ 2 ^ 18) (κ0 : 0 ≤ κ)
    (X0 : 0 < X) (X1 : 1 - val k ^ 2 ≤ 2 * X) (X2 : X ≤ 2) :
    (cInit b far k p).Ok (2 ^ 20) (cS0 far √(1 - val k ^ 2) √X).next ∧ (cS0 far √(1 - val k ^ 2) √X).next.Run 5793 (14143 / 10000) 1 := by
  obtain ⟨hc, c0, c1⟩ := kc_ok b fk k0 k1
  have P0 : 0 < √X := Real.sqrt_pos.2 X0
  have PP : √X ^ 2 = X := Real.sq_sqrt X0.le
  have O := oneSub_pr b fk k0 k1
  have r := cel_run1 (far := far) c0 c1 (by rw [Real.sq_sqrt O.pos.le, PP]; exact X1) (by rw [PP]; exact X2) P0
  refine ⟨?_, r⟩
  have m := (run_mid r (by norm_num) (by norm_num) (by norm_num)).toSBox
  have hP := (hp.sqrt b X0 (hκ.trans (by norm_num)) (by norm_num) (by norm_num)).mono (by norm_num at hκ ⊢; linarith only [hκ] : _ ≤ (2 : ℝ) ^ 18) (by norm_num : _ ≤ (19 / 4 : ℝ)) le_rfl
  unfold cInit
  dsimp only
  generalize pSqrt b (pOneSub b k) = c at *
  generalize pSqrt b p = q at *
  generalize √(1 - val k ^ 2) = β at *
  generalize √X = P at *
  have β0 : 0 < β := lt_of_lt_of_le (by positivity) c0
  have hd := (wp_one (n := 53)).mono (by norm_num : (0 : ℝ) ≤ 2 ^ 16) (by norm_num : (0 : ℝ) ≤ 5 / 2 + 1 / 8) le_rfl |>.ad2 hc (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := hc.sqrt b β0 (by norm_num) (by norm_num) (by norm_num)
  have dv := hc.div b hP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) β0.ne' P0.ne'
  have PX : P * 1 = P := mul_one P
  have WP : (cS0 far β P).W / (cS0 far β P).P = 1 := div_self P0.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact wq_of (wp_half hd (add_pos one_pos β0).ne' (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) m.a
  · refine wq_of (l := (5 / 2 + 1 / 8) / 2 + 2) (m := 53) (X := (cS0 far β P).next.b) ?_ (by norm_num : (2 : ℝ) ^ 16 / 2 + 2 ^ 15 ≤ 2 ^ 20) (by norm_num) m.b
    show Wp _ _ _ _ √(1 * β); rw [one_mul]; exact hb
  · have dv' : Wp (2 ^ 16 + 2 ^ 18 + 2 ^ 17) 12 108 (pDiv b c q) (1 * β / P) := by rw [one_mul]; exact dv.mono le_rfl (by norm_num) le_rfl
    have q0 : 0 < 1 * β / P := by positivity
    have S := (hP.mono (by norm_num) (by norm_num) (by norm_num : 55 ≤ 108)).ad2 dv' (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have G := m.P.pos
    have M := m.P
    have e : (cS0 far β P).next.P = (P + 1 * β / P) / 2 := rfl
    rw [e] at M G ⊢
    have ab : |P + 1 * β / P| = P + 1 * β / P := abs_of_pos (by positivity)
    have S' := S.size (n' := 41) (.inr (by rw [ab]; have := M.1; norm_num at this ⊢; linarith only [this])) (by rw [ab]; have := M.2; norm_num at this ⊢; linarith only [this])
    exact wq_of (wp_half S' (by positivity) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) M
  · cases far
    · have e : (cS0 false β P).next.A = (1 + X) / 2 := by show (P ^ 2 + P / P) / 2 = _; rw [PP, div_self P0.ne', add_comm]
      have M := m.A
      rw [e] at M ⊢
      have S := (wp_one (n := 55)).mono κ0 (by norm_num : (0 : ℝ) ≤ 11 / 2) le_rfl |>.ad2 hp (by positivity) (hκ.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      exact wq_of (wp_half S (by positivity) (by norm_num at hκ ⊢; linarith only [hκ]) (by norm_num) (by norm_num)) (by norm_num at hκ ⊢; linarith only [hκ]) (by norm_num) M
    · have e : (cS0 true β P).next.A = 1 / 2 := by show (0 + P / P) / 2 = _; rw [div_self P0.ne', zero_add]
      have M := m.A
      rw [e] at M ⊢
      exact wq_of (wp_half (wp_one (n := 53)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) M
  · cases far
    · have e : (cS0 false β P).next.W = (1 + β) * P / 2 := by show (P ^ 2 * (1 * β / P) + P) / 2 = _; field_simp; ring
      have M := m.W
      have z : 0 < (1 + β) * P := by positivity
      have S := hd.mul b hP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun h => absurd h (by simp [P0.ne', (by positivity : 1 + β ≠ 0)])
      rw [e] at M ⊢
      have ab := abs_of_pos z
      have S' := S.size (n' := 41) (.inr (by rw [ab]; have := M.1; norm_num at this ⊢; linarith only [this])) (by rw [ab]; have := M.2; norm_num at this ⊢; linarith only [this])
      exact wq_of (wp_half S' z.ne' (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) M
    · have e : (cS0 true β P).next.W = P / 2 := by show (0 * (1 * β / P) + P) / 2 = _; rw [zero_mul, zero_add]
      have M := m.W
      rw [e] at M ⊢
      exact wq_of (wp_half hP P0.ne' (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) M

end Mathri.Special.CompEllint3.F64
