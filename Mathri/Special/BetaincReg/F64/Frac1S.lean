/-
The rounding of the steps of fraction 1 in doubles: `p/q` against `T_k` after a step (`fr1S_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac1D
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {A B V : ℝ} {k a al W : Binary64} {n : ℕ}

/-- A row of the recurrence: `c·p + v·q`. -/
private theorem row {c v p q : Binary64} {C W' : ℝ} (fc : Fin64 c) (fv : Fin64 v) (fp : Fin64 p) (fq : Fin64 q) (hc : Re (403 / 100) 0 (val c) C)
    (hv : Re (143 / 10) (1 / 2 ^ 880) (val v) W') (C1 : 1 ≤ C) (C8 : C ≤ 8) (W0 : 0 ≤ W') (W7 : W' ≤ 7) (p0 : 1 / 2 ≤ val p) (p1 : val p ≤ 2 ^ 380)
    (q0 : 0 ≤ val q) (q1 : val q ≤ 2 * val p) :
    Fin64 (c * p + v * q) ∧ |val (c * p + v * q) - (C * val p + W' * val q)| ≤ 1745 / 100 / 2 ^ 53 * (C * val p + W' * val q) := by
  have pp : 0 < val p := by linarith
  have e380 : (2 : ℝ) ^ 380 * 64 ≤ 2 ^ 400 := by norm_num
  have Cp : 0 ≤ C * val p := by positivity
  have Wq : 0 ≤ W' * val q := mul_nonneg W0 q0
  have b1 : C * val p ≤ 8 * 2 ^ 380 := mul_le_mul C8 p1 pp.le (by norm_num)
  have b2 : W' * val q ≤ 7 * (2 * 2 ^ 380) := mul_le_mul W7 (by linarith) q0 (by norm_num)
  have big : (0 : ℝ) < 2 ^ 380 := by positivity
  have m1 := Re.mul hc (Re.ex (val p)) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
  have m2 := Re.mul hv (Re.ex (val q)) (by norm_num) (by norm_num) le_rfl (by norm_num) (by positivity)
  have sq : 2 * (1 / 2 ^ 880) * |val q| ≤ 1 / 2 ^ 490 := by
    rw [abs_of_nonneg q0]
    refine (mul_le_mul_of_nonneg_left (q1.trans (mul_le_mul_of_nonneg_left p1 zero_le_two)) (by positivity)).trans (by norm_num)
  have m2' := m2.mono le_rfl sq
  obtain ⟨f1, v1, -⟩ := op_mul fc fp (Re.fin (f := 2 ^ 400) m1 (by norm_num) (by rw [abs_of_nonneg Cp]; linarith) (by norm_num) (pow_le_pow_right₀ (by norm_num)
      (by norm_num)))
  obtain ⟨f2, v2, -⟩ := op_mul fv fq (Re.fin (f := 2 ^ 400) m2' (by norm_num) (by rw [abs_of_nonneg Wq]; linarith) (by norm_num) (pow_le_pow_right₀ (by norm_num)
      (by norm_num)))
  have r1 := u_eta (val c * val p)
  have r2 := u_eta (val v * val q)
  rw [← v1] at r1
  rw [← v2] at r2
  have r1' := (Re.rnd m1 r1 (by norm_num) (by positivity)).mono (show _ ≤ (154 : ℝ) / 10 by norm_num)
      (show _ ≤ (1 : ℝ) / 2 ^ 480 by rw [mul_zero, zero_mul, mul_zero, zero_add]; norm_num)
  have r2' := (Re.rnd m2' r2 (by norm_num) (by positivity)).mono (show _ ≤ (154 : ℝ) / 10 by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ 480 by norm_num)
  obtain ⟨f3, r3⟩ := Re.radd f1 f2 r1' r2' (by norm_num) (by positivity) (by norm_num) (by positivity) (by norm_num) Cp Wq (by linarith)
  refine ⟨f3, le_trans r3 ?_⟩
  rw [abs_of_nonneg (add_nonneg Cp Wq)]
  have : 1 / 2 ≤ C * val p := by have := mul_le_mul C1 p0 (by norm_num) (by linarith : 0 ≤ C); linarith
  norm_num; linarith

/-- `p`, `q` after the step at `k = 21 - i`. -/
structure F1St (A B V : ℝ) (i : ℕ) (s : Pair) : Prop where
  f1 : Fin64 s.1
  f2 : Fin64 s.2
  l1 : 1 - (i + 1 : ℕ) / 2 ^ 30 ≤ val s.1
  l2 : 1 - (i + 1 : ℕ) / 2 ^ 30 ≤ val s.2
  u1 : val s.1 ≤ 2 ^ (10 * (i + 1))
  u2 : val s.2 ≤ 2 ^ (10 * (i + 1))
  le : val s.2 ≤ 2 * val s.1
  err : |val s.1 / val s.2 - f1T A B V i| ≤ 70 / 2 ^ 53 * f1T A B V i

/-- Both rows of a step. -/
private theorem two_rows (h : F1In A B V a al W) (hn : 2 ≤ n) (hn' : n ≤ 21) (fk : Fin64 k) (vk : val k = n) (w7 : f1w A B V n ≤ 7) {s : Pair}
    (f1 : Fin64 s.1) (f2 : Fin64 s.2) (l1 : 3 / 4 ≤ val s.1) (u1 : val s.1 ≤ 2 ^ 360) (q0 : 0 ≤ val s.2) (q1 : val s.2 ≤ 2 * val s.1) :
    Fin64 (fr1S k a al W s).1 ∧ Fin64 (fr1S k a al W s).2 ∧
      |val (fr1S k a al W s).2 / val s.1 - (f1d A n + f1w A B V n * (val s.2 / val s.1))| ≤ 1745 / 100 / 2 ^ 53 * (f1d A n + f1w A B V n * (val s.2 / val s.1)) ∧
      |val (fr1S k a al W s).1 / val (fr1S k a al W s).2 - (f1c A n + f1v A B V n / (val (fr1S k a al W s).2 / val s.1))| ≤
        1745 / 100 / 2 ^ 53 * (f1c A n + f1v A B V n / (val (fr1S k a al W s).2 / val s.1)) ∧
      (1 - 1 / 2 ^ 48) * val s.1 ≤ val (fr1S k a al W s).2 ∧ (1 - 1 / 2 ^ 48) * val (fr1S k a al W s).2 ≤ val (fr1S k a al W s).1 ∧
      val (fr1S k a al W s).2 ≤ 2 ^ 10 * val s.1 ∧ val (fr1S k a al W s).1 ≤ 2 ^ 10 * val s.1 := by
  have A0 : 0 < A := by linarith [h.A8]
  obtain ⟨⟨fc, ec, c8⟩, ⟨fd, ed, d8⟩, ⟨fv, ev⟩, fw, ew⟩ := f1co h hn hn' fk vk
  have c1 := f1c_ge A0 (k := n) (by omega)
  have d1 := f1d_ge A0 (k := n) (by omega)
  obtain ⟨v0, vw⟩ := f1v_nn A0 h.B0 h.B1 h.V0 (k := n) (by omega)
  have w0 := v0.trans vw
  have P0 : 0 < val s.1 := by linarith
  obtain ⟨g1, e1⟩ := row fd fw f1 f2 ed ew d1 d8 w0 w7 (by linarith) (u1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) q0 q1
  change Fin64 (fr1S k a al W s).2 at g1
  change |val (fr1S k a al W s).2 - _| ≤ _ at e1
  have a1 := abs_le.1 e1
  have wq : 0 ≤ f1w A B V n * val s.2 := mul_nonneg w0 q0
  have wq' : f1w A B V n * val s.2 ≤ 7 * (2 * val s.1) := mul_le_mul w7 q1 q0 (by norm_num)
  have dP := mul_le_mul_of_nonneg_right d1 P0.le
  have dP' := mul_le_mul_of_nonneg_right d8 P0.le
  have t1 : (1 - 1 / 2 ^ 48) * val s.1 ≤ val (fr1S k a al W s).2 := by have := a1.1; norm_num at this ⊢; linarith
  have t2 : val (fr1S k a al W s).2 ≤ 23 * val s.1 := by have := a1.2; norm_num at this ⊢; linarith
  have t3 : 1 / 2 ≤ val (fr1S k a al W s).2 := by norm_num at t1; linarith
  have t4 : val s.1 ≤ 2 * val (fr1S k a al W s).2 := by norm_num at t1; linarith
  have T0 : 0 < val (fr1S k a al W s).2 := by linarith
  have big : (23 : ℝ) * 2 ^ 360 ≤ 2 ^ 380 := by norm_num
  obtain ⟨g2, e2⟩ := row fc fv g1 f1 ec ev c1 c8 v0 (vw.trans w7) t3 (by linarith) P0.le t4
  change Fin64 (fr1S k a al W s).1 at g2
  change |val (fr1S k a al W s).1 - _| ≤ _ at e2
  have a2 := abs_le.1 e2
  have vP : 0 ≤ f1v A B V n * val s.1 := mul_nonneg v0 P0.le
  have vP' := mul_le_mul_of_nonneg_right (vw.trans w7) P0.le
  have cT := mul_le_mul_of_nonneg_right c1 T0.le
  have cT' := mul_le_mul_of_nonneg_right c8 T0.le
  refine ⟨g2, g1, ?_, ?_, t1, ?_, by linarith, ?_⟩
  · have := div_le_div_of_nonneg_right e1 P0.le
    rw [show val (fr1S k a al W s).2 / val s.1 - (f1d A n + f1w A B V n * (val s.2 / val s.1)) =
      (val (fr1S k a al W s).2 - (f1d A n * val s.1 + f1w A B V n * val s.2)) / val s.1 by field_simp, abs_div, abs_of_pos P0]
    refine this.trans (le_of_eq (by field_simp))
  · have := div_le_div_of_nonneg_right e2 T0.le
    rw [show val (fr1S k a al W s).1 / val (fr1S k a al W s).2 - (f1c A n + f1v A B V n / (val (fr1S k a al W s).2 / val s.1)) =
      (val (fr1S k a al W s).1 - (f1c A n * val (fr1S k a al W s).2 + f1v A B V n * val s.1)) / val (fr1S k a al W s).2 by field_simp, abs_div, abs_of_pos T0]
    refine this.trans (le_of_eq (by field_simp))
  · have := a2.1; norm_num at this ⊢; linarith
  · have := a2.2; norm_num at this ⊢; linarith

private theorem F1St.next (h : F1In A B V a al W) (hn : 2 ≤ n) (hn' : n ≤ 21) (fk : Fin64 k) (vk : val k = n) (w7 : f1w A B V n ≤ 7) {s : Pair} {L U : ℝ}
    (f1 : Fin64 s.1) (f2 : Fin64 s.2) (L0 : 3 / 4 ≤ L) (L1 : L ≤ 1) (l1 : L ≤ val s.1) (u1 : val s.1 ≤ U) (U1 : U ≤ 2 ^ 360) (q0 : 0 ≤ val s.2)
    (q1 : val s.2 ≤ 2 * val s.1) :
    L - 1 / 2 ^ 30 ≤ val (fr1S k a al W s).1 ∧ L - 1 / 2 ^ 30 ≤ val (fr1S k a al W s).2 ∧ val (fr1S k a al W s).1 ≤ U * 2 ^ 10 ∧
      val (fr1S k a al W s).2 ≤ U * 2 ^ 10 ∧ val (fr1S k a al W s).2 ≤ 2 * val (fr1S k a al W s).1 := by
  obtain ⟨-, -, -, -, b1, b2, b3, b4⟩ := two_rows h hn hn' fk vk w7 f1 f2 (by linarith) (u1.trans U1) q0 q1
  have b0 : 0 < val (fr1S k a al W s).2 := by norm_num at b1; linarith
  refine ⟨?_, ?_, by linarith, by linarith, ?_⟩ <;> norm_num at b1 b2 ⊢ <;> linarith

/-- The first step. -/
theorem fr1S_start (h : F1In A B V a al W) (fk : Fin64 k) (vk : val k = 21) (w7 : f1w A B V 21 ≤ 7) : F1St A B V 0 (fr1S k a al W (dK 1, dK 0)) := by
  obtain ⟨fo, vo⟩ := dK_ok (k := 1) (by norm_num)
  obtain ⟨fz, vz⟩ := dK_ok (k := 0) (by norm_num)
  rw [Nat.cast_one] at vo
  rw [Nat.cast_zero] at vz
  have vk' : val k = (21 : ℕ) := by rw [vk]; norm_num
  have A0 : 0 < A := by linarith [h.A8]
  obtain ⟨g1, g2, g3, g4, -⟩ := two_rows (s := (dK 1, dK 0)) h (by norm_num) le_rfl fk vk' w7 fo fz (by dsimp only; rw [vo]; norm_num) (by dsimp only; rw [vo]; norm_num)
    (by dsimp only; rw [vz]) (by dsimp only; rw [vo, vz]; norm_num)
  obtain ⟨n1, n2, n3, n4, n5⟩ := F1St.next (s := (dK 1, dK 0)) (L := 1) (U := 1) h (by norm_num) le_rfl fk vk' w7 fo fz (by norm_num) le_rfl
    (by dsimp only; rw [vo]) (by dsimp only; rw [vo]) (by norm_num) (by dsimp only; rw [vz]) (by dsimp only; rw [vo, vz]; norm_num)
  refine ⟨g1, g2, by norm_num at n1 ⊢; exact n1, by norm_num at n2 ⊢; exact n2, by norm_num at n3 ⊢; exact n3, by norm_num at n4 ⊢; exact n4, n5, ?_⟩
  dsimp only at g3 g4
  rw [vo, vz, zero_div, mul_zero, add_zero] at g3
  rw [vo] at g4
  have d1 := f1d_ge A0 (k := 21) (by norm_num)
  have c1 := f1c_ge A0 (k := 21) (by norm_num)
  obtain ⟨v0, -⟩ := f1v_nn A0 h.B0 h.B1 h.V0 (k := 21) (by norm_num)
  have q := err_D (d := f1c A 21) (w := f1v A B V 21) (t := f1d A 21) c1 v0 d1 (by positivity) (by norm_num) g3 (by positivity) (by norm_num) g4
  rw [f1T]
  refine q.2.trans ?_
  have : 0 ≤ f1v A B V 21 / f1d A 21 := div_nonneg v0 (by linarith)
  norm_num; linarith

/-- **A step.** -/
theorem fr1S_spec (h : F1In A B V a al W) {i : ℕ} (hi : i < 19) (fk : Fin64 k) (vk : val k = (20 - i : ℕ)) (w7 : f1w A B V (20 - i) ≤ 7) {s : Pair}
    (hs : F1St A B V i s) : F1St A B V (i + 1) (fr1S k a al W s) := by
  have hn : 2 ≤ 20 - i := by omega
  have hn' : 20 - i ≤ 21 := by omega
  have A0 : 0 < A := by linarith [h.A8]
  have i19 : (i : ℝ) ≤ 18 := by exact_mod_cast (show i ≤ 18 by omega)
  have i0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have l1 := hs.l1
  have l2 := hs.l2
  push_cast at l1 l2
  have L0 : (3 : ℝ) / 4 ≤ 1 - (i + 1) / 2 ^ 30 := by norm_num; linarith
  have U1 : (2 : ℝ) ^ (10 * (i + 1)) ≤ 2 ^ 360 := pow_le_pow_right₀ (by norm_num) (by omega)
  have q0 : 0 < val s.2 := by linarith
  have p0 : 0 < val s.1 := by linarith
  obtain ⟨g1, g2, g3, g4, -⟩ := two_rows h hn hn' fk vk w7 hs.f1 hs.f2 (by linarith) (hs.u1.trans U1) q0.le hs.le
  obtain ⟨n1, n2, n3, n4, n5⟩ := F1St.next h hn hn' fk vk w7 hs.f1 hs.f2 L0 (by linarith [show (0 : ℝ) ≤ (i + 1) / 2 ^ 30 by positivity]) l1 hs.u1 U1 q0.le hs.le
  have eU : (2 : ℝ) ^ (10 * (i + 1 + 1)) = 2 ^ (10 * (i + 1)) * 2 ^ 10 := by rw [← pow_add]; congr 1
  refine ⟨g1, g2, ?_, ?_, by rw [eU]; exact n3, by rw [eU]; exact n4, n5, ?_⟩
  · push_cast; refine le_trans (le_of_eq ?_) n1; ring
  · push_cast; refine le_trans (le_of_eq ?_) n2; ring
  have d1 := f1d_ge A0 (k := 20 - i) (by omega)
  have c1 := f1c_ge A0 (k := 20 - i) (by omega)
  obtain ⟨v0, vw⟩ := f1v_nn A0 h.B0 h.B1 h.V0 (k := 20 - i) (by omega)
  have T1 := f1T_ge A0 h.B0 h.B1 h.V0 i (by omega)
  rw [show f1w A B V (20 - i) * (val s.2 / val s.1) = f1w A B V (20 - i) / (val s.1 / val s.2) by field_simp] at g3
  have q := (err_T c1 d1 v0 vw w7 T1 (by positivity) (by norm_num) hs.err (by positivity) (by norm_num) g3 g4).2
  rw [f1T]
  refine q.trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)
  have := div_nonneg (v0.trans vw) (show 0 ≤ f1T A B V i by linarith)
  have := div_nonneg v0 (show 0 ≤ f1d A (20 - i) + f1w A B V (20 - i) / f1T A B V i by linarith)
  linarith

end Mathri.Special.BetaincReg.F64
