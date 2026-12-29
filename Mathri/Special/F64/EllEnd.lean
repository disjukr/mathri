/-
The last step of Gauss's transformation, where plain doubles do for what is small: `e = (U - V)/2` (`endE`),
`f = (α - β)/2` (`endF`) and the correction `q` of `C²` (`endQ`), for the sizes `Mathri.Real.GTiny`. `u = 2^-53`; the
errors are `0.54·u·α·s²`, `0.12·u·α` and `0.16·u·s²`.
-/
module

public import Mathri.Special.F64.EllEndF
public import Mathri.Special.F64.Plain
public import Mathri.Special.F64.DqDiv
public import Mathri.Special.Real.EllGaussSz
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {s α β U V d f e C K : ℝ}

/-- `q = w²/(A(A - 2w))`. -/
theorem endQ_near {A w : ℝ} {pA : Pair} {hw : Binary64} (α0 : 1 / 2 ^ 28 ≤ α) (α1 : α ≤ 1) (hK : K ≤ 2 ^ 40) (s0 : 1 / 2 ^ 62 ≤ s) (s1 : s ≤ 1 + 1 / 2 ^ 40)
    (hA : Prn K 28 pA A) (A0 : (1 - 1 / 2 ^ 40) * (α * (1 + s)) ≤ A) (A1 : A ≤ 9 / 4) (fw : Fin64 hw)
    (hW : |val hw - w| ≤ 86 / 100 / 2 ^ 53 * (α * s)) (w0 : 0 ≤ w) (w1 : w ≤ 732 / 10000 * (α * s)) (w2 : w ≤ 3661 / 100000 * A * s) :
    Fin64 (endQ hw pA) ∧ |val (endQ hw pA) - w ^ 2 / (A * (A - 2 * w))| ≤ 16 / 100 / 2 ^ 53 * s ^ 2 ∧
      0 ≤ w ^ 2 / (A * (A - 2 * w)) ∧ w ^ 2 / (A * (A - 2 * w)) ≤ 146 / 100000 * s ^ 2 := by
  have αp : 0 < α := lt_of_lt_of_le (by positivity) α0
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have Ap := hA.pos
  have big : (64 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have k0 : 0 < α * s := mul_pos αp sp
  have k1 : α * s ≤ 2 := by
    have := mul_le_mul α1 s1 sp.le (by norm_num); linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1)]
  have M0 : 0 < α * s * (α * s) := mul_pos k0 k0
  have M1 : α * s * (α * s) ≤ 4 := (mul_le_mul k1 k1 k0.le (by norm_num)).trans (by norm_num)
  have kl : (1 : ℝ) / 2 ^ 90 ≤ α * s := le_trans (by norm_num) (mul_le_mul α0 s0 (by positivity) αp.le)
  have tk := tiny_700 (kl.trans' (by norm_num))
  have tM := tiny_700 (x := α * s * (α * s)) (le_trans (by norm_num) (mul_le_mul kl kl (by positivity) k0.le))
  have aw : |w| ≤ 732 / 10000 * (α * s) := by rw [abs_of_nonneg w0]; exact w1
  obtain ⟨f1, e1⟩ := mulN fw fw hW hW aw aw (by linarith only [M1, M0, big])
  have n1 : |val (hw * hw) - w * w| ≤ 1320 / 10000 / 2 ^ 53 * (α * s * (α * s)) := by linarith only [e1, tM, M0]
  obtain ⟨f2, e2⟩ := addN fw fw hW hW (A := 1464 / 10000 * (α * s)) (by rw [abs_of_nonneg (by linarith only [w0])]; linarith only [w1])
    (by linarith only [k1, k0, big])
  have n2 : |val (hw + hw) - (w + w)| ≤ 187 / 100 / 2 ^ 53 * (α * s) := by linarith only [e2, tk, k0]
  have sA : α * s ≤ 501 / 1000 * A := by
    have := mul_le_mul_of_nonneg_left s1 αp.le
    linarith only [this, A0, αp]
  have As : A * s ≤ (1 + 1 / 2 ^ 40) * A := by have := mul_le_mul_of_nonneg_left s1 Ap.le; linarith only [this]
  have w3 : w + w ≤ 733 / 10000 * A := by linarith only [w2, As, Ap]
  have tA := tiny_700 (hA.lo.trans' (by norm_num))
  obtain ⟨f3, e3⟩ := subN hA.fh f2 (hA.headT hK) n2 (A := A) (by rw [abs_of_nonneg (by linarith only [w3, Ap])]; linarith only [w0])
    (by linarith only [A1, k1, k0, big, Ap])
  have n3 : |val (pA.1 - (hw + hw)) - (A - (w + w))| ≤ 32 / 10 / 2 ^ 53 * A := by linarith only [e3, sA, tA, Ap, k0]
  have A2 : 0 < A * A := mul_pos Ap Ap
  have A3 : A * A ≤ 81 / 16 := (mul_le_mul A1 A1 Ap.le (by norm_num)).trans (by norm_num)
  have tA2 := tiny_700 (x := A * A) (le_trans (by norm_num) (mul_le_mul hA.lo hA.lo (by positivity) Ap.le))
  obtain ⟨f4, e4⟩ := mulN hA.fh f3 (hA.headT hK) n3 (le_of_eq (abs_of_pos Ap)) (B := A) (by
    rw [abs_of_nonneg (by linarith only [w3, Ap])]; linarith only [w0]) (by linarith only [A3, A2, big])
  have D1 : 9267 / 10000 * (A * A) ≤ A * (A - (w + w)) := by
    have := mul_le_mul_of_nonneg_left w3 Ap.le; linarith only [this]
  have n4 : |val (pA.1 * (pA.1 - (hw + hw))) - A * (A - (w + w))| ≤ 59 / 10 / 2 ^ 53 * (A * (A - (w + w))) := by linarith only [e4, tA2, A2, D1]
  have D2 : 926 / 1000 * (α * α) ≤ A * (A - (w + w)) := by
    have h1 : (1 - 1 / 2 ^ 40) * α ≤ A := by linarith only [A0, k0]
    have h2 := mul_le_mul h1 h1 (mul_nonneg (by norm_num) αp.le) Ap.le
    linarith only [h2, D1, mul_pos αp αp]
  have q0 : 0 ≤ w * w / (A * (A - (w + w))) := div_nonneg (mul_nonneg w0 w0) (by linarith only [D1, A2])
  have q1 : w * w / (A * (A - (w + w))) ≤ 146 / 100000 * s ^ 2 := by
    rw [div_le_iff₀ (by linarith only [D1, A2])]
    have h1 := mul_le_mul w2 w2 w0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left D1 (sq_nonneg s)
    linarith only [h1, h2, mul_nonneg A2.le (sq_nonneg s)]
  have dd : 1320 / 10000 / 2 ^ 53 * (α * s * (α * s)) / (926 / 1000 * (α * α)) = 1320 / 10000 / 2 ^ 53 / (926 / 1000) * s ^ 2 := by field_simp
  have s2 : 0 < s ^ 2 := by positivity
  have s3 : s ^ 2 ≤ 2 := (pow_le_pow_left₀ sp.le s1 2).trans (by norm_num)
  obtain ⟨f5, e5⟩ := divN f1 f4 n1 D2 (by positivity) n4 (by norm_num) (by norm_num) (Q := 146 / 100000 * s ^ 2) (by rw [abs_of_nonneg q0]; exact q1) (by
    rw [dd]; linarith only [s3, (by norm_num : (64 : ℝ) ≤ 2 ^ 900)])
  rw [dd] at e5
  have ts := tiny_700 (x := s ^ 2) (le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) s0 2))
  have ew : w ^ 2 / (A * (A - 2 * w)) = w * w / (A * (A - (w + w))) := by rw [sq, two_mul]
  rw [ew]
  exact ⟨f5, by change |val (hw * hw / _) - _| ≤ _; linarith only [e5, ts, s2], q0, q1⟩

end Mathri.Special.F64
