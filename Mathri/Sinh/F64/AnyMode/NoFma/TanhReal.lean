/-
The width of the test of `Mathri.Sinh.thNf` on real numbers (`th_quotNf`): `Mathri.Sinh.th_quot` with two
roundings each in the width's two sums.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.TanhFn
public import Mathri.F64.Mode
public import Mathri.F64.Directed
import Mathri.Sinh.F64.AnyMode.NoFma.TanhQuot
import Mathri.Sinh.F64.AnyMode.TanhCrEnd
import Mathri.Sinh.F64.AnyMode.TanhCrReal
import Mathri.Sinh.F64.AnyMode.TanhPath
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.Real.Tanh
import Mathri.Real.HypTiny
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Expm1.F64.AnyMode.NoFma.Poly
import Mathri.Expm1.F64.AnyMode.NoFma.Arm
import Mathri.Expm1.F64.AnyMode.Poly
import Mathri.Expm1.F64.AnyMode.Exp
import Mathri.Expm1.F64.AnyMode.Ends
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.CellSigned
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.TinyStep
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (acKerNf acKerNf_spec)
open Mathri.Expm1 (zwF zw_spec isRound_fin PolyOK polyNf_spec polyD ArmOK expArmNf_spec
  polyArmNf expArmNf armK powW powW_spec rndM wSignM wWid wFlr armAA wOneM)

set_option exponentiation.threshold 2000

theorem th_quotNf {S C E F W ch q t p d g w : ℝ}
    (hE : 1 / 2 ^ 60 ≤ E) (hEF : E ≤ F) (hF : 99 / 100 ≤ F) (hF8 : F ≤ 4)
    (hS : |S - E| ≤ W) (hS' : |S - E| ≤ E / 2 ^ 40)
    (hC : |C - F| ≤ W + 1 / 2 ^ 90) (hC' : |C - F| ≤ F / 2 ^ 40) (hch : |ch - C| ≤ C / 2 ^ 10)
    (hqt : |q + t - S / C| ≤ 1 / 2 ^ 94 * |S / C|) (ht : |t| ≤ 1 / 2 ^ 46 * |S / C|)
    (hp : |p - (q * W + W)| ≤ 3 / 2 ^ 52 * |q * W + W| + 1 / 2 ^ 198)
    (hd : |d - p / ch| ≤ 1 / 4503599627370496 * |p / ch|)
    (hg : |g - q * (1 / 2 ^ 80)| ≤ 1 / 4503599627370496 * |q * (1 / 2 ^ 80)| + 1 / 2 ^ 199)
    (hw : |w - (d * (9 / 8) + g)| ≤ 3 / 2 ^ 52 * |d * (9 / 8) + g| + 1 / 2 ^ 198)
    (hW0 : 1 / 2 ^ 130 ≤ W) (hW1 : W ≤ 1) :
    |q + t - E / F| ≤ W * (1 + E / F) / C + q / 2 ^ 88 ∧ |w| ≤ 8 ∧ |q| ≤ 2 ∧ |t| ≤ 1 ∧
      W * (1 + E / F) / C + q / 2 ^ 88 + (|t| + w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ w := by
  have E0 : 0 < E := lt_of_lt_of_le (by norm_num) hE
  have F0 : 0 < F := lt_of_lt_of_le (by norm_num) hF
  set τ := E / F with hτ
  have τ0 : 0 < τ := div_pos E0 F0
  have τ1 : τ ≤ 1 := (div_le_one F0).2 hEF
  have τlo : 1 / 2 ^ 62 ≤ τ := by
    rw [hτ, le_div_iff₀ F0]
    linarith only [hF8, hE]
  have eE : E = τ * F := (div_mul_cancel₀ E F0.ne').symm
  have hC'' := abs_le.1 hC'
  have C0 : 0 < C := by linarith only [hC''.1, hF]
  have C1 : 98 / 100 ≤ C := by linarith only [hC''.1, hF]
  have C4 : C ≤ 5 := by linarith only [hC''.2, hF8]
  have hS'' := abs_le.1 hS'
  have S0 : 0 < S := by linarith only [hS''.1, E0]
  set r := S / C with hr
  have r0 : 0 < r := div_pos S0 C0
  rw [abs_of_pos r0] at hqt ht
  -- `r` against `τ`
  have rτ : r - τ = ((S - E) - τ * (C - F)) / C := by
    rw [hr]; field_simp; rw [eE]; ring
  have hrτ : |r - τ| ≤ (W + τ * (W + 1 / 2 ^ 90)) / C := by
    rw [rτ, abs_div, abs_of_pos C0]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hS ?_)) C0.le
    rw [abs_mul, abs_of_pos τ0]
    exact mul_le_mul_of_nonneg_left hC τ0.le
  have hrτ' : |r - τ| ≤ τ / 2 ^ 38 := by
    rw [rτ, abs_div, abs_of_pos C0, div_le_iff₀ C0]
    have a : |τ * (C - F)| ≤ τ * (F / 2 ^ 40) := by
      rw [abs_mul, abs_of_pos τ0]; exact mul_le_mul_of_nonneg_left hC' τ0.le
    have b := abs_sub (S - E) (τ * (C - F))
    have c : τ * F * (98 / 100) ≤ τ * F * (C / F * (1 + 1 / 2 ^ 39)) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg τ0.le F0.le)
      rw [div_mul_eq_mul_div, le_div_iff₀ F0]
      linarith only [hC''.1, F0]
    have e : τ * F * (C / F * (1 + 1 / 2 ^ 39)) = τ * C * (1 + 1 / 2 ^ 39) := by
      field_simp
    have hS2 : |S - E| ≤ τ * F / 2 ^ 40 := eE ▸ hS'
    have m : τ * F / 2 ^ 40 + τ * (F / 2 ^ 40) = τ * F / 2 ^ 39 := by ring
    have n : τ * F * (98 / 100) ≤ τ * C * (1 + 1 / 2 ^ 39) := c.trans e.le
    have o : τ / 2 ^ 38 * C = τ * C / 2 ^ 38 := by ring
    have τC : 0 ≤ τ * C := mul_nonneg τ0.le C0.le
    linarith only [a, b, hS2, m, n, o, τC]
  have hrτa := abs_le.1 hrτ'
  have r1 : r ≤ 101 / 100 * τ := by linarith only [hrτa.2, τ0]
  have r2 : 99 / 100 * τ ≤ r := by linarith only [hrτa.1, τ0]
  have hqta := abs_le.1 hqt
  have hta := abs_le.1 ht
  have q1 : r * (1 - 1 / 2 ^ 44) ≤ q := by linarith only [hqta.1, hta.2, r0]
  have q2 : q ≤ r * (1 + 1 / 2 ^ 44) := by linarith only [hqta.2, hta.1, r0]
  have q0 : 0 < q := lt_of_lt_of_le (mul_pos r0 (by norm_num)) q1
  have qτ : τ * (1 - 1 / 2 ^ 36) ≤ q := by linarith only [q1, hrτa.1, τ0, r2, r1]
  have q3 : q ≤ 2 := by linarith only [q2, r1, τ1]
  -- the main bound
  have main : |q + t - τ| ≤ W * (1 + τ) / C + q / 2 ^ 88 := by
    have h1 := abs_sub_le (q + t) r τ
    have e : (W + τ * (W + 1 / 2 ^ 90)) / C = W * (1 + τ) / C + τ / C / 2 ^ 90 := by ring
    have h2 : τ / C ≤ 2 * q := by
      rw [div_le_iff₀ C0]
      have := mul_le_mul_of_nonneg_left C1 q0.le
      linarith only [this, qτ, τ0, q0]
    have h3 : r ≤ 2 * q := by linarith only [q1, r0]
    linarith only [h1, hqt, hrτ, e, h2, h3, q0]
  -- the width
  have W0 : 0 < W := lt_of_lt_of_le (by norm_num) hW0
  have hch' := abs_le.1 hch
  have ch0 : 0 < ch := by linarith only [hch'.1, C0]
  have ch1 : ch ≤ C * (1 + 1 / 2 ^ 10) := by linarith only [hch'.2]
  have ch2 : 97 / 100 ≤ ch := by linarith only [hch'.1, C1]
  have n0 : 0 < q * W + W := add_pos (mul_pos q0 W0) W0
  rw [abs_of_pos n0] at hp
  have hp' := abs_le.1 hp
  have nW : W ≤ q * W + W := le_add_of_nonneg_left (mul_nonneg q0.le W0.le)
  have p1 : (q * W + W) * (1 - 1 / 2 ^ 50) ≤ p := by
    linarith only [hp'.1, nW, hW0]
  have p2 : p ≤ (q * W + W) * (1 + 1 / 2 ^ 50) := by
    linarith only [hp'.2, nW, hW0]
  have p0 : 0 < p := lt_of_lt_of_le (mul_pos n0 (by norm_num)) p1
  have pc0 : 0 < p / ch := div_pos p0 ch0
  rw [abs_of_pos pc0] at hd
  have hd' := abs_le.1 hd
  have d1 : p / ch * (1 - 1 / 2 ^ 50) ≤ d := by linarith only [hd'.1, pc0]
  have d2 : d ≤ p / ch * (1 + 1 / 2 ^ 50) := by linarith only [hd'.2, pc0]
  have d0 : 0 ≤ d := le_trans (mul_nonneg pc0.le (by norm_num)) d1
  set A := W * (1 + τ) / C with hA
  have A0 : 0 ≤ A := div_nonneg (mul_nonneg W0.le (by linarith only [τ0])) C0.le
  have pA : A * (1 - 1 / 2 ^ 9) ≤ p / ch := by
    rw [le_div_iff₀ ch0]
    have h1 : A * C = W * (1 + τ) := by rw [hA, div_mul_cancel₀ _ C0.ne']
    have h2 := mul_le_mul_of_nonneg_left ch1 (mul_nonneg A0 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 9))
    have h3 : A * (1 - 1 / 2 ^ 9) * (C * (1 + 1 / 2 ^ 10)) =
        W * (1 + τ) * ((1 - 1 / 2 ^ 9) * (1 + 1 / 2 ^ 10)) := by rw [← h1]; ring
    have h4 : W * (1 + τ) * ((1 - 1 / 2 ^ 9) * (1 + 1 / 2 ^ 10)) ≤
        W * (1 + q) * (1 - 1 / 2 ^ 50) := by
      have h5 : (1 + τ) * ((1 - 1 / 2 ^ 9) * (1 + 1 / 2 ^ 10)) ≤ (1 + q) * (1 - 1 / 2 ^ 50) := by
        linarith only [qτ, τ1, τ0, q0, q3]
      have := mul_le_mul_of_nonneg_left h5 W0.le
      linarith only [this]
    have e : (q * W + W) * (1 - 1 / 2 ^ 50) = W * (1 + q) * (1 - 1 / 2 ^ 50) := by ring
    linarith only [h2, h3, h4, p1, e]
  have dA : A * (1 - 1 / 2 ^ 8) ≤ d := by
    have := mul_le_mul_of_nonneg_right pA (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50)
    linarith only [this, d1, A0]
  have q80 : 0 < q * (1 / 2 ^ 80) := mul_pos q0 (by norm_num)
  rw [abs_of_pos q80] at hg
  have hg' := abs_le.1 hg
  have qlo : 1 / 2 ^ 63 ≤ q := by linarith only [qτ, τlo]
  have g1 : q * (1 / 2 ^ 80) * (1 - 1 / 2 ^ 40) ≤ g := by linarith only [hg'.1, qlo]
  have g2 : g ≤ q * (1 / 2 ^ 80) * (1 + 1 / 2 ^ 40) := by linarith only [hg'.2, qlo]
  have g0 : 0 ≤ g := le_trans (mul_nonneg q80.le (by norm_num)) g1
  have s0 : 0 ≤ d * (9 / 8) + g := add_nonneg (mul_nonneg d0 (by norm_num)) g0
  rw [abs_of_nonneg s0] at hw
  have hw' := abs_le.1 hw
  have w1 : (d * (9 / 8) + g) * (1 - 1 / 2 ^ 50) ≤ w := by
    linarith only [hw'.1, g1, qlo, d0]
  have w2 : w ≤ (d * (9 / 8) + g) * (1 + 1 / 2 ^ 50) := by
    linarith only [hw'.2, g1, qlo, d0]
  have wlo : 11 / 10 * A + q * (1 / 2 ^ 81) ≤ w := by
    have := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right dA
      (by norm_num : (0 : ℝ) ≤ 9 / 8)) g1) (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50)
    linarith only [this, w1, A0, q0]
  have t1 : |t| ≤ q / 2 ^ 45 := by
    refine ht.trans ?_
    linarith only [q1, r0]
  have w0 : 0 ≤ w := le_trans (add_nonneg (mul_nonneg (by norm_num) A0)
    (mul_nonneg q0.le (by norm_num))) wlo
  have A8 : A ≤ 3 := by
    rw [hA, div_le_iff₀ C0]
    have := mul_le_mul hW1 (show 1 + τ ≤ 2 by linarith only [τ1]) (by linarith only [τ0])
      zero_le_one
    linarith only [this, C1]
  have dup : d ≤ 4 := by
    have h : p / ch ≤ 3 + 3 / 8 := by
      rw [div_le_iff₀ ch0]
      have hqW := mul_le_mul q3 hW1 W0.le zero_le_two
      linarith only [p2, hqW, hW1, ch2]
    linarith only [d2, h]
  have w8 : w ≤ 8 := by linarith only [w2, dup, g2, q3, g0, d0]
  refine ⟨main, by rw [abs_of_nonneg w0]; exact w8, by rw [abs_of_pos q0]; exact q3,
    t1.trans (by linarith only [q3, q0]), ?_⟩
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ q / 2 ^ 100 := by
    have h : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 63 / 2 ^ 100 := by norm_num
    exact h.trans (div_le_div_of_nonneg_right qlo (by positivity))
  linarith only [wlo, w8, t1, tiny, A0, q0, A8]

end Mathri.Sinh
