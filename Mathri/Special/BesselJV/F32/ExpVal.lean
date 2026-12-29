/-
The values of the binary32 `jv` and `yv` below the transition region against the program's tables as real polynomials (`epJ_ok`, `epY_ok`),
`e` being the exponent as computed.
-/
module

public import Mathri.Special.BesselJV.F32.Rug
public import Mathri.Special.BesselJV.F32.FnRest
public import Mathri.Special.BesselJV.F32.Tab
public import Mathri.Special.BesselJV.ExpCmp
import Mathri.Special.BesselJV.F32.Cells
import Mathri.Special.BesselV.F32.ExSpec
import Mathri.Special.BesselV.F32.CellAt
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

/-! ## The constants -/

private theorem le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra c
  have := pow_lt_pow_left₀ (not_le.1 c) hb (n := 2) (by norm_num)
  linarith only [h, this]

private theorem c0_near {y : ℝ} (hy : 0 < y) (h1 : (1 - 1 / 2 ^ 53) ^ 2 * (340 / (243 * 3.14159265358979323846)) ≤ y ^ 2)
    (h2 : y ^ 2 ≤ (1 + 1 / 2 ^ 53) ^ 2 * (340 / (243 * 3.14159265358979323847))) : |y - K0 * √sA| ≤ 1 / 2 ^ 53 * (K0 * √sA) := by
  have c : 0 < K0 * √sA := mul_pos K0_pos (Real.sqrt_pos.2 (by rw [sA]; norm_num))
  have e : (K0 * √sA) ^ 2 = 340 / (243 * Real.pi) := by
    rw [mul_pow, K0_sq, Real.sq_sqrt (by rw [sA]; norm_num), sA]; field_simp; norm_num
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hp := Real.pi_pos
  have u1 : 340 / (243 * Real.pi) ≤ 340 / (243 * 3.14159265358979323846) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [p1])
  have u2 : 340 / (243 * 3.14159265358979323847) ≤ 340 / (243 * Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [p2])
  rw [← e] at u1 u2
  have a := le_of_sq_le_sq (((mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_left u1 (by positivity : 0 ≤ (1 - 1 / 2 ^ 53 : ℝ) ^ 2))).trans h1) hy.le
  have b := le_of_sq_le_sq (h2.trans ((mul_le_mul_of_nonneg_left u2 (by positivity : 0 ≤ (1 + 1 / 2 ^ 53 : ℝ) ^ 2)).trans (mul_pow _ _ 2).ge)) (by positivity)
  rw [abs_le]; constructor <;> linarith only [a, b]

theorem kJ_ok : Fin64 (f64w 0x3fd9884533d43651) ∧ Re (val (f64w 0x3fd9884533d43651)) cEJ (1 / 2 ^ 53) := by
  obtain ⟨f, v⟩ := wq_ok (w := 0x3fd9884533d43651) (q := 0x19884533d43651 / 2 ^ 54) (by decide +kernel)
  refine ⟨f, ?_⟩
  have h := c0_near (y := 0x19884533d43651 / 2 ^ 54 * (KEJ / 2 ^ 60)) (by rw [KEJ]; positivity) (by rw [KEJ]; norm_num) (by rw [KEJ]; norm_num)
  have k0 : (0 : ℝ) < KEJ / 2 ^ 60 := by rw [KEJ]; positivity
  have e := cEJ_k
  push_cast at e
  rw [show (1152921504606846976 : ℝ) = 2 ^ 60 by norm_num] at e
  rw [Re, abs_of_pos cEJ_pos, v]
  rw [e, ← sub_mul, abs_mul, abs_of_pos k0, ← mul_assoc] at h
  push_cast; exact le_of_mul_le_mul_right h k0

theorem kY_ok : Fin64 (f64w 0xbfe9884533d43651) ∧ Re (val (f64w 0xbfe9884533d43651)) cEY (1 / 2 ^ 53) := by
  obtain ⟨f, v⟩ := wq_ok (w := 0xbfe9884533d43651) (q := -(0x19884533d43651 / 2 ^ 53)) (by decide +kernel)
  refine ⟨f, ?_⟩
  have h := c0_near (y := -(0x19884533d43651 / 2 ^ 53) * (KEY / 2 ^ 60)) (by rw [KEY]; norm_num) (by rw [KEY]; norm_num) (by rw [KEY]; norm_num)
  have k0 : (KEY : ℝ) / 2 ^ 60 < 0 := by rw [KEY]; norm_num
  have e := cEY_k
  push_cast at e
  rw [show (1152921504606846976 : ℝ) = 2 ^ 60 by norm_num] at e
  rw [Re, v]
  rw [e, ← sub_mul, abs_mul, abs_of_neg k0] at h
  rw [abs_of_neg cEY_neg]
  push_cast
  refine le_of_mul_le_mul_right (h.trans (le_of_eq ?_)) (neg_pos.2 k0)
  ring

theorem cE_sz : 1 / 4 ≤ cEJ ∧ cEJ ≤ 1 / 2 ∧ 1 / 2 ≤ -cEY ∧ -cEY ≤ 1 := by
  obtain ⟨f1, v1⟩ := wq_ok (w := 0x3fd9884533d43651) (q := 0x19884533d43651 / 2 ^ 54) (by decide +kernel)
  obtain ⟨f2, v2⟩ := wq_ok (w := 0xbfe9884533d43651) (q := -(0x19884533d43651 / 2 ^ 53)) (by decide +kernel)
  have a := kJ_ok.2
  have b := kY_ok.2
  rw [Re, abs_of_pos cEJ_pos, v1, abs_le] at a
  rw [Re, abs_of_neg cEY_neg, v2, abs_le] at b
  norm_num at a b ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [a.1, a.2, b.1, b.2]

/-! ## The product -/

/-- `√u·k·P·e^z`, with `|z| ≤ 300`: `C` is `k`, `p₀` is `P` within `ω`, and `z` is `z₀ + δ`. -/
theorem prod_ok (fma : Bool) {u k P z : Binary64} (fu : Fin64 u) (fk : Fin64 k) (fP : Fin64 P) (fz : Fin64 z) {U C p₀ z₀ δ ω : ℝ}
    (hu : BesselN.F32.Rl (val u) U (356 / 100)) (U0 : 1 / 2 ^ 130 ≤ U) (U1 : U ≤ 1) (hk : Re (val k) C (1 / 2 ^ 53)) (C0 : 1 / 4 ≤ |C|) (C1 : |C| ≤ 1)
    (hP : |val P - p₀| ≤ ω) (p0 : 1 / 4 ≤ |p₀|) (p1 : |p₀| ≤ 8 / 5) (w1 : ω ≤ 1 / 100) (z1 : |val z| ≤ 300) (ez : val z = z₀ + δ) (d1 : |δ| ≤ 1 / 2 ^ 26) :
    Fin64 (ExecFloat.Binary.sqrt u * k * P * exV fma z) ∧
      |val (ExecFloat.Binary.sqrt u * k * P * exV fma z) - (1 + δ) * (C * (√U * Real.exp z₀) * p₀)| ≤ (1001 / 1000 * ω + 1 / 2 ^ 41) * (|C| * (√U * Real.exp z₀)) := by
  have up : 0 < U := lt_of_lt_of_le (by positivity) U0
  have s0 : 1 / 2 ^ 65 ≤ √U := by
    rw [Real.le_sqrt' (by positivity)]; exact (le_of_eq (by rw [div_pow, one_pow, ← pow_mul])).trans U0
  have s1 : √U ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; exact U1⟩
  have sp : 0 < √U := lt_of_lt_of_le (by positivity) s0
  obtain ⟨fs, es⟩ := rl_sqrt fu hu (by norm_num) up (mid2 (m := 65) (n := 0) s0 (by rw [pow_zero]; exact s1) (by norm_num) (by norm_num))
  have rs : Re (val (ExecFloat.Binary.sqrt u)) (√U) (3 / 2 ^ 53) := by
    rw [BesselN.F32.Rl] at es; exact es.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have aC : 0 < |C| := lt_of_lt_of_le (by norm_num) C0
  have l1 : 1 / 2 ^ 67 ≤ |√U * C| := by
    rw [abs_mul, abs_of_pos sp]; exact le_trans (by norm_num) (mul_le_mul s0 C0 (by norm_num) sp.le)
  have l2 : |√U * C| ≤ 1 := by rw [abs_mul, abs_of_pos sp]; exact (mul_le_mul s1 C1 aC.le zero_le_one).trans (mul_one _).le
  obtain ⟨f1, r1⟩ := mul_rw fs fk rs hk (by positivity) (by norm_num)
    (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) l1) (l2.trans (one_le_pow₀ (by norm_num)))
  replace r1 := r1.mono (f := 7 / 2 ^ 53) (by norm_num)
  have ap : 0 < |p₀| := lt_of_lt_of_le (by norm_num) p0
  have w0 : 0 ≤ ω := (abs_nonneg _).trans hP
  have rP : Re (val P) p₀ (ω / |p₀|) := by rw [Re, div_mul_cancel₀ _ ap.ne']; exact hP
  have wp : ω / |p₀| ≤ 1 / 25 := by rw [div_le_iff₀ ap]; linarith only [w1, p0]
  have wp0 : 0 ≤ ω / |p₀| := by positivity
  have l3 : 1 / 2 ^ 69 ≤ |√U * C * p₀| := by
    rw [abs_mul]; exact le_trans (by norm_num) (mul_le_mul l1 p0 (by norm_num) (abs_nonneg _))
  have l4 : |√U * C * p₀| ≤ 2 := by
    rw [abs_mul]; exact (mul_le_mul l2 p1 ap.le zero_le_one).trans (by norm_num)
  obtain ⟨f2, r2⟩ := mul_rw f1 fP r1 rP (by positivity) (by norm_num at wp ⊢; linarith only [wp])
    (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) l3)
    (l4.trans (by calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
                  _ ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fX, eX⟩ := exV_ok fma fz (z1.trans (by norm_num))
  have rX : Re (val (exV fma z)) (Real.exp (val z)) (1 / 2 ^ 44) := by rw [Re, abs_of_pos (Real.exp_pos _)]; exact eX
  obtain ⟨za, zb⟩ := abs_le.1 z1
  have x1 : Real.exp (val z) ≤ 2 ^ 600 := by
    have := Real.add_one_le_exp (1 : ℝ)
    have l := Real.log_two_gt_d9
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 600), Real.log_pow, Real.exp_le_exp]; push_cast; linarith only [l, zb]
  have x0 : 1 / 2 ^ 600 ≤ Real.exp (val z) := by
    have l := Real.log_two_gt_d9
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / 2 ^ 600), one_div, Real.log_inv, Real.log_pow, Real.exp_le_exp]; push_cast; linarith only [l, za]
  have ex : 0 < Real.exp (val z) := Real.exp_pos _
  have r2' := r2.mono (f := ω / |p₀| + 10 / 2 ^ 53) (by
    have := mul_le_mul_of_nonneg_left wp (by positivity : (0 : ℝ) ≤ 7 / 2 ^ 53)
    norm_num at this ⊢; linarith only [this])
  obtain ⟨f3, r3⟩ := mul_rw f2 fX r2' rX (by positivity) (by norm_num at wp ⊢; linarith only [wp]) (by
      rw [abs_mul, abs_of_pos ex]
      refine le_trans ?_ (mul_le_mul l3 x0 (by positivity) (abs_nonneg _))
      rw [div_mul_div_comm, one_mul, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) (by
      rw [abs_mul, abs_of_pos ex]
      refine (mul_le_mul l4 x1 ex.le (by norm_num)).trans ?_
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨f3, ?_⟩
  replace r3 := r3.mono (f := ω / |p₀| + 11 / 10 / 2 ^ 44) (by norm_num at wp ⊢; linarith only [wp, wp0])
  rw [Re, abs_mul, abs_mul, abs_mul, abs_of_pos ex, abs_of_pos sp, ez, Real.exp_add] at r3
  have ed := Real.abs_exp_sub_one_sub_id_le (x := δ) (d1.trans (by norm_num))
  have dd : δ ^ 2 ≤ 1 / 2 ^ 52 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) d1 2).trans (by norm_num)
  have ed2 : |Real.exp δ| ≤ 1 + 1 / 2 ^ 25 := by
    have h := abs_le.1 (ed.trans dd)
    have h2 := abs_le.1 d1
    rw [abs_of_pos (Real.exp_pos _)]; norm_num at h h2 ⊢; linarith only [h.2, h2.2]
  rw [abs_of_pos (Real.exp_pos _)] at ed2
  have M0 : 0 < |C| * (√U * Real.exp z₀) := by positivity
  have t := abs_sub_le (val (ExecFloat.Binary.sqrt u * k * P * exV fma z)) (√U * C * p₀ * (Real.exp z₀ * Real.exp δ)) ((1 + δ) * (C * (√U * Real.exp z₀) * p₀))
  have t2 : |√U * C * p₀ * (Real.exp z₀ * Real.exp δ) - (1 + δ) * (C * (√U * Real.exp z₀) * p₀)| ≤ 1 / 2 ^ 52 * (|C| * (√U * Real.exp z₀) * (8 / 5)) := by
    rw [show √U * C * p₀ * (Real.exp z₀ * Real.exp δ) - (1 + δ) * (C * (√U * Real.exp z₀) * p₀) =
      (Real.exp δ - 1 - δ) * ((C * (√U * Real.exp z₀)) * p₀) by ring, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < √U * Real.exp z₀)]
    exact mul_le_mul (ed.trans dd) (mul_le_mul_of_nonneg_left p1 M0.le) (by positivity) (by positivity)
  have t3 : (ω / |p₀| + 11 / 10 / 2 ^ 44) * (√U * |C| * |p₀| * (Real.exp z₀ * Real.exp δ)) =
      (ω + 11 / 10 / 2 ^ 44 * |p₀|) * Real.exp δ * (|C| * (√U * Real.exp z₀)) := by field_simp
  rw [t3] at r3
  have t4 : (ω + 11 / 10 / 2 ^ 44 * |p₀|) * Real.exp δ ≤ (ω + 11 / 10 / 2 ^ 44 * (8 / 5)) * (1 + 1 / 2 ^ 25) :=
    mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left p1 (by positivity : (0 : ℝ) ≤ 11 / 10 / 2 ^ 44)]) ed2 (Real.exp_pos _).le (by positivity)
  have t5 := mul_le_mul_of_nonneg_right t4 M0.le
  have t6 := mul_nonneg w0 M0.le
  norm_num [-abs_mul] at r3 t2 t5 ⊢
  linarith only [r3, t, t2, t5, t6, M0]

end Mathri.Special.BesselJV.F32
