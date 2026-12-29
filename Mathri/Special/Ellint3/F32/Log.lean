/-
The logarithm and the arctangent of `ellint_3f` in binary64, from the kernels of `asinhf` (`Mathri.Asinh.lpF`) and `atan2f`
(`Mathri.Atan.atKF`), with the relative errors of their arguments: `lg_ap`, `at_ap`.
-/
module

public import Mathri.Special.F64.Ap
public import Mathri.Asinh.F32.Fn
public import Mathri.Log2.F64.Inst
public import Mathri.Atan.F32.Data
import Mathri.Asinh.F32.Kernel
import Mathri.Atan.F32.Arc
import Mathri.Atan.F32.AsinRed
import Mathri.Atan.F32.NoFma.AtApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `log(1 + u)`. -/
def lg (u : Binary64) : Binary64 := Mathri.Asinh.lpF Mathri.Log2.F64.Data.W u

/-- `arctan q`. -/
def atn (q : Binary64) : Binary64 := Mathri.Atan.atKF Mathri.Atan.F32.Data.W q

/-- The relative condition of `log(1 + u)` is at most 1. -/
theorem log_near {a A δ : ℝ} (A0 : 0 < A) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 100) (h : |a - A| ≤ δ * A) :
    |Real.log (1 + a) - Real.log (1 + A)| ≤ 102 / 100 * δ * Real.log (1 + A) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have dA := mul_le_mul_of_nonneg_right δ1 A0.le
  have pA : 0 < 1 + A := by linarith only [A0]
  have pa : 0 < 1 + a := by linarith only [A0, h1, dA]
  have low : A / (1 + A) ≤ Real.log (1 + A) := by
    have := Real.one_sub_inv_le_log_of_pos pA
    refine le_trans (le_of_eq ?_) this; field_simp; ring
  have t0 : 0 ≤ A / (1 + A) := by positivity
  have k := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 102 / 100 * δ)
  rw [abs_le]
  constructor
  · have := Real.log_le_sub_one_of_pos (div_pos pA pa)
    rw [Real.log_div pA.ne' pa.ne'] at this
    have e : (1 + A) / (1 + a) - 1 ≤ 102 / 100 * δ * (A / (1 + A)) := by
      rw [show (1 + A) / (1 + a) - 1 = (A - a) / (1 + a) by field_simp; ring, ← mul_div_assoc, div_le_div_iff₀ pa pA]
      have u : 1 + A ≤ 102 / 100 * (1 + a) := by linarith only [h1, dA, A0]
      have v := mul_le_mul_of_nonneg_left u (mul_nonneg δ0 A0.le)
      have w := mul_le_mul_of_nonneg_right (show A - a ≤ δ * A by linarith only [h1]) pA.le
      linarith only [v, w]
    linarith only [this, e, k]
  · have := Real.log_le_sub_one_of_pos (div_pos pa pA)
    rw [Real.log_div pa.ne' pA.ne'] at this
    have e : (1 + a) / (1 + A) - 1 ≤ 102 / 100 * δ * (A / (1 + A)) := by
      rw [show (1 + a) / (1 + A) - 1 = (a - A) / (1 + A) by field_simp; ring, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ pA.le
      linarith only [h2, mul_nonneg δ0 A0.le]
    linarith only [this, e, k]

/-- **The logarithm.** -/
theorem lg_ap' {k : ℝ} {n : ℕ} {u : Binary64} {U : ℝ} (h : Ap k n u U) (U0 : 0 < U) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 20) (hn : n ≤ 190) (hi : U ≤ 2 ^ 128) :
    Ap (103 / 100 * k + 5) (n + 1) (lg u) (Real.log (1 + U)) := by
  have p2 : (2 : ℝ) ^ n ≤ 2 ^ 190 := pow_le_pow_right₀ (by norm_num) hn
  have lo := h.lo.resolve_left U0.ne'
  have lo' : (1 : ℝ) / 2 ^ 190 ≤ U := (one_div_le_one_div_of_le (by positivity) p2).trans lo
  have hd : k / 2 ^ 52 ≤ 1 / 100 := by norm_num at hk ⊢; linarith only [hk]
  have e := h.err
  have a := abs_le.1 e
  have dU := mul_le_mul_of_nonneg_right hd U0.le
  have L0 : 0 < Real.log (1 + U) := Real.log_pos (by linarith only [U0])
  have v0 : 0 ≤ val u := by linarith only [a.1, dU, U0]
  obtain ⟨f, g⟩ := Mathri.Asinh.lpF_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst h.fin
    (by norm_num at lo' ⊢; linarith only [a.1, dU, lo']) (by norm_num at hi ⊢; linarith only [a.2, dU, hi])
  have c := log_near U0 (by positivity) hd e
  refine ⟨f, L0.le, .inr ?_, ?_, ?_⟩
  · have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + U by linarith only [U0])
    have q : 1 / 2 ^ (n + 1) ≤ 1 - (1 + U)⁻¹ := by
      rw [show 1 - (1 + U)⁻¹ = U / (1 + U) by field_simp; ring, pow_succ, div_le_div_iff₀ (by positivity) (by linarith only [U0])]
      have w := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).1 lo
      have p1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_left p1 U0.le
      linarith only [w, this]
    exact q.trans this
  · have := Real.log_le_sub_one_of_pos (show 0 < 1 + U by linarith only [U0])
    have h' := h.hi
    rw [pow_succ]; linarith only [this, h', U0]
  · have b := abs_sub_le (val (lg u)) (Real.log (1 + val u)) (Real.log (1 + U))
    change |val (lg u) - _| ≤ _ at g
    have d := (abs_le.1 c).2
    have m := mul_le_mul_of_nonneg_right hd L0.le
    norm_num at b c d g m ⊢
    have m' := mul_nonneg k0 L0.le
    linarith only [b, c, d, g, m, L0, m']

theorem lg_ap {k : ℝ} {n : ℕ} {u : Binary64} {U : ℝ} (h : Ap k n u U) (U0 : 0 < U) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 20) (hn : n ≤ 128) :
    Ap (103 / 100 * k + 5) (n + 1) (lg u) (Real.log (1 + U)) :=
  lg_ap' h U0 k0 hk (by omega) (h.hi.trans (pow_le_pow_right₀ (by norm_num) hn))

/-- `arctan` has a relative condition of at most 1. -/
theorem atan_near {a A : ℝ} (A0 : 0 ≤ A) (A1 : A ≤ 1) : |Real.arctan a - Real.arctan A| ≤ |a - A| ∧ A ≤ 2 * Real.arctan A := by
  constructor
  · have := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.arctan) (C := 1) (s := Set.univ) (x := A) (y := a)
      (fun x _ => Real.differentiableAt_arctan x) (fun x _ => by
        rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
        linarith only [sq_nonneg x]) convex_univ trivial trivial
    simpa using this
  · linarith only [Mathri.Atan.arctan_ge A0 A1, A0]

/-- **The arctangent.** -/
theorem at_ap {k : ℝ} {n : ℕ} {q : Binary64} {Q : ℝ} (h : Ap k n q Q) (Q1 : Q ≤ 1) (q1 : val q ≤ 1) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 20) (hn : n ≤ 190) :
    Ap (2 * k + 5) (n + 1) (atn q) (Real.arctan Q) := by
  have p2 : (2 : ℝ) ^ n ≤ 2 ^ 190 := pow_le_pow_right₀ (by norm_num) hn
  have hd : k / 2 ^ 52 ≤ 1 / 100 := by norm_num at hk ⊢; linarith only [hk]
  have e := h.err
  have a := abs_le.1 e
  have dU := mul_le_mul_of_nonneg_right hd h.nn
  have v0 : 0 ≤ val q := by linarith only [a.1, dU, h.nn]
  obtain ⟨n1, n2⟩ := atan_near (a := val q) h.nn Q1
  have L0 : 0 ≤ Real.arctan Q := by linarith only [n2, h.nn]
  have hη : val q = 0 ∨ Mathri.F64.η ≤ val q / 2 ^ 800 := by
    rcases h.lo with z | lo
    · left; rw [z, sub_zero, mul_zero] at e; exact abs_nonpos_iff.1 e
    · right
      have lo' : (1 : ℝ) / 2 ^ 190 ≤ Q := (one_div_le_one_div_of_le (by positivity) p2).trans lo
      have : (1 : ℝ) / 2 ^ 191 ≤ val q := by norm_num at lo' ⊢; linarith only [a.1, dU, lo']
      have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 800)
      exact (Mathri.Atan.η_tiny.trans (by norm_num)).trans this
  obtain ⟨f, g⟩ := Mathri.Atan.atK_q Mathri.Atan.F32.Data.inst h.fin v0 q1 hη
  change |val (atn q) - _| ≤ _ at g
  refine ⟨f, L0, ?_, ?_, ?_⟩
  · rcases h.lo with z | lo
    · left; rw [z, Real.arctan_zero]
    · right; rw [pow_succ, show (1 : ℝ) / (2 ^ n * 2) = 1 / 2 ^ n / 2 by field_simp]; linarith only [lo, n2]
  · have := Real.arctan_lt_pi_div_two Q
    have p := Real.pi_lt_four
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith only [this, p, Real.arctan_lt_pi_div_two Q]
  · have b := abs_sub_le (val (atn q)) (Real.arctan (val q)) (Real.arctan Q)
    have c := n1.trans e
    have c' : k / 2 ^ 52 * Q ≤ k / 2 ^ 52 * (2 * Real.arctan Q) := mul_le_mul_of_nonneg_left n2 (by positivity)
    have d := (abs_le.1 (c.trans c')).2
    have m := mul_le_mul_of_nonneg_right hd L0
    unfold Mathri.F64.u at g
    norm_num at b c c' d g m ⊢
    have m' := mul_nonneg k0 L0
    linarith only [b, c, c', d, g, m, L0, m']

end Mathri.Special.Ellint3.F32
