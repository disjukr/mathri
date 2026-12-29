/-
The kernel of the binary64 `powm1` near 0: for `t ≈ p + q`, `2^-32 ≤ |p| ≤ 7/80` and `|q| ≤ 2^-50·|p|`, in
round-to-nearest, with FMA (`b`) or without,

    e^t - 1 ≈ p + (p²·S(p) + (q·p + q))        S of degree 8, the Taylor series of (e^p - 1 - p)/p²

The parenthesis is below `|p|/16` and its roundings (`Mathri.IR.SL`) below `0.29·2^-53·|p|`, so that the result is
within an ulp (`near_spec`).
-/
module

public import Mathri.F64.EFT
public import Mathri.Special.Powm1.F64.Data
public import Mathri.F64.MulAdd
public import Mathri.F64.Split
import Mathri.Pow.F64.CR.DdSL
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `S(p)`, by Estrin's scheme; `p2 = p²`. -/
def nearQ (b : Bool) (p p2 : Binary64) : Binary64 :=
  let p4 := p2 * p2
  ma b p4 (ma b p4 (d64 Data.e8) (ma b p2 (ma b (d64 Data.e7) p (d64 Data.e6)) (ma b (d64 Data.e5) p (d64 Data.e4))))
    (ma b p2 (ma b (d64 Data.e3) p (d64 Data.e2)) (ma b (d64 Data.e1) p (d64 Data.e0)))

/-- `p²·S(p) + (q·p + q)`. -/
def nearS (b : Bool) (p q : Binary64) : Binary64 :=
  let p2 := p * p
  ma b p2 (nearQ b p p2) (ma b q p q)

/-- The kernel on `[q, p, …]`. -/
def nearIR (b : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [p2, q, p, …]
  .note (.rem "e^(p + q) - 1 = p + (p^2*s(p) + (q*p + q)), s ~= (e^p - 1 - p)/p^2, its Taylor series to degree 8.")
  <| .let_ "p2" (.mul64 (v# 1) (v# 1))
  -- [p4, p2, q, p, …]
  (.let_ "p4" (.mul64 (v# 0) (v# 0))
  -- [s0, p4, p2, q, p, …]
  (.let_ "s0" (maIR b (v# 1) (maIR b (.f64 Data.e3) (v# 3) (.f64 Data.e2)) (maIR b (.f64 Data.e1) (v# 3) (.f64 Data.e0)))
  -- [s1, s0, p4, p2, q, p, …]
  (.let_ "s1" (maIR b (v# 1) (.f64 Data.e8)
      (maIR b (v# 2) (maIR b (.f64 Data.e7) (v# 4) (.f64 Data.e6)) (maIR b (.f64 Data.e5) (v# 4) (.f64 Data.e4))))
  -- [s, s1, s0, p4, p2, q, p, …]
  (.let_ "s" (maIR b (v# 2) (v# 0) (v# 1))
    (.add64 (v# 6) (maIR b (v# 4) (v# 0) (maIR b (v# 5) (v# 6) (v# 5))))))))

theorem nearIR_eval (b : Bool) (pool : Nat → Binary32) {Γ : List Ty} (p q : Binary64) (ρ : Env Γ) :
    (nearIR b).evalP pool (.cons q (.cons p ρ)) = p + nearS b p q := by
  cases b <;> rfl

/-! ## The roundings -/

/-- The real that `nearS` stands for. -/
noncomputable def nearI (p q : ℝ) : ℝ :=
  p * p * (p * p * (p * p) * (p * p * (p * p) * val (d64 Data.e8) + (p * p * (val (d64 Data.e7) * p + val (d64 Data.e6)) +
      (val (d64 Data.e5) * p + val (d64 Data.e4)))) +
    (p * p * (val (d64 Data.e3) * p + val (d64 Data.e2)) + (val (d64 Data.e1) * p + val (d64 Data.e0)))) +
    (q * p + q)

private def ops (b : Bool) : List SL.Op := if b then Data.opsF else Data.opsN

private theorem run_eq (b : Bool) (p q : Binary64) :
    (SL.run (ops b) [q, p]).getD 0 (SL.word 0) = nearS b p q := by
  cases b <;> rfl

private theorem irun_eq (b : Bool) (p q : Binary64) (P Q : ℝ) :
    (SL.irun (ops b) [q, p] [Q, P]).getD 0 0 = nearI P Q := by
  cases b <;> rfl

/-- `ρ = |p|` in `[2^-32, 7/80]`. -/
private def cfg : SL.Cfg := ⟨7 * 2 ^ 252 / 5 + 1, 32⟩

private def avs : List SL.AV := [⟨2 ^ 206, 0, 0, 1, 1074⟩, ⟨2 ^ 256, 0, 0, 1, 1074⟩]

private theorem chk_ok (b : Bool) : SL.chk cfg (ops b) avs 0 1 (2 ^ 252) 0 (37 * 2 ^ 196) = true := by
  cases b <;> decide +kernel

/-- **The low part**: within `0.29·2^-53·|p|`. -/
theorem nearS_spec (b : Bool) {p q : Binary64} (fp : Fin64 p) (fq : Fin64 q)
    (h1 : 1 / 2 ^ 32 ≤ |val p|) (h2 : |val p| ≤ 7 / 80) (hq : |val q| ≤ 1 / 2 ^ 50 * |val p|) :
    Fin64 (nearS b p q) ∧ |nearI (val p) (val q)| ≤ 1 / 16 * |val p| ∧
      |val (nearS b p q) - nearI (val p) (val q)| ≤ 37 / 2 ^ 60 * |val p| := by
  have h0 := abs_nonneg (val p)
  have ok : cfg.Ok |val p| := by
    refine ⟨h0, h2.trans (by norm_num), ?_, .inr ?_⟩
    · rw [SL.S_eq]
      show _ ≤ (((7 * 2 ^ 252 / 5 + 1 : ℕ)) : ℝ)
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      refine this.trans ?_
      rw [show (7 / 80 : ℝ) * 2 ^ 256 = 7 * 2 ^ 252 / 5 by norm_num, div_le_iff₀ (by norm_num)]
      exact_mod_cast (by decide : 7 * 2 ^ 252 ≤ (7 * 2 ^ 252 / 5 + 1) * 5)
    · unfold cfg
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 32)
      refine le_trans ?_ this; norm_num
  have g : SL.Goods |val p| avs [q, p] [val q, val p] := by
    refine ⟨SL.good_exact fq ?_ ?_ h0 (by norm_num), SL.good_exact fp ?_ ?_ h0 (by norm_num), trivial⟩
    · push_cast; rw [pow_one]; refine hq.trans (le_of_eq ?_); norm_num
    · simp
    · push_cast; rw [pow_one]; refine le_of_eq ?_; norm_num
    · simp
  obtain ⟨f, m, -, e⟩ := SL.chk_spec ok g (chk_ok b)
  rw [run_eq, irun_eq, pow_one] at *
  exact ⟨f, m.trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num) h0),
    e.trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num) h0)⟩

/-! ## The series -/

/-- The Taylor polynomial of `(e^p - 1 - p)/p²`. -/
noncomputable def tayS (p : ℝ) : ℝ :=
  1/2 + 1/6 * p + 1/24 * p ^ 2 + 1/120 * p ^ 3 + 1/720 * p ^ 4 + 1/5040 * p ^ 5 + 1/40320 * p ^ 6 +
    1/362880 * p ^ 7 + 1/3628800 * p ^ 8

private theorem tay_err {p : ℝ} (hp : |p| ≤ 7 / 80) :
    |Real.exp p - 1 - (p + p ^ 2 * tayS p)| ≤ 1 / 2 ^ 60 * |p| := by
  have h := Real.exp_bound (x := p) (hp.trans (by norm_num)) (n := 11) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h
  have e : Real.exp p - 1 - (p + p ^ 2 * tayS p) = Real.exp p - (0 + p ^ 0 / ((1 : ℕ) : ℝ) + p ^ 1 / ((0 + 1) * 1 : ℕ) +
      p ^ 2 / ((1 + 1) * ((0 + 1) * 1) : ℕ) + p ^ 3 / ((2 + 1) * ((1 + 1) * ((0 + 1) * 1)) : ℕ) +
      p ^ 4 / 24 + p ^ 5 / 120 + p ^ 6 / 720 + p ^ 7 / 5040 + p ^ 8 / 40320 + p ^ 9 / 362880 + p ^ 10 / 3628800) := by
    unfold tayS; push_cast; ring
  have k : |p| ^ 11 * (12 / (39916800 * 11)) ≤ 1 / 2 ^ 60 * |p| := by
    have k1 := pow_le_pow_left₀ (abs_nonneg p) hp 10
    have k2 := mul_le_mul_of_nonneg_right k1 (abs_nonneg p)
    have k3 : (7 / 80 : ℝ) ^ 10 * (12 / (39916800 * 11)) ≤ 1 / 2 ^ 60 := by norm_num
    have k4 := mul_le_mul_of_nonneg_right k3 (abs_nonneg p)
    rw [show |p| ^ 11 = |p| ^ 10 * |p| by ring]
    linarith only [k2, k4]
  refine le_trans ?_ k
  rw [e]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1
  · push_cast; rfl

/-- What the kernel stands for, against the series. -/
private theorem ideal_err {p q : ℝ} (hp : |p| ≤ 7 / 80) :
    |nearI p q - (p ^ 2 * tayS p + (q * p + q))| ≤ 1 / 2 ^ 58 * |p| := by
  have h0 := abs_nonneg p
  have c := fun (i : ℕ) => pow_le_pow_left₀ h0 hp i
  have t : ∀ (d : ℝ) (i : ℕ), |d| ≤ 1 / 2 ^ 55 → |d * p ^ i| ≤ 1 / 2 ^ 55 * (7 / 80) ^ i := fun d i hd => by
    rw [abs_mul, abs_pow]; exact mul_le_mul hd (c i) (by positivity) (by norm_num)
  have t0 := t _ 0 Data.e0_ok
  have t1 := t _ 1 Data.e1_ok
  have t2 := t _ 2 Data.e2_ok
  have t3 := t _ 3 Data.e3_ok
  have t4 := t _ 4 Data.e4_ok
  have t5 := t _ 5 Data.e5_ok
  have t6 := t _ 6 Data.e6_ok
  have t7 := t _ 7 Data.e7_ok
  have t8 := t _ 8 Data.e8_ok
  have e : nearI p q - (p ^ 2 * tayS p + (q * p + q)) = p * (p * ((val (d64 Data.e0) - 1/2) * p ^ 0 +
      (val (d64 Data.e1) - 1/6) * p ^ 1 + (val (d64 Data.e2) - 1/24) * p ^ 2 + (val (d64 Data.e3) - 1/120) * p ^ 3 +
      (val (d64 Data.e4) - 1/720) * p ^ 4 + (val (d64 Data.e5) - 1/5040) * p ^ 5 + (val (d64 Data.e6) - 1/40320) * p ^ 6 +
      (val (d64 Data.e7) - 1/362880) * p ^ 7 + (val (d64 Data.e8) - 1/3628800) * p ^ 8)) := by
    unfold nearI tayS; ring
  rw [e, abs_mul, mul_comm, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ h0
  have fin : ∀ z : ℝ, |z| ≤ 9 / 2 ^ 58 → |p| * |z| ≤ 1 / 2 ^ 58 := fun z hz =>
    (mul_le_mul hp hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine fin _ ?_
  rw [abs_le] at t0 t1 t2 t3 t4 t5 t6 t7 t8 ⊢
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  constructor <;> linarith only [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
    t7.1, t7.2, t8.1, t8.2]

/-- The part of `q`: linear, to well below an ulp. -/
private theorem low_err {p q : ℝ} (hp : |p| ≤ 7 / 80) (hq : |q| ≤ 1 / 2 ^ 50 * |p|) :
    |Real.exp (p + q) - 1 - (Real.exp p - 1 + (q * p + q))| ≤ 1 / 2 ^ 57 * |p| := by
  have h0 := abs_nonneg p
  have q0 := abs_nonneg q
  have q1 : |q| ≤ 1 / 2 ^ 50 := hq.trans (by linarith only [hp])
  have a := Real.abs_exp_sub_one_sub_id_le (x := q) (q1.trans (by norm_num))
  have b := Real.abs_exp_sub_one_sub_id_le (x := p) (hp.trans (by norm_num))
  have c := Real.abs_exp_sub_one_le (x := p) (hp.trans (by norm_num))
  have c' : Real.exp p ≤ 2 := by have := le_abs_self (Real.exp p - 1); linarith only [this, c, hp]
  have e : Real.exp (p + q) - 1 - (Real.exp p - 1 + (q * p + q)) =
      Real.exp p * (Real.exp q - 1 - q) + q * (Real.exp p - 1 - p) := by rw [Real.exp_add]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos p)]
  have d1 := mul_le_mul c' a (abs_nonneg _) (by norm_num)
  have d2 := mul_le_mul hq b (abs_nonneg _) (by positivity)
  have s1 : q ^ 2 ≤ 1 / 2 ^ 90 * |p| := by
    rw [← sq_abs, sq]
    have := mul_le_mul q1 hq q0 (by norm_num)
    linarith only [this, h0]
  have s2 : p ^ 2 ≤ 1 / 130 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ h0 hp 2).trans (by norm_num)
  have d3 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 1 / 2 ^ 50 * |p|)
  linarith only [d1, d2, d3, s1, h0]

/-- **Near 0**: `p + nearS p q` is within an ulp of `e^t - 1`, for `p + q` within `2^-59·|p|` of `t`. -/
theorem near_spec (b : Bool) {p q : Binary64} (fp : Fin64 p) (fq : Fin64 q) {t : ℝ}
    (h1 : 1 / 2 ^ 32 ≤ |val p|) (h2 : |val p| ≤ 7 / 80) (hq : |val q| ≤ 1 / 2 ^ 50 * |val p|)
    (ht : |val p + val q - t| ≤ 1 / 2 ^ 59 * |val p|) :
    Fin64 (p + nearS b p q) ∧ |val (p + nearS b p q) - (Real.exp t - 1)| ≤ ulp (Real.exp t - 1) := by
  obtain ⟨f, m, e⟩ := nearS_spec b fp fq h1 h2 hq
  have i := ideal_err (q := val q) h2
  have s := tay_err h2
  have l := low_err h2 hq
  have h0 := abs_nonneg (val p)
  set N := val (nearS b p q)
  set P := val p
  set Q := val q
  have fs : Fin64 (p + nearS b p q) := add_fin fp f (le_2_1023 (by
    have a := abs_add_le P N
    have b := abs_sub_abs_le_abs_sub N (nearI P Q)
    linarith only [a, b, m, e, h2, h0]))
  refine ⟨fs, ?_⟩
  rw [add_val fs]
  -- the argument
  have d1 : |t - (P + Q)| ≤ 1 / 2 ^ 59 * |P| := by rw [abs_sub_comm]; exact ht
  have r := Real.abs_exp_sub_one_le (x := t - (P + Q)) (d1.trans (by linarith only [h2]))
  have q1 : |Q| ≤ 1 / 100 := hq.trans (by linarith only [h2])
  have ep : Real.exp (P + Q) ≤ 6 / 5 := by
    have k : |P + Q| ≤ 1 / 10 := (abs_add_le _ _).trans (by linarith only [h2, hq])
    have := Real.abs_exp_sub_one_sub_id_le (x := P + Q) (k.trans (by norm_num))
    have k2 : (P + Q) ^ 2 ≤ 1 / 100 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) k 2).trans (by norm_num)
    linarith only [(abs_le.1 this).2, k2, (abs_le.1 k).2]
  have w : |(Real.exp t - 1) - (Real.exp (P + Q) - 1)| ≤ 5 / 2 ^ 60 * |P| := by
    rw [show (Real.exp t - 1) - (Real.exp (P + Q) - 1) = Real.exp (P + Q) * (Real.exp (t - (P + Q)) - 1) by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel]; ring, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := mul_le_mul ep r (abs_nonneg _) (by norm_num)
    linarith only [this, d1, h0]
  have tot : |P + N - (Real.exp t - 1)| ≤ 1 / 2 ^ 54 * (9 / 10) * |P| := by
    have a1 := abs_le.1 e
    have a2 := abs_le.1 i
    have a3 := abs_le.1 s
    have a4 := abs_le.1 l
    have a5 := abs_le.1 w
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, h0]
  refine faithful (tot.trans ?_)
  have hu := ulp_ge (Real.exp t - 1)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have low : 9 / 10 * |P| ≤ |Real.exp t - 1| := by
    have a := abs_sub_abs_le_abs_sub P (Real.exp t - 1)
    have b := abs_sub_le P (P + N) (Real.exp t - 1)
    rw [show P - (P + N) = -N by ring, abs_neg] at b
    have c := abs_sub_abs_le_abs_sub N (nearI P Q)
    linarith only [a, b, c, m, e, tot, h0]
  linarith only [hu, low]

end Mathri.Special.Powm1.F64
