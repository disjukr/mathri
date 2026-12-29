/-
The polynomials of `rel_entr` and `kl_div` near `x = y`, by Estrin's scheme, in round-to-nearest, with
FMA (`b`) or without:

    q8(w)  ≈ 1/2 + w/3 + ... + w^7/9         within 2^-50, for binary32 (`q8_spec`)
    q13(w) ≈ 1/3 + w/4 + ... + w^12/15       within 23·2^-57, for binary64 (`q13_spec`)

at a rounded `w`, against the real it stands for. The roundings are bounded by `Mathri.IR.SL`.
-/
module

public import Mathri.Special.RelEntr.Data
public import Mathri.Special.RelEntr.Real
public import Mathri.F64.MulAdd
import Mathri.IR.SL.Sound

@[expose] public section

namespace Mathri.Special.RelEntr

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `c0 + c1·w + ... + c7·w^7`. -/
def q8 (b : Bool) (w : Binary64) : Binary64 :=
  let w2 := w * w
  ma b (w2 * w2) (ma b w2 (ma b (d64 Data.c7) w (d64 Data.c6)) (ma b (d64 Data.c5) w (d64 Data.c4)))
    (ma b w2 (ma b (d64 Data.c3) w (d64 Data.c2)) (ma b (d64 Data.c1) w (d64 Data.c0)))

/-- `q8` on `[w, …]`. -/
def q8IR (b : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [w2, w, …]
  .let_ "w2" (.mul64 (v# 0) (v# 0))
  (maIR b (.mul64 (v# 0) (v# 0))
    (maIR b (v# 0) (maIR b (.f64 Data.c7) (v# 1) (.f64 Data.c6)) (maIR b (.f64 Data.c5) (v# 1) (.f64 Data.c4)))
    (maIR b (v# 0) (maIR b (.f64 Data.c3) (v# 1) (.f64 Data.c2)) (maIR b (.f64 Data.c1) (v# 1) (.f64 Data.c0))))

theorem q8IR_eval (b : Bool) (pool : Nat → Binary32) {Γ : List Ty} (w : Binary64) (ρ : Env Γ) :
    (q8IR b).evalP pool (.cons w ρ) = q8 b w := by
  cases b <;> rfl

/-- `c1 + c2·w + ... + c13·w^12`. -/
def q13 (b : Bool) (w : Binary64) : Binary64 :=
  let w2 := w * w
  let w4 := w2 * w2
  ma b (w4 * w4)
    (ma b w4 (d64 Data.c13) (ma b w2 (ma b (d64 Data.c12) w (d64 Data.c11)) (ma b (d64 Data.c10) w (d64 Data.c9))))
    (ma b w4 (ma b w2 (ma b (d64 Data.c8) w (d64 Data.c7)) (ma b (d64 Data.c6) w (d64 Data.c5)))
      (ma b w2 (ma b (d64 Data.c4) w (d64 Data.c3)) (ma b (d64 Data.c2) w (d64 Data.c1))))

/-- `q13` on `[w, …]`. -/
def q13IR (b : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [w2, w, …]
  .let_ "w2" (.mul64 (v# 0) (v# 0))
  -- [w4, w2, w, …]
  (.let_ "w4" (.mul64 (v# 0) (v# 0))
  -- [q0, w4, w2, w, …]
  (.let_ "q0" (maIR b (v# 0)
      (maIR b (v# 1) (maIR b (.f64 Data.c8) (v# 2) (.f64 Data.c7)) (maIR b (.f64 Data.c6) (v# 2) (.f64 Data.c5)))
      (maIR b (v# 1) (maIR b (.f64 Data.c4) (v# 2) (.f64 Data.c3)) (maIR b (.f64 Data.c2) (v# 2) (.f64 Data.c1))))
  -- [q1, q0, w4, w2, w, …]
  (.let_ "q1" (maIR b (v# 1) (.f64 Data.c13)
      (maIR b (v# 2) (maIR b (.f64 Data.c12) (v# 3) (.f64 Data.c11)) (maIR b (.f64 Data.c10) (v# 3) (.f64 Data.c9))))
    (maIR b (.mul64 (v# 2) (v# 2)) (v# 0) (v# 1)))))

theorem q13IR_eval (b : Bool) (pool : Nat → Binary32) {Γ : List Ty} (w : Binary64) (ρ : Env Γ) :
    (q13IR b).evalP pool (.cons w ρ) = q13 b w := by
  cases b <;> rfl

/-! ## The roundings -/

/-- `1/3 + w/4 + ... + w^12/15`. -/
noncomputable def ser1 (w : ℝ) : ℝ := ∑ i ∈ Finset.range 13, w ^ i / (i + 3)

theorem ser_14 (w : ℝ) : ser 14 w = 1 / 2 + w * ser1 w := by
  rw [ser, Finset.sum_range_succ', ser1, Finset.mul_sum, add_comm]
  congr 1
  · push_cast; norm_num
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; rw [show (i : ℝ) + 1 + 2 = i + 3 by ring]; ring

private noncomputable def i8 (w : ℝ) : ℝ :=
  w * w * (w * w) * (w * w * (val (d64 Data.c7) * w + val (d64 Data.c6)) + (val (d64 Data.c5) * w + val (d64 Data.c4))) +
    (w * w * (val (d64 Data.c3) * w + val (d64 Data.c2)) + (val (d64 Data.c1) * w + val (d64 Data.c0)))

private noncomputable def i13 (w : ℝ) : ℝ :=
  w * w * (w * w) * (w * w * (w * w)) *
      (w * w * (w * w) * val (d64 Data.c13) + (w * w * (val (d64 Data.c12) * w + val (d64 Data.c11)) +
        (val (d64 Data.c10) * w + val (d64 Data.c9)))) +
    (w * w * (w * w) * (w * w * (val (d64 Data.c8) * w + val (d64 Data.c7)) +
        (val (d64 Data.c6) * w + val (d64 Data.c5))) +
      (w * w * (val (d64 Data.c4) * w + val (d64 Data.c3)) + (val (d64 Data.c2) * w + val (d64 Data.c1))))

private def ops (n : Bool) (b : Bool) : List SL.Op :=
  if n then (if b then Data.ops13F else Data.ops13N) else (if b then Data.ops8F else Data.ops8N)

private theorem run8 (b : Bool) (w : Binary64) : (SL.run (ops false b) [w]).getD 0 (SL.word 0) = q8 b w := by
  cases b <;> rfl
private theorem run13 (b : Bool) (w : Binary64) : (SL.run (ops true b) [w]).getD 0 (SL.word 0) = q13 b w := by
  cases b <;> rfl
private theorem irun8 (b : Bool) (w : Binary64) (W : ℝ) : (SL.irun (ops false b) [w] [W]).getD 0 0 = i8 W := by
  cases b <;> rfl
private theorem irun13 (b : Bool) (w : Binary64) (W : ℝ) : (SL.irun (ops true b) [w] [W]).getD 0 0 = i13 W := by
  cases b <;> rfl

/-- In units of `2^-256`; no power of `w` is kept. -/
private def cfg : SL.Cfg := ⟨2 ^ 256, 0⟩
/-- `|w| ≤ 1/15` within `2^-56`, and `|w| ≤ 1/16` within `2^-57`. -/
private def avs (n : Bool) : List SL.AV :=
  if n then [⟨2 ^ 252, 0, 2 ^ 199, 0, 1074⟩] else [⟨2 ^ 256 / 15 + 1, 0, 2 ^ 200, 0, 1074⟩]

private theorem ok8 (b : Bool) : ((SL.absRun cfg (ops false b) (avs false)).bind (·[0]?)).any
    (fun a => a.p == 0 && a.e ≤ 2 ^ 205) = true := by cases b <;> decide +kernel
private theorem ok13 (b : Bool) : ((SL.absRun cfg (ops true b) (avs true)).bind (·[0]?)).any
    (fun a => a.p == 0 && a.e ≤ 9 * 2 ^ 200) = true := by cases b <;> decide +kernel

private theorem run_spec {n : Bool} {os : List SL.Op} {E : ℕ}
    (hk : ((SL.absRun cfg os (avs n)).bind (·[0]?)).any (fun a => a.p == 0 && a.e ≤ E) = true)
    {w : Binary64} {W : ℝ} (fw : Fin64 w) (hW : |W| ≤ if n then 1 / 16 else 1 / 15)
    (hw : |val w - W| ≤ if n then 1 / 2 ^ 57 else 1 / 2 ^ 56) :
    Fin64 ((SL.run os [w]).getD 0 (SL.word 0)) ∧
      |val ((SL.run os [w]).getD 0 (SL.word 0)) - (SL.irun os [w] [W]).getD 0 0| ≤ E / 2 ^ 256 := by
  have ok : cfg.Ok 1 := by
    refine ⟨by norm_num, le_rfl, ?_, .inr ?_⟩ <;> rw [cfg]
    · rw [SL.S_eq]; push_cast; norm_num
    · norm_num
  have g : SL.Goods 1 (avs n) [w] [W] := by
    cases n <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hW hw <;>
      refine ⟨⟨fw, ?_, ?_, ?_, ?_⟩, trivial⟩ <;> (try rw [SL.S_eq])
    all_goals first
      | (intro h; exact absurd h (by norm_num))
      | (simp only [Nat.cast_zero, zero_mul]; positivity)
      | (have := mul_le_mul_of_nonneg_right hW (by positivity : (0 : ℝ) ≤ 2 ^ 256)
         refine this.trans ?_; norm_num)
      | (have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℝ) ≤ 2 ^ 256)
         refine this.trans ?_; norm_num)
  cases hr : SL.absRun cfg os (avs n) with
  | none => rw [hr] at hk; simp at hk
  | some as =>
    rw [hr] at hk
    cases h0 : as[0]? with
    | none => simp [h0] at hk
    | some a =>
      simp only [Option.bind_some, h0, Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
      obtain ⟨f, h⟩ := SL.goods_get (SL.absRun_good ok os g hr) h0
      refine ⟨f, ?_⟩
      have he := h.e
      rw [hk.1, pow_zero, mul_one, SL.S_eq] at he
      rw [le_div_iff₀ (by positivity)]
      exact he.trans (by exact_mod_cast hk.2)

/-- The coefficients against their words. -/
private theorem coef_err {w : ℝ} (hw : |w| ≤ 1 / 15) (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, |d i| ≤ 1 / 2 ^ 55) : |∑ i, d i * w ^ (i : ℕ)| ≤ 1 / 2 ^ 55 * (15 / 14) := by
  have h0 := abs_nonneg w
  have t : ∀ i : Fin n, |d i * w ^ (i : ℕ)| ≤ 1 / 2 ^ 55 * (1 / 15) ^ (i : ℕ) := fun i => by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hd i) (pow_le_pow_left₀ h0 hw _) (by positivity) (by norm_num)
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => t i)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 15 : ℝ) ^ i), geom_sum_eq (by norm_num)]
  have : 0 < (1 / 15 : ℝ) ^ n := by positivity
  generalize (1 / 15 : ℝ) ^ n = c at *
  rw [show (c - 1) / (1 / 15 - 1) = 15 / 14 * (1 - c) by ring]
  linarith only [this]

private theorem i8_err {w : ℝ} (hw : |w| ≤ 1 / 15) : |i8 w - ser 8 w| ≤ 1 / 2 ^ 55 * (15 / 14) := by
  have h := coef_err hw 8 ![val (d64 Data.c0) - 1/2, val (d64 Data.c1) - 1/3, val (d64 Data.c2) - 1/4,
    val (d64 Data.c3) - 1/5, val (d64 Data.c4) - 1/6, val (d64 Data.c5) - 1/7, val (d64 Data.c6) - 1/8,
    val (d64 Data.c7) - 1/9] (by
      intro i; fin_cases i
      exacts [Data.c0_ok, Data.c1_ok, Data.c2_ok, Data.c3_ok, Data.c4_ok, Data.c5_ok, Data.c6_ok, Data.c7_ok])
  refine le_trans (le_of_eq (congrArg _ ?_)) h
  rw [i8, ser]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
    Fin.val_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast; ring

private theorem i13_err {w : ℝ} (hw : |w| ≤ 1 / 15) : |i13 w - ser1 w| ≤ 1 / 2 ^ 55 * (15 / 14) := by
  have h := coef_err hw 13 ![val (d64 Data.c1) - 1/3, val (d64 Data.c2) - 1/4, val (d64 Data.c3) - 1/5,
    val (d64 Data.c4) - 1/6, val (d64 Data.c5) - 1/7, val (d64 Data.c6) - 1/8, val (d64 Data.c7) - 1/9,
    val (d64 Data.c8) - 1/10, val (d64 Data.c9) - 1/11, val (d64 Data.c10) - 1/12, val (d64 Data.c11) - 1/13,
    val (d64 Data.c12) - 1/14, val (d64 Data.c13) - 1/15] (by
      intro i; fin_cases i
      exacts [Data.c1_ok, Data.c2_ok, Data.c3_ok, Data.c4_ok, Data.c5_ok, Data.c6_ok, Data.c7_ok, Data.c8_ok,
        Data.c9_ok, Data.c10_ok, Data.c11_ok, Data.c12_ok, Data.c13_ok])
  refine le_trans (le_of_eq (congrArg _ ?_)) h
  rw [i13, ser1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
    Fin.val_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast; ring

/-- **`q8`** at a `w` within `2^-56` of `W`. -/
theorem q8_spec (b : Bool) {w : Binary64} {W : ℝ} (fw : Fin64 w) (hW : |W| ≤ 1 / 15)
    (hw : |val w - W| ≤ 1 / 2 ^ 56) : Fin64 (q8 b w) ∧ |val (q8 b w) - ser 8 W| ≤ 1 / 2 ^ 50 := by
  obtain ⟨f, e⟩ := run_spec (ok8 b) fw hW hw
  rw [run8, irun8] at *
  refine ⟨f, (abs_sub_le _ (i8 W) _).trans ((add_le_add e (i8_err hW)).trans ?_)⟩
  push_cast; norm_num

/-- **`q13`** at a `w` within `2^-57` of `W`. -/
theorem q13_spec (b : Bool) {w : Binary64} {W : ℝ} (fw : Fin64 w) (hW : |W| ≤ 1 / 16)
    (hw : |val w - W| ≤ 1 / 2 ^ 57) : Fin64 (q13 b w) ∧ |val (q13 b w) - ser1 W| ≤ 23 / 2 ^ 57 := by
  obtain ⟨f, e⟩ := run_spec (ok13 b) fw hW hw
  rw [run13, irun13] at *
  refine ⟨f, (abs_sub_le _ (i13 W) _).trans ((add_le_add e (i13_err (hW.trans (by norm_num)))).trans ?_)⟩
  push_cast; norm_num

end Mathri.Special.RelEntr
