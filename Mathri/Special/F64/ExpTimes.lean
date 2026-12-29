/-
A factor known as a pair of doubles times `e^x`, for the binary64 special functions (docs/expint.md), within an ulp,
subnormal results and overflow included:

* `expTimes b K c p q x`: `(p + q)·e^x·c`, `c` a power of two, `K` a kernel of `exp`;
* `expTimesL b K c p q x d`: `(p + q)·e^(x + d)·c`, for a tiny `d`.
-/
module

public import Mathri.Special.F64.PairMul
public import Mathri.F64.Result
import Mathri.Special.F64.ScaleBack
import Mathri.F64.Exact
import Mathri.Real.Exp
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(p + q)·e^x·c`. -/
def expTimes (b : Bool) (K : Ker64) (c p q x : Binary64) : Binary64 :=
  mulPair b p q (K x).1 (K x).2.1 * scaleF c (K x).2.2

/-- `(p + q)·e^(x + d)·c`. -/
def expTimesL (b : Bool) (K : Ker64) (c p q x d : Binary64) : Binary64 :=
  mulPair b p q (K x).1 ((K x).2.1 + (K x).1 * d) * scaleF c (K x).2.2

/-- `expTimes`, on `[x, q, p, c, …]`. -/
def expTimesIR (b : Bool) (K : Ker64IR) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .unpack (names := ["th", "fl", "sb"]) K <|
  -- [sb, fl, th, x, q, p, c, …]
  .note (.rem "Times e^x = (th + fl)*2^k, the power of two in a multiplication of its own: it may round again, or overflow.") <|
  .let_ "C" (scaleIR (v# 6) (v# 0)) <|
  .let_ "R" (mulPairIR b (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) (.succ (.succ (.succ (.succ (.succ .zero)))))
    (.succ (.succ (.succ .zero))) (.succ (.succ .zero))) <|
  .mul64 (v# 0) (v# 1)

/-- `expTimesL`, on `[d, x, q, p, c, …]`. -/
def expTimesLIR (b : Bool) (K : Ker64IR) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .unpack (names := ["th", "fl", "sb"]) (.let_ "" (v# 1) K) <|
  -- [sb, fl, th, d, x, q, p, c, …]
  .note (.rem "Times e^(x + d) = (th + f)*2^k, the power of two in a multiplication of its own: it may overflow.") <|
  .let_ "C" (scaleIR (v# 7) (v# 0)) <|
  .let_ "f" (.add64 (v# 2) (.mul64 (v# 3) (v# 4))) <|
  -- [f, C, sb, fl, th, d, x, q, p, c, …]
  .let_ "R" (mulPairIR b (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.succ (.succ (.succ (.succ .zero)))) .zero) <|
  .mul64 (v# 0) (v# 2)

theorem expTimesIR_eval (b : Bool) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (pool : Nat → Binary32)
    {Γ : List Ty} (c p q x : Binary64) (ρ : Env Γ) :
    (expTimesIR b KI).evalP pool (.cons x (.cons q (.cons p (.cons c ρ)))) = expTimes b K c p q x := by
  unfold Ker64IR.Eval at hK
  simp only [expTimesIR, expTimes, scaleF, scaleIR, Exp.evalP, hK, mulPairIR_eval, Env.pushT, List.reverseAux, Env.get]

theorem expTimesLIR_eval (b : Bool) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (pool : Nat → Binary32)
    {Γ : List Ty} (c p q x d : Binary64) (ρ : Env Γ) :
    (expTimesLIR b KI).evalP pool (.cons d (.cons x (.cons q (.cons p (.cons c ρ))))) = expTimesL b K c p q x d := by
  unfold Ker64IR.Eval at hK
  simp only [expTimesLIR, expTimesL, scaleF, scaleIR, Exp.evalP, hK, mulPairIR_eval, Env.pushT, List.reverseAux, Env.get]

private theorem z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this

/-- `sback` of a positive number. -/
theorem back_spec {R C : Binary64} {σ z : ℝ} {k : ℤ} (fR : Fin64 R) (fC : Fin64 C)
    (vC : val C = 2 ^ k) (vR : val R = Model.roundAt fmt z) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ σ)
    (h2 : |z - σ| ≤ 3 / 2 ^ 56 * σ) : Close64 (R * C) (σ * 2 ^ k) 0 := by
  have σ0 : 0 < σ := lt_of_lt_of_le (two_zpow_pos _) h1
  have h := sback_spec fR fC vC vR (by rwa [abs_of_pos σ0]) (by rwa [abs_of_pos σ0])
  have z0' : 0 ≤ z := by
    have := (abs_le.1 h2).1
    norm_num at this ⊢; linarith only [this, σ0]
  have hn : ¬ R < d64 0 := fun j => by
    have j := (lt_iff fR z0.1).1 j
    rw [z0.2, vR] at j
    have g := Model.roundAt_mono fmt z0'
    rw [roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))] at g
    linarith only [j, g]
  rwa [sback, ite_eq_right hn] at h

/-- Both. -/
private theorem core (b : Bool) {p q t f C : Binary64} (fp : Fin64 p) (fq : Fin64 q) (ft : Fin64 t) (ff : Fin64 f) (fC : Fin64 C)
    {Φ T E : ℝ} {n j : ℤ} (hΦ : 1 / 2 ^ 90 ≤ Φ) (hΦ' : Φ ≤ 2 ^ 30) (hT : 1 / 4 ≤ T) (hT' : T ≤ 4)
    (h1 : |val p + val q - Φ| ≤ 22 / 2 ^ 59 * Φ) (h2 : |val t + val f - T| ≤ 1 / 2 ^ 61 * T) (hq : |val q| ≤ Φ / 2 ^ 8)
    (hf : |val f| ≤ T / 2 ^ 11) (vC : val C = 2 ^ (n + j)) (hE : T * 2 ^ j = E) :
    Close64 (mulPair b p q t f * C) (Φ * E * 2 ^ n) 0 := by
  obtain ⟨fR, z, vR, hz⟩ := mulPair_spec b fp fq ft ff hΦ hΦ' hT hT' h1 h2 (by norm_num) (by norm_num) hq hf
  have A0 : 1 / 2 ^ 92 ≤ Φ * T := by
    have := mul_le_mul hΦ hT (by norm_num) (le_trans (by positivity) hΦ); refine le_trans (le_of_eq ?_) this; norm_num
  have := back_spec fR fC vC vR (le_trans (by norm_num) A0) (hz.trans (mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) A0)))
  rwa [show Φ * T * 2 ^ (n + j) = Φ * E * 2 ^ n by rw [← hE, zpow_add₀ (by norm_num)]; ring] at this

/-- **`expTimes`.** -/
theorem expTimes_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) {c p q x : Binary64} {n : ℤ} (fc : Fin64 c) (vc : val c = 2 ^ n)
    (hn : -1022 ≤ n) (fp : Fin64 p) (fq : Fin64 q) (fx : Fin64 x) (h0 : -1075 * Real.log 2 < val x) (h1 : val x < 1024 * Real.log 2)
    (h2 : -1020 * Real.log 2 ≤ val x + n * Real.log 2) (h3 : val x + n * Real.log 2 ≤ 1023 * Real.log 2)
    {Φ : ℝ} (hΦ : 1 / 2 ^ 90 ≤ Φ) (hΦ' : Φ ≤ 2 ^ 30) (e1 : |val p + val q - Φ| ≤ 22 / 2 ^ 59 * Φ) (hq : |val q| ≤ Φ / 2 ^ 8) :
    Close64 (expTimes b K c p q x) (Φ * Real.exp (val x) * 2 ^ n) 0 := by
  obtain ⟨j, T, ft, ff, t0, t1, hE, e2, hf, fC, vC⟩ := expC_spec hK fc vc hn fx h0 h1 h2 h3
  have T0 : 0 < T := by linarith only [t0]
  refine core b fp fq ft ff fC hΦ hΦ' (by linarith only [t0]) (by linarith only [t1]) e1 (e2.trans ?_) hq (hf.trans ?_) vC hE
  · exact mul_le_mul_of_nonneg_right (by norm_num) T0.le
  · norm_num; linarith only [T0]

/-- **`expTimesL`**, `y` the exact exponent. -/
theorem expTimesL_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) {c p q x d : Binary64} {n : ℤ} (fc : Fin64 c) (vc : val c = 2 ^ n)
    (hn : -1022 ≤ n) (fp : Fin64 p) (fq : Fin64 q) (fx : Fin64 x) (fd : Fin64 d) (h0 : -1075 * Real.log 2 < val x)
    (h1 : val x < 1024 * Real.log 2) (h2 : -1020 * Real.log 2 ≤ val x + n * Real.log 2)
    (h3 : val x + n * Real.log 2 ≤ 1023 * Real.log 2) {Φ y : ℝ} (hΦ : 1 / 2 ^ 90 ≤ Φ) (hΦ' : Φ ≤ 2 ^ 30)
    (e1 : |val p + val q - Φ| ≤ 22 / 2 ^ 59 * Φ) (hq : |val q| ≤ Φ / 2 ^ 8) (hd : |val d| ≤ 9 / 2 ^ 53)
    (hy : |val d - (y - val x)| ≤ 1 / 2 ^ 90) : Close64 (expTimesL b K c p q x d) (Φ * Real.exp y * 2 ^ n) 0 := by
  obtain ⟨j, T, ft, ff, t0, t1, hE, e2, hf, fC, vC⟩ := expC_spec hK fc vc hn fx h0 h1 h2 h3
  have T0 : 0 < T := by linarith only [t0]
  set t := (K x).1
  set f := (K x).2.1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = y - val x := ⟨_, rfl⟩
  rw [← hδ] at hy
  have hδ1 : |δ| ≤ 19 / 2 ^ 54 := by
    have := abs_le_of_sub (show |δ - val d| ≤ 1 / 2 ^ 90 by rwa [abs_sub_comm])
    norm_num at this hd ⊢; linarith only [this, hd]
  have hx : |Real.exp δ - 1 - δ| ≤ 1 / 2 ^ 90 := by
    refine (Real.abs_exp_sub_one_sub_id_le (hδ1.trans (by norm_num))).trans ?_
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hδ1 2).trans (by norm_num)
  have ht : |val t| ≤ T * (9 / 8) := by
    have := abs_le_of_sub e2
    have h := abs_sub (val t + val f) (val f)
    rw [add_sub_cancel_right] at h
    rw [abs_of_pos T0] at this
    norm_num at this h hf ⊢; linarith only [this, h, hf, T0]
  have ht1 : |val t - T| ≤ T * (1 / 2 ^ 12 + 1 / 2 ^ 60) := by
    have := abs_sub (val t + val f - T) (val f)
    rw [show val t + val f - T - val f = val t - T by ring] at this
    norm_num at this e2 hf ⊢; linarith only [this, e2, hf, T0]
  have m0 : |val t * val d| ≤ T * (9 / 8) * (9 / 2 ^ 53) := by
    rw [abs_mul]; exact mul_le_mul ht hd (abs_nonneg _) (by positivity)
  obtain ⟨fm, vm⟩ := mul_ok ft fd (m0.trans (by norm_num; linarith only [t1]))
  have rm := rn_err (val t * val d)
  rw [← vm] at rm
  have m1 := abs_le_of_sub rm
  have s0 := abs_add_le (val f) (val (t * d))
  have s1 : |val f + val (t * d)| ≤ T / 2 ^ 12 * (1 + 1 / 2 ^ 30) := by
    norm_num at s0 m1 m0 hf ⊢; linarith only [s0, m1, m0, hf, t0]
  obtain ⟨fg, vg⟩ := add_ok ff fm (s1.trans (by norm_num; linarith only [t1]))
  have rg := rn_err (val f + val (t * d))
  rw [← vg] at rg
  have g1 := abs_le_of_sub rg
  have eE : T * Real.exp δ * 2 ^ j = Real.exp y := by
    rw [mul_right_comm, hE, ← Real.exp_add]; congr 1; rw [hδ]; ring
  have x1 := abs_le.1 hx
  have x2 := abs_le.1 hδ1
  have E1 : Real.exp δ ≤ 1 + 1 / 2 ^ 49 := by norm_num at x1 x2 ⊢; linarith only [x1.2, x2.2]
  have E0 : 1 - 1 / 2 ^ 49 ≤ Real.exp δ := by norm_num at x1 x2 ⊢; linarith only [x1.1, x2.1]
  have T1 := mul_le_mul_of_nonneg_left E1 T0.le
  have T2 := mul_le_mul_of_nonneg_left E0 T0.le
  refine core b fp fq ft fg fC hΦ hΦ' (T := T * Real.exp δ) ?_ ?_ e1 ?_ hq ?_ vC eE
  · norm_num at T2 ⊢; linarith only [T2, t0]
  · norm_num at T1 ⊢; linarith only [T1, t1]
  · have k1 : |T * (Real.exp δ - 1 - δ)| ≤ T * (1 / 2 ^ 90) := by rw [abs_mul, abs_of_pos T0]; exact mul_le_mul_of_nonneg_left hx T0.le
    have k2 : |(val t - T) * val d| ≤ T * (1 / 2 ^ 12 + 1 / 2 ^ 60) * (9 / 2 ^ 53) := by
      rw [abs_mul]; exact mul_le_mul ht1 hd (abs_nonneg _) (by positivity)
    have k3 : |T * (val d - δ)| ≤ T * (1 / 2 ^ 90) := by rw [abs_mul, abs_of_pos T0]; exact mul_le_mul_of_nonneg_left hy T0.le
    rw [show val t + val (f + t * d) - T * Real.exp δ = (val (f + t * d) - (val f + val (t * d))) + (val (t * d) - val t * val d) +
      (val t + val f - T) + (val t - T) * val d + T * (val d - δ) - T * (Real.exp δ - 1 - δ) by ring]
    have a1 := abs_sub ((val (f + t * d) - (val f + val (t * d))) + (val (t * d) - val t * val d) +
      (val t + val f - T) + (val t - T) * val d + T * (val d - δ)) (T * (Real.exp δ - 1 - δ))
    have a2 := abs_add_le ((val (f + t * d) - (val f + val (t * d))) + (val (t * d) - val t * val d) +
      (val t + val f - T) + (val t - T) * val d) (T * (val d - δ))
    have a3 := abs_add_le ((val (f + t * d) - (val f + val (t * d))) + (val (t * d) - val t * val d) + (val t + val f - T)) ((val t - T) * val d)
    have a4 := abs_add_le ((val (f + t * d) - (val f + val (t * d))) + (val (t * d) - val t * val d)) (val t + val f - T)
    have a5 := abs_add_le (val (f + t * d) - (val f + val (t * d))) (val (t * d) - val t * val d)
    norm_num at a1 a2 a3 a4 a5 k1 k2 k3 rg rm e2 s1 m0 T2 ⊢
    linarith only [a1, a2, a3, a4, a5, k1, k2, k3, rg, rm, e2, s1, m0, T2, t0]
  · norm_num at g1 s1 T2 ⊢; linarith only [g1, s1, T2, t0]

end Mathri.Special.F64
