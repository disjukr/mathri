/-
Products of pairs of doubles, with FMA (`b`) or without, for the binary64 special functions that are a factor times
an exponential (docs/expint.md):

* `mulPair b p q t f`: `(p + q)·(t + f)`, rounded once (`mulPair_spec`);
* `expC`: the power of two of the kernels of `exp`, times that of a constant (`expC_spec`).
-/
module

public import Mathri.Special.F64.PairSum
public import Mathri.Sinh.F64.Spec
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.Real.Exp
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(p + q)·(t + f)`. -/
def mulPair (b : Bool) (p q t f : Binary64) : Binary64 :=
  p * t + (mulE b p t (p * t) + (p * f + q * (t + f)))

/-- `mulPair` on variables. -/
def mulPairIR {Γ : List Ty} (b : Bool) (p q t f : Var Γ .f64) : Exp Γ .f64 :=
  .note (.rem "The product (p + q)*(t + f), rounded once.") <|
  .let_ "R0" (.mul64 (.var p) (.var t)) <|
  .let_ "R1" (.add64 (mulEIR b (.var p.succ) (.var t.succ) (v# 0))
    (.add64 (.mul64 (.var p.succ) (.var f.succ)) (.mul64 (.var q.succ) (.add64 (.var t.succ) (.var f.succ))))) <|
  .add64 (v# 1) (v# 0)

theorem mulPairIR_eval {Γ : List Ty} (b : Bool) (p q t f : Var Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (mulPairIR b p q t f).evalP pool ρ = mulPair b (ρ.get p) (ρ.get q) (ρ.get t) (ρ.get f) := by
  simp only [mulPairIR, mulPair, Exp.evalP, mulEIR_eval, Env.get]

/-- The errors, of the factors `A = Φ·T`. -/
theorem mul_real {Φ T p q t f y m1 m2 m3 E R0 m4 ε₁ ε₂ : ℝ} (hΦ : 0 < Φ) (hT : 0 < T) (h1 : |p + q - Φ| ≤ ε₁ * Φ)
    (h2 : |t + f - T| ≤ ε₂ * T) (e1 : ε₁ ≤ 1 / 2 ^ 50) (e2 : ε₂ ≤ 1 / 2 ^ 50) (hq : |q| ≤ Φ / 2 ^ 8) (hf : |f| ≤ T / 2 ^ 11)
    (hA : 1 / 2 ^ 100 ≤ Φ * T) (hy : |y - (t + f)| ≤ T / 2 ^ 52)
    (k1 : |m1 - p * f| ≤ |p * f| / 2 ^ 53 + 1 / 2 ^ 200) (k2 : |m2 - q * y| ≤ |q * y| / 2 ^ 53 + 1 / 2 ^ 200)
    (k3 : |m3 - (m1 + m2)| ≤ |m1 + m2| / 2 ^ 53 + 1 / 2 ^ 200) (kE : |E - (p * t - R0)| ≤ |p * t| / 2 ^ 105 + 1 / 2 ^ 199)
    (kR : |R0 - p * t| ≤ |p * t| / 2 ^ 53 + 1 / 2 ^ 200) (k4 : |m4 - (E + m3)| ≤ |E + m3| / 2 ^ 53 + 1 / 2 ^ 200) :
    |R0 + m4 - Φ * T| ≤ (ε₁ + ε₂ + 7 / 2 ^ 61) * (Φ * T) := by
  set A := Φ * T with hAd
  have A0 : 0 < A := mul_pos hΦ hT
  have a1 := abs_le_of_sub h1
  have a2 := abs_le_of_sub h2
  rw [abs_of_pos hΦ] at a1
  rw [abs_of_pos hT] at a2
  have a1' : |p + q| ≤ Φ * (1 + 1 / 2 ^ 50) := by
    have := mul_le_mul_of_nonneg_right e1 hΦ.le; linarith only [a1, this]
  have a2' : |t + f| ≤ T * (1 + 1 / 2 ^ 50) := by
    have := mul_le_mul_of_nonneg_right e2 hT.le; linarith only [a2, this]
  have hp : |p| ≤ Φ * (129 / 128) := by
    have := abs_sub (p + q) q; rw [add_sub_cancel_right] at this; linarith only [this, a1', hq, hΦ]
  have ht : |t| ≤ T * (129 / 128) := by
    have := abs_sub (t + f) f; rw [add_sub_cancel_right] at this; linarith only [this, a2', hf, hT]
  have hy' : |y| ≤ T * (129 / 128) := by have := abs_le_of_sub hy; linarith only [this, a2', hT]
  have M : ∀ {x z a c : ℝ}, |x| ≤ Φ * a → |z| ≤ T * c → 0 ≤ a → |x * z| ≤ A * (a * c) := by
    intro x z a c hx hz ha
    rw [abs_mul]
    exact (mul_le_mul hx hz (abs_nonneg _) (mul_nonneg hΦ.le ha)).trans (le_of_eq (by rw [hAd]; ring))
  have b1 := M hp (show |f| ≤ T * (1 / 2 ^ 11) by linarith only [hf]) (by norm_num)
  have b2 := M (show |q| ≤ Φ * (1 / 2 ^ 8) by linarith only [hq]) hy' (by norm_num)
  have b3 := M hp ht (by norm_num)
  have b4 := M (show |q| ≤ Φ * (1 / 2 ^ 8) by linarith only [hq]) (show |y - (t + f)| ≤ T * (1 / 2 ^ 52) by linarith only [hy]) (by norm_num)
  have c0 : 1 / 2 ^ 199 ≤ A / 2 ^ 90 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hA (by positivity)); norm_num
  have c1 := abs_le_of_sub k1
  have c2 := abs_le_of_sub k2
  have c12 := abs_add_le m1 m2
  have c3 := abs_le_of_sub k3
  have cE : |E| ≤ A / 2 ^ 52 := by
    have := abs_le_of_sub kE
    rw [abs_sub_comm] at this
    linarith only [this, kR, b3, c0, A0]
  have c4 := abs_add_le E m3
  have main : |(p + q) * (t + f) - Φ * T| ≤ (ε₁ + ε₂) * A + A / 2 ^ 90 := by
    have x1 : |(p + q - Φ) * (t + f - T)| ≤ ε₁ * Φ * (ε₂ * T) := by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    have x2 : |(p + q - Φ) * T| ≤ ε₁ * Φ * T := by rw [abs_mul, abs_of_pos hT]; exact mul_le_mul_of_nonneg_right h1 hT.le
    have x3 : |Φ * (t + f - T)| ≤ Φ * (ε₂ * T) := by rw [abs_mul, abs_of_pos hΦ]; exact mul_le_mul_of_nonneg_left h2 hΦ.le
    have p1 : 0 ≤ ε₁ := by
      by_contra hc; have := mul_neg_of_neg_of_pos (not_le.1 hc) hΦ; linarith only [this, h1, abs_nonneg (p + q - Φ)]
    have p2 : 0 ≤ ε₂ := by
      by_contra hc; have := mul_neg_of_neg_of_pos (not_le.1 hc) hT; linarith only [this, h2, abs_nonneg (t + f - T)]
    have x4 : ε₁ * ε₂ * A ≤ 1 / 2 ^ 90 * A :=
      mul_le_mul_of_nonneg_right ((mul_le_mul e1 e2 p2 (by norm_num)).trans (by norm_num)) A0.le
    rw [show (p + q) * (t + f) - Φ * T = (p + q - Φ) * (t + f - T) + (p + q - Φ) * T + Φ * (t + f - T) by ring]
    have y1 := abs_add_le ((p + q - Φ) * (t + f - T) + (p + q - Φ) * T) (Φ * (t + f - T))
    have y2 := abs_add_le ((p + q - Φ) * (t + f - T)) ((p + q - Φ) * T)
    have r1 : ε₁ * Φ * (ε₂ * T) = ε₁ * ε₂ * A := by rw [hAd]; ring
    have r2 : ε₁ * Φ * T = ε₁ * A := by rw [hAd]; ring
    have r3 : Φ * (ε₂ * T) = ε₂ * A := by rw [hAd]; ring
    rw [r1] at x1; rw [r2] at x2; rw [r3] at x3
    linarith only [y1, y2, x1, x2, x3, x4]
  rw [show R0 + m4 - Φ * T = (m4 - (E + m3)) + (E - (p * t - R0)) + (m3 - (m1 + m2)) + (m1 - p * f) + (m2 - q * y) +
    q * (y - (t + f)) + ((p + q) * (t + f) - Φ * T) by ring]
  have t1 := abs_add_le ((m4 - (E + m3)) + (E - (p * t - R0)) + (m3 - (m1 + m2)) + (m1 - p * f) + (m2 - q * y) + q * (y - (t + f)))
    ((p + q) * (t + f) - Φ * T)
  have t2 := abs_add_le ((m4 - (E + m3)) + (E - (p * t - R0)) + (m3 - (m1 + m2)) + (m1 - p * f) + (m2 - q * y)) (q * (y - (t + f)))
  have t3 := abs_add_le ((m4 - (E + m3)) + (E - (p * t - R0)) + (m3 - (m1 + m2)) + (m1 - p * f)) (m2 - q * y)
  have t4 := abs_add_le ((m4 - (E + m3)) + (E - (p * t - R0)) + (m3 - (m1 + m2))) (m1 - p * f)
  have t5 := abs_add_le ((m4 - (E + m3)) + (E - (p * t - R0))) (m3 - (m1 + m2))
  have t6 := abs_add_le (m4 - (E + m3)) (E - (p * t - R0))
  linarith only [t1, t2, t3, t4, t5, t6, k1, k2, k3, kE, k4, b1, b2, b3, b4, c0, c1, c2, c12, c3, cE, c4, main, A0]

/-- **The product of two pairs**, of factors `Φ` and `T` known to `ε₁` and `ε₂` relatively, is `RN` of a value within
`ε₁ + ε₂ + 7/2^61` of it. -/
theorem mulPair_spec (b : Bool) {p q t f : Binary64} (fp : Fin64 p) (fq : Fin64 q) (ft : Fin64 t) (ff : Fin64 f)
    {Φ T ε₁ ε₂ : ℝ} (hΦ : 1 / 2 ^ 90 ≤ Φ) (hΦ' : Φ ≤ 2 ^ 30) (hT : 1 / 4 ≤ T) (hT' : T ≤ 4)
    (h1 : |val p + val q - Φ| ≤ ε₁ * Φ) (h2 : |val t + val f - T| ≤ ε₂ * T) (e1 : ε₁ ≤ 1 / 2 ^ 50) (e2 : ε₂ ≤ 1 / 2 ^ 50)
    (hq : |val q| ≤ Φ / 2 ^ 8) (hf : |val f| ≤ T / 2 ^ 11) :
    Fin64 (mulPair b p q t f) ∧ ∃ z, val (mulPair b p q t f) = Model.roundAt fmt z ∧
      |z - Φ * T| ≤ (ε₁ + ε₂ + 7 / 2 ^ 61) * (Φ * T) := by
  have Φ0 : 0 < Φ := lt_of_lt_of_le (by positivity) hΦ
  have T0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have s1 := mul_le_mul_of_nonneg_right e1 Φ0.le
  have s2 := mul_le_mul_of_nonneg_right e2 T0.le
  obtain ⟨u1, u2⟩ := abs_le.1 h1
  obtain ⟨v1, v2⟩ := abs_le.1 h2
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨f1, f2⟩ := abs_le.1 hf
  have p1 : Φ / 2 ≤ val p := by linarith only [u1, s1, q2, Φ0]
  have p2 : val p ≤ Φ * 2 := by linarith only [u2, s1, q1, Φ0]
  have t1 : T / 2 ≤ val t := by linarith only [v1, s2, f2, T0]
  have t2 : val t ≤ T * 2 := by linarith only [v2, s2, f1, T0]
  have p0 : 0 < val p := by linarith only [p1, Φ0]
  have t0 : 0 < val t := by linarith only [t1, T0]
  have x1 : |val p * val t| ≤ 2 ^ 34 := by
    rw [abs_of_pos (mul_pos p0 t0)]
    refine (mul_le_mul (p2.trans (mul_le_mul_of_nonneg_right hΦ' (by norm_num))) (t2.trans (mul_le_mul_of_nonneg_right hT' (by norm_num))) t0.le (by norm_num)).trans (by norm_num)
  obtain ⟨fR, fE, kR, kE⟩ := mulE_spec b fp ft (by rw [abs_of_pos p0]; refine le_trans ?_ p1; norm_num at hΦ ⊢; linarith only [hΦ])
    (by rw [abs_of_pos p0]; norm_num at hΦ' ⊢; linarith only [hΦ', p2]) (by rw [abs_of_pos t0]; norm_num; linarith only [t1, hT])
    (by rw [abs_of_pos t0]; norm_num; linarith only [t2, hT']) (x1.trans (by norm_num))
  have hf1 : |val f| ≤ 1 := hf.trans (by norm_num; linarith only [hT'])
  have hq1 : |val q| ≤ 2 ^ 30 := hq.trans (by norm_num at hΦ' ⊢; linarith only [hΦ', Φ0])
  have x2 : |val p * val f| ≤ 2 ^ 31 := by
    rw [abs_mul, abs_of_pos p0]
    exact (mul_le_mul (p2.trans (mul_le_mul_of_nonneg_right hΦ' (by norm_num))) hf1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fm1, vm1⟩ := mul_ok fp ff (x2.trans (by norm_num))
  have r1 := rn_err (val p * val f)
  rw [← vm1] at r1
  have x3 : |val t + val f| ≤ 9 := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_pos t0]; linarith only [t2, hT', hf1]
  obtain ⟨fy, vy⟩ := add_ok ft ff (x3.trans (by norm_num))
  have ry := rn_err (val t + val f)
  rw [← vy] at ry
  have ry' : |val (t + f) - (val t + val f)| ≤ T / 2 ^ 52 := by
    have : |val t + val f| ≤ T * (3 / 2) := by rw [abs_le]; constructor <;> linarith only [v1, v2, s2, T0]
    refine ry.trans ?_
    norm_num at hT ⊢; linarith only [this, hT]
  have y1 : |val (t + f)| ≤ 10 := (abs_le_of_sub ry').trans (by norm_num; linarith only [x3, hT'])
  have x4 : |val q * val (t + f)| ≤ 2 ^ 34 := by
    rw [abs_mul]; exact (mul_le_mul hq1 y1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fm2, vm2⟩ := mul_ok fq fy (x4.trans (by norm_num))
  have r2 := rn_err (val q * val (t + f))
  rw [← vm2] at r2
  have m1 := abs_le_of_sub r1
  have m2 := abs_le_of_sub r2
  have x5 : |val (p * f) + val (q * (t + f))| ≤ 2 ^ 36 := by
    refine (abs_add_le _ _).trans ?_; norm_num at m1 m2 x2 x4 ⊢; linarith only [m1, m2, x2, x4]
  obtain ⟨fm3, vm3⟩ := add_ok fm1 fm2 (x5.trans (by norm_num))
  have r3 := rn_err (val (p * f) + val (q * (t + f)))
  rw [← vm3] at r3
  have m3 := abs_le_of_sub r3
  have E1 : |val (mulE b p t (p * t))| ≤ 2 ^ 36 := by
    have := abs_le_of_sub kE
    rw [abs_sub_comm] at this
    norm_num at this kR x1 ⊢; linarith only [this, kR, x1]
  have x6 : |val (mulE b p t (p * t)) + val (p * f + q * (t + f))| ≤ 2 ^ 38 := by
    refine (abs_add_le _ _).trans ?_; norm_num at m3 E1 x5 ⊢; linarith only [m3, E1, x5]
  obtain ⟨fm4, vm4⟩ := add_ok fE fm3 (x6.trans (by norm_num))
  have r4 := rn_err (val (mulE b p t (p * t)) + val (p * f + q * (t + f)))
  rw [← vm4] at r4
  have m4 := abs_le_of_sub r4
  have R1 := abs_le_of_sub kR
  obtain ⟨fz, vz⟩ := add_ok fR fm4 (by
    refine (abs_add_le _ _).trans ?_; norm_num at m4 R1 x1 x6 ⊢; linarith only [m4, R1, x1, x6])
  refine ⟨fz, _, vz, mul_real Φ0 T0 h1 h2 e1 e2 hq hf ?_ ry' r1 r2 r3 kE kR r4⟩
  refine le_trans ?_ (mul_le_mul hΦ hT (by norm_num) Φ0.le)
  norm_num

/-! ## The power of two -/

/-- **The power of two** of the kernels of `exp`: `t + f ≈ e^x/2^j`, and `scaleF c s = 2^(n + j)`. -/
theorem expC_spec {K : Ker64} (hK : ChKerGood K) {c x : Binary64} {n : ℤ} (fc : Fin64 c) (vc : val c = 2 ^ n) (hn : -1022 ≤ n)
    (fx : Fin64 x) (h0 : -1075 * Real.log 2 < val x) (h1 : val x < 1024 * Real.log 2)
    (h2 : -1020 * Real.log 2 ≤ val x + n * Real.log 2) (h3 : val x + n * Real.log 2 ≤ 1023 * Real.log 2) :
    ∃ (j : ℤ) (T : ℝ), Fin64 (K x).1 ∧ Fin64 (K x).2.1 ∧ 1 / 2 ≤ T ∧ T ≤ 2 ∧ T * 2 ^ j = Real.exp (val x) ∧
      |val (K x).1 + val (K x).2.1 - T| ≤ 44 / 2 ^ 69 * T ∧ |val (K x).2.1| ≤ T / 2 ^ 12 ∧
      Fin64 (scaleF c (K x).2.2) ∧ val (scaleF c (K x).2.2) = 2 ^ (n + j) := by
  have l0 := Mathri.Real.log2_pos
  obtain ⟨ie, i1, i2, hsb, fth, ffl, he, hf⟩ := hK x fx h0 h1
  have X1 : -1020 ≤ val x / Real.log 2 + n := by
    rw [← sub_le_iff_le_add, le_div_iff₀ l0]; linarith only [h2]
  have X2 : val x / Real.log 2 + n ≤ 1023 := by
    rw [← le_sub_iff_add_le, div_le_iff₀ l0]; linarith only [h3]
  have j1 : -1022 < ie + n := by
    have : (-1022 : ℝ) < ie + n := by linarith only [i1, X1]
    exact_mod_cast this
  have j2 : ie + n < 1024 := by
    have : (ie : ℝ) + n < 1024 := by linarith only [i2, X2]
    exact_mod_cast this
  have pz : (2 : ℝ) ^ n * 2 ^ ie = 2 ^ (n + ie) := by rw [← zpow_add₀ (by norm_num)]
  obtain ⟨fp, vp⟩ := scale_word fc ie (by rw [vc]; exact zpow_le_zpow_right₀ (by norm_num) hn)
    (by rw [vc, pz]; exact zpow_le_zpow_right₀ (by norm_num) (by omega))
    (by rw [vc, pz]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega))
  rw [vc, pz, ← hsb] at vp
  rw [← hsb] at fp
  refine ⟨ie, (2 : ℝ) ^ (val x / Real.log 2 - ie), fth, ffl, ?_, ?_, ?_, he, hf, fp, vp⟩
  · have := Mathri.Real.two_rpow_le (x := -1) (y := val x / Real.log 2 - ie) (by linarith only [i2])
    refine le_trans (le_of_eq ?_) this
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int]; norm_num
  · have := Mathri.Real.two_rpow_le (x := val x / Real.log 2 - ie) (y := 1) (by linarith only [i1])
    refine this.trans (le_of_eq ?_)
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int]; norm_num
  · rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add, sub_add_cancel, Mathri.Real.two_rpow_eq, div_mul_cancel₀ _ l0.ne']

end Mathri.Special.F64
