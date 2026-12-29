/-
`(p + q)·e^(x + d)` for the pairs of this family: `x + d ≥ -745`, within 8 ulp, with any kernel `K` of the binary64 `exp`. `expM` is the
rounded product without the power of two of `e^x`; `expS_spec` and `expS_tiny` scale it in two steps.
-/
module

public import Mathri.Special.F64.ExpTimes
import Mathri.Special.GammaInc.ExpA
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.Real.Exp
import Mathri.Real.Log2
import Mathri.F64.Word
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(p + q)·e^(x + d)/2^j`, rounded once. -/
def expM (b : Bool) (K : Ker64) (p q x d : Binary64) : Binary64 := mulPair b p q (K x).1 ((K x).2.1 + (K x).1 * d)

/-- `e^d` in the second part of the kernel's pair. -/
private theorem tail_real {t f T d δ m g : ℝ} (T0 : 1 / 2 ≤ T) (T1 : T ≤ 2) (e : |t + f - T| ≤ 44 / 2 ^ 69 * T) (hf : |f| ≤ T / 2 ^ 12) (hd : |d| ≤ 1 / 2 ^ 43)
    (hδ : |d - δ| ≤ 1 / 2 ^ 52) (hm : |m - t * d| ≤ 1 / 2 ^ 53 * |t * d| + 1 / 2 ^ 1000) (hg : |g - (f + m)| ≤ 1 / 2 ^ 53 * |f + m| + 1 / 2 ^ 1000) :
    |t + g - T * Real.exp δ| ≤ (|d - δ| + 129 / 2 ^ 62) * (T * Real.exp δ) ∧ |g| ≤ T * Real.exp δ / 2 ^ 11 ∧ 49 / 100 ≤ T * Real.exp δ ∧ T * Real.exp δ ≤ 201 / 100 := by
  have Tp : 0 < T := by linarith only [T0]
  have dl : |δ| ≤ 1 / 2 ^ 41 := by
    have := abs_sub d (d - δ); rw [sub_sub_cancel] at this
    have n : (1 : ℝ) / 2 ^ 43 + 1 / 2 ^ 52 ≤ 1 / 2 ^ 41 := by norm_num
    linarith only [this, hd, hδ, n]
  have hx : |Real.exp δ - 1 - δ| ≤ 1 / 2 ^ 82 := by
    refine (Real.abs_exp_sub_one_sub_id_le (dl.trans (by norm_num))).trans ?_
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) dl 2).trans (by norm_num)
  have ex := abs_le.1 hx
  have dl' := abs_le.1 dl
  have E1 : 1 - 1 / 2 ^ 40 ≤ Real.exp δ := by
    have n : (1 : ℝ) / 2 ^ 41 + 1 / 2 ^ 82 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [ex.1, dl'.1, n]
  have E2 : Real.exp δ ≤ 1 + 1 / 2 ^ 40 := by
    have n : (1 : ℝ) / 2 ^ 41 + 1 / 2 ^ 82 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [ex.2, dl'.2, n]
  have V1 := mul_le_mul_of_nonneg_left E1 Tp.le
  have V2 := mul_le_mul_of_nonneg_left E2 Tp.le
  set V := T * Real.exp δ with hV
  have ht : |t| ≤ 101 / 100 * T := by
    have := abs_add_le (t + f - T) (T - f)
    rw [show t + f - T + (T - f) = t by ring] at this
    have k := abs_sub T f; rw [abs_of_pos Tp] at k
    linarith only [this, k, e, hf, Tp]
  have td : |t * d| ≤ 101 / 100 * T * (1 / 2 ^ 43) := by rw [abs_mul]; exact mul_le_mul ht hd (abs_nonneg _) (by positivity)
  have big : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * T := le_trans (by norm_num) (mul_le_mul_of_nonneg_left T0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
  have hm' : |m| ≤ 102 / 100 * T * (1 / 2 ^ 43) := by
    have := abs_add_le (m - t * d) (t * d); rw [sub_add_cancel] at this
    linarith only [this, hm, td, big, Tp]
  have fm : |f + m| ≤ (1 / 2 ^ 12 + 1 / 2 ^ 41) * T := (abs_add_le _ _).trans (by linarith only [hf, hm', Tp])
  refine ⟨?_, ?_, by linarith only [V1, T0], by linarith only [V2, T1]⟩
  · have k1 := abs_add_le (g - (f + m)) (m - t * d)
    have k2 := abs_add_le (t + f - T) (T * (d - δ))
    have k3 := abs_add_le ((t - T) * d) (-(T * (Real.exp δ - 1 - δ)))
    have k4 := abs_add_le (g - (f + m) + (m - t * d)) (t + f - T + T * (d - δ))
    have k5 := abs_add_le (g - (f + m) + (m - t * d) + (t + f - T + T * (d - δ))) ((t - T) * d + -(T * (Real.exp δ - 1 - δ)))
    rw [show g - (f + m) + (m - t * d) + (t + f - T + T * (d - δ)) + ((t - T) * d + -(T * (Real.exp δ - 1 - δ))) = t + g - V by rw [hV]; ring] at k5
    rw [abs_neg, abs_mul T, abs_of_pos Tp, abs_mul (t - T)] at k3
    rw [abs_mul T, abs_of_pos Tp] at k2
    have a1 : |t - T| ≤ (1 / 2 ^ 12 + 1 / 2 ^ 60) * T := by
      have := abs_sub (t + f - T) f; rw [show t + f - T - f = t - T by ring] at this; linarith only [this, e, hf, Tp]
    have a2 := mul_le_mul a1 hd (abs_nonneg _) (by positivity)
    have a3 := mul_le_mul_of_nonneg_left hx Tp.le
    have a4 := mul_le_mul_of_nonneg_left hδ Tp.le
    have a5 := mul_le_mul_of_nonneg_left V1 (abs_nonneg (d - δ))
    have a6 := mul_le_mul_of_nonneg_right hδ Tp.le
    have : (1 : ℝ) / 2 ^ 55 * T ≤ (1 / 2 ^ 55 + 1 / 2 ^ 90) * V := by linarith only [V1, Tp]
    linarith only [k1, k2, k3, k4, k5, hg, hm, td, fm, e, a2, a3, a5, a6, big, this, V1, Tp]
  · have := abs_add_le (g - (f + m)) (f + m); rw [sub_add_cancel] at this
    linarith only [this, hg, fm, V1, big, Tp]

/-- The product of two pairs, the first factor down to `2^-480`. -/
theorem mulPairW_spec (b : Bool) {p q t f : Binary64} (fp : Fin64 p) (fq : Fin64 q) (ft : Fin64 t) (ff : Fin64 f)
    {Φ T ε₁ ε₂ : ℝ} (hΦ : 1 / 2 ^ 480 ≤ Φ) (hΦ' : Φ ≤ 2 ^ 30) (hT : 1 / 4 ≤ T) (hT' : T ≤ 4)
    (h1 : |val p + val q - Φ| ≤ ε₁ * Φ) (h2 : |val t + val f - T| ≤ ε₂ * T) (e1 : ε₁ ≤ 1 / 2 ^ 50) (e2 : ε₂ ≤ 1 / 2 ^ 50)
    (hq : |val q| ≤ Φ / 2 ^ 8) (hf : |val f| ≤ T / 2 ^ 11) :
    Fin64 (mulPair b p q t f) ∧ ∃ z, val (mulPair b p q t f) = Model.roundAt fmt z ∧ |z - Φ * T| ≤ (ε₁ + ε₂ + 7 / 2 ^ 61) * (Φ * T) := by
  have Φ0 : 0 < Φ := lt_of_lt_of_le (by positivity) hΦ
  have T0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have B : (2 : ℝ) ^ 30 * 100 ≤ 2 ^ 1000 := by norm_num
  have z0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by norm_num
  have s1 := mul_le_mul_of_nonneg_right e1 Φ0.le
  have s2 := mul_le_mul_of_nonneg_right e2 T0.le
  have u := abs_le.1 h1
  have v := abs_le.1 h2
  have q0 := abs_le.1 hq
  have f0 := abs_le.1 hf
  have p1 : Φ / 2 ≤ val p := by linarith only [u.1, s1, q0.2, Φ0]
  have p2 : val p ≤ Φ * 2 := by linarith only [u.2, s1, q0.1, Φ0]
  have t1 : T / 2 ≤ val t := by linarith only [v.1, s2, f0.2, T0]
  have t2 : val t ≤ T * 2 := by linarith only [v.2, s2, f0.1, T0]
  have p0 : 0 < val p := by linarith only [p1, Φ0]
  have t0 : 0 < val t := by linarith only [t1, T0]
  have M : ∀ {x y c d : ℝ}, |x| ≤ c → |y| ≤ d → |x * y| ≤ c * d := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have pa : |val p| ≤ Φ * 2 := by rw [abs_of_pos p0]; exact p2
  have ta : |val t| ≤ 8 := by rw [abs_of_pos t0]; linarith only [t2, hT']
  have fa : |val f| ≤ 1 := hf.trans (by rw [div_le_one (by positivity)]; exact hT'.trans (by norm_num))
  obtain ⟨fR, fE, kR, kE⟩ := mulE_big b fp ft (by rw [abs_of_pos p0]; exact le_trans (le_trans (by norm_num) (div_le_div_of_nonneg_right hΦ two_pos.le)) p1)
    (pa.trans ((mul_le_mul_of_nonneg_right hΦ' two_pos.le).trans (by norm_num))) (by rw [abs_of_pos t0]; exact le_trans (by norm_num) ((by linarith only [hT] : (1 : ℝ) / 8 ≤ T / 2).trans t1))
    (ta.trans (by norm_num))
  have x2 : |val p * val f| ≤ Φ * 2 := (M pa fa).trans (le_of_eq (mul_one _))
  obtain ⟨fm1, -, r1⟩ := op_mul fp ff (x2.trans (by linarith only [hΦ', B, Φ0]))
  have x3 : |val t + val f| ≤ 9 := (abs_add_le _ _).trans (by linarith only [ta, fa])
  obtain ⟨fy, -, ry⟩ := op_add ft ff (x3.trans (by norm_num))
  have ry' : |val (t + f) - (val t + val f)| ≤ T / 2 ^ 52 := by
    have : |val t + val f| ≤ T * (3 / 2) := by rw [abs_le]; constructor <;> linarith only [v.1, v.2, s2, T0]
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * T := le_trans (by norm_num) (mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60))
    linarith only [ry, this, n, T0]
  have y1 : |val (t + f)| ≤ 10 := by have := abs_le_of_sub ry; linarith only [this, x3, z0]
  have qa : |val q| ≤ Φ := hq.trans (div_le_self Φ0.le (one_le_pow₀ one_le_two))
  have x4 : |val q * val (t + f)| ≤ Φ * 10 := M qa y1
  obtain ⟨fm2, -, r2⟩ := op_mul fq fy (x4.trans (by linarith only [hΦ', B, Φ0]))
  have m1 := abs_le_of_sub r1
  have m2 := abs_le_of_sub r2
  have x5 : |val (p * f) + val (q * (t + f))| ≤ Φ * 13 + 1 / 50 := (abs_add_le _ _).trans (by linarith only [m1, m2, x2, x4, z0, Φ0])
  obtain ⟨fm3, -, r3⟩ := op_add fm1 fm2 (x5.trans (by linarith only [hΦ', B, Φ0]))
  have m3 := abs_le_of_sub r3
  have x1 : |val p * val t| ≤ Φ * 2 * 8 := M pa ta
  have kR' : |val p * val t - val (p * t)| ≤ 1 / 2 ^ 53 * |val p * val t| + 1 / 2 ^ 1000 := by rw [abs_sub_comm]; exact kR
  have E1 := abs_le_of_sub kE
  have x6 : |val (mulE b p t (p * t)) + val (p * f + q * (t + f))| ≤ Φ * 20 + 1 := (abs_add_le _ _).trans (by linarith only [E1, kR', x1, m3, x5, z0, Φ0])
  obtain ⟨fm4, -, r4⟩ := op_add fE fm3 (x6.trans (by linarith only [hΦ', B, Φ0]))
  have m4 := abs_le_of_sub r4
  have R1 := abs_le_of_sub kR
  obtain ⟨fz, vz, -⟩ := op_add fR fm4 ((abs_add_le _ _).trans (by linarith only [m4, R1, x1, x6, hΦ', B, Φ0, z0]))
  refine ⟨fz, _, vz, ?_⟩
  -- the bound for `2^400·Φ`
  have c : (0 : ℝ) < 2 ^ 400 := by positivity
  have C : ∀ {x y e : ℝ}, |x - y| ≤ 1 / 2 ^ 53 * |y| + 1 / 2 ^ 1000 → e = 1 / 2 ^ 200 → |2 ^ 400 * x - 2 ^ 400 * y| ≤ |2 ^ 400 * y| / 2 ^ 53 + e := fun h he => by
    have k := mul_le_mul_of_nonneg_left h c.le
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos c, he]
    have n : (2 : ℝ) ^ 400 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 200 := by norm_num
    linarith only [k, n]
  have D : ∀ {x : ℝ}, |2 ^ 400 * x| = 2 ^ 400 * |x| := fun {x} => by rw [abs_mul, abs_of_pos c]
  have key := mul_real (Φ := 2 ^ 400 * Φ) (T := T) (p := 2 ^ 400 * val p) (q := 2 ^ 400 * val q) (t := val t) (f := val f) (y := val (t + f))
    (m1 := 2 ^ 400 * val (p * f)) (m2 := 2 ^ 400 * val (q * (t + f))) (m3 := 2 ^ 400 * val (p * f + q * (t + f))) (E := 2 ^ 400 * val (mulE b p t (p * t)))
    (R0 := 2 ^ 400 * val (p * t)) (m4 := 2 ^ 400 * val (mulE b p t (p * t) + (p * f + q * (t + f)))) (ε₁ := ε₁) (ε₂ := ε₂) (mul_pos c Φ0) T0
    (by rw [← mul_add, ← mul_sub, D]; have := mul_le_mul_of_nonneg_left h1 c.le; linarith only [this]) h2 e1 e2
    (by rw [D]; have := mul_le_mul_of_nonneg_left hq c.le; linarith only [this]) hf
    (by have := mul_le_mul hΦ hT (by norm_num) Φ0.le
        have k := mul_le_mul_of_nonneg_left this c.le
        rw [mul_assoc]; exact le_trans (by norm_num) k) ry'
    (by rw [mul_assoc]; exact C r1 rfl) (by rw [mul_assoc]; exact C r2 rfl) (by rw [← mul_add]; exact C r3 rfl)
    (by have k := mul_le_mul_of_nonneg_left kE c.le
        have k2 := mul_le_mul_of_nonneg_left kR' c.le
        have n : (2 : ℝ) ^ 400 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 201 := by norm_num
        rw [mul_assoc, ← mul_sub, ← mul_sub, D, D]
        linarith only [k, k2, n, mul_nonneg c.le (abs_nonneg (val p * val t))]) (by rw [mul_assoc]; exact C kR rfl) (by rw [← mul_add]; exact C r4 rfl)
  rw [← mul_add, mul_assoc, ← mul_sub, D] at key
  refine le_of_mul_le_mul_left (key.trans (le_of_eq (by ring))) c

/-- **The product**, within `ε + κ + 2^-54` of `Φ·e^y/2^j`, rounded once. -/
theorem expM_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) {c p q x d : Binary64} {n : ℕ} (fc : Fin64 c) (vc : val c = 2 ^ n) (hn : n ≤ 400)
    (fp : Fin64 p) (fq : Fin64 q) (fx : Fin64 x) (fd : Fin64 d) (h0 : -1075 * Real.log 2 < val x) (h1 : val x ≤ 1)
    (h2 : -1020 * Real.log 2 ≤ val x + n * Real.log 2) {Φ y ε κ : ℝ} (hΦ : 1 / 2 ^ 480 ≤ Φ) (hΦ' : Φ ≤ 2 ^ 30)
    (e1 : |val p + val q - Φ| ≤ ε * Φ) (hε : ε ≤ 1 / 2 ^ 50) (hq : |val q| ≤ Φ / 2 ^ 8) (hd : |val d| ≤ 1 / 2 ^ 43)
    (hy : |val x + val d - y| ≤ κ) (hκ : κ ≤ 1 / 2 ^ 52) :
    ∃ (j : ℤ) (z : ℝ), Fin64 (expM b K p q x d) ∧ val (expM b K p q x d) = Model.roundAt fmt z ∧ Fin64 (scaleF c (K x).2.2) ∧
      val (scaleF c (K x).2.2) = 2 ^ (n + j) ∧ 49 / 100 * Φ ≤ Φ * Real.exp y / 2 ^ j ∧ Φ * Real.exp y / 2 ^ j ≤ 201 / 100 * Φ ∧
      |z - Φ * Real.exp y / 2 ^ j| ≤ (ε + κ + 1 / 2 ^ 54) * (Φ * Real.exp y / 2 ^ j) := by
  have l0 := Mathri.Real.log2_pos
  have l1 := Mathri.Real.log2_gt
  have n0 : (n : ℝ) * Real.log 2 ≤ 400 * Real.log 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) l0.le
  obtain ⟨j, T, ft, ff, t0, t1, hE, e2, hf, fC, vC⟩ := expC_spec (n := n) hK fc (by rw [vc]; norm_cast) (by omega) fx h0 (by linarith only [h1, l1]) (by exact_mod_cast h2)
    (by push_cast; linarith only [h1, l1, n0])
  have Φ0 : 0 < Φ := lt_of_lt_of_le (by positivity) hΦ
  have T0 : 0 < T := by linarith only [t0]
  unfold expM
  generalize (K x).1 = t at *
  generalize (K x).2.1 = f at *
  have ht : |val t| ≤ 3 := by
    have := abs_add_le (val t + val f - T) (T - val f)
    rw [show val t + val f - T + (T - val f) = val t by ring] at this
    have k := abs_sub T (val f); rw [abs_of_pos T0] at k
    linarith only [this, k, e2, hf, t1, T0]
  have td : |val t * val d| ≤ 3 * (1 / 2 ^ 43) := by rw [abs_mul]; exact mul_le_mul ht hd (abs_nonneg _) (by norm_num)
  obtain ⟨g1, -, r1⟩ := op_mul ft fd (td.trans (by norm_num))
  have fm : |val f + val (t * d)| ≤ 1 := by
    have := abs_le_of_sub r1; have k := abs_add_le (val f) (val (t * d))
    have n : (3 : ℝ) * (1 / 2 ^ 43) + (1 / 2 ^ 53 * (3 * (1 / 2 ^ 43)) + 1 / 2 ^ 1000) ≤ 1 / 2 := by norm_num
    linarith only [this, k, td, hf, t1, n]
  obtain ⟨g2, -, r2⟩ := op_add ff g1 (fm.trans (by norm_num))
  have dδ : |val d - (y - val x)| ≤ κ := by rw [show val d - (y - val x) = val x + val d - y by ring]; exact hy
  obtain ⟨a1, a2, a3, a4⟩ := tail_real (δ := y - val x) t0 t1 e2 hf hd (dδ.trans hκ) r1 r2
  have V : Φ * Real.exp y / 2 ^ j = Φ * (T * Real.exp (y - val x)) := by
    have : Real.exp y = Real.exp (val x) * Real.exp (y - val x) := by rw [← Real.exp_add]; ring_nf
    rw [this, ← hE]; field_simp
  generalize T * Real.exp (y - val x) = W at *
  have W0 : 0 < W := by linarith only [a3]
  obtain ⟨g3, z, vz, hz⟩ := mulPairW_spec b fp fq ft g2 hΦ hΦ' (by linarith only [a3]) (by linarith only [a4]) e1
    (a1.trans (mul_le_mul_of_nonneg_right (add_le_add_left dδ _) W0.le)) hε (by
      have n : (1 : ℝ) / 2 ^ 52 + 129 / 2 ^ 62 ≤ 1 / 2 ^ 50 := by norm_num
      linarith only [hκ, n]) hq a2
  refine ⟨j, z, g3, vz, fC, vC, ?_, ?_, ?_⟩ <;> rw [V]
  · have := mul_le_mul_of_nonneg_left a3 Φ0.le; linarith only [this]
  · have := mul_le_mul_of_nonneg_left a4 Φ0.le; linarith only [this]
  · refine hz.trans (mul_le_mul_of_nonneg_right ?_ (mul_pos Φ0 W0).le)
    have n : (129 : ℝ) / 2 ^ 62 + 7 / 2 ^ 61 ≤ 1 / 2 ^ 54 := by norm_num
    linarith only [n]

/-- A binary64 number times a power of two, exact where the result is normal. -/
theorem scale_exact {R : ℝ} (g : OnGrid R) (k : ℤ) (h : 1 / 2 ^ 1022 ≤ |R * 2 ^ k|) : OnGrid (R * 2 ^ k) := by
  obtain ⟨m, e, rfl, hm, he⟩ := g
  have p : (2 : ℝ) ^ e * 2 ^ k = 2 ^ (e + k) := (zpow_add₀ (by norm_num) e k).symm
  refine ⟨m, e + k, by rw [mul_assoc, p], hm, ?_⟩
  by_contra hc
  have hm' : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm
  have z : (2 : ℝ) ^ (e + k) ≤ 1 / 2 ^ 1075 := by
    refine (zpow_le_zpow_right₀ one_le_two (by omega : e + k ≤ -1075)).trans (le_of_eq ?_)
    rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [mul_assoc, p, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (e + k))] at h
  have := mul_lt_mul_of_pos_right hm' (by positivity : (0 : ℝ) < 2 ^ (e + k))
  have := mul_le_mul_of_nonneg_left z (by positivity : (0 : ℝ) ≤ 2 ^ 53)
  have n : (2 : ℝ) ^ 53 * (1 / 2 ^ 1075) = 1 / 2 ^ 1022 := by norm_num
  linarith only [this, ‹|(m : ℝ)| * 2 ^ (e + k) < _›, h, n]

/-- Within 8 ulp, after a rounding and a scaling. -/
private theorem ulp8 {V z δ : ℝ} {k : ℤ} (hV : 1 / 2 ^ 490 ≤ V) (hz : |z - V| ≤ δ * V) (hδ : δ ≤ 6999 / 1000 * (1 / 2 ^ 53)) :
    |Model.roundAt fmt (Model.roundAt fmt z * 2 ^ k) - V * 2 ^ k| ≤ 8 * ulp (V * 2 ^ k) := by
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have d1 := mul_le_mul_of_nonneg_right hδ V0.le
  have e1 := rerr z
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * V := le_trans (by norm_num) (mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200))
  have z1 : |z| ≤ (1 + 1 / 2 ^ 50) * V := by
    have := abs_le_of_sub hz; rw [abs_of_pos V0] at this; linarith only [this, d1, V0]
  have e2 : |Model.roundAt fmt z - V| ≤ 7999 / 1000 * (1 / 2 ^ 53) * V + 1 / 2 ^ 90 * V := by
    have := abs_sub_le (Model.roundAt fmt z) z V; linarith only [this, e1, z1, hz, d1, t, V0]
  have e3 : |Model.roundAt fmt z * 2 ^ k - V * 2 ^ k| ≤ 79995 / 10000 * (1 / 2 ^ 53) * (V * 2 ^ k) := by
    rw [← sub_mul, abs_mul, abs_of_pos p]
    have := mul_le_mul_of_nonneg_right e2 p.le
    have q := mul_pos V0 p
    linarith only [this, q]
  have W0 : 0 < V * 2 ^ k := mul_pos V0 p
  have u1 := ulp_ge (V * 2 ^ k)
  have u2 := ulp64_ge_min (V * 2 ^ k)
  have e4 := roundAt_err (Model.roundAt fmt z * 2 ^ k)
  have hη : η = 1 / 2 * (2 : ℝ) ^ (-1074 : ℤ) := by unfold η; rw [show (-1075 : ℤ) = -1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  rw [u_eq, hη] at e4
  rw [abs_of_pos W0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  have g := scale_exact (onGrid_roundAt z) k
  generalize Model.roundAt fmt z * 2 ^ k = X at *
  generalize V * 2 ^ k = W at *
  by_cases h : 1 / 2 ^ 1022 ≤ |X|
  · rw [roundAt_of_onGrid (g h)]
    linarith only [e3, u1, W0]
  · -- subnormal
    have h' := (not_le.1 h).le
    have mn : (1 : ℝ) / 2 ^ 1022 * (1 / 2 ^ 53) = 1 / 2 * 2 ^ (-1074 : ℤ) := by
      rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]; norm_num
    have w : W ≤ 1 / 2 ^ 1022 + 1 / 2 ^ 40 * W := by
      have := abs_le_of_sub (show |W - X| ≤ 79995 / 10000 * (1 / 2 ^ 53) * W by rw [abs_sub_comm]; exact e3)
      rw [abs_of_pos W0] at this
      linarith only [this, h', W0]
    have x := abs_sub_le (Model.roundAt fmt X) X W
    have w2 : 1 / 2 ^ 53 * W ≤ 6 / 10 * (2 : ℝ) ^ (-1074 : ℤ) := by
      have p0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
      linarith only [mn, w, p0]
    have x2 : 1 / 2 ^ 53 * |X| ≤ 1 / 2 * (2 : ℝ) ^ (-1074 : ℤ) := by linarith only [mn, h']
    rw [show (1 : ℝ) / 9007199254740992 = 1 / 2 ^ 53 by norm_num] at e4
    have p0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    clear hη w mn
    generalize (2 : ℝ) ^ (-1074 : ℤ) = Q at *
    have a1 : |X - W| ≤ 48 / 10 * Q := e3.trans (by linarith only [w2, p0])
    linarith only [x, e4, a1, x2, u2, p0]

/-- The scale: `R·C`, exact, times `2^-n`. -/
theorem expS_spec {R C c' : Binary64} {V z Y δ : ℝ} {n : ℕ} {j : ℤ} (fR : Fin64 R) (fC : Fin64 C) (fc : Fin64 c') (vR : val R = Model.roundAt fmt z)
    (vC : val C = 2 ^ (n + j)) (vc : val c' = 1 / 2 ^ n) (hV : V = Y / 2 ^ j) (V1 : 1 / 2 ^ 490 ≤ V) (hY : Y ≤ 2) (hY' : 1 / 2 ^ 1000 ≤ Y * 2 ^ n)
    (hn : n ≤ 400) (hz : |z - V| ≤ δ * V) (hδ : δ ≤ 6999 / 1000 * (1 / 2 ^ 53)) :
    Close64 (R * C * c') Y 3 ∧ (1 / 2 ^ 900 ≤ Y → |val (R * C * c') - Y| ≤ (δ + 101 / 100 * (1 / 2 ^ 53)) * Y) := by
  have p : (0 : ℝ) < 2 ^ j := by positivity
  have pn : (0 : ℝ) < 2 ^ n := by positivity
  have pn1 : (2 : ℝ) ^ n ≤ 2 ^ 400 := pow_le_pow_right₀ one_le_two hn
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) V1
  have hY2 : V * 2 ^ j = Y := by rw [hV]; field_simp
  have Y0 : 0 < Y := by rw [← hY2]; positivity
  have key := ulp8 (k := j) V1 hz hδ
  rw [hY2, ← vR] at key
  -- `R·C`
  have r1 : |val R - V| ≤ 1 / 2 ^ 49 * V := by
    have := abs_sub_le (val R) z V
    have e := rerr z; rw [← vR] at e
    have z1 := abs_le_of_sub hz; rw [abs_of_pos V0] at z1
    have d1 := mul_le_mul_of_nonneg_right hδ V0.le
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * V := le_trans (by norm_num) (mul_le_mul_of_nonneg_left V1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200))
    linarith only [this, e, z1, hz, d1, t, V0]
  have r2 := abs_le.1 r1
  have RC : val R * val C = val R * 2 ^ j * 2 ^ n := by rw [vC, zpow_add₀ (by norm_num), zpow_natCast]; ring
  have b1 : (1 - 1 / 2 ^ 49) * (Y * 2 ^ n) ≤ val R * val C := by
    have := mul_le_mul_of_nonneg_right (by linarith only [r2.1] : (1 - 1 / 2 ^ 49) * V ≤ val R) (mul_pos p pn).le
    rw [RC, ← hY2]; linarith only [this]
  have b2 : val R * val C ≤ (1 + 1 / 2 ^ 49) * (Y * 2 ^ n) := by
    have := mul_le_mul_of_nonneg_right (by linarith only [r2.2] : val R ≤ (1 + 1 / 2 ^ 49) * V) (mul_pos p pn).le
    rw [RC, ← hY2]; linarith only [this]
  have b0 : 0 < val R * val C := lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos Y0 pn)) b1
  have b3 : val R * val C ≤ 2 ^ 500 := b2.trans (by
    have := mul_le_mul hY pn1 pn.le zero_le_two
    refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num))
  have g : OnGrid (val R * val C) := by
    rw [vC]; refine scale_exact (onGrid_val fR) _ ?_
    rw [← vC, abs_of_pos b0]
    exact le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hY' (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 49))) b1
  obtain ⟨f1, u1, -⟩ := op_mul fR fC (by rw [abs_of_pos b0]; exact b3.trans (by norm_num))
  rw [roundAt_of_onGrid g] at u1
  have e : val (R * C) * val c' = val R * 2 ^ j := by rw [u1, RC, vc]; field_simp
  have b4 : |val (R * C) * val c'| ≤ 2 ^ 1000 := by
    rw [u1, vc, abs_of_pos (mul_pos b0 (by positivity)), mul_one_div]
    exact (div_le_self b0.le (one_le_pow₀ one_le_two)).trans (b3.trans (by norm_num))
  obtain ⟨f2, u2, -⟩ := op_mul f1 fc b4
  refine ⟨Or.inl ⟨f2, ?_⟩, fun hb => ?_⟩
  · rw [u2, e]
    refine key.trans (le_of_eq ?_)
    norm_num
  · have rj : val R * 2 ^ j - Y = (val R - V) * 2 ^ j := by rw [← hY2]; ring
    have r3 : |val R * 2 ^ j - Y| ≤ (δ + 101 / 100 * (1 / 2 ^ 53)) * Y := by
      rw [rj, abs_mul, abs_of_pos p, ← hY2, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ p.le
      have := abs_sub_le (val R) z V
      have e := rerr z; rw [← vR] at e
      have z1 := abs_le_of_sub hz; rw [abs_of_pos V0] at z1
      have d1 := mul_le_mul_of_nonneg_right hδ V0.le
      have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * V := le_trans (by norm_num) (mul_le_mul_of_nonneg_left V1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200))
      linarith only [this, e, z1, hz, d1, t, V0]
    have g2 : OnGrid (val R * 2 ^ j) := by
      refine scale_exact (onGrid_val fR) _ ?_
      have k := (abs_le.1 r3).1
      have k2 := mul_le_mul_of_nonneg_right (show δ + 101 / 100 * (1 / 2 ^ 53) ≤ 1 / 2 by
        refine (add_le_add_left hδ _).trans (by norm_num)) Y0.le
      refine le_trans ?_ (le_abs_self _)
      have n : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 / 2 * (1 / 2 ^ 900) := by norm_num
      linarith only [k, k2, hb, n]
    rw [u2, e, roundAt_of_onGrid g2]; exact r3

/-- The same far below the smallest double: the result is at most the smallest one. -/
theorem expS_tiny {R C c' : Binary64} {V z Y δ : ℝ} {j : ℤ} (fR : Fin64 R) (fC : Fin64 C) (fc : Fin64 c') (vR : val R = Model.roundAt fmt z)
    (vC : val C = 2 ^ (200 + j)) (vc : val c' = 1 / 2 ^ 200) (hV : V = Y / 2 ^ j) (V1 : 1 / 2 ^ 490 ≤ V) (hY : Y ≤ 1 / 2 ^ 1200)
    (hz : |z - V| ≤ δ * V) (hδ : δ ≤ 6999 / 1000 * (1 / 2 ^ 53)) : Close64 (R * C * c') Y 3 := by
  have p : (0 : ℝ) < 2 ^ j := by positivity
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) V1
  have hY2 : V * 2 ^ j = Y := by rw [hV]; field_simp
  have Y0 : 0 < Y := by rw [← hY2]; positivity
  have r1 : |val R| ≤ 2 * V := by
    have e := rerr z; rw [← vR] at e
    have z1 := abs_le_of_sub hz; rw [abs_of_pos V0] at z1
    have d1 := mul_le_mul_of_nonneg_right hδ V0.le
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * V := le_trans (by norm_num) (mul_le_mul_of_nonneg_left V1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200))
    have := abs_le_of_sub e
    linarith only [this, z1, d1, t, V0]
  have w1 : |val R * val C| ≤ 1 / 2 ^ 999 := by
    rw [abs_mul, vC, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (200 + j)), zpow_add₀ (by norm_num)]
    have k := mul_le_mul_of_nonneg_right r1 (by positivity : (0 : ℝ) ≤ 2 ^ (200 : ℤ) * 2 ^ j)
    have k2 := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ 2 * 2 ^ (200 : ℤ))
    have n : (2 : ℝ) * 2 ^ (200 : ℤ) * (1 / 2 ^ 1200) = 1 / 2 ^ 999 := by norm_num
    rw [n, ← hY2] at k2
    linarith only [k, k2]
  obtain ⟨f1, -, e1⟩ := op_mul fR fC (w1.trans (by norm_num))
  have w2 : |val (R * C) * val c'| ≤ 1 / 2 ^ 1190 := by
    rw [abs_mul, vc, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 200)]
    have b : |val (R * C)| ≤ (1 + 1 / 2 ^ 53) * (1 / 2 ^ 999) + 1 / 2 ^ 1000 := (abs_le_of_sub e1).trans (by linarith only [w1])
    exact (mul_le_mul_of_nonneg_right b (by positivity)).trans (by norm_num)
  obtain ⟨f2, v2, -⟩ := op_mul f1 fc (w2.trans (by norm_num))
  refine Or.inl ⟨f2, ?_⟩
  have e4 := roundAt_err (val (R * C) * val c')
  rw [← v2, u_eq] at e4
  have k := abs_sub_le (val (R * C * c')) (val (R * C) * val c') Y
  have k2 := abs_sub (val (R * C) * val c') Y
  rw [abs_of_pos Y0] at k2
  have u2 := ulp64_ge_min Y
  have n1 : (1 : ℝ) / 2 ^ 1190 ≤ 2 ^ (-1074 : ℤ) := by rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]; norm_num
  have n2 : (1 : ℝ) / 2 ^ 1200 ≤ 2 ^ (-1074 : ℤ) := by rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]; norm_num
  have hη : η = 1 / 2 * (2 : ℝ) ^ (-1074 : ℤ) := by unfold η; rw [show (-1075 : ℤ) = -1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  rw [hη] at e4
  have p0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  generalize (2 : ℝ) ^ (-1074 : ℤ) = Q at *
  have a := abs_nonneg (val (R * C) * val c')
  linarith only [k, k2, u2, n1, n2, e4, w2, hY, p0, a]

end Mathri.Special.GammaInc
