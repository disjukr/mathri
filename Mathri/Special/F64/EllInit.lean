/-
The start of Gauss's transformation in pairs (`Mathri.Special.F64.EllStep`): `1 - k²` (`pOneSub`), within `2^-100`
relatively for every `k < 1`, and the norm `√(s² + c²)` of a computed sine and cosine (`pNorm`). With it in the place of
`1` the transformation runs exactly at the angle of `(s, c)`, however the two are off.
-/
module

public import Mathri.Special.F64.EllStep
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1 - k²`. -/
def pOneSub (b : Bool) (k : Binary64) : Pair :=
  let p := k * k
  let s := pF2 (d64 0x3ff0000000000000) (-p)
  pF2 s.1 (s.2 - mulE b k k p)

/-- `√(s² + c²)`, near `1`, from the squares. -/
def pNorm (s2 c2 : Pair) : Pair :=
  let t := pAd2 s2 c2
  (d64 0x3ff0000000000000, ((t.1 - d64 0x3ff0000000000000) + t.2) * d64 0x3fe0000000000000)

/-- The error of a product, exactly. -/
theorem mulE_exact (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx0 : (2 : ℝ) ^ (-480 : ℤ) ≤ |val x|) (hx1 : |val x| ≤ 2 ^ (500 : ℤ))
    (hy0 : (2 : ℝ) ^ (-480 : ℤ) ≤ |val y|) (hy1 : |val y| ≤ 2 ^ (400 : ℤ)) :
    Fin64 (x * y) ∧ Fin64 (mulE b x y (x * y)) ∧ val (mulE b x y (x * y)) = val x * val y - val (x * y) := by
  have hxy : |val x * val y| ≤ 2 ^ (900 : ℤ) := by
    rw [abs_mul, show (900 : ℤ) = 500 + 400 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul hx1 hy1 (abs_nonneg _) (by positivity)
  cases b
  · exact dkP_spec fx fy (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hx0) (hx1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hy0) (hy1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      (hxy.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  · have f1 := mul_fin fx fy (hxy.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have g := onGrid_neg (mul_err_onGrid (onGrid_val fx) (onGrid_val fy) hx0 hy0 (by norm_num))
    rw [← mul_val f1, neg_sub] at g
    have r : val x * val y + val (-(x * y)) = val x * val y - val (x * y) := by rw [val_neg f1]; ring
    have e := roundAt_err (val x * val y)
    rw [← mul_val f1] at e
    have f2 : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin f1) (by
      rw [r, abs_sub_comm]
      refine e.trans ?_
      have h1 : u * |val x * val y| ≤ 1 * 2 ^ (900 : ℤ) := mul_le_mul (by norm_num [u]) hxy (abs_nonneg _) (by norm_num)
      have h2 : η ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (901 : ℤ) = 2 * 2 ^ (900 : ℤ) := by rw [show (901 : ℤ) = 1 + 900 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      have h4 : (2 : ℝ) ^ (901 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [h1, h2, h3, h4])
    refine ⟨f1, f2, ?_⟩
    change val (ExecFloat.Binary.fma x y (-(x * y))) = _
    rw [fma_val f2, r, roundAt_of_onGrid g]

/-- **`1 - k²`.** -/
theorem oneSub_pr (b : Bool) {k : Binary64} (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k < 1) :
    Prn 2 53 (pOneSub b k) (1 - val k ^ 2) := by
  obtain ⟨fo, vo⟩ := dq_one_ok
  have ak : |val k| = val k := abs_of_nonneg k0
  have q0 : 0 ≤ val k * val k := mul_nonneg k0 k0
  have aq : |val k * val k| = val k * val k := abs_of_nonneg q0
  have kk1 : val k * val k ≤ 1 := by have := mul_le_mul k1.le k1.le k0 (by norm_num); linarith only [this]
  obtain ⟨f1, f2, e1, e2⟩ := mulE_near b fk fk (by rw [ak]; linarith only [k1, (by norm_num : (1 : ℝ) ≤ 2 ^ 64)])
    (by rw [ak]; linarith only [k1, (by norm_num : (1 : ℝ) ≤ 2 ^ 64)]) (by rw [aq]; linarith only [kk1, (by norm_num : (1 : ℝ) ≤ 2 ^ 11)])
  rw [aq] at e1 e2
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 120 := by norm_num
  -- `p ≤ 1`
  have p1 : val (k * k) ≤ 1 := by
    rw [mul_val f1]
    have := FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt_mono fmt kk1
    rwa [roundAt_of_onGrid (show OnGrid (1 : ℝ) from ⟨1, 0, by norm_num, by norm_num, by norm_num⟩)] at this
  have np : val (-(k * k)) = -val (k * k) := val_neg f1
  have pl : -(1 / 2 ^ 1000) ≤ val (k * k) := by linarith only [a1.1, q0, mul_nonneg (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 53 by norm_num) q0]
  have ap : |val (k * k)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [pl, p1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1)]
  obtain ⟨g1, g2, v, e, l⟩ := ddl_f2s fo (neg_fin f1) (by rw [vo]; norm_num) (.inl (by rw [vo, np, abs_neg, abs_one]; exact ap))
  rw [vo, np] at v e
  have sq : val k ^ 2 = val k * val k := by ring
  by_cases hp : val (k * k) ≤ 1 / 2
  · -- far from 1: every error is absolute
    have X2 : 1 / 4 ≤ 1 - val k ^ 2 := by rw [sq]; linarith only [a1.1, hp, kk1, t1, t2, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 8)]
    have r := rerr (1 + -val (k * k))
    rw [← v] at r
    have rb : |1 + -val (k * k)| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [pl, p1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1)]
    have r' := abs_le.1 r
    set s2 := val (-(k * k) - (d64 0x3ff0000000000000 + -(k * k) - d64 0x3ff0000000000000)) with hs2
    have hs : |s2| ≤ 3 / 2 ^ 53 := by
      rw [abs_le]; constructor <;> linarith only [r'.1, r'.2, e, rb, t1, t2, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 53)]
    have hE : |val (mulE b k k (k * k))| ≤ 3 / 2 ^ 53 := by
      rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, kk1, q0, t1, t2, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 55)]
    have h1 := abs_le.1 hs
    have h2 := abs_le.1 hE
    have hd : |s2 - val (mulE b k k (k * k))| ≤ 6 / 2 ^ 53 := by rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    obtain ⟨g3, -, e3⟩ := op_sub g2 f2 (hd.trans (by norm_num))
    have a3 := abs_le.1 e3
    have hd' := abs_le.1 hd
    refine pr_f2 (k := 2) g1 g3 (by linarith only [X2, (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 4)]) (by rw [sq]; linarith only [q0]) ?_ ?_ ?_ (by norm_num)
    · change |val (d64 0x3ff0000000000000 + -(k * k)) - _| ≤ _
      rw [sq, abs_le]
      rw [sq] at X2
      constructor <;> linarith only [e, h1.1, h1.2, a1.1, a1.2, kk1, t1, t2, X2, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 55)]
    · change |val (-(k * k) - (d64 0x3ff0000000000000 + -(k * k) - d64 0x3ff0000000000000) - mulE b k k (k * k))| ≤ _
      rw [abs_le]
      constructor <;> linarith only [a3.1, a3.2, hd, hd'.1, hd'.2, t1, t2, X2, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 55)]
    · change |val (d64 0x3ff0000000000000 + -(k * k)) +
        val (-(k * k) - (d64 0x3ff0000000000000 + -(k * k) - d64 0x3ff0000000000000) - mulE b k k (k * k)) - _| ≤ _
      rw [sq, abs_le]
      rw [sq] at X2
      constructor <;> linarith only [e, a3.1, a3.2, hd, a2.1, a2.2, kk1, t1, t2, X2, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 110)]
  · -- near 1: all is exact
    have hp := (not_le.1 hp).le
    have k2 : 1 / 2 ≤ val k := by
      by_contra h
      have h := (not_le.1 h).le
      have := mul_le_mul h h k0 (by norm_num)
      linarith only [this, a1.2, hp, t1, t2, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 55)]
    -- `k ≤ 1 - 2^-53`
    have k3 : val k ≤ 1 - 1 / 2 ^ 53 := by
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fk) (-1) (by rw [ak]; norm_num; linarith only [k2])
      have e53 : (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 := by norm_num
      rw [e53] at hn
      have h1 : (n : ℝ) < 2 ^ 53 := by
        have := k1; rw [hn, mul_one_div, div_lt_one (by positivity)] at this; exact this
      have h2 : n ≤ 2 ^ 53 - 1 := by have : n < 2 ^ 53 := by exact_mod_cast h1
                                     omega
      have h3 : (n : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast h2
      rw [hn]
      have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
      linarith only [this, (by norm_num : ((2 : ℝ) ^ 53 - 1) * (1 / 2 ^ 53) = 1 - 1 / 2 ^ 53)]
    have kk3 : val k * val k ≤ 1 - 2 / 2 ^ 53 + 1 / 2 ^ 106 := by
      have := mul_le_mul k3 k3 k0 (by norm_num)
      exact this.trans (by norm_num)
    obtain ⟨-, -, eE⟩ := mulE_exact b fk fk (by rw [ak]; exact le_trans (by norm_num) k2) (by rw [ak]; exact k1.le.trans (by norm_num))
      (by rw [ak]; exact le_trans (by norm_num) k2) (by rw [ak]; exact k1.le.trans (by norm_num))
    -- `1 - p` is exact, the rest is the error of the product
    have gp : OnGrid (1 + -val (k * k)) := by
      have := sterbenz (show OnGrid (1 : ℝ) from ⟨1, 0, by norm_num, by norm_num, by norm_num⟩) (onGrid_val f1) (by linarith only [hp]) (by linarith only [p1])
      rw [← sub_eq_add_neg, ← this]; exact onGrid_roundAt _
    rw [roundAt_of_onGrid gp] at v
    have s0 : val (-(k * k) - (d64 0x3ff0000000000000 + -(k * k) - d64 0x3ff0000000000000)) = 0 := by linarith only [v, e]
    have hE : |val (mulE b k k (k * k))| ≤ 1 / 2 ^ 53 := by
      rw [eE, abs_sub_comm]; linarith only [e1, kk3, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200), (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 110)]
    have gm : OnGrid (val (-(k * k) - (d64 0x3ff0000000000000 + -(k * k) - d64 0x3ff0000000000000)) - val (mulE b k k (k * k))) := by
      rw [s0, zero_sub]; exact onGrid_neg (onGrid_val f2)
    have f3 : Fin64 (-(k * k) - (d64 0x3ff0000000000000 + -(k * k) - d64 0x3ff0000000000000) - mulE b k k (k * k)) :=
      sub_fin g2 f2 (by rw [s0, zero_sub, abs_neg]; exact hE.trans (by norm_num))
    have v3 := sub_exact f3 gm
    rw [s0, zero_sub] at v3
    have s1 : 1 / 2 ^ 53 ≤ val (d64 0x3ff0000000000000 + -(k * k)) := by
      rw [v]; linarith only [a1.2, kk3, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200), (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 110)]
    have s2 : 0 < val (d64 0x3ff0000000000000 + -(k * k)) := lt_of_lt_of_le (by positivity) s1
    obtain ⟨h1, h2, h3, h4, -⟩ := ddl_f2s g1 f3 (by rw [abs_of_pos s2, v]; linarith only [pl, hp, (by norm_num : (1 : ℝ) ≤ 2 ^ 60)])
      (.inl (by rw [v3, abs_neg, abs_of_pos s2]; exact hE.trans s1))
    have tot : val (d64 0x3ff0000000000000 + -(k * k)) +
        val (-(k * k) - (d64 0x3ff0000000000000 + -(k * k) - d64 0x3ff0000000000000) - mulE b k k (k * k)) = 1 - val k ^ 2 := by
      rw [v3, eE, v, sq]; ring
    have X0 : 1 / 2 ^ 53 ≤ 1 - val k ^ 2 := by rw [sq]; linarith only [kk3, (by norm_num : (1 : ℝ) / 2 ^ 106 ≤ 1 / 2 ^ 54)]
    have X1 : 0 < 1 - val k ^ 2 := lt_of_lt_of_le (by positivity) X0
    have nm : |val (pOneSub b k).2| ≤ 9 / 8 / 2 ^ 53 * (1 - val k ^ 2) := by
      have r := rerr (1 - val k ^ 2)
      have q : val (pOneSub b k).1 + val (pOneSub b k).2 = 1 - val k ^ 2 := h4.trans tot
      have q1 : val (pOneSub b k).1 = _ := h3
      rw [tot] at q1
      rw [← q1, abs_of_pos X1] at r
      rw [eq_sub_of_add_eq' q, ← neg_sub, abs_neg]
      linarith only [r, X0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 8 / 2 ^ 53 * (1 / 2 ^ 53))]
    refine ⟨⟨h1, h2, X0, by rw [sq]; linarith only [q0], by linarith only [nm, X1], ?_⟩, nm⟩
    have q := h4.trans tot
    have q' : val (pOneSub b k).1 + val (pOneSub b k).2 = 1 - val k ^ 2 := q
    rw [q', sub_self, abs_zero]; positivity

/-- **The norm.** -/
theorem norm_pr {K : ℝ} {ps2 pc2 : Pair} {s2 c2 : ℝ} (hs : Pr K 124 ps2 s2) (hc : Pr K 124 pc2 c2) (K0 : 0 ≤ K) (hK : K ≤ 2 ^ 30)
    (h : |s2 + c2 - 1| ≤ 1 / 2 ^ 56) : Pr (K + 16) 1 (pNorm ps2 pc2) √(s2 + c2) := by
  have hh := abs_le.1 h
  have b56 : (1 : ℝ) / 2 ^ 56 ≤ 1 / 16 := by norm_num
  have X1 : s2 + c2 ≤ 2 := by linarith only [hh.2, b56]
  have t := hs.ad2 hc (hK.trans (by norm_num)) (by norm_num) (by linarith only [X1])
  obtain ⟨fo, vo⟩ := dq_one_ok
  obtain ⟨fh, vh⟩ := dq_half_ok
  set p := pAd2 ps2 pc2 with hp
  have X0 := t.pos
  have hd := abs_le.1 (t.toPr.head (by linarith only [hK, (by norm_num : (2 : ℝ) ^ 30 + 2 ≤ 2 ^ 50)]))
  have ln := abs_le.1 t.nm
  have er := abs_le.1 t.err
  have k60 : (K + 2) / 2 ^ 100 * (s2 + c2) ≤ (K + 2) / 2 ^ 100 * (1 + 1 / 2 ^ 56) := mul_le_mul_of_nonneg_left (by linarith only [hh.2]) (by positivity)
  have k61 : (K + 2) / 2 ^ 100 ≤ 1 / 2 ^ 60 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hK, (by norm_num : (2 : ℝ) ^ 30 + 2 ≤ 1 / 2 ^ 60 * 2 ^ 100)]
  -- `t - 1` is exact
  have g : OnGrid (val p.1 - 1) := by
    have := sterbenz (onGrid_val t.fh) (show OnGrid (1 : ℝ) from ⟨1, 0, by norm_num, by norm_num, by norm_num⟩)
      (by linarith only [hd.2, X1, hh.2, b56]) (by linarith only [hd.1, X1, hh.1, b56])
    rw [← this]; exact onGrid_roundAt _
  have b1 : |val p.1 - 1| ≤ 1 / 2 ^ 45 := by
    rw [abs_le]; constructor <;> linarith only [hd.1, hd.2, hh.1, hh.2, X1]
  have b2 : |val p.2| ≤ 9 / 8 / 2 ^ 50 := by rw [abs_le]; constructor <;> linarith only [ln.1, ln.2, hh.2, b56]
  have f1 : Fin64 (p.1 - d64 0x3ff0000000000000) := sub_fin t.fh fo (by rw [vo]; exact b1.trans (by norm_num))
  have v1 : val (p.1 - d64 0x3ff0000000000000) = val p.1 - 1 := by rw [sub_exact f1 (by rwa [vo]), vo]
  have eN : val p.1 - 1 + val p.2 = s2 + c2 - 1 + (val p.1 + val p.2 - (s2 + c2)) := by ring
  have w1 : |val p.1 - 1 + val p.2| ≤ 9 / 8 / 2 ^ 56 := by
    rw [abs_le]; constructor <;> linarith only [eN, er.1, er.2, k60, k61, hh.1, hh.2]
  obtain ⟨f2, -, e2⟩ := op_add f1 t.fl (by rw [v1]; exact w1.trans (by norm_num))
  rw [v1] at e2
  have a2 := abs_le.1 e2
  have aw := abs_le.1 w1
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := by norm_num
  have w2 : |val (p.1 - d64 0x3ff0000000000000 + p.2) * (1 / 2)| ≤ 1 / 2 ^ 56 := by
    rw [abs_le]; constructor <;> linarith only [a2.1, a2.2, aw.1, aw.2, w1, t0, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 60)]
  obtain ⟨f3, -, e3⟩ := op_mul f2 fh (by rw [vh]; exact w2.trans (by norm_num))
  rw [vh] at e3
  have a3 := abs_le.1 e3
  -- the root
  have r0 := Real.sqrt_pos.2 X0
  have rr := Real.mul_self_sqrt X0.le
  have R1 : 1 / 2 ≤ √(s2 + c2) := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hh.1, b56])
  have R2 : |√(s2 + c2) - 1| ≤ 1 / 2 ^ 56 := by
    have e : (√(s2 + c2) - 1) * (√(s2 + c2) + 1) = s2 + c2 - 1 := by linear_combination rr
    have := congrArg abs e
    rw [abs_mul, abs_of_pos (by positivity : 0 < √(s2 + c2) + 1)] at this
    have k := mul_le_mul_of_nonneg_left (show 1 ≤ √(s2 + c2) + 1 by linarith only [r0]) (abs_nonneg (√(s2 + c2) - 1))
    linarith only [this, k, h]
  have R3 : |1 + (s2 + c2 - 1) / 2 - √(s2 + c2)| ≤ 1 / 2 ^ 112 := by
    have e : 1 + (s2 + c2 - 1) / 2 - √(s2 + c2) = (√(s2 + c2) - 1) * (√(s2 + c2) - 1) / 2 := by linear_combination (-1 / 2) * rr
    rw [e, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul R2 R2 (abs_nonneg _) (by positivity)
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 56 * (1 / 2 ^ 56) = 1 / 2 ^ 112)]
  have aR := abs_le.1 R3
  have aR2 := abs_le.1 R2
  have kr : (K + 2) / 2 ^ 100 * (1 / 2) ≤ (K + 2) / 2 ^ 100 * √(s2 + c2) := mul_le_mul_of_nonneg_left R1 (by positivity)
  refine ⟨fo, f3, by rw [pow_one]; exact R1, by linarith only [aR2.2, (by norm_num : (1 : ℝ) / 2 ^ 56 ≤ 1)], ?_, ?_⟩
  · change |val (_ * _)| ≤ _
    have := abs_sub_abs_le_abs_sub (val ((p.1 - d64 0x3ff0000000000000 + p.2) * d64 0x3fe0000000000000)) (val (p.1 - d64 0x3ff0000000000000 + p.2) * (1 / 2))
    linarith only [this, e3, w2, R1, t0, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 60)]
  · change |val (d64 0x3ff0000000000000) + val (_ * _) - _| ≤ _
    rw [vo, show (K + 16) / 2 ^ 100 * √(s2 + c2) = (K + 2) / 2 ^ 100 * √(s2 + c2) + 14 / 2 ^ 100 * √(s2 + c2) by ring, abs_le]
    have kt : 0 ≤ (K + 2) / 2 ^ 100 * (1 / 2 ^ 56) := by positivity
    have ku : (K + 2) / 2 ^ 100 * (1 / 2 ^ 56) ≤ 1 / 2 ^ 60 * (1 / 2 ^ 56) := mul_le_mul_of_nonneg_right k61 (by positivity)
    constructor <;> linarith only [a3.1, a3.2, w2, a2.1, a2.2, w1, eN, er.1, er.2, k60, kr, kt, ku, aR.1, aR.2, R1, t0,
      (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 105), (by norm_num : (1 : ℝ) / 2 ^ 60 * (1 / 2 ^ 56) ≤ 1 / 2 ^ 105), (by norm_num : (1 : ℝ) / 2 ^ 112 ≤ 1 / 2 ^ 105)]

end Mathri.Special.F64
