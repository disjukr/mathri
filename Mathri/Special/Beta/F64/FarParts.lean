/-
The parts of the binary64 `beta` and `lbeta` for `a ≥ 16` (docs/beta64.md), with FMA (`f`) or without: `(k - h)·p` (`kMul`),
the logarithm with a correction (`lnC_ap`), `b + (a - h)·log(a/(a + b))` for `b/a ≥ 5/256` (`tbig`), and Stirling's corrections (`corr`).
-/
module

public import Mathri.Special.Beta.F64.Log
public import Mathri.Special.Beta.F64.Ser
public import Mathri.Special.Beta.F64.Quo
public import Mathri.Special.F64.InvPair
import Mathri.F64.Exact
import Mathri.Real.Log2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(k - h)·p`. -/
def kMul (f : Bool) (k h : Binary64) (p : Binary64 × Binary64) : Binary64 × Binary64 :=
  addLo (mulD f (t2s k (-h)).1 p) ((t2s k (-h)).2 * p.1)

theorem kMul_ap (f : Bool) {k h : Binary64} {p : Binary64 × Binary64} {v ε M : ℝ} (hp : Ap p v ε M) (fk : Fin64 k) (fh : Fin64 h)
    (hh : val h = 0 ∨ val h = 1 / 2) (hk : 15 ≤ val k) (hk1 : val k ≤ 2 ^ 70) (hl : 1 / 2 ^ 80 ≤ |val p.1|) (hM : M ≤ 2 ^ 9) :
    Ap (kMul f k h p) ((val k - val h) * v) (val k * ε * (1 + 1 / 2 ^ 40) + val k * M / 2 ^ 90 + 1 / 2 ^ 189) (val k * M * (33 / 32)) := by
  have h0 : 0 ≤ val h := by rcases hh with h | h <;> rw [h]; norm_num
  have h1 : val h ≤ 1 / 2 := by rcases hh with h | h <;> rw [h]; norm_num
  have B : (2 : ℝ) ^ 70 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B1 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have K0 : 0 < val k := by linarith only [hk]
  obtain ⟨g1, g2, v1, v2⟩ := t2s_spec fk (neg_fin fh) (by rw [abs_of_pos K0]; exact hk1.trans B)
    (by rw [val_neg fh, abs_neg, abs_of_nonneg h0]; linarith only [h1, B1])
  rw [val_neg fh] at v1 v2
  have r := rn_err (val k + -val h)
  rw [← v1, abs_of_pos (by linarith only [hk, h1] : 0 < val k + -val h)] at r
  unfold kMul
  generalize t2s k (-h) = s at *
  have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have r2 : |val s.2| ≤ val k * (1 / 2 ^ 53) := by
    rw [show val s.2 = -(val s.1 - (val k + -val h)) by linarith only [v2], abs_neg]
    rcases hh with hh | hh
    · rw [v1, hh, neg_zero, add_zero, roundAt_of_onGrid (onGrid_val fk), sub_self, abs_zero]; positivity
    · rw [hh] at r; rw [hh]; linarith only [r, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 from t]
  have r' := abs_le.1 r
  have s0 : 0 < val s.1 := by linarith only [r'.1, hk, h1, t]
  have M0 := hp.nonneg
  have e0 : 0 ≤ ε := (abs_nonneg _).trans hp.err
  have s1 : val s.1 ≤ val k * (1 + 1 / 2 ^ 50) := by linarith only [r'.2, h0, t, hk]
  have a1 := mulD_ap f hp g1 (by rw [abs_of_pos s0]; linarith only [r'.1, hk, h1, t, show (1 : ℝ) / 2 ^ 150 ≤ 1 by norm_num])
    (by rw [abs_of_pos s0, v1]; exact rn_le (by have := onGrid_of_int 1 70 (by norm_num) (by norm_num); rwa [Int.cast_one, one_mul] at this)
          (by have : (2 : ℝ) ^ (70 : ℤ) = 2 ^ 70 := by norm_num
              linarith only [hk1, h0, this])) hl (hM.trans (by norm_num))
  rw [abs_of_pos s0] at a1
  have kM0 : 0 ≤ val k * M := mul_nonneg K0.le M0
  have d1 : |val s.2 * val p.1| ≤ val k * M / 2 ^ 53 := by
    rw [abs_mul]; refine (mul_le_mul r2 hp.hi (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have kM1 : val k * M ≤ 2 ^ 79 := (mul_le_mul hk1 hM M0 (by positivity)).trans (by norm_num)
  obtain ⟨g3, -, e3⟩ := op_mul g2 hp.f1 (d1.trans (by
    have : (2 : ℝ) ^ 79 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num); linarith only [this, kM1, kM0]))
  have e3' := abs_le_of_sub e3
  have sM : val s.1 * M ≤ val k * M * (1 + 1 / 2 ^ 50) := by have := mul_le_mul_of_nonneg_right s1 M0; linarith only [this]
  have sE : val s.1 * ε ≤ val k * ε * (1 + 1 / 2 ^ 50) := by have := mul_le_mul_of_nonneg_right s1 e0; linarith only [this]
  have kM2 : 1 / 2 ^ 80 ≤ val k * M := by
    have := mul_le_mul (show (1 : ℝ) ≤ val k by linarith only [hk]) (hl.trans hp.hi) (by positivity) K0.le; linarith only [this]
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 250 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have a2 := addLo_ap (d := s.2 * p.1) (a1.mono (ε' := val k * ε * (1 + 1 / 2 ^ 50) + val k * M / 2 ^ 94 + 1 / 2 ^ 190)
      (M' := val k * M * (65 / 64)) (by linarith only [sM, sE, kM0]) (by linarith only [sM, kM0])) g3
    (by linarith only [e3', d1, t1, kM2]) (by linarith only [kM2, show (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 80 by norm_num])
    (by linarith only [kM1, show (2 : ℝ) ^ 79 * (65 / 64) ≤ 2 ^ 80 by norm_num, kM0])
  have d2 : |val s.2 * (val p.1 - v)| ≤ val k * (1 / 2 ^ 53) * (ε + M / 2 ^ 44) := by
    rw [abs_mul]
    refine mul_le_mul r2 ?_ (abs_nonneg _) (by positivity)
    have := abs_sub (val p.1 + val p.2 - v) (val p.2)
    rw [show val p.1 + val p.2 - v - val p.2 = val p.1 - v by ring] at this
    linarith only [this, hp.err, hp.lo]
  refine (a2.of_near (δ := val k * (1 / 2 ^ 53) * (ε + M / 2 ^ 44) + (val k * M / 2 ^ 106 + 1 / 2 ^ 250)) ?_).mono ?_ (by linarith only [kM0])
  · rw [show val s.1 * v + val (s.2 * p.1) - (val k - val h) * v =
      val s.2 * (val p.1 - v) + (val (s.2 * p.1) - val s.2 * val p.1) by linear_combination v * v2]
    refine (abs_add_le _ _).trans (add_le_add d2 ?_)
    linarith only [e3, d1, t1]
  · linarith only [kM0, mul_nonneg K0.le e0, show (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 191 by norm_num, show (1 : ℝ) / 2 ^ 189 = 1 / 2 ^ 190 + 2 * (1 / 2 ^ 191) by norm_num, show (0 : ℝ) < 1 / 2 ^ 191 by positivity]

/-- `log(1 + w)` for a tiny `w`. -/
theorem log1p_tiny {w : ℝ} (h : |w| ≤ 1 / 2 ^ 20) : |Real.log (1 + w) - w| ≤ w * w * 2 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -w) (by rw [abs_neg]; linarith only [h]) 1
  rw [abs_neg, sub_neg_eq_add] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  push_cast at h1
  have h2 : |w| ^ (1 + 1) / (1 - |w|) ≤ w * w * 2 := by
    rw [show |w| ^ (1 + 1) = w * w by rw [pow_succ, pow_one, abs_mul_abs_self], div_le_iff₀ (by linarith only [h])]
    have := mul_le_mul_of_nonneg_left h (mul_self_nonneg w)
    linarith only [this, mul_self_nonneg w]
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  congr 1; ring

/-- **A logarithm with a correction**. -/
theorem lnC_ap (f : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {X d : Binary64} (fX : Fin64 X) (fd : Fin64 d)
    (hX : 1 / 2 ^ 1000 ≤ val X) (hX1 : val X ≠ 1) {w M : ℝ} (hw : |w| ≤ 1 / 2 ^ 50) (hd : |val d - w| ≤ 1 / 2 ^ 97)
    (hM : |Real.log (val X)| * (129 / 128) + 1 / 2 ^ 60 ≤ M) (hM2 : 2 ≤ M) (hM3 : M ≤ 2 ^ 80) (hd2 : |val d| ≤ M / 2 ^ 52) :
    Ap (addLo (lnF f T X) d) (Real.log (val X * (1 + w))) (27 / 2 ^ 73 + M / 2 ^ 77) (M * (129 / 128)) ∧
      1 / 2 ^ 64 ≤ |val (addLo (lnF f T X) d).1| := by
  obtain ⟨a, l⟩ := lnF_ap f hT fX (le_trans (by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hX) hX1 hM
  have X0 : 0 < val X := lt_of_lt_of_le (by positivity) hX
  refine ⟨?_, l⟩
  have b := addLo_ap a fd hd2 (by linarith only [hM2, show (1 : ℝ) / 2 ^ 120 ≤ 1 by norm_num]) hM3
  have w1 := log1p_tiny (hw.trans (by norm_num))
  have w2 : w * w ≤ 1 / 2 ^ 100 := by
    rw [← abs_mul_abs_self w]; exact (mul_le_mul hw hw (abs_nonneg _) (by positivity)).trans (by norm_num)
  refine (b.of_near (δ := 1 / 2 ^ 97 + 1 / 2 ^ 99) ?_).mono (by linarith only [hM2]) le_rfl
  rw [Real.log_mul X0.ne' (by linarith only [(abs_le.1 hw).1, show (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 by norm_num]),
    show Real.log (val X) + val d - (Real.log (val X) + Real.log (1 + w)) = (val d - w) - (Real.log (1 + w) - w) by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [hd, w1, w2]

/-! ## `b + (a - h)·log(a/(a + b))` -/

/-- `a = x`, `b = y`, `a + b = s + e`. -/
def tbig (f : Bool) (T : List (BitVec 64)) (h x y s e : Binary64) : Binary64 × Binary64 :=
  addD (kMul f x h (addLo (lnF f T (x / s)) ((quoR f (x / s) x s - x / s * e) / x))) y

/-- The correction of `RN(a/s)` for `a/(a + b)`. -/
private theorem quo_corr (f : Bool) {x s e : Binary64} (fx : Fin64 x) (fs : Fin64 s) (fe : Fin64 e) (hx : 15 ≤ val x)
    (hx1 : val x ≤ 2 ^ 70) (hs : val x ≤ val s) (hs1 : val s ≤ val x * (2 + 1 / 2 ^ 40)) (he : |val e| ≤ val s / 2 ^ 53 * (1 + 1 / 2 ^ 40)) :
    Fin64 (x / s) ∧ |val (x / s) - val x / val s| ≤ 1 / 2 ^ 52 ∧ Fin64 ((quoR f (x / s) x s - x / s * e) / x) ∧
      |val ((quoR f (x / s) x s - x / s * e) / x)| ≤ 1 / 2 ^ 51 ∧
      ∃ w, |w| ≤ 1 / 2 ^ 50 ∧ |val ((quoR f (x / s) x s - x / s * e) / x) - w| ≤ 1 / 2 ^ 97 ∧
        val x / (val s + val e) = val (x / s) * (1 + w) := by
  have x0 : 0 < val x := by linarith only [hx]
  have s0 : 0 < val s := by linarith only [x0, hs]
  have q1 : val x / val s ≤ 1 := by rw [div_le_one s0]; exact hs
  have q0 : 49 / 100 ≤ val x / val s := by rw [le_div_iff₀ s0]; linarith only [hs1, x0]
  have B : (2 : ℝ) ^ 71 * (1 + 1 / 2 ^ 30) ≤ 2 ^ 500 := by norm_num
  obtain ⟨fq, eq, fr, er, er2⟩ := quo_spec f fx fs (le_trans (by norm_num) hx) (hx1.trans (by norm_num))
    ((one_div_le_one_div_of_le one_pos (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (by linarith only [hs, hx]))
    (by linarith only [hs1, hx1, B])
    ((one_div_pow_le_one_div_pow_of_le (by norm_num) (show 2 ≤ 483 by norm_num)).trans (by linarith only [q0]))
    (q1.trans (one_le_pow₀ (by norm_num)))
  have t4 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 80 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 110 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have hQs : val x / val s * val s = val x := by field_simp
  set Q := val x / val s
  have eq2 : |val (x / s) - Q| ≤ Q * (1 / 2 ^ 53 + 1 / 2 ^ 80) := eq.trans (mul_le_mul_of_nonneg_left (by linarith only [t4]) (by linarith only [q0]))
  set q := x / s
  have eq' := abs_le.1 eq2
  have qpos : 0 < val q := by linarith only [eq'.1, q0, q1]
  -- `q·s` against `x`
  have E := abs_le.1 er2
  -- `q·e`
  have hqe : |val q * val e| ≤ val x * (1 / 2 ^ 53 * (1 + 1 / 2 ^ 38)) := by
    rw [abs_mul, abs_of_pos qpos]
    refine (mul_le_mul_of_nonneg_left he qpos.le).trans ?_
    linarith only [E.1, E.2, x0]
  have hxe : (1 : ℝ) / 2 ^ 200 ≤ val x / 2 ^ 110 := by linarith only [t2, hx]
  obtain ⟨fm, vm⟩ := mul_ok fq fe (hqe.trans (by linarith only [hx1, show (2 : ℝ) ^ 70 * (1 / 2 ^ 53 * (1 + 1 / 2 ^ 38)) ≤ 2 ^ 64 by norm_num]))
  have rm := rn_err (val q * val e)
  rw [← vm] at rm
  have h1 : |val (quoR f q x s) - val (q * e)| ≤ val x * (9 / 4 / 2 ^ 53) := by
    have a1 := abs_le.1 er; have a2 := abs_le.1 rm; have a3 := abs_le.1 hqe
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, E.1, E.2, hqe, x0, hxe]
  obtain ⟨fb, vb⟩ := sub_ok fr fm (h1.trans (by linarith only [hx1, show (2 : ℝ) ^ 70 * (9 / 4 / 2 ^ 53) ≤ 2 ^ 64 by norm_num]))
  have rb := rn_err (val (quoR f q x s) - val (q * e))
  rw [← vb] at rb
  -- the exact rest
  set N := val x - val q * val s - val q * val e with hN
  have nN : |val (quoR f q x s - q * e) - N| ≤ val x * (1 / 2 ^ 100) := by
    have a1 := abs_le.1 er; have a2 := abs_le.1 rm; have a4 := abs_le.1 rb
    rw [hN, abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2, h1, hqe, x0, hxe]
  have N1 : |N| ≤ val x * (9 / 4 / 2 ^ 53) := by
    have a3 := abs_le.1 hqe
    rw [hN, abs_le]; constructor <;> linarith only [a3.1, a3.2, E.1, E.2, x0]
  have N2 : |N / val x| ≤ 9 / 4 / 2 ^ 53 := by
    rw [abs_div, abs_of_pos x0, div_le_iff₀ x0]; linarith only [N1]
  have d0 : |val (quoR f q x s - q * e) / val x - N / val x| ≤ 1 / 2 ^ 100 := by
    rw [← sub_div, abs_div, abs_of_pos x0, div_le_iff₀ x0]; linarith only [nN]
  have d1 := abs_le_of_sub d0
  obtain ⟨fd, vd⟩ := div_ok fb fx x0.ne' (d1.trans (by linarith only [N2, show (9 : ℝ) / 4 / 2 ^ 53 + 1 / 2 ^ 100 ≤ 2 ^ 64 by norm_num]))
  have rd := rn_err (val (quoR f q x s - q * e) / val x)
  rw [← vd] at rd
  have d2 : |val ((quoR f q x s - q * e) / x) - N / val x| ≤ 1 / 2 ^ 99 := by
    have := abs_sub_le (val ((quoR f q x s - q * e) / x)) (val (quoR f q x s - q * e) / val x) (N / val x)
    linarith only [this, rd, d0, d1, N2, t2]
  -- the exact quotient
  have N1' := abs_le.1 N1
  have P0 : 0 < val q * (val s + val e) := by
    have : val q * (val s + val e) = val x - N := by rw [hN]; ring
    rw [this]; linarith only [N1'.2, x0]
  have hP : val q * (val s + val e) = val x - N := by rw [hN]; ring
  have se0 : 0 < val s + val e := (pos_iff_pos_of_mul_pos P0).1 qpos
  have hw0 : |N / (val x - N) - N / val x| ≤ 1 / 2 ^ 101 := by
    rw [hP] at P0
    rw [show N / (val x - N) - N / val x = (N / val x) * (N / (val x - N)) by field_simp; ring, abs_mul]
    have : |N / (val x - N)| ≤ 5 / 2 / 2 ^ 53 := by
      rw [abs_div, abs_of_pos P0, div_le_iff₀ P0]; linarith only [N1, N1'.2, x0]
    exact (mul_le_mul N2 this (abs_nonneg _) (by positivity)).trans (by norm_num)
  refine ⟨fq, ?_, fd, ?_, N / (val x - N), ?_, ?_, ?_⟩
  · linarith only [eq2, mul_le_mul_of_nonneg_right q1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 80 by positivity)]
  · linarith only [abs_le_of_sub d2, N2]
  · linarith only [abs_le_of_sub hw0, N2]
  · have := abs_sub_le (val ((quoR f q x s - q * e) / x)) (N / val x) (N / (val x - N))
    rw [abs_sub_comm (N / val x)] at this
    linarith only [this, d2, hw0]
  · rw [← hP]
    have q3 := qpos.ne'
    have s3 := se0.ne'
    have : N = val x - val q * (val s + val e) := by rw [hP]; ring
    rw [this]; field_simp; ring

/-- **`b + (a - h)·log(a/(a + b))`** for `b ≥ 5/256·a`. -/
theorem tbig_ap (f : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {h x y s e : Binary64} (fh : Fin64 h)
    (hh : val h = 0 ∨ val h = 1 / 2) (fx : Fin64 x) (fy : Fin64 y) (fs : Fin64 s) (fe : Fin64 e) (hx : 15 ≤ val x)
    (hx1 : val x ≤ 2 ^ 70) (hyx : val y ≤ val x) (hy : val x / 52 ≤ val y) (hs : val s + val e = val x + val y)
    (he : |val e| ≤ val s / 2 ^ 53 * (1 + 1 / 2 ^ 40)) :
    Ap (tbig f T h x y s e) (val y + (val x - val h) * Real.log (val x / (val x + val y)))
      (val x * (55 / 2 / 2 ^ 73) + 1 / 2 ^ 180) (val x * 4) := by
  have x0 : 0 < val x := by linarith only [hx]
  have he' := abs_le.1 he
  have s1 : val x * (1 + 1 / 53) ≤ val s := by linarith only [hs, he'.2, hy, hyx, x0]
  have s2 : val s ≤ val x * (2 + 1 / 2 ^ 40) := by linarith only [hs, he'.1, hyx, x0]
  have s0 : 0 < val s := by linarith only [s1, x0]
  obtain ⟨fq, eq, fd, bd, w, hw, ew, qw⟩ := quo_corr f fx fs fe hx hx1 (by linarith only [s1, x0]) s2 he
  have Q1 : val x / val s ≤ 53 / 54 := by rw [div_le_iff₀ s0]; linarith only [s1]
  have Q0 : 499 / 1000 ≤ val x / val s := by rw [le_div_iff₀ s0]; linarith only [s2, x0]
  have eq' := abs_le.1 eq
  unfold tbig
  generalize (quoR f (x / s) x s - x / s * e) / x = d at *
  generalize x / s = q at *
  have q0 : 498 / 1000 ≤ val q := by linarith only [eq'.1, Q0]
  have q1 : val q < 1 := by linarith only [eq'.2, Q1]
  have lq : |Real.log (val q)| ≤ 11 / 10 := by
    have a1 := Real.one_sub_inv_le_log_of_pos (show 0 < val q by linarith only [q0])
    have a2 := Real.log_nonpos (by linarith only [q0]) q1.le
    have a3 : (val q)⁻¹ ≤ 21 / 10 := by rw [inv_le_comm₀ (by linarith only [q0]) (by norm_num)]; norm_num; linarith only [q0]
    rw [abs_le]; constructor <;> linarith only [a1, a2, a3]
  obtain ⟨a, l⟩ := lnC_ap f hT fq fd (le_trans (one_div_pow_le_one_div_pow_of_le (by norm_num) (show 2 ≤ 1000 by norm_num)) (by linarith only [q0]))
    q1.ne (M := 2) hw ew (by linarith only [lq]) le_rfl (by norm_num) (bd.trans (by norm_num))
  rw [← qw, hs] at a
  have k := kMul_ap f a fx fh hh hx hx1 (le_trans (by norm_num) l) (by norm_num)
  have y0 : 0 < val y := by linarith only [hy, x0]
  have r := addD_ap k fy (N := val x) (by rw [abs_of_pos y0]; exact hyx)
    (by linarith only [hx, show (1 : ℝ) / 2 ^ 120 ≤ 1 by norm_num])
    (by linarith only [hx1, x0, show (2 : ℝ) ^ 70 * 4 ≤ 2 ^ 80 by norm_num])
  rw [add_comm (val y)]
  refine r.mono ?_ ?_
  · linarith only [x0, show (1 : ℝ) / 2 ^ 189 ≤ 1 / 2 ^ 180 by norm_num]
  · linarith only [x0]

/-! ## Stirling's corrections -/

/-- `mu(1/a) - mu(1/(a + b))`, and `mu(1/b)` more for `b ≥ 16`. -/
def corr (f : Bool) (o : Bool) (x y s : Binary64) : Binary64 :=
  (muF f (d64 w1P / x) - muF f (d64 w1P / s)) + (if o then muF f (d64 w1P / y) else d64 0)

private theorem inv_mu (f : Bool) {x : Binary64} (fx : Fin64 x) (hx : 16 ≤ val x) :
    Fin64 (muF f (d64 w1P / x)) ∧ |val (muF f (d64 w1P / x)) - mu (1 / val x)| ≤ 13 / 2 ^ 62 ∧
      0 ≤ mu (1 / val x) ∧ mu (1 / val x) ≤ 1 / val x / 11 ∧ 0 < 1 / val x ∧ 1 / val x ≤ 1 / 16 := by
  have f1 : Fin64 (d64 w1P) ∧ val (d64 w1P) = 1 := by
    have := of_decodes (w := w1P) (q := 1) (by decide +kernel); push_cast at this; exact this
  have x0 : 0 < val x := by linarith only [hx]
  have q0 : 0 < 1 / val x := by positivity
  have q1 : 1 / val x ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hx
  obtain ⟨g, v⟩ := div_ok f1.1 fx x0.ne' (by rw [f1.2, abs_of_pos q0]; exact q1.trans (by norm_num))
  have e := rn_err (val (d64 w1P) / val x)
  rw [← v, f1.2, abs_of_pos q0] at e
  obtain ⟨g2, e2⟩ := muF_spec f g q0.le q1 e
  have m := mu_le q0.le q1
  exact ⟨g2, e2, m.1, m.2, q0, q1⟩

private theorem z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this

theorem corr_ok (f o : Bool) {x y s : Binary64} {S : ℝ} (fx : Fin64 x) (fy : Fin64 y) (fs : Fin64 s) (hx : 16 ≤ val x)
    (hs : val x ≤ val s) (hS : val x ≤ S) (hSs : |S - val s| ≤ S / 2 ^ 52) (hy : o = true → 16 ≤ val y) :
    Fin64 (corr f o x y s) ∧
      |val (corr f o x y s) - (mu (1 / val x) - mu (1 / S) + if o then mu (1 / val y) else 0)| ≤
        (if o then 43 else 27) / 2 ^ 62 + 1 / val x / 2 ^ 54 ∧ |val (corr f o x y s)| ≤ 1 / 60 := by
  obtain ⟨g1, e1, a0, a1, a2, a3⟩ := inv_mu f fx hx
  obtain ⟨g2, e2, b0, b1, b2, b3⟩ := inv_mu f fs (hx.trans hs)
  have x0 : 0 < val x := by linarith only [hx]
  have s0 : 0 < val s := by linarith only [x0, hs]
  have S0 : 0 < S := by linarith only [x0, hS]
  have c2 : 1 / val s ≤ 1 / val x := one_div_le_one_div_of_le x0 hs
  have c4 : 0 < 1 / S := by positivity
  have c3 : 1 / S ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (hx.trans hS)
  have m := mu_move b2.le b3 c4.le c3
  have m2 : |1 / val s - 1 / S| ≤ 1 / val x / 2 ^ 52 := by
    rw [show 1 / val s - 1 / S = (S - val s) / S * (1 / val s) by field_simp, abs_mul, abs_of_pos b2]
    have : |(S - val s) / S| ≤ 1 / 2 ^ 52 := by
      rw [abs_div, abs_of_pos S0, div_le_iff₀ S0]; linarith only [hSs]
    refine (mul_le_mul this c2 b2.le (by positivity)).trans (le_of_eq (by ring))
  have b4 : 0 < mu (1 / S) + 1 / val x / 2 ^ 40 := by
    have := (mu_le c4.le c3).1; linarith only [this, a2]
  have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 80 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have E1 := abs_le.1 e1; have E2 := abs_le.1 e2
  have D : |val (muF f (d64 w1P / x)) - val (muF f (d64 w1P / s))| ≤ 1 / val x / 11 + 26 / 2 ^ 62 := by
    rw [abs_le]; constructor <;> linarith only [E1.1, E1.2, E2.1, E2.2, a0, a1, b0, b1, c2]
  obtain ⟨g3, v3⟩ := sub_ok g1 g2 (D.trans (le_trans (by linarith only [a3]) (show (1 : ℝ) ≤ 2 ^ 64 by norm_num)))
  have r3 := rn_err (val (muF f (d64 w1P / x)) - val (muF f (d64 w1P / s)))
  rw [← v3] at r3
  have D2 := abs_le_of_sub r3
  unfold corr
  cases o
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨g4, v4⟩ := add_ok g3 z0.1 (by rw [z0.2, add_zero]; exact D2.trans (le_trans (by linarith only [D, t, a3]) (show (1 : ℝ) ≤ 2 ^ 64 by norm_num)))
    rw [z0.2, add_zero, roundAt_of_onGrid (onGrid_val g3)] at v4
    refine ⟨g4, ?_, by rw [v4]; linarith only [D2, D, t, a3]⟩
    rw [v4, add_zero, show val (muF f (d64 w1P / x) - muF f (d64 w1P / s)) - (mu (1 / val x) - mu (1 / S)) =
      (val (muF f (d64 w1P / x) - muF f (d64 w1P / s)) - (val (muF f (d64 w1P / x)) - val (muF f (d64 w1P / s)))) +
      (val (muF f (d64 w1P / x)) - mu (1 / val x)) - (val (muF f (d64 w1P / s)) - mu (1 / val s)) + -(mu (1 / val s) - mu (1 / S)) by ring]
    have R3 := abs_le.1 r3; have M := abs_le.1 (m.trans (div_le_div_of_nonneg_right m2 (by norm_num)))
    rw [abs_le]
    constructor <;> linarith only [R3.1, R3.2, M.1, M.2, E1.1, E1.2, E2.1, E2.2, D, t, a3, a2]
  · simp only [ite_true]
    obtain ⟨g5, e5, d0, d1, d2, d3⟩ := inv_mu f fy (hy rfl)
    have E5 := abs_le.1 e5
    have D5 : |val (muF f (d64 w1P / y))| ≤ 1 / 170 := by rw [abs_le]; constructor <;> linarith only [E5.1, E5.2, d0, d1, d3]
    have D6 := abs_add_le (val (muF f (d64 w1P / x) - muF f (d64 w1P / s))) (val (muF f (d64 w1P / y)))
    obtain ⟨g4, v4⟩ := add_ok g3 g5 (D6.trans (le_trans (by linarith only [D, D2, D5, t, a3]) (show (1 : ℝ) ≤ 2 ^ 64 by norm_num)))
    have r4 := rn_err (val (muF f (d64 w1P / x) - muF f (d64 w1P / s)) + val (muF f (d64 w1P / y)))
    rw [← v4] at r4
    refine ⟨g4, ?_, by linarith only [abs_le_of_sub r4, D6, D5, D2, D, t, a3]⟩
    have R3 := abs_le.1 r3; have M := abs_le.1 (m.trans (div_le_div_of_nonneg_right m2 (by norm_num))); have R4 := abs_le.1 r4
    rw [abs_le]
    constructor <;> linarith only [R3.1, R3.2, M.1, M.2, R4.1, R4.2, E1.1, E1.2, E2.1, E2.2, E5.1, E5.2, D, D2, D5, D6, t, a3, a2]

end Mathri.Special.Beta.F64
