/-
The rounding errors of `geoK` (`Mathri.Special.BesselN.F64.ExpFn`): `r = √(n² - x²)` and `X = (n + r)/x` as pairs, within `2^-96` and `2^-93` of them,
and `u = 1/r`, `w = (r/n)²` and `g = n²u³` as doubles.
-/
module

public import Mathri.Special.BesselN.F64.ExpRel
public import Mathri.Special.BesselN.F64.RootErr
public import Mathri.Special.BesselN.Exp
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-! ## The values -/

/-- `r`. -/
def xrV (b : Bool) (n x : Binary64) : Binary64 × Binary64 := rootdD b (nrmD (pmul b (t2s n (-x)) (t2s n x)))
/-- `u`, `w` and `g`. -/
def xuV (rh : Binary64) : Binary64 := word 0x3ff0000000000000 / rh
def xwV (n rh : Binary64) : Binary64 := rh / n * (rh / n)
def xgV (n u : Binary64) : Binary64 := n * u * (n * u) * u
/-- `(n + r)/x`. -/
def xxV (b : Bool) (n x : Binary64) (r : Binary64 × Binary64) : Binary64 × Binary64 :=
  let t := t2s n r.1
  let q := t.1 / x
  let p := prdD b q x
  fastD q ((t.1 - p.1 - p.2 + (t.2 + r.2)) / x)

variable {n x : Binary64}

private theorem word_one : Fin64 (word 0x3ff0000000000000) ∧ val (word 0x3ff0000000000000) = 1 := by
  have k := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨k.1, by have := k.2; push_cast at this; exact this⟩

/-- `n² - x²`. -/
private theorem sq_ok (b : Bool) (fn : Fin64 n) (fx : Fin64 x) (x0 : 0 < val x) (n0 : val n ≤ 2 ^ 31) (n1 : 1 ≤ val n) {r : ℝ} (r0 : 1 ≤ r) (hr : r ^ 2 = val n ^ 2 - val x ^ 2) :
    Pb (nrmD (pmul b (t2s n (-x)) (t2s n x))) (r ^ 2) (r ^ 2 * (1 + 1 / 2 ^ 51)) (r ^ 2 / 2 ^ 52) (r ^ 2 / 2 ^ 99) := by
  have fx' := neg_fin fx
  have vx := val_neg fx
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 991 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 200 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3, T4⟩ := T
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ 900 := by norm_num
  have r2 : 1 ≤ r ^ 2 := one_le_pow₀ r0
  have xn : val x < val n := lt_of_pow_lt_pow_left₀ 2 (by linarith only [n1]) (by linarith only [hr, r2])
  have a0 : 0 < val n + val x := by linarith only [n1, x0]
  have d0 : 0 < val n - val x := by linarith only [xn]
  have e : (val n - val x) * (val n + val x) = r ^ 2 := by rw [hr]; ring
  have a1 : val n + val x ≤ 2 ^ 32 := by linarith only [xn, n0]
  have d1 : 1 / 2 ^ 32 ≤ val n - val x := by
    refine le_of_mul_le_mul_right ?_ a0
    rw [e, one_div, inv_mul_le_iff₀ (by positivity)]; linarith only [r2, a1]
  have n9 : |val n| ≤ 2 ^ 900 := by rw [abs_of_pos (by linarith only [n1])]; linarith only [n0, big]
  have x9 : |val x| ≤ 2 ^ 900 := by rw [abs_of_pos x0]; linarith only [n0, big, xn]
  have hd := two_err fn fx' n9 (by rw [vx, abs_neg]; exact x9) (S := val n - val x) (by rw [vx, ← sub_eq_add_neg, abs_of_pos d0])
  have ha := two_err fn fx n9 x9 (S := val n + val x) (by rw [abs_of_pos a0])
  rw [vx, ← sub_eq_add_neg] at hd
  have hd := hd.mono (H' := (val n - val x) * (1 + 1 / 2 ^ 52)) (L' := (val n - val x) * (1 / 2 ^ 53 + 1 / 2 ^ 100)) (e' := 0) (by linarith only [d1, T1])
    (by linarith only [d1, T1]) le_rfl
  have ha := ha.mono (H' := (val n + val x) * (1 + 1 / 2 ^ 52)) (L' := (val n + val x) * (1 / 2 ^ 53 + 1 / 2 ^ 100)) (e' := 0) (by linarith only [a0, x0, n1, T1])
    (by linarith only [a0, x0, n1, T1]) le_rfl
  have m := hd.mdd b ha (by linarith only [d0, a1, x0]) (by linarith only [d0, a1, x0]) (by linarith only [a1]) (by linarith only [a1])
  rw [e] at m
  have cc : ∀ u v : ℝ, (val n - val x) * u * ((val n + val x) * v) = r ^ 2 * (u * v) := fun u v => by rw [← e]; ring
  rw [cc, cc, cc, cc] at m
  have rr : r ^ 2 ≤ 2 ^ 64 := by rw [hr]; have := pow_le_pow_left₀ (by linarith only [n1]) n0 2; norm_num at this ⊢; linarith only [this, sq_nonneg (val x)]
  have m := m.mono (H' := r ^ 2 * (1 + 1 / 2 ^ 50)) (L' := r ^ 2 * (4 / 2 ^ 53)) (e' := r ^ 2 / 2 ^ 101) (by linarith only [r2, T1]) (by linarith only [r2, T4])
    (by rw [zero_mul, mul_zero, zero_add, zero_add]; linarith only [r2, T4])
  refine (m.nrm (S := r ^ 2 * (1 + 1 / 2 ^ 100)) (by linarith only [rr, big]) (by linarith only [rr, big]) ?_).mono ?_ ?_ ?_
  · rw [abs_of_pos (by linarith only [r2])]; linarith only [r2]
  · linarith only [r2, T1]
  · linarith only [r2, T3]
  · linarith only [r2, T2]

/-- **`r`.** -/
theorem xr_ok (b : Bool) (fn : Fin64 n) (fx : Fin64 x) (x0 : 0 < val x) (n0 : val n ≤ 2 ^ 31) (n1 : 1 ≤ val n) {r : ℝ} (r0 : 1 ≤ r) (hr : r ^ 2 = val n ^ 2 - val x ^ 2) :
    Pb (xrV b n x) r (r * (1 + 1 / 2 ^ 47)) (r * (1 / 2 ^ 53 + 1 / 2 ^ 90)) (r / 2 ^ 96) := by
  have h := sq_ok b fn fx x0 n0 n1 r0 hr
  have r2 : 1 ≤ r ^ 2 := one_le_pow₀ r0
  have T : (1 : ℝ) / 2 ^ 200 * 2 ≤ 1 / 2 ^ 190 := by norm_num
  have hh := h.head (A := r ^ 2) (abs_of_nonneg (by positivity)).le
  have vv : |val (nrmD (pmul b (t2s n (-x)) (t2s n x))).1 - r ^ 2| ≤ r ^ 2 / 2 ^ 51 := by
    have a := abs_sub (val (nrmD (pmul b (t2s n (-x)) (t2s n x))).1 + val (nrmD (pmul b (t2s n (-x)) (t2s n x))).2 - r ^ 2) (val (nrmD (pmul b (t2s n (-x)) (t2s n x))).2)
    rw [show ∀ u v w : ℝ, u + v - w - v = u - w from fun u v w => by ring] at a
    linarith only [a, h.e, h.l, r2]
  have v := abs_le.1 vv
  set s := nrmD (pmul b (t2s n (-x)) (t2s n x))
  have rn : r ≤ 2 ^ 31 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
    rw [hr]; have := pow_le_pow_left₀ (by linarith only [n1]) n0 2; linarith only [this, sq_nonneg (val x)]
  have l1 : r * (1 - 1 / 2 ^ 50) ≤ √(val s.1) := Real.le_sqrt_of_sq_le (by rw [mul_pow]; linarith only [v.1, r2, mul_le_mul_of_nonneg_left (by norm_num : (1 - 1 / 2 ^ 50 : ℝ) ^ 2 ≤ 1 - 1 / 2 ^ 51) (by linarith only [r2] : (0 : ℝ) ≤ r ^ 2)])
  have l2 : √(val s.1) ≤ r * (1 + 1 / 2 ^ 50) := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow]; linarith only [v.2, r2, mul_le_mul_of_nonneg_left (by norm_num : (1 + 1 / 2 ^ 51 : ℝ) ≤ (1 + 1 / 2 ^ 50) ^ 2) (by linarith only [r2] : (0 : ℝ) ≤ r ^ 2)]⟩
  have k := (h.mono (L' := r / 2 ^ 51 * (r * (1 - 1 / 2 ^ 50))) (e' := r / 2 ^ 98 * (r * (1 - 1 / 2 ^ 50))) le_rfl (by linarith only [r2]) (by linarith only [r2])).rootd b
    (th := 1 / 2 ^ 50) (by linarith only [v.1, r2]) l1 l2 (by linarith only [r0]) (by linarith only [rn, (by norm_num : (2 : ℝ) ^ 40 ≤ 2 ^ 499)])
    (by linarith only [r0]) (by norm_num) (by linarith only [r2])
  rw [Real.sqrt_sq (by linarith only [r0])] at k
  exact k.mono (by linarith only [r0, T]) (by linarith only [r0, T]) (by linarith only [r0, T])

/-- The head of `r`. -/
theorem xr_hd {R : Binary64 × Binary64} {r : ℝ} (h : Pb R r (r * (1 + 1 / 2 ^ 47)) (r * (1 / 2 ^ 53 + 1 / 2 ^ 90)) (r / 2 ^ 96)) (r0 : 1 ≤ r) : Rl R.1 r (1 + 1 / 2 ^ 30) := by
  refine ⟨h.fh, by linarith only [r0], ?_⟩
  have a := abs_sub (val R.1 + val R.2 - r) (val R.2)
  rw [show val R.1 + val R.2 - r - val R.2 = val R.1 - r by ring] at a
  linarith only [a, h.e, h.l, r0]

theorem xu_ok {rh : Binary64} {r : ℝ} (h : Rl rh r (1 + 1 / 2 ^ 30)) (r0 : 1 ≤ r) (r1 : r ≤ 2 ^ 31) : Rl (xuV rh) (1 / r) (201 / 100) := by
  obtain ⟨f1, v1⟩ := word_one
  have o : Rl (word 0x3ff0000000000000) 1 0 := by have := Rl.exact f1 (by rw [v1]; norm_num); rwa [v1] at this
  have p : 0 < r := by linarith only [r0]
  refine o.div h (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · rw [le_div_iff₀ p]
    refine le_trans (mul_le_mul_of_nonneg_left r1 (by positivity)) (by norm_num)
  · rw [div_le_iff₀ p]
    have : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
    nlinarith only [this, r0]

theorem xw_ok {rh : Binary64} {r : ℝ} (fn : Fin64 n) (n1 : 1 ≤ val n) (n0 : val n ≤ 2 ^ 31) (h : Rl rh r (1 + 1 / 2 ^ 30)) (r0 : 1 ≤ r) (r1 : r ≤ 2 ^ 31) :
    Rl (xwV n rh) (r ^ 2 / val n ^ 2) (502 / 100) := by
  have N : 0 < val n := by linarith only [n1]
  have R : 0 < r := by linarith only [r0]
  have l : 1 / 2 ^ 31 ≤ r / val n := by rw [le_div_iff₀ N]; linarith only [n0, r0]
  have u : r / val n ≤ 2 ^ 31 := by rw [div_le_iff₀ N]; nlinarith only [r1, n1]
  have q : Rl (rh / n) (r / val n) (2005 / 1000) := h.div (Rl.exact fn N) (by norm_num) (by norm_num) (le_trans (by norm_num) l) (u.trans (by norm_num)) (by norm_num)
  have k := q.mul q (γ := 502 / 100) (by norm_num) (by norm_num) (le_trans (by norm_num) (mul_le_mul l l (by positivity) (by positivity)))
    ((mul_le_mul u u (by positivity) (by positivity)).trans (by norm_num)) (by norm_num)
  rwa [show r / val n * (r / val n) = r ^ 2 / val n ^ 2 by ring] at k

theorem xg_ok {u : Binary64} {r : ℝ} (fn : Fin64 n) (n1 : 1 ≤ val n) (n0 : val n ≤ 2 ^ 31) (h : Rl u (1 / r) (201 / 100)) (r0 : 1 ≤ r) (r1 : r ≤ 2 ^ 31) :
    Rl (xgV n u) (val n ^ 2 / r ^ 3) (1005 / 100) := by
  have N : 0 < val n := by linarith only [n1]
  have R : 0 < r := by linarith only [r0]
  have i0 : 1 / 2 ^ 31 ≤ 1 / r := one_div_le_one_div_of_le R r1
  have i1 : 1 / r ≤ 1 := by rw [div_le_iff₀ R]; linarith only [r0]
  have ip : 0 < 1 / r := by positivity
  have v0 : 1 / 2 ^ 31 ≤ val n * (1 / r) := by nlinarith only [n1, i0, ip]
  have v1 : val n * (1 / r) ≤ 2 ^ 31 := by nlinarith only [n0, i1, N]
  have v : Rl (n * u) (val n * (1 / r)) (3015 / 1000) := (Rl.exact fn N).mul h (by norm_num) (by norm_num) (le_trans (by norm_num) v0) (v1.trans (by norm_num)) (by norm_num)
  have s0 := mul_le_mul v0 v0 (by positivity) (by positivity)
  have s1 := mul_le_mul v1 v1 (by positivity) (by positivity)
  have s : Rl (n * u * (n * u)) (val n * (1 / r) * (val n * (1 / r))) (7035 / 1000) := v.mul v (by norm_num) (by norm_num) (le_trans (by norm_num) s0) (s1.trans (by norm_num)) (by norm_num)
  have k := s.mul h (γ := 1005 / 100) (by norm_num) (by norm_num) (le_trans (by norm_num) (mul_le_mul s0 i0 (by positivity) (by positivity)))
    ((mul_le_mul s1 i1 ip.le (by positivity)).trans (by norm_num)) (by norm_num)
  rwa [show val n * (1 / r) * (val n * (1 / r)) * (1 / r) = val n ^ 2 / r ^ 3 by field_simp] at k

private theorem ng {a M : ℝ} (h : |a| ≤ M) : |-a| ≤ M := by rwa [abs_neg]

/-- The rest of the division, in units of `M = n + r`. -/
private theorem rest_real {t1 t2 rl l qx p1 p2 d1 d2 d3 M ε τ : ℝ} (hM : 0 < M) (hε : ε = 1 / 2 ^ 53) (τM : τ ≤ M / 2 ^ 200)
    (h0 : |t1 + t2 + rl - M| ≤ M / 2 ^ 96) (h1 : |t2| ≤ 101 / 100 * ε * M) (h2 : |rl| ≤ 101 / 100 * ε * M) (h3 : |l - (t2 + rl)| ≤ ε * |t2 + rl| + τ)
    (h4 : |qx - t1| ≤ 101 / 100 * ε * M) (h5 : |p1 + p2 - qx| ≤ τ) (h6 : |p2| ≤ 102 / 100 * ε * M)
    (h7 : |d1 - (t1 - p1)| ≤ ε * |t1 - p1| + τ) (h8 : |d2 - (d1 - p2)| ≤ ε * |d1 - p2| + τ) (h9 : |d3 - (d2 + l)| ≤ ε * |d2 + l| + τ) :
    |d3| ≤ 6 * ε * M ∧ |qx + d3 - M| ≤ M / 2 ^ 95 := by
  have e0 : 0 < ε * M := mul_pos (by rw [hε]; positivity) hM
  have τ1 : τ ≤ ε * M / 2 ^ 100 := by rw [hε]; linarith only [τM, hM]
  have eM : ε * (ε * M) = M / 2 ^ 106 := by rw [hε]; ring
  have eN : ε * M = M / 2 ^ 53 := by rw [hε]; ring
  have a1 := tri2 h1 h2
  have a2 : |t1 - p1| ≤ 204 / 100 * (ε * M) := by
    have := tri3 (ng h4) (ng h5) h6
    rw [show -(qx - t1) + -(p1 + p2 - qx) + p2 = t1 - p1 by ring] at this
    linarith only [this, τ1, e0]
  have ee : 0 < ε := by rw [hε]; positivity
  have b1 := mul_le_mul_of_nonneg_left a1 ee.le
  have b2 := mul_le_mul_of_nonneg_left a2 ee.le
  have a3 : |d1 - p2| ≤ 308 / 100 * (ε * M) := by
    have := tri3 h7 a2 (ng h6)
    rw [show d1 - (t1 - p1) + (t1 - p1) + -p2 = d1 - p2 by ring] at this
    linarith only [this, b2, eM, hM, τ1, e0, eN]
  have b3 := mul_le_mul_of_nonneg_left a3 ee.le
  have a4 : |d2 + l| ≤ 52 / 10 * (ε * M) := by
    have := tri3 (tri2 h8 a3) h3 a1
    rw [show d2 - (d1 - p2) + (d1 - p2) + (l - (t2 + rl)) + (t2 + rl) = d2 + l by ring] at this
    linarith only [this, b1, b3, eM, hM, τ1, e0, eN]
  have b4 := mul_le_mul_of_nonneg_left a4 ee.le
  constructor
  · have := tri2 h9 a4
    rw [sub_add_cancel] at this
    linarith only [this, b4, eM, hM, τ1, e0, eN]
  · have := tri3 (tri3 h9 h8 h7) h3 (tri2 (ng h5) h0)
    rw [show d3 - (d2 + l) + (d2 - (d1 - p2)) + (d1 - (t1 - p1)) + (l - (t2 + rl)) + (-(p1 + p2 - qx) + (t1 + t2 + rl - M)) = qx + d3 - M by ring] at this
    linarith only [this, b1, b2, b3, b4, eM, hM, τM]

/-- **`(n + r)/x`.** -/
theorem xx_ok (b : Bool) (fn : Fin64 n) (fx : Fin64 x) (x0 : 1 / 2 ^ 75 ≤ val x) (n0 : val n ≤ 2 ^ 31) (xn : val x ≤ val n) (n1 : 1 ≤ val n) {R : Binary64 × Binary64} {r : ℝ} (r0 : 1 ≤ r) (rn : r ≤ val n)
    (h : Pb R r (r * (1 + 1 / 2 ^ 47)) (r * (1 / 2 ^ 53 + 1 / 2 ^ 90)) (r / 2 ^ 96)) :
    Pb (xxV b n x R) ((val n + r) / val x) ((val n + r) / val x * (1 + 1 / 2 ^ 51)) ((val n + r) / val x * (1 / 2 ^ 53 + 1 / 2 ^ 90)) ((val n + r) / val x / 2 ^ 93) := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have N : 0 < val n := by linarith only [n1]
  obtain ⟨M, hM⟩ : ∃ M, M = val n + r := ⟨_, rfl⟩
  have M0 : 2 ≤ M := by linarith only [hM, n1, r0]
  have M1 : M ≤ 2 ^ 32 := by linarith only [hM, n0, rn]
  rw [← hM]
  have T : (1 : ℝ) / 2 ^ 1000 * 2 ≤ 1 / 2 ^ 299 ∧ (1 : ℝ) / 2 ^ 300 * 2 = 1 / 2 ^ 299 ∧ (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 250 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 250 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3, T4⟩ := T
  have big : (2 : ℝ) ^ 200 ≤ 2 ^ 900 ∧ (2 : ℝ) ^ 900 ≤ 2 ^ 1000 := by constructor <;> norm_num
  have rh := (xr_hd h r0).bd (by norm_num)
  have rp : 0 < val R.1 := lt_of_lt_of_le (mul_pos (by norm_num) (by linarith only [r0])) rh.1
  have t := two_err fn h.fh (S := M * (1 + 1 / 2 ^ 43)) (by rw [abs_of_pos N]; linarith only [n0, big.1]) (by rw [abs_of_pos rp]; linarith only [rh.2, n0, rn, big.1])
    (by rw [abs_of_pos (by linarith only [N, rp])]; linarith only [rh.2, hM, N])
  unfold xxV
  dsimp only
  have te := t.e
  have tl := t.l
  have ts : |val (t2s n R.1).1 + val (t2s n R.1).2 + val R.2 - M| ≤ M / 2 ^ 96 := by
    have := tri2 te h.e
    rw [show val (t2s n R.1).1 + val (t2s n R.1).2 - (val n + val R.1) + (val R.1 + val R.2 - r) = val (t2s n R.1).1 + val (t2s n R.1).2 + val R.2 - M by rw [hM]; ring] at this
    linarith only [this, hM, N]
  have f1 := t.fh
  have f2 := t.fl
  set t1 := (t2s n R.1).1
  set t2 := (t2s n R.1).2
  have h1 : |val t2| ≤ 101 / 100 * (1 / 2 ^ 53) * M := by linarith only [tl, M0, T1, T3, (by norm_num : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 100)]
  have h2 : |val R.2| ≤ 101 / 100 * (1 / 2 ^ 53) * M := by linarith only [h.l, hM, N, r0]
  have t1b : |val t1 - M| ≤ 3 / 2 ^ 53 * M := by
    have := tri3 ts (ng h1) (ng h2)
    rw [show val t1 + val t2 + val R.2 - M + -val t2 + -val R.2 = val t1 - M by ring] at this
    linarith only [this, M0]
  have t1c := abs_le.1 t1b
  have t1p : 0 < val t1 := by linarith only [t1c.1, M0]
  -- the quotient
  have a0 : 1 ≤ val t1 / val x := by rw [le_div_iff₀ xp]; linarith only [t1c.1, hM, xn, r0, M1, M0]
  have a1 : val t1 / val x ≤ 2 ^ 108 := by
    rw [div_le_iff₀ xp]
    linarith only [t1c.2, M1, mul_le_mul_of_nonneg_left x0 (by positivity : (0 : ℝ) ≤ 2 ^ 108)]
  have a0p : 0 < val t1 / val x := by linarith only [a0]
  have fq := div_fin f1 fx xp.ne' (by
    rw [abs_of_pos a0p]; refine a1.trans ?_; rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have eq := Mathri.F64.rerr (val t1 / val x)
  rw [← div_val fx fq, abs_of_pos a0p] at eq
  set q := t1 / x
  have ec := abs_le.1 eq
  have q0 : 1 / 2 ≤ val q := by linarith only [ec.1, a0, T1, T3, (by norm_num : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 100)]
  have q1 : val q ≤ 2 ^ 109 := by linarith only [ec.2, a1, a0, T1, T3, (by norm_num : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 100)]
  have x1 : val x ≤ 2 ^ 31 := xn.trans n0
  have h4 : |val q * val x - val t1| ≤ 101 / 100 * (1 / 2 ^ 53) * M := by
    have e : val q * val x - val t1 = (val q - val t1 / val x) * val x := by field_simp
    rw [e, abs_mul, abs_of_pos xp]
    refine (mul_le_mul_of_nonneg_right eq xp.le).trans ?_
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ xp.ne']
    linarith only [t1c.2, M0, mul_le_mul_of_nonneg_left x1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000), T1, T3, (by norm_num : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 100)]
  have qx1 := abs_le.1 h4
  have qxp : 0 < val q * val x := mul_pos (by linarith only [q0]) xp
  have p := prd_err' b fq fx (A := val q) (B := val x) (abs_of_pos (by linarith only [q0])).le (abs_of_pos xp).le
    (.inr ⟨by rw [abs_of_pos (by linarith only [q0])]; exact le_trans (by norm_num) q0, by rw [abs_of_pos xp]; exact le_trans (by norm_num) x0,
      by rw [abs_of_pos (by linarith only [q0])]; linarith only [q1, big.1], by rw [abs_of_pos xp]; linarith only [x1, big.1]⟩)
    (by rw [abs_of_pos qxp]; linarith only [qx1.2, t1c.2, M1, big.1, big.2])
  have pe := p.e
  have pl := p.l
  have p1f := p.fh
  have p2f := p.fl
  set P := prdD b q x
  have h6 : |val P.2| ≤ 102 / 100 * (1 / 2 ^ 53) * M := by linarith only [pl, qx1.2, t1c.2, M0, T3, (by norm_num : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 100)]
  have pc := abs_le.1 pe
  have p2c := abs_le.1 h6
  have p1b : |val t1 - val P.1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [pc.1, pc.2, p2c.1, p2c.2, qx1.1, qx1.2, M1, M0, T2, T3, (by norm_num : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 100)]
  have ofz : ∀ {z e : ℝ}, |z| ≤ e → e ≤ 2 ^ 200 → |z| ≤ 2 ^ 1000 := fun h h' => h.trans (h'.trans (big.1.trans big.2))
  obtain ⟨g1, -, e1⟩ := op_sub f1 p1f (ofz p1b (by norm_num))
  have τb : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 299 := by linarith only [T1, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]
  have τc : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have b1 : |val (t1 - P.1)| ≤ 3 := by have := tri2 e1 p1b; rw [sub_add_cancel] at this; linarith only [this, p1b, τc]
  have p2s : |val P.2| ≤ 1 := by linarith only [h6, M1]
  have m2 := tri2 b1 (ng p2s); rw [← sub_eq_add_neg] at m2
  obtain ⟨g2, -, e2⟩ := op_sub g1 p2f (ofz m2 (by norm_num))
  have b2 : |val (t1 - P.1 - P.2)| ≤ 6 := by have := tri2 e2 m2; rw [sub_add_cancel] at this; linarith only [this, m2, τc]
  have m3 := tri2 (h1.trans (by linarith only [M1] : _ ≤ (1 : ℝ))) (h2.trans (by linarith only [M1] : _ ≤ (1 : ℝ)))
  obtain ⟨g3, -, e3⟩ := op_add f2 h.fl (ofz m3 (by norm_num))
  have b3 : |val (t2 + R.2)| ≤ 4 := by have := tri2 e3 m3; rw [sub_add_cancel] at this; linarith only [this, m3, τc]
  have m4 := tri2 b2 b3
  obtain ⟨g4, -, e4⟩ := op_add g2 g3 (ofz m4 (by norm_num))
  obtain ⟨c1, c2⟩ := rest_real (M := M) (ε := 1 / 2 ^ 53) (τ := 1 / 2 ^ 299) (by linarith only [M0]) rfl (by linarith only [M0, T3, (by norm_num : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 200)]) ts h1 h2
    (e3.trans (add_le_add_right τb _)) h4 (pe.trans (by linarith only [T2, (by positivity : (0 : ℝ) < 1 / 2 ^ 300)])) h6 (e1.trans (add_le_add_right τb _)) (e2.trans (add_le_add_right τb _)) (e4.trans (add_le_add_right τb _))
  set D := t1 - P.1 - P.2 + (t2 + R.2)
  -- the second word
  obtain ⟨X, hX⟩ : ∃ X, X = M / val x := ⟨_, rfl⟩
  have eX : M = X * val x := by rw [hX]; field_simp
  rw [← hX]
  have X0 : 1 ≤ X := by rw [hX, le_div_iff₀ xp]; linarith only [hM, xn, r0]
  have X1 : X ≤ 2 ^ 107 := by rw [hX, div_le_iff₀ xp]; linarith only [M1, mul_le_mul_of_nonneg_left x0 (by positivity : (0 : ℝ) ≤ 2 ^ 107)]
  have k1 : |val D / val x| ≤ 6 / 2 ^ 53 * X := by rw [abs_div, abs_of_pos xp, div_le_iff₀ xp]; refine c1.trans (le_of_eq ?_); rw [eX]; ring
  have k2 : |val q + val D / val x - X| ≤ X / 2 ^ 95 := by
    rw [show val q + val D / val x - X = (val q * val x + val D - M) / val x by rw [eX]; field_simp, abs_div, abs_of_pos xp, div_le_iff₀ xp]
    refine c2.trans (le_of_eq ?_); rw [eX]; ring
  have fl := div_fin g4 fx xp.ne' ((ofz k1 (by linarith only [X1])).trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have el := Mathri.F64.rerr (val D / val x)
  rw [← div_val fx fl] at el
  have τX : (1 : ℝ) / 2 ^ 1000 ≤ X / 2 ^ 249 := by linarith only [T1, T3, X0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]
  have τX' : (1 : ℝ) / 2 ^ 990 ≤ X / 2 ^ 249 := by linarith only [T4, X0, (by positivity : (0 : ℝ) < 1 / 2 ^ 250)]
  have k3 : |val (D / x)| ≤ 7 / 2 ^ 53 * X := by have := tri2 el k1; rw [sub_add_cancel] at this; linarith only [this, k1, τX, X0]
  have k4 : |val q + val (D / x) - X| ≤ X / 2 ^ 94 := by
    have := tri2 k2 el
    rw [show val q + val D / val x - X + (val (D / x) - val D / val x) = val q + val (D / x) - X by ring] at this
    linarith only [this, k1, τX, X0]
  have k5 : |val q + val (D / x)| ≤ X * (1 + 1 / 2 ^ 94) := by
    have := tri2 k4 (abs_of_pos (by linarith only [X0] : 0 < X)).le; rw [sub_add_cancel] at this; linarith only [this]
  have F := (fast_err2 fq fl (by rw [abs_of_pos (by linarith only [q0])]; linarith only [q1, big.1]) k3 (by linarith only [X1, big.1]) k5).near k4
  exact F.mono (by linarith only [X0, τX]) (by linarith only [X0, τX']) (by linarith only [X0, τX'])

end Mathri.Special.BesselN.F64
