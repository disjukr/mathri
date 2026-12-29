/-
The test at the left end of the transition region (`tstE`), for `16 ≤ n < 2^32` and every binary32 `x > 0`: passed, `x < n` and
`(n² - x²)³ ≥ 16·n⁴`; failed, at most that (to a factor `1 + 2^-41`).
-/
module

public import Mathri.Special.BesselN.F32.TrnFn
public import Mathri.Special.BesselN.F32.OscTst
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselI.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {x : Binary64} {n : BitVec 32}

private theorem w0 : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- The two quantities the test compares. -/
private theorem num (h : Xs x) (n16 : 16 ≤ n.toNat) {s : Binary64} (hs : s = s2F x (nF n)) (h0 : val s < 0) :
    0 < (n.toNat : ℝ) ^ 2 - val x ^ 2 ∧
    (Fin64 (-s * s * s) ∧ Rl (val (-s * s * s)) (((n.toNat : ℝ) ^ 2 - val x ^ 2) ^ 3) (1115 / 100)) ∧
    Fin64 (f64w 0x4030000000000000 * (nF n * nF n * (nF n * nF n))) ∧
      Rl (val (f64w 0x4030000000000000 * (nF n * nF n * (nF n * nF n)))) (16 * (n.toNat : ℝ) ^ 4) (405 / 100) := by
  obtain ⟨fn, vn⟩ := nF_spec n
  obtain ⟨fs, es⟩ := s2F_err h n
  rw [← hs] at fs es
  have n1 : (16 : ℝ) ≤ n.toNat := by exact_mod_cast n16
  have n2 : (n.toNat : ℝ) ≤ 2 ^ 32 := by exact_mod_cast n.isLt.le
  have x0 := h.p
  set S := (n.toNat : ℝ) ^ 2 - val x ^ 2 with hS
  have eS : val x ^ 2 - (n.toNat : ℝ) ^ 2 = -S := by rw [hS]; ring
  rw [eS] at es
  have S0 : 0 < S := by
    by_contra hc
    rw [Rl, abs_of_nonneg (show 0 ≤ -S by linarith only [hc])] at es
    have := (abs_le.1 es).1
    norm_num at this; linarith only [this, h0, hc]
  have S1 : S ≤ 2 ^ 64 := by
    have a := pow_le_pow_left₀ (by linarith only [n1]) n2 2
    have := sq_nonneg (val x)
    norm_num at a ⊢; linarith only [a, this, hS]
  have S2 : 1 / 2 ^ 149 ≤ S := by
    have g := sum_grid h (-(n.toNat : ℤ))
    rw [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] at g
    have e : S = (n.toNat - val x) * (n.toNat + val x) := by rw [hS]; ring
    have lt : val x < n.toNat := by
      by_contra hc
      have := mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) (by linarith only [n1, x0] : 0 ≤ n.toNat + val x)
      linarith only [this, e, S0]
    have g' : 1 / 2 ^ 149 ≤ n.toNat - val x := by
      rcases g with g | g
      · linarith only [g, lt]
      · rwa [abs_of_neg (by linarith only [lt]), neg_sub] at g
    rw [e]
    exact g'.trans (le_mul_of_one_le_right (by linarith only [lt]) (by linarith only [n1, x0]))
  have es' : Rl (val s) (-S) (304 / 100) := es
  have en' : Rl (val (-s)) S (304 / 100) := by
    rw [val_neg fs, Rl, show -val s - S = -(val s - -S) by ring, abs_neg, ← abs_neg S]; exact es'
  have en : Rl (val (nF n)) (n.toNat : ℝ) 0 := by rw [vn]; exact Rl.refl _
  have mid : ∀ {V : ℝ} {k : ℕ}, 1 ≤ V → V ≤ 2 ^ k → k ≤ 1000 → Mid V := fun {V k} h1 h2 hk => .inr (by
    rw [abs_of_nonneg (by linarith only [h1])]
    exact ⟨le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) h1, h2.trans (pow_le_pow_right₀ (by norm_num) hk)⟩)
  have N2 : (1 : ℝ) ≤ n.toNat * n.toNat := by nlinarith only [n1]
  have N2' : (n.toNat : ℝ) * n.toNat ≤ 2 ^ 64 := (mul_le_mul n2 n2 (by linarith only [n1]) (by positivity)).trans (by norm_num)
  obtain ⟨f1, e1⟩ := rl_mul fn fn en en le_rfl (by norm_num) (by norm_num) (mid N2 N2' (by norm_num))
  have N4 : (1 : ℝ) ≤ n.toNat * n.toNat * (n.toNat * n.toNat) := one_le_mul_of_one_le_of_one_le N2 N2
  have N4' : (n.toNat : ℝ) * n.toNat * (n.toNat * n.toNat) ≤ 2 ^ 128 := (mul_le_mul N2' N2' (by linarith only [N2]) (by positivity)).trans (by norm_num)
  obtain ⟨f2, e2⟩ := rl_mul f1 f1 e1 e1 (by norm_num) (by norm_num) (by norm_num) (mid N4 N4' (by norm_num))
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x4030000000000000) (q := 16) (by decide +kernel)
  have ec : Rl (val (f64w 0x4030000000000000)) 16 0 := by rw [f64w, vc]; norm_num [Rl]
  obtain ⟨f3, e3⟩ := rl_mul fc f2 ec e2 le_rfl (by norm_num) (by norm_num) (mid (k := 132) (by linarith only [N4]) (by
    norm_num at N4' ⊢; linarith only [N4']) (by norm_num))
  have q2 : (1 : ℝ) / 2 ^ 298 ≤ S * S := by
    refine le_trans (le_of_eq ?_) (mul_le_mul S2 S2 (by positivity) S0.le)
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have q3 : (1 : ℝ) / 2 ^ 447 ≤ S * S * S := by
    refine le_trans (le_of_eq ?_) (mul_le_mul q2 S2 (by positivity) (by positivity))
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have r2 : S * S ≤ 2 ^ 128 := (mul_le_mul S1 S1 S0.le (by positivity)).trans (by norm_num)
  have r3 : S * S * S ≤ 2 ^ 192 := (mul_le_mul r2 S1 S0.le (by positivity)).trans (by norm_num)
  have dn : ∀ {j : ℕ}, j ≤ 990 → (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ j := fun hj =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hj)
  have up : ∀ {j : ℕ}, j ≤ 1000 → (2 : ℝ) ^ j ≤ 2 ^ 1000 := fun hj => pow_le_pow_right₀ (by norm_num) hj
  obtain ⟨g1, i1⟩ := rl_mul (neg_fin fs) fs en' es' (by norm_num) (by norm_num) (by norm_num) (.inr (by
    rw [mul_neg, abs_neg, abs_of_pos (by positivity)]; exact ⟨(dn (by norm_num)).trans q2, r2.trans (up (by norm_num))⟩))
  obtain ⟨g2, i2⟩ := rl_mul g1 fs i1 es' (by norm_num) (by norm_num) (by norm_num) (.inr (by
    rw [show S * -S * -S = S * S * S by ring, abs_of_pos (by positivity)]
    exact ⟨(dn (by norm_num)).trans q3, r3.trans (up (by norm_num))⟩))
  refine ⟨S0, ⟨g2, ?_⟩, f3, ?_⟩
  · rw [show S ^ 3 = S * -S * -S by ring]; exact i2.mono (by norm_num)
  · rw [show (16 : ℝ) * (n.toNat : ℝ) ^ 4 = 16 * (n.toNat * n.toNat * (n.toNat * n.toNat)) by ring]; exact e3.mono (by norm_num)

/-- **The test passed.** -/
theorem tstE_true (h : Xs x) (n16 : 16 ≤ n.toNat) (ht : tstE (s2F x (nF n)) (nF n * nF n) = true) :
    0 < (n.toNat : ℝ) ^ 2 - val x ^ 2 ∧ 16 * (n.toNat : ℝ) ^ 4 ≤ ((n.toNat : ℝ) ^ 2 - val x ^ 2) ^ 3 * (1 + 1 / 2 ^ 41) := by
  have fs := (s2F_err h n).1
  have n1 : (0 : ℝ) < n.toNat := by exact_mod_cast (by omega : 0 < n.toNat)
  rw [tstE] at ht
  split_ifs at ht with h1 h2
  rw [lt_iff fs w0.1, w0.2] at h1
  obtain ⟨S0, ⟨f3, e3⟩, f4, e4⟩ := num h n16 rfl h1
  rw [lt_iff f3 f4, not_lt] at h2
  have a := (e3.pos (by positivity) (by norm_num)).2
  have b := (e4.pos (by positivity) (by norm_num)).1
  have n4 : 0 < (n.toNat : ℝ) ^ 4 := by positivity
  have s3 : 0 < ((n.toNat : ℝ) ^ 2 - val x ^ 2) ^ 3 := by positivity
  exact ⟨S0, by norm_num at a b ⊢; linarith only [a, b, h2, n4, s3]⟩

/-- **The test failed.** -/
theorem tstE_false (h : Xs x) (n16 : 16 ≤ n.toNat) (ht : tstE (s2F x (nF n)) (nF n * nF n) = false) :
    ((n.toNat : ℝ) ^ 2 - val x ^ 2) ^ 3 ≤ 16 * (n.toNat : ℝ) ^ 4 * (1 + 1 / 2 ^ 41) := by
  obtain ⟨fs, es⟩ := s2F_err h n
  have n1 : (0 : ℝ) < n.toNat := by exact_mod_cast (by omega : 0 < n.toNat)
  have n4 : 0 < (n.toNat : ℝ) ^ 4 := by positivity
  rw [tstE] at ht
  split_ifs at ht with h1 h2
  · rw [lt_iff fs w0.1, w0.2] at h1
    obtain ⟨S0, ⟨f3, e3⟩, f4, e4⟩ := num h n16 rfl h1
    rw [lt_iff f3 f4] at h2
    have a := (e3.pos (by positivity) (by norm_num)).1
    have b := (e4.pos (by positivity) (by norm_num)).2
    norm_num at a b ⊢; linarith only [a, b, h2, n4]
  · rw [lt_iff fs w0.1, w0.2, not_lt] at h1
    have S0 : (n.toNat : ℝ) ^ 2 - val x ^ 2 ≤ 0 := by
      by_contra hc
      rw [Rl, abs_of_neg (show val x ^ 2 - (n.toNat : ℝ) ^ 2 < 0 by linarith only [hc])] at es
      have := (abs_le.1 es).2
      norm_num at this; linarith only [this, h1, hc]
    exact (Odd.pow_nonpos_iff (by decide) |>.2 S0).trans (by positivity)

end Mathri.Special.BesselN.F32
