/-
The test of the oscillating region, for every `n < 2^32` and every binary32 `x > 0`: the computed `s = x² - n²` has a relative error of at most
`3.04·2^-53` (`s2F_err`); the test passed gives `s ≥ 64` and `n²·u³ ≤ 0.101` (`tst_true`), failed the region of the rows for `n ≤ 15` and
`s³ ≤ 4.6656³·n⁴` for `n ≥ 16` (`tst_false`).
-/
module

public import Mathri.Special.BesselN.F32.OscFn
public import Mathri.Special.BesselN.F32.OscRel
public import Mathri.Special.BesselN.F32.RowsIn
import Mathri.Special.BesselN.F32.RowsLog
import Mathri.F64.Exact
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselI.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

theorem nF_spec (n : BitVec 32) : Fin64 (nF n) ∧ val (nF n) = n.toNat := by
  obtain ⟨f, v⟩ := cvt64_spec (n.setWidth 64)
  have hn := n.isLt
  have e : (n.setWidth 64).toInt = (n.toNat : ℤ) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_setWidth]; omega), BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  refine ⟨f, ?_⟩
  rw [nF, v, e, roundAt_of_onGrid (onGrid_int _ (by rw [abs_of_nonneg (by omega)]; omega)), Int.cast_natCast]

/-- What the program has of `x`. -/
structure Xs (x : Binary64) : Prop where
  f : Fin64 x
  g : F32.OnGrid (val x)
  p : 0 < val x
  l : val x ≤ 2 ^ 128

variable {x : Binary64} {n : BitVec 32}

/-- `x ± n` is 0 or not small. -/
theorem sum_grid (h : Xs x) (j : ℤ) : val x + j = 0 ∨ 1 / 2 ^ 149 ≤ |val x + j| := by
  obtain ⟨m, e, hv, -, he⟩ := h.g
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = i - 149 := ⟨(e + 149).toNat, by omega⟩
  have e1 : val x + j = ((m * 2 ^ i + j * 2 ^ 149 : ℤ) : ℝ) * (1 / 2 ^ 149) := by
    rw [hv, zpow_sub₀ (by norm_num), zpow_natCast]; push_cast
    rw [show (2 : ℝ) ^ (149 : ℤ) = 2 ^ 149 by norm_cast]; field_simp; ring
  rw [e1]
  generalize m * 2 ^ i + j * 2 ^ 149 = k
  rcases eq_or_ne k 0 with rfl | hk
  · left; simp
  · right
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 149)]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs hk)

theorem s2F_err (h : Xs x) (n : BitVec 32) :
    Fin64 (s2F x (nF n)) ∧ Rl (val (s2F x (nF n))) (val x ^ 2 - (n.toNat : ℝ) ^ 2) (304 / 100) := by
  obtain ⟨fn, vn⟩ := nF_spec n
  have x0 := h.p
  have x1 := h.l
  have n0 : (0 : ℝ) ≤ n.toNat := Nat.cast_nonneg _
  have n1 : (n.toNat : ℝ) ≤ 4294967296 := by exact_mod_cast n.isLt.le
  have g1 := sum_grid h (-(n.toNat : ℤ))
  have g2 := sum_grid h (n.toNat : ℤ)
  simp only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] at g1 g2
  have b1 : |val x - n.toNat| ≤ 2 ^ 129 := by
    rw [abs_le]; norm_num at x1 ⊢; constructor <;> linarith only [x0, x1, n0, n1]
  have b2 : |val x + n.toNat| ≤ 2 ^ 129 := by
    rw [abs_le]; norm_num at x1 ⊢; constructor <;> linarith only [x0, x1, n0, n1]
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 149 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have f1 : Fin64 (x - nF n) := sub_fin h.f fn (by rw [vn]; exact le_1023 b1 (by norm_num))
  have f2 : Fin64 (x + nF n) := add_fin h.f fn (by rw [vn]; exact le_1023 b2 (by norm_num))
  have e1 : Rl (val (x - nF n)) (val x - n.toNat) (1001 / 1000) := by rw [sub_val f1, vn]; exact rl_rn (g1.imp_right sm.trans)
  have e2 : Rl (val (x + nF n)) (val x + n.toNat) (1001 / 1000) := by rw [add_val f2, vn]; exact rl_rn (g2.imp_right sm.trans)
  obtain ⟨f, e⟩ := rl_mul f1 f2 e1 e2 (by norm_num) (by norm_num) (by norm_num) (by
    rcases g1 with g1 | g1
    · left; rw [g1, zero_mul]
    rcases g2 with g2 | g2
    · left; rw [g2, mul_zero]
    right; rw [abs_mul]
    constructor
    · exact le_trans (by norm_num) (mul_le_mul g1 g2 (by positivity) (abs_nonneg _))
    · exact (mul_le_mul b1 b2 (abs_nonneg _) (by positivity)).trans (by norm_num))
  refine ⟨f, ?_⟩
  rw [show val x ^ 2 - (n.toNat : ℝ) ^ 2 = (val x - n.toNat) * (val x + n.toNat) by ring]
  exact e.mono (by norm_num)

/-- Exact for small `x` and `n`. -/
private theorem s2F_exact (h : Xs x) (h4 : 4 ≤ val x) (h16 : val x ≤ 12) (hn : n.toNat ≤ 8) :
    val (s2F x (nF n)) = val x ^ 2 - (n.toNat : ℝ) ^ 2 := by
  obtain ⟨fn, vn⟩ := nF_spec n
  obtain ⟨m, hm⟩ := F32.exists_int_of_le h.g 2 (by rw [abs_of_pos h.p]; norm_num; exact h4)
  norm_num at hm
  have m0 : (0 : ℝ) ≤ m := by linarith only [hm, h4]
  have m1 : (m : ℝ) ≤ 12 * 2097152 := by linarith only [hm, h16]
  have m0' : 0 ≤ m := by exact_mod_cast m0
  have m1' : m ≤ 12 * 2097152 := by exact_mod_cast m1
  have x0 := h.p
  have n0 : (0 : ℝ) ≤ n.toNat := Nat.cast_nonneg _
  have n1 : (n.toNat : ℝ) ≤ 8 := by exact_mod_cast hn
  have a1 : val x - n.toNat = ((m - n.toNat * 2097152 : ℤ) : ℝ) * 2 ^ (-21 : ℤ) := by rw [hm]; push_cast; norm_num; ring
  have a2 : val x + n.toNat = ((m + n.toNat * 2097152 : ℤ) : ℝ) * 2 ^ (-21 : ℤ) := by rw [hm]; push_cast; norm_num; ring
  have c1 : |m - n.toNat * 2097152| < 2 ^ 25 := by rw [abs_lt]; constructor <;> omega
  have c2 : |m + n.toNat * 2097152| < 2 ^ 26 := by rw [abs_lt]; constructor <;> omega
  have q1 := (sub_ok h.f fn (by rw [vn, abs_le]; norm_num; constructor <;> linarith only [h4, h16, n0, n1])).2
  have q2 := (add_ok h.f fn (by rw [vn, abs_le]; norm_num; constructor <;> linarith only [h4, h16, n0, n1])).2
  have f := (s2F_err h n).1
  rw [vn, roundAt_of_onGrid (a1 ▸ onGrid_of_int _ _ (c1.trans (by norm_num)) (by norm_num))] at q1
  rw [vn, roundAt_of_onGrid (a2 ▸ onGrid_of_int _ _ (c2.trans (by norm_num)) (by norm_num))] at q2
  rw [s2F] at f ⊢
  have e : (val x - n.toNat) * (val x + n.toNat) = (((m - n.toNat * 2097152) * (m + n.toNat * 2097152) : ℤ) : ℝ) * 2 ^ (-42 : ℤ) := by
    rw [a1, a2]; push_cast; norm_num; ring
  rw [mul_val f, q1, q2, roundAt_of_onGrid (e ▸ onGrid_of_int _ _ (by
    rw [abs_mul]
    exact (mul_lt_mul'' c1 c2 (abs_nonneg _) (abs_nonneg _)).trans (by norm_num)) (by norm_num))]
  ring

/-- Near 64 the computed value is on the right side of it. -/
private theorem at64 (h : Xs x) (hn : n.toNat ≤ 8) (h1 : 63 ≤ val x ^ 2 - (n.toNat : ℝ) ^ 2) (h2 : val x ^ 2 - (n.toNat : ℝ) ^ 2 ≤ 65) :
    val (s2F x (nF n)) = val x ^ 2 - (n.toNat : ℝ) ^ 2 := by
  have x0 := h.p
  have n0 : (0 : ℝ) ≤ n.toNat := Nat.cast_nonneg _
  have n1 : (n.toNat : ℝ) ≤ 8 := by exact_mod_cast hn
  have n2 : (n.toNat : ℝ) ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ n0 n1 2
  have n3 := sq_nonneg (n.toNat : ℝ)
  exact s2F_exact h (le_of_pow_le_pow_left₀ two_ne_zero x0.le (by linarith only [h1, n3]))
    (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by linarith only [h2, n2])) hn

/-- The three quantities the test compares. -/
private theorem tst_num (h : Xs x) (n0 : 1 ≤ n.toNat) {s : Binary64} (hs : s = s2F x (nF n)) (h64 : 64 ≤ val s) :
    Fin64 (nF n * nF n) ∧ Rl (val (nF n * nF n)) ((n.toNat : ℝ) ^ 2) (101 / 100) ∧ 63 ≤ val x ^ 2 - (n.toNat : ℝ) ^ 2 ∧
    (Fin64 (s * s * s) ∧ Rl (val (s * s * s)) ((val x ^ 2 - (n.toNat : ℝ) ^ 2) ^ 3) (1115 / 100)) ∧
    Fin64 (f64w 0x4059000000000000 * (nF n * nF n * (nF n * nF n))) ∧
      Rl (val (f64w 0x4059000000000000 * (nF n * nF n * (nF n * nF n)))) (100 * (n.toNat : ℝ) ^ 4) (405 / 100) := by
  subst hs
  obtain ⟨fn, vn⟩ := nF_spec n
  obtain ⟨fs, es⟩ := s2F_err h n
  have n1 : (1 : ℝ) ≤ n.toNat := by exact_mod_cast n0
  have n2 : (n.toNat : ℝ) ≤ 2 ^ 32 := by exact_mod_cast n.isLt.le
  have X1 : val x ^ 2 ≤ (2 ^ 128) ^ 2 := pow_le_pow_left₀ h.p.le h.l 2
  set S := val x ^ 2 - (n.toNat : ℝ) ^ 2 with hS
  have hS0 : 63 ≤ S := by
    rcases le_or_gt S 0 with hc | hc
    · exfalso
      rw [Rl, abs_of_nonpos hc] at es
      have := (abs_le.1 es).2
      norm_num at this; linarith only [this, h64, hc]
    · have := (es.pos hc (by norm_num)).2
      norm_num at this; linarith only [this, h64]
  have hS1 : S ≤ 2 ^ 256 := by
    have := sq_nonneg (n.toNat : ℝ)
    norm_num at X1 ⊢; linarith only [X1, this, hS]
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
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x4059000000000000) (q := 100) (by decide +kernel)
  have ec : Rl (val (f64w 0x4059000000000000)) 100 0 := by rw [f64w, vc]; norm_num [Rl]
  obtain ⟨f3, e3⟩ := rl_mul fc f2 ec e2 le_rfl (by norm_num) (by norm_num) (mid (k := 135) (by linarith only [N4]) (by
    norm_num at N4' ⊢; linarith only [N4']) (by norm_num))
  have S2 : 1 ≤ S * S := by nlinarith only [hS0]
  have S2' : S * S ≤ 2 ^ 512 := (mul_le_mul hS1 hS1 (by linarith only [hS0]) (by positivity)).trans (by norm_num)
  obtain ⟨g1, i1⟩ := rl_mul fs fs es es (by norm_num) (by norm_num) (by norm_num) (mid S2 S2' (by norm_num))
  obtain ⟨g2, i2⟩ := rl_mul g1 fs i1 es (by norm_num) (by norm_num) (by norm_num)
    (mid (one_le_mul_of_one_le_of_one_le S2 (by linarith only [hS0])) ((mul_le_mul S2' hS1 (by linarith only [hS0]) (by positivity)).trans
      (by rw [← pow_add])) (by norm_num : 512 + 256 ≤ 1000))
  refine ⟨f1, ?_, hS0, ⟨g2, ?_⟩, f3, ?_⟩
  · rw [sq]; exact e1.mono (by norm_num)
  · rw [show S ^ 3 = S * S * S by ring]; exact i2.mono (by norm_num)
  · rw [show (100 : ℝ) * (n.toNat : ℝ) ^ 4 = 100 * (n.toNat * n.toNat * (n.toNat * n.toNat)) by ring]; exact e3.mono (by norm_num)

theorem w64 : Fin64 (f64w 0x4050000000000000) ∧ val (f64w 0x4050000000000000) = 64 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4050000000000000) (q := 64) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- **The test passed.** -/
theorem tst_true (h : Xs x) (n0 : 1 ≤ n.toNat) (ht : tstF (s2F x (nF n)) (nF n * nF n) = true) :
    64 ≤ val x ^ 2 - (n.toNat : ℝ) ^ 2 ∧ 100 * (n.toNat : ℝ) ^ 4 ≤ (val x ^ 2 - (n.toNat : ℝ) ^ 2) ^ 3 * (1 + 1 / 2 ^ 41) := by
  obtain ⟨fs, es⟩ := s2F_err h n
  rw [tstF] at ht
  split_ifs at ht with h1 h2
  rw [lt_iff fs w64.1, w64.2, not_lt] at h1
  obtain ⟨-, -, s63, ⟨f3, e3⟩, f4, e4⟩ := tst_num h n0 rfl h1
  rw [lt_iff f3 f4, not_lt] at h2
  have n1 : (1 : ℝ) ≤ (n.toNat : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast n0)
  set S := val x ^ 2 - (n.toNat : ℝ) ^ 2 with hS
  have S3 : 0 < S ^ 3 := by positivity
  have a := (e3.pos S3 (by norm_num)).2
  have b := (e4.pos (by positivity) (by norm_num)).1
  have c : 100 * (n.toNat : ℝ) ^ 4 ≤ S ^ 3 * (1 + 1 / 2 ^ 41) := by
    norm_num at a b ⊢; linarith only [a, b, h2, n1]
  refine ⟨?_, c⟩
  by_contra hc
  rw [not_le] at hc
  rcases le_or_gt n.toNat 8 with h8 | h8
  · have := at64 h h8 s63 (by linarith only [hc])
    rw [this] at h1; exact absurd h1 (not_le.2 hc)
  · have n4 : (9 : ℝ) ^ 4 ≤ (n.toNat : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h8) 4
    have S4 : S ^ 3 ≤ 64 ^ 3 := pow_le_pow_left₀ (by linarith only [s63]) hc.le 3
    norm_num at c n4 S4; linarith only [c, n4, S4]

/-- **The test failed.** -/
theorem tst_false (h : Xs x) (n0 : 1 ≤ n.toNat) (ht : tstF (s2F x (nF n)) (nF n * nF n) = false) :
    (n.toNat ≤ 15 → InRow n.toNat (val x)) ∧ (16 ≤ n.toNat → (val x ^ 2 - (n.toNat : ℝ) ^ 2) ^ 3 ≤ (46656 / 10000) ^ 3 * (n.toNat : ℝ) ^ 4) := by
  obtain ⟨fs, es⟩ := s2F_err h n
  rw [tstF] at ht
  rw [InRow]
  set S := val x ^ 2 - (n.toNat : ℝ) ^ 2 with hS
  split_ifs at ht with h1 h2
  · rw [lt_iff fs w64.1, w64.2] at h1
    have s65 : S ≤ 64 * (1 + 1 / 2 ^ 42) := by
      rcases le_or_gt S 0 with hc | hc
      · exact hc.trans (by norm_num)
      · have := (es.pos hc (by norm_num)).1
        norm_num at this ⊢; linarith only [this, h1]
    have cube : S ^ 3 ≤ (64 * (1 + 1 / 2 ^ 42)) ^ 3 := by
      exact Odd.pow_le_pow (by decide) |>.2 s65
    refine ⟨fun _ => ?_, fun h16 => ?_⟩
    · rcases lt_or_ge S 64 with hc | hc
      · exact .inl hc
      rcases le_or_gt n.toNat 8 with h8 | h8
      · have := at64 h h8 (by linarith only [hc]) (by norm_num at s65; linarith only [s65])
        rw [this] at h1; exact absurd h1 (not_lt.2 hc)
      · right
        have n4 : (9 : ℝ) ^ 4 ≤ (n.toNat : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h8) 4
        norm_num at n4 cube ⊢; linarith only [cube, n4]
    · have n4 : (16 : ℝ) ^ 4 ≤ (n.toNat : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h16) 4
      norm_num at n4 cube ⊢; linarith only [cube, n4]
  · rw [lt_iff fs w64.1, w64.2, not_lt] at h1
    obtain ⟨-, -, s63, ⟨f3, e3⟩, f4, e4⟩ := tst_num h n0 rfl h1
    rw [lt_iff f3 f4] at h2
    have n1 : (1 : ℝ) ≤ (n.toNat : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast n0)
    have S3 : 0 < S ^ 3 := by positivity
    have a := (e3.pos S3 (by norm_num)).1
    have b := (e4.pos (by positivity) (by norm_num)).2
    exact ⟨fun _ => .inr (by norm_num at a b ⊢; linarith only [a, b, h2, n1]), fun _ => by norm_num at a b ⊢; linarith only [a, b, h2, n1]⟩

/-- The test failed, `n ≥ 16`: the same with the constant of the test. -/
theorem tst_false16 (h : Xs x) (n16 : 16 ≤ n.toNat) (ht : tstF (s2F x (nF n)) (nF n * nF n) = false) :
    (val x ^ 2 - (n.toNat : ℝ) ^ 2) ^ 3 ≤ 100 * (n.toNat : ℝ) ^ 4 * (1 + 1 / 2 ^ 41) := by
  obtain ⟨fs, es⟩ := s2F_err h n
  rw [tstF] at ht
  set S := val x ^ 2 - (n.toNat : ℝ) ^ 2 with hS
  have n4 : (16 : ℝ) ^ 4 ≤ (n.toNat : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast n16) 4
  split_ifs at ht with h1 h2
  · rw [lt_iff fs w64.1, w64.2] at h1
    have s65 : S ≤ 65 := by
      rcases le_or_gt S 0 with hc | hc
      · exact hc.trans (by norm_num)
      · have := (es.pos hc (by norm_num)).1
        norm_num at this ⊢; linarith only [this, h1]
    have cube : S ^ 3 ≤ 65 ^ 3 := Odd.pow_le_pow (by decide) |>.2 s65
    norm_num at n4 cube ⊢; linarith only [cube, n4]
  · rw [lt_iff fs w64.1, w64.2, not_lt] at h1
    obtain ⟨-, -, s63, ⟨f3, e3⟩, f4, e4⟩ := tst_num h (by omega) rfl h1
    rw [lt_iff f3 f4] at h2
    have S3 : 0 < S ^ 3 := by positivity
    have a := (e3.pos S3 (by norm_num)).1
    have b := (e4.pos (by positivity) (by norm_num)).2
    norm_num at a b n4 ⊢; linarith only [a, b, h2, n4]

/-- What the oscillating form asks of `u = 1/√(x² - n²)` and `g = n²·u³`. -/
theorem ug_ok {N X : ℝ} (h1 : 64 ≤ X ^ 2 - N) (h2 : 100 * N ^ 2 ≤ (X ^ 2 - N) ^ 3 * (1 + 1 / 2 ^ 41)) :
    uN N X ≤ 1 / 8 ∧ gN N X ≤ 1 / 10 * (1 + 1 / 2 ^ 41) := by
  have S0 : 0 < X ^ 2 - N := by linarith only [h1]
  have r8 : 8 ≤ √(X ^ 2 - N) := Real.le_sqrt_of_sq_le (by linarith only [h1])
  have r0 : 0 < √(X ^ 2 - N) := by linarith only [r8]
  have r2 := Real.sq_sqrt S0.le
  refine ⟨?_, ?_⟩
  · rw [uN]; exact one_div_le_one_div_of_le (by norm_num) r8
  · rw [gN, uN, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [← r2] at h2
    have p : 0 < √(X ^ 2 - N) ^ 6 := by positivity
    calc N ^ 2 ≤ √(X ^ 2 - N) ^ 6 * (1 + 1 / 2 ^ 41) / 100 := by
          rw [show √(X ^ 2 - N) ^ 6 = (√(X ^ 2 - N) ^ 2) ^ 3 by ring]; linarith only [h2]
      _ ≤ _ := by
          rw [mul_pow, mul_pow, show (√(X ^ 2 - N) ^ 3) ^ 2 = √(X ^ 2 - N) ^ 6 by ring]
          norm_num; linarith only [p]

end Mathri.Special.BesselN.F32
