/-
The program's `n^(-1/3)` (`cbF`): for `4 ≤ n < 2^32` it is within `1.9e-11` of `√q`, `q³·n² = 1`, relatively (`cb_ok`). The table has `R`
near `1/n` and `C` near `R^(1/3)` for the exponent of `n` and two more bits (`tab_ok`); the polynomial `p` has `p(t)³·(1 + t)` near 1 for
`|t| ≤ 1/9` (`cub_near`).
-/
module

public import Mathri.Special.BesselN.F32.TrnFn
import Mathri.Special.BesselN.F32.OscPoly
import Mathri.Special.BesselN.F32.OscCell
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.Special.BesselN.Box
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Log2 Mathri.Special.BesselN Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 Mathri.Special.RiemannZeta
open FloatLib.Floats

set_option exponentiation.threshold 3000
set_option maxRecDepth 100000

/-! ## The polynomial -/

/-- `2^177·p³·(1 + t)`. -/
private def cub : List ℤ := mul (mul (mul (TrnData.cbW.map (wz 59)) (TrnData.cbW.map (wz 59))) (TrnData.cbW.map (wz 59))) [1, 1]

/-- `|p³·(1 + t) - 1| ≤ 5.4e-11` on `[100·j, 100·(j + 1)]/7199`. -/
private def cubOK (j : ℤ) : Bool := force cub fun P =>
  nn (bern (100 * j) (100 * j + 100) 7199 (add [2 ^ 177 * 54 / 10 ^ 12 - 2 ^ 177] P)).1 &&
    nn (bern (100 * j) (100 * j + 100) 7199 (add [2 ^ 177 * 54 / 10 ^ 12 + 2 ^ 177] (smul (-1) P))).1

private theorem cub_ok : ∀ k < 16, cubOK ((k : ℕ) - 8) = true := by decide +kernel

private theorem cb_w : wordsOK 59 TrnData.cbW (TrnData.cbW.map (wz 59)) = true ∧ l1 (TrnData.cbW.map (wz 59)) ≤ 3 * 2 ^ 59 := by
  decide +kernel

private theorem cb_abs : (∀ c ∈ fls TrnData.cbW, Fin64 c) ∧ absF (fls TrnData.cbW) ≤ 3 := by
  obtain ⟨f, -, h⟩ := wordsOK_spec cb_w.1
  refine ⟨f, le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 59)⟩
  rw [h, mul_comm]; exact_mod_cast cb_w.2

private theorem nn_ev {lo D : ℤ} {l : List ℤ} (hD : 0 < D) (h : nn (bern lo (lo + 100) D l).1 = true) {x : ℝ} (h0 : (lo : ℝ) ≤ D * x)
    (h1 : D * x ≤ lo + 100) : 0 ≤ ev l x := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have e := (bern_hv (lo := lo) (hi := lo + 100) (D := D) (x := x) rfl rfl l).2
  have p := nn_hv h (α := ((lo + 100 : ℤ) : ℝ) - D * x) (β := D * x - lo) (by push_cast; linarith only [h1]) (by linarith only [h0])
  rw [← ev1_ev]
  push_cast at e p
  rw [show (lo : ℝ) + 100 - lo = 100 by ring] at e
  refine nonneg_of_mul_nonneg_right ?_ (by positivity : (0 : ℝ) < (100 * D) ^ l.length)
  rw [← e]; positivity

private theorem cub_near {t : ℝ} (ht : |t| ≤ 800 / 7199) : |pvF (fls TrnData.cbW) t ^ 3 * (1 + t) - 1| ≤ 54 / 10 ^ 12 := by
  obtain ⟨-, w, -⟩ := wordsOK_spec cb_w.1
  have w := w t
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨k, hk, k1, k2⟩ : ∃ k < 16, (100 * ((k : ℕ) - 8 : ℤ) : ℤ) ≤ ((7199 : ℤ) : ℝ) * t ∧ ((7199 : ℤ) : ℝ) * t ≤ (100 * ((k : ℕ) - 8 : ℤ) : ℤ) + 100 := by
    have z0 : 0 ≤ (7199 * t + 800) / 100 := by linarith only [t1]
    rcases lt_or_ge ⌊(7199 * t + 800) / 100⌋₊ 16 with h | h
    · refine ⟨_, h, ?_, ?_⟩
      · have := Nat.floor_le z0; push_cast; linarith only [this]
      · have := Nat.lt_floor_add_one ((7199 * t + 800) / 100); push_cast; linarith only [this]
    · have := (Nat.le_floor_iff z0).1 h
      push_cast at this
      exact ⟨15, by norm_num, by push_cast; linarith only [this], by push_cast; linarith only [t2]⟩
  have h := cub_ok k hk
  rw [cubOK, force_eq, Bool.and_eq_true] at h
  have a := nn_ev (by norm_num) h.1 k1 k2
  have b := nn_ev (by norm_num) h.2 k1 k2
  have c : ev cub t = 2 ^ 177 * (pvF (fls TrnData.cbW) t ^ 3 * (1 + t)) := by
    rw [cub, ev_mul, ev_mul, ev_mul, ← w]; simp only [ev]; push_cast; ring
  rw [ev_add, c] at a
  rw [ev_add, ev_smul, c] at b
  simp only [ev] at a b
  generalize pvF (fls TrnData.cbW) t ^ 3 * (1 + t) = y at *
  rw [abs_le]
  norm_num at a b ⊢
  constructor <;> linarith only [a, b]

/-! ## The table -/

/-- The start of the interval of `n` with the leading bits `k` of the word. -/
private def lo4 (k : ℕ) : ℕ := (4 + k % 4) * 2 ^ (k / 4 - 1025)

private theorem lo4_eq {k : ℕ} (hk : 4100 ≤ k) : wordAbs (k * 2 ^ 50) = lo4 k := by
  obtain ⟨m, hm⟩ : ∃ m, k / 4 = 1025 + m := ⟨k / 4 - 1025, by omega⟩
  have e1 : k * 2 ^ 50 % 2 ^ 52 = k % 4 * 2 ^ 50 := by omega
  have e2 : k * 2 ^ 50 / 2 ^ 52 = 1025 + m := by omega
  rw [wordAbs, lo4, e1, e2, hm, Nat.add_sub_cancel_left, show (((1025 + m : ℕ) : ℤ) - 1075) = (m : ℤ) - 50 by push_cast; ring,
    zpow_sub₀ (by norm_num), zpow_natCast]
  push_cast; norm_num; ring

/-- The entries for the leading bits `k` of the word of `n`. -/
private def rOK (k : ℕ) : Bool :=
  force [wz 90 (TrnData.CB.getD (2 * (k % 128)) 0).toNat, wz 90 (TrnData.CB.getD (2 * (k % 128) + 1) 0).toNat] fun
    | [R, C] => wordsOK 90 [(TrnData.CB.getD (2 * (k % 128)) 0).toNat, (TrnData.CB.getD (2 * (k % 128) + 1) 0).toNat] [R, C] &&
      decide (2 ^ 50 ≤ R ∧ 2 ^ 50 ≤ C ∧ R ≤ 2 ^ 90 ∧ C ≤ 2 ^ 90) && decide (6399999 * 2 ^ 90 ≤ 7200000 * (lo4 k * R) ∧
        7200000 * (lo4 (k + 1) * R) ≤ 8000001 * 2 ^ 90 ∧ (C ^ 3 - R * 2 ^ 180).natAbs ≤ (R * 2 ^ 130).toNat)
    | _ => false

private theorem tab_ok : ∀ j < 120, rOK (4100 + j) = true := by decide +kernel

private theorem cb_len : TrnData.CB.length = 256 := by decide +kernel

private theorem tab_spec {N : Binary64} (fN : Fin64 N) (h1 : 4 ≤ val N) (h2 : val N ≤ 2 ^ 32 - 1) :
    let r := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits N) >>> 49).setWidth 32 &&& 0xfe#32
    ∃ R C : ℝ, (Fin64 (rwF TrnData.CB r 0) ∧ val (rwF TrnData.CB r 0) = R) ∧ (Fin64 (rwF TrnData.CB r 1) ∧ val (rwF TrnData.CB r 1) = C) ∧
      (0 < R ∧ 0 < C ∧ R ≤ 1 ∧ C ≤ 1 ∧ 1 / 2 ^ 40 ≤ R ∧ 1 / 2 ^ 40 ≤ C) ∧ |val N * R - 1| ≤ 800001 / 7200000 ∧ |C ^ 3 - R| ≤ R / 2 ^ 50 := by
  intro r
  have N0 : 0 < val N := by linarith only [h1]
  have z0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by
    rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨hs, -, -⟩ := pos_word fN (z0.trans (by linarith only [h1]))
  have lo : 4100 * 2 ^ 50 ≤ ExecFloat.Binary.toNatBits N := by
    by_contra h
    have := (word_cmp fN (c := 4100 * 2 ^ 50) (by norm_num)).1 (by rw [Nat.mod_eq_of_lt hs]; exact not_le.1 h)
    rw [abs_of_pos N0, show wordAbs (4100 * 2 ^ 50) = 4 by unfold wordAbs; norm_num] at this
    exact absurd h1 (not_le.2 this)
  have hi : ExecFloat.Binary.toNatBits N < 4220 * 2 ^ 50 := by
    by_contra h
    have := word_ge fN (c := 4220 * 2 ^ 50) (by norm_num) (by rw [Nat.mod_eq_of_lt hs]; exact h)
    rw [abs_of_pos N0, show wordAbs (4220 * 2 ^ 50) = 2 ^ 32 by unfold wordAbs; norm_num] at this
    linarith only [this, h2]
  set w := ExecFloat.Binary.toNatBits N with hw
  have k1 := Nat.div_add_mod w (2 ^ 50)
  have k2 := Nat.mod_lt w (by norm_num : 0 < 2 ^ 50)
  obtain ⟨j, j1, j2⟩ : ∃ j < 120, w / 2 ^ 50 = 4100 + j := ⟨w / 2 ^ 50 - 4100, by omega, by omega⟩
  have hr : r.toNat = 2 * ((4100 + j) % 128) := by
    have m1 : ∀ x : ℕ, x &&& 254 = 2 * (x / 2 % 128) := fun x => by
      rw [← Nat.and_two_pow_sub_one_eq_mod (x / 2) 7]
      apply Nat.eq_of_testBit_eq
      intro i
      rcases i with _ | i
      · simp
      · rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num), Nat.testBit_and]
    change ((BitVec.ofNat 64 w >>> 49).setWidth 32 &&& 0xfe#32).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : w < 2 ^ 64), Nat.mod_eq_of_lt (by omega : w / 2 ^ 49 < 2 ^ 32)]
    refine (m1 _).trans ?_
    omega
  have h := tab_ok j j1
  have g : ∀ i < 2, rwF TrnData.CB r i = f64w (TrnData.CB.getD (2 * ((4100 + j) % 128) + i) 0).toNat := fun i hi => by
    rw [rwF, cb_len, BitVec.toNat_add, hr, BitVec.toNat_ofNat,
      show (2 * ((4100 + j) % 128) + i % 2 ^ 32) % 2 ^ 32 % 256 = 2 * ((4100 + j) % 128) + i by omega]
  simp only [rOK, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [g 0 (by norm_num), g 1 (by norm_num), Nat.add_zero]
  obtain ⟨⟨hw2, a1, a2, a3, a4⟩, b1, b2, b3⟩ := h
  generalize (TrnData.CB.getD (2 * ((4100 + j) % 128)) 0).toNat = wR at *
  generalize (TrnData.CB.getD (2 * ((4100 + j) % 128) + 1) 0).toNat = wC at *
  generalize wz 90 wR = R at *
  generalize wz 90 wC = C at *
  obtain ⟨f, -, -⟩ := wordsOK_spec hw2
  have vR : 2 ^ 90 * val (f64w wR) = R := by
    have := (wordsOK_spec hw2).2.1 0
    simpa [fls, pvF, ev, f64w] using this
  have vC : 2 ^ 90 * val (f64w wC) = C := by
    have h' : wordsOK 90 [wC] [C] = true := by
      rw [wordsOK, Bool.and_eq_true] at hw2; exact hw2.2
    have := (wordsOK_spec h').2.1 0
    simpa [fls, pvF, ev, f64w] using this
  have b3 : |(C : ℝ) ^ 3 - (R : ℝ) * 2 ^ 180| ≤ (R : ℝ) * 2 ^ 130 := by
    have p : 0 ≤ R * 2 ^ 130 := mul_nonneg (by omega) (by positivity)
    have t : |C ^ 3 - R * 2 ^ 180| ≤ R * 2 ^ 130 := by
      rw [Int.abs_eq_natAbs]
      generalize R * 2 ^ 130 = u at *
      generalize (C ^ 3 - R * 2 ^ 180).natAbs = v at *
      omega
    have t' : ((|C ^ 3 - R * 2 ^ 180| : ℤ) : ℝ) ≤ ((R * 2 ^ 130 : ℤ) : ℝ) := by exact_mod_cast t
    push_cast at t'; norm_num at t' ⊢; exact t'
  have c1 := word_ge fN (c := (4100 + j) * 2 ^ 50) (by omega) (by rw [← hw, Nat.mod_eq_of_lt hs]; omega)
  have c2 := (word_cmp fN (c := (4100 + j + 1) * 2 ^ 50) (by omega)).1 (by
    rw [← hw, Nat.mod_eq_of_lt hs]; exact (Nat.div_lt_iff_lt_mul (by norm_num)).1 (by rw [j2]; exact Nat.lt_succ_self _))
  rw [abs_of_pos N0, lo4_eq (by omega)] at c1 c2
  have a1 : (2 : ℝ) ^ 50 ≤ R := by exact_mod_cast a1
  have a2 : (2 : ℝ) ^ 50 ≤ C := by exact_mod_cast a2
  have a3 : (R : ℝ) ≤ 2 ^ 90 := by exact_mod_cast a3
  have a4 : (C : ℝ) ≤ 2 ^ 90 := by exact_mod_cast a4
  have b1 : (6399999 : ℝ) * 2 ^ 90 ≤ 7200000 * (lo4 (4100 + j) * R) := by exact_mod_cast b1
  have b2 : (7200000 : ℝ) * (lo4 (4100 + j + 1) * R) ≤ 8000001 * 2 ^ 90 := by exact_mod_cast b2
  rw [← vR] at a1 a3 b1 b2 b3
  rw [← vC] at a2 a4 b3
  refine ⟨_, _, ⟨f _ (by simp [fls, f64w]), rfl⟩, ⟨f _ (by simp [fls, f64w]), rfl⟩, ?_, ?_, ?_⟩
  · generalize val (f64w wR) = x at *
    generalize val (f64w wC) = y at *
    norm_num at a1 a2 a3 a4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [a1, a2, a3, a4]
  · generalize val (f64w wR) = x at *
    have x0 : 0 ≤ x := by norm_num at a1; linarith only [a1]
    have d1 := mul_le_mul_of_nonneg_right c1 x0
    have d2 := mul_le_mul_of_nonneg_right c2.le x0
    rw [abs_le]
    norm_num at b1 b2 ⊢; constructor <;> linarith only [b1, b2, d1, d2]
  · generalize val (f64w wR) = x at *
    generalize val (f64w wC) = y at *
    rw [show (2 ^ 90 * y) ^ 3 - 2 ^ 90 * x * 2 ^ 180 = 2 ^ 270 * (y ^ 3 - x) by ring, abs_mul, abs_of_pos (by positivity)] at b3
    norm_num at b3 ⊢; linarith only [b3]

/-- From the cube to the number. -/
private theorem cube {y e : ℝ} (hy : 0 < y) (h : |y ^ 3 - 1| ≤ e) (he : e ≤ 1 / 10 ^ 9) : |y - 1| ≤ e * (34 / 100) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have y1 : 999 / 1000 ≤ y := by
    by_contra hc
    have := pow_le_pow_left₀ hy.le (not_le.1 hc).le 3
    norm_num at this h1 he; linarith only [this, h1, he]
  have d : 2990 / 1000 ≤ y ^ 2 + y + 1 := by
    have := mul_le_mul y1 y1 (by norm_num) hy.le
    norm_num at this ⊢; linarith only [this, y1]
  rw [show y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) by ring, abs_mul, abs_of_pos (by positivity : 0 < y ^ 2 + y + 1)] at h
  have := (mul_le_mul_of_nonneg_left d (abs_nonneg (y - 1))).trans h
  have e0 : 0 ≤ e := by linarith only [h1, h2]
  linarith only [this, e0]

/-- **`n^(-1/3)`.** -/
theorem cb_ok4 (fma : Bool) {N : Binary64} (fN : Fin64 N) (h1 : 4 ≤ val N) (h2 : val N ≤ 2 ^ 32 - 1) {q : ℝ} (hq : 0 < q)
    (h3 : q ^ 3 * val N ^ 2 = 1) : Fin64 (cbF fma N) ∧ |val (cbF fma N) - √q| ≤ 19 / 10 ^ 12 * √q := by
  obtain ⟨R, C, ⟨fR, vR⟩, ⟨fC, vC⟩, ⟨R0, C0, R1, C1, R2, C2⟩, t1, c3⟩ := tab_spec fN h1 h2
  rw [cbF]
  generalize rwF TrnData.CB _ 0 = r0 at *
  generalize rwF TrnData.CB _ 1 = r1 at *
  have wm : Fin64 (f64w 0xbff0000000000000) ∧ val (f64w 0xbff0000000000000) = -1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    exact ⟨f, by rw [f64w, v]; norm_num⟩
  have N0 : 0 < val N := by linarith only [h1]
  obtain ⟨u1, u2⟩ := abs_le.1 t1
  obtain ⟨ft, et⟩ := ma_ok fma fN fR wm.1 (M := 3) (by
    rw [vR, wm.2, abs_of_pos (by positivity)]; norm_num; linarith only [u2]) (by norm_num)
  rw [vR, wm.2] at et
  generalize maM .nearest fma N r0 (f64w 0xbff0000000000000) = t at *
  have et' : |val t - (val N * R - 1)| ≤ 1 / 2 ^ 49 := by
    rw [show val N * R + -1 = val N * R - 1 by ring] at et; exact et.trans (by norm_num)
  have ht : |val t| ≤ 800 / 7199 := by
    have := abs_sub_abs_le_abs_sub (val t) (val N * R - 1)
    norm_num at et' t1 ⊢; linarith only [this, et', t1]
  obtain ⟨fp, ep⟩ := est5 fma ft (ht.trans (by norm_num)) (k := 3) (by norm_num) cb_abs.1 (by decide +kernel) (cb_abs.2.trans (by norm_num))
  have cu := cub_near ht
  have pa : |pvF (fls TrnData.cbW) (val t)| ≤ 3 := (pvF_le (ht.trans (by norm_num))).trans cb_abs.2
  have ep' : |val (est .nearest fma (pw5 t) 3 (fls TrnData.cbW)) - pvF (fls TrnData.cbW) (val t)| ≤ 1 / 2 ^ 44 := by
    refine ep.trans ((add_le_add_left (mul_le_mul_of_nonneg_left cb_abs.2 (by positivity)) _).trans ?_)
    push_cast; norm_num
  generalize est .nearest fma (pw5 t) 3 (fls TrnData.cbW) = p at *
  generalize pvF (fls TrnData.cbW) (val t) = P at *
  have s0 := Real.sqrt_pos.2 hq
  have s2 := Real.sq_sqrt hq.le
  set s := √q with hs
  rw [← s2] at h3
  have s3 : s ^ 3 * val N = 1 := by
    have : (s ^ 3 * val N) ^ 2 = 1 := by rw [← h3]; ring
    exact (sq_eq_sq₀ (by positivity) zero_le_one).1 (by rw [this, one_pow])
  have q12 : 1 / 4000 ≤ s := by
    by_contra hc
    have a := pow_le_pow_left₀ s0.le (not_le.1 hc).le 3
    have b := mul_le_mul a h2 N0.le (by positivity)
    rw [s3] at b; norm_num at b
  obtain ⟨a1, a2⟩ := abs_le.1 ht
  obtain ⟨b1, b2⟩ := abs_le.1 cu
  have z0 : 0 < 1 + val t := by linarith only [a1]
  have P0 : 0 < P := by
    by_contra hc
    have : P ^ 3 * (1 + val t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) (not_lt.1 hc)) z0.le
    linarith only [this, b1]
  have P9 : 9 / 10 ≤ P := by
    by_contra hc
    have a := pow_le_pow_left₀ P0.le (not_le.1 hc).le 3
    have b := mul_le_mul a (by linarith only [a2] : 1 + val t ≤ 112 / 100) z0.le (by positivity)
    norm_num at b b1; linarith only [b, b1]
  rw [abs_of_pos P0] at pa
  have P27 : P ^ 3 ≤ 27 := (pow_le_pow_left₀ P0.le pa 3).trans (by norm_num)
  have y0 : 0 < P * C / s := by positivity
  have ys : P * C = P * C / s * s := by field_simp
  have y3 : (P * C / s) ^ 3 = P ^ 3 * (C ^ 3 * val N) := by
    rw [div_pow, mul_pow, div_eq_iff (by positivity)]; linear_combination -(P ^ 3 * C ^ 3) * s3
  have e3 : |C ^ 3 * val N - (1 + val t)| ≤ 3 / 10 ^ 15 := by
    have c := mul_le_mul_of_nonneg_right c3 N0.le
    rw [← abs_of_pos N0, ← abs_mul, abs_of_pos N0] at c
    rw [abs_le] at c et' ⊢
    norm_num at c et' u2 ⊢; constructor <;> linarith only [c.1, c.2, et'.1, et'.2, u2]
  have e4 : |(P * C / s) ^ 3 - 1| ≤ 5409 / 10 ^ 14 := by
    rw [y3, show P ^ 3 * (C ^ 3 * val N) - 1 = P ^ 3 * (C ^ 3 * val N - (1 + val t)) + (P ^ 3 * (1 + val t) - 1) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ?_ cu).trans (by norm_num : (27 : ℝ) * (3 / 10 ^ 15) + 54 / 10 ^ 12 ≤ _))
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul P27 e3 (abs_nonneg _) (by norm_num)
  have e5 := cube y0 e4 (by norm_num)
  set y := P * C / s with hy
  have Cs : C ≤ 112 / 100 * s := by
    have a : 9 / 10 * C ≤ P * C := mul_le_mul_of_nonneg_right P9 C0.le
    have b := mul_le_mul_of_nonneg_right (abs_le.1 e5).2 s0.le
    rw [sub_mul, ← ys] at b
    norm_num at b; linarith only [a, b, s0]
  have e6 : |val p * C - s| ≤ 187 / 10 ^ 13 * s := by
    rw [show val p * C - s = (val p - P) * C + (y - 1) * s by rw [sub_mul y, ← ys]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos C0, abs_of_pos s0]
    have a := mul_le_mul ep' Cs C0.le (by positivity)
    have b := mul_le_mul_of_nonneg_right e5 s0.le
    norm_num at a b ⊢; linarith only [a, b, s0]
  have s1 : s ≤ 1 := by
    by_contra hc
    have a := one_le_pow₀ (n := 3) (not_le.1 hc).le
    have b := mul_le_mul a h1 (by norm_num) (by positivity)
    rw [s3] at b; norm_num at b
  have e7 : |val p * C| ≤ 2 * s := by
    have := abs_sub_abs_le_abs_sub (val p * C) s
    rw [abs_of_pos s0] at this
    norm_num at e6; linarith only [this, e6, s0]
  obtain ⟨f, v⟩ := mul_ok fp fC (by rw [vC]; exact e7.trans (by linarith only [s1] : 2 * s ≤ 2) |>.trans (by norm_num))
  refine ⟨f, ?_⟩
  rw [v, vC]
  have r := rn_err (val p * C)
  refine (abs_sub_le _ (val p * C) s).trans ?_
  norm_num [-abs_mul] at r e6 ⊢; linarith only [r, e6, e7, q12]

theorem cb_ok (fma : Bool) {N : Binary64} (fN : Fin64 N) (h1 : 16 ≤ val N) (h2 : val N ≤ 2 ^ 32 - 1) {q : ℝ} (hq : 0 < q)
    (h3 : q ^ 3 * val N ^ 2 = 1) : Fin64 (cbF fma N) ∧ |val (cbF fma N) - √q| ≤ 19 / 10 ^ 12 * √q :=
  cb_ok4 fma fN (le_trans (by norm_num) h1) h2 hq h3

end Mathri.Special.BesselN.F32
