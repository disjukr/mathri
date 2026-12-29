/-
The cold path of the binary64 `j0`, `j1`, `y0`, `y1`: what it needs of the distance to a zero, and that from the block certificates.
-/
module

public import Mathri.Special.BesselJ.F64.ColdP
public import Mathri.Special.BesselJ.Chunk
public import Mathri.Special.RiemannZeta.F32.Row
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.Poly Mathri.Special.BesselJ Mathri.Special.BesselJ.Blocks Mathri.Special.RiemannZeta Mathri.IR

set_option exponentiation.threshold 3000

/-- The bounds of the cold path hold at `x`, with the phase `φ`, which puts it `T/2^256` from every zero at least. -/
def Near (cs : List (ℕ × ℕ)) (T : ℕ) (x φ : ℝ) : Prop :=
  ∃ mX mY mF H : ℕ, coldB cs mX mY mF H = true ∧ T ≤ H ∧ 32 / x * 2 ^ 256 ≤ mY ∧ |φ| * 2 ^ 256 ≤ mF ∧
    ∀ k : ℤ, (H : ℝ) ≤ |x + φ - (Real.pi / 4 + k * (Real.pi / 2))| * 2 ^ 256

/-- `coldB` from `lo` on, for `|φ| ≤ 32/x·a/2^20`. -/
def nearOK (cs : List (ℕ × ℕ)) (T a lo H : ℕ) : Bool :=
  let mY := 2 ^ 261 / lo + 1
  let mF := mY * a / 2 ^ 20 + 1
  Nat.ble 1 lo && Nat.ble T H && coldB cs ((mF + 2 ^ 236) * 163 / 4 + 1) mY mF H

private theorem cdiv {a : ℝ} {m n : ℕ} (hn : 0 < n) (h : a * n ≤ m) : a ≤ ((m / n + 1 : ℕ) : ℝ) := by
  have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := m) hn).le
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_of_mul_le_mul_right (h.trans (k.trans_eq ?_)) n0
  push_cast; ring

theorem near_of_dist {cs : List (ℕ × ℕ)} {T a lo H : ℕ} (h : nearOK cs T a lo H = true) {x φ : ℝ} (hx : lo ≤ x) (hF : |φ| ≤ 32 / x * (a / 2 ^ 20))
    (hd : ∀ k : ℤ, (H : ℝ) ≤ |x + φ - (Real.pi / 4 + k * (Real.pi / 2))| * 2 ^ 256) : Near cs T x φ := by
  unfold nearOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨⟨h0, hT⟩, h⟩ := h
  have l0 : (0 : ℝ) < lo := by exact_mod_cast h0
  have x0 := l0.trans_le hx
  have hY : 32 / x * 2 ^ 256 ≤ ((2 ^ 261 / lo + 1 : ℕ) : ℝ) := by
    refine cdiv h0 ?_
    have a1 : 32 / x * lo ≤ 32 := by rw [div_mul_eq_mul_div, div_le_iff₀ x0]; exact mul_le_mul_of_nonneg_left hx (by norm_num)
    have a2 := mul_le_mul_of_nonneg_right a1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 261 = 32 * 2 ^ 256 by norm_num]
    linarith only [a2]
  refine ⟨_, _, _, _, h, hT, hY, cdiv (by positivity) ?_, hd⟩
  have b1 := mul_le_mul_of_nonneg_right hF (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have b2 := mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg (α := ℝ) a)
  rw [Nat.cast_mul (2 ^ 261 / lo + 1), Nat.cast_pow, Nat.cast_ofNat]
  generalize ((2 ^ 261 / lo + 1 : ℕ) : ℝ) = m at *
  generalize (2 : ℝ) ^ 256 = N at *
  norm_num at b1 ⊢
  linarith only [b1, b2]

/-- `2^160·π/2` and `2^160·π/4`, rounded. -/
theorem pi160 : |2 ^ 160 * (Real.pi / 2) - (2295721403524109460692402599871655564227077512210 : ℕ)| ≤ 1 ∧
    |2 ^ 160 * (Real.pi / 4) - (1147860701762054730346201299935827782113538756105 : ℕ)| ≤ 1 := by
  have a := Mathri.Real.piLo1300_lt
  have b := Mathri.Real.lt_piHi1300
  have a' : ((2295721403524109460692402599871655564227077512209 / 2 ^ 159 : ℚ) : ℝ) ≤ Mathri.Real.piLo1300 := by exact_mod_cast (by decide +kernel)
  have b' : (Mathri.Real.piHi1300 : ℝ) ≤ ((2295721403524109460692402599871655564227077512211 / 2 ^ 159 : ℚ) : ℝ) := by exact_mod_cast (by decide +kernel)
  generalize (Mathri.Real.piLo1300 : ℝ) = l at *
  generalize (Mathri.Real.piHi1300 : ℝ) = h at *
  push_cast at a' b' ⊢
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [a, b, a', b']

/-- **One binade**, from its block certificate. -/
theorem near_of {cs : List (ℕ × ℕ)} {T a : ℕ} {b : Bn} {lo k₀ k₁ D : ℕ} {P : List ℤ} (hb : b.ok = true)
    (h : (Nat.beq b.Q 160 && Nat.beq b.M (2 ^ (108 + b.e)) && Nat.beq b.A 2295721403524109460692402599871655564227077512210 &&
      Nat.beq b.o 1147860701762054730346201299935827782113538756105 && nearOK cs T a lo (b.H * 127 * 2 ^ 89)) = true)
    (cov : ∀ {τ Z : ℝ}, |τ - b.A| ≤ 1 → |Z - b.o| ≤ 1 → Cov b τ Z k₀ k₁) (ed : edges b lo k₀ k₁ = true) (hp : samePh b lo D P = true)
    {x : ℝ} (gx : OnGrid x) (hx : lo ≤ x) (hx' : x ≤ 2 ^ (b.e + 1)) (hF : |ph D P x| ≤ 32 / x * (a / 2 ^ 20)) : Near cs T x (ph D P x) := by
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hQ, hM⟩, hA⟩, ho⟩, hc⟩ := h
  refine near_of_dist hc hx hF fun k => ?_
  have e0 : (2 : ℝ) ^ b.e ≤ x := by
    simp only [edges, forceN_eq, Bool.and_eq_true, Nat.ble_eq] at ed
    exact le_trans (by exact_mod_cast ed.1.1) hx
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) e0
  obtain ⟨n, hn⟩ := exists_int_of_le gx b.e (by rw [zpow_natCast, abs_of_pos x0]; exact e0)
  have n0 : 0 ≤ n := by
    by_contra hc'
    have : (n : ℝ) < 0 := by exact_mod_cast not_le.1 hc'
    have := mul_neg_of_neg_of_pos this (by positivity : (0 : ℝ) < 2 ^ ((b.e : ℤ) - 52))
    linarith only [this, hn, x0]
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le n0
  have hj : 2 ^ b.Q * x = j * b.M := by
    rw [hQ, hM, hn, zpow_sub₀ two_ne_zero, zpow_natCast]
    push_cast; rw [pow_add]; norm_num; ring
  have τ1 : |2 ^ 160 * (Real.pi / 2) - (b.A : ℝ)| ≤ 1 := by rw [hA]; exact pi160.1
  have Z1 : |2 ^ 160 * (Real.pi / 4) - (b.o : ℝ)| ≤ 1 := by rw [ho]; exact pi160.2
  have c := Cov.all hb τ1 Z1 (by rw [hA]; norm_num) (cov τ1 Z1) ed hx hx' hj k
  have s := samePh_spec hp hx
  rw [hQ] at c s
  have t := abs_sub_abs_le_abs_sub (2 ^ 160 * x + sg b.s * Blocks.phi b.p x - (2 ^ 160 * (Real.pi / 4) + k * (2 ^ 160 * (Real.pi / 2)))) (sg b.s * Blocks.phi b.p x - 2 ^ 160 * ph D P x)
  rw [show 2 ^ 160 * x + sg b.s * Blocks.phi b.p x - (2 ^ 160 * (Real.pi / 4) + k * (2 ^ 160 * (Real.pi / 2))) - (sg b.s * Blocks.phi b.p x - 2 ^ 160 * ph D P x) =
    2 ^ 160 * (x + ph D P x - (Real.pi / 4 + k * (Real.pi / 2))) by ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 160)] at t
  generalize |x + ph D P x - (Real.pi / 4 + k * (Real.pi / 2))| = w at *
  have u : (b.H : ℝ) * (127 / 128) ≤ 2 ^ 160 * w := by linarith only [t, c, s]
  have := mul_le_mul_of_nonneg_right u (by positivity : (0 : ℝ) ≤ 2 ^ 96)
  push_cast
  norm_num at this ⊢
  linarith only [this]

/-- The size of the phase, from its coefficients. -/
theorem hornR_abs {cs : List (ℕ × ℕ)} {t : ℝ} (ht : |t| ≤ 1) :
    |hornR cs t| ≤ absF (fls (cs.map Prod.fst)) + absF (fls (cs.map Prod.snd)) := by
  induction cs with
  | nil => simp [hornR, fls, absF]
  | cons c cs ih =>
    show |val (SL.word c.1) + val (SL.word c.2) + t * hornR cs t| ≤ (|val (SL.word c.1)| + absF (fls (cs.map Prod.fst))) + (|val (SL.word c.2)| + absF (fls (cs.map Prod.snd)))
    have a := abs_add_le (val (SL.word c.1) + val (SL.word c.2)) (t * hornR cs t)
    have b := abs_add_le (val (SL.word c.1)) (val (SL.word c.2))
    have m := mul_le_of_le_one_left (abs_nonneg (hornR cs t)) ht
    rw [← abs_mul] at m
    linarith only [a, b, m, ih]

theorem hornR_eq (cs : List (ℕ × ℕ)) (t : ℝ) : hornR cs t = pvF (fls (cs.map Prod.fst)) t + pvF (fls (cs.map Prod.snd)) t := by
  induction cs with
  | nil => simp [hornR, fls, pvF]
  | cons c cs ih =>
    show val (SL.word c.1) + val (SL.word c.2) + t * hornR cs t = (val (SL.word c.1) + t * pvF (fls (cs.map Prod.fst)) t) + (val (SL.word c.2) + t * pvF (fls (cs.map Prod.snd)) t)
    rw [ih]; ring

/-- **Beyond `2^63`**, from the distance to the multiples of `π/4`. -/
theorem near_top {cs : List (ℕ × ℕ)} {T a : ℕ} (h : nearOK cs T a (2 ^ 63) (3 * 2 ^ 192) = true) (ha : a ≤ 12298) {x φ : ℝ} (hx : 2 ^ 63 ≤ x)
    (hF : |φ| ≤ 32 / x * (a / 2 ^ 20)) (hd : ∀ k : ℤ, k ≠ 0 → 17 / 2 ^ 64 ≤ |4 * x - k * Real.pi|) : Near cs T x φ := by
  refine near_of_dist h (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hx) hF fun k => ?_
  have d := hd (2 * k + 1) (by omega)
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have a1 : (a : ℝ) ≤ 12298 := by exact_mod_cast ha
  have e : 32 / x ≤ 32 / 2 ^ 63 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hx
  have f := hF.trans (mul_le_mul e (div_le_div_of_nonneg_right a1 (by positivity : (0 : ℝ) ≤ 2 ^ 20)) (by positivity) (by positivity))
  have t := abs_sub_abs_le_abs_sub (x - (Real.pi / 4 + k * (Real.pi / 2))) (-φ)
  rw [abs_neg, show x - (Real.pi / 4 + k * (Real.pi / 2)) - -φ = x + φ - (Real.pi / 4 + k * (Real.pi / 2)) by ring] at t
  rw [show 4 * x - ((2 * k + 1 : ℤ) : ℝ) * Real.pi = 4 * (x - (Real.pi / 4 + k * (Real.pi / 2))) by push_cast; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at d
  generalize |x + φ - (Real.pi / 4 + k * (Real.pi / 2))| = w at *
  generalize |x - (Real.pi / 4 + k * (Real.pi / 2))| = v at *
  have u : 3 / 2 ^ 64 ≤ w := by norm_num at d f ⊢; linarith only [d, f, t]
  have := mul_le_mul_of_nonneg_right u (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  push_cast
  norm_num at this ⊢
  linarith only [this]

end Mathri.Special.BesselJ.F64
