/-
The cold path of the binary64 `jincpi`: what it needs of the distance to a zero, that from the block certificates below `2^25`, and
from the grid beyond, where the zeros are `k + 1/4 - φ/π` with a small `φ`.
-/
module

public import Mathri.Special.BesselJ.F64.ColdP
public import Mathri.Special.BesselJ.Chunk
public import Mathri.Special.RiemannZeta.F32.Row
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open Mathri.F64 Mathri.Poly Mathri.Special.BesselJ Mathri.Special.BesselJ.Blocks Mathri.Special.BesselJ.F64 Mathri.Special.RiemannZeta Mathri.IR

set_option exponentiation.threshold 3000

/-- The bounds of the cold path hold at `x`, with the phase `φ`, which puts `πx` at least `T/2^256` from every zero. -/
def NearJ (cs : List (ℕ × ℕ)) (T : ℕ) (x φ : ℝ) : Prop :=
  ∃ mX mY mF H : ℕ, coldB cs mX mY mF H = true ∧ T ≤ H ∧ 8 / x * 2 ^ 256 ≤ mY ∧ |φ| * 2 ^ 256 ≤ mF ∧
    ∀ k : ℤ, (H : ℝ) ≤ |Real.pi * x + φ - (Real.pi / 4 + k * Real.pi)| * 2 ^ 256

/-- `coldB` from `lo` on, for `|φ| ≤ 8/x·a/2^20`. -/
def nearJOK (cs : List (ℕ × ℕ)) (T a lo H : ℕ) : Bool :=
  let mY := 2 ^ 259 / lo + 1
  let mF := mY * a / 2 ^ 20 + 1
  Nat.ble 1 lo && Nat.ble T H && coldB cs ((mF + 2 ^ 236) * 163 / 4 + 1) mY mF H

private theorem cdiv {a : ℝ} {m n : ℕ} (hn : 0 < n) (h : a * n ≤ m) : a ≤ ((m / n + 1 : ℕ) : ℝ) := by
  have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := m) hn).le
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_of_mul_le_mul_right (h.trans (k.trans_eq ?_)) n0
  push_cast; ring

theorem nearJ_of_dist {cs : List (ℕ × ℕ)} {T a lo H : ℕ} (h : nearJOK cs T a lo H = true) {x φ : ℝ} (hx : lo ≤ x) (hF : |φ| ≤ 8 / x * (a / 2 ^ 20))
    (hd : ∀ k : ℤ, (H : ℝ) ≤ |Real.pi * x + φ - (Real.pi / 4 + k * Real.pi)| * 2 ^ 256) : NearJ cs T x φ := by
  unfold nearJOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨⟨h0, hT⟩, h⟩ := h
  have l0 : (0 : ℝ) < lo := by exact_mod_cast h0
  have x0 := l0.trans_le hx
  have hY : 8 / x * 2 ^ 256 ≤ ((2 ^ 259 / lo + 1 : ℕ) : ℝ) := by
    refine cdiv h0 ?_
    have a1 : 8 / x * lo ≤ 8 := by rw [div_mul_eq_mul_div, div_le_iff₀ x0]; exact mul_le_mul_of_nonneg_left hx (by norm_num)
    have a2 := mul_le_mul_of_nonneg_right a1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 259 = 8 * 2 ^ 256 by norm_num]
    linarith only [a2]
  refine ⟨_, _, _, _, h, hT, hY, cdiv (by positivity) ?_, hd⟩
  have b1 := mul_le_mul_of_nonneg_right hF (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have b2 := mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg (α := ℝ) a)
  rw [Nat.cast_mul (2 ^ 259 / lo + 1), Nat.cast_pow, Nat.cast_ofNat]
  generalize ((2 ^ 259 / lo + 1 : ℕ) : ℝ) = m at *
  generalize (2 : ℝ) ^ 256 = N at *
  norm_num at b1 ⊢
  linarith only [b1, b2]

/-- **One binade**, from its block certificate; the phase over `π` is `P/2^D` but for `δ`. -/
theorem nearJ_of {cs : List (ℕ × ℕ)} {T a : ℕ} {b : Bn} {lo k₀ k₁ D : ℕ} {P : List ℤ} (hb : b.ok = true)
    (h : (Nat.beq b.Q 160 && Nat.beq b.M (2 ^ (108 + b.e)) && Nat.beq b.A (2 ^ 160) && Nat.beq b.o (2 ^ 158) && Nat.ble (2 ^ 100) b.H &&
      nearJOK cs T a lo (b.H * 126 * 3 * 2 ^ 89)) = true)
    (cov : ∀ {τ Z : ℝ}, |τ - b.A| ≤ 1 → |Z - b.o| ≤ 1 → Cov b τ Z k₀ k₁) (ed : edges b lo k₀ k₁ = true) (hp : samePh b lo D P = true)
    {x φ : ℝ} (gx : OnGrid x) (hx : lo ≤ x) (hx' : x ≤ 2 ^ (b.e + 1)) (hF : |φ| ≤ 8 / x * (a / 2 ^ 20)) (hφ : |φ / Real.pi - ph D P x| ≤ 1 / 2 ^ 100) :
    NearJ cs T x φ := by
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hQ, hM⟩, hA⟩, ho⟩, hH⟩, hc⟩ := h
  refine nearJ_of_dist hc hx hF fun k => ?_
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
  have τ1 : |(2 : ℝ) ^ 160 - (b.A : ℝ)| ≤ 1 := by rw [hA]; push_cast; norm_num
  have Z1 : |(2 : ℝ) ^ 158 - (b.o : ℝ)| ≤ 1 := by rw [ho]; push_cast; norm_num
  have c := Cov.all hb τ1 Z1 (by rw [hA]; norm_num) (cov τ1 Z1) ed hx hx' hj k
  have s := samePh_spec hp hx
  rw [hQ] at c s
  have hπ := Real.pi_gt_three
  have eφ : φ = Real.pi * (φ / Real.pi) := by field_simp
  have e1 : Real.pi * x + φ - (Real.pi / 4 + k * Real.pi) = Real.pi * (x + φ / Real.pi - (1 / 4 + k)) := by rw [mul_sub, mul_add, ← eφ]; ring
  rw [e1, abs_mul, abs_of_pos Real.pi_pos]
  generalize φ / Real.pi = ψ at *
  have t1 := abs_add_le (sg b.s * Blocks.phi b.p x - 2 ^ 160 * ph D P x + 2 ^ 160 * (ph D P x - ψ)) (2 ^ 160 * (x + ψ - (1 / 4 + k)))
  have t2 := abs_add_le (sg b.s * Blocks.phi b.p x - 2 ^ 160 * ph D P x) (2 ^ 160 * (ph D P x - ψ))
  rw [show sg b.s * Blocks.phi b.p x - 2 ^ 160 * ph D P x + 2 ^ 160 * (ph D P x - ψ) + 2 ^ 160 * (x + ψ - (1 / 4 + k)) =
    2 ^ 160 * x + sg b.s * Blocks.phi b.p x - (2 ^ 158 + k * 2 ^ 160) by ring, abs_mul (2 ^ 160) (x + ψ - _), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 160)] at t1
  rw [abs_mul (2 ^ 160) (_ - ψ), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 160), abs_sub_comm _ ψ] at t2
  generalize |x + ψ - (1 / 4 + (k : ℝ))| = w at *
  have hH' : (2 : ℝ) ^ 100 ≤ b.H := by exact_mod_cast hH
  have p := mul_le_mul_of_nonneg_left hφ (by positivity : (0 : ℝ) ≤ 2 ^ 160)
  have u : (b.H : ℝ) * (126 / 128) ≤ 2 ^ 160 * w := by
    have z : (2 : ℝ) ^ 160 * (1 / 2 ^ 100) = 2 ^ 100 / 2 ^ 40 := by norm_num
    rw [z] at p
    have N0 : (0 : ℝ) < 2 ^ 100 := by positivity
    generalize (2 : ℝ) ^ 100 = N at hH' p N0
    have q := c.trans (t1.trans (add_le_add_left (t2.trans (add_le_add s p)) _))
    generalize (2 : ℝ) ^ 160 * w = v at q ⊢
    generalize (b.H : ℝ) = H at *
    norm_num at q ⊢
    linarith only [q, hH', N0]
  have w0 : 0 ≤ w := by
    have : (0 : ℝ) ≤ b.H := Nat.cast_nonneg _
    exact le_of_mul_le_mul_left (by linarith only [u, this]) (by positivity : (0 : ℝ) < 2 ^ 160)
  have v := mul_le_mul_of_nonneg_right hπ.le w0
  have := mul_le_mul_of_nonneg_right u (by positivity : (0 : ℝ) ≤ 2 ^ 96)
  push_cast
  norm_num at this ⊢
  linarith only [this, v]

/-- **From `2^25` to `2^51`**: `x - 1/4` is a multiple of the last place, and `φ/π` is less than a quarter of it. -/
theorem nearJ_big {cs : List (ℕ × ℕ)} {T a e : ℕ} (h : nearJOK cs T a (2 ^ e) (15 * 2 ^ 248 / 2 ^ e) = true) (he : 25 ≤ e) (he' : e ≤ 50) {x φ : ℝ}
    (gx : OnGrid x) (hx : 2 ^ e ≤ x) (hx' : x ≤ 2 ^ (e + 1)) (ha : a ≤ 15657) (hF : |φ| ≤ 8 / x * (a / 2 ^ 20)) (hF' : 119 / 1000 / x ≤ |φ|) : NearJ cs T x φ := by
  refine nearJ_of_dist h (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hx) hF fun k => ?_
  have pe : (0 : ℝ) < 2 ^ e := by positivity
  have x0 : 0 < x := pe.trans_le hx
  have hπ := Real.pi_gt_three
  have hH : ((15 * 2 ^ 248 / 2 ^ e : ℕ) : ℝ) ≤ 15 / 256 / 2 ^ e * 2 ^ 256 := by
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    push_cast; norm_num; ring
  refine hH.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have a1 : (a : ℝ) ≤ 15657 := by exact_mod_cast ha
  have i1 : 1 / x ≤ 1 / 2 ^ e := one_div_le_one_div_of_le pe hx
  have i2 : 1 / 2 / 2 ^ e ≤ 1 / x := by
    refine le_trans (le_of_eq ?_) (one_div_le_one_div_of_le x0 hx'); rw [pow_succ]; field_simp
  have f1 : |φ| ≤ 1 / 8 / 2 ^ e := by
    refine hF.trans ?_
    have := mul_le_mul i1 a1 (Nat.cast_nonneg _) (by positivity)
    rw [show 8 / x * ((a : ℝ) / 2 ^ 20) = 1 / x * a * (8 / 2 ^ 20) by ring]
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 8 / 2 ^ 20)
    refine this.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by norm_num : (15657 : ℝ) * (8 / 2 ^ 20) ≤ 1 / 8) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ e)) |>.trans (le_of_eq (by ring)))
  have f2 : 119 / 2000 / 2 ^ e ≤ |φ| := by
    refine le_trans ?_ hF'
    have := mul_le_mul_of_nonneg_left i2 (by norm_num : (0 : ℝ) ≤ 119 / 1000)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  obtain ⟨n, hn⟩ := exists_int_of_le gx e (by rw [zpow_natCast, abs_of_pos x0]; exact hx)
  obtain ⟨d, hd⟩ : ∃ d, 50 = e + d := Nat.exists_eq_add_of_le he'
  have p4 : (0 : ℝ) < 2 ^ d := by positivity
  have eg : (2 : ℝ) ^ ((e : ℤ) - 52) = 1 / 4 / 2 ^ d := by
    rw [show (e : ℤ) - 52 = -((d + 2 : ℕ) : ℤ) by push_cast; omega, zpow_neg, zpow_natCast, pow_add]; field_simp; norm_num
  rw [eg] at hn
  have ex : Real.pi * x - (Real.pi / 4 + k * Real.pi) = Real.pi * (((n - 2 ^ d - 4 * k * 2 ^ d : ℤ) : ℝ) * (1 / 4 / 2 ^ d)) := by
    rw [hn]; push_cast; field_simp; ring
  rw [show Real.pi * x + φ - (Real.pi / 4 + k * Real.pi) = Real.pi * x - (Real.pi / 4 + k * Real.pi) + φ by ring, ex]
  generalize n - 2 ^ d - 4 * k * 2 ^ d = m
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Int.cast_zero, zero_mul, mul_zero, zero_add]
    refine le_trans (div_le_div_of_nonneg_right (by norm_num) pe.le) f2
  · have m1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have q : 3 / 4 / 2 ^ d ≤ |Real.pi * ((m : ℝ) * (1 / 4 / 2 ^ d))| := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4 / 2 ^ d)]
      refine le_trans (le_of_eq (by ring)) (mul_le_mul hπ.le (mul_le_mul_of_nonneg_right m1 (by positivity)) (by positivity) Real.pi_pos.le)
    have r : 1 / 2 / 2 ^ e ≤ 3 / 4 / (2 : ℝ) ^ d := by
      have : (2 : ℝ) ^ d ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [div_le_div_iff₀ pe p4]; linarith only [this, p4]
    have t := abs_sub_abs_le_abs_sub (Real.pi * ((m : ℝ) * (1 / 4 / 2 ^ d))) (-φ)
    rw [abs_neg, sub_neg_eq_add] at t
    have z : 1 / 2 / (2 : ℝ) ^ e = 8 * (1 / 16 / 2 ^ e) := by ring
    have z1 : 1 / 8 / (2 : ℝ) ^ e = 2 * (1 / 16 / 2 ^ e) := by ring
    have z2 : 15 / 256 / (2 : ℝ) ^ e = 15 / 16 * (1 / 16 / 2 ^ e) := by ring
    have z3 : 0 < 1 / 16 / (2 : ℝ) ^ e := by positivity
    rw [z] at r; rw [z1] at f1; rw [z2]
    linarith only [t, q, r, f1, z3]

end Mathri.Special.Jincpi.F64
