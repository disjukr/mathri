/-
The Wronskian of two solutions, and what one says of the other from `x = n` on: with `P` and `p` of the bounds of `φ` and `x`

    |G_n| ≤ P·|F_n| + p·|x·F_n'|

(`cross`), also at the extrema of `F_n` near `x = n`. The energies of both are at most `w`, the Wronskian of them is `w`.
-/
module

public import Mathri.Special.BesselN.Rec
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Special.BesselJ

/-- `x·(f₁·g₀ - f₀·g₁) = w`. -/
def Wr (w : ℝ) (f₀ f₁ g₀ g₁ : ℝ → ℝ) : Prop := ∀ x, 0 < x → x * (f₁ x * g₀ x - f₀ x * g₁ x) = w

theorem wr_n {w : ℝ} {f₀ f₁ g₀ g₁ : ℝ → ℝ} (h : Wr w f₀ f₁ g₀ g₁) {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, x * (sN f₀ f₁ (n + 1) x * sN g₀ g₁ n x - sN f₀ f₁ n x * sN g₀ g₁ (n + 1) x) = w
  | 0 => h x hx
  | n + 1 => by
    rw [← wr_n h hx n, sN_rec, sN_rec]; ring

/-- The Wronskian with the derivatives. -/
theorem wr_d {w : ℝ} {f₀ f₁ g₀ g₁ : ℝ → ℝ} (h : Wr w f₀ f₁ g₀ g₁) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    sN f₀ f₁ n x * dN g₀ g₁ n x - dN f₀ f₁ n x * sN g₀ g₁ n x = w := by
  rw [← wr_n h hx n, dN, dN]; ring

/-- `2w(F, G)` against the energies. `h ≥ x²/(2R^(3/2))`, `f ≤ φ`. -/
theorem cross_num {w F D G K r a φ h f P : ℝ} (hw : 0 < w) (hr : 0 < r) (hW : |F * K - D * G| = w)
    (e1 : r * ((D + a * F) ^ 2 / r ^ 2 + φ * F ^ 2) ≤ w) (e2 : r * ((K + a * G) ^ 2 / r ^ 2 + φ * G ^ 2) ≤ w)
    (ha : 0 ≤ a) (hh : a ≤ h * r) (f0 : 0 < f) (hf : f ≤ φ) (h1 : 2 * h ≤ f * P)
    (h2 : (P * h + 1) ^ 2 ≤ (P ^ 2 + 1) * (h ^ 2 + f)) :
    |G| ≤ P * |F| + 2 / (f * r) * |D| ∧ r * (F ^ 2 + G ^ 2) ≤ 2 * w / f := by
  set q := r * (F ^ 2 + G ^ 2) with hq
  set T := F * (D + a * F) + G * (K + a * G) with hT
  have q0 : 0 ≤ q := by positivity
  have h0 : 0 ≤ h := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hr
    linarith only [this, ha, hh]
  set S := (D + a * F) ^ 2 + (K + a * G) ^ 2 with hS
  have eS : S / r + φ * q ≤ 2 * w := by
    have : S / r + φ * q = r * ((D + a * F) ^ 2 / r ^ 2 + φ * F ^ 2) + r * ((K + a * G) ^ 2 / r ^ 2 + φ * G ^ 2) := by
      rw [hS, hq]; field_simp; ring
    linarith only [this, e1, e2]
  have S0 : 0 ≤ S / r := by positivity
  have fq : f * q ≤ φ * q := mul_le_mul_of_nonneg_right hf q0
  have qb : q ≤ 2 * w / f := by rw [le_div_iff₀ f0]; linarith only [eS, S0, fq]
  refine ⟨?_, qb⟩
  -- Lagrange
  have L : T ^ 2 + w ^ 2 = (F ^ 2 + G ^ 2) * S := by rw [← hW, sq_abs, hT, hS]; ring
  have L1 : T ^ 2 + w ^ 2 ≤ q * (2 * w - f * q) := by
    rw [L, show (F ^ 2 + G ^ 2) * S = q * (S / r) by rw [hq]; field_simp]
    exact mul_le_mul_of_nonneg_left (by linarith only [eS, fq]) q0
  -- `|T| ≤ P·w - h·q`
  have hq2 : h * q ≤ P * w := by
    have := mul_le_mul_of_nonneg_left qb h0
    refine this.trans ?_
    rw [mul_div_assoc', div_le_iff₀ f0]
    have := mul_le_mul_of_nonneg_right h1 hw.le
    linarith only [this]
  have L2 : T ^ 2 ≤ (P * w - h * q) ^ 2 := by
    have k0 : 0 < P ^ 2 + 1 := by positivity
    have k1 := mul_nonneg (sub_nonneg.2 h2) (sq_nonneg q)
    have k2 : 0 ≤ (P ^ 2 + 1) * ((P * w - h * q) ^ 2 - (q * (2 * w - f * q) - w ^ 2)) := by
      have := sq_nonneg ((P ^ 2 + 1) * w - (P * h + 1) * q)
      linarith only [k1, this]
    have k3 := nonneg_of_mul_nonneg_right k2 k0
    linarith only [k3, L1]
  have L3 := sq_le_sq.1 L2
  rw [abs_of_nonneg (sub_nonneg.2 hq2)] at L3
  -- `F·D + G·K = T - a(F² + G²)`
  have M : |F * D + G * K| ≤ P * w := by
    have e : F * D + G * K = T - a * (F ^ 2 + G ^ 2) := by rw [hT]; ring
    have m0 : 0 ≤ a * (F ^ 2 + G ^ 2) := by positivity
    have m1 : a * (F ^ 2 + G ^ 2) ≤ h * q := by
      have := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ F ^ 2 + G ^ 2)
      rw [hq]; linarith only [this]
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg m0]; linarith only [L3, m1]
  have pb : F ^ 2 + G ^ 2 ≤ 2 / (f * r) * w := by
    rw [show 2 / (f * r) * w = 2 * w / f / r by field_simp, le_div_iff₀ hr]; linarith only [qb, hq]
  have e : (F * K - D * G) * G = F * (F * D + G * K) - D * (F ^ 2 + G ^ 2) := by ring
  have b : w * |G| ≤ |F| * (P * w) + |D| * (2 / (f * r) * w) := by
    rw [← hW, ← abs_mul, e, hW]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left M (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ F ^ 2 + G ^ 2)]; exact mul_le_mul_of_nonneg_left pb (abs_nonneg _)
  refine le_of_mul_le_mul_left ?_ hw
  linarith only [b]

/-- `|G_n| ≤ P·|F_n| + p·|x·F_n'|`, and the size of both, for bounds `f ≤ φ`, `x² ≤ 2h·R^(3/2)`. -/
theorem cross {w : ℝ} {f₀ f₁ g₀ g₁ : ℝ → ℝ} (hw : 0 < w) {n : ℕ} {c x : ℝ}
    (hW : |sN f₀ f₁ n x * dN g₀ g₁ n x - dN f₀ f₁ n x * sN g₀ g₁ n x| = w)
    (hR : 0 < x ^ 2 - (n : ℝ) ^ 2 + c)
    (e1 : en (n ^ 2) c x (sN f₀ f₁ n x) (dN f₀ f₁ n x) ≤ w) (e2 : en (n ^ 2) c x (sN g₀ g₁ n x) (dN g₀ g₁ n x) ≤ w)
    {t f P : ℝ} (hh : x ^ 2 ≤ 2 * t * ((x ^ 2 - (n : ℝ) ^ 2 + c) * √(x ^ 2 - (n : ℝ) ^ 2 + c))) (f0 : 0 < f)
    (hf : f ≤ ph (n ^ 2) c (x ^ 2)) (h1 : 2 * t ≤ f * P) (h2 : (P * t + 1) ^ 2 ≤ (P ^ 2 + 1) * (t ^ 2 + f)) :
    |sN g₀ g₁ n x| ≤ P * |sN f₀ f₁ n x| + 2 / (f * √(x ^ 2 - (n : ℝ) ^ 2 + c)) * |dN f₀ f₁ n x| ∧
      √(x ^ 2 - (n : ℝ) ^ 2 + c) * (sN f₀ f₁ n x ^ 2 + sN g₀ g₁ n x ^ 2) ≤ 2 * w / f := by
  have s2 : √(x ^ 2 - (n : ℝ) ^ 2 + c) ^ 2 = x ^ 2 - (n : ℝ) ^ 2 + c := Real.sq_sqrt hR.le
  refine cross_num hw (Real.sqrt_pos.2 hR) hW (a := x ^ 2 / (2 * (x ^ 2 - (n : ℝ) ^ 2 + c))) ?_ ?_ (by positivity) ?_ f0 hf h1 h2
  · rw [s2]; exact e1
  · rw [s2]; exact e2
  · rw [div_le_iff₀ (by positivity)]; linarith only [hh]

/-! ## The number `c` of a large order -/

/-- `c³ = 4·n⁴`. -/
noncomputable def cA (n : ℕ) : ℝ := (4 * (n : ℝ) ^ 4) ^ (1 / 3 : ℝ)

theorem cA_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cA n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold cA; positivity

theorem cA_cube (n : ℕ) : cA n ^ 3 = 4 * (n : ℝ) ^ 4 := by
  rw [cA, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- `c ≤ k·n²` where `4 ≤ k³·n²`. -/
theorem cA_le {n : ℕ} {k : ℝ} (hk : 0 ≤ k) (h : 4 ≤ k ^ 3 * (n : ℝ) ^ 2) : cA n ≤ k * (n : ℝ) ^ 2 := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [cA_cube]
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
  linarith only [this]

theorem le_cA {n : ℕ} {k : ℝ} (hn : 1 ≤ n) (h : k ^ 3 ≤ 4 * (n : ℝ) ^ 4) : k ≤ cA n := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (cA_pos hn).le ?_
  rw [cA_cube]; exact h

theorem adm_A {n : ℕ} (hn : 2 ≤ n) : Adm ((n : ℝ) ^ 2) (cA n) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by have := pow_le_pow_left₀ (by norm_num) h2 2; linarith only [this]
  have c0 := cA_pos (by omega : 1 ≤ n)
  have c1 : cA n ≤ 1 * (n : ℝ) ^ 2 := cA_le zero_le_one (by linarith only [h4])
  have c3 := cA_cube n
  have c2 : 3 / 2 * (n : ℝ) ^ 2 ≤ cA n ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [← pow_mul, mul_comm 2 3, pow_mul, c3]
    have := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 6)
    have p : (0 : ℝ) ≤ (n : ℝ) ^ 8 := by positivity
    linarith only [this, p]
  refine ⟨by positivity, (le_cA (by omega) ?_), by linarith only [c2, c0], ?_⟩
  · have : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by have := sub_nonneg.2 (h4.trans' (by norm_num : (1 : ℝ) ≤ 4)); positivity
    linarith only [this, h4]
  · have := mul_le_mul_of_nonneg_right c1 c0.le
    have p : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
    have p1 : 0 ≤ (n : ℝ) ^ 2 * cA n := by positivity
    rw [c3]; linarith only [this, p, p1]

/-- `c = n²`: then `R = x²`. -/
theorem adm_x (n : ℕ) (hn : 1 ≤ n) : Adm ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  have a := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
  have b := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
  exact ⟨by positivity, by linarith only [h1], by linarith only [a, h1], by linarith only [b, (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)]⟩

/-- `x² ≤ 2t·R^(3/2)` from `x = n` on, if so at `x = n`. -/
theorem h_le {N c X : ℝ} (hc : 0 < c) (hcN : c ≤ N) (hX : N ≤ X) (h : c ^ 3 = 4 * N ^ 2) :
    X ≤ 2 * (1 / 4) * ((X - N + c) * √(X - N + c)) := by
  have hR : 0 < X - N + c := by linarith only [hc, hX]
  have hN : 0 < N := hc.trans_le hcN
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  have hY : 0 ≤ X - N := sub_nonneg.2 hX
  have c4 : 4 ≤ c := by
    have a := mul_le_mul hcN hcN hc.le hN.le
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < c ^ 2)
    linarith only [a, h]
  have c2 : 8 / 3 * N ≤ c ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [← pow_mul, mul_comm 2 3, pow_mul, h]
    have := mul_le_mul_of_nonneg_right (c4.trans hcN) (by positivity : 0 ≤ N ^ 3)
    linarith only [this, (by positivity : 0 ≤ N ^ 3)]
  have e : (2 * (1 / 4) * ((X - N + c) * √(X - N + c))) ^ 2 = 1 / 4 * (X - N + c) ^ 3 := by
    have := Real.sq_sqrt hR.le
    calc _ = 1 / 4 * (X - N + c) ^ 2 * √(X - N + c) ^ 2 := by ring
      _ = _ := by rw [this]; ring
  rw [e]
  have a := mul_nonneg (sub_nonneg.2 c2) hY
  have b := mul_nonneg (sub_nonneg.2 c4) (sq_nonneg (X - N))
  have d := pow_nonneg hY 3
  have k : (X - N + c) ^ 3 - 4 * X ^ 2 = (X - N) ^ 3 + 3 * ((c - 4) * (X - N) ^ 2) + 8 * (X - N) ^ 2 +
    3 * ((c ^ 2 - 8 / 3 * N) * (X - N)) + (c ^ 3 - 4 * N ^ 2) := by ring
  rw [h, sub_self] at k
  linarith only [a, b, d, k, sq_nonneg (X - N)]

end Mathri.Special.BesselN
