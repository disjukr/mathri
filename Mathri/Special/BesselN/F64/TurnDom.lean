/-
What the region near `x = n` says of `σ`, `Z = σ·K(σ)` and `t` (`dom`): `σ` is in the table of cells, `n` is bounded in `Z` (`InT`), and `t` is not
below the first row for `J`, `-645/128`.
-/
module

public import Mathri.Special.BesselN.F64.Border
public import Mathri.Special.BesselN.F64.TurnDomK
public import Mathri.Special.BesselN.F64.TurnTab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64.TurnDom

open Border TransForm TransErr

private theorem k_at {m : ℚ} {l h : ℤ} {L : List (ℤ × ℤ × ℤ)} (H : kAll (kGe m) h l L = true) (hl : l < h) {σ : ℝ} (h0 : (l : ℝ) ≤ 1000 * σ) (h1 : 1000 * σ ≤ h) :
    (m : ℝ) ≤ kk σ := by
  obtain ⟨_, _, _, _, P, -, -, u, -⟩ := kAll_ok h1 L l H hl h0
  exact ((Rat.cast_le (K := ℝ)).2 (of_decide_eq_true P)).trans u

private theorem lo_pol {u : ℝ} (h : 59928 / 100000 ≤ u) : 1023 / 2 * (1 + u) ^ 4 < 256 * (8 * u ^ 3 * (1 + 11 * u)) := by
  obtain ⟨d, rfl⟩ : ∃ d, u = 59928 / 100000 + d := ⟨u - 59928 / 100000, by ring⟩
  have d0 : 0 ≤ d := by linarith only [h]
  have : 0 ≤ d ^ 4 ∧ 0 ≤ d ^ 3 ∧ 0 ≤ d ^ 2 := ⟨by positivity, by positivity, by positivity⟩
  ring_nf; linarith only [this.1, this.2.1, this.2.2, d0]

private theorem hi_pol {z : ℝ} (h : 5062 / 10000 ≤ z) (h1 : z ≤ 1) : 2201 * (1 - z) ^ 3 < 2048 * z ^ 3 := by
  have a := pow_le_pow_left₀ (by norm_num) h 3
  have b := pow_le_pow_left₀ (by linarith only [h1]) (by linarith only [h] : 1 - z ≤ 4938 / 10000) 3
  norm_num at a b ⊢; linarith only [a, b]

private theorem bern {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 64 / 100) : (1 + y) ^ 4 ≤ 1 + 11 * y := by
  have a := mul_le_mul_of_nonneg_left h1 h0
  have b := mul_le_mul_of_nonneg_left a h0
  have c := mul_le_mul_of_nonneg_left b h0
  linarith only [a, b, c, h0]

theorem kk_pos {σ : ℝ} (h0 : -129 / 200 ≤ σ) (h1 : σ ≤ 133 / 200) : 0 < kk σ := by
  rcases lt_trichotomy σ 0 with h | rfl | h
  · have := kz_mono ⟨h0, h1⟩ (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-129 / 200 : ℝ) (133 / 200)) h
    simp only [zero_mul] at this
    exact pos_of_mul_neg_right this h.le
  · refine lt_of_lt_of_le ?_ (k_at kz0 (by norm_num) (by norm_num) (by norm_num))
    norm_num
  · have := kz_mono (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-129 / 200 : ℝ) (133 / 200)) ⟨h0, h1⟩ h
    simp only [zero_mul] at this
    exact pos_of_mul_pos_right this h.le

theorem dom {n : ℕ} (hn : 16 ≤ n) {x t : ℝ} (t0 : -129 / 200 ≤ t / θn n) (t1 : t / θn n ≤ 133 / 200) (hx : x = TF.x n (t / θn n))
    (h0 : x < n → Ph n x < n ^ 6 * (1023 / 2)) (h1 : (x ^ 2 - n ^ 2) ^ 3 < n ^ 4 * ((if n = 16 then 2201 else 1737 : ℚ) : ℝ)) :
    InT n (t / θn n * kk (t / θn n)) ∧ -640575 / 2 ^ 20 ≤ t / θn n ∧ t / θn n ≤ 663749 / 2 ^ 20 ∧ -(6054 / 10000) ≤ t / θn n * kk (t / θn n) ∧ t / θn n * kk (t / θn n) ≤ 5062 / 10000 ∧
      -(50387 / 10000) ≤ t := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have n16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have n2 : (256 : ℝ) ≤ (n : ℝ) ^ 2 := by have := pow_le_pow_left₀ (by norm_num) n16 2; linarith only [this]
  have ht : t = θn n * (t / θn n) := by field_simp
  have ph := phi_at (n := n) (by omega) t0 t1 ht
  have rh := rho_at (n := n) (by omega) t0 t1 ht
  obtain ⟨x0, z, w⟩ := at_w (n := n) (by omega) t0 t1
  have c : t ^ 3 = 2 * n ^ 2 * (t / θn n) ^ 3 := by rw [div_pow, θn_cube]; field_simp
  rw [← hx] at ph rh x0 w
  have z0 := (abs_lt.1 z).1
  have z1 := (abs_lt.1 z).2
  -- the two bounds in `Z`
  have up : 0 ≤ t / θn n * kk (t / θn n) → (n : ℝ) ^ 2 * (8 * (t / θn n * kk (t / θn n)) ^ 3) ≤ ((if n = 16 then 2201 else 1737 : ℚ) : ℝ) * (1 - t / θn n * kk (t / θn n)) ^ 3 := by
    intro _
    have a := mul_le_mul_of_nonneg_right h1.le (pow_nonneg (by linarith only [z1] : 0 ≤ 1 - t / θn n * kk (t / θn n)) 3)
    rw [rh, c] at a
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (n : ℝ) ^ 4)
    linarith only [a]
  have dn : t / θn n * kk (t / θn n) < 0 → 4 * -t ^ 3 * kk (t / θn n) ^ 3 * (1 + 11 * (-(t / θn n) * kk (t / θn n))) ≤ 1023 / 2 * (1 - t / θn n * kk (t / θn n)) ^ 4 := by
    intro h
    have d : 0 < 1 - t / θn n * kk (t / θn n) := by linarith only [z1]
    have : 0 < (n : ℝ) ^ 2 - x ^ 2 := pos_of_mul_pos_left (by rw [w]; exact mul_pos (by positivity) (by linarith only [h])) d.le
    have xn : x < n := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith only [this])
    have a := mul_le_mul_of_nonneg_right (h0 xn).le (pow_nonneg d.le 4)
    rw [ph] at a
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (n : ℝ) ^ 6)
    linarith only [a]
  have dn' : t / θn n * kk (t / θn n) < 0 → (n : ℝ) ^ 2 * (8 * (-(t / θn n * kk (t / θn n))) ^ 3 * (1 - 11 * (t / θn n * kk (t / θn n)))) ≤
      1023 / 2 * (1 - t / θn n * kk (t / θn n)) ^ 4 := by
    intro h
    have a := dn h
    rw [c] at a
    refine le_trans (le_of_eq ?_) a
    ring
  have S0 : -640575 / 2 ^ 20 ≤ t / θn n := by
    by_contra q
    have q := not_le.1 q
    have m := kz_mono (a := t / θn n) (b := -640575 / 2 ^ 20) ⟨t0, t1⟩ ⟨by norm_num, by norm_num⟩ q
    have k := k_at kl (by norm_num) (σ := -640575 / 2 ^ 20) (by norm_num) (by norm_num)
    push_cast at k
    have u : t / θn n * kk (t / θn n) ≤ -(59928 / 100000) := by
      refine m.le.trans ?_
      linarith only [mul_le_mul_of_nonneg_left k (by norm_num : (0 : ℝ) ≤ 640575 / 2 ^ 20)]
    have a := dn' (by linarith only [u])
    generalize t / θn n * kk (t / θn n) = Z at u a
    have b := lo_pol (u := -Z) (by linarith only [u])
    have e := mul_le_mul_of_nonneg_right n2 (mul_nonneg (pow_nonneg (by linarith only [u] : 0 ≤ -Z) 3) (by linarith only [u] : 0 ≤ 1 - 11 * Z))
    linarith only [a, b, e]
  have S1 : t / θn n ≤ 663749 / 2 ^ 20 := by
    by_contra q
    have q := not_le.1 q
    have m := kz_mono (a := 663749 / 2 ^ 20) (b := t / θn n) ⟨by norm_num, by norm_num⟩ ⟨t0, t1⟩ q
    have k := k_at kh (by norm_num) (σ := 663749 / 2 ^ 20) (by norm_num) (by norm_num)
    push_cast at k
    have u : 5062 / 10000 ≤ t / θn n * kk (t / θn n) := by
      refine le_trans ?_ m.le
      linarith only [mul_le_mul_of_nonneg_left k (by norm_num : (0 : ℝ) ≤ 663749 / 2 ^ 20)]
    have a := up (by linarith only [u])
    generalize t / θn n * kk (t / θn n) = Z at u a z1
    have b := hi_pol u z1.le
    have e := mul_le_mul_of_nonneg_right n2 (pow_nonneg (by linarith only [u] : 0 ≤ Z) 3)
    have f : ((if n = 16 then 2201 else 1737 : ℚ) : ℝ) ≤ 2201 := by split_ifs <;> norm_num
    have g := mul_le_mul_of_nonneg_right f (pow_nonneg (by linarith only [z1] : 0 ≤ 1 - Z) 3)
    linarith only [a, b, e, g]
  have Z0 : -(6054 / 10000) ≤ t / θn n * kk (t / θn n) := by
    by_contra q
    have u := not_le.1 q
    have a := dn' (by linarith only [u])
    generalize t / θn n * kk (t / θn n) = Z at u a
    have b := lo_pol (u := -Z) (by linarith only [u])
    have e := mul_le_mul_of_nonneg_right n2 (mul_nonneg (pow_nonneg (by linarith only [u] : 0 ≤ -Z) 3) (by linarith only [u] : 0 ≤ 1 - 11 * Z))
    linarith only [a, b, e]
  have Z1 : t / θn n * kk (t / θn n) ≤ 5062 / 10000 := by
    by_contra q
    have u := (not_le.1 q).le
    have a := up (by linarith only [u])
    generalize t / θn n * kk (t / θn n) = Z at u a z1
    have b := hi_pol u z1.le
    have e := mul_le_mul_of_nonneg_right n2 (pow_nonneg (by linarith only [u] : 0 ≤ Z) 3)
    have f : ((if n = 16 then 2201 else 1737 : ℚ) : ℝ) ≤ 2201 := by split_ifs <;> norm_num
    have g := mul_le_mul_of_nonneg_right f (pow_nonneg (by linarith only [z1] : 0 ≤ 1 - Z) 3)
    linarith only [a, b, e, g]
  refine ⟨⟨n16, fun h => ?_, fun h => ?_⟩, S0, S1, Z0, Z1, ?_⟩
  · have a := up h
    split_ifs at a with e
    · refine .inl ⟨by exact_mod_cast e, ?_⟩
      have e : (n : ℝ) ^ 2 = 256 := by rw [e]; norm_num
      rw [e] at a; push_cast at a; linarith only [a]
    · exact .inr (by push_cast at a; exact a)
  · rcases h.lt_or_eq with h | h
    · have a := dn' h
      have b : (0 : ℝ) ≤ (1 - t / θn n * kk (t / θn n)) ^ 4 := by positivity
      linarith only [a, b]
    · rw [h]; norm_num
  · by_contra q
    have q := not_le.1 q
    have s0 : t / θn n < 0 := div_neg_of_neg_of_pos (by linarith only [q]) p
    obtain ⟨s₀, s₁, k₀, k₁, P, u, v, u', v'⟩ := kAll_ok (h := 0) (by push_cast; linarith only [s0]) _ _ low (by norm_num) (by push_cast; linarith only [S0])
    have r := pow_lt_pow_left₀ (by linarith only [q] : (50387 / 10000 : ℝ) < -t) (by norm_num) (three_ne_zero)
    rw [pE, Bool.or_eq_true] at P
    have kp : (0 : ℝ) < kk (t / θn n) := by
      rcases P with P | P
      · rw [Bool.and_eq_true] at P
        have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true P.1)
        push_cast at this; linarith only [this, u']
      · by_contra kn
        have kn := not_lt.1 kn
        have k0 : (0 : ℝ) ≤ k₀ := by
          simp only [pLo, Bool.and_eq_true, decide_eq_true_eq] at P; exact_mod_cast P.1.2
        have := pLo_ok P (by norm_num) (by norm_num) u v u' v'
        rw [le_antisymm kn (k0.trans u')] at this; norm_num at this
    have a := dn (mul_neg_of_neg_of_pos s0 kp)
    have k3 : 0 < kk (t / θn n) ^ 3 := by positivity
    have y0 : 0 < -(t / θn n) * kk (t / θn n) := mul_pos (by linarith only [s0]) kp
    have l := mul_lt_mul_of_pos_right r (mul_pos k3 (by linarith only [y0] : 0 < 1 + 11 * (-(t / θn n) * kk (t / θn n))))
    rcases P with P | P
    · rw [Bool.and_eq_true] at P
      have k := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true P.1)
      have k₁ := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true P.2)
      push_cast at k k₁
      have k := pow_le_pow_left₀ (by norm_num) (k.trans u') 3
      have y1 : -(t / θn n) * kk (t / θn n) ≤ 64 / 100 := by
        have := mul_le_mul (by linarith only [S0] : -(t / θn n) ≤ 640575 / 2 ^ 20) (v'.trans k₁) kp.le (by norm_num)
        linarith only [this]
      rw [show t / θn n * kk (t / θn n) = -(-(t / θn n) * kk (t / θn n)) by ring] at a
      generalize -(t / θn n) * kk (t / θn n) = y at a l y0 y1
      have q := bern y0.le y1
      have m := mul_le_mul_of_nonneg_right k (by linarith only [y0] : 0 ≤ 1 + 11 * y)
      norm_num at m l; linarith only [a, l, m, q, y0]
    · have := pLo_ok P (by norm_num) (by norm_num) u v u' v'
      push_cast at this
      linarith only [this, a, l]

end Mathri.Special.BesselN.F64.TurnDom
