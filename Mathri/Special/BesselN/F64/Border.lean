/-
The borders of the regions, for every order `n ≥ 16`: where the program leaves a region, the theorem of the next one holds.

With `x = xL n Z`, `Z = σ·K(σ)`, `t = θσ` and `θ³ = 2n²`, what the program compares depends on `t` and `σ` only:
* `w³·n²·(5w + 1) = 4·(-t·K)³·(1 - 11Z)/(1 - Z)⁴` for `w = 1 - x²/n²` (`phi_at`);
* `ρ³·n² = 4·(t·K)³/(1 - Z)³` for `ρ = x²/n² - 1` (`rho_at`).
At a fixed `t` they are functions of one variable, bounded on cells of `σ` (`BorderCell`).
-/
module

public import Mathri.Special.BesselN.F64.Exp
public import Mathri.Special.BesselN.F64.Trans
public import Mathri.Special.BesselN.F64.Osc
public import Mathri.Special.BesselN.F64.BorderCell
import Mathri.Special.BesselN.F64.TransCell
import Mathri.Special.BesselN.F64.Cert.TransZ
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Mathri.Special.BesselN.F64.Border

open Mathri.Poly Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm Mathri.Special.BesselN.F64.TransErr
  Mathri.Special.BesselN.F64.TransCell

/-! ## The points of the edges -/

/-- `w` at the point of `σ`, and its bound. -/
theorem at_w {n : ℕ} {σ : ℝ} (hn : 0 < n) (h0 : -129 / 200 ≤ σ) (h1 : σ ≤ 133 / 200) :
    0 < TF.x n σ ∧ |σ * kk σ| < 1 ∧ (n ^ 2 - TF.x n σ ^ 2) * (1 - σ * kk σ) = n ^ 2 * (-2 * (σ * kk σ)) := by
  have z := (Cert.TransZ.ok h0 h1).z
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : zf 100 (0 :: TransData.kZ) σ = σ * kk σ := zf_eq σ
  have x0 : 0 < TF.x n σ := xL_pos n0 z
  have q : TF.x n σ ^ 2 = n ^ 2 * (1 + 2 * zf 100 (0 :: TransData.kZ) σ / (1 - zf 100 (0 :: TransData.kZ) σ)) := xL_sq z
  rw [e] at q z
  refine ⟨x0, z, ?_⟩
  have b : 1 - σ * kk σ ≠ 0 := by have := (abs_lt.1 z).2; exact (by linarith only [this] : 0 < 1 - σ * kk σ).ne'
  rw [q]; field_simp; ring

/-- `D³·(5D + n²)` with `D = n² - x²`: `n⁸·w³·(5w + 1)`. -/
noncomputable def Ph (n : ℕ) (x : ℝ) : ℝ := ((n : ℝ) ^ 2 - x ^ 2) ^ 3 * (5 * ((n : ℝ) ^ 2 - x ^ 2) + n ^ 2)

theorem phi_at {n : ℕ} {σ t : ℝ} (hn : 0 < n) (h0 : -129 / 200 ≤ σ) (h1 : σ ≤ 133 / 200) (ht : t = θn n * σ) :
    Ph n (TF.x n σ) * (1 - σ * kk σ) ^ 4 = n ^ 6 * (4 * -t ^ 3 * kk σ ^ 3 * (1 + 11 * (-σ * kk σ))) := by
  obtain ⟨-, -, h⟩ := at_w hn h0 h1
  have c : t ^ 3 = 2 * n ^ 2 * σ ^ 3 := by rw [ht, mul_pow, θn_cube]
  rw [c, Ph]
  calc _ = ((n ^ 2 - TF.x n σ ^ 2) * (1 - σ * kk σ)) ^ 3 * (5 * ((n ^ 2 - TF.x n σ ^ 2) * (1 - σ * kk σ)) + n ^ 2 * (1 - σ * kk σ)) := by ring
    _ = _ := by rw [h]; ring

theorem rho_at {n : ℕ} {σ t : ℝ} (hn : 0 < n) (h0 : -129 / 200 ≤ σ) (h1 : σ ≤ 133 / 200) (ht : t = θn n * σ) :
    (TF.x n σ ^ 2 - n ^ 2) ^ 3 * (1 - σ * kk σ) ^ 3 = n ^ 4 * (4 * t ^ 3 * kk σ ^ 3) := by
  obtain ⟨-, -, h⟩ := at_w hn h0 h1
  have c : t ^ 3 = 2 * n ^ 2 * σ ^ 3 := by rw [ht, mul_pow, θn_cube]
  rw [c]
  calc _ = (-((n ^ 2 - TF.x n σ ^ 2) * (1 - σ * kk σ))) ^ 3 := by ring
    _ = _ := by rw [h]; ring

/-- `Ph` falls up to `x = n`. -/
private theorem ph_lt {n : ℕ} {x y : ℝ} (x0 : 0 < x) (h : x < y) (hy : y < n) : Ph n y < Ph n x := by
  have a := pow_lt_pow_left₀ h x0.le two_ne_zero
  have b := pow_lt_pow_left₀ hy (x0.trans h).le two_ne_zero
  have c : (0 : ℝ) < n ^ 2 - y ^ 2 := by linarith only [b]
  have n0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  exact mul_lt_mul'' (pow_lt_pow_left₀ (by linarith only [a]) c.le three_ne_zero) (by linarith only [a]) (by positivity) (by linarith only [c, n0])

/-- The form at a point `t < 0`, from the cells. -/
private theorem up_at {n : ℕ} (hn : 16 ≤ n) {t : ℝ} {R C : ℚ} {l h : ℤ} {L : List (ℤ × ℤ × ℤ)} (H : kAll (pUp R C) h l L = true) (hl : l < h) (hh : h ≤ 0)
    (l1 : -645 ≤ l) (hR : 0 ≤ R) (hC : 0 ≤ C) (ht : -t ^ 3 = R) (a : (l : ℝ) ≤ 1000 * (t / θn n)) (b : 1000 * (t / θn n) ≤ h) :
    Ph n (TF.x n (t / θn n)) ≤ n ^ 6 * C := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have l1 : (-645 : ℝ) ≤ l := by exact_mod_cast l1
  have hh : (h : ℝ) ≤ 0 := by exact_mod_cast hh
  have h0 : -129 / 200 ≤ t / θn n := by linarith only [a, l1]
  have h1 : t / θn n ≤ 133 / 200 := by linarith only [b, hh]
  have e := phi_at (n := n) (by omega) h0 h1 (t := t) (by field_simp)
  obtain ⟨-, z, -⟩ := at_w (n := n) (by omega) h0 h1
  obtain ⟨s₀, s₁, k₀, k₁, P, u, v, u', v'⟩ := kAll_ok b L l H hl a
  have q := pUp_ok P hR hC u v u' v'
  have d : 0 < 1 - t / θn n * kk (t / θn n) := by linarith only [(abs_lt.1 z).2]
  rw [ht] at e
  have q := mul_le_mul_of_nonneg_left q (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 6)
  rw [← e, show 1 + -(t / θn n) * kk (t / θn n) = 1 - t / θn n * kk (t / θn n) by ring, ← mul_assoc] at q
  exact le_of_mul_le_mul_right q (by positivity)

private theorem lo_at {n : ℕ} (hn : 16 ≤ n) {t : ℝ} {R C : ℚ} {l h : ℤ} {L : List (ℤ × ℤ × ℤ)} (H : kAll (pLo R C) h l L = true) (hl : l < h) (hh : h ≤ 0)
    (l1 : -645 ≤ l) (hR : 0 ≤ R) (hC : 0 ≤ C) (ht : -t ^ 3 = R) (a : (l : ℝ) ≤ 1000 * (t / θn n)) (b : 1000 * (t / θn n) ≤ h) :
    n ^ 6 * C ≤ Ph n (TF.x n (t / θn n)) := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have l1 : (-645 : ℝ) ≤ l := by exact_mod_cast l1
  have hh : (h : ℝ) ≤ 0 := by exact_mod_cast hh
  have h0 : -129 / 200 ≤ t / θn n := by linarith only [a, l1]
  have h1 : t / θn n ≤ 133 / 200 := by linarith only [b, hh]
  have e := phi_at (n := n) (by omega) h0 h1 (t := t) (by field_simp)
  obtain ⟨-, z, -⟩ := at_w (n := n) (by omega) h0 h1
  obtain ⟨s₀, s₁, k₀, k₁, P, u, v, u', v'⟩ := kAll_ok b L l H hl a
  have q := pLo_ok P hR hC u v u' v'
  have d : 0 < 1 - t / θn n * kk (t / θn n) := by linarith only [(abs_lt.1 z).2]
  rw [ht] at e
  have q := mul_le_mul_of_nonneg_left q (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 6)
  rw [← e, show 1 + -(t / θn n) * kk (t / θn n) = 1 - t / θn n * kk (t / θn n) by ring, ← mul_assoc] at q
  exact le_of_mul_le_mul_right q (by positivity)

private theorem o_at {n : ℕ} (hn : 16 ≤ n) {t : ℝ} {R C : ℚ} {l h : ℤ} {L : List (ℤ × ℤ × ℤ)} (H : kAll (pO R C) h l L = true) (hl : l < h) (l1 : 0 ≤ l)
    (hh : h ≤ 665) (hR : 0 ≤ R) (hC : 0 ≤ C) (ht : t ^ 3 = R) (a : (l : ℝ) ≤ 1000 * (t / θn n)) (b : 1000 * (t / θn n) ≤ h) :
    n ^ 4 * C ≤ (TF.x n (t / θn n) ^ 2 - n ^ 2) ^ 3 := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have l1 : (0 : ℝ) ≤ l := by exact_mod_cast l1
  have hh : (h : ℝ) ≤ 665 := by exact_mod_cast hh
  have h0 : -129 / 200 ≤ t / θn n := by linarith only [a, l1]
  have h1 : t / θn n ≤ 133 / 200 := by linarith only [b, hh]
  have e := rho_at (n := n) (by omega) h0 h1 (t := t) (by field_simp)
  obtain ⟨-, z, -⟩ := at_w (n := n) (by omega) h0 h1
  obtain ⟨s₀, s₁, k₀, k₁, P, u, v, u', v'⟩ := kAll_ok b L l H hl a
  have q := pO_ok P hR hC u v u' v'
  have d : 0 < 1 - t / θn n * kk (t / θn n) := by linarith only [(abs_lt.1 z).2]
  rw [ht] at e
  have q := mul_le_mul_of_nonneg_left q (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
  rw [← e, ← mul_assoc] at q
  exact le_of_mul_le_mul_right q (by positivity)

private theorem sig {n n₀ : ℕ} {r h : ℝ} (hn : 16 ≤ n) (h0 : n₀ ≤ n) (hh : 0 < h) (H : r ^ 12 ≤ h ^ 3 * (2 * (n₀ : ℝ) ^ 2)) : r ^ 4 / θn n ≤ h :=
  sig_le hn h0 hh H

private theorem sig_ge {n n₁ : ℕ} {r h : ℝ} (hn : 16 ≤ n) (h1 : n ≤ n₁) (hh : 0 ≤ h) (H : h ^ 3 * (2 * (n₁ : ℝ) ^ 2) ≤ r ^ 12) : h ≤ r ^ 4 / θn n := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have a : (n : ℝ) ≤ n₁ := by exact_mod_cast h1
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
  rw [le_div_iff₀ p]
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [mul_pow, θn_cube]
  have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2 * h ^ 3)
  calc h ^ 3 * (2 * (n : ℝ) ^ 2) ≤ h ^ 3 * (2 * (n₁ : ℝ) ^ 2) := by linarith only [c]
    _ ≤ r ^ 12 := H
    _ = _ := by ring

private theorem rY_sig {n : ℕ} (hn : 16 ≤ n) : Exp.rY n ^ 4 / θn n ≤ 600 / 1000 := by
  rw [Exp.rY]
  split_ifs with h1 h2 h3
  · exact sig (n₀ := 16) hn (by omega) (by norm_num) (by norm_num)
  · exact sig (n₀ := 17) hn (by omega) (by norm_num) (by norm_num)
  · exact sig (n₀ := 21) hn (by omega) (by norm_num) (by norm_num)
  · exact sig (n₀ := 34) hn (by omega) (by norm_num) (by norm_num)

private theorem xe_pos {n : ℕ} (hn : 16 ≤ n) : 0 < ExpEdge.xe n (Exp.rY n) := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have a := rY_sig hn
  have b : 0 ≤ Exp.rY n ^ 4 / θn n := by positivity
  exact (at_w (n := n) (by omega) (by rw [neg_div (θn n)]; linarith only [a]) (by rw [neg_div (θn n)]; linarith only [b])).1

/-- The edge of `Y` below the turning point. -/
private theorem xe_ph {n : ℕ} (hn : 16 ≤ n) : Ph n (ExpEdge.xe n (Exp.rY n)) ≤ n ^ 6 * (510 : ℚ) := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  rw [ExpEdge.xe, Exp.rY]
  split_ifs with h1 h2 h3
  · have a := sig (n₀ := 16) (r := 37 / 25) (h := 600 / 1000) hn (by omega) (by norm_num) (by norm_num)
    have b := sig_ge (n₁ := 16) (r := 37 / 25) (h := 599 / 1000) hn (by omega) (by norm_num) (by norm_num)
    exact up_at hn e16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring)
      (by rw [neg_div (θn n)]; push_cast; linarith only [a]) (by rw [neg_div (θn n)]; push_cast; linarith only [b])
  · have a := sig (n₀ := 17) (r := 73 / 50) (h := 546 / 1000) hn (by omega) (by norm_num) (by norm_num)
    have b := sig_ge (n₁ := 20) (r := 73 / 50) (h := 489 / 1000) hn (by omega) (by norm_num) (by norm_num)
    exact up_at hn e17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring)
      (by rw [neg_div (θn n)]; push_cast; linarith only [a]) (by rw [neg_div (θn n)]; push_cast; linarith only [b])
  · have a := sig (n₀ := 21) (r := 36 / 25) (h := 449 / 1000) hn (by omega) (by norm_num) (by norm_num)
    have b := sig_ge (n₁ := 33) (r := 36 / 25) (h := 331 / 1000) hn (by omega) (by norm_num) (by norm_num)
    exact up_at hn e21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring)
      (by rw [neg_div (θn n)]; push_cast; linarith only [a]) (by rw [neg_div (θn n)]; push_cast; linarith only [b])
  · have a := sig (n₀ := 34) (r := 139 / 100) (h := 283 / 1000) hn (by omega) (by norm_num) (by norm_num)
    have b : (0 : ℝ) ≤ (139 / 100) ^ 4 / θn n := by positivity
    exact up_at hn e34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring)
      (by rw [neg_div (θn n)]; push_cast; linarith only [a]) (by rw [neg_div (θn n)]; push_cast; linarith only [b])

/-- **Below the transition**: what `exp_y` and `exp_j` ask for. -/
theorem below {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (x0 : 0 < x) (xn : x < n) (h : n ^ 6 * 510 < Ph n x) :
    x ≤ ExpEdge.xe n (Exp.rY n) ∧ gE n x ≤ 1 / 10 := by
  have n0 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · by_contra c
    have a := ph_lt (xe_pos hn) (not_le.1 c) xn
    have b := xe_ph hn
    push_cast at b
    linarith only [a, b, h]
  · have r0 := rE_pos x0 xn
    have w := rE_sq x0 xn
    rw [Ph, ← w] at h
    rw [gE]
    generalize rE n x = r at *
    rw [div_le_iff₀ (by positivity)]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have N0 : (256 : ℝ) ≤ (n : ℝ) ^ 2 := by have := pow_le_pow_left₀ (by norm_num) n0 2; linarith only [this]
    rcases le_total (r ^ 2) (4 / 5 * (n : ℝ) ^ 2) with c | c
    · have a := mul_le_mul_of_nonneg_left (by linarith only [c] : 5 * r ^ 2 + (n : ℝ) ^ 2 ≤ 5 * (n : ℝ) ^ 2) (by positivity : 0 ≤ (r ^ 2) ^ 3)
      have b : (n : ℝ) ^ 2 * (102 * (n : ℝ) ^ 4) < (n : ℝ) ^ 2 * (r ^ 2) ^ 3 := by linarith only [a, h]
      have b := lt_of_mul_lt_mul_left b (by positivity)
      have : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
      linarith only [b, this]
    · have a := pow_le_pow_left₀ (by positivity) c 3
      have b := mul_le_mul_of_nonneg_right N0 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
      have : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
      linarith only [a, b, this]

private theorem top_mem {n : ℕ} (hn : 16 ≤ n) : (0 : ℝ) ≤ Trans.top n / θn n ∧ (Trans.top n : ℝ) / θn n ≤ 133 / 200 ∧
    (n : ℝ) ^ 4 * ((if n = 16 then 2201 else 1737 : ℚ) : ℝ) ≤ (TF.x n (Trans.top n / θn n) ^ 2 - n ^ 2) ^ 3 := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  by_cases h0 : n = 16
  · rw [Trans.top, ite_eq_left (by omega), ite_eq_left h0]
    have a := sig (n₀ := 16) (r := 3 / 2) (h := 633 / 1000) hn (by omega) (by norm_num) (by norm_num)
    have b := sig_ge (n₁ := 16) (r := 3 / 2) (h := 632 / 1000) hn (by omega) (by norm_num) (by norm_num)
    push_cast at a b ⊢
    refine ⟨by linarith only [b], by linarith only [a], ?_⟩
    have q := o_at (t := (3 / 2) ^ 4) hn o16c (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring)
      (by push_cast; linarith only [b]) (by push_cast; linarith only [a])
    push_cast at q ⊢; exact q
  rw [Trans.top, ite_eq_right h0]
  split_ifs with h1 h2
  · have a := sig (n₀ := 16) (r := 3 / 2) (h := 633 / 1000) hn (by omega) (by norm_num) (by norm_num)
    have b := sig_ge (n₁ := 20) (r := 3 / 2) (h := 545 / 1000) hn (by omega) (by norm_num) (by norm_num)
    push_cast at a b ⊢
    refine ⟨by linarith only [b], by linarith only [a], ?_⟩
    have q := o_at (t := (3 / 2) ^ 4) hn o16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring)
      (by push_cast; linarith only [b]) (by push_cast; linarith only [a])
    push_cast at q ⊢; exact q
  · have a := sig (n₀ := 21) (r := 25 / 16) (h := 622 / 1000) hn (by omega) (by norm_num) (by norm_num)
    have b := sig_ge (n₁ := 30) (r := 25 / 16) (h := 489 / 1000) hn (by omega) (by norm_num) (by norm_num)
    push_cast at a b ⊢
    refine ⟨by linarith only [b], by linarith only [a], ?_⟩
    have q := o_at (t := (25 / 16) ^ 4) hn o21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring)
      (by push_cast; linarith only [b]) (by push_cast; linarith only [a])
    push_cast at q ⊢; exact q
  · have a := sig (n₀ := 31) (r := 83 / 50) (h := 611 / 1000) hn (by omega) (by norm_num) (by norm_num)
    have b : (0 : ℝ) ≤ (83 / 50) ^ 4 / θn n := by positivity
    push_cast at a b ⊢
    refine ⟨by linarith only [b], by linarith only [a], ?_⟩
    have q := o_at (t := (83 / 50) ^ 4) hn o31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring)
      (by push_cast; linarith only [b]) (by push_cast; linarith only [a])
    push_cast at q ⊢; exact q

private theorem ev_cont : ∀ p : List ℤ, Continuous (ev p)
  | [] => continuous_const
  | _ :: p => continuous_const.add (continuous_id.mul (ev_cont p))

private theorem x_cont {n : ℕ} : ContinuousOn (fun σ => TF.x n σ) (Set.Icc (-129 / 200) (133 / 200)) := fun σ h => by
  have z := (Cert.TransZ.ok h.1 h.2).z
  have e : zf 100 (0 :: TransData.kZ) = fun σ => σ * kk σ := funext zf_eq
  have k : Continuous kk := (ev_cont _).div_const _
  show ContinuousWithinAt (fun σ => (n : ℝ) * √((1 + zf 100 (0 :: TransData.kZ) σ) / (1 - zf 100 (0 :: TransData.kZ) σ))) _ _
  have d : 1 - zf 100 (0 :: TransData.kZ) σ ≠ 0 := (by linarith only [(abs_lt.1 z).2] : (0 : ℝ) < _).ne'
  rw [e] at d ⊢
  have m : Continuous fun σ => σ * kk σ := continuous_id.mul k
  exact (continuousAt_const.mul ((continuousAt_const.add m.continuousAt).div (continuousAt_const.sub m.continuousAt) d).sqrt).continuousWithinAt

/-- `t = -81/16`. -/
private theorem low_mem {n : ℕ} (hn : 16 ≤ n) : -633 / 1000 ≤ (-81 / 16 : ℝ) / θn n ∧ (-81 / 16 : ℝ) / θn n ≤ 0 ∧
    TF.x n (-81 / 16 / θn n) ≤ n ∧ n ^ 6 * (512 : ℚ) ≤ Ph n (TF.x n (-81 / 16 / θn n)) := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have l0 : -633 / 1000 ≤ (-81 / 16 : ℝ) / θn n := by rw [le_div_iff₀ p]; linarith only [θn_ge hn]
  have l1 : (-81 / 16 : ℝ) / θn n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) p.le
  have b0 : ((-633 : ℤ) : ℝ) ≤ 1000 * ((-81 / 16 : ℝ) / θn n) := by push_cast; linarith only [l0]
  have b1 : 1000 * ((-81 / 16 : ℝ) / θn n) ≤ ((0 : ℤ) : ℝ) := by push_cast; linarith only [l1]
  refine ⟨l0, l1, ?_, lo_at hn low (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring) b0 b1⟩
  obtain ⟨y0, z, w⟩ := at_w (n := n) (by omega) (by linarith only [l0] : -129 / 200 ≤ (-81 / 16 : ℝ) / θn n) (by linarith only [l1])
  obtain ⟨s₀, s₁, k₀, k₁, P, -, -, u, -⟩ := kAll_ok b1 _ _ low (by norm_num) b0
  simp only [pLo, Bool.and_eq_true, decide_eq_true_eq] at P
  have k : (0 : ℝ) ≤ kk (-81 / 16 / θn n) := le_trans (by exact_mod_cast P.1.2) u
  have d : 0 < 1 - -81 / 16 / θn n * kk (-81 / 16 / θn n) := by linarith only [(abs_lt.1 z).2]
  have k := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2) (mul_nonneg (by linarith only [l1] : 0 ≤ -(-81 / 16 / θn n)) k)
  have : 0 ≤ (n : ℝ) ^ 2 - TF.x n (-81 / 16 / θn n) ^ 2 := nonneg_of_mul_nonneg_left (by rw [w]; linarith only [k]) d
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Nat.cast_nonneg n) (by linarith only [this])

/-- **The transition**: `x` is a point of the form. -/
theorem between {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (x0 : 0 < x) (h0 : x < n → Ph n x < n ^ 6 * 512)
    (h1 : (x ^ 2 - n ^ 2) ^ 3 < n ^ 4 * ((if n = 16 then 2201 else 1737 : ℚ) : ℝ)) :
    ∃ t : ℝ, -81 / 16 ≤ t ∧ t ≤ Trans.top n ∧ x = TF.x n (t / θn n) := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  obtain ⟨a0, a1, a2⟩ := top_mem hn
  obtain ⟨l0, l1, y1, L⟩ := low_mem hn
  push_cast at L
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have A : TF.x n (-81 / 16 / θn n) ≤ x := by
    by_contra c
    have c := not_le.1 c
    have h := h0 (c.trans_le y1)
    rcases y1.lt_or_eq with g | g
    · have := ph_lt x0 c g
      linarith only [this, h, L]
    · have a : (0 : ℝ) < (n : ℝ) ^ 6 * 512 := by positivity
      rw [g, Ph, sub_self] at L
      linarith only [L, a]
  have B : x ≤ TF.x n (Trans.top n / θn n) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (at_w (n := n) (by omega) (by linarith only [a0]) a1).1.le ?_
    have := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.1 (h1.trans_le a2)
    linarith only [this]
  obtain ⟨σ, hσ, e⟩ := intermediate_value_Icc (l1.trans a0) ((x_cont (n := n)).mono (Set.Icc_subset_Icc (by linarith only [l0]) a1)) ⟨A, B⟩
  have b := hσ.1
  have c := hσ.2
  rw [div_le_iff₀ p] at b
  rw [le_div_iff₀ p] at c
  exact ⟨σ * θn n, b, c, by rw [mul_div_cancel_right₀ _ p.ne']; exact e.symm⟩

/-- **Above the transition.** -/
theorem above {n : ℕ} {x : ℝ} (h0 : 524 ^ 3 < (x ^ 2 - n ^ 2) ^ 3) (h1 : n ^ 4 * 1736 < (x ^ 2 - n ^ 2) ^ 3) : (n : ℝ) ^ 2 < x ^ 2 ∧ Osc.Reg n x := by
  have a := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.1 h0
  have s0 : 0 < x ^ 2 - (n : ℝ) ^ 2 := by linarith only [a]
  have r0 := Real.sqrt_pos.2 s0
  have r1 := Real.sq_sqrt s0.le
  refine ⟨by linarith only [s0], ?_, ?_⟩
  · rw [uN, div_le_iff₀ r0]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow, r1]; linarith only [a]
  · rw [gN, uN, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow, ← pow_mul (√_), show 3 * 2 = 2 * 3 by rfl, pow_mul (√_), r1]
    have : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
    linarith only [h1, this]

end Mathri.Special.BesselN.F64.Border
