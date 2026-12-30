/-
What the checks of the boxes near `x = n` prove: the bounds of a class of orders (`Cls.ok_spec`), those of a piece of `t` (`grp_ok`), and that a box
holds the place (`boxes_ok`).
-/
module

public import Mathri.Special.BesselN.F64.TurnRun
public import Mathri.Special.BesselN.F64.TransErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly (forceN forceN_eq forceZ forceZ_eq)
open TransForm (TF)
open TransErr (θn θn_cube)
open TurnFit

private theorem top_mono {a b : ℕ} (h : a ≤ b) : Trans.top a ≤ Trans.top b := by
  unfold Trans.top
  split_ifs <;> first | omega | norm_num

/-- What a class says of an order `n`, with `y = n^(-1/3)`. -/
structure Cls.At (k : Cls) (n : ℕ) (Y : ℝ) : Prop where
  tl : (k.tl : ℝ) / 2 ^ 20 ≤ θn n
  th : θn n ≤ (k.th : ℝ) / 2 ^ 20
  q : Y ^ 4 ≤ (k.q : ℝ) / 2 ^ 40
  bot : 5308416 ≤ k.bot ∨ 640575 * k.th ≤ k.bot * 2 ^ 20
  top : (Trans.top n : ℝ) * 2 ^ 20 ≤ k.top
  B : k.B ≤ 2 ^ 30

theorem Cls.ok_spec {k : Cls} (H : k.ok = true) {n : ℕ} (h0 : k.n₀ ≤ n) (h1 : n ≤ k.n₁) (n0 : 0 < θn n) {Y : ℝ} (hY : Y ^ 3 * n = 1) : k.At n Y := by
  simp only [Cls.ok, Bool.and_eq_true, Bool.or_eq_true] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, a3⟩, a4⟩, a5⟩, -⟩, a7⟩, a8⟩, -⟩, a10⟩ := H
  have a3 : ((k.tl : ℝ)) ^ 3 ≤ 2 ^ 61 * (k.n₀ : ℝ) ^ 2 := by exact_mod_cast Nat.le_of_ble_eq_true a3
  have a4 : 2 ^ 61 * (k.n₁ : ℝ) ^ 2 ≤ (k.th : ℝ) ^ 3 := by exact_mod_cast Nat.le_of_ble_eq_true a4
  have a5 : (2 : ℝ) ^ 120 ≤ (k.q : ℝ) ^ 3 * (k.n₀ : ℝ) ^ 4 := by exact_mod_cast Nat.le_of_ble_eq_true a5
  have a8 : (Trans.top n : ℝ) * 2 ^ 20 ≤ k.top := by
    have := (mul_le_mul_of_nonneg_right (top_mono h1) (by norm_num : (0 : ℚ) ≤ 2 ^ 20)).trans (of_decide_eq_true a8)
    exact_mod_cast this
  have h0 : (k.n₀ : ℝ) ≤ n := by exact_mod_cast h0
  have h1 : (n : ℝ) ≤ k.n₁ := by exact_mod_cast h1
  have c := θn_cube n
  have z0 : (0 : ℝ) ≤ k.n₀ := Nat.cast_nonneg _
  have e0 := pow_le_pow_left₀ z0 h0 2
  have e1 := pow_le_pow_left₀ (Nat.cast_nonneg n) h1 2
  have e2 := pow_le_pow_left₀ z0 h0 4
  refine ⟨?_, ?_, ?_, a7.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true, a8, Nat.le_of_ble_eq_true a10⟩
  · refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) n0.le ?_
    rw [c, div_pow, div_le_iff₀ (by positivity)]
    norm_num at a3 ⊢; linarith only [a3, e0]
  · refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [c, div_pow, le_div_iff₀ (by positivity)]
    norm_num at a4 ⊢; linarith only [a4, e1]
  · refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have n4 : (0 : ℝ) < (n : ℝ) ^ 4 := by
      rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with h | h
      · rw [← h] at hY; simp at hY
      · positivity
    refine le_of_mul_le_mul_right (a := (n : ℝ) ^ 4) ?_ n4
    have : (Y ^ 4) ^ 3 * (2 ^ 40) ^ 3 * (n : ℝ) ^ 4 = (Y ^ 3 * n) ^ 4 * 2 ^ 120 := by ring
    rw [this, hY, one_pow, one_mul]
    exact a5.trans (mul_le_mul_of_nonneg_left e2 (by positivity))

/-- What a piece of `t` says at a point. -/
structure Grp.At (G : Grp) (r : Mc) (σ θ : ℝ) : Prop where
  rH : r.rH ≤ G.rH
  rP : r.rP ≤ G.rP
  a : 1 / 2 ^ 63 + ((abT₀ r.g r.q).2.2.2.1 : ℝ) / 2 ^ 227 ≤ G.a / 2 ^ 128
  b : 3 / 2 ^ 55 + ((abT₀ r.g r.q).2.2.2.2 : ℝ) / 2 ^ 227 ≤ G.b / 2 ^ 128
  X : (G.X : ℝ) / 2 ^ 20 ≤ θ / TF.S σ
  pl : (G.pl : ℝ) / 2 ^ 40 ≤ cφ σ * TF.S σ / θ
  ph : cφ σ * TF.S σ / θ ≤ (G.ph : ℝ) / 2 ^ 40

private theorem lin {c l h θ : ℝ} (h0 : l ≤ θ) (h1 : θ ≤ h) : min (c * l) (c * h) ≤ c * θ ∧ c * θ ≤ max (c * l) (c * h) := by
  rcases le_total 0 c with k | k
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h0 k), (mul_le_mul_of_nonneg_left h1 k).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h1 k), (mul_le_mul_of_nonpos_left h0 k).trans (le_max_left _ _)⟩

private theorem ulpS {k S G : ℕ} {m : ℕ} (h : m + S / 2 ^ 99 + 1 ≤ G) (e : m = k * 2 ^ 65) : (k : ℝ) / 2 ^ 63 + (S : ℝ) / 2 ^ 227 ≤ G / 2 ^ 128 := by
  have a := ndiv S (2 ^ 99) (by positivity)
  have h : ((m : ℕ) : ℝ) + (S / 2 ^ 99 : ℕ) + 1 ≤ G := by exact_mod_cast h
  rw [e] at h; push_cast at a h
  rw [le_div_iff₀ (by positivity), add_mul, show (S : ℝ) / 2 ^ 227 * 2 ^ 128 = S / 2 ^ 99 by ring, show (k : ℝ) / 2 ^ 63 * 2 ^ 128 = k * 2 ^ 65 by ring]
  linarith only [a, h]

theorem grp_ok {tab : List Mc} {a c : ℤ} {k : Cls} {G : Grp} (H : grpOK tab a c (k, G) = true) {r : Mc} (hr : r ∈ tab) {σ θ : ℝ} (hc : r.c.Good σ) (S0 : 0 < TF.S σ)
    (s0 : (r.c.s₀ : ℝ) / 2 ^ 20 ≤ σ) (s1 : σ ≤ (r.c.s₁ : ℝ) / 2 ^ 20) (θ0 : 0 < θ) (t0 : (k.tl : ℝ) / 2 ^ 20 ≤ θ) (t1 : θ ≤ (k.th : ℝ) / 2 ^ 20)
    (ha : (a : ℝ) / 2 ^ 20 ≤ σ * θ) (hc' : σ * θ ≤ (c : ℝ) / 2 ^ 20) : G.At r σ θ := by
  have H := List.all_eq_true.1 H r hr
  simp only [Bool.or_eq_true] at H
  have p20 : (0 : ℝ) < 2 ^ 20 := by positivity
  rw [div_le_iff₀ p20] at s0 t0 ha
  rw [le_div_iff₀ p20] at s1 t1 hc'
  rcases H with H | H
  · exfalso
    simp only [Mc.far, Bool.or_eq_true, decide_eq_true_eq] at H
    rcases H with H | H
    · have H : max ((r.c.s₁ : ℝ) * k.tl) (r.c.s₁ * k.th) < a * 2 ^ 20 := by exact_mod_cast H
      have u := (lin (c := (r.c.s₁ : ℝ)) t0 t1).2
      have v := mul_le_mul_of_nonneg_right s1 (mul_pos θ0 p20).le
      linarith only [H, u, v, mul_le_mul_of_nonneg_right ha p20.le]
    · have H : (c : ℝ) * 2 ^ 20 < min ((r.c.s₀ : ℝ) * k.tl) (r.c.s₀ * k.th) := by exact_mod_cast H
      have u := (lin (c := (r.c.s₀ : ℝ)) t0 t1).1
      have v := mul_le_mul_of_nonneg_right s0 (mul_pos θ0 p20).le
      linarith only [H, u, v, mul_le_mul_of_nonneg_right hc' p20.le]
  · simp only [Mc.within, Bool.and_eq_true, decide_eq_true_eq] at H
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := H
    have q0 := hc.s0
    have q1 := hc.s1
    have w0 := hc.c0
    have w1 := hc.c1
    rw [div_le_iff₀ p20] at q0 w0
    rw [le_div_iff₀ p20] at q1 w1
    have K := corner w0 w1 q0 q1
    have e : cφ σ * 2 ^ 20 * (TF.S σ * 2 ^ 20) * 2 ^ 20 = cφ σ * TF.S σ / θ * (θ * 2 ^ 20) * 2 ^ 40 := by field_simp
    refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, ?_, ?_, ?_, ?_, ?_⟩
    · have := ulpS (k := 1) (Nat.le_of_ble_eq_true h3) (by norm_num); push_cast at this; exact this
    · have := ulpS (k := 768) (m := 3 * 2 ^ 73) (Nat.le_of_ble_eq_true h4) (by norm_num); push_cast at this
      exact le_trans (add_le_add (by norm_num) le_rfl) this
    · have h5 : (G.X : ℝ) * r.c.Sh ≤ k.tl * 2 ^ 20 := by exact_mod_cast h5
      rw [div_le_div_iff₀ p20 S0]
      have := mul_le_mul_of_nonneg_left q1 (Nat.cast_nonneg (α := ℝ) G.X)
      have p := mul_le_mul_of_nonneg_right t0 p20.le
      refine le_of_mul_le_mul_right ?_ p20
      linarith only [h5, this, p]
    · have h6 : max ((G.pl : ℝ) * k.tl) (G.pl * k.th) ≤
          min (min ((r.c.cl : ℝ) * r.c.Sl) (r.c.cl * r.c.Sh)) (min (r.c.ch * r.c.Sl) (r.c.ch * r.c.Sh)) * 2 ^ 20 := by exact_mod_cast h6
      have u := (lin (c := (G.pl : ℝ)) t0 t1).2
      rw [div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ (mul_pos θ0 p20)
      linarith only [h6, u, e, mul_le_mul_of_nonneg_right K.1 p20.le]
    · have h7 : max (max ((r.c.cl : ℝ) * r.c.Sl) (r.c.cl * r.c.Sh)) (max (r.c.ch * r.c.Sl) (r.c.ch * r.c.Sh)) * 2 ^ 20 ≤
          min ((G.ph : ℝ) * k.tl) (G.ph * k.th) := by exact_mod_cast h7
      have u := (lin (c := (G.ph : ℝ)) t0 t1).1
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ (mul_pos θ0 p20)
      linarith only [h7, u, e, mul_le_mul_of_nonneg_right K.2 p20.le]

/-- The box of a place. -/
theorem boxes_ok {b : Bool} {ρ f fd L : ℕ} {C : AirC} {p s : ℤ} {gs : List (Cls × Grp)} {w : ℝ} : ∀ {m : ℕ} {w₀ : ℤ}, boxes b ρ f fd L C p s gs m w₀ = true → 0 < m →
    (w₀ : ℝ) - 1 / 2 ^ 18 ≤ w → w ≤ (w₀ + m * s : ℤ) + 1 / 2 ^ 18 → ∃ w₁ : ℤ, boxOK b ρ f fd L C p w₁ s gs = true ∧ (w₁ : ℝ) - 1 / 2 ^ 18 ≤ w ∧ w ≤ (w₁ + s : ℤ) + 1 / 2 ^ 18
  | 0, _, _, h, _, _ => absurd h (lt_irrefl 0)
  | m + 1, w₀, H, _, h0, h1 => by
    have p18 : (0 : ℝ) ≤ 1 / 2 ^ 18 := by positivity
    rw [boxes, forceZ_eq, Bool.and_eq_true] at H
    rcases le_total w (w₀ + s : ℤ) with k | k
    · exact ⟨w₀, H.1, h0, by linarith only [k, p18]⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨w₀, H.1, h0, h1.trans (le_of_eq (by push_cast; ring))⟩
      · exact boxes_ok H.2 hm (by linarith only [k, p18]) (h1.trans (le_of_eq (by push_cast; ring)))

end Mathri.Special.BesselN.F64
