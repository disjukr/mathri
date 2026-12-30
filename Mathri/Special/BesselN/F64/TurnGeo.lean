/-
A point near `x = n` as the program sees it (`Geo`): with `Y = n^(-1/3)`, `σ` and `Z = σ·K(σ)`, `S = x² - n²` and `X = κ'(1 - Z)/(2K)`, what the parts of the
program compute is `S·Y⁴·X = T' = t·(1 + η)`, and `T'·Y² = κ'·σ`; and the sizes of all of them.
-/
module

public import Mathri.Special.BesselN.F64.TurnDom
public import Mathri.Special.BesselN.F64.TurnTabData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64
open Border (kk Ph)
open TransForm (TF)
open TransErr (θn θn_cube θn_ge)

private theorem κ'_pos : 0 < κ' := lt_of_lt_of_le (by norm_num) κ'_ge

private theorem kap_cube : |κ' ^ 3 - 2| ≤ 1 / 2 ^ 96 := by
  have h : |((kap : ℚ) / 2 ^ 100) ^ 3 - 2| ≤ 1 / 2 ^ 96 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 h
  push_cast at this; exact this

/-- `x³ ≤ y³`. -/
private theorem cube_le {x y : ℝ} (h : x ^ 3 ≤ y ^ 3) : x ≤ y := (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.1 h

private theorem top_le {n : ℕ} (hn : 16 ≤ n) : (Trans.top n : ℝ) ≤ 133 / 200 * θn n := by
  have n16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have a := pow_le_pow_left₀ (by norm_num) n16 2
  refine cube_le ?_
  rw [mul_pow, θn_cube]
  unfold Trans.top
  split_ifs with h1 h2
  · push_cast; norm_num at a ⊢; linarith only [a]
  · have a := pow_le_pow_left₀ (by norm_num) (show (21 : ℝ) ≤ n by exact_mod_cast (by omega : 21 ≤ n)) 2
    push_cast; norm_num at a ⊢; linarith only [a]
  · have a := pow_le_pow_left₀ (by norm_num) (show (31 : ℝ) ≤ n by exact_mod_cast (by omega : 31 ≤ n)) 2
    push_cast; norm_num at a ⊢; linarith only [a]

structure Geo (n : ℕ) (x Y σ : ℝ) : Prop where
  in_t : InT n (σ * kk σ)
  s0 : -640575 / 2 ^ 20 ≤ σ
  s1 : σ ≤ 663749 / 2 ^ 20
  z0 : -(6054 / 10000) ≤ σ * kk σ
  z1 : σ * kk σ ≤ 5062 / 10000
  t0 : -(50387 / 10000) ≤ θn n * σ
  t1 : θn n * σ ≤ 76 / 10
  t2 : θn n * σ ≤ Trans.top n
  xe : x = TF.x n σ
  k0 : 0 < kk σ
  y0 : 1 / 1300 ≤ Y
  y1 : Y ≤ 2 / 5
  x_hi : x ≤ 2 * n
  x_lo : n ≤ 5 / 2 * x
  s4 : |(x ^ 2 - n ^ 2) * Y ^ 4| ≤ 14
  prod : (x ^ 2 - n ^ 2) * Y ^ 4 * (κ' * (1 - σ * kk σ) / (2 * kk σ)) * Y ^ 2 = κ' * σ
  near : |(x ^ 2 - n ^ 2) * Y ^ 4 * (κ' * (1 - σ * kk σ) / (2 * kk σ)) - θn n * σ| ≤ |θn n * σ| / 2 ^ 96
  th2 : 1 / θn n ^ 2 = Y ^ 4 * (θn n * Y ^ 2) / 2
  thY : |θn n * Y ^ 2 - κ'| ≤ 1 / 2 ^ 96

theorem geo {n : ℕ} (hn : 16 ≤ n) (hn1 : n ≤ 2 ^ 31) {x t Y : ℝ} (tl : -81 / 16 ≤ t) (tt : t ≤ Trans.top n) (hx : x = TF.x n (t / θn n)) (Y0 : 0 < Y) (hY : Y ^ 3 * n = 1)
    (h0 : x < n → Ph n x < n ^ 6 * (1023 / 2)) (h1 : (x ^ 2 - n ^ 2) ^ 3 < n ^ 4 * ((if n = 16 then 2201 else 1737 : ℚ) : ℝ)) : Geo n x Y (t / θn n) := by
  have g8 := θn_ge hn
  have p : 0 < θn n := by linarith only [g8]
  have n16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith only [n16]
  have nh : (n : ℝ) ≤ 2147483648 := by exact_mod_cast hn1
  have a1 : t / θn n ≤ 133 / 200 := by rw [div_le_iff₀ p]; exact tt.trans (top_le hn)
  have a0 : -129 / 200 ≤ t / θn n := by rw [le_div_iff₀ p]; linarith only [tl, g8]
  obtain ⟨it, s0, s1, z0, z1, t0⟩ := TurnDom.dom hn a0 a1 hx h0 h1
  obtain ⟨x0, z, w⟩ := Border.at_w (n := n) (by omega) a0 a1
  rw [← hx] at x0 w
  have T7 : (Trans.top n : ℝ) ≤ 76 / 10 := by
    have : Trans.top n ≤ 76 / 10 := by unfold Trans.top; split_ifs <;> norm_num
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; exact this
  have ht : θn n * (t / θn n) = t := by field_simp
  have k0 : 0 < kk (t / θn n) := TurnDom.kk_pos a0 a1
  have d : 0 < 1 - t / θn n * kk (t / θn n) := by linarith only [z1]
  have thY3 : (θn n * Y ^ 2) ^ 3 = 2 := by
    calc _ = θn n ^ 3 * (Y ^ 3) ^ 2 := by ring
      _ = 2 * (Y ^ 3 * n) ^ 2 := by rw [θn_cube]; ring
      _ = 2 := by rw [hY]; norm_num
  have q0 : 0 < θn n * Y ^ 2 := by positivity
  have thY : |θn n * Y ^ 2 - κ'| ≤ 1 / 2 ^ 96 := by
    have e : (θn n * Y ^ 2 - κ') * ((θn n * Y ^ 2) ^ 2 + θn n * Y ^ 2 * κ' + κ' ^ 2) = 2 - κ' ^ 3 := by rw [← thY3]; ring
    have k := κ'_ge
    have k1 : 1 ≤ κ' := le_trans (by norm_num) k
    have c : 1 ≤ (θn n * Y ^ 2) ^ 2 + θn n * Y ^ 2 * κ' + κ' ^ 2 := by
      have := mul_le_mul k1 k1 (by norm_num) (by linarith only [k1]); have := mul_pos q0 κ'_pos
      linarith only [sq_nonneg (θn n * Y ^ 2), this, ‹1 * 1 ≤ κ' * κ'›]
    have := congrArg abs e
    rw [abs_mul, abs_of_pos (show 0 < (θn n * Y ^ 2) ^ 2 + θn n * Y ^ 2 * κ' + κ' ^ 2 by linarith only [c]), abs_sub_comm 2] at this
    exact (le_mul_of_one_le_right (abs_nonneg _) c).trans (this.le.trans kap_cube)
  have S : (x ^ 2 - n ^ 2) * (1 - t / θn n * kk (t / θn n)) = n ^ 2 * (2 * (t / θn n * kk (t / θn n))) := by linarith only [w]
  have Y6 : (n : ℝ) ^ 2 * Y ^ 6 = 1 := by calc _ = (Y ^ 3 * n) ^ 2 := by ring
                                            _ = 1 := by rw [hY]; norm_num
  have prod : (x ^ 2 - n ^ 2) * Y ^ 4 * (κ' * (1 - t / θn n * kk (t / θn n)) / (2 * kk (t / θn n))) * Y ^ 2 = κ' * (t / θn n) := by
    calc _ = (x ^ 2 - n ^ 2) * (1 - t / θn n * kk (t / θn n)) * Y ^ 6 * κ' / (2 * kk (t / θn n)) := by ring
      _ = (n ^ 2 * Y ^ 6) * (κ' * (t / θn n)) * (kk (t / θn n) / kk (t / θn n)) := by rw [S]; ring
      _ = _ := by rw [Y6, div_self k0.ne']; ring
  have Y2 : 0 < Y ^ 2 := by positivity
  refine ⟨it, s0, s1, z0, z1, by rw [ht]; exact t0, by rw [ht]; exact tt.trans T7, by rw [ht]; exact tt, hx, k0, ?_, ?_, ?_, ?_, ?_, prod, ?_, ?_, thY⟩
  · refine cube_le (le_of_mul_le_mul_right ?_ n0)
    rw [hY]; norm_num; linarith only [nh]
  · refine cube_le (le_of_mul_le_mul_right ?_ n0)
    rw [hY]; norm_num; linarith only [n16]
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (le_of_mul_le_mul_right ?_ d)
    have := mul_le_mul_of_nonneg_left z1 (sq_nonneg (n : ℝ))
    linarith only [S, this, sq_nonneg (n : ℝ)]
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (le_of_mul_le_mul_right ?_ d)
    have := mul_le_mul_of_nonneg_left z0 (sq_nonneg (n : ℝ))
    linarith only [S, this, sq_nonneg (n : ℝ)]
  · have e : ((x ^ 2 - n ^ 2) * Y ^ 4) ^ 3 * n ^ 4 = (x ^ 2 - n ^ 2) ^ 3 := by
      calc _ = (x ^ 2 - n ^ 2) ^ 3 * (Y ^ 3 * n) ^ 4 := by ring
        _ = _ := by rw [hY]; ring
    have n4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    have f : ((if n = 16 then 2201 else 1737 : ℚ) : ℝ) ≤ 2201 := by split_ifs <;> norm_num
    rw [abs_le]
    constructor
    · refine cube_le (le_of_mul_le_mul_right ?_ n4)
      rw [e]
      rcases lt_or_ge x n with h | h
      · have H := h0 h
        have D0 : 0 < (n : ℝ) ^ 2 - x ^ 2 := by linarith only [pow_lt_pow_left₀ h x0.le two_ne_zero]
        rw [Ph] at H
        have D3 := pow_pos D0 3
        have : ((n : ℝ) ^ 2 - x ^ 2) ^ 3 * n ^ 2 ≤ (n ^ 4 * (1023 / 2)) * n ^ 2 := by
          linarith only [H, mul_nonneg D3.le D0.le]
        have := le_of_mul_le_mul_right this (by positivity)
        linarith only [this, n4]
      · have : 0 ≤ x ^ 2 - (n : ℝ) ^ 2 := by linarith only [pow_le_pow_left₀ n0.le h 2]
        have := pow_nonneg this 3
        linarith only [this, n4]
    · refine cube_le (le_of_mul_le_mul_right ?_ n4)
      rw [e]
      linarith only [h1, mul_le_mul_of_nonneg_left f n4.le, n4]
  · -- `κ'σ` against `θσ·Y²`
    generalize (x ^ 2 - n ^ 2) * Y ^ 4 * (κ' * (1 - t / θn n * kk (t / θn n)) / (2 * kk (t / θn n))) = P at prod
    have e : (P - θn n * (t / θn n)) * (θn n * Y ^ 2) = θn n * (t / θn n) * (κ' - θn n * Y ^ 2) := by linear_combination θn n * prod
    have c : 1 ≤ θn n * Y ^ 2 := cube_le (by rw [thY3]; norm_num)
    have := congrArg abs e
    rw [abs_mul (P - _), abs_mul (θn n * (t / θn n)), abs_of_pos q0, abs_sub_comm κ'] at this
    refine (le_mul_of_one_le_right (abs_nonneg _) c).trans (this.le.trans ?_)
    have := mul_le_mul_of_nonneg_left thY (abs_nonneg (θn n * (t / θn n)))
    linarith only [this]
  · rw [div_eq_iff (by positivity)]
    linear_combination (-(1 / 2 : ℝ)) * thY3

/-- The cells `L` of the sign `g` go from `l` to `h` with no gap. -/
private def chain (g : ℕ) (h : ℤ) : ℤ → List Mc → Bool
  | l, [] => decide (h ≤ l)
  | l, c :: L => Nat.beq c.g g && decide (c.c.s₀ ≤ l) && chain g h c.c.s₁ L

private theorem chain_ok {g : ℕ} {h : ℤ} {σ : ℝ} : ∀ (L : List Mc) (l : ℤ), chain g h l L = true → L ≠ [] → (l : ℝ) ≤ σ * 2 ^ 20 → σ * 2 ^ 20 ≤ h →
    ∃ c ∈ L, c.g = g ∧ (c.c.s₀ : ℝ) ≤ σ * 2 ^ 20 ∧ σ * 2 ^ 20 ≤ c.c.s₁
  | [], _, _, H, _, _ => absurd rfl H
  | c :: L, l, H, _, h0, h1 => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at H
    obtain ⟨⟨a, b⟩, d⟩ := H
    have b : (c.c.s₀ : ℝ) ≤ l := by exact_mod_cast b
    rcases le_or_gt (σ * 2 ^ 20) (c.c.s₁ : ℝ) with e | e
    · exact ⟨c, List.mem_cons_self, a, b.trans h0, e⟩
    · cases L with
      | nil =>
        rw [chain, decide_eq_true_eq] at d
        have d : (h : ℝ) ≤ c.c.s₁ := by exact_mod_cast d
        exact absurd (h1.trans d) (not_le.2 e)
      | cons c' L =>
        obtain ⟨q, m, r⟩ := chain_ok (c' :: L) _ d (List.cons_ne_nil _ _) e.le h1
        exact ⟨q, List.mem_cons_of_mem _ m, r⟩

private theorem low : chain 0 0 (-640575) (TurnTabData.tab.take 97) = true := by decide +kernel
private theorem high : chain 1 663749 0 (TurnTabData.tab.drop 97) = true := by decide +kernel

/-- A cell for `σ` and a sign. -/
theorem cell_at {σ : ℝ} (h0 : -640575 / 2 ^ 20 ≤ σ) (h1 : σ ≤ 663749 / 2 ^ 20) {g : ℕ} (hg : g = 0 ∧ σ ≤ 0 ∨ g = 1 ∧ 0 ≤ σ) :
    ∃ c ∈ TurnTabData.tab, c.g = g ∧ (c.c.s₀ : ℝ) / 2 ^ 20 ≤ σ ∧ σ ≤ (c.c.s₁ : ℝ) / 2 ^ 20 := by
  have p : (0 : ℝ) < 2 ^ 20 := by positivity
  rw [div_le_iff₀ p] at h0; rw [le_div_iff₀ p] at h1
  rcases hg with ⟨rfl, a⟩ | ⟨rfl, a⟩
  · obtain ⟨c, m, x, y, z⟩ := chain_ok _ _ low (by intro h; have := congrArg List.length h; exact absurd this (by decide +kernel)) (by push_cast; exact h0)
      (by push_cast; exact mul_nonpos_of_nonpos_of_nonneg a p.le)
    exact ⟨c, List.mem_of_mem_take m, x, (div_le_iff₀ p).2 y, (le_div_iff₀ p).2 z⟩
  · obtain ⟨c, m, x, y, z⟩ := chain_ok _ _ high (by intro h; have := congrArg List.length h; exact absurd this (by decide +kernel)) (by push_cast; exact mul_nonneg a p.le)
      (by push_cast; exact h1)
    exact ⟨c, List.mem_of_mem_drop m, x, (div_le_iff₀ p).2 y, (le_div_iff₀ p).2 z⟩

/-- The error of `P` in every cell. -/
theorem tab_rP {c : Mc} (h : c ∈ TurnTabData.tab) : c.rP ≤ 2 ^ 54 := by
  have : (TurnTabData.tab.all fun r => Nat.ble r.rP (2 ^ 54)) = true := by decide +kernel
  exact Nat.le_of_ble_eq_true (List.all_eq_true.1 this c h)

end Mathri.Special.BesselN.F64
