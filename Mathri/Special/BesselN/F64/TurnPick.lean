/-
The box, the class of orders and its bounds that hold for a place in a row near `x = n` (`pick`).
-/
module

public import Mathri.Special.BesselN.F64.TurnGrp
import Mathri.Special.BesselN.F64.LomErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats
open Mathri.Poly (forceN forceN_eq forceZ forceZ_eq)
open TransForm (TF)
open TransErr (θn)

private theorem mem_zip {α β : Type} : ∀ {l : List α} {m : List β} {a : α}, a ∈ l → l.length = m.length → ∃ b, (a, b) ∈ l.zip m
  | _ :: _, [], _, _, h => absurd h (Nat.succ_ne_zero _)
  | x :: l, y :: m, a, h, e => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨y, List.mem_cons_self⟩
    · obtain ⟨b, hb⟩ := mem_zip h (Nat.succ.inj e)
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

/-- Half the width of a row. -/
def Row.hw (r : Row) : ℤ := if r.i < 33 then 25 else 27

theorem Row.base_ok {ks : List Cls} {tab : List Mc} {r : Row} (H : r.base ks tab = true) :
    airC r.i = some r.C ∧ airL r.i = r.L ∧ 1 ≤ r.m ∧ r.w = r.hw * 2 ^ 13 ∧ r.p = rowP r.i ∧
      ∀ k < 4, (r.g.getD k []).length = ks.length ∧ (ks.zip (r.g.getD k [])).all
        (grpOK tab (r.p * 2 ^ 14 - r.w + k * r.m * r.s - 2) (r.p * 2 ^ 14 - r.w + (k + 1) * r.m * r.s + 2)) = true := by
  simp only [Row.base, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, h7⟩ := H
  refine ⟨h1, h2, Nat.le_of_ble_eq_true h3, ?_, le_antisymm h5 h6, fun k hk => ?_⟩
  · rw [h4, Row.hw]; split_ifs <;> norm_num
  · have h := List.all_eq_true.1 h7 k (List.mem_range.2 hk)
    rw [forceZ_eq, forceZ_eq, Bool.and_eq_true] at h
    exact ⟨Nat.eq_of_beq_eq_true h.1, h.2⟩

/-- One of the four parts holds the place. -/
private theorem part {w u e W : ℝ} (hw : w = 2 * u) (_u0 : 0 ≤ u) (e0 : 0 ≤ e) (h0 : -w - e ≤ W) (h1 : W ≤ w + e) :
    ∃ k : ℕ, k < 4 ∧ -w + k * u - e ≤ W ∧ W ≤ -w + (k + 1) * u + e := by
  rcases le_total W (-u) with a | a
  · exact ⟨0, by norm_num, by push_cast; linarith only [h0], by push_cast; linarith only [a, hw, e0]⟩
  rcases le_total W 0 with b | b
  · exact ⟨1, by norm_num, by push_cast; linarith only [a, hw, e0], by push_cast; linarith only [b, hw, e0]⟩
  rcases le_total W u with c | c
  · exact ⟨2, by norm_num, by push_cast; linarith only [b, hw, e0], by push_cast; linarith only [c, hw, e0]⟩
  · exact ⟨3, by norm_num, by push_cast; linarith only [c, hw, e0], by push_cast; linarith only [h1, hw, e0]⟩

theorem pick {ks : List Cls} {tab : List Mc} {r : Row} {b : Bool} {ρ : ℕ} (hb : r.base ks tab = true) (hx : ∀ k < 4, r.box ks b ρ k = true) {n : ℕ} {Y T σ : ℝ}
    {k : Cls} (hk : k ∈ ks) (ka : k.At n Y) {c : Mc} (hc : c ∈ tab) (cg : c.c.Good σ) (S0 : 0 < TF.S σ) (s0 : (c.c.s₀ : ℝ) / 2 ^ 20 ≤ σ) (s1 : σ ≤ (c.c.s₁ : ℝ) / 2 ^ 20)
    (θ0 : 0 < θn n) (hT : T = σ * θn n) (T0 : -81 / 16 ≤ T) (T1 : T ≤ Trans.top n) (σ0 : -640575 / 2 ^ 20 ≤ σ) {w : Binary64} (fw : Fin64 w)
    (h1 : |T - r.p / 64| ≤ r.hw / 128 + 1 / 2 ^ 40) (h2 : |val w - (T - r.p / 64)| ≤ 1 / 2 ^ 40) :
    ∃ (x : IV) (q : AirB) (tm u : ℕ) (G : Grp), airI b r.C x = some q ∧ x.Good 128 w (val w) ∧ test ρ r.f r.fd r.L k G q tm u = true ∧ G.At c σ (θn n) ∧
      |T| ≤ tm / 2 ^ 20 ∧ (u = 2 ∨ u = 1 ∧ 1 / 4 + 1 / 2 ^ 40 < |T|) := by
  obtain ⟨-, -, m1, hw, -, B⟩ := r.base_ok hb
  have hw' : (r.w : ℝ) = r.hw * 2 ^ 13 := by exact_mod_cast hw
  have ew : (r.w : ℝ) = 2 * (r.m * r.s) := by rw [Row.w]; push_cast; ring
  have hp : (0 : ℝ) ≤ r.hw := by rw [Row.hw]; split_ifs <;> norm_num
  obtain ⟨a0, a1⟩ := abs_le.1 h1
  obtain ⟨b0, b1⟩ := abs_le.1 h2
  have p20 : (0 : ℝ) < 2 ^ 20 := by positivity
  obtain ⟨W, hW⟩ : ∃ W, W = val w * 2 ^ 20 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = T * 2 ^ 20 := ⟨_, rfl⟩
  have c0 : U - r.p * 2 ^ 14 - 1 / 2 ^ 20 ≤ W := by rw [hW, hU]; linarith only [mul_le_mul_of_nonneg_right b0 p20.le]
  have c1 : W ≤ U - r.p * 2 ^ 14 + 1 / 2 ^ 20 := by rw [hW, hU]; linarith only [mul_le_mul_of_nonneg_right b1 p20.le]
  have d0 : -(r.w : ℝ) - 1 / 2 ^ 18 ≤ W := by rw [hw']; linarith only [c0, hU, mul_le_mul_of_nonneg_right a0 p20.le]
  have d1 : W ≤ (r.w : ℝ) + 1 / 2 ^ 18 := by rw [hw']; linarith only [c1, hU, mul_le_mul_of_nonneg_right a1 p20.le]
  obtain ⟨j, hj, e0, e1⟩ := part ew (by linarith only [ew, hw', mul_nonneg hp (by norm_num : (0 : ℝ) ≤ 2 ^ 13)]) (by positivity) d0 d1
  obtain ⟨len, gr⟩ := B j hj
  obtain ⟨G, hG⟩ := mem_zip hk len.symm
  have gr := List.all_eq_true.1 gr _ hG
  have hx := hx j hj
  rw [Row.box] at hx
  obtain ⟨w₁, H, f0, f1⟩ := boxes_ok hx (by omega) (w := W) (by push_cast; linarith only [e0]) (by push_cast; linarith only [e1])
  rw [boxOK, airF_eq] at H
  split at H
  · rename_i q hq
    rw [forceZ_eq, forceZ_eq, forceN_eq, forceN_eq] at H
    have H := List.all_eq_true.1 H _ hG
    simp only [Bool.or_eq_true, decide_eq_true_eq] at H
    push_cast at f1
    have g0 : ((r.p * 2 ^ 14 + w₁ - 1 : ℤ) : ℝ) ≤ U := by push_cast; linarith only [f0, c1]
    have g1 : U ≤ ((r.p * 2 ^ 14 + w₁ + r.s + 1 : ℤ) : ℝ) := by push_cast; linarith only [f1, c0]
    have hT1 := mul_le_mul_of_nonneg_right T1 p20.le
    refine ⟨_, q, mg (r.p * 2 ^ 14 + w₁ - 1) (r.p * 2 ^ 14 + w₁ + r.s + 1), if 262145 < r.p * 2 ^ 14 + w₁ - 1 ∨ r.p * 2 ^ 14 + w₁ + r.s + 1 < -262145 then 1 else 2, G, hq, ⟨fw, ?_, ?_, by simp⟩, ?_, ?_, ?_, ?_⟩
    · push_cast; linarith only [hW, mul_le_mul_of_nonneg_right f0 (by positivity : (0 : ℝ) ≤ 2 ^ 108)]
    · push_cast; linarith only [hW, mul_le_mul_of_nonneg_right f1 (by positivity : (0 : ℝ) ≤ 2 ^ 108)]
    · rcases H with (H | H) | H
      · exfalso
        have H : ((k.top : ℤ) : ℝ) < _ := (Int.cast_lt (R := ℝ)).2 H
        rw [Int.cast_natCast] at H
        linarith only [H, g0, hU, hT1, ka.top]
      · exfalso
        have H := (Int.cast_lt (R := ℝ)).2 H
        rw [Int.cast_neg, Int.cast_natCast] at H
        rcases ka.bot with h | h
        · have h : (5308416 : ℝ) ≤ k.bot := by exact_mod_cast h
          linarith only [H, h, g1, hU, T0]
        · have h : (640575 : ℝ) * k.th ≤ k.bot * 2 ^ 20 := by exact_mod_cast h
          have t := ka.th
          have m := mul_le_mul_of_nonneg_right σ0 θ0.le
          rw [← hT] at m
          linarith only [H, h, g1, hU, m, t]
      · exact H
    · refine grp_ok gr hc cg S0 s0 s1 θ0 ka.tl ka.th ?_ ?_
      · rw [← hT, div_le_iff₀ p20, ← hU]; push_cast; linarith only [e0, c1]
      · rw [← hT, le_div_iff₀ p20, ← hU]; push_cast; linarith only [e1, c0]
    · have := mg_bd g0 g1
      rw [hU, abs_mul, abs_of_pos p20] at this
      rw [le_div_iff₀ p20]; exact this
    · split_ifs with h
      · refine .inr ⟨rfl, ?_⟩
        rcases h with h | h
        · have h := (Int.cast_lt (R := ℝ)).2 h
          push_cast at h g0
          exact lt_of_lt_of_le (by linarith only [h, g0, hU]) (le_abs_self T)
        · have h := (Int.cast_lt (R := ℝ)).2 h
          push_cast at h g1
          exact lt_of_lt_of_le (by linarith only [h, g1, hU]) (neg_le_abs T)
      · exact .inl rfl
  · exact Bool.noConfusion H

end Mathri.Special.BesselN.F64
