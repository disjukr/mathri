/-
The last rounding, for an error that is almost half an ulp by itself (`rnd31`, `rnd31_sub`), and the results by the fraction (`frac_good`).
-/
module

public import Mathri.Special.BetaincReg.F32.Pref
import Mathri.Special.BetaincReg.Loss
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.InTiny
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32
open FloatLib.Numerics (betainc betainc_pos betainc_le_one)

/-- Within an ulp of `v`. -/
def Ulp1 (r : Binary32) (v : ℝ) : Prop := F32.Fin32 r ∧ |F32.val r - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v

/-- `v` or `1 - v`. -/
def co (s : Bool) (v : ℝ) : ℝ := if s then 1 - v else v

theorem rnd31 {y : Binary64} {v : ℝ} (fy : Fin64 y) (v0 : 0 ≤ v) (v1 : v ≤ 1) (h : |val y - v| ≤ 31 / 2 ^ 30 * v + 1 / 2 ^ 156) :
    Ulp1 (rndF y) v := by
  have hy : |val y| ≤ 2 ^ (127 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val y) v
    rw [abs_of_nonneg v0] at this
    norm_num at h ⊢; linarith only [this, h, v1]
  obtain ⟨f, e⟩ := rnd_spec fy hy
  refine ⟨f, ?_⟩
  rw [e, zpow_zero, one_mul]
  refine F32.faithful ?_
  have h1 := F32.ulp_ge v
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  rw [abs_of_nonneg v0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h2
  norm_num at h h1 h2 ⊢
  linarith only [h, h1, h2, v0]

private theorem one64 : Fin64 (cN 1) ∧ val (cN 1) = 1 := by
  obtain ⟨f, v⟩ := cN_spec (n := 1) (by norm_num); exact ⟨f, by rw [v]; norm_num⟩

theorem rnd31_sub {X : Binary64} {x : ℝ} (fX : Fin64 X) (x0 : 0 ≤ x) (x1 : x ≤ 1) (h : |val X - x| ≤ 61 / 2 / 2 ^ 30 * (1 - x) + 1 / 2 ^ 170) :
    Ulp1 (rndF (cN 1 - X)) (1 - x) := by
  have hz : |1 - val X - (1 - x)| ≤ 61 / 2 / 2 ^ 30 * (1 - x) + 1 / 2 ^ 170 := by
    rw [show 1 - val X - (1 - x) = -(val X - x) by ring, abs_neg]; exact h
  have t := abs_sub_abs_le_abs_sub (1 - val X) (1 - x)
  rw [abs_of_nonneg (by linarith only [x1] : 0 ≤ 1 - x)] at t
  have b2 : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact le_self_pow₀ (by norm_num) (by norm_num)
  have fs := sub_fin one64.1 fX (by rw [one64.2]; refine le_trans ?_ b2; norm_num at hz t ⊢; linarith only [hz, t, x0, x1])
  have r := roundAt_err (1 - val X)
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have η1 : η ≤ 1 / 2 ^ 170 := by norm_num [η]
  rw [u0] at r
  have e1 : val (cN 1 - X) = Model.roundAt fmt (1 - val X) := by rw [sub_val fs, one64.2]
  refine rnd31 fs (by linarith only [x1]) (by linarith only [x0]) ?_
  rw [e1]
  have s := abs_sub_le (Model.roundAt fmt (1 - val X)) (1 - val X) (1 - x)
  norm_num at r s hz t η1 ⊢
  linarith only [r, s, hz, t, x1, η1]

private theorem ulp_min (v : ℝ) : 1 / 2 ^ 149 ≤ F32.ulp v := by
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
  rw [hu, show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) hc

/-- 0 or 1 in binary32. -/
def end32 (s : Bool) : Binary32 := if s then one32 else F32.zero32

theorem end_good {s : Bool} {v : ℝ} (h0 : 0 ≤ v) (h : v ≤ 1 / 2 ^ 150) : Ulp1 (end32 s) (co s v) := by
  have t : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 149 := by norm_num
  unfold end32 co
  cases s with
  | false =>
    obtain ⟨f, w⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    have w' : F32.val F32.zero32 = 0 := by change F32.val (ExecFloat.Binary.ofNatBits 0) = 0; rw [w]; norm_num
    have u1 := ulp_min v
    refine ⟨f, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [w', zero_sub, abs_neg, abs_of_nonneg h0, zpow_zero, one_mul]; linarith only [h, t, u1]
  | true =>
    obtain ⟨f, w⟩ := F32.one32_spec
    have u1 := ulp_min (1 - v)
    refine ⟨f, ?_⟩
    simp only [ite_true]
    unfold one32
    rw [w, sub_sub_cancel, abs_of_nonneg h0, zpow_zero, one_mul]; linarith only [h, t, u1]

/-- `-124`. -/
def wEm : Nat := 0xc05f000000000000

private theorem wEm_ok : decodes wEm (-124) = true := by decide +kernel

/-- The result from the exponent and the value: `s` for `1 - V`. -/
def outV (s : Bool) (E V : Binary64) : Binary32 := if E < c64 wEm then end32 s else rndF (if s then cN 1 - V else V)

/-- **The fraction.** -/
theorem frac_good {K : Ker} (hK : KerOK K) {s f g c d e : Bool} {A B R X Y D : Binary64} {a b x : ℝ} (h : PaIn c d e A B R a b)
    (hX : Nr 1 X x) (hY : Nr 1 Y (1 - x)) (hD : Fin64 D ∧ |val D - ((a + b) * x - a)| ≤ 3 / 2 ^ 53 * |(a + b) * x - a| + 1 / 2 ^ 1000)
    (x0 : 1 / 2 ^ 149 ≤ x) (x1 : x < 1) (y0 : 1 / 2 ^ 149 ≤ 1 - x)
    (hr : Reg a b x) (g1 : g = true → c = true ∧ -(1 / 2) ≤ val (D * (cN 1 / A)))
    (g2 : g = false → c = true → val (D * (cN 1 / A)) ≤ -(1 / 2)) (hs : s = true → 1 ≤ a) :
    Ulp1 (outV s (expF g c d e A B R X Y D) (vF K f g c d e A B R X Y D)) (co s (betainc a b x)) := by
  have ap' : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have I0 := betainc_pos ap' bp xp x1.le
  have I1 := betainc_le_one ap' bp xp.le x1.le
  -- the approximation
  obtain ⟨hG, h1, h2⟩ : Grow a b x ∧ |betainc a b x - ap a b x| ≤ 1 / 2 ^ 26 * betainc a b x ∧ (1 ≤ a →
      |betainc a b x - ap a b x| ≤ 5 / 4 / 2 ^ 26 * (1 - betainc a b x) ∧ betainc a b x ≤ 7 * (1 - betainc a b x)) := by
    rcases hr with ⟨a8, b8, q⟩ | ⟨h8, q⟩
    · have k1 := acc_A a8 b8 xp x1 q
      have k2 := loss_A a8 b8 xp q
      refine ⟨grow_A a8 b8 xp q, k1.trans (by norm_num; linarith only [I0]), fun _ => ⟨k1.trans (by norm_num; linarith only [I0, k2]), by linarith only [k2, I0, I1]⟩⟩
    · exact ⟨grow_own ap' bp xp h8 q, cover ap' bp xp x1 h8 q⟩
  have hE := fun {N : ℝ} (N0 : 0 ≤ N) (hN : -N ≤ sE c d e a b x) =>
    expF_near h.pA h.pB h.pR hX hY hD h.a0 h.a1 h.b0 h.b1 x0 x1 y0 h.f hr g1 g2 N0 hN
  have hV := fun {N : ℝ} {m : ℕ} (N0 : 0 ≤ N) (N1 : N ≤ 126) (hN : -N ≤ sE c d e a b x) (hm : 24000 * N + 150020 ≤ m) (hm' : m ≤ 3200000) =>
    vF_near hK (f := f) h hX hY hD x0 x1 y0 hr hG g1 g2 N0 N1 hN h1 hm hm'
  obtain ⟨fw, vw⟩ := of_decodes wEm_ok
  have vw' : val (c64 wEm) = -124 := by rw [vw]; norm_num
  have fE : Fin64 (expF g c d e A B R X Y D) := (hE (N := max 0 (-sE c d e a b x)) (le_max_left _ _) (by linarith only [le_max_right 0 (-sE c d e a b x)])).1
  unfold outV
  have L := lt_iff fE fw
  rw [vw'] at L
  by_cases hlt : val (expF g c d e A B R X Y D) < -124
  · rw [ite_eq_left (L.2 hlt)]
    refine end_good I0.le (expo_tiny ap' bp xp x1 h.f hr ?_)
    by_contra hh
    rw [not_le] at hh
    have := (abs_le.1 (hE (N := 123) (by norm_num) (by linarith only [hh])).2).1
    norm_num at this; linarith only [this, hh, hlt]
  · rw [ite_eq_right (fun hh => hlt (L.1 hh))]
    rw [not_lt] at hlt
    have hS : -125 ≤ sE c d e a b x := by
      by_contra hh
      rw [not_le] at hh
      have := (abs_le.1 (hE (N := -sE c d e a b x) (by linarith only [hh]) (by linarith only [])).2).2
      norm_num at this; linarith only [this, hh, hlt]
    have V1 := hV (N := 125) (m := 3150020) (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    have k1 := abs_sub_abs_le_abs_sub (ap a b x) (betainc a b x)
    rw [abs_sub_comm (ap a b x), abs_of_pos I0] at k1
    have k2 := le_abs_self (ap a b x)
    have t := abs_sub_le (val (vF K f g c d e A B R X Y D)) (ap a b x) (betainc a b x)
    rw [abs_sub_comm (ap a b x)] at t
    have e1 := V1.2.2
    unfold co
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine rnd31 V1.1 I0.le I1 ?_
      norm_num at e1 h1 ⊢; linarith only [e1, h1, t, k1, k2, I0]
    | true =>
      simp only [ite_true]
      obtain ⟨h2, h3⟩ := h2 (hs rfl)
      refine rnd31_sub V1.1 I0.le I1 ?_
      rcases le_total (betainc a b x) (1 / 2) with q | q
      · norm_num at e1 h1 h2 ⊢; linarith only [e1, h1, t, k1, k2, I0, q]
      · have V2 := (hV (N := 25) (m := 750020) (by norm_num) (by norm_num) (expo_half ap' bp xp x1 h.f hr q) (by norm_num) (by norm_num)).2.2
        norm_num at V2 h1 h2 ⊢; linarith only [V2, h1, h2, h3, t, k1, k2, I0]

end Mathri.Special.BetaincReg.F32
