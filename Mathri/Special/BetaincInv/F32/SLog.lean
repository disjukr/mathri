/-
The logarithms of the small form: `log(1 + Q)` for a given binary64 `Q > -31/32` (`lg1p_near`), and `log θ` where `θ - 1` is known up to an error
that has the factor `|θ - 1| + a`, or `θ` in proportion if `θ - 1` is not small (`lgt_near`).
-/
module

public import Mathri.Special.BetaincReg.F32.LogArg
import Mathri.F64.Abs
import Mathri.F64.Exact
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.HalfUlp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg.F32

private theorem big4 {z : ℝ} (h : |z| ≤ 8) : |z| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- What the rounding of `G = 1 + Q` leaves in the logarithm: real numbers. -/
private theorem comb {Q G ε L z g0 t : ℝ} (h0 : 1 / 32 ≤ g0) (hg : g0 ≤ 1 / 2) (hG : G = 1 + Q + ε) (G1 : (1 - 1 / 2 ^ 50) * g0 ≤ G)
    (e1 : |ε| ≤ 1 / 2 ^ 51) (e2 : |ε| ≤ |Q|) (t0 : 0 ≤ t) (eL : |L + ε| ≤ 2 / 2 ^ 52 * |Q| + t)
    (hz : |z - (Real.log G + L / G)| ≤ 280 / 2 ^ 52 * |Real.log G| + 2 / 2 ^ 52 * |L / G| + t) :
    |z - Real.log (1 + Q)| ≤ 281 / 2 ^ 52 * |Real.log (1 + Q)| + (300 * (1 / g0) + 6 * (1 / g0) ^ 2) / 2 ^ 52 * |Q| + 100 * t := by
  have g1 : 0 < g0 := by linarith only [h0]
  have G0 : 0 < G := lt_of_lt_of_le (mul_pos (by norm_num) g1) G1
  set i := 1 / g0 with hi
  have i0 : 0 < i := by positivity
  have i2 : 2 ≤ i := by rw [hi, le_div_iff₀ g1]; linarith only [hg]
  have i32 : i ≤ 32 := by rw [hi, div_le_iff₀ g1]; linarith only [h0]
  have iG : 1 / G ≤ (1 + 1 / 2 ^ 49) * i := by
    rw [hi, mul_one_div, div_le_div_iff₀ G0 g1]
    have := mul_le_mul_of_nonneg_left G1 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 49)
    norm_num at this ⊢; linarith only [this, g1]
  have q0 := abs_nonneg Q
  have a0 := abs_nonneg ε
  have dv : ∀ y : ℝ, |y / G| ≤ |y| * ((1 + 1 / 2 ^ 49) * i) := fun y => by
    rw [← mul_one_div, abs_mul, abs_of_pos (one_div_pos.2 G0)]; exact mul_le_mul_of_nonneg_left iG (abs_nonneg y)
  have iq : 0 ≤ i * |Q| := by positivity
  have c1 := (dv ε).trans (mul_le_mul_of_nonneg_right e2 (by positivity))
  have c2 := (dv ε).trans (mul_le_mul_of_nonneg_right e1 (by positivity))
  have c3 : |ε / G| ≤ 1 / 2 := by refine c2.trans ?_; norm_num; linarith only [i32]
  have sq : |ε / G| ^ 2 ≤ 101 / 100 / 2 ^ 51 * (i ^ 2 * |Q|) := by
    rw [pow_two]; refine (mul_le_mul c2 c1 (abs_nonneg _) (by positivity)).trans ?_
    have : 0 ≤ i ^ 2 * |Q| := by positivity
    norm_num; linarith only [this]
  have p : 0 < 1 - ε / G := by have := (abs_le.1 c3).2; linarith only [this]
  have e : Real.log (1 + Q) = Real.log G + Real.log (1 - ε / G) := by
    rw [← Real.log_mul G0.ne' p.ne']; congr 1; field_simp; linarith only [hG]
  have k := log_two_terms c3
  rw [← sq_abs] at k
  have sq2 : |ε / G| ^ 2 ≤ 1 / 2 ^ 40 * (i * |Q|) := by
    rw [pow_two]; refine (mul_le_mul c2 c1 (abs_nonneg _) (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_right i32 iq
    norm_num; linarith only [this, iq]
  have k1 : |Real.log G| ≤ |Real.log (1 + Q)| + 102 / 100 * (i * |Q|) := by
    have s : Real.log G = Real.log (1 + Q) - (Real.log (1 - ε / G) + ε / G) + ε / G := by rw [e]; ring
    rw [s]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    norm_num at c1 sq2 k ⊢; linarith only [k, c1, sq2, iq]
  have k2 := (dv (L + ε)).trans (mul_le_mul_of_nonneg_right eL (by positivity))
  have t2 := mul_le_mul_of_nonneg_left i32 t0
  have k3 : |L / G| ≤ 3 * (i * |Q|) + 33 * t := by
    have s : L / G = (L + ε) / G - ε / G := by rw [← sub_div]; congr 1; ring
    rw [s]; refine (abs_sub _ _).trans ?_
    norm_num at k2 c1 ⊢; linarith only [k2, c1, iq, t2, t0]
  have s : z - Real.log (1 + Q) = (z - (Real.log G + L / G)) + (L + ε) / G - (Real.log (1 - ε / G) + ε / G) := by rw [e, add_div]; ring
  rw [s]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have l0 := abs_nonneg (Real.log (1 + Q))
  have i3 : 0 ≤ i ^ 2 * |Q| := by positivity
  norm_num at hz k1 k2 k3 sq k ⊢
  linarith only [hz, k1, k2, k3, sq, k, l0, iq, i3, t2, t0]

/-- **`log(1 + Q)`**, `1 + Q ≥ g0`. -/
theorem lg1p_near {Q P : Binary64} (fQ : Fin64 Q) {g0 : ℝ} (h0 : 1 / 32 ≤ g0) (hg : g0 ≤ 1 / 2) (h1 : g0 ≤ 1 + val Q) (h2 : val Q ≤ 2) :
    Fin64 (logF true Q P) ∧ |val (logF true Q P) - Real.log (1 + val Q)| ≤
      281 / 2 ^ 52 * |Real.log (1 + val Q)| + (300 * (1 / g0) + 6 * (1 / g0) ^ 2) / 2 ^ 52 * |val Q| + 1 / 2 ^ 1040 := by
  have η0 : 0 ≤ η := by unfold η; positivity
  have η1 : η ≤ 1 / 2 ^ 1070 := by norm_num [η]
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have t1 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t2 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 10 * (1 / 2 ^ 1060) := by norm_num
  have t3 : 100 * ((1 : ℝ) / 2 ^ 1060) ≤ 1 / 2 ^ 1040 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1060 := by positivity
  obtain ⟨fO, vO⟩ := cN_spec (n := 1) (by norm_num)
  rw [Nat.cast_one] at vO
  have g1 : OnGrid 1 := by have := onGrid_val fO; rwa [vO] at this
  have fG := add_fin fO fQ (big4 (by rw [vO, abs_le]; constructor <;> linarith only [h0, h1, h2]))
  have vG := add_val fG
  rw [vO] at vG
  set Q0 := val Q with hQ0
  set G := val (cN 1 + Q) with hG
  set ε := G - (1 + Q0) with hε
  have e0 := roundAt_err (1 + Q0)
  rw [← vG, u0, abs_of_nonneg (by linarith only [h0, h1] : 0 ≤ 1 + Q0)] at e0
  have e1 : |ε| ≤ 1 / 2 ^ 51 := by norm_num at t1 e0 η1 ⊢; linarith only [e0, η1, h2, t1]
  have e2 : |ε| ≤ |Q0| := by
    have := Model.abs_roundAt_sub_le_abs_sub (fmt := fmt) (f := 1) ((onGrid_iff _).2 g1) (1 + Q0)
    rw [← vG] at this
    refine this.trans (le_of_eq ?_); rw [← abs_neg]; congr 1; ring
  have G1 : (1 - 1 / 2 ^ 50) * g0 ≤ G := by
    have := (abs_le.1 e0).1; norm_num at this t1 η1 ⊢; linarith only [this, η1, t1, h0, h1]
  have G0 : 0 < G := lt_of_lt_of_le (mul_pos (by norm_num) (by linarith only [h0])) G1
  have G3 : G ≤ 4 := by have := (abs_le.1 e1).2; norm_num at this; linarith only [this, h2, hε]
  have q0 := abs_nonneg Q0
  have a0 := abs_nonneg ε
  have fM := sub_fin fG fO (big4 (by rw [vO, abs_le]; constructor <;> linarith only [G0, G3]))
  have mE := roundAt_err (G - 1)
  rw [← vO, ← sub_val fM, vO, u0] at mE
  set M := val (cN 1 + Q - cN 1) with hM
  have gm : |G - 1| ≤ 2 * |Q0| := by
    have := abs_add_le ε Q0
    rw [show ε + Q0 = G - 1 by rw [hε]; ring] at this; linarith only [this, e2]
  have g4 : |G - 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith only [G0, G3]
  have d1 : |Q0 - M + ε| ≤ 1 / 2 ^ 52 * |Q0| + 1 / 2 ^ 1070 := by
    rw [show Q0 - M + ε = -(M - (G - 1)) by rw [hε]; ring, abs_neg]; norm_num at mE ⊢; linarith only [mE, gm, η1]
  have d2 : |Q0 - M| ≤ |Q0| * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1070 := by
    have := abs_sub (Q0 - M + ε) ε
    rw [add_sub_cancel_right] at this; linarith only [this, d1, e2]
  have qa : |Q0| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [h0, h1, h2]
  have fL := sub_fin fQ fM (big4 (by norm_num at d2 t1 ⊢; linarith only [d2, t1, qa]))
  have lE := roundAt_err (Q0 - M)
  rw [← sub_val fL, u0] at lE
  set L := val (Q - (cN 1 + Q - cN 1)) with hL
  have eL : |L + ε| ≤ 2 / 2 ^ 52 * |Q0| + 1 / 2 ^ 1060 := by
    have := abs_add_le (L - (Q0 - M)) (Q0 - M + ε)
    rw [show L - (Q0 - M) + (Q0 - M + ε) = L + ε by ring] at this
    generalize (1 : ℝ) / 2 ^ 1070 = s at *
    generalize (1 : ℝ) / 2 ^ 1060 = t at *
    generalize η = r at lE η1
    norm_num at d1 d2 lE t2 ⊢; linarith only [this, d1, d2, lE, t2, η1, t0, q0]
  have L1 : |L| ≤ G := by
    -- `L` is at most about `|ε| + 2^-52 |Q|`
    have := abs_sub (L + ε) ε
    rw [add_sub_cancel_right] at this
    have t4 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num at eL e1 G1 t4 ⊢; linarith only [this, eL, e1, qa, t4, G1, h0]
  obtain ⟨F, hF⟩ := lgF_near fG fL (le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50))) G1) L1
  have e : logF true Q P = lgF (cN 1 + Q) (Q - (cN 1 + Q - cN 1)) := by simp only [logF, ite_true]
  rw [e]
  refine ⟨F, (comb h0 hg (by rw [hε]; ring) G1 e1 e2 t0.le eL hF).trans (add_le_add le_rfl t3)⟩

/-- `|t| ≤ 3/2·|log(1+t)|`. -/
private theorem t_le {t : ℝ} (h1 : -(501 / 1000) ≤ t) (h2 : t ≤ 501 / 1000) : |t| ≤ 1501 / 1000 * |Real.log (1 + t)| := by
  have p : 0 < 1 + t := by linarith only [h1]
  rcases le_total 0 t with h | h
  · have k := Real.one_sub_inv_le_log_of_pos p
    have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
    rw [e, div_le_iff₀ p] at k
    have l0 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith only [h])
    rw [abs_of_nonneg h, abs_of_nonneg l0]
    have := mul_le_mul_of_nonneg_left (by linarith only [h2] : 1 + t ≤ 1501 / 1000) l0
    linarith only [this, k]
  · have k := Real.log_le_sub_one_of_pos p
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith only [k, h])]; linarith only [k, h]

/-- **`log θ`**, `H ≈ θ - 1`. -/
theorem lgt_near {H P : Binary64} {a θ : ℝ} (a0 : 0 < a) (a2 : a ≤ 2) (fH : Fin64 H)
    (hH : |val H - (θ - 1)| ≤ 45 / 2 ^ 52 * |θ - 1| + 1665 / 2 ^ 52 * a) (hP : Nr 43 P θ) (t0 : 1 / 2 ^ 380 ≤ θ) (t1 : θ ≤ 2 ^ 380) :
    Fin64 (logF (decide (ExecFloat.Binary.abs H < c64 wHalf)) H P) ∧ |val (logF (decide (ExecFloat.Binary.abs H < c64 wHalf)) H P) - Real.log θ| ≤
      1400 / 2 ^ 52 * |Real.log θ| + 3400 / 2 ^ 52 * a + 1 / 2 ^ 900 := by
  have p : 0 < θ := lt_of_lt_of_le (by positivity) t0
  obtain ⟨fh, vh⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  have c := lt_iff (abs_fin fH) fh
  rw [val_abs fH, vh] at c
  push_cast at c
  have l0 := abs_nonneg (Real.log θ)
  have a3 := abs_nonneg (θ - 1)
  have tn : ∀ n : ℕ, 900 ≤ n → (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ 900 := fun n h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  by_cases h : ExecFloat.Binary.abs H < c64 wHalf
  · rw [decide_eq_true h]
    obtain ⟨h1, h2⟩ := abs_lt.1 (c.1 h)
    obtain ⟨F, k⟩ := lg1p_near (P := P) fH (g0 := 1 / 2) (by norm_num) le_rfl (by linarith only [h1]) (by linarith only [h2])
    refine ⟨F, ?_⟩
    obtain ⟨q1, q2⟩ := abs_le.1 hH
    have t3 : |θ - 1| ≤ 501 / 1000 := by
      have := abs_sub_abs_le_abs_sub (θ - 1) (val H)
      rw [abs_sub_comm (θ - 1)] at this
      have hh : |val H| ≤ 1 / 2 := (c.1 h).le
      norm_num at hH; linarith only [this, hH, hh, a2]
    obtain ⟨t4, t5⟩ := abs_le.1 t3
    have tl := t_le t4 t5
    rw [add_sub_cancel] at tl
    have lp := log_lip (m := 499 / 1000) (s := 1 + val H) (t := θ) (by norm_num) (by linarith only [h1]) (by linarith only [t4])
    rw [show 1 + val H - θ = val H - (θ - 1) by ring, div_eq_mul_inv, mul_comm] at lp
    have s1 := abs_sub_le (val (logF true H P)) (Real.log (1 + val H)) (Real.log θ)
    have s2 := abs_sub_abs_le_abs_sub (Real.log (1 + val H)) (Real.log θ)
    have s3 := abs_sub_abs_le_abs_sub (val H) (θ - 1)
    have := tn 1040 (by norm_num)
    generalize (1 : ℝ) / 2 ^ 1040 = z at *
    generalize (1 : ℝ) / 2 ^ 900 = z' at *
    norm_num at k hH lp ⊢
    linarith only [k, hH, lp, s1, s2, s3, tl, this, l0, a0]
  · rw [decide_eq_false h]
    have h1 : 1 / 2 ≤ |val H| := not_lt.1 fun g => h (c.2 g)
    have nn := abs_le.1 hP.2.2
    norm_num at nn
    have P1 : (1 - 1 / 2 ^ 46) * θ ≤ val P := by norm_num; linarith only [nn.1, p]
    have P0 : 0 < val P := lt_of_lt_of_le (mul_pos (by norm_num) p) P1
    have P2 : val P ≤ 2 * θ := by linarith only [nn.2, p]
    obtain ⟨F, k⟩ := logF_near (g := false) (Q := H) (P := P) (h := val P) (fun h => absurd h (by decide)) (fun _ => ⟨Nr.exact hP.1 P0.le 5,
      le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left t0 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 46))) P1,
      P2.trans (by norm_num at t1 ⊢; linarith only [t1])⟩)
    refine ⟨F, ?_⟩
    simp only [Bool.false_eq_true, ite_false] at k
    have lp := log_lip (m := (1 - 1 / 2 ^ 46) * θ) (s := val P) (t := θ) (by positivity) P1 (by norm_num; linarith only [p])
    have lp2 : |Real.log (val P) - Real.log θ| ≤ 44 / 2 ^ 52 := by
      refine lp.trans ?_
      rw [div_le_iff₀ (by positivity)]
      refine hP.2.2.trans ?_
      norm_num; linarith only [p]
    -- `|log θ| ≥ 1/4`
    have t3 : 499 / 1000 ≤ |θ - 1| := by
      have := abs_sub_abs_le_abs_sub (val H) (θ - 1)
      norm_num at hH; linarith only [this, hH, h1, a2]
    have l4 : 1 / 4 ≤ |Real.log θ| := by
      rcases le_abs.1 t3 with g | g
      · have q := Real.one_sub_inv_le_log_of_pos p
        have : θ⁻¹ ≤ 3 / 4 := by rw [inv_le_comm₀ p (by norm_num)]; norm_num; linarith only [g]
        exact le_trans (by linarith only [q, this]) (le_abs_self _)
      · have q := Real.log_le_sub_one_of_pos p
        exact le_trans (by linarith only [q, g]) (neg_le_abs _)
    have s1 := abs_sub_le (val (logF false H P)) (Real.log (val P)) (Real.log θ)
    have s2 := abs_sub_abs_le_abs_sub (Real.log (val P)) (Real.log θ)
    have := tn 920 (by norm_num)
    generalize (1 : ℝ) / 2 ^ 920 = z at *
    generalize (1 : ℝ) / 2 ^ 900 = z' at *
    norm_num at k lp2 ⊢
    linarith only [k, lp2, s1, s2, l4, this, a0]

end Mathri.Special.BetaincInv.F32
