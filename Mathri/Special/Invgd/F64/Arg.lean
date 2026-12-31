/-
The arm of the binary64 `invgd` from `0.79` on: with `vh + vl = π/2 - a`, the argument `m` of the logarithm and
the addend `c` give `log m + c = log(tan((π/2 - a)/2))` within `0.425·2^-54` (within `3·2^-54` when `π/2 - a` is
below `2^-20`).
-/
module

public import Mathri.Special.Invgd.F64.H
public import Mathri.Special.Invgd.F64.Addend
public import Mathri.Special.Invgd.F64.Tan
import Mathri.Special.F64.NearU
import Mathri.F64.Dd.F2s
import Mathri.F64.Tight
import Mathri.Real.PiBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Invgd.F64

open Mathri.F64 Mathri.Atan Mathri.Real Mathri.Special.Logcosh.F64 FloatLib.Floats
open Mathri.Special.Invgd (invgd)
open FloatLib.Floats.Formats.BinaryInterchange Mathri.Real.Cheb

variable {fu : Bool}

/-! ## The arm from `0.79` on -/

/-- `π/2` to `2^-107` by the two words. -/
theorem pi2_sharp : |Real.pi / 2 - val (d64 wPI2h) - val (d64 wPI2l)| ≤ 1 / 2 ^ 107 := by
  rw [sp64_PI2h.2, sp64_PI2l.2]
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  unfold Mathri.Real.piLo at h1; unfold Mathri.Real.piHi at h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith only [h1, h2]

theorem pi2h_bounds : 15707963 / 10000000 ≤ val (d64 wPI2h) ∧ val (d64 wPI2h) ≤ 15707964 / 10000000 := by
  rw [sp64_PI2h.2]; constructor <;> norm_num

theorem pi2l_bounds : 1 / 2 ^ 54 ≤ val (d64 wPI2l) ∧ val (d64 wPI2l) ≤ 1 / 2 ^ 53 := by
  rw [sp64_PI2l.2]; constructor <;> norm_num

/-- `π/2 - a` as `vh + vl`. -/
theorem v_spec {A : Binary64} (fa : Fin64 A) (h0 : 7899 / 10000 ≤ val A)
    (h1 : val A = val (d64 wPI2h) ∨ val A ≤ val (d64 wPI2h) - 1 / 2 ^ 52) :
    Fin64 (vhF A) ∧ Fin64 (vlF A) ∧
      val (vhF A) + val (vlF A) = val (d64 wPI2h) - val A + val (d64 wPI2l) ∧
      val (d64 wPI2l) ≤ val (vhF A) ∧ val (vhF A) ≤ 781 / 1000 ∧
      |val (vlF A)| ≤ val (vhF A) / 2 ^ 52 := by
  obtain ⟨p1, p2⟩ := pi2h_bounds
  obtain ⟨l1, l2⟩ := pi2l_bounds
  have fp := sp64_PI2h.1
  have fl := sp64_PI2l.1
  set a := val A with ha
  set P := val (d64 wPI2h) with hP
  set l := val (d64 wPI2l) with hl
  have l0 : 0 ≤ l := le_trans (by norm_num) l1
  have aP : a ≤ P := by
    rcases h1 with h | h
    · exact h.le
    · have n : (0 : ℝ) ≤ 1 / 2 ^ 52 := by norm_num
      linarith only [h, n]
  obtain ⟨fu, vu⟩ := sub_sterb fp fa (by rw [← hP, ← ha]; linarith only [h0, p2])
    (by rw [← hP, ← ha]; linarith only [aP, p1]) (by rw [← hP]; exact p2.trans (by norm_num))
  rw [← hP, ← ha] at vu
  set U := d64 wPI2h - A with hU
  have ev : vhF A = U + d64 wPI2l := rfl
  have el : vlF A = d64 wPI2l - (U + d64 wPI2l - U) := rfl
  have main : Fin64 (U + d64 wPI2l) ∧ Fin64 (d64 wPI2l - (U + d64 wPI2l - U)) ∧
      val (U + d64 wPI2l) = Model.roundAt fmt (P - a + l) ∧
      val (U + d64 wPI2l) + val (d64 wPI2l - (U + d64 wPI2l - U)) = P - a + l ∧
      |val (d64 wPI2l - (U + d64 wPI2l - U))| ≤ |val (U + d64 wPI2l)| / 2 ^ 52 := by
    have gl : OnGrid l := onGrid_val fl
    rcases h1 with h | h
    · have u0 : val U = 0 := by rw [vu, h, sub_self]
      obtain ⟨f1, v1⟩ := add_ex fu fl (by rw [u0, zero_add]; exact gl)
        (by rw [u0, zero_add, abs_of_nonneg l0]; exact l2.trans (by norm_num))
      rw [u0, zero_add, ← hl] at v1
      obtain ⟨f2, v2⟩ := sub_ex f1 fu (by rw [v1, u0, sub_zero]; exact gl)
        (by rw [v1, u0, sub_zero, abs_of_nonneg l0]; exact l2.trans (by norm_num))
      rw [v1, u0, sub_zero] at v2
      obtain ⟨f3, v3⟩ := sub_ex fl f2 (by rw [v2, ← hl, sub_self]; exact onGrid_zero)
        (by rw [v2, ← hl, sub_self, abs_zero]; positivity)
      rw [v2, ← hl, sub_self] at v3
      have pa : P - a = 0 := by rw [h, sub_self]
      refine ⟨f1, f3, ?_, ?_, ?_⟩
      · rw [v1, pa, zero_add, roundAt_of_onGrid gl]
      · rw [v1, v3, pa, zero_add, add_zero]
      · rw [v3, abs_zero]; positivity
    · have big : l ≤ val U := by
        rw [vu]
        have n : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 52 := by norm_num
        linarith only [h, l2, n]
      have u0 : 0 ≤ val U := l0.trans big
      have ub : val U ≤ 2 := by rw [vu]; linarith only [h0, p2]
      obtain ⟨f1, f2, e1, e2, e3⟩ := ddl_f2s fu fl
        (by rw [abs_of_nonneg u0]; exact ub.trans (by norm_num))
        (Or.inl (by rw [← hl, abs_of_nonneg l0, abs_of_nonneg u0]; exact big))
      rw [vu, ← hl] at e1 e2
      exact ⟨f1, f2, e1, e2, e3⟩
  obtain ⟨f1, f2, e1, e2, e3⟩ := main
  rw [← el] at f2 e2 e3
  rw [← ev] at f1 e1 e2 e3
  have lo : l ≤ val (vhF A) := by
    rw [e1]; exact rn_ge (onGrid_val fl) (by linarith only [aP])
  have v0 : 0 ≤ val (vhF A) := l0.trans lo
  have hi : val (vhF A) ≤ 781 / 1000 := by
    have s0 : 0 ≤ P - a + l := by linarith only [aP, l0]
    have s1 : P - a + l ≤ 7809 / 10000 := by
      have n : (1 : ℝ) / 2 ^ 53 ≤ 1 / 100000000 := by norm_num
      linarith only [h0, p2, l2, n]
    have r := rn_err (P - a + l)
    rw [abs_of_nonneg s0, ← e1] at r
    have n : (7809 : ℝ) / 10000 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 10000 := by norm_num
    have := div_le_div_of_nonneg_right s1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    linarith only [(abs_le.1 r).2, s1, this, n]
  rw [abs_of_nonneg v0] at e3
  exact ⟨f1, f2, e2, lo, hi, e3⟩

/-- What the big arm passes to the logarithm. -/
theorem big_log {V L : Binary64} (fv : Fin64 V) (fl : Fin64 L) {u : ℝ}
    (v0 : 1 / 2 ^ 54 ≤ val V) (v1 : val V ≤ 781 / 1000) (hl : |val L| ≤ val V / 2 ^ 52)
    (hu : |u - (val V + val L)| ≤ 1 / 2 ^ 107) :
    Fin64 (mF fu V) ∧ Fin64 (cF fu V L) ∧ 1 / 2 ^ 55 ≤ val (mF fu V) ∧ val (mF fu V) ≤ 42 / 100 ∧
      |val (cF fu V L)| ≤ 1 / 2 ^ 49 ∧ 0 < Real.tan (u / 2) ∧ Real.tan (u / 2) ≤ 43 / 100 ∧
      val (mF fu V) ≤ val V ∧ Real.tan (u / 2) ≤ 2 * val (mF fu V) ∧
      |Real.log (val (mF fu V)) + val (cF fu V L) - Real.log (Real.tan (u / 2))| ≤
        2116 / 10000 / 2 ^ 53 + 121 / 100 / 2 ^ 107 / val V := by
  set v := val V with hv
  set l := val L with hle
  have vpos : 0 < v := lt_of_lt_of_le (by norm_num) v0
  obtain ⟨fh, h0, h6, he, hlo, hup⟩ := h_spec fv (hv ▸ vpos.le) (hv ▸ v1)
  rw [← hv] at he hlo hup
  obtain ⟨fc, vc⟩ := v_half
  -- `q = v/2`
  have fc2 : Fin64 (d64 wHalfI * V) ∧ val (d64 wHalfI * V) = v / 2 := by
    obtain ⟨-, e2⟩ := half_exact fv (by
      rw [← hv, abs_of_pos vpos]
      refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1000 : ℤ) ≤ -54)) ?_
      exact (show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num).le.trans v0) (by
      rw [← hv, abs_of_pos vpos]; exact v1.trans (by norm_num))
    obtain ⟨f, e⟩ := mul_ok fc fv (by
      rw [vc, ← hv, abs_of_nonneg (mul_nonneg (by norm_num) vpos.le)]
      exact le_trans (by linarith only [v1]) (show (1 : ℝ) ≤ 2 ^ 64 by norm_num))
    refine ⟨f, ?_⟩
    obtain ⟨-, e3⟩ := mul_ok fv (show Fin64 (d64 0x3fe0000000000000) from fc) (by
      rw [show val (d64 0x3fe0000000000000) = 1 / 2 from vc, ← hv,
        abs_of_nonneg (mul_nonneg vpos.le (by norm_num))]
      exact le_trans (by linarith only [v1]) (show (1 : ℝ) ≤ 2 ^ 64 by norm_num))
    rw [e, vc, ← hv, mul_comm]
    rw [e3, show val (d64 0x3fe0000000000000) = 1 / 2 from vc, ← hv] at e2
    exact e2
  obtain ⟨fq, vq⟩ := fc2
  set Q := d64 wHalfI * V with hQ
  set q := v / 2 with hq
  have q0 : 0 < q := by positivity
  have qlo : 1 / 2 ^ 55 ≤ q := le_trans (le_of_eq (by norm_num)) (div_le_div_of_nonneg_right v0 (by norm_num))
  have qup : q ≤ 3905 / 10000 := by rw [hq]; linarith only [v1]
  set hh := val (hF fu V) with hhe
  set ht := v ^ 2 * pv Hc (v ^ 2) with hht
  have v2 : v ^ 2 ≤ 61 / 100 := (pow_le_pow_left₀ vpos.le v1 2).trans (by norm_num)
  have ht0 : 0 ≤ ht := le_trans (by positivity) hlo
  -- `t ≈ q·h`
  have qh0 : 0 ≤ q * hh := mul_nonneg q0.le h0
  have qh1 : q * hh ≤ q * (6 / 100) := mul_le_mul_of_nonneg_left h6 q0.le
  obtain ⟨ft, vt⟩ := mul_ok fq fh (by
    rw [vq, ← hhe, abs_of_nonneg qh0]
    exact le_trans (by linarith only [qh1, qup]) (show (1 : ℝ) ≤ 2 ^ 64 by norm_num))
  rw [vq, ← hhe] at vt
  set T := Q * hF fu V with hT
  set t := val T with hte
  have t0 : 0 ≤ t := by rw [vt]; exact rn_nonneg qh0
  have tq : t ≤ q := by
    rw [vt]
    exact rn_le (vq ▸ onGrid_val fq) (le_trans qh1 (by linarith only [q0]))
  have tiny : (1 : ℝ) / 2 ^ 200 ≤ q * (1 / 2 ^ 145) := by
    have n : (1 : ℝ) / 2 ^ 200 = 1 / 2 ^ 55 * (1 / 2 ^ 145) := by norm_num
    rw [n]; exact mul_le_mul_of_nonneg_right qlo (by positivity)
  have te : |t - q * hh| ≤ q * hh / 2 ^ 53 + q * (1 / 2 ^ 145) := by
    rw [vt]; refine (rn_err _).trans ?_
    rw [abs_of_nonneg qh0]; exact add_le_add le_rfl tiny
  -- `m + ml = q + t`
  obtain ⟨fm, fml, em, esum, eml⟩ := ddl_f2s fq ft
    (by rw [vq, abs_of_pos q0]; exact le_trans (by linarith only [qup]) (show (1 : ℝ) ≤ 2 ^ 60 by norm_num))
    (Or.inl (by rw [← hte, vq, abs_of_nonneg t0, abs_of_pos q0]; exact tq))
  have eM : mF fu V = Q + T := rfl
  have eMl : mlF fu V = T - (Q + T - Q) := rfl
  rw [← eMl] at fml esum eml
  rw [← eM] at fm em esum eml
  set m := val (mF fu V) with hm
  set ml := val (mlF fu V) with hml
  rw [vq, ← hte] at em esum
  have mq : q ≤ m := by rw [em]; exact rn_ge (vq ▸ onGrid_val fq) (by linarith only [t0])
  have m0 : 0 < m := lt_of_lt_of_le q0 mq
  rw [abs_of_pos m0] at eml
  have mlb := abs_le.1 eml
  -- `E1`
  have eh := abs_le.1 he
  have hhb : hh ≤ 890 / 10000 * v ^ 2 + (758 / 10000 + 145 / 1000 * v ^ 2) / 2 ^ 53 := by
    linarith only [eh.2, hup]
  have hhu : hh / 2 ^ 53 ≤ (890 / 10000 * v ^ 2 + 1 / 2 ^ 40) / 2 ^ 53 := by
    refine div_le_div_of_nonneg_right (hhb.trans (add_le_add le_rfl ?_)) (by positivity)
    refine le_trans (div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left v2 (by norm_num))) (by positivity)) (by norm_num)
  set E1 := m + ml - q * (1 + ht) with hE1
  have E1b : |E1| ≤ q * ((7581 / 100000 + 234 / 1000 * v ^ 2) / 2 ^ 53) := by
    have id : E1 = (t - q * hh) + q * (hh - ht) := by rw [hE1, esum]; ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos q0]
    have a1 : |t - q * hh| ≤ q * ((890 / 10000 * v ^ 2 + 1 / 2 ^ 40) / 2 ^ 53 + 1 / 2 ^ 145) := by
      refine te.trans ?_
      rw [mul_add, mul_div_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hhu q0.le) le_rfl
    refine (add_le_add a1 (mul_le_mul_of_nonneg_left he q0.le)).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ q0.le
    have n : (1 : ℝ) / 2 ^ 40 / 2 ^ 53 + 1 / 2 ^ 145 + 758 / 10000 / 2 ^ 53 ≤ 7581 / 100000 / 2 ^ 53 := by
      norm_num
    linarith only [n]
  have E1q : |E1| ≤ q * (1 / 2 ^ 54) := by
    refine E1b.trans (mul_le_mul_of_nonneg_left ?_ q0.le)
    refine (div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left v2 (by norm_num))) (by positivity)).trans (by norm_num)
  have mlow : q * (1 + v ^ 2 / 13) * (1 - 1 / 2 ^ 50) ≤ m := by
    have e1 := (abs_le.1 E1q).1
    have s : q * (1 + v ^ 2 / 13) ≤ q * (1 + ht) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlo]) q0.le
    have ge1 : q ≤ q * (1 + v ^ 2 / 13) :=
      le_mul_of_one_le_right q0.le (by
        have : 0 ≤ v ^ 2 / 13 := by positivity
        linarith only [this])
    have n : (1 : ℝ) / 2 ^ 54 + (1 / 2 ^ 51) ≤ 1 / 2 ^ 50 := by norm_num
    have k := mul_le_mul_of_nonneg_left n q0.le
    have k2 := mul_le_mul_of_nonneg_right ge1 (show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity)
    have mm : m + m / 2 ^ 52 ≥ q * (1 + ht) - q * (1 / 2 ^ 54) := by
      have := mlb.2
      rw [hE1] at e1; linarith only [e1, this]
    have mub : m / 2 ^ 52 ≤ q * (1 / 2 ^ 51) := by
      have : m ≤ 2 * q := by
        rw [em]
        exact rn_le (by
          have := onGrid_two_mul (vq ▸ onGrid_val fq)
          exact this) (by linarith only [tq])
      refine (div_le_div_of_nonneg_right this (by positivity)).trans (le_of_eq (by ring))
    linarith only [mm, mub, s, k, k2]
  have E1m : |E1| ≤ m * (2095 / 10000 / 2 ^ 53) := by
    refine E1b.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right mlow (by positivity))
    have n : (7581 / 100000 + 234 / 1000 * v ^ 2) / 2 ^ 53 ≤
        (1 + v ^ 2 / 13) * (1 - 1 / 2 ^ 50) * (2095 / 10000 / 2 ^ 53) := by
      have k : 7581 / 100000 + 234 / 1000 * v ^ 2 ≤ (1 + v ^ 2 / 13) * (1 - 1 / 2 ^ 50) * (2095 / 10000) := by
        have v20 := sq_nonneg v
        linarith only [v2, v20]
      refine (div_le_div_of_nonneg_right k (by positivity)).trans (le_of_eq (by ring))
    exact (mul_le_mul_of_nonneg_left n q0.le).trans_eq (by ring)
  have mup : m ≤ 42 / 100 := by
    have hh1 : q * (1 + ht) ≤ 3905 / 10000 * (1 + 890 / 10000 * (61 / 100)) := by
      refine mul_le_mul qup (add_le_add le_rfl ?_) (by positivity) (by norm_num)
      exact hup.trans (mul_le_mul_of_nonneg_left v2 (by norm_num))
    have a := (abs_le.1 E1q).2
    have b := mul_le_mul_of_nonneg_right qup (show (0 : ℝ) ≤ 1 / 2 ^ 54 by positivity)
    have c := mlb.1
    rw [hE1] at a
    have n : (3905 : ℝ) / 10000 * (1 + 890 / 10000 * (61 / 100)) + 3905 / 10000 * (1 / 2 ^ 54) ≤
        4118 / 10000 := by norm_num
    have d : m - m / 2 ^ 52 ≤ 4118 / 10000 := by linarith only [a, b, c, hh1, n]
    linarith only [d]
  -- the addend `c`
  have mlm : |ml| ≤ m * (1 / 2 ^ 52) := eml.trans_eq (by ring)
  have lm : |l| ≤ m / 2 ^ 51 := by
    have : v ≤ 2 * m := by
      have : v = 2 * q := by rw [hq]; ring
      linarith only [this, mq]
    refine hl.trans ?_
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (le_of_eq (by ring))
  obtain ⟨fcc, cc, c0b, cval⟩ := c_spec fl fm fml (qlo.trans mq) mup mlm lm
  rw [← hm, ← hml, ← hle] at cc c0b
  have mv : m ≤ v := by
    have e : v = 2 * q := by rw [hq]; ring
    rw [em, e]
    exact rn_le (onGrid_two_mul (vq ▸ onGrid_val fq)) (by linarith only [tq])
  obtain ⟨T0, T2, T3, lg⟩ := tan_log (ml := ml) (c := val (cF fu V L)) (l := l) (u := u) hq hht v0 v1 hl hu
    mq mup mlm lm (hE1 ▸ E1q) (hE1 ▸ E1m) cc c0b
  exact ⟨fm, fcc, qlo.trans mq, mup, cval, T0, T2, mv, T3, lg⟩

end Mathri.Special.Invgd.F64
