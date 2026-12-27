/-
The main arm of `Mathri.Special.Exprel.F64.AnyMode.sqF`: `-1 < x < 2^104` with `|x| ≥ 2^-18`.
-/
module

public import Mathri.Special.Exprel.F64.AnyMode.NoFmaFn
public import Mathri.Special.Exprel.Promise
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.ModeFix
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Ops
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Special.Exprel Mathri.Special.Logistic
  Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

theorem cOne : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  push_cast at v; exact ⟨f, v⟩

theorem big_le {a : ℝ} (h : a ≤ 2 ^ 200) : a ≤ 2 ^ (1023 : ℤ) :=
  h.trans ((zpow_natCast (2 : ℝ) 200).symm.le.trans
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

theorem tiny_le {z : ℝ} (h : 1 / 2 ^ 500 ≤ z) : (2 : ℝ) ^ (-1000 : ℤ) ≤ z := by
  refine le_trans ?_ h
  rw [show (1 : ℝ) / 2 ^ 500 = 2 ^ (-500 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A grid value above `-1` is at least `2^-53` above it. -/
theorem above_m1 {x : ℝ} (g : OnGrid x) (h : -1 < x) : 1 / 2 ^ 53 ≤ 1 + x := by
  by_cases c : -(1 / 2) < x
  · have : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 := by norm_num
    linarith only [c, this]
  · obtain ⟨n, hn⟩ := exists_int_of_le g (-1) (by
      rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_neg (by linarith only [c])]
      linarith only [c])
    rw [show (2 : ℝ) ^ (-1 - 52 : ℤ) = 1 / 2 ^ 53 by norm_num] at hn
    have h1 : -(2 ^ 53 : ℝ) < n := by rw [hn] at h; linarith only [h]
    have h2 : -(2 ^ 53 : ℤ) + 1 ≤ n := by
      have : -(2 ^ 53 : ℤ) < n := by exact_mod_cast h1
      omega
    have h3 : -(2 ^ 53 : ℝ) + 1 ≤ n := by exact_mod_cast h2
    rw [hn]; linarith only [h3]

/-- `s - 1` is a binary64 value for a binary64 `1 ≤ s < 2^53`. -/
theorem onGrid_sub_one {s : ℝ} (g : OnGrid s) (h1 : 1 ≤ s) (h2 : s < 2 ^ 53) : OnGrid (s - 1) := by
  have s0 : 0 < s := by linarith only [h1]
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = Int.log 2 s := ⟨_, rfl⟩
  have lo : (2 : ℝ) ^ E ≤ s := by
    rw [hE]; exact_mod_cast Int.zpow_log_le_self (by norm_num : 1 < 2) s0
  have E0 : 0 ≤ E := by
    rw [hE]
    have : (2 : ℕ) ^ (0 : ℤ) ≤ s := by simpa using h1
    exact (Int.zpow_le_iff_le_log (by norm_num) s0).1 this
  have E53 : E < 53 := by
    by_contra c
    have := (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (not_lt.1 c)).trans lo
    rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num] at this
    linarith only [this, h2]
  obtain ⟨n, hn⟩ := exists_int_of_le g E (by rwa [abs_of_pos s0])
  have p : (0 : ℝ) < 2 ^ (E - 52) := two_zpow_pos _
  have q : ((2 ^ (52 - E).toNat : ℤ) : ℝ) * 2 ^ (E - 52) = 1 := by
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
      show ((52 - E).toNat : ℤ) + (E - 52) = 0 by omega, zpow_zero]
  have e : s - 1 = ((n - 2 ^ (52 - E).toNat : ℤ) : ℝ) * 2 ^ (E - 52) := by
    rw [Int.cast_sub, sub_mul, q, ← hn]
  have b : |((n - 2 ^ (52 - E).toNat : ℤ) : ℝ)| < 2 ^ 53 := by
    have nn : (n : ℝ) < 2 ^ 53 := by
      have hi : s < 2 ^ (E + 1) := by
        rw [hE]; exact_mod_cast Int.lt_zpow_succ_log_self (by norm_num : 1 < 2) s
      have : (n : ℝ) * 2 ^ (E - 52) < 2 ^ 53 * 2 ^ (E - 52) := by
        rw [← hn, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        rwa [show ((53 : ℕ) : ℤ) + (E - 52) = E + 1 by omega]
      exact lt_of_mul_lt_mul_right this p.le
    have m0 : (0 : ℝ) ≤ ((n - 2 ^ (52 - E).toNat : ℤ) : ℝ) := by
      refine nonneg_of_mul_nonneg_left ?_ p
      rw [← e]; linarith only [h1]
    rw [abs_of_nonneg m0, Int.cast_sub]
    have : (0 : ℝ) ≤ ((2 ^ (52 - E).toNat : ℤ) : ℝ) := by positivity
    linarith only [nn, this]
  rw [e]
  refine onGrid_of_int _ _ ?_ (by omega)
  rw [← Int.cast_abs] at b; exact_mod_cast b

/-- `1 + x` as `t + et`. -/
theorem sum1 (m : Mode) {x : Binary64} (fx : Fin64 x) (hx1 : -1 < val x) (hx2 : val x < 2 ^ 104) :
    let t := ExecFloat.Binary.add (f64w wOne) x m
    let et := if decide (x < f64w wOne) then ExecFloat.Binary.sub x (ExecFloat.Binary.sub t (f64w wOne) m) m
      else ExecFloat.Binary.sub (f64w wOne) (ExecFloat.Binary.sub t x m) m
    Fin64 t ∧ Fin64 et ∧ |val t - (1 + val x)| ≤ (1 + val x) / 2 ^ 51 ∧
      |val t + val et - (1 + val x)| ≤ (1 + val x) / 2 ^ 100 ∧
      |val et| ≤ (1 + val x) / 2 ^ 50 ∧ 1 / 2 ^ 53 ≤ 1 + val x := by
  intro t' et'
  obtain ⟨one, eo⟩ : ∃ v : Binary64, v = f64w wOne := ⟨_, rfl⟩
  have f1 : Fin64 one := eo ▸ cOne.1
  have v1 : val one = 1 := eo ▸ cOne.2
  obtain ⟨t, ht⟩ : ∃ v, v = ExecFloat.Binary.add one x m := ⟨_, rfl⟩
  have et1 : t' = t := by rw [ht, eo]
  have ee1 : et' = if decide (x < one) then ExecFloat.Binary.sub x (ExecFloat.Binary.sub t one m) m
      else ExecFloat.Binary.sub one (ExecFloat.Binary.sub t x m) m := by
    show (if decide (x < f64w wOne) then ExecFloat.Binary.sub x (ExecFloat.Binary.sub t' (f64w wOne) m) m
      else ExecFloat.Binary.sub (f64w wOne) (ExecFloat.Binary.sub t' x m) m) = _
    rw [et1, eo]
  rw [et1, ee1]
  have gx := onGrid_val fx
  have low := above_m1 gx hx1
  have p0 : 0 < 1 + val x := lt_of_lt_of_le (by positivity) low
  have B : 1 + val x ≤ 2 ^ 105 := by
    have : (2 : ℝ) ^ 104 + 1 ≤ 2 ^ 105 := by norm_num
    linarith only [hx2, this]
  have c200 : (2 : ℝ) ^ 110 ≤ 2 ^ 200 := by norm_num
  have c105 : (2 : ℝ) ^ 105 * 4 ≤ 2 ^ 110 := by norm_num
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ (1 + val x) / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right low (by positivity))
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have s1 : |val one + val x| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_of_pos p0]; exact big_le (by linarith only [B, c105, c200])
  obtain ⟨ft, vt⟩ := addM_spec m f1 fx s1
  rw [← ht, v1] at vt; rw [← ht] at ft
  have et : |val t - (1 + val x)| ≤ (1 + val x) / 2 ^ 51 := by
    rw [vt]
    refine (qm_rel m (tiny_le ?_)).trans ?_
    · rw [abs_of_pos p0]
      exact le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) low
    · rw [abs_of_pos p0, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left p0.le (by norm_num) (by norm_num)
  have et' := abs_le.1 (et.trans (div_le_div_of_nonneg_left p0.le (by norm_num)
    (by norm_num : (2 : ℝ) ≤ 2 ^ 51)))
  have tpos : 0 < val t := by linarith only [et'.1, p0]
  -- the difference that is exact, and the error of `t`
  have key : ∀ a b : Binary64, Fin64 a → Fin64 b → val a - val b = 1 + val x - val t →
      Fin64 (ExecFloat.Binary.sub a b m) ∧
        |val (ExecFloat.Binary.sub a b m) - (1 + val x - val t)| ≤ (1 + val x) / 2 ^ 100 := by
    intro a b fa fb eab
    have bz : |1 + val x - val t| ≤ (1 + val x) / 2 ^ 51 := by rw [abs_sub_comm]; exact et
    have bz' : (1 + val x) / 2 ^ 51 ≤ 2 ^ 105 := (div_le_self p0.le (by norm_num)).trans B
    obtain ⟨f, v⟩ := subM_spec m fa fb (by
      rw [eab]; exact big_le (bz.trans (bz'.trans (by linarith only [c105, c200]))))
    refine ⟨f, ?_⟩
    rw [v, eab]
    refine (qm_err m _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left bz (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h3 : 1 / 2 ^ 52 * ((1 + val x) / 2 ^ 51) + (1 + val x) / 2 ^ 200 ≤ (1 + val x) / 2 ^ 100 := by
      have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 51) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 100 := by norm_num
      have := mul_le_mul_of_nonneg_right this p0.le
      linarith only [this]
    linarith only [h2, h3, tiny]
  have g1 : OnGrid (1 : ℝ) := onGrid_one
  have ee : ∃ e, e = (if decide (x < one) then ExecFloat.Binary.sub x (ExecFloat.Binary.sub t one m) m
      else ExecFloat.Binary.sub one (ExecFloat.Binary.sub t x m) m) ∧ Fin64 e ∧
      |val e - (1 + val x - val t)| ≤ (1 + val x) / 2 ^ 100 := by
    refine ⟨_, rfl, ?_⟩
    by_cases c : x < one
    · rw [ite_eq_left (decide_eq_true c)]
      have h1 : val x < 1 := v1 ▸ (lt_iff fx f1).1 c
      have g : OnGrid (val t - val one) := by
        rw [v1]
        by_cases c2 : -(1 / 2) < val x
        · have lo : 1 / 2 ≤ val t := by
            have := Model.roundAt_mono fmt (show (2 : ℝ) ^ (-1 : ℤ) ≤ 1 + val x by
              rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [c2]) m
            rwa [roundAtM_of_onGrid m (by simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num)),
              ← vt, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at this
          have hi : val t ≤ 2 := by
            have := Model.roundAt_mono fmt (show 1 + val x ≤ 2 * 1 by linarith only [h1]) m
            rwa [roundAtM_of_onGrid m (onGrid_two_mul g1), ← vt, mul_one] at this
          rw [← sterbenz (onGrid_val ft) g1 (by linarith only [hi]) (by linarith only [lo])]
          exact onGrid_roundAt _
        · have gs : OnGrid (1 + val x) := by
            have e : 1 + val x = 1 - -val x := by ring
            rw [e, ← sterbenz g1 (onGrid_neg gx) (by linarith only [c2]) (by linarith only [hx1])]
            exact onGrid_roundAt _
          have : val t = 1 + val x := by rw [vt, roundAtM_of_onGrid m gs]
          rw [this, add_sub_cancel_left]; exact gx
      have bsub : |val t - val one| ≤ 2 ^ (1023 : ℤ) := by
        rw [v1]
        refine big_le ((abs_sub _ _).trans ?_)
        rw [abs_of_pos tpos, abs_one]
        have h4 : val t ≤ 2 * (1 + val x) := by linarith only [et'.2, p0]
        linarith only [h4, B, c105, c200, (by norm_num : (1 : ℝ) ≤ 2 ^ 105)]
      obtain ⟨fb, vb⟩ := subM_exact m ft f1 bsub g
      exact key x _ fx fb (by rw [vb, v1]; ring)
    · rw [ite_eq_right (by simpa using c)]
      have h1 : 1 ≤ val x := v1 ▸ not_lt.1 (mt (lt_iff fx f1).2 c)
      have s2 : val t ≤ 2 * val x := by
        have := Model.roundAt_mono fmt (show 1 + val x ≤ 2 * val x by linarith only [h1]) m
        rwa [roundAtM_of_onGrid m (onGrid_two_mul gx), ← vt] at this
      have sh : val x ≤ val t := by
        have := Model.roundAt_mono fmt (show val x ≤ 1 + val x by linarith only []) m
        rwa [roundAtM_of_onGrid m gx, ← vt] at this
      have g : OnGrid (val t - val x) := by
        rw [← sterbenz (onGrid_val ft) gx s2 (by linarith only [sh, h1])]
        exact onGrid_roundAt _
      have bsub : |val t - val x| ≤ 2 ^ (1023 : ℤ) := by
        rw [abs_of_nonneg (by linarith only [sh])]
        exact big_le (by linarith only [s2, hx2, c105, c200,
          (by norm_num : (2 : ℝ) ^ 104 ≤ 2 ^ 105)])
      obtain ⟨fb, vb⟩ := subM_exact m ft fx bsub g
      exact key one _ f1 fb (by rw [vb, v1]; ring)
  obtain ⟨e, he, fe, ee⟩ := ee
  rw [← he]
  refine ⟨ft, fe, et, ?_, ?_, low⟩
  · rw [show val t + val e - (1 + val x) = val e - (1 + val x - val t) by ring]; exact ee
  · have h1 := abs_sub_abs_le_abs_sub (val e) (1 + val x - val t)
    have h2 : |1 + val x - val t| ≤ (1 + val x) / 2 ^ 51 := by rw [abs_sub_comm]; exact et
    have h3 : (1 + val x) / 2 ^ 100 + (1 + val x) / 2 ^ 51 ≤ (1 + val x) / 2 ^ 50 := by
      have : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
      have := mul_le_mul_of_nonneg_right this p0.le
      linarith only [this]
    linarith only [h1, h2, h3, ee]

end Mathri.Special.Exprel.F64.AnyMode
