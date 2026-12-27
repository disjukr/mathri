/-
`1 + Th + Tl` as a double-double in any mode, for `Mathri.Special.Logistic.F64.AnyMode.lgQ`.
-/
module

public import Mathri.Special.Logistic.F64.AnyMode.NoFmaFn
public import Mathri.Special.Logistic.Spec
import Mathri.Special.F64.QuotMaskM.Spec
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.Exact
import Mathri.Special.F64.TrigQuotM
import Mathri.Special.F64.NearU
import Mathri.Special.F64.UlpRel
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.Real.Exp2
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ops
import Mathri.F64.FastSum
import Mathri.F64.ModeOut
public import Mathri.Special.Logistic.F64.AnyMode.NoFma.Arms

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `1 + h` as `s + e`. -/
theorem one_sum (m : Mode) {h : Binary64} (fh : Fin64 h) (hp : 0 < val h) (h71 : val h ≤ 2 ^ 71) :
    let one : Binary64 := ExecFloat.Binary.ofNatBits wOne
    let s := ExecFloat.Binary.add one h m
    let e := if decide (h < one) then ExecFloat.Binary.sub h (ExecFloat.Binary.sub s one m) m
      else ExecFloat.Binary.sub one (ExecFloat.Binary.sub s h m) m
    Fin64 s ∧ |val s - (1 + val h)| ≤ (1 + val h) / 2 ^ 51 ∧ (1 + val h) / 2 ≤ val s ∧ 1 / 2 ≤ val s ∧
      val s ≤ 2 ^ 80 ∧ Fin64 e ∧ |val e - (1 + val h - val s)| ≤ (1 + val h) / 2 ^ 102 := by
  intro one' s' e'
  have big : (2 : ℝ) ^ 80 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 80 = 2 ^ (80 : ℤ) from (zpow_natCast _ 80).symm]
    exact two_pow (by norm_num)
  obtain ⟨one, eo⟩ : ∃ v : Binary64, v = one' := ⟨_, rfl⟩
  have f1 : Fin64 one := eo ▸ of1.1
  have v1 : val one = 1 := eo ▸ of1.2
  obtain ⟨s, hs⟩ : ∃ v, v = ExecFloat.Binary.add one h m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ v, v = (if decide (h < one) then ExecFloat.Binary.sub h (ExecFloat.Binary.sub s one m) m
    else ExecFloat.Binary.sub one (ExecFloat.Binary.sub s h m) m) := ⟨_, rfl⟩
  have es' : s' = s := by rw [hs, eo]
  have ee' : e' = e := by
    show (if decide (h < one') then ExecFloat.Binary.sub h (ExecFloat.Binary.sub s' one' m) m
      else ExecFloat.Binary.sub one' (ExecFloat.Binary.sub s' h m) m) = e
    rw [es', ← eo, he]
  rw [es', ee']
  -- `s = 1 + h`
  have c71 : (2 : ℝ) ^ 71 + 1 ≤ 2 ^ 80 := by norm_num
  have s1 : |val one + val h| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_of_pos (by linarith only [hp])]
    exact le_trans (by linarith only [h71, c71]) big
  obtain ⟨fs, vs⟩ := addM_spec m f1 fh s1
  rw [← hs] at fs vs
  have vs' : val s = Model.roundAt fmt (1 + val h) m := by rw [← v1]; exact vs
  have es : |val s - (1 + val h)| ≤ (1 + val h) / 2 ^ 51 := by
    rw [vs']
    refine (qm_rel m (z := 1 + val h) ?_).trans ?_
    · rw [abs_of_pos (by linarith only [hp])]
      exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans (by linarith only [hp])
    · rw [abs_of_pos (by linarith only [hp]), one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by linarith only [hp]) (by norm_num) (by norm_num)
  have es' := abs_le.1 (es.trans (div_le_div_of_nonneg_left (by linarith only [hp]) (by norm_num)
    (by norm_num : (2 : ℝ) ≤ 2 ^ 51)))
  have slo : (1 + val h) / 2 ≤ val s := by linarith only [es'.1]
  have shalf : 1 / 2 ≤ val s := by linarith only [slo, hp]
  have shi : val s ≤ 2 ^ 80 := by
    have c : 3 / 2 * ((2 : ℝ) ^ 71 + 1) ≤ 2 ^ 80 := by norm_num
    linarith only [es'.2, h71, c]
  -- the error of `s`
  have ee : Fin64 e ∧ |val e - (1 + val h - val s)| ≤ (1 + val h) / 2 ^ 102 := by
    have key : ∀ a b : Binary64, Fin64 a → Fin64 b → val a - val b = 1 + val h - val s →
        Fin64 (ExecFloat.Binary.sub a b m) ∧
          |val (ExecFloat.Binary.sub a b m) - (1 + val h - val s)| ≤ (1 + val h) / 2 ^ 102 := by
      intro a b fa fb eab
      have bz : |1 + val h - val s| ≤ (1 + val h) / 2 ^ 51 := by rw [abs_sub_comm]; exact es
      have bz' : (1 + val h) / 2 ^ 51 ≤ 2 ^ 80 :=
        (div_le_self (by linarith only [hp]) (by norm_num)).trans (by linarith only [h71, c71])
      obtain ⟨f, v⟩ := subM_spec m fa fb (by rw [eab]; exact bz.trans (bz'.trans big))
      refine ⟨f, ?_⟩
      rw [v, eab]
      refine (qm_err m _).trans ?_
      have h2 := mul_le_mul_of_nonneg_left bz (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have t' : (1 : ℝ) / 2 ^ 1000 ≤ (1 + val h) / 2 ^ 200 := by
        refine le_trans ?_ (div_le_div_of_nonneg_right (by linarith only [hp] : (1 : ℝ) ≤ 1 + val h)
          (by positivity))
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have h3 : 1 / 2 ^ 52 * ((1 + val h) / 2 ^ 51) + (1 + val h) / 2 ^ 200 ≤ (1 + val h) / 2 ^ 102 := by
        have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 51) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 102 := by norm_num
        have := mul_le_mul_of_nonneg_right this (by linarith only [hp] : (0 : ℝ) ≤ 1 + val h)
        linarith only [this]
      linarith only [h2, h3, t']
    have g1 : OnGrid (1 : ℝ) := onGrid_one
    by_cases c : h < one
    · have ce : e = ExecFloat.Binary.sub h (ExecFloat.Binary.sub s one m) m := by
        rw [he, ite_eq_left (decide_eq_true c)]
      have h1 : val h < 1 := v1 ▸ (lt_iff fh f1).1 c
      have s2 : val s ≤ 2 := by
        have := Model.roundAt_mono fmt (show 1 + val h ≤ 2 * 1 by linarith only [h1]) m
        rwa [roundAtM_of_onGrid m (onGrid_two_mul g1), ← vs', mul_one] at this
      have g : OnGrid (val s - val one) := by
        rw [v1, ← sterbenz (onGrid_val fs) g1 (by linarith only [s2]) (by linarith only [shalf])]
        exact onGrid_roundAt _
      have bsub : |val s - val one| ≤ 2 ^ (1023 : ℤ) := by
        rw [v1, abs_le]
        have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
        have t2 : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
          (zpow_one (2 : ℝ)).symm.le.trans (two_pow (by norm_num))
        exact ⟨by linarith only [shalf, this], by linarith only [s2, t2]⟩
      obtain ⟨fb, vb⟩ := subM_exact m fs f1 bsub g
      rw [ce]
      exact key h _ fh fb (by rw [vb, v1]; ring)
    · have ce : e = ExecFloat.Binary.sub one (ExecFloat.Binary.sub s h m) m := by
        rw [he, ite_eq_right (by simpa using c)]
      have h1 : 1 ≤ val h := v1 ▸ not_lt.1 (mt (lt_iff fh f1).2 c)
      have s2 : val s ≤ 2 * val h := by
        have := Model.roundAt_mono fmt (show 1 + val h ≤ 2 * val h by linarith only [h1]) m
        rwa [roundAtM_of_onGrid m (onGrid_two_mul (onGrid_val fh)), ← vs'] at this
      have sh : val h ≤ val s := by
        have := Model.roundAt_mono fmt (show val h ≤ 1 + val h by linarith only []) m
        rwa [roundAtM_of_onGrid m (onGrid_val fh), ← vs'] at this
      have g : OnGrid (val s - val h) := by
        rw [← sterbenz (onGrid_val fs) (onGrid_val fh) s2 (by linarith only [sh, hp])]
        exact onGrid_roundAt _
      have bsub : |val s - val h| ≤ 2 ^ (1023 : ℤ) := by
        rw [abs_of_nonneg (by linarith only [sh])]
        exact le_trans (by linarith only [shi, hp]) big
      obtain ⟨fb, vb⟩ := subM_exact m fs fh bsub g
      rw [ce]
      exact key one _ f1 fb (by rw [vb, v1]; ring)
  exact ⟨fs, es, slo, shalf, shi, ee.1, ee.2⟩

/-- `1 + h + l` for `h + l = Th + Tl`, as the double-double `s + e2`. -/
theorem one_plus (m : Mode) {Th Tl : Binary64} (fA : Fin64 Th) (fB : Fin64 Tl)
    (A0 : (2 : ℝ) ^ (-70 : ℤ) ≤ val Th)
    (A1 : val Th ≤ 2 ^ (70 : ℤ)) (hB : |val Tl| ≤ val Th / 2 ^ 11) :
    Fin64 (lgS m Th Tl) ∧ Fin64 (lgS2 m Th Tl) ∧
      |val (lgS m Th Tl) + val (lgS2 m Th Tl) - (1 + val Th + val Tl)| ≤ (1 + val Th) / 2 ^ 90 ∧
      |val (lgS2 m Th Tl)| ≤ val (lgS m Th Tl) / 2 ^ 45 ∧ 1 / 2 ≤ val (lgS m Th Tl) ∧
      val (lgS m Th Tl) ≤ 2 ^ (80 : ℤ) := by
  obtain ⟨one, eo⟩ : ∃ v : Binary64, v = ExecFloat.Binary.ofNatBits wOne := ⟨_, rfl⟩
  have f1 : Fin64 one := eo ▸ of1.1
  have v1 : val one = 1 := eo ▸ of1.2
  obtain ⟨h, hh⟩ : ∃ v, v = ExecFloat.Binary.add Th Tl m := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ v, v = ExecFloat.Binary.sub Tl (ExecFloat.Binary.sub h Th m) m := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ v, v = ExecFloat.Binary.add one h m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ v, v = (if decide (h < one) then ExecFloat.Binary.sub h (ExecFloat.Binary.sub s one m) m
    else ExecFloat.Binary.sub one (ExecFloat.Binary.sub s h m) m) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ v, v = ExecFloat.Binary.add e l m := ⟨_, rfl⟩
  have eS : lgS m Th Tl = s := by rw [hs, hh, eo]; rfl
  have eS2 : lgS2 m Th Tl = e2 := by
    unfold lgS2
    dsimp only
    rw [he2, he, hl, ← eo, eS, hh]
  rw [eS, eS2]
  have p70 : (2 : ℝ) ^ (70 : ℤ) = 2 ^ 70 := zpow_natCast _ 70
  have m70 : (2 : ℝ) ^ (-70 : ℤ) = 1 / 2 ^ 70 := by rw [zpow_neg, one_div]; norm_cast
  have p80 : (2 : ℝ) ^ (80 : ℤ) = 2 ^ 80 := zpow_natCast _ 80
  have big : (2 : ℝ) ^ (80 : ℤ) ≤ 2 ^ (1023 : ℤ) := two_pow (by norm_num)
  rw [p80] at big ⊢
  rw [m70] at A0; rw [p70] at A1
  generalize hA : val Th = A at *
  have Ap : 0 < A := lt_of_lt_of_le (by positivity) A0
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ A / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right A0 (by positivity))
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have bB := abs_le.1 hB
  have c11 : A / 2 ^ 11 ≤ A := div_le_self Ap.le (by norm_num)
  -- `h`
  have sAB : |val Th + val Tl| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ big
    rw [hA, abs_le]
    exact ⟨by linarith only [bB.1, c11, Ap], by linarith only [bB.2, c11, A1, Ap]⟩
  obtain ⟨fh, vh⟩ := addM_spec m fA fB sAB
  rw [← hh] at fh vh
  have eh : |val h - (A + val Tl)| ≤ A / 2 ^ 51 := by
    rw [vh, hA]
    refine (qm_err m _).trans ?_
    have h1 : |A + val Tl| ≤ 3 / 2 * A := by
      have : A / 2 ^ 11 ≤ A / 2 := div_le_div_of_nonneg_left Ap.le (by norm_num) (by norm_num)
      rw [abs_le]
      exact ⟨by linarith only [bB.1, this, Ap], by linarith only [bB.2, this, Ap]⟩
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h3 : 1 / 2 ^ 52 * (3 / 2 * A) + A / 2 ^ 200 ≤ A / 2 ^ 51 := by
      have : (1 : ℝ) / 2 ^ 52 * (3 / 2) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 51 := by norm_num
      have := mul_le_mul_of_nonneg_right this Ap.le
      linarith only [this]
    linarith only [h2, h3, tiny]
  have hb : |val h - A| ≤ A / 2 ^ 10 := by
    have h1 := abs_sub_le (val h) (A + val Tl) A
    rw [add_sub_cancel_left] at h1
    have h2 : A / 2 ^ 51 + A / 2 ^ 11 ≤ A / 2 ^ 10 := by
      have : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 11 ≤ 1 / 2 ^ 10 := by norm_num
      have := mul_le_mul_of_nonneg_right this Ap.le
      linarith only [this]
    linarith only [h1, h2, eh, hB]
  have c10 : A / 2 ^ 10 ≤ A / 2 := div_le_div_of_nonneg_left Ap.le (by norm_num) (by norm_num)
  have hb' := abs_le.1 (hb.trans c10)
  have hp : 0 < val h := by linarith only [hb'.1, Ap]
  have hle : val h ≤ 2 * A := by linarith only [hb'.2, Ap]
  -- `d = h - Th`, exact
  have gd : OnGrid (val h - val Th) := by
    rw [← sterbenz (onGrid_val fh) (onGrid_val fA) (by rw [hA]; exact hle)
      (by rw [hA]; linarith only [hb'.1, Ap])]
    exact onGrid_roundAt _
  have bd : |val h - val Th| ≤ A / 2 ^ 10 := by rwa [hA]
  obtain ⟨fd, vd⟩ := subM_exact m fh fA
    (bd.trans (le_trans (le_trans (c10.trans (by linarith only [A1, Ap] : A / 2 ≤ 2 ^ 80)) (le_of_eq rfl)) big)) gd
  -- `l`
  have eBd : |val Tl - (val h - A)| ≤ A / 2 ^ 51 := by
    have e : val Tl - (val h - A) = -(val h - (A + val Tl)) := by ring
    rw [e, abs_neg]; exact eh
  have small51 : A / 2 ^ 51 ≤ 2 ^ 80 :=
    (div_le_self Ap.le (by norm_num)).trans (A1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fl, vl⟩ := subM_spec m fB fd (by rw [vd, hA]; exact eBd.trans (small51.trans big))
  rw [← hl] at fl vl
  have el : |val l - (val Tl - (val h - A))| ≤ A / 2 ^ 102 := by
    rw [vl, vd, hA]
    refine (qm_err m _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left eBd (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h3 : 1 / 2 ^ 52 * (A / 2 ^ 51) + A / 2 ^ 200 ≤ A / 2 ^ 102 := by
      have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 51) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 102 := by norm_num
      have := mul_le_mul_of_nonneg_right this Ap.le
      linarith only [this]
    linarith only [h2, h3, tiny]
  have bl : |val l| ≤ A / 2 ^ 50 := by
    have h1 := abs_sub_abs_le_abs_sub (val l) (val Tl - (val h - A))
    have h2 : A / 2 ^ 102 + A / 2 ^ 51 ≤ A / 2 ^ 50 := by
      have : (1 : ℝ) / 2 ^ 102 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
      have := mul_le_mul_of_nonneg_right this Ap.le
      linarith only [this]
    linarith only [h1, h2, el, eBd]
  have h71 : val h ≤ 2 ^ 71 := by
    refine hle.trans (le_trans (mul_le_mul_of_nonneg_left A1 (by norm_num)) (le_of_eq ?_))
    rw [← pow_succ']
  have c71 : (2 : ℝ) ^ 71 + 1 ≤ 2 ^ 80 := by norm_num
  have K := one_sum m fh hp h71
  dsimp only at K
  rw [← eo, ← hs, ← he] at K
  obtain ⟨fs, es, slo, shalf, shi, ee⟩ := K
  obtain ⟨fe, ee⟩ := ee
  -- `e2 = e + l`
  have h1A : 1 + val h ≤ 2 * (1 + A) := by linarith only [hle, Ap]
  have be : |val e| ≤ (1 + val h) / 2 ^ 50 := by
    have h1 := abs_sub_abs_le_abs_sub (val e) (1 + val h - val s)
    have h2 : |1 + val h - val s| ≤ (1 + val h) / 2 ^ 51 := by rw [abs_sub_comm]; exact es
    have h3 : (1 + val h) / 2 ^ 102 + (1 + val h) / 2 ^ 51 ≤ (1 + val h) / 2 ^ 50 := by
      have : (1 : ℝ) / 2 ^ 102 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
      have := mul_le_mul_of_nonneg_right this (by linarith only [hp] : (0 : ℝ) ≤ 1 + val h)
      linarith only [this]
    linarith only [h1, h2, h3, ee]
  have bel : |val e + val l| ≤ (1 + val h) / 2 ^ 48 := by
    refine (abs_add_le _ _).trans ?_
    have h1 : A / 2 ^ 50 ≤ 2 * (1 + val h) / 2 ^ 50 :=
      div_le_div_of_nonneg_right (by linarith only [hb'.1, hp]) (by positivity)
    have h2 : (1 + val h) / 2 ^ 50 + 2 * (1 + val h) / 2 ^ 50 ≤ (1 + val h) / 2 ^ 48 := by
      have : (1 : ℝ) / 2 ^ 50 + 2 * (1 / 2 ^ 50) ≤ 1 / 2 ^ 48 := by norm_num
      have := mul_le_mul_of_nonneg_right this (by linarith only [hp] : (0 : ℝ) ≤ 1 + val h)
      linarith only [this]
    linarith only [be, bl, h1, h2]
  obtain ⟨f2, v2⟩ := addM_spec m fe fl (by
    refine bel.trans (le_trans ?_ big)
    exact (div_le_self (by linarith only [hp]) (by norm_num)).trans (by linarith only [h71, c71]))
  rw [← he2] at f2 v2
  have e2e : |val e2 - (val e + val l)| ≤ (1 + val h) / 2 ^ 99 := by
    rw [v2]
    refine (qm_err m _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left bel (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have t' : (1 : ℝ) / 2 ^ 1000 ≤ (1 + val h) / 2 ^ 200 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (by linarith only [hp] : (1 : ℝ) ≤ 1 + val h)
        (by positivity))
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 : 1 / 2 ^ 52 * ((1 + val h) / 2 ^ 48) + (1 + val h) / 2 ^ 200 ≤ (1 + val h) / 2 ^ 99 := by
      have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 48) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 99 := by norm_num
      have := mul_le_mul_of_nonneg_right this (by linarith only [hp] : (0 : ℝ) ≤ 1 + val h)
      linarith only [this]
    linarith only [h2, h3, t']
  refine ⟨fs, f2, ?_, ?_, shalf, shi⟩
  · have e3 : val s + val e2 - (1 + A + val Tl) =
        (val e2 - (val e + val l)) + (val e - (1 + val h - val s)) +
          (val l - (val Tl - (val h - A))) := by ring
    rw [e3]
    have h1 := abs_add_le (val e2 - (val e + val l) + (val e - (1 + val h - val s)))
      (val l - (val Tl - (val h - A)))
    have h2 := abs_add_le (val e2 - (val e + val l)) (val e - (1 + val h - val s))
    have h3 : (1 + val h) / 2 ^ 99 + (1 + val h) / 2 ^ 102 ≤ 2 * (1 + A) / 2 ^ 98 := by
      have a : (1 + val h) / 2 ^ 102 ≤ (1 + val h) / 2 ^ 99 :=
        div_le_div_of_nonneg_left (by linarith only [hp]) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have b : (1 + val h) / 2 ^ 98 ≤ 2 * (1 + A) / 2 ^ 98 :=
        div_le_div_of_nonneg_right h1A (by positivity)
      have c : (1 + val h) / 2 ^ 99 + (1 + val h) / 2 ^ 99 = (1 + val h) / 2 ^ 98 := by ring
      linarith only [a, b, c]
    have h4 : 2 * (1 + A) / 2 ^ 98 + A / 2 ^ 102 ≤ (1 + A) / 2 ^ 90 := by
      have a : A / 2 ^ 102 ≤ (1 + A) / 2 ^ 102 :=
        div_le_div_of_nonneg_right (by linarith only []) (by positivity)
      have : (2 : ℝ) / 2 ^ 98 + 1 / 2 ^ 102 ≤ 1 / 2 ^ 90 := by norm_num
      have := mul_le_mul_of_nonneg_right this (by linarith only [Ap] : (0 : ℝ) ≤ 1 + A)
      linarith only [a, this]
    linarith only [h1, h2, h3, h4, e2e, ee, el]
  · have h1 := abs_sub_abs_le_abs_sub (val e2) (val e + val l)
    have h2 : (1 + val h) / 2 ^ 99 + (1 + val h) / 2 ^ 48 ≤ (1 + val h) / 2 / 2 ^ 45 := by
      have : (1 : ℝ) / 2 ^ 99 + 1 / 2 ^ 48 ≤ 1 / 2 / 2 ^ 45 := by norm_num
      have := mul_le_mul_of_nonneg_right this (by linarith only [hp] : (0 : ℝ) ≤ 1 + val h)
      linarith only [this]
    have h3 : (1 + val h) / 2 / 2 ^ 45 ≤ val s / 2 ^ 45 := div_le_div_of_nonneg_right slo (by positivity)
    linarith only [h1, h2, h3, e2e, bel]

end Mathri.Special.Logistic.F64.AnyMode
