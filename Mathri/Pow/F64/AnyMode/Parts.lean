/-
The steps of the exponential of the binary64 powers around the bracket, in any rounding mode: the
two
parts of `fma(T, q, T)` (`two_part`), the word of the table index (`word_of`), and the size of the
entry (`entry_size`).
-/
module

public import Mathri.Pow.F64.AnyMode.Fn
public import Mathri.Pow.F64.CR.FastKer
public import Mathri.F64.ModeNear
public import Mathri.F64.ProdM
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (tabW)

set_option exponentiation.threshold 2000

theorem rnd' (md : Mode) (z : ℝ) :
    |Model.roundAt fmt z md - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 1060 := by
  refine (roundAtM_err md z).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [u]; norm_num
  · rw [η]; norm_num

/-- `fma(T, q, T)` (or `T·q + T`) and what it drops, for the entry `T` near `2^N`. -/
theorem two_part (md : Mode) (f : Bool) {T q Tt : Binary64} {N τ κ X : ℝ} (fT : Fin64 T) (fq : Fin64 q)
    (t0 : 1 / 2 ^ 900 ≤ val T) (t1 : val T ≤ 2 ^ (900 : ℤ)) (q1 : |val q| ≤ 15 / 10000)
    (hTt : |val Tt| ≤ 1 / 2 ^ 53)
    (tab : |val T * (1 + val Tt) - (2 : ℝ) ^ N| ≤ val T / 2 ^ 89)
    (qe : |val q - ((1 + val Tt) * (2 : ℝ) ^ τ - 1)| ≤ κ - 1 / 2 ^ 88)
    (hτ : |τ| ≤ 1 / 500) (eX : X = N + τ) :
    let h := maM md f T q T
    let l' := if f then ExecFloat.Binary.fma T q (-(ExecFloat.Binary.sub h T md)) md
      else ExecFloat.Binary.sub (ExecFloat.Binary.mul T q md) (ExecFloat.Binary.sub h T md) md
    Fin64 h ∧ Fin64 l' ∧ |val h + val l' - (2 : ℝ) ^ X| ≤ (1005 / 1000 * κ +
        (if f then 1 / 2 ^ 90 else 51 / 100 / 2 ^ 60)) * (2 : ℝ) ^ X ∧
      |val l'| ≤ (2 : ℝ) ^ X / 2 ^ 49 := by
  intro h l'
  have big : (2 : ℝ) ^ (900 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 900 + 123 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (zpow_nonneg (by norm_num) _)
  have Tp : 0 < val T := lt_of_lt_of_le (by positivity) t0
  have aT : |val T| = val T := abs_of_pos Tp
  have g900 : (0 : ℝ) < 2 ^ (900 : ℤ) := zpow_pos (by norm_num) _
  have Tq : |val T * val q| ≤ val T * (15 / 10000) := by
    rw [abs_mul, aT]; exact mul_le_mul_of_nonneg_left q1 Tp.le
  have b1 : |val T * val q + val T| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_add_le (val T * val q) (val T)
    rw [aT] at this
    linarith only [this, Tq, t1, big, g900]
  have s200 : (1 : ℝ) / 2 ^ 1060 ≤ val T / 2 ^ 100 / 4 := by
    have := div_le_div_of_nonneg_right t0 (by positivity : (0 : ℝ) ≤ 2 ^ 102)
    rw [div_div, ← pow_add] at this
    rw [show val T / 2 ^ 100 / 4 = val T / 2 ^ 102 by rw [div_div]; norm_num]
    exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) this
  have g1000 : val T * (15 / 10000) ≤ 2 ^ (1023 : ℤ) := by linarith only [t1, big, g900, Tp]
  obtain ⟨fm, em⟩ := mulM_err md fT fq (Tq.trans g1000)
  have em' : |val (ExecFloat.Binary.mul T q md) - val T * val q| ≤ val T / 2 ^ 61 := by
    have a := em.trans (add_le_add (mul_le_mul_of_nonneg_left Tq (by rw [u]; norm_num))
      (le_of_eq (show 2 * η = 1 / 2 ^ 1074 by rw [η]; norm_num)))
    have b : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1060 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have c : 2 * u * (val T * (15 / 10000)) + val T / 2 ^ 100 / 4 ≤ val T / 2 ^ 61 := by
      have e : 2 * u * (val T * (15 / 10000)) + val T / 2 ^ 100 / 4 =
          val T * (2 * u * (15 / 10000) + 1 / 2 ^ 102) := by ring
      rw [e, div_eq_mul_one_div (val T)]
      exact mul_le_mul_of_nonneg_left (by rw [u]; norm_num) Tp.le
    linarith only [a, b, c, s200]
  have mb : |val (ExecFloat.Binary.mul T q md)| ≤ val T * (16 / 10000) := by
    have := abs_le_of_sub em'
    have s : val T / 2 ^ 61 ≤ val T * (1 / 10000) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) Tp.le
    linarith only [this, Tq, s]
  obtain ⟨fh, eh⟩ : Fin64 (maM md f T q T) ∧ |val (maM md f T q T) - (val T * val q + val T)| ≤
      1 / 4503599627370496 * |val T * val q + val T| + (if f then 0 else val T / 2 ^ 60) +
        1 / 2 ^ 1060 := by
    cases f with
    | true =>
      obtain ⟨fh, vh⟩ := fmaM_val md fT fq fT b1
      refine ⟨fh, ?_⟩
      change |val (ExecFloat.Binary.fma T q T md) - _| ≤ _
      rw [vh, ite_eq_left rfl, add_zero]; exact rnd' md _
    | false =>
      have b : |val (ExecFloat.Binary.mul T q md) + val T| ≤ 2 ^ (1023 : ℤ) := by
        have := abs_add_le (val (ExecFloat.Binary.mul T q md)) (val T)
        rw [aT] at this
        linarith only [this, mb, t1, big, g900, Tp]
      obtain ⟨fh, vh⟩ := addM_spec md fm fT b
      refine ⟨fh, ?_⟩
      change |val (ExecFloat.Binary.add (ExecFloat.Binary.mul T q md) T md) - _| ≤ _
      rw [vh, ite_eq_right Bool.false_ne_true]
      have a := rnd' md (val (ExecFloat.Binary.mul T q md) + val T)
      have c := abs_add_le (val T * val q + val T) (val (ExecFloat.Binary.mul T q md) - val T * val q)
      rw [show val T * val q + val T + (val (ExecFloat.Binary.mul T q md) - val T * val q) =
        val (ExecFloat.Binary.mul T q md) + val T by ring] at c
      have d := abs_add_le (Model.roundAt fmt (val (ExecFloat.Binary.mul T q md) + val T) md -
        (val (ExecFloat.Binary.mul T q md) + val T)) (val (ExecFloat.Binary.mul T q md) - val T * val q)
      rw [show Model.roundAt fmt (val (ExecFloat.Binary.mul T q md) + val T) md -
        (val (ExecFloat.Binary.mul T q md) + val T) + (val (ExecFloat.Binary.mul T q md) - val T * val q) =
        Model.roundAt fmt (val (ExecFloat.Binary.mul T q md) + val T) md - (val T * val q + val T) by ring] at d
      have e : val T / 2 ^ 61 * (1 + 1 / 4503599627370496) ≤ val T / 2 ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left
          (show (1 + 1 / 4503599627370496 : ℝ) * 2 ^ 60 ≤ 2 ^ 61 by norm_num) Tp.le
        linarith only [this]
      linarith only [a, c, d, em', e]
  set h := maM md f T q T with hh
  -- `h - T` is exact
  have tq := abs_le.1 Tq
  have ite60 : (if f then (0 : ℝ) else val T / 2 ^ 60) ≤ val T / 2 ^ 60 := by
    split
    · positivity
    · exact le_rfl
  have s60 : val T / 2 ^ 60 ≤ val T * (1 / 2 ^ 60) := by rw [div_eq_mul_one_div]
  have r0 : |val h - (val T * val q + val T)| ≤ val T * (1002 / 1000 / 4503599627370496 + 1 / 2 ^ 60 +
      1 / 2 ^ 100) := by
    have a : |val T * val q + val T| ≤ val T * (10015 / 10000) := by
      have := abs_add_le (val T * val q) (val T)
      rw [aT] at this
      linarith only [this, Tq]
    have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 1 / 4503599627370496 by norm_num)
    have c : 1 / 4503599627370496 * (val T * (10015 / 10000)) ≤
        val T * (1002 / 1000 / 4503599627370496) := by
      have := mul_le_mul_of_nonneg_left
        (show (10015 / 10000 / 4503599627370496 : ℝ) ≤ 1002 / 1000 / 4503599627370496 by norm_num) Tp.le
      linarith only [this]
    have d : val T / 2 ^ 100 = val T * (1 / 2 ^ 100) := by rw [div_eq_mul_one_div]
    have T100 : 0 ≤ val T / 2 ^ 100 := by positivity
    linarith only [eh, b, c, ite60, s60, s200, d, T100]
  have hb : |val h - val T| ≤ val T * (16 / 10000) := by
    have a := abs_le.1 r0
    have s : val T * (1002 / 1000 / 4503599627370496 + 1 / 2 ^ 60 + 1 / 2 ^ 100) ≤ val T * (1 / 10000) :=
      mul_le_mul_of_nonneg_left (by norm_num) Tp.le
    rw [abs_le]
    exact ⟨by linarith only [a.1, tq.1, s, Tp], by linarith only [a.2, tq.2, s, Tp]⟩
  have hb' := abs_le.1 hb
  obtain ⟨sf, sv⟩ : Fin64 (ExecFloat.Binary.sub h T md) ∧
      val (ExecFloat.Binary.sub h T md) = val h - val T := by
    refine subM_exact md fh fT (by
      exact hb.trans (by linarith only [t1, big, g900, Tp])) ?_
    have e := sterbenz (onGrid_val fh) (onGrid_val fT) (by linarith only [hb'.2, Tp])
      (by linarith only [hb'.1, Tp])
    exact e ▸ onGrid_roundAt _
  set d := ExecFloat.Binary.sub h T md with hd
  have vneg : val (-d) = -(val h - val T) := by rw [val_neg sf, sv]
  have r1 : |val T * val q + val T - val h| ≤ val T * (1 / 2 ^ 51) := by
    rw [abs_sub_comm]
    exact r0.trans (mul_le_mul_of_nonneg_left (by norm_num) Tp.le)
  obtain ⟨fl, el, lerr⟩ : Fin64 l' ∧ |val l' - (val T * val q + val T - val h)| ≤
      val T / 2 ^ 60 ∧
      |val h + val l' - (val T * val q + val T)| ≤
        val T * (if f then 1 / 2 ^ 100 else 1 / 2 ^ 61 + 1 / 2 ^ 90) := by
    have ev : val h + val l' - (val T * val q + val T) =
        val l' - (val T * val q + val T - val h) := by ring
    rw [ev]
    have t100 : val T / 2 ^ 100 ≤ val T / 2 ^ 60 :=
      div_le_div_of_nonneg_left Tp.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    cases hf : f with
    | true =>
      have b2 : |val T * val q + val (-d)| ≤ 2 ^ (1023 : ℤ) := by
        rw [vneg]
        have := abs_add_le (val T * val q) (-(val h - val T))
        rw [abs_neg] at this
        linarith only [this, Tq, hb, t1, big, g900, Tp]
      obtain ⟨fl, vl⟩ := fmaM_val md fT fq (neg_fin sf) b2
      have e : l' = ExecFloat.Binary.fma T q (-d) md := by
        change (if f then _ else _) = _
        rw [ite_eq_left hf]
      have el : |val l' - (val T * val q + val T - val h)| ≤
          1 / 4503599627370496 * |val T * val q + val T - val h| + 1 / 2 ^ 1060 := by
        rw [e, vl, vneg, show val T * val q + -(val h - val T) = val T * val q + val T - val h by ring]
        exact rnd' md _
      have le100 : |val l' - (val T * val q + val T - val h)| ≤ val T / 2 ^ 100 := by
        have a := mul_le_mul_of_nonneg_left r1 (show (0 : ℝ) ≤ 1 / 4503599627370496 by norm_num)
        have b : 1 / 4503599627370496 * (val T * (1 / 2 ^ 51)) ≤ val T / 2 ^ 100 / 2 := by
          have e : val T / 2 ^ 100 / 2 = val T * (1 / 2 ^ 101) := by
            rw [div_div, ← pow_succ, div_eq_mul_one_div]
          rw [e]
          have := mul_le_mul_of_nonneg_left
            (show (1 / 4503599627370496 * (1 / 2 ^ 51) : ℝ) ≤ 1 / 2 ^ 101 by norm_num) Tp.le
          linarith only [this]
        have T100 : 0 ≤ val T / 2 ^ 100 := by positivity
        linarith only [el, a, b, s200, T100]
      refine ⟨e ▸ fl, le100.trans t100, ?_⟩
      rw [ite_eq_left rfl, ← div_eq_mul_one_div]; exact le100
    | false =>
      have e : l' = ExecFloat.Binary.sub (ExecFloat.Binary.mul T q md) d md := by
        change (if f then _ else _) = _
        rw [ite_eq_right (by rw [hf]; exact Bool.false_ne_true)]
      have b : |val (ExecFloat.Binary.mul T q md) - val d| ≤ 2 ^ (1023 : ℤ) := by
        have := abs_sub (val (ExecFloat.Binary.mul T q md)) (val d)
        rw [sv] at this ⊢
        linarith only [this, mb, hb, t1, big, g900, Tp]
      obtain ⟨fl, vl⟩ := subM_spec md fm sf b
      have le61 : |val l' - (val T * val q + val T - val h)| ≤ val T * (1 / 2 ^ 61 + 1 / 2 ^ 90) := by
        rw [e, vl, sv]
        have a := rnd' md (val (ExecFloat.Binary.mul T q md) - (val h - val T))
        have id : val (ExecFloat.Binary.mul T q md) - (val h - val T) =
            (val T * val q + val T - val h) + (val (ExecFloat.Binary.mul T q md) - val T * val q) := by
          ring
        have c := abs_add_le (val T * val q + val T - val h)
          (val (ExecFloat.Binary.mul T q md) - val T * val q)
        rw [← id] at c
        have d' := abs_add_le (Model.roundAt fmt (val (ExecFloat.Binary.mul T q md) - (val h - val T)) md -
          (val (ExecFloat.Binary.mul T q md) - (val h - val T)))
          (val (ExecFloat.Binary.mul T q md) - val T * val q)
        rw [show Model.roundAt fmt (val (ExecFloat.Binary.mul T q md) - (val h - val T)) md -
          (val (ExecFloat.Binary.mul T q md) - (val h - val T)) +
          (val (ExecFloat.Binary.mul T q md) - val T * val q) =
          Model.roundAt fmt (val (ExecFloat.Binary.mul T q md) - (val h - val T)) md -
            (val T * val q + val T - val h) by ring] at d'
        have cc : |val (ExecFloat.Binary.mul T q md) - (val h - val T)| ≤ val T * (1 / 2 ^ 50) := by
          have s : val T / 2 ^ 61 ≤ val T * (1 / 2 ^ 51) := by
            rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) Tp.le
          have e2 : val T * (1 / 2 ^ 50) = val T * (1 / 2 ^ 51) + val T * (1 / 2 ^ 51) := by
            rw [← mul_add]; norm_num
          linarith only [c, r1, em', s, e2]
        have g := mul_le_mul_of_nonneg_left cc (show (0 : ℝ) ≤ 1 / 4503599627370496 by norm_num)
        have k : 1 / 4503599627370496 * (val T * (1 / 2 ^ 50)) + val T / 2 ^ 100 / 4 + val T / 2 ^ 61 ≤
            val T * (1 / 2 ^ 61 + 1 / 2 ^ 90) := by
          have e2 : 1 / 4503599627370496 * (val T * (1 / 2 ^ 50)) + val T / 2 ^ 100 / 4 + val T / 2 ^ 61 =
              val T * (1 / 4503599627370496 * (1 / 2 ^ 50) + 1 / 2 ^ 102 + 1 / 2 ^ 61) := by ring
          rw [e2]
          exact mul_le_mul_of_nonneg_left (by norm_num) Tp.le
        linarith only [a, d', em', g, k, s200]
      refine ⟨e ▸ fl, le61.trans ?_, ?_⟩
      · rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) Tp.le
      rw [ite_eq_right Bool.false_ne_true]; exact le61
  refine ⟨fh, fl, ?_⟩
  -- against `2^X`
  set V := (2 : ℝ) ^ X with hV
  have P : V = (2 : ℝ) ^ N * (2 : ℝ) ^ τ := by rw [hV, eX, Mathri.Real.two_rpow_add]
  have p0 := Mathri.Real.two_rpow_pos τ
  have pm1 : |(2 : ℝ) ^ τ - 1| ≤ 28 / 10000 := by
    have l1 := Mathri.Real.log2_lt
    have l0 := Mathri.Real.log2_gt
    have e : (2 : ℝ) ^ τ = Real.exp (τ * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    have a : |τ * Real.log 2| ≤ 1 / 500 * (6932 / 10000) :=
      pm hτ (by rw [abs_of_pos (by linarith only [l0])]; exact l1.le)
    have := Real.abs_exp_sub_one_le (x := τ * Real.log 2) (a.trans (by norm_num))
    rw [e]; linarith only [this, a]
  have pm1' := abs_le.1 pm1
  have Vb : val T * (996 / 1000) ≤ V := by
    have tt := abs_le.1 hTt
    have ta := abs_le.1 tab
    have low : val T * (1 - 1 / 2 ^ 50) ≤ (2 : ℝ) ^ N := by
      have := mul_le_mul_of_nonneg_left tt.1 Tp.le
      linarith only [ta.2, this, Tp]
    have l2 : 996 / 1000 + 1 / 10000 ≤ (2 : ℝ) ^ τ := by linarith only [pm1'.1]
    rw [P]
    have := mul_le_mul low l2 (by norm_num) (Mathri.Real.two_rpow_pos N).le
    refine le_trans ?_ this
    linarith only [Tp]
  have main : |V - (val T * val q + val T)| ≤ val T * (κ + 1 / 2 ^ 95) := by
    have p1 : |(2 : ℝ) ^ τ| ≤ 1005 / 1000 := by
      rw [abs_of_pos p0]; linarith only [pm1'.2]
    have a := pm tab p1
    have b := pm (le_of_eq aT) qe
    have c := abs_add_le (-((val T * (1 + val Tt) - (2 : ℝ) ^ N) * (2 : ℝ) ^ τ))
      (-(val T * (val q - ((1 + val Tt) * (2 : ℝ) ^ τ - 1))))
    rw [abs_neg, abs_neg] at c
    have id : V - (val T * val q + val T) = -((val T * (1 + val Tt) - (2 : ℝ) ^ N) * (2 : ℝ) ^ τ) +
        -(val T * (val q - ((1 + val Tt) * (2 : ℝ) ^ τ - 1))) := by rw [P]; ring
    rw [id]
    linarith only [a, b, c, Tp]
  have V0 : 0 < V := Mathri.Real.two_rpow_pos X
  have κ0 : 0 ≤ κ := by
    have := (abs_nonneg _).trans qe
    linarith only [this, show (0 : ℝ) ≤ 1 / 2 ^ 88 by positivity]
  have TV : val T ≤ V * (10045 / 10000) := by linarith only [Vb, Tp]
  refine ⟨?_, ?_⟩
  · have a := abs_sub (val h + val l' - (val T * val q + val T)) (V - (val T * val q + val T))
    rw [show val h + val l' - (val T * val q + val T) - (V - (val T * val q + val T)) =
      val h + val l' - V by ring] at a
    have m1 := mul_le_mul_of_nonneg_right (show val T ≤ V * (1005 / 1000) by
      linarith only [Vb, Tp]) κ0
    have b : val T * (1 / 2 ^ 95) + val T * (if f then 1 / 2 ^ 100 else 1 / 2 ^ 61 + 1 / 2 ^ 90) ≤
        V * (if f then 1 / 2 ^ 90 else 51 / 100 / 2 ^ 60) := by
      have m2 : ∀ e : ℝ, 0 ≤ e → val T * e ≤ V * (10045 / 10000 * e) := fun e e0 => by
        have := mul_le_mul_of_nonneg_right TV e0
        linarith only [this]
      rw [← mul_add]
      cases f with
      | true =>
        simp only [ite_true]
        exact (m2 (1 / 2 ^ 95 + 1 / 2 ^ 100) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by norm_num) V0.le)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact (m2 (1 / 2 ^ 95 + (1 / 2 ^ 61 + 1 / 2 ^ 90)) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by norm_num) V0.le)
    have d : val T * (κ + 1 / 2 ^ 95) = val T * κ + val T * (1 / 2 ^ 95) := by ring
    have e : (1005 / 1000 * κ + (if f then 1 / 2 ^ 90 else 51 / 100 / 2 ^ 60)) * V =
        V * (1005 / 1000) * κ + V * (if f then 1 / 2 ^ 90 else 51 / 100 / 2 ^ 60) := by ring
    linarith only [a, lerr, main, b, m1, d, e]
  · have a := abs_le_of_sub el
    have m2 := mul_le_mul_of_nonneg_right TV (show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity)
    have s : val T * (1 / 2 ^ 51) + val T / 2 ^ 60 ≤ val T * (1 / 2 ^ 50) := by
      rw [div_eq_mul_one_div (val T) ((2 : ℝ) ^ 60), ← mul_add]
      exact mul_le_mul_of_nonneg_left (by norm_num) Tp.le
    linarith only [a, r1, s, m2, V0]

/-- The word of an integer near `2^51 + K` in the last binade below `2^53`. -/
theorem word_of {K : ℤ} (hK : |K| ≤ 261376) {kb : BitVec 64}
    (hw : (kb.toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32) :
    ∃ v : Binary64, (ExecFloat.Binary.toNatBits v : ℤ) % 4503599627370496 = 2251799813685248 + K ∧
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) <<< 44 = kb <<< 44 ∧
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& 255#64 = kb &&& 255#64 := by
  obtain ⟨k1, k2⟩ := abs_le.1 hK
  set b : ℕ := (1075 * 4503599627370496 + 2251799813685248 + K).toNat with hb
  have bz : (b : ℤ) = 1075 * 4503599627370496 + 2251799813685248 + K := by omega
  have blt : b < 2 ^ 64 := by omega
  refine ⟨ExecFloat.Binary.ofNatBits b, ?_⟩
  have e : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits b : Binary64) = b :=
    toNatBits_ofNatBits64 b blt
  rw [e]
  have low : b % 2 ^ 20 = kb.toNat % 2 ^ 20 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt blt,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt blt,
      show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- The entry is far from the ends of the range. -/
theorem entry_size (T Tt : Binary64) (K : ℤ) (T0 : 0 < val T)
    (tab : |val T * (1 + val Tt) - (2 : ℝ) ^ ((K : ℝ) / 256)| ≤ val T / 2 ^ 89)
    (Tt1 : |val Tt| ≤ 1 / 2 ^ 53) (nb : |(K : ℝ) / 256| ≤ 898) :
    (2 : ℝ) ^ (-900 : ℤ) ≤ val T ∧ val T ≤ 2 ^ (900 : ℤ) := by
  have a := abs_le.1 tab
  have b := abs_le.1 Tt1
  have n1 := abs_le.1 nb
  have lo : (2 : ℝ) ^ (-898 : ℤ) ≤ (2 : ℝ) ^ ((K : ℝ) / 256) := by
    rw [← Mathri.Real.two_rpow_int]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact n1.1)
  have hi : (2 : ℝ) ^ ((K : ℝ) / 256) ≤ (2 : ℝ) ^ (898 : ℤ) := by
    rw [← Mathri.Real.two_rpow_int]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact n1.2)
  have e1 : (2 : ℝ) ^ (-898 : ℤ) = 4 * 2 ^ (-900 : ℤ) := by
    rw [show (-898 : ℤ) = 2 + -900 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have e2 : (2 : ℝ) ^ (900 : ℤ) = 4 * 2 ^ (898 : ℤ) := by
    rw [show (900 : ℤ) = 2 + 898 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have m1 := mul_le_mul_of_nonneg_left b.1 T0.le
  have m2 := mul_le_mul_of_nonneg_left b.2 T0.le
  have g0 : (0 : ℝ) < 2 ^ (-900 : ℤ) := zpow_pos (by norm_num) _
  have g1 : (0 : ℝ) < 2 ^ (898 : ℤ) := zpow_pos (by norm_num) _
  have up : val T * val Tt ≤ val T / 2 := by
    have := mul_le_mul_of_nonneg_left (b.2.trans (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 4)) T0.le
    linarith only [this, T0]
  have dn : -(val T / 4) ≤
      val T * val Tt := by
    have := mul_le_mul_of_nonneg_left
      ((by norm_num : -(1 / 4 : ℝ) ≤ -(1 / 2 ^ 53)).trans b.1) T0.le
    linarith only [this]
  have e3 : val T * (1 + val Tt) =
      val T + val T * val Tt := by ring
  rw [e3] at a
  have s89 : val T / 2 ^ 89 ≤ val T / 4 :=
    div_le_div_of_nonneg_left T0.le (by norm_num) (by norm_num)
  rw [e1] at lo
  rw [e2]
  generalize (2 : ℝ) ^ (-900 : ℤ) = g at lo g0 ⊢
  generalize (2 : ℝ) ^ (898 : ℤ) = G at hi g1 ⊢
  generalize (2 : ℝ) ^ ((K : ℝ) / 256) = N at a lo hi
  generalize val T * val Tt = P at a up dn
  generalize val T / 2 ^ 89 = Q at a s89
  generalize val T = t at a up dn s89 T0 ⊢
  exact ⟨by linarith only [a.1, up, s89, lo, T0, g0], by linarith only [a.2, dn, s89, hi, T0, g1]⟩

end Mathri.Pow.F64.AnyMode
