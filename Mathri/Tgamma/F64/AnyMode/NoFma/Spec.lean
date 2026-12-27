/-
The quick kernel of `tgamma` without FMA in the caller's rounding mode (`Mathri.Tgamma.F64.AnyMode.NoFma`):
where it applies (`domM`), its double-double and width are those the rounding test needs, so that
`Γ(x)` is within them (`kM_spec`).
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.Ker
public import Mathri.Tgamma.F64.AnyMode.NoFma.SpecCell
public import Mathri.Tgamma.F64.AnyMode.NoFma.Red
import Mathri.Tgamma.F64.AnyMode.NoFma.Table
import Mathri.Tgamma.F64.AnyMode.NoFma.RowSharp
public import Mathri.F64.ModeEnds
import Mathri.Tgamma.F64.QuickOK

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma Mathri.Tgamma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Lgamma.F64.QuickData (tgT)

set_option maxRecDepth 10000

set_option exponentiation.threshold 2000

/-! ## The value -/

/-- The sharper bound, from the errors of the quotient and of the Fast2Sum and the row's checks. -/
private theorem sharp_end {v q o s t Q E e qE tol h lam : ℝ}
    (key1 : |q + o - v| ≤ ((13 / 5 * qE + tol) / h * (1 + 1 / 2 ^ 40) + 53 / 10 * lam / 2 ^ 52 +
      1 / 2 ^ 95) * Q)
    (ese : |s + t - (q + o)| ≤ 1 / 2 ^ 103 * (2 * Q) + 1 / 2 ^ 999)
    (Ql : 1 / 16 ≤ Q) (vQ : Q ≤ 103 / 100 * |v|)
    (row : (E + 8 / 5 * (qE / h) * (1 + 1 / 2 ^ 40) + 32 / 10 * lam / 2 ^ 53 + 1 / 2 ^ 90) *
      (103 / 100) ≤ 218 / 100 * E)
    (rowQ : (qE + tol) / h * (1 + 1 / 2 ^ 40) + 74 / 10 * lam / 2 ^ 53 ≤ E)
    (E0 : 0 ≤ E) (el1 : 5 * E * (1 - 1 / 2 ^ 51) ≤ e) (δ10 : 0 ≤ (13 / 5 * qE + tol) / h)
    (lam0 : 0 ≤ lam) : |s + t - v| ≤ 439 / 1000 * e * |v| := by
  have c1 : ((13 / 5 * qE + tol) / h * (1 + 1 / 2 ^ 40) + 53 / 10 * lam / 2 ^ 52 + 1 / 2 ^ 95 +
      1 / 2 ^ 100) * (103 / 100) ≤ 218 / 100 * E := by
    have n : (1 : ℝ) / 2 ^ 95 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 90 := by norm_num
    rw [show (13 / 5 * qE + tol) / h = (qE + tol) / h + 8 / 5 * (qE / h) by ring]
    linarith only [row, rowQ, n]
  have c2 : 218 / 100 * E ≤ 439 / 1000 * e := by
    have m1 := mul_nonneg E0 (show (0 : ℝ) ≤ 439 / 1000 * 5 * (1 - 1 / 2 ^ 51) - 218 / 100 by
      norm_num)
    linarith only [el1, m1]
  have se1 : |s + t - v| ≤ ((13 / 5 * qE + tol) / h * (1 + 1 / 2 ^ 40) +
      53 / 10 * lam / 2 ^ 52 + 1 / 2 ^ 95 + 1 / 2 ^ 100) * Q := by
    have h1 := abs_sub_le (s + t) (q + o) v
    have m1 := mul_le_mul_of_nonneg_left Ql
      (show (0 : ℝ) ≤ 1 / 2 ^ 100 - 2 / 2 ^ 103 by norm_num)
    have n : (1 : ℝ) / 2 ^ 999 ≤ (1 / 2 ^ 100 - 2 / 2 ^ 103) * (1 / 16) := by norm_num
    linarith only [h1, ese, key1, m1, n]
  have d0 : (0 : ℝ) ≤ (13 / 5 * qE + tol) / h * (1 + 1 / 2 ^ 40) + 53 / 10 * lam / 2 ^ 52 +
      1 / 2 ^ 95 + 1 / 2 ^ 100 := by positivity
  refine se1.trans ((mul_le_mul_of_nonneg_left vQ d0).trans ?_)
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (c1.trans c2) (abs_nonneg v))

/-- **The kernel**: where it applies, `Γ(x)` is within the width of its double-double, `t` is far below
`Γ(x)`, and `1/32 ≤ |Γ(x)| ≤ 2^64`. The last part is a sharper bound, within `0.439` of the width. -/
theorem kM_spec' (m : Mode) {x : Binary64} (h : domM m x) :
    Fin64 x ∧ (∀ n : ℕ, val x ≠ -(n : ℝ)) ∧ (∃ e B : ℝ, B ≤ 1 / 2 ^ 55 ∧
      NearDD (EM m x) (kM m x).1 (kM m x).2 (Real.Gamma (val x)) e B) ∧
      |val (kM m x).2| ≤ 1 / 2 ^ 49 * |Real.Gamma (val x)| ∧
      1 / 32 ≤ |Real.Gamma (val x)| ∧ |Real.Gamma (val x)| ≤ 2 ^ 64 ∧
      99 / 10 / 2 ^ 64 ≤ val (EM m x) ∧
      |val (kM m x).1 + val (kM m x).2 - Real.Gamma (val x)| ≤
        439 / 1000 * val (EM m x) * |Real.Gamma (val x)| := by
  obtain ⟨hj, fx, hd, fz, hz, vz⟩ := redM m h
  obtain ⟨fD, fDl, hD0, hDu, hDl, p12, hDp, hreg, hz0, hΓ⟩ := divM_red m h
  have hT := Mathri.Tgamma.F64.QuickOK.ok
  have hi : qIx (jM m x) < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨tol, a, hfit, hrow⟩ := hT.row _ hi
  have hm := tgMOK_all _ hi
  have eEM : EM m x = ExecFloat.Binary.mul
      (fw ((row16 tgT 16 (BitVec.ofNat 32 (qIx (jM m x)))).getD 13 0)) (fw 0x4014000000000000) m := by
    unfold EM
    rw [show riM m x = (qI (jM m x)).setWidth 32 from rfl, row16_modM hT.len]
  simp only [tgMOK, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨-, mEl⟩, mEu⟩, -⟩, -⟩, -⟩, -⟩ := hm
  simp only [tgQRowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hE⟩, hc0⟩, hlo⟩, hhi⟩, hlam⟩, htol⟩, -⟩, hbud⟩, -⟩, -⟩, -⟩ := hrow
  set ws := row16 tgT 13 (BitVec.ofNat 32 (qIx (jM m x))) with hws
  set Ew := (row16 tgT 16 (BitVec.ofNat 32 (qIx (jM m x)))).getD 13 0 with hEw
  have q2R : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ (q : ℝ) := fun h => Rat.cast_le.2 h
  have hfin : ws.all isFinW = true := by
    simp only [qRowOK, Bool.and_eq_true] at hr
    exact hr.1.1.1.1.1.1.1
  have hf := qTgOK_spec (qC_gt _) hfit hfin hz
  have hcc : ((qC (qIx (jM m x)) : ℚ) : ℝ) = ((qIx (jM m x) : ℝ) + 13) / 32 := by
    unfold qC; push_cast; ring
  rw [hcc, hΓ] at hf
  obtain ⟨fh, fl, eh', el', ev'⟩ := chM_spec m h
  rw [← hws] at eh' el' ev'
  set ch := chM m x with hch
  -- the sizes
  set hlq : ℚ := |dq (ws.getD 0 0)| - qVar ws with hld
  set lamq : ℚ := qLow ws / hlq with hlamd
  have hl0 : 0 < hlq := lt_of_lt_of_le (by norm_num) hlo
  have hlR : (1 / 4 : ℝ) ≤ (hlq : ℝ) := by have := q2R hlo; push_cast at this; exact this
  have ev1 := abs_le.1 ev'
  have c0R : (0 : ℝ) < (dq (ws.getD 0 0) : ℝ) := by exact_mod_cast hc0
  have hlc : (hlq : ℝ) = (dq (ws.getD 0 0) : ℝ) - (qVar ws : ℝ) := by
    rw [hld, abs_of_pos hc0]; push_cast; ring
  have hhl : (hlq : ℝ) ≤ val ch.1 := by linarith only [hlc, ev1.1]
  have hhu : val ch.1 ≤ 4 := by
    have := q2R hhi
    rw [abs_of_pos hc0] at this; push_cast at this
    linarith only [this, ev1.2]
  have hpos : 0 < val ch.1 := by linarith only [hhl, hlR]
  have hha : |val ch.1| = val ch.1 := abs_of_pos hpos
  have hlamR : (lamq : ℝ) ≤ 1 / 2 ^ 7 := by have := q2R hlam; push_cast at this; exact this
  have hlow : (qLow ws : ℝ) = lamq * hlq := by
    rw [hlamd]; push_cast
    rw [div_mul_cancel₀]; exact (by exact_mod_cast hl0.ne')
  have qL0 : (0 : ℝ) ≤ qLow ws := (abs_nonneg _).trans el'
  have lam0 : (0 : ℝ) ≤ lamq := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) (show (0 : ℝ) < hlq by exact_mod_cast hl0)
    linarith only [this, hlow, qL0]
  have hlb : |val ch.2| ≤ lamq * |val ch.1| := by
    rw [hha]
    exact (el'.trans (le_of_eq hlow)).trans (mul_le_mul_of_nonneg_left hhl lam0)
  -- the quotient
  set D := dM m x with hDd
  set Dl := dlM m x with hDld
  obtain ⟨fq, fo, eq1, eq2, eq3⟩ := qDivM_spec m (lam := lamq) fh fl fD fDl
    (by rw [hha]; exact hhu) (by rw [hha]; linarith only [hhl, hlR]) hDu hD0 hDl
    (hlamR.trans (by norm_num)) hlb
  have eqo : qoM m x = qDivM m ch.1 ch.2 D Dl := rfl
  rw [← eqo] at fq fo eq1 eq2 eq3
  set q := (qoM m x).1 with hq
  set o := (qoM m x).2 with ho
  set Q := |val ch.1 / val D| with hQ
  have Dpos : 0 < |val D| := lt_of_lt_of_le (by positivity) hD0
  have eQ : Q = val ch.1 * (1 / |val D|) := by rw [hQ, abs_div, hha]; ring
  have Q0 : 0 < Q := by rw [eQ]; positivity
  have Ql : 1 / 16 ≤ Q := by
    rw [eQ]
    have h1 : (1 : ℝ) / 4 ≤ 1 / |val D| := one_div_le_one_div_of_le Dpos hDu
    exact le_trans (by norm_num) (mul_le_mul (hlR.trans hhl) h1 (by norm_num) hpos.le)
  have Qu : Q ≤ 2 ^ 62 := by
    rw [eQ]
    have h1 : 1 / |val D| ≤ 2 ^ 60 := by
      rw [div_le_iff₀ Dpos]
      have := mul_le_mul_of_nonneg_left hD0 (show (0 : ℝ) ≤ 2 ^ 60 by positivity)
      have n : (2 : ℝ) ^ 60 * (1 / 2 ^ 60) = 1 := by norm_num
      linarith only [this, n]
    exact (mul_le_mul hhu h1 (by positivity) (by norm_num)).trans (by norm_num)
  have lamQ : (lamq : ℝ) * Q ≤ 1 / 2 ^ 7 * Q := mul_le_mul_of_nonneg_right hlamR Q0.le
  have qlo : 99 / 100 * Q ≤ |val q| := by
    have h1 := abs_sub_abs_le_abs_sub (val ch.1 / val D) (val q)
    rw [abs_sub_comm (val ch.1 / val D), ← hQ] at h1
    have m1 := mul_le_mul_of_nonneg_right (show (5 : ℝ) / 2 ^ 52 ≤ 1 / 100 by norm_num) Q0.le
    linarith only [h1, eq1, m1]
  have qhi : |val q| ≤ 101 / 100 * Q := by
    have h1 := abs_le_of_sub eq1
    rw [← hQ] at h1
    have m1 := mul_le_mul_of_nonneg_right (show (5 : ℝ) / 2 ^ 52 ≤ 1 / 100 by norm_num) Q0.le
    linarith only [h1, m1]
  have ob : |val o| ≤ 1 / 100 * Q := by
    refine eq3.trans (mul_le_mul_of_nonneg_right ?_ Q0.le)
    have n : (101 : ℝ) / 100 * (1 / 2 ^ 7) + 1 / 2 ^ 48 ≤ 1 / 100 := by norm_num
    linarith only [hlamR, n]
  -- the Fast2Sum
  have q900 : (1 : ℝ) / 2 ^ 900 ≤ |val q| :=
    le_trans (le_trans (show (1 : ℝ) / 2 ^ 900 ≤ 99 / 100 * (1 / 16) by norm_num)
      (mul_le_mul_of_nonneg_left Ql (by norm_num))) qlo
  obtain ⟨fs, fe, es, ee, ese⟩ := f2sM_spec m fq fo
    (qhi.trans ((mul_le_mul_of_nonneg_left Qu (by norm_num)).trans (by norm_num)))
    (ob.trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 100 ≤ 99 / 100) Q0.le)
      qlo)) q900
  have eks : kM m x = f2sM m q o := rfl
  rw [← eks] at fs fe es ee ese
  set s := (kM m x).1 with hsd
  set t := (kM m x).2 with htd
  -- the distance to `Γ(x)`
  set δ : ℚ := qErr ws + tol with hδ
  have hf0 : (0 : ℝ) ≤ tol := by exact_mod_cast htol
  have qE0 : (0 : ℝ) ≤ qErr ws := by
    have := (abs_nonneg _).trans eh'
    linarith only [this]
  have qE0' : (qErr ws : ℝ) ≤ qErr ws := le_rfl
  set δ1 : ℝ := 13 / 5 * (qErr ws : ℝ) + tol with hδ1
  have hδR : |val ch.1 + val ch.2 - Real.Gamma (val x) * (val D + val Dl)| ≤ δ1 := by
    have := abs_sub_le (val ch.1 + val ch.2) (qPv ws (val (zM m x)))
      (Real.Gamma (val x) * (val D + val Dl))
    rw [hδ1]
    linarith only [this, eh', hf]
  have δ10 : (0 : ℝ) ≤ δ1 := (abs_nonneg _).trans hδR
  have δ14 : δ1 ≤ 4 * (δ : ℝ) := by rw [hδ1, hδ]; push_cast; linarith only [qE0, hf0]
  have δ0 : (0 : ℝ) ≤ δ := by rw [hδ]; push_cast; linarith only [qE0, hf0]
  set v := Real.Gamma (val x) with hv
  have hlpos : (0 : ℝ) < hlq := by linarith only [hlR]
  have hdist1 : |(val ch.1 + val ch.2) / (val D + val Dl) - v| ≤
      δ1 / hlq * (1 + 1 / 2 ^ 40) * Q := by
    have e : (val ch.1 + val ch.2) / (val D + val Dl) - v =
        (val ch.1 + val ch.2 - v * (val D + val Dl)) / (val D + val Dl) := by field_simp
    rw [e, abs_div, div_le_iff₀ (abs_pos.2 p12)]
    refine hδR.trans ?_
    have h1 : (1 : ℝ) ≤ val ch.1 / hlq := by rw [le_div_iff₀ hlpos, one_mul]; exact hhl
    have h2 : (1 : ℝ) ≤ 1 / |val D| * ((1 + 1 / 2 ^ 40) * |val D + val Dl|) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ Dpos, one_mul]; exact hDp
    have h3 := mul_le_mul h1 h2 (by norm_num) (div_nonneg hpos.le hlpos.le)
    have h4 := mul_le_mul_of_nonneg_left h3 δ10
    refine le_trans (le_of_eq (by ring)) (h4.trans (le_of_eq ?_))
    rw [eQ]; ring
  have hdist : |(val ch.1 + val ch.2) / (val D + val Dl) - v| ≤
      4 * ((δ : ℝ) / hlq * (1 + 1 / 2 ^ 40)) * Q := by
    refine hdist1.trans (mul_le_mul_of_nonneg_right ?_ Q0.le)
    have h := div_le_div_of_nonneg_right δ14 hlpos.le
    have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 40 by norm_num)
    exact this.trans (le_of_eq (by ring))
  set bud : ℝ := (δ : ℝ) / hlq * (1 + 1 / 2 ^ 40) + 62 / 10 * lamq / 2 ^ 53 + 1 / 2 ^ 95 with hbudd
  have hbudR : ((tgQBud ws tol : ℚ) : ℝ) = bud := by
    rw [hbudd]; unfold tgQBud
    simp only [← hld, ← hlamd, ← hδ]
    push_cast; ring
  have bud0 : 0 ≤ bud := by
    have : (0 : ℝ) ≤ (δ : ℝ) / hlq := div_nonneg δ0 hlpos.le
    rw [hbudd]; positivity
  have key : |val q + val o - v| ≤ 4 * bud * Q := by
    have := abs_sub_le (val q + val o) ((val ch.1 + val ch.2) / (val D + val Dl)) v
    refine this.trans ((add_le_add eq2 hdist).trans ?_)
    rw [hbudd]
    have m1 := mul_nonneg (mul_nonneg lam0 Q0.le)
      (show (0 : ℝ) ≤ 4 * (62 / 10) / 2 ^ 53 - 53 / 10 / 2 ^ 52 by norm_num)
    have m2 := mul_nonneg Q0.le (show (0 : ℝ) ≤ 4 / 2 ^ 95 - 1 / 2 ^ 95 by norm_num)
    linarith only [m1, m2]
  -- the width
  obtain ⟨fEw, vEw'⟩ : Fin64 (fw Ew) ∧ val (fw Ew) = (dq Ew : ℝ) := of_decodes (decodes_dq hE)
  set E : ℝ := (dq Ew : ℝ) with hEd
  have El : 1 / 2 ^ 63 ≤ E := by have := q2R mEl; push_cast at this; exact this
  have Eu : E ≤ 1 / (3 * 2 ^ 56) := by have := q2R mEu; push_cast at this; exact this
  have budE : bud ≤ E := by
    have := q2R hbud
    push_cast at this
    rw [hbudR] at this
    have m1 := mul_nonneg lam0 (show (0 : ℝ) ≤ 12 / 10 / 2 ^ 53 by norm_num)
    have m2 := mul_nonneg (add_nonneg (add_nonneg bud0 (div_nonneg (mul_nonneg
      (by norm_num : (0 : ℝ) ≤ 12 / 10) lam0) (by positivity : (0 : ℝ) ≤ 2 ^ 53)))
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 90)) (show (0 : ℝ) ≤ 1 / 2 ^ 40 by norm_num)
    have n : (0 : ℝ) ≤ 1 / 2 ^ 90 := by positivity
    linarith only [this, m1, m2, n]
  obtain ⟨f5, v5⟩ : Fin64 (fw 0x4014000000000000) ∧ val (fw 0x4014000000000000) = 5 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x4014000000000000) (q := 5) (by decide +kernel)
    exact ⟨f, by unfold fw; rw [v]; norm_num⟩
  have E0 : 0 ≤ E := le_trans (by positivity) El
  have E1 : E ≤ 1 := Eu.trans (by norm_num)
  have E5 : |val (fw Ew) * val (fw 0x4014000000000000)| = 5 * E := by
    rw [vEw', v5, abs_of_nonneg (mul_nonneg E0 (by norm_num))]; ring
  obtain ⟨fEM, eEMv⟩ := mulM_err m fEw f5 (big64 _ (by
    rw [E5]; exact (mul_le_mul_of_nonneg_left E1 (by norm_num)).trans (by norm_num)))
  rw [show 2 * u = 1 / 2 ^ 52 by norm_num [u], E5, vEw', v5, ← eEM] at eEMv
  rw [← eEM] at fEM
  set e := val (EM m x) with he
  have eta : 2 * η ≤ 1 / 2 ^ 130 := by norm_num [η]
  have ee1 := abs_le.1 eEMv
  have el1 : 5 * E * (1 - 1 / 2 ^ 51) ≤ e := by
    have m1 := mul_le_mul_of_nonneg_left El (show (0 : ℝ) ≤ 5 * (1 / 2 ^ 51 - 1 / 2 ^ 52) by norm_num)
    have n : (1 : ℝ) / 2 ^ 130 ≤ 5 * (1 / 2 ^ 51 - 1 / 2 ^ 52) * (1 / 2 ^ 63) := by norm_num
    linarith only [ee1.1, m1, n, eta]
  have eu1 : e ≤ 5 * E * (1 + 1 / 2 ^ 51) := by
    have m1 := mul_le_mul_of_nonneg_left El (show (0 : ℝ) ≤ 5 * (1 / 2 ^ 51 - 1 / 2 ^ 52) by norm_num)
    have n : (1 : ℝ) / 2 ^ 130 ≤ 5 * (1 / 2 ^ 51 - 1 / 2 ^ 52) * (1 / 2 ^ 63) := by norm_num
    linarith only [ee1.2, m1, n, eta]
  have e54 : e ≤ 1 / 2 ^ 54 := by
    refine eu1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Eu (by norm_num))
      (by positivity)).trans (by norm_num))
  set Bd : ℝ := 998 / 1000 * e - 36 / 2 ^ 69 with hBd
  have Bl : 4979 / 1000 * E - 36 / 2 ^ 69 ≤ Bd := by
    have m1 := mul_nonneg E0 (show (0 : ℝ) ≤ 998 / 1000 * 5 * (1 - 1 / 2 ^ 51) - 4979 / 1000 by
      norm_num)
    rw [hBd]; linarith only [el1, m1]
  have B0 : 0 ≤ Bd := by
    have m1 := mul_le_mul_of_nonneg_left El (show (0 : ℝ) ≤ 4979 / 1000 by norm_num)
    have n : (36 : ℝ) / 2 ^ 69 ≤ 4979 / 1000 * (1 / 2 ^ 63) := by norm_num
    linarith only [Bl, m1, n]
  have B55 : Bd ≤ 1 / 2 ^ 55 := by
    have m1 := mul_le_mul_of_nonneg_left (eu1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left Eu (by norm_num : (0 : ℝ) ≤ 5)) (by positivity)))
      (show (0 : ℝ) ≤ 998 / 1000 by norm_num)
    have n : (998 : ℝ) / 1000 * (5 * (1 / (3 * 2 ^ 56)) * (1 + 1 / 2 ^ 51)) - 36 / 2 ^ 69 ≤
        1 / 2 ^ 55 := by norm_num
    rw [hBd]; linarith only [m1, n]
  -- `v` against the quotient
  have qoQ : |val q + val o| ≤ 2 * Q := by
    have := abs_add_le (val q) (val o)
    linarith only [this, qhi, ob, Q0]
  have E57 : E ≤ 1 / 2 ^ 57 := Eu.trans (by norm_num)
  have b4 : 4 * bud * Q ≤ 1 / 1000 * Q := by
    refine mul_le_mul_of_nonneg_right ?_ Q0.le
    have n : (4 : ℝ) * (1 / 2 ^ 57) ≤ 1 / 1000 := by norm_num
    linarith only [budE, E57, n]
  have vQ : Q ≤ 103 / 100 * |v| := by
    have h1 := abs_sub_abs_le_abs_sub (val q) (val q + val o - v)
    have h2 := abs_sub_abs_le_abs_sub (val q) (val q - v + val o)
    have h3 : |val q| ≤ |v| + |val q + val o - v| + |val o| := by
      have := abs_add_le (v + (val q + val o - v)) (-val o)
      rw [abs_neg, show v + (val q + val o - v) + -val o = val q by ring] at this
      exact this.trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith only [h3, key, b4, ob, qlo, Q0]
  have se : |val s + val t - v| ≤ (4 * bud + 1 / 2 ^ 100) * Q := by
    have h1 := abs_sub_le (val s + val t) (val q + val o) v
    have h2 := ese.trans (add_le_add (mul_le_mul_of_nonneg_left qoQ
      (show (0 : ℝ) ≤ 1 / 2 ^ 103 by positivity)) le_rfl)
    have m1 := mul_le_mul_of_nonneg_left Ql
      (show (0 : ℝ) ≤ 1 / 2 ^ 100 - 2 / 2 ^ 103 by norm_num)
    have n : (1 : ℝ) / 2 ^ 999 ≤ (1 / 2 ^ 100 - 2 / 2 ^ 103) * (1 / 16) := by norm_num
    linarith only [h1, h2, key, m1, n]
  have v0 : 0 < |v| := by
    have := lt_of_lt_of_le (show (0 : ℝ) < 1 / 16 by norm_num) Ql
    linarith only [this, vQ]
  have hvB : |val s + val t - v| ≤ Bd * |v| := by
    refine se.trans ?_
    have c : (4 * bud + 1 / 2 ^ 100) * (103 / 100) ≤ Bd := by
      have m1 := mul_le_mul_of_nonneg_left El
        (show (0 : ℝ) ≤ 4979 / 1000 - 4 * (103 / 100) by norm_num)
      have n : (1 : ℝ) / 2 ^ 100 * (103 / 100) + 36 / 2 ^ 69 ≤
          (4979 / 1000 - 4 * (103 / 100)) * (1 / 2 ^ 63) := by norm_num
      linarith only [Bl, budE, m1, n]
    have d0 : (0 : ℝ) ≤ 4 * bud + 1 / 2 ^ 100 := by
      have : (0 : ℝ) ≤ 1 / 2 ^ 100 := by positivity
      linarith only [bud0, this]
    exact (mul_le_mul_of_nonneg_left vQ d0).trans
      (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right c v0.le))
  have tl : |val t| ≤ 1 / 4000 * |v| := by
    have h1 := ee.trans (add_le_add (mul_le_mul_of_nonneg_left qoQ
      (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)) le_rfl)
    have m1 := mul_le_mul_of_nonneg_left Ql
      (show (0 : ℝ) ≤ 1 / 2 ^ 49 - 2 / 2 ^ 51 by norm_num)
    have n : (1 : ℝ) / 2 ^ 998 ≤ (1 / 2 ^ 49 - 2 / 2 ^ 51) * (1 / 16) := by norm_num
    have m2 := mul_le_mul_of_nonneg_left vQ (show (0 : ℝ) ≤ 1 / 2 ^ 49 by positivity)
    have m3 := mul_nonneg (abs_nonneg v)
      (show (0 : ℝ) ≤ 1 / 4000 - 1 / 2 ^ 49 * (103 / 100) by norm_num)
    linarith only [h1, m1, n, m2, m3]
  have v32 : 1 / 32 ≤ |v| := by linarith only [vQ, Ql]
  have v64 : |v| ≤ 2 ^ 64 := by
    have h3 : |v| ≤ |val q + val o| + |val q + val o - v| := by
      have := abs_sub (val q + val o) (val q + val o - v)
      rwa [show val q + val o - (val q + val o - v) = v by ring] at this
    have n : (3 : ℝ) * 2 ^ 62 ≤ 2 ^ 64 := by norm_num
    linarith only [h3, qoQ, key, b4, Qu, n, Q0]
  have t49 : |val t| ≤ 1 / 2 ^ 49 * |v| := by
    have h1 := ee.trans (add_le_add (mul_le_mul_of_nonneg_left qoQ
      (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)) le_rfl)
    have m2 := mul_le_mul_of_nonneg_left vQ (show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity)
    have n : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 51 * (1 / 32) := by norm_num
    have m3 := mul_le_mul_of_nonneg_left v32 (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have m4 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 50 * (103 / 100) + 1 / 2 ^ 51 ≤ 1 / 2 ^ 49 by norm_num) (abs_nonneg v)
    linarith only [h1, m2, n, m3, m4]
  have v900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |v| := by
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 32 := by
      rw [show (1 : ℝ) / 32 = 2 ^ (-5 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans v32
  have vu : |v| ≤ 2 ^ (900 : ℤ) := by
    refine v64.trans ?_
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e61 : 99 / 10 / 2 ^ 64 ≤ e := by
    have m1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left El (by norm_num : (0 : ℝ) ≤ 5))
      (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 51 by norm_num)
    have n : (99 : ℝ) / 10 / 2 ^ 64 ≤ 5 * (1 / 2 ^ 63) * (1 - 1 / 2 ^ 51) := by norm_num
    linarith only [n, m1, el1]
  refine ⟨fx, hreg, ⟨e, Bd, B55, ⟨fs, fe, fEM, rfl, e54, B0, by rw [hBd]; linarith only [], hvB, tl,
    v900, vu⟩⟩, t49, v32, v64, e61, ?_⟩
  -- the sharper bound
  have row := q2R (sh_row hi)
  simp only [← hws, ← hEw, ← hld] at row
  push_cast at row
  rw [← hEd] at row
  have key1 : |val q + val o - v| ≤
      (δ1 / hlq * (1 + 1 / 2 ^ 40) + 53 / 10 * lamq / 2 ^ 52 + 1 / 2 ^ 95) * Q := by
    have := abs_sub_le (val q + val o) ((val ch.1 + val ch.2) / (val D + val Dl)) v
    refine this.trans ((add_le_add eq2 hdist1).trans (le_of_eq (by ring)))
  have rowQ : δ / hlq * (1 + 1 / 2 ^ 40) + 74 / 10 * lamq / 2 ^ 53 ≤ E := by
    have h := q2R hbud
    push_cast at h
    rw [hbudR] at h
    have m2 := mul_nonneg (add_nonneg (add_nonneg bud0 (div_nonneg (mul_nonneg
      (by norm_num : (0 : ℝ) ≤ 12 / 10) lam0) (by positivity : (0 : ℝ) ≤ 2 ^ 53)))
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 90)) (show (0 : ℝ) ≤ 1 / 2 ^ 40 by norm_num)
    have n : (0 : ℝ) ≤ 1 / 2 ^ 90 := by positivity
    have n' : (0 : ℝ) ≤ 1 / 2 ^ 95 := by positivity
    rw [hbudd] at h m2
    linarith only [h, m2, n, n']
  have eδ : (δ : ℝ) = qErr ws + tol := by rw [hδ]; push_cast; ring
  rw [eδ] at rowQ
  have elam : (qLow ws : ℝ) / hlq = lamq := by
    rw [hlow, mul_div_assoc, div_self (show (hlq : ℝ) ≠ 0 from hlpos.ne'), mul_one]
  rw [elam] at row
  rw [hδ1] at key1 δ10
  exact sharp_end key1 (ese.trans (add_le_add (mul_le_mul_of_nonneg_left qoQ
    (show (0 : ℝ) ≤ 1 / 2 ^ 103 by positivity)) le_rfl)) Ql vQ row rowQ E0 el1
    (div_nonneg δ10 hlpos.le) lam0

/-- **The kernel**: where it applies, `Γ(x)` is within the width of its double-double. -/
theorem kM_spec (m : Mode) {x : Binary64} (h : domM m x) :
    Fin64 x ∧ (∀ n : ℕ, val x ≠ -(n : ℝ)) ∧ ∃ e B : ℝ, B ≤ 1 / 2 ^ 55 ∧
      NearDD (EM m x) (kM m x).1 (kM m x).2 (Real.Gamma (val x)) e B :=
  have H := kM_spec' m h
  ⟨H.1, H.2.1, H.2.2.1⟩

end Mathri.Tgamma.F64.AnyMode.NoFma
