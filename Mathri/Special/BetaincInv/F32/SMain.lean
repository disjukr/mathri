/-
The small form, `0 < a ≤ 2`: for `g = dn a b x / betainc a b x` and `L = log p - log (betainc a b x)`, the residual `res` is within `2^-31` of
`L/a` for `b ≥ 1` and within `2^-29` for all `b` (`small_res`), `q` is within `2^-26` of `a/g` in proportion (`small_slope`), and `res·q` is within
`21·2^-31 + 2^-25 |L/g|` of `L/g` (`small_step`).
-/
module

public import Mathri.Special.BetaincInv.F32.SRes
public import Mathri.Special.BetaincInv.F32.SQ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open FloatLib.Numerics (betainc)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

variable {A B X Y V W : Binary64} {a b x p : ℝ}

theorem XYIn.nr (h : XYIn X Y x) (x0 : 1 / 2 ^ 149 ≤ x) : Nr 1 X x := by
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  refine ⟨h.fX, (abs_of_pos xp).le, ?_⟩
  rcases h.h with ⟨v, -⟩ | ⟨-, v⟩
  · rw [v, sub_self, abs_zero]; positivity
  · have := roundAt_err x
    have t0 : η ≤ 1 / 2 ^ 149 * (1 / 2 ^ 100) := by norm_num [η]
    have t1 := mul_le_mul_of_nonneg_right x0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    rw [← v, show u = 1 / 2 ^ 53 by norm_num [u], abs_of_pos xp] at this
    generalize η = g at *
    push_cast; norm_num at this t0 t1 ⊢; linarith only [this, t0, t1, xp]

/-- The arguments of the small form. `X` and `Y` are `x` and `1 - x`, `V` and `W` are `p` and `1 - p`, in each pair one exact and the other its
rounded complement; `a`, `b` and the exact one of `V`, `W` are of 24 bits. -/
structure SIn (A B X Y V W : Binary64) (a b x p : ℝ) : Prop where
  A : Fin64 A ∧ val A = a
  B : Fin64 B ∧ val B = b
  ga : G24 a
  gb : G24 b
  XY : XYIn X Y x
  P : PIn V W p
  a0 : 1 / 2 ^ 149 ≤ a
  a2 : a ≤ 2
  b0 : 1 / 2 ^ 149 ≤ b
  b1 : b ≤ 2 ^ 128
  x0 : 1 / 2 ^ 149 ≤ x
  x1 : x ≤ 1025 / 2048
  r : x * (a + b + 2) ≤ 3075 / 1024

private theorem SIn.rg (h : SIn A B X Y V W a b x p) : SRg A B X V W a b x p :=
  { A := h.A, B := h.B, X := h.XY.nr h.x0, a0 := h.a0, a2 := h.a2, b0 := h.b0, x0 := h.x0, x1 := h.x1, r := h.r, b1 := h.b1, ga := h.ga, gb := h.gb, P := h.P }

/-- **The residual** (S1). -/
theorem small_res (f : Bool) (h : SIn A B X Y V W a b x p) :
    let R := smrF A X (kF A B V W) (treeF f A B X) (cN 1 + treeF f A B X)
    let L := (Real.log p - Real.log (betainc a b x)) / a
    Fin64 R ∧ |val R - L| ≤ 1 / 2 ^ 29 + 1 / 2 ^ 40 * |L| ∧ (1 ≤ b → |val R - L| ≤ 1 / 2 ^ 31 + 1 / 2 ^ 40 * |L|) :=
  s1_near f h.rg

/-- **`a` over the slope** (S2). -/
theorem small_slope (f : Bool) (h : SIn A B X Y V W a b x p) :
    let Q := smqF B X Y (cN 1 + treeF f A B X)
    let q := a * betainc a b x / dn a b x
    Fin64 Q ∧ |val Q - q| ≤ 1 / 2 ^ 26 * q ∧ (1 ≤ q ∧ q ≤ 203 / 10 ∧ (b < 1 → q ≤ 401 / 100)) ∧
      (99 / 100 ≤ val Q ∧ val Q ≤ 21 ∧ (b < 1 → val Q ≤ 41 / 10)) := by
  intro Q q
  have g := h.rg.toSAr
  obtain ⟨F, k⟩ := s2_near f g h.XY
  have bd := qr_bd g.ap g.bp g.xp h.x1 h.r
  change |val Q - q| ≤ 1 / 2 ^ 26 * q at k
  change 1 ≤ q ∧ q ≤ 203 / 10 ∧ (b < 1 → q ≤ 401 / 100) at bd
  refine ⟨F, k, bd, ?_⟩
  obtain ⟨b1, b2, b3⟩ := bd
  obtain ⟨k1, k2⟩ := abs_le.1 k
  norm_num at k1 k2
  exact ⟨by linarith only [k1, b1], by linarith only [k2, b2], fun c => by linarith only [k2, b3 c]⟩

/-- **What the step needs.** -/
theorem small_step (f : Bool) (h : SIn A B X Y V W a b x p) :
    let R := smrF A X (kF A B V W) (treeF f A B X) (cN 1 + treeF f A B X)
    let Q := smqF B X Y (cN 1 + treeF f A B X)
    let g := dn a b x / betainc a b x
    let L := Real.log p - Real.log (betainc a b x)
    0 < g ∧ |val R * val Q - L / g| ≤ 21 / 2 ^ 31 + 17 / 10 / 2 ^ 26 * |L / g| ∧ |a / val Q - g| ≤ 1 / 2 ^ 20 * g := by
  intro R Q g L
  have s := h.rg.toSAr
  have ap := s.ap
  obtain ⟨-, r1, r2⟩ := small_res f h
  obtain ⟨-, k, ⟨q1, q2, q3⟩, ⟨Q1, -, -⟩⟩ := small_slope f h
  set q := a * betainc a b x / dn a b x with hq
  set l := (Real.log p - Real.log (betainc a b x)) / a with hl
  change |val R - l| ≤ _ at r1
  change 1 ≤ b → |val R - l| ≤ _ at r2
  change |val Q - q| ≤ _ at k
  change 99 / 100 ≤ val Q at Q1
  have q0 : 0 < q := by linarith only [q1]
  have Q0 : 0 < val Q := by linarith only [Q1]
  have eg : g = a / q := by
    have n1 : dn a b x ≠ 0 := fun e => by rw [hq, e, div_zero] at q0; exact lt_irrefl _ q0
    have n2 : betainc a b x ≠ 0 := fun e => by rw [hq, e, mul_zero, zero_div] at q0; exact lt_irrefl _ q0
    have := ap.ne'
    rw [hq]; change dn a b x / betainc a b x = _; field_simp
  have g0 : 0 < g := by rw [eg]; positivity
  have eL : L / g = l * q := by rw [eg, hl]; change (Real.log p - Real.log (betainc a b x)) / (a / q) = _; have := ap.ne'; field_simp
  refine ⟨g0, ?_, ?_⟩
  · rw [eL, abs_mul, abs_of_pos q0]
    have e : val R * val Q - l * q = (val R - l) * (val Q - q) + (val R - l) * q + l * (val Q - q) := by ring
    have l0 := abs_nonneg l
    have lq := mul_nonneg l0 q0.le
    -- the error of the residual times `q`
    have m : |val R - l| * q ≤ 204 / 10 / 2 ^ 31 + 1 / 2 ^ 40 * (|l| * q) := by
      rcases le_or_gt 1 b with c | c
      · have := mul_le_mul_of_nonneg_right (r2 c) q0.le
        norm_num at this ⊢; linarith only [this, q2]
      · have := mul_le_mul_of_nonneg_right r1 q0.le
        norm_num at this ⊢; linarith only [this, q3 c]
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos q0]
    have m1 := mul_le_mul_of_nonneg_left k (abs_nonneg (val R - l))
    have m2 := mul_le_mul_of_nonneg_left k l0
    norm_num at m m1 m2 ⊢; linarith only [m, m1, m2, lq]
  · rw [eg, div_sub_div _ _ Q0.ne' q0.ne', abs_div, abs_of_pos (mul_pos Q0 q0), div_le_iff₀ (mul_pos Q0 q0),
      show a * q - val Q * a = -(a * (val Q - q)) by ring, abs_neg, abs_mul, abs_of_pos ap,
      show 1 / 2 ^ 20 * (a / q) * (val Q * q) = a * (1 / 2 ^ 20 * val Q) by field_simp]
    refine mul_le_mul_of_nonneg_left (k.trans ?_) ap.le
    have := (abs_le.1 k).1
    norm_num at this ⊢; linarith only [this, q0]

end Mathri.Special.BetaincInv.F32
