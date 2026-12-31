/-
What is known of the arguments and of a point (`Ar`, `At`), on either side; and the small form at a point (`sm_ev`).
-/
module

public import Mathri.Special.BetaincInv.F32.Eval
public import Mathri.Special.BetaincInv.F32.SMain
import Mathri.Special.BetaincInv.F32.SK
import Mathri.Special.BetaincReg.F32.Far
import Mathri.Special.BetaincInv.SReal
import Mathri.F64.Scale
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open FloatLib.Numerics (betainc)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- `a` or `b`: a positive binary32. -/
structure Ar (A : Binary64) (a : ℝ) : Prop where
  f : Fin64 A
  v : val A = a
  g : G24 a
  lo : 1 / 2 ^ 149 ≤ a
  hi : a ≤ 2 ^ 128

theorem Ar.pos {A : Binary64} {a : ℝ} (h : Ar A a) : 0 < a := lt_of_lt_of_le (by positivity) h.lo

/-- A point `x`, `y = 1 - x`, `d = (a+b) x - a` and `r = a + b`. -/
structure At (A B X Y D R : Binary64) (a b x : ℝ) : Prop where
  A : Ar A a
  B : Ar B b
  XY : XYIn X Y x
  x0 : 1 / 2 ^ 149 ≤ x
  y0 : 1 / 2 ^ 149 ≤ 1 - x
  D : Fin64 D ∧ |val D - ((a + b) * x - a)| ≤ 3 / 2 ^ 53 * |(a + b) * x - a| + 1 / 2 ^ 1000
  R : Fin64 R ∧ val R = Model.roundAt fmt (a + b)

section
variable {A B X Y D R V W : Binary64} {a b x p : ℝ}

theorem XYIn.symm (h : XYIn X Y x) : XYIn Y X (1 - x) :=
  ⟨h.fY, h.fX, by rw [sub_sub_cancel]; exact h.h.symm⟩

theorem PIn.symm (h : PIn V W p) : PIn W V (1 - p) :=
  ⟨h.fW, h.fV, by linarith only [h.p1], by linarith only [h.p0], by rw [sub_sub_cancel]; exact h.h.symm⟩

theorem At.symm (h : At A B X Y D R a b x) : At B A Y X (-D) R b a (1 - x) where
  A := h.B
  B := h.A
  XY := h.XY.symm
  x0 := h.y0
  y0 := by rw [sub_sub_cancel]; exact h.x0
  D := ⟨neg_fin h.D.1, by
    rw [val_neg h.D.1, show (b + a) * (1 - x) - b = -((a + b) * x - a) by ring, abs_neg, show -val D - -((a + b) * x - a) = -(val D - ((a + b) * x - a)) by ring,
      abs_neg]; exact h.D.2⟩
  R := ⟨h.R.1, by rw [h.R.2, add_comm]⟩

theorem At.xp (h : At A B X Y D R a b x) : 0 < x := lt_of_lt_of_le (by positivity) h.x0
theorem At.x1 (h : At A B X Y D R a b x) : x < 1 := by
  have : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  linarith only [h.y0, this]

theorem nr_add {R : Binary64} {a b : ℝ} (hR : Fin64 R ∧ val R = Model.roundAt fmt (a + b)) (a0 : 1 / 2 ^ 149 ≤ a) (b0 : 0 < b) : Nr 1 R (a + b) := by
  have r := rn64 (a + b)
  have ab : 0 < a + b := by have : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
                            linarith only [a0, b0, this]
  rw [← hR.2, abs_of_pos ab] at r
  refine ⟨hR.1, by rw [abs_of_pos ab], ?_⟩
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 149) := by
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t' := mul_le_mul_of_nonneg_left (a0.trans (by linarith only [b0] : a ≤ a + b)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
  generalize (1 : ℝ) / 2 ^ 1000 = z at *
  generalize (1 : ℝ) / 2 ^ 149 = w at *
  norm_num at r t t' ⊢; linarith only [r, t, t', ab]

theorem At.nR (h : At A B X Y D R a b x) : Nr 1 R (a + b) := nr_add h.R h.A.lo h.B.pos

theorem PIn.nr (h : PIn V W p) : Nr 1 V p := by
  refine XYIn.nr (Y := W) ⟨h.fV, h.fW, ?_⟩ h.lo.1
  rcases h.h with ⟨v, -, w⟩ | ⟨w, -, v⟩
  · exact .inl ⟨v, w⟩
  · exact .inr ⟨w, v⟩

/-! ## The small form -/

/-- The step and the slope by the small form, from `K`. -/
def smU (f : Bool) (A B X Y K : Binary64) : Binary64 :=
  smrF A X K (treeF f A B X) (cN 1 + treeF f A B X) * smqF B X Y (cN 1 + treeF f A B X)
def smG (f : Bool) (A B X Y : Binary64) : Binary64 := A / smqF B X Y (cN 1 + treeF f A B X)

/-- The logarithms are of a moderate size. -/
theorem small_size (h : SIn A B X Y V W a b x p) : |(Real.log p - Real.log (betainc a b x)) / a| ≤ 2 ^ 162 := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  obtain ⟨m, hm, m1, ⟨c0, c1, -⟩, t1, -, -⟩ := kF_near h.P h.A h.B h.ga h.gb h.a0 h.a2 h.b0 h.b1
  obtain ⟨j0, j1⟩ := jr_bd ap bp xp h.x1 h.r
  have jp : 0 < jr a b x := lt_of_lt_of_le (by norm_num) j0
  have s := (sres_real ap bp xp h.P.p0 jp hm).2
  have lx : |Real.log x| ≤ 2 ^ 8 := by
    have l2 := Real.log_two_lt_d9
    have k := Real.log_le_log (by positivity) h.x0
    rw [one_div, Real.log_inv, Real.log_pow] at k
    have k' := Real.log_nonpos xp.le (h.x1.trans (by norm_num))
    push_cast at k
    rw [abs_le]; constructor <;> norm_num <;> linarith only [k, k', l2]
  have lj : |Real.log (jr a b x) / a| ≤ 2 ^ 156 := by
    have k1 := Real.log_le_sub_one_of_pos jp
    have k2 := Real.one_sub_inv_le_log_of_pos jp
    have k3 : (jr a b x)⁻¹ ≤ 203 / 10 := by rw [inv_le_comm₀ jp (by norm_num)]; norm_num at j0 ⊢; exact j0
    rw [abs_div, abs_of_pos ap, div_le_iff₀ ap]
    have : |Real.log (jr a b x)| ≤ 2 ^ 7 := by rw [abs_le]; constructor <;> norm_num <;> linarith only [k1, k2, k3, j1]
    refine this.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left h.a0 (by positivity : (0 : ℝ) ≤ 2 ^ 156)))
  obtain ⟨s1, s2⟩ := abs_le.1 s
  obtain ⟨u1, u2⟩ := abs_le.1 lx
  obtain ⟨v1, v2⟩ := abs_le.1 lj
  obtain ⟨w1, w2⟩ := abs_le.1 t1
  obtain ⟨m2, m3⟩ := abs_le.1 m1
  generalize (Real.log p - Real.log (betainc a b x)) / a = q at *
  generalize Real.log (jr a b x) / a = q1 at *
  generalize Real.log (thK a b p) / a = q2 at *
  norm_num at s1 s2 u1 u2 v1 v2 w1 w2 ⊢
  rw [abs_le]; constructor <;> linarith only [s1, s2, u1, u2, v1, v2, w1, w2, m2, m3, c0, c1]

theorem sm_ev (f : Bool) (h : At A B X Y D R a b x) (P : PIn V W p) (a2 : a < 2) (x1 : x ≤ 1025 / 2048) (r : x * (a + b + 2) ≤ 3075 / 1024) :
    Ev (smU f A B X Y (kF A B V W)) (smG f A B X Y) (Real.log p - Real.log (betainc a b x)) (dn a b x / betainc a b x) := by
  have H : SIn A B X Y V W a b x p :=
    { A := ⟨h.A.f, h.A.v⟩, B := ⟨h.B.f, h.B.v⟩, ga := h.A.g, gb := h.B.g, XY := h.XY, P := P, a0 := h.A.lo, a2 := a2.le, b0 := h.B.lo, b1 := h.B.hi, x0 := h.x0, x1 := x1, r := r }
  have ap := h.A.pos
  have bp := h.B.pos
  have I0 := FloatLib.Numerics.betainc_pos ap bp h.xp h.x1.le
  have D0 := dn_pos ap bp h.xp h.x1
  obtain ⟨g0, s1, -⟩ := small_step f H
  obtain ⟨fR, r1, -⟩ := small_res f H
  obtain ⟨fQ, k, ⟨q1, q2, -⟩, ⟨Q1, Q2, -⟩⟩ := small_slope f H
  have sz := small_size H
  unfold smU smG
  generalize smrF A X (kF A B V W) (treeF f A B X) (cN 1 + treeF f A B X) = S at *
  generalize smqF B X Y (cN 1 + treeF f A B X) = Q at *
  set l := (Real.log p - Real.log (betainc a b x)) / a with hl
  set q := a * betainc a b x / dn a b x with hq
  set g := dn a b x / betainc a b x with hg
  have qp : 0 < q := by linarith only [q1]
  have Qp : 0 < val Q := by linarith only [Q1]
  have eg : g = a / q := by rw [hg, hq]; field_simp
  have g2 : g ≤ 2 := by rw [eg, div_le_iff₀ qp]; linarith only [q1, a2]
  -- the product
  have Sb : |val S| ≤ 2 ^ 163 := by
    have := abs_sub_abs_le_abs_sub (val S) l
    norm_num at r1 sz ⊢; linarith only [r1, sz, this]
  have sb : |val S * val Q| ≤ 2 ^ 170 := by
    rw [abs_mul, abs_of_pos Qp]; exact (mul_le_mul Sb Q2 Qp.le (by positivity)).trans (by norm_num)
  have fU := mul_fin fR fQ (big (sb.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have rU := rn64 (val S * val Q)
  rw [← mul_val fU] at rU
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- the quotient
  have aQ : a / val Q ≤ 3 := by rw [div_le_iff₀ Qp]; linarith only [Q1, a2]
  have aQ0 : 0 < a / val Q := by positivity
  have fG := div_fin h.A.f fQ Qp.ne' (big (by rw [h.A.v, abs_of_pos aQ0]; exact aQ.trans (by norm_num)))
  have rG := rn64 (a / val Q)
  rw [show Model.roundAt fmt (a / val Q) = val (A / Q) by rw [div_val fQ fG, h.A.v], abs_of_pos aQ0] at rG
  refine ⟨fU, fG, ?_, ?_⟩
  · have m : (24 : ℝ) / 25 / 2 ^ 26 ≤ 1 / 2 ^ 25 / g * 1 := by
      rw [mul_one, le_div_iff₀ g0]; norm_num; linarith only [g2]
    rw [mul_one] at m
    rw [min_eq_left m]
    have k1 := abs_sub_abs_le_abs_sub (val S * val Q) ((Real.log p - Real.log (betainc a b x)) / g)
    have k2 := abs_sub_le (val (S * Q)) (val S * val Q) ((Real.log p - Real.log (betainc a b x)) / g)
    generalize |val S * val Q - (Real.log p - Real.log (betainc a b x)) / g| = e1 at *
    generalize |(Real.log p - Real.log (betainc a b x)) / g| = e2 at *
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    generalize |val (S * Q) - (Real.log p - Real.log (betainc a b x)) / g| = e4 at *
    generalize |val (S * Q) - val S * val Q| = e5 at *
    have e0 : 0 ≤ |val S * val Q| := abs_nonneg _
    generalize |val S * val Q| = e3 at *
    norm_num at s1 rU t ⊢; linarith only [s1, rU, k1, k2, t, e0]
  · have gl : 1 / 2 ^ 154 ≤ g := by
      rw [eg, le_div_iff₀ qp]
      refine le_trans ?_ h.A.lo
      have := mul_le_mul_of_nonneg_left q2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 154)
      norm_num at this ⊢; linarith only [this]
    have e1 : |a / val Q - g| ≤ 11 / 10 / 2 ^ 26 * g := by
      rw [eg, div_sub_div _ _ Qp.ne' qp.ne', abs_div, abs_of_pos (mul_pos Qp qp), div_le_iff₀ (mul_pos Qp qp),
        show a * q - val Q * a = -(a * (val Q - q)) by ring, abs_neg, abs_mul, abs_of_pos ap,
        show 11 / 10 / 2 ^ 26 * (a / q) * (val Q * q) = a * (11 / 10 / 2 ^ 26 * val Q) by field_simp]
      refine mul_le_mul_of_nonneg_left (k.trans ?_) ap.le
      have := (abs_le.1 k).1
      norm_num at this ⊢; linarith only [this, qp]
    have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * g := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left gl (by positivity))
      rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have k2 := abs_sub_le (val (A / Q)) (a / val Q) g
    have k3 := (abs_le.1 e1).2
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at e1 rG t1 k3 ⊢; linarith only [e1, rG, t1, k2, k3, g0]

end

end Mathri.Special.BetaincInv.F32
