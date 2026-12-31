/-
The points (`Ep`, Point.lean) by the three forms: `uni_ep` by the uniform form, `at_ep` by the others on the side chosen.
-/
module

public import Mathri.Special.BetaincInv.F32.Point
public import Mathri.Special.BetaincInv.F32.UMain
import Mathri.Special.BetaincInv.UReal
import Mathri.Special.BetaincInv.SReal
import Mathri.Special.BetaincInv.FarR
import Mathri.Special.BetaincReg.Loss
import Mathri.F64.Scale
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open FloatLib.Numerics (betainc betainc_pos betainc_add_betainc)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- The step by the uniform form, for the target `V` of the smaller side. -/
def uuF (f : Bool) (A B D S V : Binary64) : Binary64 := if c64 w110 < miE A B D then c64 wInf else unirF f A B D S V / ungF f A B D S

section
variable {A B X Y D R S P Q : Binary64} {a b x p : ℝ}

theorem At.ep (h : At A B X Y D R a b x) {U G V W : Binary64} (P : PIn V W p) (n : -9 ≤ a - (a + b) * x) (g : 1 / 2 ^ 160 ≤ dn a b x / betainc a b x)
    (E : Evl U G (Real.log p - Real.log (betainc a b x)) (dn a b x / betainc a b x)) : Ep U G X Y D R a b p x where
  a0 := h.A.lo
  a1 := h.A.hi
  b0 := h.B.lo
  b1 := h.B.hi
  p0 := P.p0
  x0 := le_trans (by norm_num) h.x0
  y0 := le_trans (by norm_num) h.y0
  Z := (h.XY.nr h.x0).mono (by norm_num) le_rfl
  W := (h.XY.symm.nr h.y0).mono (by norm_num) le_rfl
  D := h.D
  R := h.nR
  n := le_trans (by norm_num) n
  g := g
  E := E

/-- By the small form or the fraction. -/
theorem at_ep (f : Bool) {V W K : Binary64} (h : At A B X Y D R a b x) (P : PIn V W p) (s : SideOk a b x) (hK : a < 2 → K = kF A B V W) :
    Ep (atU f A B X Y D R V K) (atG f A B X Y D R) X Y D R a b p x := by
  have ap := h.A.pos
  have bp := h.B.pos
  have I0 := betainc_pos ap bp h.xp h.x1.le
  have D0 := dn_pos ap bp h.xp h.x1
  refine h.ep P (side_n s ap bp h.xp h.x1) ?_ (at_ok f h P s hK)
  rcases s with ⟨-, x1, r⟩ | ⟨a2, ok⟩
  · have q := (qr_bd ap bp h.xp x1 r).2.1
    unfold qr at q
    rw [div_le_iff₀ D0] at q
    rw [le_div_iff₀ I0]
    have := mul_le_mul_of_nonneg_right h.A.lo I0.le
    have := mul_le_mul_of_nonneg_left (this.trans q) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 11)
    norm_num at this ⊢; linarith only [this, D0]
  · have k := far_real a2 bp h.xp h.x1 ok
    unfold Bnd at k
    have := abs_nonneg (betainc a b x - BetaincReg.ap a b x)
    rw [le_div_iff₀ I0]
    norm_num at k ⊢; linarith only [k, this, D0, I0]

/-- The tail is not too small where the exponent is not. -/
theorem uni_low {s : Bool} (h : UPt a b x) (a1 : a ≤ 2 ^ 128) (hS : |sR (uc a b) (uw a b x) (um a b)| ≤ 81 / 200) (h0 : s = false → (a + b) * x - a ≤ 0)
    (h1 : s = true → 0 ≤ (a + b) * x - a) (hE : uE a b x ≤ 111) : 1 / 2 ^ 240 ≤ co s (betainc a b x) := by
  obtain ⟨-, t1, t0, -⟩ := uT_bd (s := s) h hS
  have R := (abs_le.1 (ur_real h h0 h1)).2
  have a0 : 0 < a := by linarith only [h.a8]
  have b0 : 0 < b := by linarith only [h.b8]
  have c : (1 / 2 ^ 66) ^ 2 ≤ uc a b / (2 * Real.pi) := by
    rw [le_div_iff₀ (by have := Real.pi_pos; positivity)]
    have k1 := one_div_le_one_div_of_le a0 a1
    have k2 : 0 < b⁻¹ := by positivity
    have := Real.pi_lt_four
    unfold uc; norm_num at k1 ⊢; linarith only [k1, k2, this]
  have q := Real.le_sqrt_of_sq_le c
  have T : 1 / 2 ^ 69 ≤ uT s a b x := by norm_num at q ⊢; linarith only [q, t1, t0]
  have e : 1 / 2 ^ 166 ≤ Real.exp (-uE a b x) := by
    have l2 := Real.log_two_gt_d9
    rw [← Real.log_le_iff_le_exp (by positivity), one_div, Real.log_inv, Real.log_pow]
    push_cast; linarith only [l2, hE]
  have := mul_le_mul e T (by positivity) (Real.exp_pos _).le
  norm_num at this R ⊢; linarith only [this, R]

/-- By the uniform form, on its side. -/
theorem uni_ep (f : Bool) (hA : Ar A a) (hB : Ar B b) (h : UIn A B D S a b x) (hX : Nr 4 X x) (hY : Nr 4 Y (1 - x)) (hR : Nr 1 R (a + b))
    (hD : |val D - ((a + b) * x - a)| ≤ 3 / 2 ^ 53 * |(a + b) * x - a| + 1 / 2 ^ 1000) (hP : PIn P Q p) :
    (ge0 D = true → Ep (uuF f A B D S Q) (ungF f A B D S) Y X (-D) R b a (1 - p) (1 - x)) ∧
    (ge0 D = false → Ep (uuF f A B D S P) (ungF f A B D S) X Y D R a b p x) := by
  have ap := hA.pos
  have bp := hB.pos
  have side := uside h
  have s0 : ge0 D = false → (a + b) * x - a ≤ 0 := fun g => by
    by_contra c; rw [side.2 (not_le.1 c).le] at g; exact absurd g (by decide)
  have yp : 0 < 1 - x := by linarith only [h.x1]
  have a8 := h.a8
  have b8 := h.b8
  have a1 := h.a1
  have b1 := h.b1
  have k1 := (neg_abs_le ((a + b) * x - a)).trans' (neg_le_neg (by linarith only [h.h3] : |(a + b) * x - a| ≤ (x * b + (a - x * a)) / 3))
  have k2 := (le_abs_self ((a + b) * x - a)).trans (by linarith only [h.h3] : |(a + b) * x - a| ≤ (x * b + (a - x * a)) / 3)
  have x0 : 1 / 2 ^ 150 ≤ x := by
    have e : 2 * a ≤ x * (4 * b + 2 * a) := by linarith only [k1]
    have := mul_le_mul_of_nonneg_left (by norm_num at a1 b1 ⊢; linarith only [a1, b1] : 4 * b + 2 * a ≤ 2 ^ 131) h.x0.le
    norm_num at this ⊢; linarith only [this, e, a8]
  have y0 : 1 / 2 ^ 150 ≤ 1 - x := by
    have e : 2 * b ≤ (1 - x) * (4 * a + 2 * b) := by linarith only [k2]
    have := mul_le_mul_of_nonneg_left (by norm_num at a1 b1 ⊢; linarith only [a1, b1] : 4 * a + 2 * b ≤ 2 ^ 131) yp.le
    norm_num at this ⊢; linarith only [this, e, b8]
  -- the step and the slope
  have key : ∀ {s : Bool} {V : Binary64} {q : ℝ}, ge0 D = s → Nr 1 V q → 1 / 2 ^ 149 ≤ q → q ≤ 1 →
      1 / 2 ^ 160 ≤ dn a b x / co s (betainc a b x) ∧
      Evl (uuF f A B D S V) (ungF f A B D S) (Real.log q - Real.log (co s (betainc a b x))) (dn a b x / co s (betainc a b x)) := fun {s V q} hs hV q0 q1 => by
    subst hs
    have hS := (uR_near f h).2
    obtain ⟨J0, g⟩ := slope_low h.pt hS (s := ge0 D) s0 side.1
    refine ⟨le_trans (by norm_num) g, ?_⟩
    obtain ⟨NE, -⟩ := miE_near h.A h.B h.a8 h.a1 h.b8 h.b1 h.x0 h.x1 h.D h.h3
    change Nr 16385 (miE A B D) (uE a b x) at NE
    unfold uuF
    by_cases hE : 110 < val (miE A B D)
    · rw [ite_eq_left ((e110 NE.1).2 hE)]
      refine .inl ⟨rfl, ?_⟩
      have := Real.log_lt_log J0 (((uni_big (V := V) f h hE).2.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by norm_num))).trans_le q0)
      linarith only [this]
    · rw [ite_eq_right (fun c => hE ((e110 NE.1).1 c))]
      rw [not_lt] at hE
      have q0' : 1 / 2 ^ 150 ≤ q := le_trans (by norm_num) q0
      obtain ⟨r1, r2⟩ := uni_res f h hV q0' q1 hE
      obtain ⟨g1, g1'⟩ := uni_slope f h hE
      have E1 : uE a b x ≤ 111 := by have := (abs_le.1 NE.2.2).1; norm_num at this; linarith only [this, hE, uE_nonneg h.pt]
      have J1 := uni_low h.pt h.a1 hS s0 side.1 E1
      have J2 : co (ge0 D) (betainc a b x) ≤ 1 := by
        have i0 := betainc_pos ap bp h.x0 h.x1.le
        have i1 := FloatLib.Numerics.betainc_le_one ap bp h.x0.le h.x1.le
        unfold co; split_ifs <;> linarith only [i0, i1]
      have g2 : dn a b x / co (ge0 D) (betainc a b x) ≤ 2 ^ 140 := by
        rw [div_le_iff₀ J0]
        have k : dn a b x ≤ 2 ^ 128 * co (ge0 D) (betainc a b x) := by
          cases ge0 D
          · exact (dn_le ap bp h.x0 h.x1).trans (mul_le_mul_of_nonneg_right h.a1 (betainc_pos ap bp h.x0 h.x1.le).le)
          · have e := betainc_add_betainc ap bp h.x0.le h.x1.le
            have := dn_le bp ap yp (by linarith only [h.x0])
            rw [dn_symm, show betainc b a (1 - x) = co true (betainc a b x) by simp only [co, ite_true]; linarith only [e]] at this
            exact this.trans (mul_le_mul_of_nonneg_right h.b1 (by
              rw [show co true (betainc a b x) = betainc b a (1 - x) by simp only [co, ite_true]; linarith only [e]]
              exact (betainc_pos bp ap yp (by linarith only [h.x0])).le))
        norm_num at k ⊢; linarith only [k, J0]
      refine .inr (ev_div r1 r2 g1 g1' g g2 ?_)
      have l2 := Real.log_two_lt_d9
      have l3 := Real.log_two_gt_d9
      have m1 := Real.log_le_log (by positivity) q0'
      have m2 := Real.log_nonpos (le_trans (by positivity) q0') q1
      have m3 := Real.log_le_log (by positivity) J1
      have m4 := Real.log_nonpos J0.le J2
      rw [one_div, Real.log_inv, Real.log_pow] at m1 m3
      push_cast at m1 m3
      rw [abs_le]; constructor <;> norm_num <;> linarith only [m1, m2, m3, m4, l2, l3]
  constructor
  · intro s
    obtain ⟨g, E⟩ := key s hP.symm.nr hP.symm.lo.1 hP.symm.p1.le
    have e1 : co true (betainc a b x) = betainc b a (1 - x) := by
      have := betainc_add_betainc ap bp h.x0.le h.x1.le
      simp only [co, ite_true]; linarith only [this]
    rw [e1, ← dn_symm a b x] at g E
    have e2 : (b + a) * (1 - x) - b = -((a + b) * x - a) := by ring
    exact
      { a0 := hB.lo, a1 := hB.hi, b0 := hA.lo, b1 := hA.hi, p0 := hP.symm.p0, x0 := y0, y0 := by rw [sub_sub_cancel]; exact x0, Z := hY
        W := by rw [sub_sub_cancel]; exact hX
        D := ⟨neg_fin h.D.1, by rw [val_neg h.D.1, e2, abs_neg, show -val D - -((a + b) * x - a) = -(val D - ((a + b) * x - a)) by ring, abs_neg]; exact hD⟩
        R := by rw [add_comm]; exact hR
        n := by have := side.1 s; norm_num; linarith only [this]
        g := g, E := E }
  · intro s
    obtain ⟨g, E⟩ := key s hP.nr hP.lo.1 hP.p1.le
    exact
      { a0 := hA.lo, a1 := hA.hi, b0 := hB.lo, b1 := hB.hi, p0 := hP.p0, x0 := x0, y0 := y0, Z := hX, W := hY
        D := ⟨h.D.1, hD⟩, R := hR, n := by have := s0 s; norm_num; linarith only [this]
        g := g, E := E }

end

end Mathri.Special.BetaincInv.F32
