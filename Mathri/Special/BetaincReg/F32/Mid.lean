/-
The uniform form in binary64 with its rounding to binary32 (`mid_good`): for `a, b ≥ 8` and `3|d| ≤ S0`, `d = (a+b)·x - a`,
`S0 = x·b + (1-x)·a`, the smaller of `I` and `1 - I`, about, is

    e^-E·(erfcx(√E)/2 ± S(c, m, w)·√(c/(2π))),    c = 1/a + 1/b, m = (b-a)/(a+b), w = d/S0.

`c·E ≤ 1/2` keeps the correction below 0.27·erfcx(√E) (`cor_le`), so that no error grows by more than a factor of about 2.
-/
module

public import Mathri.Special.BetaincReg.F32.MidE
public import Mathri.Special.BetaincReg.F32.SF
public import Mathri.Special.BetaincReg.F32.Out
import Mathri.Special.GammaInc.F32.BigE
import Mathri.Special.Gelu.Real
import Mathri.Real.Erfcx
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Erf (dq)

/-- `1/√(2π)`, `110`. -/
def wS2P : Nat := 0x3fd9884533d43651
def w110 : Nat := 0x405b800000000000

/-- `x·b + (1-x)·a`. -/
def s0F (A B X : Binary64) : Binary64 := X * B + (A - X * A)

/-- The correction. -/
def miR (f : Bool) (A B D S0 : Binary64) : Binary64 :=
  let C := cN 1 / A + cN 1 / B
  sF f C ((B - A) / (A + B)) (D / S0) * (ExecFloat.Binary.sqrt C * c64 wS2P)

/-- The tail, `s` for the right one. -/
def miV (K : Ker) (s : Bool) (R E : Binary64) : Binary64 :=
  K.ex.run (-E) * (c64 wHalf * ecF (ExecFloat.Binary.sqrt E) + if s then -R else R)

def outM (s : Bool) (E V : Binary64) : Binary32 := if c64 w110 < E then end32 s else rndF (if s then cN 1 - V else V)

/-- The correction is at most `0.27·erfcx(√E)`. -/
theorem cor_le {c E S : ℝ} (c0 : 0 < c) (c1 : c ≤ 1 / 4) (E0 : 0 ≤ E) (h : c * E ≤ 1 / 2) (hS : |S| ≤ 81 / 200) :
    √(c / (2 * Real.pi)) ≤ 13 / 20 * erfcx √E ∧ |S| * √(c / (2 * Real.pi)) ≤ 27 / 100 * erfcx √E := by
  have pp := Real.pi_pos
  have p4 := Real.pi_lt_four
  have t0 := Real.sqrt_nonneg E
  have tt := Real.sq_sqrt E0
  have ep := erfcx_pos √E
  have sp : (2 / √Real.pi) ^ 2 = 4 / Real.pi := by rw [div_pow, Real.sq_sqrt pp.le]; norm_num
  have q0 : 0 < 2 / √Real.pi := by positivity
  have key : √(c / (2 * Real.pi)) ≤ 13 / 20 * erfcx √E := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
    rcases le_or_gt √E 1 with h1 | h1
    · have a1 := Gelu.erfcx_anti (Set.mem_Ici.2 t0) (Set.mem_Ici.2 zero_le_one) h1
      have a2 := Gelu.erfcx_lower (t := 1) zero_le_one
      have a3 : 2 / √Real.pi / 3 ≤ erfcx √E := by linarith only [a1, a2]
      have a4 := pow_le_pow_left₀ (by positivity) a3 2
      rw [div_pow, sp] at a4
      have a5 := mul_le_mul_of_nonneg_right a4 pp.le
      rw [show 4 / Real.pi / 3 ^ 2 * Real.pi = 4 / 9 by field_simp; norm_num] at a5
      linarith only [a5, c1]
    · have a2 := Gelu.erfcx_lower t0
      have a4 := pow_le_pow_left₀ (by positivity) a2 2
      rw [mul_pow, mul_pow, sp, tt] at a4
      have a5 := mul_le_mul_of_nonneg_right a4 pp.le
      rw [show 4 / Real.pi * E * Real.pi = 4 * E by field_simp] at a5
      have E1 : 1 ≤ E := by rw [← tt]; exact one_le_pow₀ h1.le
      have D0 : 0 < (1 + 2 * E) ^ 2 := by positivity
      -- `c(E+1) ≤ 3/4`
      have c2 : c * (E + 1) ≤ 3 / 4 := by linarith only [h, c1]
      refine le_of_mul_le_mul_left ?_ D0
      have f1 : (1 + 2 * E) ^ 2 ≤ 338 / 75 * (E * (E + 1)) := by nlinarith only [E1]
      have f2 := mul_le_mul_of_nonneg_left f1 c0.le
      have f3 := mul_le_mul_of_nonneg_right c2 E0
      linarith only [a5, f2, f3]
  exact ⟨key, by have := mul_le_mul hS key (Real.sqrt_nonneg _) (by norm_num); linarith only [this, ep]⟩

/-- `erfcx √E` from the computed `E`. -/
theorem ecE_near {E : Binary64} {e : ℝ} (hE : Nr 16385 E e) (h0 : e = 0 ∧ val E = 0 ∨ 1 / 2 ^ 760 ≤ e) (h200 : e ≤ 200) :
    Nr 540800 (ecF (ExecFloat.Binary.sqrt E)) (erfcx √e) := by
  have hm : e = 0 ∨ Mid e := by
    rcases h0 with h0 | h0
    · exact .inl h0.1
    · exact .inr (mid_of (n := 760) (by norm_num) h0 (h200.trans (by norm_num)))
  obtain ⟨f, s1, s2⟩ := Nr.sqrt hE hm (by norm_num)
  have t0 := Real.sqrt_nonneg e
  have p := erfcx_pos √e
  have v0 : 0 ≤ val (ExecFloat.Binary.sqrt E) := by
    have := (abs_le.1 s2).1; norm_num at this; linarith only [this, t0]
  have k : |erfcx (val (ExecFloat.Binary.sqrt E)) - erfcx √e| ≤ (16387 : ℝ) / 2 ^ 52 * erfcx √e := by
    rcases eq_or_lt_of_le t0 with h | h
    · rw [← h] at s2 ⊢
      have : val (ExecFloat.Binary.sqrt E) = 0 := by simpa using s2
      rw [this, sub_self, abs_zero]; have := erfcx_pos 0; positivity
    · refine (Gelu.erfcx_rel h (by positivity) (by norm_num) s2).trans (mul_le_mul_of_nonneg_right (by norm_num) p.le)
  have v20 : val (ExecFloat.Binary.sqrt E) ≤ 2 ^ 20 := by
    have h15 : √e ≤ 15 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [h200]
    have := (abs_le.1 s2).2; norm_num at this ⊢; linarith only [this, h15]
  obtain ⟨g, -, c⟩ := ecF_near f v0 v20
  refine ⟨g, by rw [abs_of_pos p], ?_⟩
  have k2 := (abs_le.1 k).2
  have s3 := abs_sub_le (val (ecF (ExecFloat.Binary.sqrt E))) (erfcx (val (ExecFloat.Binary.sqrt E))) (erfcx √e)
  norm_num at c k k2 s3 ⊢
  linarith only [c, k, k2, s3, p]

private theorem ks : (decodes wS2P (dq wS2P) = true ∧ |dq wS2P ^ 2 * (2 * 3.14159265358979323846) - 1| ≤ 1 / 2 ^ 51) ∧ 0 < dq wS2P ∧ decodes wHalf (1 / 2) = true ∧
    decodes w110 110 = true := by decide +kernel

private theorem s2p_nr : Nr 8 (c64 wS2P) (1 / √(2 * Real.pi)) := by
  obtain ⟨⟨h1, h2⟩, h3, -, -⟩ := ks
  obtain ⟨f, v⟩ := of_decodes h1
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  have h3' : (0 : ℝ) < (dq wS2P : ℝ) := by exact_mod_cast h3
  push_cast at h2'
  set q : ℝ := (dq wS2P : ℝ)
  have p0 : 0 < 2 * Real.pi := by positivity
  set r := √(2 * Real.pi) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 p0
  have rr : r * r = 2 * Real.pi := Real.mul_self_sqrt p0.le
  have q1 : q ^ 2 ≤ 1 := by
    have := (abs_le.1 h2').2; norm_num at this; linarith only [this, sq_nonneg q]
  have e1 : |(q * r) ^ 2 - 1| ≤ 1 / 2 ^ 50 := by
    rw [mul_pow, pow_two r, rr]
    have s := abs_sub_le (q ^ 2 * (2 * Real.pi)) (q ^ 2 * (2 * 3.14159265358979323846)) 1
    have s2 : |q ^ 2 * (2 * Real.pi) - q ^ 2 * (2 * 3.14159265358979323846)| ≤ 1 / 2 ^ 60 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg q)]
      have : |2 * Real.pi - 2 * 3.14159265358979323846| ≤ 1 / 2 ^ 60 := by
        rw [abs_le]; constructor <;> norm_num at p1 p2 ⊢ <;> linarith only [p1, p2]
      exact (mul_le_mul q1 this (abs_nonneg _) zero_le_one).trans (by norm_num)
    norm_num at h2' s2 s ⊢; linarith only [h2', s2, s]
  have e2 : |q * r - 1| ≤ 1 / 2 ^ 50 := by
    have z := mul_pos h3' r0
    have : |q * r - 1| * (q * r + 1) = |(q * r) ^ 2 - 1| := by
      rw [show (q * r) ^ 2 - 1 = (q * r - 1) * (q * r + 1) by ring, abs_mul, abs_of_pos (by linarith only [z] : 0 < q * r + 1)]
    have m := mul_nonneg (abs_nonneg (q * r - 1)) z.le
    linarith only [this, m, e1]
  refine ⟨f, by rw [abs_of_pos (by positivity)], ?_⟩
  rw [v, show q - 1 / r = (q * r - 1) * (1 / r) by field_simp, abs_mul, abs_of_pos (by positivity : 0 < 1 / r)]
  exact mul_le_mul_of_nonneg_right (e2.trans (by norm_num)) (by positivity)

/-- What is known of the arguments. -/
structure MiIn (A B D S0 : Binary64) (a b x : ℝ) : Prop where
  A : Fin64 A ∧ val A = a
  B : Fin64 B ∧ val B = b
  D : DIn D ((a + b) * x - a)
  S : Nr 4 S0 (x * b + (a - x * a))
  a8 : 8 ≤ a
  a1 : a ≤ 2 ^ 128
  b8 : 8 ≤ b
  b1 : b ≤ 2 ^ 128
  x0 : 0 < x
  x1 : x < 1
  h3 : 3 * |(a + b) * x - a| ≤ x * b + (a - x * a)

section
variable {A B D S0 : Binary64} {a b x : ℝ}

/-- The correction, `w = d/S0`. -/
theorem miR_near (f : Bool) (h : MiIn A B D S0 a b x) :
    let w := ((a + b) * x - a) / (x * b + (a - x * a))
    Ab 5000 (miR f A B D S0) (sR (uc a b) w (um a b) * √(uc a b / (2 * Real.pi))) (81 / 200 * √(uc a b / (2 * Real.pi))) ∧
      |sR (uc a b) w (um a b)| ≤ 81 / 200 := by
  intro w
  have a0 : 0 < a := by linarith only [h.a8]
  have b0 : 0 < b := by linarith only [h.b8]
  have nA : Nr 0 A a := by have := Nr.exact h.A.1 (by rw [h.A.2]; exact a0.le) 0; rwa [h.A.2] at this
  have nB : Nr 0 B b := by have := Nr.exact h.B.1 (by rw [h.B.2]; exact b0.le) 0; rwa [h.B.2] at this
  have n1 : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this
  have bA : Bd 0 128 a := ⟨by norm_num; linarith only [h.a8], h.a1⟩
  have bB : Bd 0 128 b := ⟨by norm_num; linarith only [h.b8], h.b1⟩
  have bO : Bd 0 0 (1 : ℝ) := ⟨by norm_num, by norm_num⟩
  have b1A := bO.div bA
  have b1B := bO.div bB
  have IA := n1.div nA a0 (b1A.mid (by norm_num) (by norm_num)) (by norm_num)
  have IB := n1.div nB b0 (b1B.mid (by norm_num) (by norm_num)) (by norm_num)
  have c1 : uc a b ≤ 1 / 4 := by
    have := one_div_le_one_div_of_le (by norm_num) h.a8
    have := one_div_le_one_div_of_le (by norm_num) h.b8
    unfold uc; linarith only [‹1 / a ≤ 1 / 8›, this]
  have bC : Bd 128 0 (uc a b) := ⟨by have t1 := b1A.1; have t2 := b1B.pos; unfold uc; linarith only [t1, t2], by rw [pow_zero]; linarith only [c1]⟩
  have C : Nr 2 (cN 1 / A + cN 1 / B) (uc a b) := Nr.add IA IB (bC.mid (by norm_num) (by norm_num)) (by norm_num)
  have bR : Bd 0 129 (a + b) := ⟨by norm_num; linarith only [h.a8, b0], by rw [show (2 : ℝ) ^ 129 = 2 ^ 128 + 2 ^ 128 by ring]; exact add_le_add h.a1 h.b1⟩
  have r0 := bR.pos
  have R := Nr.add nA nB (bR.mid (by norm_num) (by norm_num)) (by norm_num)
  have N := (show Ab 0 B b b from nB).subK (K := 1) (e := a + b) (show Ab 0 A a a from nA) (bR.mid (by norm_num) (by norm_num))
    (by rw [abs_le]; constructor <;> linarith only [a0, b0]) (by push_cast; linarith only []) (by norm_num)
  have e1 : (a + b) / (a + b) = 1 := div_self r0.ne'
  have M := N.div R r0 (by rw [e1]; exact mid_ge le_rfl (one_le_pow₀ (by norm_num))) (by norm_num)
  rw [e1] at M
  have y0 : 0 < 1 - x := by linarith only [h.x1]
  have p1 := mul_pos h.x0 b0
  have p2 : 0 < a - x * a := by have := mul_pos a0 y0; linarith only [this]
  have S00 : 0 < x * b + (a - x * a) := add_pos p1 p2
  have W : Ab 20 (D / S0) w (1 / 3) := by
    obtain ⟨fD, ⟨z, v⟩ | ⟨g, k⟩⟩ := h.D
    · have s0 : 0 < val S0 := by have := (abs_le.1 h.S.2.2).1; norm_num at this; linarith only [this, S00]
      have f := div_fin fD h.S.1 s0.ne' (by rw [v, zero_div, abs_zero]; positivity)
      have e : val (D / S0) = 0 := by rw [div_val h.S.1 f, v, zero_div, roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))]
      have w0 : w = 0 := by simp only [w, z, zero_div]
      rw [w0]; exact ⟨f, by norm_num, by rw [e]; norm_num⟩
    · have q : |(a + b) * x - a| / (x * b + (a - x * a)) ≤ 1 / 3 := by rw [div_le_iff₀ S00]; linarith only [h.h3]
      have su : x * b + (a - x * a) ≤ 2 ^ 129 := by
        have t1 := mul_le_mul_of_nonneg_right h.x1.le b0.le
        have t2 := mul_pos h.x0 a0
        rw [show (2 : ℝ) ^ 129 = 2 ^ 128 + 2 ^ 128 by ring]; linarith only [t1, h.a1, h.b1, t2]
      refine ((show Ab 2 D _ |(a + b) * x - a| from ⟨fD, le_rfl, by push_cast; exact k⟩).div h.S S00 (mid_of (n := 500) (by norm_num) ?_ (q.trans (by norm_num))) (by norm_num)).mono
        (by norm_num) q
      rw [le_div_iff₀ S00]
      exact (mul_le_mul_of_nonneg_left su (by positivity)).trans (le_trans (by norm_num) g)
  have S := sF_near f (C.mono (by norm_num) le_rfl) (le_trans (by norm_num) bC.1) c1 (M.mono (by norm_num) le_rfl) W
  have Q := Nr.sqrt C (.inr (bC.mid (by norm_num) (by norm_num))) (by norm_num)
  have sb : Bd 128 0 √(uc a b) := by
    constructor
    · rw [Real.le_sqrt (by positivity) bC.pos.le]
      refine le_trans ?_ bC.1
      norm_num
    · rw [pow_zero, Real.sqrt_le_left zero_le_one]; linarith only [c1]
  have pb : Bd 2 0 (1 / √(2 * Real.pi)) := by
    have p3 := Real.pi_gt_three
    have p4 := Real.pi_lt_four
    have p0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    constructor
    · refine one_div_le_one_div_of_le p0 ?_
      rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith only [p4]
    · rw [pow_zero, div_le_one p0, Real.le_sqrt zero_le_one (by positivity)]; linarith only [p3]
  have T := Q.mul s2p_nr ((sb.mul pb).mid (by norm_num) (by norm_num)) (by norm_num)
  have e2 : √(uc a b) * (1 / √(2 * Real.pi)) = √(uc a b / (2 * Real.pi)) := by rw [mul_one_div, ← Real.sqrt_div bC.pos.le]
  have bt := sb.mul pb
  rw [e2] at T bt
  have b81 : Bd 2 0 (81 / 200 : ℝ) := ⟨by norm_num, by norm_num⟩
  exact ⟨(S.mul T ((b81.mul bt).mid (by norm_num) (by norm_num)) (by norm_num)).mono (by norm_num) le_rfl, S.2.1⟩
/-- What the uniform form approximates. -/
theorem mi_real (h : MiIn A B D S0 a b x) {s : Bool} (h0 : s = false → (a + b) * x - a ≤ 0) (h1 : s = true → 0 ≤ (a + b) * x - a) :
    let w := ((a + b) * x - a) / (x * b + (a - x * a))
    let T := 1 / 2 * erfcx √(ue a b w) + (if s then -1 else 1) * (sR (uc a b) w (um a b) * √(uc a b / (2 * Real.pi)))
    |Real.exp (-ue a b w) * T - co s (betainc a b x)| ≤ 1 / 2 ^ 26 * co s (betainc a b x) := by
  intro w T
  have a0 : 0 < a := by linarith only [h.a8]
  have b0 : 0 < b := by linarith only [h.b8]
  have p1 := mul_pos h.x0 b0
  have p2 : 0 < a - x * a := by have := mul_pos a0 (by linarith only [h.x1] : 0 < 1 - x); linarith only [this]
  have S00 : 0 < x * b + (a - x * a) := add_pos p1 p2
  have k1 := le_abs_self ((a + b) * x - a)
  have k2 := neg_abs_le ((a + b) * x - a)
  have w1 : -(1 / 3) ≤ w := by rw [le_div_iff₀ S00]; linarith only [h.h3, k2]
  have w2 : w ≤ 1 / 3 := by rw [div_le_iff₀ S00]; linarith only [h.h3, k1]
  have ex : ux a b w = x := by
    have e1 : 1 + w = 2 * (x * b) / (x * b + (a - x * a)) := by rw [eq_div_iff S00.ne', add_mul, div_mul_cancel₀ _ S00.ne']; ring
    have e2 : 1 - w = 2 * (a - x * a) / (x * b + (a - x * a)) := by rw [eq_div_iff S00.ne', sub_mul, div_mul_cancel₀ _ S00.ne']; ring
    unfold ux
    rw [e1, e2, div_eq_iff (by positivity)]
    field_simp; ring
  have E0 : 0 ≤ ue a b w := by
    have := eS_ue a0 b0 h.x0 h.x1
    rw [show ue a b w = _ from this.symm]
    have q : ∀ {a d : ℝ}, 0 < a → -(a / 2) ≤ d → 0 ≤ eS a d := fun {a d} a0 h1 => by
      have hl : 1 / 2 ≤ 1 + d / a := by have : -(1 / 2) ≤ d / a := by rw [le_div_iff₀ a0]; linarith only [h1]
                                        linarith only [this]
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith only [hl] : 0 < 1 + d / a)) a0.le
      rw [add_sub_cancel_left, mul_div_cancel₀ _ a0.ne'] at this
      unfold eS; linarith only [this]
    have p3 := mul_pos h.x0 a0
    have p4 : 0 < b - x * b := by have := mul_pos b0 (by linarith only [h.x1] : 0 < 1 - x); linarith only [this]
    exact add_nonneg (q a0 (by linarith only [h.h3, k2, p1, p2, p3])) (q b0 (by linarith only [h.h3, k1, p1, p2, p4]))
  have eT : erfc √(ue a b w) = Real.exp (-ue a b w) * erfcx √(ue a b w) := by rw [erfc_eq_exp_mul_erfcx, Real.sq_sqrt E0]
  cases s with
  | false =>
    have u := unif h.a8 h.b8 w1 (div_nonpos_of_nonpos_of_nonneg (h0 rfl) S00.le)
    rw [ex, ua, eT] at u
    simp only [co, T, Bool.false_eq_true, ite_false]
    convert u using 2; ring
  | true =>
    have u := unif' h.a8 h.b8 (div_nonneg (h1 rfl) S00.le) w2
    rw [ex, eT] at u
    simp only [co, T, ite_true]
    convert u using 2; ring

/-- **The uniform form.** -/
theorem mid_good {K : Ker} (hK : KerOK K) (f : Bool) (h : MiIn A B D S0 a b x) {s : Bool} (h0 : s = false → (a + b) * x - a ≤ 0)
    (h1 : s = true → 0 ≤ (a + b) * x - a) :
    Ulp1 (outM s (miE A B D) (miV K s (miR f A B D S0) (miE A B D))) (betainc a b x) := by
  have a0 : 0 < a := by linarith only [h.a8]
  have b0 : 0 < b := by linarith only [h.b8]
  have I0 := betainc_nonneg a0 b0 h.x0.le h.x1.le
  have I1 := betainc_le_one a0 b0 h.x0.le h.x1.le
  have R := mi_real h h0 h1
  obtain ⟨hR, sb⟩ := miR_near f h
  obtain ⟨hE, hz⟩ := miE_near h.A h.B h.a8 h.a1 h.b8 h.b1 h.x0 h.x1 h.D h.h3
  have r0 : 0 < a + b := by positivity
  have y0 : 0 < 1 - x := by linarith only [h.x1]
  -- `c·E ≤ 1/2`
  have cE : uc a b * ue a b (((a + b) * x - a) / (x * b + (a - x * a))) ≤ 1 / 2 := by
    have k := eS_le a0 b0 h.x0 h.x1
    rw [eS_ue a0 b0 h.x0 h.x1] at k
    have xy : 0 < x * (1 - x) := mul_pos h.x0 y0
    have c0 : 0 < uc a b := by unfold uc; positivity
    refine (mul_le_mul_of_nonneg_left k c0.le).trans ?_
    have e : uc a b * (((a + b) * x - a) ^ 2 / ((a + b) * (x * (1 - x)))) = ((a + b) * x - a) ^ 2 / (a * b * (x * (1 - x))) := by
      unfold uc; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have q := pow_le_pow_left₀ (by positivity) h.h3 2
    rw [mul_pow, sq_abs] at q
    have e2 : (x * b + (a - x * a)) ^ 2 = ((a + b) * x - a) ^ 2 + 4 * (a * b * (x * (1 - x))) := by ring
    rw [e2] at q; linarith only [q]
  have c1 : uc a b ≤ 1 / 4 := by
    have h1 := one_div_le_one_div_of_le (by norm_num) h.a8
    have h2 := one_div_le_one_div_of_le (by norm_num) h.b8
    unfold uc; linarith only [h1, h2]
  have c0 : 0 < uc a b := by unfold uc; positivity
  simp only at R hR sb
  set E := ue a b (((a + b) * x - a) / (x * b + (a - x * a))) with hEd
  set S := sR (uc a b) (((a + b) * x - a) / (x * b + (a - x * a))) (um a b)
  have E0 : 0 ≤ E := by
    rcases hz with z | z
    · exact z.1.ge
    · exact (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 760).trans z
  obtain ⟨qe, Sq⟩ := cor_le c0 c1 E0 cE sb
  set q := √(uc a b / (2 * Real.pi)) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have q1 : q ≤ 1 / 5 := by
    rw [hq, Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    have := Real.pi_gt_d4
    norm_num at this ⊢; linarith only [this, c1]
  have ep := erfcx_pos √E
  have e1 : erfcx √E ≤ 1 := by
    have h := Gelu.erfcx_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (Real.sqrt_nonneg E)) (Real.sqrt_nonneg E)
    rwa [show erfcx 0 = 1 by rw [erfcx, show erfc 0 = 1 by unfold erfc; rw [erf_zero]; ring]; simp] at h
  have Sq' : |S * q| ≤ 81 / 200 * q := by rw [abs_mul, abs_of_nonneg q0]; exact mul_le_mul_of_nonneg_right sb q0
  have Sq2 : |S * q| ≤ 27 / 100 * erfcx √E := by rw [abs_mul, abs_of_nonneg q0]; exact Sq
  set σ : ℝ := if s then -1 else 1 with hσ
  have σ1 : ∀ z : ℝ, |σ * z| = |z| := fun z => by rw [hσ]; cases s <;> simp
  set T := 1 / 2 * erfcx √E + σ * (S * q) with hT
  have aT := abs_le.1 ((σ1 (S * q)).le.trans Sq2)
  have bT := abs_le.1 ((σ1 (S * q)).le.trans Sq')
  have T0 : 23 / 100 * erfcx √E ≤ T := by linarith only [aT.1, hT]
  have T1 : T ≤ 581 / 1000 := by linarith only [bT.2, hT, e1, q1]
  have Tp : 0 < T := by linarith only [T0, ep]
  set J := co s (betainc a b x) with hJ
  have J0 : 0 ≤ J := by rw [hJ]; unfold co; split_ifs <;> linarith only [I0, I1]
  have cc : co s J = betainc a b x := by rw [hJ]; unfold co; cases s <;> simp
  have R1 := abs_le.1 R
  have x0 := Real.exp_pos (-E)
  obtain ⟨-, -, o3, o4⟩ := ks
  obtain ⟨f1, v1⟩ := of_decodes o4
  have L := lt_iff f1 hE.1
  rw [v1] at L; push_cast at L
  have dE := abs_le.1 hE.2.2
  rw [← cc]
  unfold outM
  by_cases hx : 110 < val (miE A B D)
  · rw [ite_eq_left (L.2 hx)]
    refine end_good J0 ?_
    have E1 : 109 ≤ E := by have := dE.2; norm_num at this; linarith only [this, hx]
    have l2 := Real.log_two_lt_d9
    have : Real.exp (-E) ≤ 1 / 2 ^ 151 := by
      rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 ^ 151 by positivity)]
      refine Real.exp_le_exp.2 ?_
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [l2, E1]
    have m := mul_le_mul this T1 Tp.le (by positivity)
    norm_num at m R1 ⊢; linarith only [m, R1.1, J0]
  · rw [ite_eq_right (fun g => hx (L.1 g))]
    have E1 : E ≤ 111 := by have := dE.1; norm_num at this; linarith only [this, not_lt.1 hx, E0]
    -- the bracket
    have hH : Nr 0 (c64 wHalf) (1 / 2) := by
      obtain ⟨f, v⟩ := of_decodes o3
      refine ⟨f, by rw [abs_of_pos (by norm_num)], ?_⟩
      rw [v]; norm_num
    have EC := ecE_near hE hz (E1.trans (by norm_num))
    have elo : 1 / 1000 ≤ erfcx √E := by
      have t0 := Real.sqrt_nonneg E
      have h15 : √E ≤ 15 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [E1]
      refine le_trans ?_ (Gelu.erfcx_anti (Set.mem_Ici.2 t0) (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 15)) h15)
      have k := Gelu.erfcx_lower (by norm_num : (0 : ℝ) ≤ 15)
      have p : √Real.pi ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_lt_four]
      have q : 1 ≤ 2 / √Real.pi := by rw [le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]; linarith only [p]
      norm_num at k; linarith only [k, q]
    have m1 : ∀ {z : ℝ}, 1 / 2 ^ 20 ≤ z → z ≤ 2 ^ 20 → Mid z := fun h1 h2 => mid_of (n := 20) (by norm_num) h1 h2
    have H := hH.mul EC (m1 (by norm_num; linarith only [elo]) (by norm_num; linarith only [e1])) (by norm_num)
    have RR : Ab 540801 (if s then -(miR f A B D S0) else miR f A B D S0) (σ * (S * q)) (1 / 2 * erfcx √E) := by
      have h2 := hR.mono (m := 540801) (c := 1 / 2 * erfcx √E) (by norm_num) (by linarith only [qe, ep])
      cases s with
      | false => simpa [hσ] using h2
      | true =>
        obtain ⟨g1, g2, g3⟩ := h2
        simp only [hσ, ite_true]
        exact ⟨neg_fin g1, by rw [neg_one_mul, abs_neg]; exact g2, by rw [val_neg g1, neg_one_mul, show -val (miR f A B D S0) - -(S * q) = -(val (miR f A B D S0) - S * q) by ring, abs_neg]; exact g3⟩
    have BB := (show Ab 540801 _ _ (1 / 2 * erfcx √E) from H).addK (K := 5) (e := T) RR (m1 (by norm_num; linarith only [elo, T0]) (by norm_num; linarith only [T1])) (abs_of_pos Tp).le
      (by push_cast; linarith only [T0, ep]) (by norm_num)
    -- the exponential
    have kX : |val (-(miE A B D)) - -E| ≤ 1819000 / 2 ^ 52 := by
      rw [val_neg hE.1, show -val (miE A B D) - -E = -(val (miE A B D) - E) by ring, abs_neg]
      refine hE.2.2.trans ?_
      push_cast; norm_num; linarith only [E1]
    obtain ⟨fX, -, rX⟩ := ex_rt hK (neg_fin hE.1) kX (by norm_num) (by linarith only [E0])
    have be : Bd 182 0 (Real.exp (-E)) := by
      have l2 := Real.log_two_gt_d9
      constructor
      · rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 ^ 182 by positivity)]
        refine Real.exp_le_exp.2 ?_
        rw [one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [l2, E1]
      · rw [pow_zero]; exact Real.exp_le_one_iff.2 (by linarith only [E0])
    have nE : Nr 1819020 (K.ex.run (-(miE A B D))) (Real.exp (-E)) := by
      refine ⟨fX, (abs_of_pos x0).le, rX.trans ?_⟩
      have e0 : eta 0 ≤ 1 / 2 ^ 60 * Real.exp (-E) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left be.1 (by positivity)); norm_num [eta]
      norm_num at e0 ⊢; linarith only [e0, x0]
    have bt : Bd 20 0 T := ⟨by norm_num; linarith only [elo, T0], by rw [pow_zero]; linarith only [T1]⟩
    have V := nE.mul BB ((be.mul bt).mid (by norm_num) (by norm_num)) (by norm_num)
    have xT := mul_pos x0 Tp
    have xT1 : Real.exp (-E) * T ≤ 581 / 1000 := (mul_le_mul be.2 T1 Tp.le (by positivity)).trans (by norm_num)
    have k := V.2.2
    change |val (miV K s (miR f A B D S0) (miE A B D)) - _| ≤ _ at k
    have J1 : J ≤ 582 / 1000 := by have := R1.1; norm_num at this; linarith only [this, xT1, J0]
    have fin : |val (miV K s (miR f A B D S0) (miE A B D)) - J| ≤ 172 / 10 / 2 ^ 30 * J := by
      have := abs_sub_le (val (miV K s (miR f A B D S0) (miE A B D))) (Real.exp (-E) * T) J
      have r2 := R1.2
      norm_num at k R r2 ⊢; linarith only [this, k, R, r2, J0]
    have t : (0 : ℝ) < 1 / 2 ^ 170 := by positivity
    have t2 : (0 : ℝ) < 1 / 2 ^ 156 := by positivity
    cases s with
    | false =>
      simp only [co, Bool.false_eq_true, ite_false]
      refine rnd31 V.1 J0 (by linarith only [J1]) (fin.trans ?_)
      generalize (1 : ℝ) / 2 ^ 156 = z at *
      norm_num; linarith only [J0, t2]
    | true =>
      simp only [co, ite_true]
      refine rnd31_sub V.1 J0 (by linarith only [J1]) (fin.trans ?_)
      generalize (1 : ℝ) / 2 ^ 170 = z at *
      norm_num; linarith only [J1, t]
end

end Mathri.Special.BetaincReg.F32
