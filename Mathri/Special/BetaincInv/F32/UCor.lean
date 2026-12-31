/-
The bracket `T` of the uniform form and Stirling's corrections in binary64: `miR` near the correction for an `S0` within 16 units (`uR_near`; the
forward function has 4), `unTF` near `T` for `E ≤ 111` (`unT_near`), `hF` as a relative error (`hF_nr`).
-/
module

public import Mathri.Special.BetaincInv.F32.UFn
public import Mathri.Special.BetaincInv.UReal
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.GammaInc.F32.BigE
import Mathri.Special.GammaInc.LoopsErr
import Mathri.Special.Gelu.Real
import Mathri.Real.Erfcx
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32
open Mathri.Erf (dq)

/-- What is known of the arguments: `BetaincReg.F32.MiIn` with more room for `S0`. -/
structure UIn (A B D S0 : Binary64) (a b x : ℝ) : Prop where
  A : Fin64 A ∧ val A = a
  B : Fin64 B ∧ val B = b
  D : DIn D ((a + b) * x - a)
  S : Nr 16 S0 (x * b + (a - x * a))
  a8 : 8 ≤ a
  a1 : a ≤ 2 ^ 128
  b8 : 8 ≤ b
  b1 : b ≤ 2 ^ 128
  x0 : 0 < x
  x1 : x < 1
  h3 : 3 * |(a + b) * x - a| ≤ x * b + (a - x * a)

section
variable {A B D S0 : Binary64} {a b x : ℝ}

theorem _root_.Mathri.Special.BetaincReg.F32.MiIn.uin (h : MiIn A B D S0 a b x) : UIn A B D S0 a b x :=
  { h with S := h.S.mono (by norm_num) le_rfl }

theorem UIn.pt (h : UIn A B D S0 a b x) : UPt a b x := ⟨h.a8, h.b8, h.x0, h.x1, h.h3⟩

/-- `1/a`, `1/b`, `1/(a+b)`, `√c`. -/
theorem uc_near (h : UIn A B D S0 a b x) : Nr 1 (cN 1 / A) (1 / a) ∧ Nr 1 (cN 1 / B) (1 / b) ∧ Nr 2 (cN 1 / (A + B)) (1 / (a + b)) ∧
    Nr 2 (cN 1 / A + cN 1 / B) (uc a b) ∧ Nr 3 (ExecFloat.Binary.sqrt (cN 1 / A + cN 1 / B)) √(uc a b) ∧ Bd 128 0 (uc a b) ∧ Bd 128 0 √(uc a b) := by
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
  have c1 := (uc_bd h.pt).2
  have bC : Bd 128 0 (uc a b) := ⟨by have t1 := b1A.1; have t2 := b1B.pos; unfold uc; linarith only [t1, t2], by rw [pow_zero]; linarith only [c1]⟩
  have C : Nr 2 (cN 1 / A + cN 1 / B) (uc a b) := Nr.add IA IB (bC.mid (by norm_num) (by norm_num)) (by norm_num)
  have bR : Bd 0 129 (a + b) := ⟨by norm_num; linarith only [h.a8, b0], by rw [show (2 : ℝ) ^ 129 = 2 ^ 128 + 2 ^ 128 by ring]; exact add_le_add h.a1 h.b1⟩
  have R := Nr.add nA nB (bR.mid (by norm_num) (by norm_num)) (by norm_num)
  have IR := n1.div R bR.pos ((bO.div bR).mid (by norm_num) (by norm_num)) (by norm_num)
  have Q := Nr.sqrt C (.inr (bC.mid (by norm_num) (by norm_num))) (by norm_num)
  have sb : Bd 128 0 √(uc a b) := by
    constructor
    · rw [Real.le_sqrt (by positivity) bC.pos.le]
      refine le_trans ?_ bC.1
      norm_num
    · rw [pow_zero, Real.sqrt_le_left zero_le_one]; linarith only [c1]
  exact ⟨IA, IB, IR, C, Q, bC, sb⟩

private theorem ks : (decodes wS2P (dq wS2P) = true ∧ |dq wS2P ^ 2 * (2 * 3.14159265358979323846) - 1| ≤ 1 / 2 ^ 51) ∧ 0 < dq wS2P ∧ dq wS2P ≤ 1 ∧
    (decodes wQ2P (dq wQ2P) = true ∧ |dq wQ2P * dq wS2P - 1| ≤ 1 / 2 ^ 51) ∧ decodes wHalf (1 / 2) = true := by decide +kernel

theorem half_nr : Nr 0 (c64 wHalf) (1 / 2) := by
  obtain ⟨f, v⟩ := of_decodes ks.2.2.2.2
  refine ⟨f, by rw [abs_of_pos (by norm_num)], ?_⟩
  rw [v]; norm_num

private theorem s2p_q : |(dq wS2P : ℝ) * √(2 * Real.pi) - 1| ≤ 1 / 2 ^ 50 := by
  obtain ⟨⟨-, h2⟩, h3, -, -, -⟩ := ks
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
  have z := mul_pos h3' r0
  have : |q * r - 1| * (q * r + 1) = |(q * r) ^ 2 - 1| := by
    rw [show (q * r) ^ 2 - 1 = (q * r - 1) * (q * r + 1) by ring, abs_mul, abs_of_pos (by linarith only [z] : 0 < q * r + 1)]
  have m := mul_nonneg (abs_nonneg (q * r - 1)) z.le
  linarith only [this, m, e1]

theorem s2p_nr : Nr 8 (c64 wS2P) (1 / √(2 * Real.pi)) := by
  obtain ⟨f, v⟩ := of_decodes ks.1.1
  have r0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  refine ⟨f, by rw [abs_of_pos (by positivity)], ?_⟩
  rw [v, show (dq wS2P : ℝ) - 1 / √(2 * Real.pi) = (dq wS2P * √(2 * Real.pi) - 1) * (1 / √(2 * Real.pi)) by field_simp, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / √(2 * Real.pi))]
  exact mul_le_mul_of_nonneg_right (s2p_q.trans (by norm_num)) (by positivity)

theorem q2p_nr : Nr 16 (c64 wQ2P) √(2 * Real.pi) := by
  obtain ⟨-, h3, h1, ⟨hd, h4⟩, -⟩ := ks
  obtain ⟨f, v⟩ := of_decodes hd
  have r0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have h4' := (Rat.cast_le (K := ℝ)).2 h4
  have h3' : (0 : ℝ) < (dq wS2P : ℝ) := by exact_mod_cast h3
  push_cast at h4'
  have s := s2p_q
  refine ⟨f, by rw [abs_of_pos r0], ?_⟩
  change |val (ExecFloat.Binary.ofNatBits wQ2P) - _| ≤ _
  rw [v]
  set q : ℝ := (dq wS2P : ℝ)
  set t : ℝ := (dq wQ2P : ℝ)
  set r := √(2 * Real.pi)
  -- `q·(t - r) = (t·q - 1) - (q·r - 1)`
  have e : q * |t - r| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 50 := by
    rw [show q * |t - r| = |q * (t - r)| by rw [abs_mul, abs_of_pos h3'], show q * (t - r) = (t * q - 1) - (q * r - 1) by ring]
    exact (abs_sub _ _).trans (add_le_add h4' s)
  have l : 1 / 2 ≤ q * r := by have := (abs_le.1 s).1; norm_num at this; linarith only [this]
  refine le_of_mul_le_mul_left ?_ h3'
  norm_num at e ⊢; linarith only [e, l]

/-- **The correction.** -/
theorem uR_near (f : Bool) (h : UIn A B D S0 a b x) :
    Ab 5000 (miR f A B D S0) (uR a b x) (81 / 200 * √(uc a b / (2 * Real.pi))) ∧ |sR (uc a b) (uw a b x) (um a b)| ≤ 81 / 200 := by
  have a0 : 0 < a := by linarith only [h.a8]
  have b0 : 0 < b := by linarith only [h.b8]
  obtain ⟨-, -, -, C, Q, bC, sb⟩ := uc_near h
  have nA : Nr 0 A a := by have := Nr.exact h.A.1 (by rw [h.A.2]; exact a0.le) 0; rwa [h.A.2] at this
  have nB : Nr 0 B b := by have := Nr.exact h.B.1 (by rw [h.B.2]; exact b0.le) 0; rwa [h.B.2] at this
  have c1 := (uc_bd h.pt).2
  have bR : Bd 0 129 (a + b) := ⟨by norm_num; linarith only [h.a8, b0], by rw [show (2 : ℝ) ^ 129 = 2 ^ 128 + 2 ^ 128 by ring]; exact add_le_add h.a1 h.b1⟩
  have r0 := bR.pos
  have R := Nr.add nA nB (bR.mid (by norm_num) (by norm_num)) (by norm_num)
  have N := (show Ab 0 B b b from nB).subK (K := 1) (e := a + b) (show Ab 0 A a a from nA) (bR.mid (by norm_num) (by norm_num))
    (by rw [abs_le]; constructor <;> linarith only [a0, b0]) (by push_cast; linarith only []) (by norm_num)
  have e1 : (a + b) / (a + b) = 1 := div_self r0.ne'
  have M := N.div R r0 (by rw [e1]; exact mid_ge le_rfl (one_le_pow₀ (by norm_num))) (by norm_num)
  rw [e1] at M
  have S00 := h.pt.s0
  have W : Ab 20 (D / S0) (uw a b x) (1 / 3) := by
    obtain ⟨fD, ⟨z, v⟩ | ⟨g, k⟩⟩ := h.D
    · have s0 : 0 < val S0 := by have := (abs_le.1 h.S.2.2).1; norm_num at this; linarith only [this, S00]
      have f := div_fin fD h.S.1 s0.ne' (by rw [v, zero_div, abs_zero]; positivity)
      have e : val (D / S0) = 0 := by rw [div_val h.S.1 f, v, zero_div, roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))]
      have w0 : uw a b x = 0 := by simp only [uw, z, zero_div]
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

theorem ecx_lo {E : ℝ} (E1 : E ≤ 111) : 1 / 1000 ≤ erfcx √E := by
  have t0 := Real.sqrt_nonneg E
  have h15 : √E ≤ 15 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [E1]
  refine le_trans ?_ (Gelu.erfcx_anti (Set.mem_Ici.2 t0) (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 15)) h15)
  have k := Gelu.erfcx_lower (by norm_num : (0 : ℝ) ≤ 15)
  have p : √Real.pi ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_lt_four]
  have q : 1 ≤ 2 / √Real.pi := by rw [le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]; linarith only [p]
  norm_num at k; linarith only [k, q]

/-- **The bracket.** -/
theorem unT_near (f : Bool) (h : UIn A B D S0 a b x) (E1 : uE a b x ≤ 111) :
    Nr 1200000 (unTF f A B D S0) (uT (ge0 D) a b x) ∧ 1 / 5000 ≤ uT (ge0 D) a b x := by
  obtain ⟨hR, sb⟩ := uR_near f h
  obtain ⟨hE, hz⟩ := miE_near h.A h.B h.a8 h.a1 h.b8 h.b1 h.x0 h.x1 h.D h.h3
  change Nr 16385 (miE A B D) (uE a b x) at hE
  change uE a b x = 0 ∧ _ ∨ _ ≤ uE a b x at hz
  obtain ⟨u1, u2, u3, u4⟩ := uT_bd (s := ge0 D) h.pt sb
  have elo := ecx_lo E1
  have T0 : 1 / 5000 ≤ uT (ge0 D) a b x := by linarith only [elo, u3]
  refine ⟨?_, T0⟩
  have ep := erfcx_pos √(uE a b x)
  have e1 : erfcx √(uE a b x) ≤ 3 := by linarith only [u3, u4]
  have EC := ecE_near hE hz (E1.trans (by norm_num))
  have H := half_nr.mul EC (mid_of (n := 20) (by norm_num) (by norm_num; linarith only [elo]) (by norm_num; linarith only [e1])) (by norm_num)
  have RR : Fin64 (if ge0 D then -(miR f A B D S0) else miR f A B D S0) ∧
      |val (if ge0 D then -(miR f A B D S0) else miR f A B D S0) - (if ge0 D then -1 else 1) * uR a b x| ≤ 5000 / 2 ^ 52 * (27 / 100 * erfcx √(uE a b x)) := by
    have k : |val (miR f A B D S0) - uR a b x| ≤ 5000 / 2 ^ 52 * (27 / 100 * erfcx √(uE a b x)) := by
      refine hR.2.2.trans ?_
      push_cast; exact mul_le_mul_of_nonneg_left (by linarith only [u2, ep]) (by positivity)
    cases ge0 D with
    | false => simpa using ⟨hR.1, k⟩
    | true =>
      simp only [ite_true]
      exact ⟨neg_fin hR.1, by rw [val_neg hR.1, show -val (miR f A B D S0) - -1 * uR a b x = -(val (miR f A B D S0) - uR a b x) by ring, abs_neg]; exact k⟩
  unfold unTF unhF
  generalize (if ge0 D then -(miR f A B D S0) else miR f A B D S0) = P at *
  have hd : uT (ge0 D) a b x = 1 / 2 * erfcx √(uE a b x) + (if ge0 D then -1 else 1) * uR a b x := rfl
  generalize (if ge0 D then (-1 : ℝ) else 1) * uR a b x = y at *
  generalize uT (ge0 D) a b x = T at *
  generalize c64 wHalf * ecF (ExecFloat.Binary.sqrt (miE A B D)) = Q at *
  generalize erfcx √(uE a b x) = e at *
  have q2 := H.2.2
  have a1 := abs_add_le (val Q - 1 / 2 * e) (val P - y)
  rw [show val Q - 1 / 2 * e + (val P - y) = val Q + val P - T by rw [hd]; ring] at a1
  have a2 : |val Q + val P - T| ≤ 1190000 / 2 ^ 52 * T := by
    have := RR.2
    norm_num at q2 this ⊢; linarith only [q2, this, a1, u3, ep]
  have Tp : 0 < T := by linarith only [T0]
  have a3 := abs_le.1 a2
  have a4 : |val Q + val P| ≤ 1 := by
    have h1 := a3.1; have h2 := a3.2
    norm_num at h1 h2; rw [abs_le]; constructor <;> linarith only [h1, h2, u4, T0]
  have fs := add_fin H.1 RR.1 (a4.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  refine ⟨fs, (abs_of_pos Tp).le, ?_⟩
  rw [add_val fs]
  have r := rn64 (val Q + val P)
  have t := abs_sub_le (Model.roundAt fmt (val Q + val P)) (val Q + val P) T
  have r2 : |val Q + val P| ≤ 2 * T := by
    have h1 := a3.1; have h2 := a3.2
    norm_num at h1 h2; rw [abs_le]; constructor <;> linarith only [h1, h2, Tp]
  have r3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left T0 (by positivity)); norm_num
  norm_num at r t r3 a2 ⊢; linarith only [r, t, r2, r3, a2, Tp]
end

/-- Stirling's correction as a relative error. -/
theorem hF_nr {U : Binary64} {z : ℝ} (hz : 8 ≤ z) (hU : Nr 3 U (1 / z)) : Nr 131072 (hF U) (Real.exp (-lnG z)) ∧ Bd 1 1 (Real.exp (-lnG z)) := by
  obtain ⟨f, k⟩ := hF_near hz hU
  have p := Real.exp_pos (-lnG z)
  have l := lnG_abs hz
  have q := Real.abs_exp_sub_one_le (x := -lnG z) (by rw [abs_neg]; linarith only [l])
  rw [abs_neg] at q
  have q := abs_le.1 (q.trans (by linarith only [l] : _ ≤ (1 / 40 : ℝ)))
  refine ⟨⟨f, (abs_of_pos p).le, ?_⟩, ⟨by norm_num; linarith only [q.1], by norm_num; linarith only [q.2]⟩⟩
  have e : val (hF U) - Real.exp (-lnG z) = (val (hF U) * Real.exp (lnG z) - 1) * Real.exp (-lnG z) := by
    rw [sub_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
  rw [e, abs_mul, abs_of_pos p]
  exact mul_le_mul_of_nonneg_right (k.trans (by norm_num)) p.le

end Mathri.Special.BetaincInv.F32
