/-
**The uniform form of the inverse** (`uni_main`): for `a, b ≥ 8`, `3|d| ≤ x·b + (1-x)·a`, `d = (a+b)·x - a`, let `J` be the tail on the side of
`d` (`1 - I_x(a, b)` for `d ≥ 0`, else `I_x(a, b)`). `unirF` is `log(p/J)` within `17·2^-30` and `ungF` the slope `x^a·(1-x)^b/B(a, b)/J ≥ 5/4`
within `17·2^-30` of it, relatively; or `unirF = ∞` and `J ≤ 2^-151`.
-/
module

public import Mathri.Special.BetaincInv.F32.UCor
import Mathri.Special.BetaincInv.F32.Eval
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.BetaincReg.F32.Lg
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

private theorem k110 : decodes w110 110 = true := by decide +kernel

/-- The test `110 < E`. -/
theorem e110 {E : Binary64} (h : Fin64 E) : c64 w110 < E ↔ 110 < val E := by
  obtain ⟨f, v⟩ := of_decodes k110
  have L := lt_iff f h
  rw [v] at L; push_cast at L; exact L

section
variable {A B D S0 V : Binary64} {a b x p : ℝ}

/-- The side. -/
theorem uside (h : UIn A B D S0 a b x) : ge0 D = true ↔ 0 ≤ (a + b) * x - a := by
  rw [ge0_iff h.D.1]
  obtain ⟨-, ⟨z, v⟩ | ⟨g, k⟩⟩ := h.D
  · rw [z, v]
  · have g0 : 0 < |(a + b) * x - a| := lt_of_lt_of_le (by positivity) g
    generalize (a + b) * x - a = d at *
    obtain ⟨k1, k2⟩ := abs_le.1 k
    constructor <;> intro s
    · by_contra c
      rw [abs_of_neg (not_le.1 c)] at k1 k2
      norm_num at k2; linarith only [k2, s, not_le.1 c]
    · rw [abs_of_nonneg s] at k1
      norm_num at k1; linarith only [k1, s]

/-- **U1.** -/
theorem uni_res (f : Bool) (h : UIn A B D S0 a b x) (hV : Nr 1 V p) (p0 : 1 / 2 ^ 150 ≤ p) (p1 : p ≤ 1) (hE : val (miE A B D) ≤ 110) :
    Fin64 (unirF f A B D S0 V) ∧ |val (unirF f A B D S0 V) - (Real.log p - Real.log (co (ge0 D) (betainc a b x)))| ≤ 17 / 2 ^ 30 := by
  have side := uside h
  have s0 : ge0 D = false → (a + b) * x - a ≤ 0 := fun g => by
    by_contra c; rw [side.2 (not_le.1 c).le] at g; exact absurd g (by decide)
  obtain ⟨NE, -⟩ := miE_near h.A h.B h.a8 h.a1 h.b8 h.b1 h.x0 h.x1 h.D h.h3
  change Nr 16385 (miE A B D) (uE a b x) at NE
  have E0 := uE_nonneg h.pt
  have dE := abs_le.1 NE.2.2
  have E1 : uE a b x ≤ 111 := by have := dE.1; norm_num at this; linarith only [this, hE, E0]
  obtain ⟨-, sb⟩ := uR_near f h
  obtain ⟨T, T0⟩ := unT_near f h E1
  have T1 := (uT_bd (s := ge0 D) h.pt sb).2.2.2
  have R := ur_real h.pt s0 side.1
  obtain ⟨J0, -⟩ := slope_low h.pt sb s0 side.1
  have un : unirF f A B D S0 V = lg0F (V / unTF f A B D S0) + miE A B D := by
    unfold unirF; rw [ite_eq_right (fun g => absurd ((e110 NE.1).1 g) (not_lt.2 hE))]
  rw [un]
  generalize co (ge0 D) (betainc a b x) = J at *
  generalize uT (ge0 D) a b x = t at *
  generalize unTF f A B D S0 = H at *
  generalize miE A B D = E at *
  generalize uE a b x = e at *
  have t0 : 0 < t := by linarith only [T0]
  have pp : 0 < p := lt_of_lt_of_le (by positivity) p0
  -- `log J = log t - e` within `2^-26`
  obtain ⟨-, lJ⟩ := log_rel (y := Real.exp (-e) * t) J0 R (by norm_num)
  rw [Real.log_mul (Real.exp_pos _).ne' t0.ne', Real.log_exp] at lJ
  -- the quotient
  have lo : 1 / 2 ^ 150 ≤ p / t := by rw [le_div_iff₀ t0]; exact (mul_le_of_le_one_right (by positivity) (by linarith only [T1])).trans p0
  have Q := hV.div T t0 (mid_of (n := 150) (by norm_num) lo (by rw [div_le_iff₀ t0]; norm_num; linarith only [T0, p1])) (by norm_num)
  have q0 : 0 < p / t := div_pos pp t0
  obtain ⟨-, lQ⟩ := log_rel q0 Q.2.2 (by norm_num)
  rw [Real.log_div pp.ne' t0.ne'] at lQ
  have Ql : 1 / 2 ^ 400 ≤ val (V / H) := by
    have k := (abs_le.1 Q.2.2).1
    have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 * (1 / 2 ^ 150) := by norm_num
    norm_num at k; linarith only [k, q0, lo, this]
  obtain ⟨fL, kL, bL⟩ := lg0F_near Q.1 Ql
  generalize lg0F (V / H) = L at *
  generalize Real.log (val (V / H)) = l at *
  -- the sum
  have t2 : 21 / 10 / 2 ^ 1070 ≤ (1 : ℝ) / 2 ^ 60 := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have k1 : |val L - l| ≤ 277000 / 2 ^ 52 := by
    refine kL.trans ?_
    norm_num at t2 ⊢; linarith only [t2, bL]
  have k2 : |val E - e| ≤ 1818800 / 2 ^ 52 := by
    refine NE.2.2.trans ?_
    norm_num; linarith only [E1]
  have b1 : |val L + val E| ≤ 1200 := by
    have c1 := abs_le.1 k1; have c2 := abs_le.1 k2; have c3 := abs_le.1 bL
    norm_num at c1 c2
    rw [abs_le]; constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, E0, E1]
  have fs := add_fin fL NE.1 (b1.trans (le_trans (by norm_num : (1200 : ℝ) ≤ 2 ^ (11 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨fs, ?_⟩
  rw [add_val fs]
  have r := (rn64 (val L + val E)).trans (add_le_add (mul_le_mul_of_nonneg_left b1 (by positivity)) t3)
  clear t2 t3 kL Ql lo R
  norm_num at lJ lQ k1 k2 r ⊢
  have r := abs_le.1 r
  have lJ := abs_le.1 lJ
  have lQ := abs_le.1 lQ
  have k1 := abs_le.1 k1
  have k2 := abs_le.1 k2
  rw [abs_le]; constructor <;> linarith only [r.1, r.2, lJ.1, lJ.2, lQ.1, lQ.2, k1.1, k1.2, k2.1, k2.2]

/-- **U2.** -/
theorem uni_slope (f : Bool) (h : UIn A B D S0 a b x) (hE : val (miE A B D) ≤ 110) :
    Fin64 (ungF f A B D S0) ∧ |val (ungF f A B D S0) - dn a b x / co (ge0 D) (betainc a b x)| ≤
      17 / 2 ^ 30 * (dn a b x / co (ge0 D) (betainc a b x)) := by
  have side := uside h
  have s0 : ge0 D = false → (a + b) * x - a ≤ 0 := fun g => by
    by_contra c; rw [side.2 (not_le.1 c).le] at g; exact absurd g (by decide)
  obtain ⟨NE, -⟩ := miE_near h.A h.B h.a8 h.a1 h.b8 h.b1 h.x0 h.x1 h.D h.h3
  change Nr 16385 (miE A B D) (uE a b x) at NE
  have E1 : uE a b x ≤ 111 := by have := (abs_le.1 NE.2.2).1; norm_num at this; linarith only [this, hE, uE_nonneg h.pt]
  obtain ⟨-, sb⟩ := uR_near f h
  obtain ⟨T, T0⟩ := unT_near f h E1
  have T1 := (uT_bd (s := ge0 D) h.pt sb).2.2.2
  have R := ur_real h.pt s0 side.1
  obtain ⟨J0, -⟩ := slope_low h.pt sb s0 side.1
  obtain ⟨IA, IB, IR, -, Q, bC, sq⟩ := uc_near h
  obtain ⟨GA, gA⟩ := hF_nr h.a8 (IA.mono (by norm_num) le_rfl)
  obtain ⟨GB, gB⟩ := hF_nr h.b8 (IB.mono (by norm_num) le_rfl)
  obtain ⟨GR, gR⟩ := hF_nr (by linarith only [h.a8, h.b8] : 8 ≤ a + b) (IR.mono (by norm_num) le_rfl)
  have bt : Bd 20 0 (uT (ge0 D) a b x) := ⟨by norm_num; linarith only [T0], by rw [pow_zero]; linarith only [T1]⟩
  have bq : Bd 0 2 √(2 * Real.pi) := by
    have p3 := Real.pi_gt_three
    have p4 := Real.pi_lt_four
    constructor
    · rw [pow_zero, div_one, Real.le_sqrt zero_le_one (by positivity)]; linarith only [p3]
    · rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith only [p4]
  have bN := gA.mul gB
  have N := GA.mul GB (bN.mid (by norm_num) (by norm_num)) (by norm_num)
  have b1 := gR.mul sq
  have M1 := GR.mul Q (b1.mid (by norm_num) (by norm_num)) (by norm_num)
  have b2 := b1.mul bq
  have M2 := M1.mul q2p_nr (b2.mid (by norm_num) (by norm_num)) (by norm_num)
  have b3 := b2.mul bt
  have M3 := M2.mul T (b3.mid (by norm_num) (by norm_num)) (by norm_num)
  have Z := N.div M3 b3.pos ((bN.div b3).mid (by norm_num) (by norm_num)) (by norm_num)
  refine ⟨Z.1, ?_⟩
  have z := Z.2.2
  change |val (ungF f A B D S0) - _| ≤ _ at z
  have t0 := bt.pos
  have q0 := bq.pos
  have c0 := sq.pos
  rw [dn_ue h.pt]
  have e1 : √(2 * Real.pi * uc a b) = √(2 * Real.pi) * √(uc a b) := Real.sqrt_mul (by positivity) _
  have e2 : Real.exp (-lnG a) * Real.exp (-lnG b) / (Real.exp (-lnG (a + b)) * √(uc a b) * √(2 * Real.pi) * uT (ge0 D) a b x) =
      Real.exp (lg a b) / √(2 * Real.pi * uc a b) / uT (ge0 D) a b x := by
    rw [e1, show lg a b = -lnG a + -lnG b - -lnG (a + b) by unfold lg; ring, Real.exp_sub, Real.exp_add]
    have := Real.exp_pos (-lnG (a + b))
    field_simp
  rw [e2] at z
  have K0 : 0 < Real.exp (lg a b) / √(2 * Real.pi * uc a b) := by rw [e1]; positivity
  generalize Real.exp (lg a b) / √(2 * Real.pi * uc a b) = K at *
  generalize co (ge0 D) (betainc a b x) = J at *
  generalize uT (ge0 D) a b x = t at *
  generalize val (ungF f A B D S0) = G at *
  have X0 := Real.exp_pos (-uE a b x)
  generalize Real.exp (-uE a b x) = X at *
  clear M3 M2 M1 N Z GA GB GR Q T b3 b2 b1 bN NE
  -- `K/t` against `X·K/J`
  have Y0 : 0 < X * K / J := by positivity
  have Xt := mul_pos X0 t0
  have e3 : K / t = X * K / J * (J / (X * t)) := by field_simp
  have e4 : |J / (X * t) - 1| ≤ 1001 / 1000 / 2 ^ 26 := by
    rw [show J / (X * t) - 1 = -(X * t - J) / (X * t) by field_simp; ring, abs_div, abs_neg, abs_of_pos Xt, div_le_iff₀ Xt]
    have r := (abs_le.1 R).1
    refine R.trans ?_
    norm_num at r ⊢; linarith only [r, J0]
  have e5 : |K / t - X * K / J| ≤ 1001 / 1000 / 2 ^ 26 * (X * K / J) := by
    rw [show K / t - X * K / J = X * K / J * (J / (X * t) - 1) by rw [e3]; ring, abs_mul, abs_of_pos Y0, mul_comm]
    exact mul_le_mul_of_nonneg_right e4 Y0.le
  generalize X * K / J = Y at *
  generalize K / t = W at *
  have s := abs_sub_le G W Y
  have w := (abs_le.1 e5).2
  norm_num at z e5 w ⊢; linarith only [s, z, e5, w, Y0]

/-- **The guard.** -/
theorem uni_big (f : Bool) (h : UIn A B D S0 a b x) (hE : 110 < val (miE A B D)) :
    unirF f A B D S0 V = c64 wInf ∧ co (ge0 D) (betainc a b x) ≤ 1 / 2 ^ 151 := by
  have side := uside h
  have s0 : ge0 D = false → (a + b) * x - a ≤ 0 := fun g => by
    by_contra c; rw [side.2 (not_le.1 c).le] at g; exact absurd g (by decide)
  obtain ⟨NE, -⟩ := miE_near h.A h.B h.a8 h.a1 h.b8 h.b1 h.x0 h.x1 h.D h.h3
  change Nr 16385 (miE A B D) (uE a b x) at NE
  refine ⟨by unfold unirF; rw [ite_eq_left ((e110 NE.1).2 hE)], ?_⟩
  have E1 : 109 ≤ uE a b x := by have := (abs_le.1 NE.2.2).2; norm_num at this; linarith only [this, hE]
  obtain ⟨-, sb⟩ := uR_near f h
  obtain ⟨-, -, t0, T1⟩ := uT_bd (s := ge0 D) h.pt sb
  have R := (abs_le.1 (ur_real h.pt s0 side.1)).1
  obtain ⟨J0, -⟩ := slope_low h.pt sb s0 side.1
  have l2 := Real.log_two_lt_d9
  have k : Real.exp (-uE a b x) ≤ 1 / 2 ^ 151 := by
    rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 ^ 151 by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [l2, E1]
  have Tp : 0 ≤ uT (ge0 D) a b x := by linarith only [t0, erfcx_pos √(uE a b x)]
  have m := mul_le_mul k T1 Tp (by positivity)
  norm_num at m R ⊢; linarith only [m, R, J0]

/-- **The uniform form.** `J` is the tail on the side of `d`. -/
theorem uni_main (f : Bool) (h : UIn A B D S0 a b x) (hV : Nr 1 V p) (p0 : 1 / 2 ^ 150 ≤ p) (p1 : p ≤ 1) :
    let J := co (ge0 D) (betainc a b x)
    (ge0 D = true ↔ 0 ≤ (a + b) * x - a) ∧ 0 < J ∧ 5 / 4 ≤ dn a b x / J ∧
      (unirF f A B D S0 V = c64 wInf ∧ J ≤ 1 / 2 ^ 151 ∨
        Fin64 (unirF f A B D S0 V) ∧ |val (unirF f A B D S0 V) - (Real.log p - Real.log J)| ≤ 17 / 2 ^ 30 ∧
          Fin64 (ungF f A B D S0) ∧ |val (ungF f A B D S0) - dn a b x / J| ≤ 17 / 2 ^ 30 * (dn a b x / J)) := by
  intro J
  have side := uside h
  obtain ⟨J0, g⟩ := slope_low h.pt (uR_near f h).2 (s := ge0 D) (fun g => by
    by_contra c; rw [side.2 (not_le.1 c).le] at g; exact absurd g (by decide)) side.1
  refine ⟨side, J0, g, ?_⟩
  rcases lt_or_ge 110 (val (miE A B D)) with hE | hE
  · exact .inl (uni_big f h hE)
  · obtain ⟨r1, r2⟩ := uni_res f h hV p0 p1 hE
    obtain ⟨g1, g2⟩ := uni_slope f h hE
    exact .inr ⟨r1, r2, g1, g2⟩
end

end Mathri.Special.BetaincInv.F32
