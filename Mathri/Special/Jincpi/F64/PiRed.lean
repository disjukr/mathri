/-
The reduction of `πx` for the far path of `jincpi`: for `x ≥ 8` the fraction of `128x` has at most 53 bits, so the first chunk of
`piC` holds all of it (`redJ_low`), and one product with the pair of `π/128` gives the remainder (`redF`), with FMA in fewer steps.
-/
module

public import Mathri.Special.BesselJ.F64.PhInt
public import Mathri.Special.Beta.F64.Ops
public import Mathri.Sin.F64.NoFma.PHF
import Mathri.Sin.F64.NoFma.PHR
import Mathri.Sin.F64.PHR
import Mathri.Special.F64.ShiftIdx
import Mathri.Special.F64.Dq
import Mathri.F64.TwoSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselJ.F64

set_option exponentiation.threshold 2000

/-- `(n2/2^53 - 1/2)·π/128` as a pair. -/
def redF (b : Bool) (n2 : BitVec 64) : Binary64 × Binary64 :=
  let v := cvt64F n2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH
  if b then
    let rh := v * (ExecFloat.Binary.ofNatBits wPCH : Binary64)
    (rh, ExecFloat.Binary.fma v (ExecFloat.Binary.ofNatBits wPCH) (-rh) + v * (ExecFloat.Binary.ofNatBits wP2 : Binary64))
  else
    let vh := hi v 26
    let a := vh * (ExecFloat.Binary.ofNatBits wQ1 : Binary64)
    let c := (v - vh) * (ExecFloat.Binary.ofNatBits wQ1 : Binary64) + v * (ExecFloat.Binary.ofNatBits wQ2 : Binary64)
    let rh := a + c
    (rh, (a - rh) + c)

private theorem fin_sum {x y : Binary64} (h : Fin64 (x + y)) : Fin64 x ∧ Fin64 y := by
  unfold Fin64 ExecFloat.Binary.isFinite at h ⊢
  rw [ExecFloat.Binary.toModel_hAdd] at h
  exact Model.isFinite_of_isFinite_add fmt_ieee h

/-- A sum with a zero. -/
private theorem addz {t z : Binary64} (h : Fin64 (t + z)) (vz : val z = 0) : Fin64 t ∧ val (t + z) = val t := by
  have ft := (fin_sum h).1
  exact ⟨ft, by rw [add_val h, vz, add_zero, roundAt_of_onGrid (onGrid_val ft)]⟩

private theorem mulz {z c : Binary64} (fz : Fin64 z) (fc : Fin64 c) (vz : val z = 0) : Fin64 (z * c) ∧ val (z * c) = 0 := by
  obtain ⟨f, v, -⟩ := op_mul fz fc (by rw [vz, zero_mul, abs_zero]; positivity)
  exact ⟨f, by rw [v, vz, zero_mul]; exact roundAt_of_onGrid onGrid_zero⟩

/-- A zero of the conversion, times a constant. -/
private theorem cvz {c : Binary64} (fc : Fin64 c) : Fin64 (cvt64F 0#64) ∧ val (cvt64F 0#64) = 0 ∧ Fin64 (cvt64F 0#64 * c) ∧ val (cvt64F 0#64 * c) = 0 := by
  obtain ⟨fz, vz⟩ := cvt_nat (a := 0#64) (by norm_num)
  rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.cast_zero] at vz
  exact ⟨fz, vz, mulz fz fc vz⟩

/-- `n2/2^53 - 1/2`, not zero. -/
private theorem frac {n2 : BitVec 64} (h : n2.toNat < 2 ^ 53) (hn : ¬ n2 = 0x10000000000000#64) :
    Fin64 (cvt64F n2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH) ∧
    val (cvt64F n2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH) = (n2.toNat : ℝ) / 2 ^ 53 - 1 / 2 ∧
    |(n2.toNat : ℝ) / 2 ^ 53 - 1 / 2| ≤ 1 ∧
    ExecFloat.Binary.fma (cvt64F n2) (ExecFloat.Binary.ofNatBits wT53) (ExecFloat.Binary.ofNatBits wNH) = cvt64F n2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH ∧
    cvt64F n2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH + cvt64F 0#64 * (ExecFloat.Binary.ofNatBits wT105 : Binary64) =
      cvt64F n2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH := by
  obtain ⟨f2, v2⟩ := cvt_nat h
  obtain ⟨-, ⟨fT, vT⟩, ⟨fT1, -⟩, -, ⟨fN, vN⟩⟩ := d1PHF_consts
  have hn' : n2.toNat ≠ 2 ^ 52 := fun e => hn (BitVec.eq_of_toNat_eq e)
  push_cast at vT vN
  -- the fraction, exact
  have g1 : OnGrid ((n2.toNat : ℝ) / 2 ^ 53) := by
    have := onGrid_of_int (n2.toNat : ℤ) (-53) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; ring
  have g2 : OnGrid ((n2.toNat : ℝ) / 2 ^ 53 - 1 / 2) := by
    have := onGrid_of_int ((n2.toNat : ℤ) - 2 ^ 52) (-53) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; ring
  have V0 : (n2.toNat : ℝ) / 2 ^ 53 - 1 / 2 ≠ 0 := by
    intro e
    have : (n2.toNat : ℝ) = 2 ^ 52 := by linarith only [e]
    exact hn' (by exact_mod_cast this)
  have c0 : (0 : ℝ) ≤ (n2.toNat : ℝ) / 2 ^ 53 := by positivity
  have c1 : (n2.toNat : ℝ) / 2 ^ 53 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h.le
  have B : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have em : val (cvt64F n2) * val (ExecFloat.Binary.ofNatBits wT53 : Binary64) = (n2.toNat : ℝ) / 2 ^ 53 := by rw [v2, vT]; ring
  obtain ⟨m1, m2, -⟩ := op_mul f2 fT (by rw [em, abs_of_nonneg c0]; exact c1.trans B)
  rw [em, roundAt_of_onGrid g1] at m2
  have ea : (n2.toNat : ℝ) / 2 ^ 53 + -1 / 2 = (n2.toNat : ℝ) / 2 ^ 53 - 1 / 2 := by ring
  have hV : |(n2.toNat : ℝ) / 2 ^ 53 - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [c0, c1]
  obtain ⟨a1, a2, -⟩ := op_add m1 fN (by rw [m2, vN, ea]; exact hV.trans B)
  rw [m2, vN, ea, roundAt_of_onGrid g2] at a2
  have ff : Fin64 (ExecFloat.Binary.fma (cvt64F n2) (ExecFloat.Binary.ofNatBits wT53) (ExecFloat.Binary.ofNatBits wNH)) :=
    (op_fma f2 fT fN (by rw [em, vN, ea]; exact hV.trans B)).1
  have vf : val (ExecFloat.Binary.fma (cvt64F n2) (ExecFloat.Binary.ofNatBits wT53) (ExecFloat.Binary.ofNatBits wNH)) = (n2.toNat : ℝ) / 2 ^ 53 - 1 / 2 := by
    rw [fma_val ff, em, vN, ea, roundAt_of_onGrid g2]
  have ef := eq_of_val (vf.trans a2.symm) (by rw [a2]; exact V0)
  obtain ⟨-, -, z1, w1⟩ := cvz fT1
  have es : cvt64F n2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH + cvt64F 0#64 * (ExecFloat.Binary.ofNatBits wT105 : Binary64) =
      cvt64F n2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH := by
    obtain ⟨f, v, -⟩ := op_add a1 z1 (by rw [w1, a2, add_zero]; exact hV.trans B)
    exact eq_of_val (by rw [v, w1, add_zero, roundAt_of_onGrid (onGrid_val a1)]) (by rw [a2]; exact V0)
  exact ⟨a1, a2, hV, ef, es⟩

private theorem lo0 {v x y : Binary64} (fv : Fin64 v) (fx : Fin64 x) (fy : Fin64 y) (vx : val x = 0) (vy : val y = 0) :
  Fin64 (v - v + x + y) ∧ val (v - v + x + y) = 0 := by
  have R0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
  obtain ⟨p1, p2, -⟩ := op_sub fv fv (by rw [sub_self, abs_zero]; positivity)
  rw [sub_self, R0] at p2
  obtain ⟨q1, q2, -⟩ := op_add p1 fx (by rw [p2, vx, add_zero, abs_zero]; positivity)
  rw [p2, vx, add_zero, R0] at q2
  obtain ⟨r1, r2, -⟩ := op_add q1 fy (by rw [q2, vy, add_zero, abs_zero]; positivity)
  rw [q2, vy, add_zero, R0] at r2
  exact ⟨r1, r2⟩

/-- What `redF_spec` says of a pair, `V` the fraction. -/
private def Rem (p : Binary64 × Binary64) (V : ℝ) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1| ≤ 1 / 80 ∧ |val p.2| ≤ 1 / 2 ^ 51 * |val p.1| + 1 / 2 ^ 76 ∧
    |val p.1 + val p.2 - V * (Real.pi / 128)| ≤ 1 / 2 ^ 75 * |V| + 1 / 2 ^ 127

/-! The pairs of `nfPHF`, `d1PHF` and `redF` as functions of the fraction `v`, `l` what the lower chunks give: a `generalize` in the
statements about the chunks takes seconds. -/

private def noV (v l : Binary64) : Binary64 × Binary64 :=
  let a := hi v 26 * (ExecFloat.Binary.ofNatBits wQ1 : Binary64)
  let c := (v - hi v 26) * (ExecFloat.Binary.ofNatBits wQ1 : Binary64) + v * (ExecFloat.Binary.ofNatBits wQ2 : Binary64)
  (a + c, ((a - (a + c)) + c) + l * (ExecFloat.Binary.ofNatBits wQ1 : Binary64))

private def noR (v : Binary64) : Binary64 × Binary64 :=
  let a := hi v 26 * (ExecFloat.Binary.ofNatBits wQ1 : Binary64)
  let c := (v - hi v 26) * (ExecFloat.Binary.ofNatBits wQ1 : Binary64) + v * (ExecFloat.Binary.ofNatBits wQ2 : Binary64)
  (a + c, (a - (a + c)) + c)

private def fmV (v l : Binary64) : Binary64 × Binary64 :=
  (v * (ExecFloat.Binary.ofNatBits wPCH : Binary64), ExecFloat.Binary.fma v (ExecFloat.Binary.ofNatBits wPCH) (-(v * (ExecFloat.Binary.ofNatBits wPCH : Binary64))) +
    ExecFloat.Binary.fma v (ExecFloat.Binary.ofNatBits wP2) (l * (ExecFloat.Binary.ofNatBits wPCH : Binary64)))

private def fmR (v : Binary64) : Binary64 × Binary64 :=
  (v * (ExecFloat.Binary.ofNatBits wPCH : Binary64), ExecFloat.Binary.fma v (ExecFloat.Binary.ofNatBits wPCH) (-(v * (ExecFloat.Binary.ofNatBits wPCH : Binary64))) +
    v * (ExecFloat.Binary.ofNatBits wP2 : Binary64))

private theorem no_low {v l : Binary64} {V : ℝ} (fl : Fin64 l) (l0 : val l = 0) (t : Rem (noV v l) V) : Rem (noR v) V := by
  have fQ := (of_decodes (w := wQ1) (q := qQ1) (by decide +kernel)).1
  obtain ⟨p1, p2⟩ := mulz fl fQ l0
  obtain ⟨t1, t2, t3, t4, t6⟩ := t
  obtain ⟨u1, u2⟩ := addz t2 p2
  have e : val (noV v l).2 = val (noR v).2 := u2
  rw [e] at t4 t6
  exact ⟨t1, u1, t3, t4, t6⟩

private theorem fm_low {v l : Binary64} {V : ℝ} (a1 : Fin64 v) (hV : |val v| ≤ 1) (fl : Fin64 l) (l0 : val l = 0) (t : Rem (fmV v l) V) :
    Rem (fmR v) V := by
  obtain ⟨⟨fP, vP⟩, -⟩ := d1PHF_consts
  obtain ⟨-, ⟨fL, vL⟩, -⟩ := d1CW_consts
  obtain ⟨-, p2⟩ := mulz fl fP l0
  have B : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  obtain ⟨t1, t2, t3, t4, t6⟩ := t
  have bL : |val v * val (ExecFloat.Binary.ofNatBits wP2 : Binary64)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hV (show _ ≤ (1 : ℝ) by rw [vL]; norm_num [qP2, abs_le]) (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨f3, f4⟩ := fin_sum t2
  have e3 : Fin64 (v * (ExecFloat.Binary.ofNatBits wP2 : Binary64)) := (op_mul a1 fL (bL.trans B)).1
  have e4 : val (ExecFloat.Binary.fma v (ExecFloat.Binary.ofNatBits wP2) (l * (ExecFloat.Binary.ofNatBits wPCH : Binary64))) = val (v * (ExecFloat.Binary.ofNatBits wP2 : Binary64)) := by
    rw [fma_val f4, p2, add_zero, mul_val e3]
  have e5 := add_val t2
  rw [e4] at e5
  have e6 : Fin64 (fmR v).2 := by
    have p1 : |val (ExecFloat.Binary.ofNatBits wPCH : Binary64)| ≤ 1 := by rw [vP]; norm_num [qP1, abs_le]
    have p2 : |val v * val (ExecFloat.Binary.ofNatBits wPCH : Binary64)| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul hV p1 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have p3 := abs_sub (val v * val (ExecFloat.Binary.ofNatBits wPCH : Binary64)) (val (v * (ExecFloat.Binary.ofNatBits wPCH : Binary64)))
    have B2 : (8 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 3 ≤ 1000))
    have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact B
    have t3 : |val (v * (ExecFloat.Binary.ofNatBits wPCH : Binary64))| ≤ 1 / 80 := t3
    have t1 : Fin64 (v * (ExecFloat.Binary.ofNatBits wPCH : Binary64)) := t1
    have p4 := (op_fma a1 fP (neg_fin t1) (by rw [val_neg t1, ← sub_eq_add_neg]; exact p3.trans (by linarith only [p2, t3, B2]))).2
    rw [val_neg t1, ← sub_eq_add_neg] at p4
    have p5 := abs_le_of_sub p4
    have p6 := abs_le_of_sub (op_mul a1 fL (bL.trans B)).2.2
    exact (op_add f3 e3 ((abs_add_le _ _).trans (by linarith only [p2, p3, t3, p5, p6, bL, z, B2]))).1
  have e : val (fmV v l).2 = val (fmR v).2 := e5.trans (add_val e6).symm
  rw [e] at t4 t6
  exact ⟨t1, e6, t3, t4, t6⟩

/-- `nfPHF` and `d1PHF` where the chunk `x` leaves `v` as it is. -/
private theorem no_eq {v x y : Binary64} (h : v + x = v) : noV (v + x) (((v - (v + x)) + x) + y) = noV v (v - v + x + y) := by rw [h]
private theorem fm_eq {v x y : Binary64} (h : v + x = v) : fmV (v + x) (((v - (v + x)) + x) + y) = fmV v (v - v + x + y) := by rw [h]
private theorem fm_eq' {f2 x y : Binary64} (h : ExecFloat.Binary.fma f2 (ExecFloat.Binary.ofNatBits wT53) (ExecFloat.Binary.ofNatBits wNH) =
      f2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH) (f1 f0 : Binary64) (hx : f1 * (ExecFloat.Binary.ofNatBits wT105 : Binary64) = x) (hy : f0 * (ExecFloat.Binary.ofNatBits wT157 : Binary64) = y) :
    d1PHF f2 f1 f0 = fmV (f2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH + x)
      (((f2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH - (f2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH + x)) + x) + y) := by
  subst hx hy; rw [← h]; rfl

private theorem chunk0 (V : ℝ) : V + ((0 : ℕ) : ℝ) / 2 ^ 105 + ((0 : ℕ) : ℝ) / 2 ^ 157 = V := by simp

private theorem redF_no {n2 : BitVec 64} (h : n2.toNat < 2 ^ 53) (hn : ¬ n2 = 0x10000000000000#64) : Rem (redF false n2) ((n2.toNat : ℝ) / 2 ^ 53 - 1 / 2) := by
  obtain ⟨f2, v2⟩ := cvt_nat h
  obtain ⟨-, -, ⟨fT1, -⟩, ⟨fT0, -⟩, -⟩ := d1PHF_consts
  obtain ⟨fz, vz, z1, w1⟩ := cvz fT1
  obtain ⟨-, -, z0, w0⟩ := cvz fT0
  obtain ⟨a1, -, -, -, es⟩ := frac h hn
  obtain ⟨l1, l2⟩ := lo0 a1 z1 z0 w1 w0
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := nfPHF_spec f2 fz fz v2 (vz.trans Nat.cast_zero.symm) (vz.trans Nat.cast_zero.symm) h
    (by norm_num : 0 < 2 ^ 52) (by norm_num : 0 < 2 ^ 52)
  rw [chunk0] at t6
  have t : Rem (nfPHF (cvt64F n2) (cvt64F 0#64) (cvt64F 0#64)) ((n2.toNat : ℝ) / 2 ^ 53 - 1 / 2) := ⟨t1, t2, t3, t4, t6⟩
  exact no_low l1 l2 (no_eq es ▸ t)

private theorem redF_fma {n2 : BitVec 64} (h : n2.toNat < 2 ^ 53) (hn : ¬ n2 = 0x10000000000000#64) : Rem (redF true n2) ((n2.toNat : ℝ) / 2 ^ 53 - 1 / 2) := by
  obtain ⟨f2, v2⟩ := cvt_nat h
  obtain ⟨-, -, ⟨fT1, -⟩, ⟨fT0, -⟩, -⟩ := d1PHF_consts
  obtain ⟨fz, vz, z1, w1⟩ := cvz fT1
  obtain ⟨-, -, z0, w0⟩ := cvz fT0
  obtain ⟨a1, a2, hV, ef, es⟩ := frac h hn
  obtain ⟨l1, l2⟩ := lo0 a1 z1 z0 w1 w0
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := d1PHF_spec f2 fz fz v2 (vz.trans Nat.cast_zero.symm) (vz.trans Nat.cast_zero.symm) h
    (by norm_num : 0 < 2 ^ 52) (by norm_num : 0 < 2 ^ 52)
  rw [chunk0] at t6
  have t : Rem (d1PHF (cvt64F n2) (cvt64F 0#64) (cvt64F 0#64)) ((n2.toNat : ℝ) / 2 ^ 53 - 1 / 2) := ⟨t1, t2, t3, t4.trans (by linarith only []), t6.trans (by
    have := abs_nonneg ((n2.toNat : ℝ) / 2 ^ 53 - 1 / 2)
    linarith only [this])⟩
  rw [fm_eq' ef _ _ rfl rfl, fm_eq es] at t
  exact fm_low a1 (by rw [a2]; exact hV) l1 l2 t

/-- **The remainder.** -/
theorem redF_spec (b : Bool) {n2 : BitVec 64} (h : n2.toNat < 2 ^ 53) :
    Fin64 (redF b n2).1 ∧ Fin64 (redF b n2).2 ∧ |val (redF b n2).1| ≤ 1 / 80 ∧
      |val (redF b n2).2| ≤ 1 / 2 ^ 51 * |val (redF b n2).1| + 1 / 2 ^ 76 ∧
      |val (redF b n2).1 + val (redF b n2).2 - ((n2.toNat : ℝ) / 2 ^ 53 - 1 / 2) * (Real.pi / 128)| ≤
        1 / 2 ^ 75 * |(n2.toNat : ℝ) / 2 ^ 53 - 1 / 2| + 1 / 2 ^ 127 := by
  by_cases hn : n2 = 0x10000000000000#64
  · subst hn
    have e : redF b 0x10000000000000#64 = (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0) := by cases b <;> decide +kernel
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [e, v]
    refine ⟨f, f, ?_, ?_, ?_⟩ <;> norm_num
  cases b
  · exact redF_no h hn
  · exact redF_fma h hn

/-- **The low chunks are zero** from `x = 8` on. -/
theorem piC_low {A ax : BitVec 64} (hA : A.toNat % 2 ^ 56 = 0) (h : 1015 ≤ ax.toNat / 2 ^ 52) (h' : ax.toNat / 2 ^ 52 ≤ 2046) :
    (piC A ax).2.2.1 = 0#64 ∧ (piC A ax).2.2.2 = 0#64 := by
  have hs : ((ax >>> 52) - 1012#64).toNat = ax.toNat / 2 ^ 52 - 1012 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := ax.isLt
    rw [show (1012#64).toNat = 1012 from rfl]; omega
  have hG : ∀ G : BitVec 64, G.toNat % 8 = 0 → G &&& 7#64 = 0#64 := fun G h => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact h
  refine ⟨?_, rfl⟩
  show (((_ + 0x80000000000000#64) &&& 7#64) <<< 49) + (0#64 >>> 15) = 0#64
  rw [hG]
  · rfl
  rw [BitVec.toNat_add, BitVec.toNat_add]
  have key : ((if BitVec.ult ((ax >>> 52) - 1012#64) 64#64 then ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<<
      (((ax >>> 52) - 1012#64).toNat % 64) else 0#64) : BitVec 64).toNat % 8 = 0 := by
    split_ifs with hc
    · have hc' : ((ax >>> 52) - 1012#64).toNat < 64 := by simpa [BitVec.ult] using hc
      rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hc', Nat.shiftLeft_eq]
      obtain ⟨d, hd⟩ : ∃ d, ((ax >>> 52) - 1012#64).toNat = d + 3 := ⟨_, (Nat.sub_add_cancel (by omega : 3 ≤ _)).symm⟩
      rw [hd, pow_add, ← mul_assoc]
      generalize ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64).toNat * 2 ^ d = t
      omega
    · rfl
  rw [show (0x80000000000000#64 : BitVec 64).toNat = 2 ^ 55 from rfl]
  omega

end Mathri.Special.Jincpi.F64
