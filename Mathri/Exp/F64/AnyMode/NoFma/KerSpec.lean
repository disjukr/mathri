/-
The kernel of the binary64 `exp` in any rounding mode without FMA (`Mathri.Exp.acKerNf`): for a finite
`x` with `|x| < 708`, `sb` encodes the exponent `ie` in `[-1022, 1021]`, `1 ≤ th ≤ 2`, `|fl| ≤ th/2^12`
and `th + fl` within `13·th/2^65` of `e^x/2^ie = 2^(x/log 2 - ie)` (`acKerNf_spec`), as the kernel with
FMA (`Mathri.Exp.acKer_spec`).
-/
module

public import Mathri.Exp.F64.AnyMode.NoFma.KerFn
public import Mathri.F64.Mode
import Mathri.Exp.F64.AnyMode.NoFma.KerErr
import Mathri.Exp.F64.AnyMode.NoFma.KerRed
import Mathri.Exp.F64.AnyMode.NoFma.KerTab
import Mathri.Exp.F64.CR.AnyErr
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **The kernel without FMA in any mode.** -/
theorem acKerNf_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 708) :
    ∃ ie : ℤ, -1022 ≤ ie ∧ ie ≤ 1021 ∧
      ((acKerNf m x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (acKerNf m x).1 ∧ Fin64 (acKerNf m x).2.1 ∧
      1 ≤ val (acKerNf m x).1 ∧ val (acKerNf m x).1 ≤ 2 ∧
      |val (acKerNf m x).2.1| ≤ val (acKerNf m x).1 / 2 ^ 12 ∧
      |val (acKerNf m x).1 + val (acKerNf m x).2.1 - (2 : ℝ) ^ (val x / Real.log 2 - ie)| ≤
        13 * val (acKerNf m x).1 / 2 ^ 65 := by
  have hR := F64.Inst.inst.red
  obtain ⟨_, _, _, _, hB0⟩ := F64.Inst.inst.base
  have hB : E64Inst F64.Inst.En.E.W _ _ _ _ := hB0
  obtain ⟨k, hk1, hk2, hmod, hzf, hzz, hzt⟩ := acnRed_spec m hx hxa
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (acnS m x)) k hk1 hk2 hmod
  obtain ⟨hl0, hl1, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨hl0', hl1', -⟩ := e64Tab_spec (by norm_num) hB.tab1
  have t0 : tabF F64.Inst.En.E.W.T0h (acnSB m x >>> 6) = tabW F64.Inst.En.E.W.T0h i0 := by
    unfold tabF acnSB; rw [hl0, hx0]
  have t0' : tabF F64.Inst.En.E.W.T0l (acnSB m x >>> 6) = tabW F64.Inst.En.E.W.T0l i0 := by
    unfold tabF acnSB; rw [hl1, hx0]
  have t1 : tabF F64.Inst.En.E.W.T1h (acnSB m x) = tabW F64.Inst.En.E.W.T1h i1 := by
    unfold tabF acnSB; rw [hl0', hx1]
  have t1' : tabF F64.Inst.En.E.W.T1l (acnSB m x) = tabW F64.Inst.En.E.W.T1l i1 := by
    unfold tabF acnSB; rw [hl1', hx1]
  set tt := acnTT m (tabW F64.Inst.En.E.W.T0h i0) (tabW F64.Inst.En.E.W.T0l i0)
    (tabW F64.Inst.En.E.W.T1h i1) (tabW F64.Inst.En.E.W.T1l i1) with httd
  set z := acnZ m x with hzd
  have hK : acKerNf m x = (tt.1, acnFl m tt.1 tt.2 z (acnQ m z), acnSB m x) := by
    simp only [acKerNf]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := acnTab_prod hB m (by decide +kernel) hi0 hi1
  rw [← httd] at fth ftl h1 h2 htl hH
  set th := tt.1
  set tl := tt.2
  set zt := val x - k * Real.log 2 / 4096 with hztd
  have hz : |val z| ≤ 1 / 5899 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  -- the polynomial
  have hdec := F64.Inst.inst.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d2, d3⟩, d4⟩ := hdec
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  push_cast at v2
  have hc3 := F64.Inst.inst.c3
  have hc4 := F64.Inst.inst.c4
  set C2 := d64 F64.Inst.En.E.wC2 with hC2
  set C3 := d64 F64.Inst.En.E.wC3 with hC3
  set C4 := d64 F64.Inst.En.E.wC4 with hC4
  replace f2 : Fin64 C2 := f2
  replace f3 : Fin64 C3 := f3
  replace f4 : Fin64 C4 := f4
  replace v2 : val C2 = 1 / 2 := v2
  have r3 : |val C3 - 1 / 6| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this
    rw [show val C3 = _ from v3]; push_cast; exact this
  have r4 : |val C4 - 1 / 24| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this
    rw [show val C4 = _ from v4]; push_cast; exact this
  have b2 : |val C2| ≤ 1 := by rw [v2]; norm_num
  have b3 : |val C3| ≤ 1 := by
    have := abs_le_of_sub r3; norm_num at this ⊢; linarith only [this]
  have b4 : |val C4| ≤ 1 := by
    have := abs_le_of_sub r4; norm_num at this ⊢; linarith only [this]
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  obtain ⟨g1, e1, a1⟩ := rm_mul m hzf f4 hz1 b4 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_add m f3 g1 b3 a1 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_mul m hzf g2 hz1 a2 (by norm_num)
  obtain ⟨g4, e4, a4⟩ := rm_add m f2 g3 b2 a3 (by norm_num)
  obtain ⟨g5, e5, -⟩ := rm_mul m hzf g4 hz1 a4 (by norm_num)
  have hq : acnQ m z = ExecFloat.Binary.mul z (ExecFloat.Binary.add C2 (ExecFloat.Binary.mul z
      (ExecFloat.Binary.add C3 (ExecFloat.Binary.mul z C4 m) m) m) m) m := rfl
  rw [← hq] at g5 e5
  have W4 := weakM e4
  rw [v2] at W4
  obtain ⟨hqq, hqa⟩ := acnQ_real hz r3 r4 (weakM e1) (weakM e2) (weakM e3) W4 (weakM e5)
  have hE := acApprox hz hzz r3 r4
  -- the last operations
  have htha : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [h1])]; exact h2
  have hqb : |val (acnQ m z)| ≤ 1 := by
    have := abs_le_of_sub hqq; linarith only [this, hqa]
  have htla : |val tl| ≤ 1 := by linarith only [htl, h2]
  obtain ⟨gtz, etz, atz⟩ := rm_mul m fth hzf htha hz1 (by norm_num)
  obtain ⟨gw, ew, aw⟩ := rm_mul m gtz g5 atz hqb (by norm_num)
  obtain ⟨gv, ev, av⟩ := rm_add m gtz gw atz aw (by norm_num)
  obtain ⟨gfl, efl, -⟩ := rm_add m gv ftl av htla (by norm_num)
  have hfl : acnFl m th tl z (acnQ m z) = ExecFloat.Binary.add (ExecFloat.Binary.add
      (ExecFloat.Binary.mul th z m) (ExecFloat.Binary.mul (ExecFloat.Binary.mul th z m) (acnQ m z) m) m)
      tl m := rfl
  rw [← hfl] at gfl efl
  obtain ⟨hm1, hm2⟩ := acnMain_real h1 htl hH hz hqq hqa hE (weakM etz) (weakM ew) (weakM ev) (weakM efl)
  -- `x/log 2 - ie = i0/64 + i1/4096 + zt/log 2`
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x / Real.log 2 - ie = (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt / Real.log 2 := by
    rw [hztd, hkr]; field_simp; ring
  have h2X : (2 : ℝ) ^ (val x / Real.log 2 - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (1 + (Real.exp zt - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.exp_eq_two_rpow zt]
    ring
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  have hzt' : |zt / Real.log 2| ≤ 1 / 4000 := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have := Real.log_two_gt_d9
    linarith only [hzt, this]
  obtain ⟨hz3, hz4⟩ := abs_le.1 hzt'
  have hXe : val x / Real.log 2 = ie + (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt / Real.log 2 := by
    linarith only [hX]
  have hXa : |val x / Real.log 2| ≤ 10215 / 10 := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have := Real.log_two_gt_d9
    linarith only [hxa, this]
  obtain ⟨hXa1, hXa2⟩ := abs_le.1 hXa
  refine ⟨ie, ?_, ?_, hsc, fth, gfl, h1, h2, hm2, ?_⟩
  · have : (-1023 : ℝ) < ie := by linarith only [hXe, hXa1, hi0r, hi1r, hz4]
    have : (-1023 : ℤ) < ie := by exact_mod_cast this
    omega
  · have : (ie : ℝ) < 1022 := by linarith only [hXe, hXa2, hi0p, hi1p, hz3]
    have : ie < (1022 : ℤ) := by exact_mod_cast this
    omega
  · rw [h2X]; exact hm1

end Mathri.Exp
