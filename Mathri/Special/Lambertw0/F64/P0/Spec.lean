/-
**The binary64 `lambertw0`** (`w0Fn_spec`): within an ulp of `W₀ x`.
-/
module

public import Mathri.Special.Lambertw0.Spec64
public import Mathri.Special.Lambertw0.F64.Parts
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Abs
import Mathri.F64.Class
import Mathri.Asinh.F64.Kernel

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.F64 Mathri.IR Mathri.Log2 Mathri.Erf Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the checks of the tables give. -/
structure TabsOK (D : Tabs) : Prop where
  rows : ∀ j < 105, ∃ C, T0OK D.T j C = true
  ser : ∃ G E Er, serOK D.qs G E Er = true
  log : ∃ c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ, L64Inst D.W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9

/-! ## The ranges -/

theorem w4_spec : Fin64 (d64 w4) ∧ val (d64 w4) = 4 := by
  have := of_decodes (w := w4) (q := 4) (by decide +kernel)
  exact_mod_cast this

theorem w1024_spec : Fin64 (d64 w1024) ∧ val (d64 w1024) = ((1024 : ℤ) : ℝ) := by
  have := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at this ⊢; exact this

private theorem q0 : topQ 0x1ff9 = 9 / 8 := by decide +kernel
private theorem q1 : topQ (0x1ff9 + 75) = 768 := by decide +kernel
private theorem q2 : topQ 0x1fd8 = 1 / 16 := by decide +kernel
private theorem q3 : topQ (0x1fd8 + 16) = 1 / 4 := by decide +kernel

/-- `1/16 ≤ x`. -/
theorem big_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 16 ≤ val x) :
    let q := lnA b D.W x (d64 w1024)
    Fin64 (lnRow b D.T (topR (bits64 (q.1 + d64 w4)) 0x1ff9#32) q.1 q.2) ∧
      |val (lnRow b D.T (topR (bits64 (q.1 + d64 w4)) 0x1ff9#32) q.1 q.2) - lambertW0 (val x)| ≤ ulp (lambertW0 (val x)) := by
  obtain ⟨c1h, c1l, c2h, c2l, c3, c4, c5, c6, c7, c8, c9, hI⟩ := hD.log
  have hlo : 2 ^ (-1022 : ℤ) ≤ val x := le_trans (by norm_num) h0
  have hy := Mathri.Asinh.abs_logb2_normal fx hlo
  have ey : Real.logb 2 (val x) + 1024 - ((1024 : ℤ) : ℝ) = Real.logb 2 (val x) := by push_cast; ring
  obtain ⟨g1, g2, e1, e2⟩ := lnA_spec b hI fx hlo w1024_spec.1 w1024_spec.2 (.inl rfl) (by rw [ey]; exact hy)
  rw [ey, ← Mathri.Real.log_eq_logb2] at e1 e2
  intro q
  have x0 : 0 < val x := by linarith only [h0]
  have L0 : -(2773 / 1000) ≤ Real.log (val x) := by
    have := Real.log_le_log (by norm_num) h0
    rw [show (1 : ℝ) / 16 = (2 ^ 4)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at this
    have l2 := Real.log_two_lt_d9
    push_cast at this; linarith only [this, l2]
  have L1 : Real.log (val x) ≤ 745 := by
    rw [Mathri.Real.log_eq_logb2]
    have a := (abs_le.1 hy).2
    have l2 := Real.log_two_lt_d9
    have l3 := Real.log_two_gt_d9
    nlinarith only [a, l2, l3]
  have hL : |Real.log (val x)| ≤ 745 := abs_le.2 ⟨by linarith only [L0], L1⟩
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have la : |Real.log (val x)| / 2 ^ 61 ≤ 745 / 2 ^ 61 := by linarith only [hL]
  have m1 : |val q.1 - Real.log (val x)| ≤ |Real.log (val x)| / 2 ^ 11 + 745 / 2 ^ 61 := by
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, la]
  have m2 := abs_le.1 m1
  obtain ⟨fw, vw⟩ := w4_spec
  have m3 : |val q.1 + 4| ≤ 750 := by rw [abs_le]; constructor <;> linarith only [m2.1, m2.2, hL, L0, L1]
  obtain ⟨g3, v3⟩ := add_ok g1 fw (by rw [vw]; exact m3.trans (by norm_num))
  have e3 := rn_err (val q.1 + val (d64 w4))
  rw [← v3, vw] at e3
  have e3' := abs_le.1 e3
  have lo : 9 / 8 ≤ val (q.1 + d64 w4) := by
    have : |Real.log (val x)| / 2 ^ 11 ≤ 1 / 2 := by linarith only [hL]
    rcases le_total 0 (Real.log (val x)) with h | h
    · linarith only [e3'.1, m2.1, this, m3, h]
    · rw [abs_of_nonpos h] at m2; linarith only [e3'.1, m2.1, m3, L0]
  have hi : val (q.1 + d64 w4) < 768 := by linarith only [e3'.2, m2.2, m3, hL, L1]
  obtain ⟨j, hj, hr, b1, b2⟩ := topR_spec g3 (by linarith only [lo]) (sp64_bits _) (k := 0x1ff9) (m := 75) (by norm_num) (by norm_num)
    (by rw [q0]; push_cast; exact lo) (by rw [q1]; push_cast; exact hi)
  have hr0 := hr 0 (by norm_num)
  rw [Nat.zero_add] at hr0
  obtain ⟨C, hC⟩ := hD.rows j (by omega)
  unfold T0OK at hC
  rw [ite_eq_left hj, Bool.and_eq_true] at hC
  have hw := eqn0 x0
  have hW : lambertW0 (val x) ≤ 2 ^ 63 := by
    obtain ⟨w0, e⟩ := hw
    rw [ite_eq_left rfl] at e
    rcases le_total (lambertW0 (val x)) 1 with h | h
    · exact h.trans (by norm_num)
    · have := Real.log_nonneg h; linarith only [this, e, L1]
  have k := lnRow_spec b hC.1 hC.2 g1 g2 (v := val (q.1 + d64 w4) - 4) e1 e2
    (by rw [show val (q.1 + d64 w4) - 4 - val q.1 = val (q.1 + d64 w4) - (val q.1 + 4) by ring]; linarith only [e3, m3])
    (by push_cast; linarith only [b1]) (by rw [show 0x1ffa + j = 0x1ff9 + j + 1 by omega]; push_cast; linarith only [b2])
    (hL.trans (by norm_num)) hw hW
  have hk : C.k = 0 := by
    have := hC.1; simp only [rwOK, Bool.and_eq_true] at this; exact Nat.eq_of_beq_eq_true this.2
  have s : (C.σ : ℝ) * lambertW0 (val x) = lambertW0 (val x) := by unfold RowCert.σ; rw [hk]; norm_num
  rw [s] at k
  rw [show (0x1ff9#32) = BitVec.ofNat 32 (0x1ff9 - 0) from rfl, hr0]
  exact k

/-- `-1/4 < x ≤ -1/16`. -/
theorem mid_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {x : Binary64} (fx : Fin64 x) (h0 : val x ≤ -(1 / 16))
    (h1 : -(1 / 4) < val x) :
    let r := topR (absW x) 0x1f8d#32
    Fin64 (wRow b D.T r (x - f64w (rwAt D.T r 0))) ∧
      |val (wRow b D.T r (x - f64w (rwAt D.T r 0))) - lambertW0 (val x)| ≤ ulp (lambertW0 (val x)) := by
  have x0 : val x < 0 := by linarith only [h0]
  have fa := abs_fin fx
  have va : val (ExecFloat.Binary.abs x) = -val x := by rw [val_abs fx, abs_of_neg x0]
  have hu : (absW x).toNat = ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) := by rw [sp64_absW, toNatBits_abs64]
  obtain ⟨j, hj, hr, b1, b2⟩ := topR_spec fa (by rw [va]; linarith only [x0]) hu (k := 0x1fd8) (m := 16) (by norm_num) (by norm_num)
    (by rw [q2, va]; push_cast; linarith only [h0]) (by rw [q3, va]; push_cast; linarith only [h1])
  rw [va] at b1 b2
  have hr0 := hr 75 (by norm_num)
  obtain ⟨C, hC⟩ := hD.rows (75 + j) (by omega)
  unfold T0OK at hC
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Bool.and_eq_true, Nat.add_sub_cancel_left] at hC
  have he : -(Real.exp 1)⁻¹ ≤ val x := by
    have a := Real.exp_one_lt_d9
    have : (1 : ℝ) / 4 ≤ (Real.exp 1)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith only [a]
    linarith only [this, h1]
  have hw := (eqn23 he x0).1
  have k := xRow_spec b hC.1 hC.2 fx b1 (by rw [show 0x1fd9 + j = 0x1fd8 + j + 1 by omega]; exact b2) (by linarith only [h1]) hw
    ((eqn23 he x0).1.le_one.trans (by norm_num))
  intro r
  rw [neg_neg] at k
  rw [show r = BitVec.ofNat 32 (75 + j) <<< 4 from hr0]
  exact k

/-- The rows of `p`. -/
theorem TabsOK.pRows {D : Tabs} (hD : TabsOK D) : PRows D.T 91 3 14 := by
  refine ⟨?_, fun i h1 h2 => ?_⟩
  · obtain ⟨C, hC⟩ := hD.rows 91 (by norm_num)
    unfold T0OK at hC
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl] at hC
    simp only [Bool.and_eq_true] at hC
    exact ⟨C, hC.1.1.1, Nat.eq_of_beq_eq_true hC.1.1.2, hC.1.2, hC.2⟩
  · obtain ⟨C, hC⟩ := hD.rows (91 + i) (by omega)
    unfold T0OK at hC
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left] at hC
    simp only [Bool.and_eq_true] at hC
    exact ⟨C, hC.1.1, hC.1.2, hC.2⟩

/-- `-1/e ≤ x ≤ -1/4`. -/
theorem edge_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {x : Binary64} (fx : Fin64 x) (h0 : -(Real.exp 1)⁻¹ ≤ val x)
    (h1 : val x ≤ -(1 / 4)) :
    Fin64 (pRow b D.T 91#32 x) ∧ |val (pRow b D.T 91#32 x) - lambertW0 (val x)| ≤ ulp (lambertW0 (val x)) := by
  have x0 : val x < 0 := by linarith only [h1]
  have hw := (eqn23 h0 x0).2
  have k := pRow_spec b hD.pRows (.inl rfl) fx h0 (by linarith only [h1]) (by
    have := Real.exp_one_gt_d9; rw [pR_sq h0]; push_cast; nlinarith only [this, h1]) (by norm_num) hw
    ((eqn23 h0 x0).1.le_one.trans (by norm_num))
  rw [neg_neg] at k
  exact k

/-! ## The words -/

/-- The model by the words. -/
theorem w0F_eq (b : Bool) (D : Tabs) (x : Binary64) :
    w0F b D x =
      if 0x3fb0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 then
        lnRow b D.T (topR (bits64 ((lnA b D.W x (d64 w1024)).1 + d64 w4)) 0x1ff9#32) (lnA b D.W x (d64 w1024)).1
          (lnA b D.W x (d64 w1024)).2
      else if 0x3c30000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000 then seSum b D.qs x
      else if 0xbfb0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbfd0000000000000 then
        wRow b D.T (topR (absW x) 0x1f8d#32) (x - f64w (rwAt D.T (topR (absW x) 0x1f8d#32) 0))
      else if 0xbfd0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbfd78b56362cef38 then
        pRow b D.T 91#32 x
      else slow0 x := by
  unfold w0F
  dsimp only
  refine if_congr ?_ rfl (if_congr ?_ rfl (if_congr ?_ rfl (if_congr ?_ rfl rfl)))
  · rw [subW (by decide), sp64_bits]; exact Iff.rfl
  · rw [subW (by decide), sp64_absW]; exact Iff.rfl
  · rw [subW (by decide), sp64_bits]; exact Iff.rfl
  · rw [subW (by decide), sp64_bits]; exact Iff.rfl

/-- The slow part by the words. -/
private theorem w0F_slow (b : Bool) (D : Tabs) {x : Binary64}
    (h : (0xbfd78b56362cef38 ≤ ExecFloat.Binary.toNatBits x ∨ ExecFloat.Binary.toNatBits x < 2 ^ 63) ∧
      (0x7ff0000000000000 ≤ ExecFloat.Binary.toNatBits x ∨ ExecFloat.Binary.toNatBits x < 0x3c30000000000000)) :
    w0F b D x = slow0 x := by
  have h64 := toNatBits_lt64 x
  rw [w0F_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem slow0_nan {x : Binary64} (h : 0x3c30000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hi : ExecFloat.Binary.toNatBits x ≠ 0x7ff0000000000000) : ExecFloat.Binary.isNaN (slow0 x) = true := by
  unfold slow0
  rw [sp64_absW, ite_eq_right (by rw [show bT.toNat = 0x3c30000000000000 from rfl]; omega), ite_eq_right]
  · exact sp64_isNaN_nan
  · intro hc; have := congrArg BitVec.toNat hc; rw [sp64_bits] at this; exact hi this

/-- **The binary64 `lambertw0`.** -/
theorem w0Fn_spec (b : Bool) {D : Tabs} (hD : TabsOK D) (name : String) : Lambertw0Spec64 (w0Fn b D name).run 0 := by
  rw [show (w0Fn b D name).run = w0F b D from funext (w0Fn_run b D name)]
  refine ⟨fun x fx h0 => ?_, fun x fx h0 => ?_, ?_, fun x fx h0 => ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]
    have fl := sp64_fin_lt fx
    have h64 := toNatBits_lt64 x
    have s := val_word_sign x fx
    have ge := fun c (hc : 2 ^ 52 ≤ c) => word_ge fx (c := c) hc
    have lt := fun c (hc : 2 ^ 52 ≤ c) => (word_cmp fx (c := c) hc).1
    have E := below_e.1
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have p := s.1 hs
      rw [Nat.mod_eq_of_lt hs, abs_of_nonneg p] at ge lt
      rw [Nat.mod_eq_of_lt hs] at fl
      by_cases a1 : ExecFloat.Binary.toNatBits x < 0x3fb0000000000000
      · by_cases a2 : ExecFloat.Binary.toNatBits x < 0x3c30000000000000
        · rw [w0F_slow b D (by omega)]
          have := lt _ (by norm_num) a2
          rw [wa60] at this
          exact tiny_spec fx (by rw [abs_of_nonneg p]; exact this) (by rw [Nat.mod_eq_of_lt hs]; exact a2)
        · rw [w0F_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
          have l := lt _ (by norm_num) a1
          have g := ge _ (by norm_num) a2
          rw [wa60] at g; rw [wa16] at l
          obtain ⟨G, F, Er, hS⟩ := hD.ser
          exact ser_spec b hS fx (by rw [abs_of_nonneg p]; exact g) (by rw [abs_of_nonneg p]; exact l.le)
      · rw [w0F_eq, ite_eq_left (by omega)]
        have g := ge _ (by norm_num) a1
        rw [wa16] at g
        exact big_spec b hD fx g
    · have n := s.2.1 (not_lt.1 hs)
      have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x - 2 ^ 63 := by omega
      rw [abs_of_nonpos n] at ge lt
      have hE : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd78b56362cef38 := by
        by_contra hc
        have := ge _ (by norm_num) hc
        linarith only [this, h0, E]
      by_cases a1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000
      · have l := lt _ (by norm_num) a1
        rw [wa16] at l
        by_cases a2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000
        · rw [w0F_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have := lt _ (by norm_num) a2
          rw [wa60] at this
          exact tiny_spec fx (by rw [abs_of_nonpos n]; exact this) a2
        · rw [w0F_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
          have g := ge _ (by norm_num) a2
          rw [wa60] at g
          obtain ⟨G, F, Er, hS⟩ := hD.ser
          exact ser_spec b hS fx (by rw [abs_of_nonpos n]; exact g) (by rw [abs_of_nonpos n]; exact l.le)
      · have g := ge _ (by norm_num) a1
        rw [wa16] at g
        by_cases a2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd0000000000000
        · rw [w0F_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have l := lt _ (by norm_num) a2
          rw [wa4] at l
          exact mid_spec b hD fx (by linarith only [g]) (by linarith only [l])
        · rw [w0F_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have g := ge _ (by norm_num) a2
          rw [wa4] at g
          exact edge_spec b hD fx h0 (by linarith only [g])
  · have z : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hc; exact (val_word_sign x fx).2.2.1 hc h0
    have h64 := toNatBits_lt64 x
    rw [w0F_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold slow0
    rw [sp64_absW, z, ite_eq_left (by decide)]
  · have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val
    rw [w0F_slow b D (by rw [e]; norm_num)]
    unfold slow0
    rw [sp64_absW, e, ite_eq_right (by decide), ite_eq_left (by decide)]
  · -- below `-1/e`
    have x0 : val x < 0 := by have := inv_pos.2 (Real.exp_pos 1); linarith only [this, h0]
    have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := fun hc => by
      have := (val_word_sign x fx).1 hc; linarith only [this, x0]
    have h64 := toNatBits_lt64 x
    have hE : 0x3fd78b56362cef38 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := out_e fx x0 h0
    rw [w0F_slow b D (by omega)]
    exact slow0_nan (by omega) (by omega)
  · have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := sp64_ninf_val
    rw [w0F_slow b D (by rw [e]; norm_num)]
    exact slow0_nan (by rw [e]; norm_num) (by rw [e]; norm_num)
  · have k := sp64_nan_word hx
    rw [w0F_slow b D (by omega)]
    exact slow0_nan (by omega) (by omega)

end Mathri.Special.Lambertw0.F64
