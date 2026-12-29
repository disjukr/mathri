/-
**The binary64 `lambertwm1`** (`wm1Fn_spec`): within an ulp of `W₋₁ x`. It shares its parts with `lambertw0`
(`Mathri.Special.Lambertw0.F64.Fn`).
-/
module

public import Mathri.Special.Lambertwm1.Spec64
public import Mathri.Special.Lambertw0.F64.Parts
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.EndsX
import Mathri.F64.Abs
import Mathri.F64.Class
import Mathri.Asinh.F64.Kernel

@[expose] public section

namespace Mathri.Special.Lambertwm1.F64

open Mathri.F64 Mathri.IR Mathri.Log2 Mathri.Erf Mathri.Atan Mathri.Special.Lambertw0 Mathri.Special.Lambertw0.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the checks of the tables give. -/
structure TabsOK (D : Tabs) : Prop where
  rows : ∀ j < 88, ∃ C, T1OK D.T j C = true
  log : ∃ c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ, L64Inst D.W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9

/-! ## The scaling of subnormal inputs -/

private theorem f64w_abs (x : Binary64) : f64w (absW x).toNat = ExecFloat.Binary.abs x := by
  rw [sp64_absW]; exact (abs_eq_word x).symm

theorem nrm_spec {x : Binary64} (fx : Fin64 x) (x0 : val x < 0) :
    Fin64 (nrm x).1 ∧ 2 ^ (-1022 : ℤ) ≤ val (nrm x).1 ∧ Fin64 (nrm x).2 ∧ ∃ n : ℤ, val (nrm x).2 = n ∧ (n = 1024 ∨ n = 1076) ∧
      Real.logb 2 (val (nrm x).1) + 1024 - n = Real.logb 2 (-val x) := by
  have fa := abs_fin fx
  have va : val (ExecFloat.Binary.abs x) = -val x := by rw [val_abs fx, abs_of_neg x0]
  have p : 0 < -val x := by linarith only [x0]
  have hw' : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
  unfold nrm
  rw [f64w_abs]
  by_cases h : (absW x).toNat < (0x0010000000000000#64).toNat
  · rw [ite_eq_left h]
    dsimp only
    rw [sp64_absW] at h
    have hlt := (word_cmp fx (c := 2 ^ 52) le_rfl).1 h
    rw [hw', abs_of_neg x0] at hlt
    obtain ⟨f52, v52⟩ := of_decodes (w := w252) (q := 2 ^ 52) (by decide +kernel)
    obtain ⟨fA, vA⟩ := of_decodes (w := w1076) (q := 1076) (by decide +kernel)
    push_cast at v52 vA
    have hge := abs_ge_of_grid (onGrid_val fx) x0.ne
    rw [abs_of_neg x0] at hge
    obtain ⟨f, v⟩ := mul_ok fa f52 (by
      rw [va, v52, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_right hlt.le (by norm_num)).trans (by norm_num))
    have g : OnGrid (val (ExecFloat.Binary.abs x) * val (d64 w252)) := by
      rw [v52]
      obtain ⟨M, e, hX, hm1, he⟩ := onGrid_val fa
      refine ⟨M, e + 52, ?_, hm1, by omega⟩
      rw [hX, zpow_add₀ (by norm_num), mul_assoc]; norm_num
    rw [roundAt_of_onGrid g, va, v52] at v
    refine ⟨f, ?_, fA, 1076, by rw [vA]; norm_num, .inr rfl, ?_⟩
    · rw [v]
      calc (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-1074 : ℤ) * 2 ^ 52 := by norm_num
        _ ≤ -val x * 2 ^ 52 := mul_le_mul_of_nonneg_right hge (by norm_num)
    · rw [v, Real.logb_mul p.ne' (by norm_num), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast; ring
  · rw [ite_eq_right h]
    dsimp only
    rw [sp64_absW] at h
    have hge := word_ge fx (c := 2 ^ 52) le_rfl h
    rw [hw', abs_of_neg x0] at hge
    obtain ⟨fA, vA⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
    push_cast at vA
    refine ⟨fa, by rw [va]; exact hge, fA, 1024, by rw [vA]; norm_num, .inl rfl, ?_⟩
    rw [va]; push_cast; ring

/-! ## The ranges -/

private theorem q0 : topQ 0x1ffd = 13 / 8 := by decide +kernel
private theorem q1 : topQ (0x1ffd + 71) = 768 := by decide +kernel

theorem waH : wordAbs 0x3fc78b56362cef38 = 828390857088487 / 4503599627370496 := by unfold wordAbs; norm_num

/-- `-1/(2e) < x < 0`. -/
theorem small_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {x : Binary64} (fx : Fin64 x) (x0 : val x < 0)
    (h1 : -val x < wordAbs 0x3fc78b56362cef38) :
    let q := lnA b D.W (nrm x).1 (nrm x).2
    Fin64 (lnRow b D.T (topR (bits64 (-q.1)) 0x1ffd#32) (-q.1) (-q.2)) ∧
      |val (lnRow b D.T (topR (bits64 (-q.1)) 0x1ffd#32) (-q.1) (-q.2)) - lambertWm1 (val x)| ≤ ulp (lambertWm1 (val x)) := by
  obtain ⟨c1h, c1l, c2h, c2l, c3, c4, c5, c6, c7, c8, c9, hI⟩ := hD.log
  obtain ⟨fX, lX, fA, n, vA, hn, ey⟩ := nrm_spec fx x0
  have p : 0 < -val x := by linarith only [x0]
  have l2 := Real.log_two_lt_d9
  have l3 := Real.log_two_gt_d9
  rw [waH] at h1
  have en := abs_le.1 e_near
  have hE : Real.exp 1 < 27182818286 / 10000000000 := lt_of_lt_of_eq Real.exp_one_lt_d9 (by norm_num)
  -- the range of the logarithm
  have hy : |Real.logb 2 (-val x)| ≤ 1074 := by
    have va : val (ExecFloat.Binary.abs x) = -val x := by rw [val_abs fx, abs_of_neg x0]
    have := abs_logb2_le64 (abs_fin fx) (by rw [va]; exact p)
    rwa [va] at this
  obtain ⟨g1, g2, e1, e2⟩ := lnA_spec b hI fX lX fA vA hn (by rw [ey]; exact hy)
  rw [ey, ← Mathri.Real.log_eq_logb2] at e1 e2
  intro q
  set L := Real.log (-val x) with hLd
  have L0 : -745 ≤ L := by
    rw [hLd, Mathri.Real.log_eq_logb2]
    have a := (abs_le.1 hy).1
    nlinarith only [a, l2, l3]
  have L1 : L ≤ -(169 / 100) := by
    have k := Real.log_le_sub_one_of_pos (show 0 < 2 * (Real.exp 1 * -val x) by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (Real.exp_pos 1).ne' p.ne', Real.log_exp] at k
    have : Real.exp 1 * -val x ≤ 27182818286 / 10000000000 * (828390857088487 / 4503599627370496) :=
      mul_le_mul hE.le h1.le p.le (by norm_num)
    linarith only [k, this, l3]
  have hL : |L| = -L := abs_of_nonpos (by linarith only [L1])
  rw [hL] at e1 e2
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have fn := neg_fin g1
  have vn := val_neg g1
  have lo : 13 / 8 ≤ val (-q.1) := by rw [vn]; linarith only [a1.2, a2.1, L1]
  have hi : val (-q.1) < 768 := by rw [vn]; linarith only [a1.1, a2.2, L0]
  obtain ⟨j, hj, hr, b1, b2⟩ := topR_spec fn (by linarith only [lo]) (sp64_bits _) (k := 0x1ffd) (m := 71) (by norm_num) (by norm_num)
    (by rw [q0]; push_cast; exact lo) (by rw [q1]; push_cast; exact hi)
  have hr0 := hr 0 (by norm_num)
  rw [Nat.zero_add] at hr0
  obtain ⟨C, hC⟩ := hD.rows j (by omega)
  unfold T1OK at hC
  rw [ite_eq_left hj, Bool.and_eq_true] at hC
  have he : -(Real.exp 1)⁻¹ ≤ val x := by
    have : (1 : ℝ) / 4 ≤ (Real.exp 1)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith only [hE]
    linarith only [this, h1]
  have hw := (eqn14 he x0).1
  have hW : -lambertWm1 (val x) ≤ 2 ^ 63 := by
    obtain ⟨w0, e⟩ := hw
    rw [ite_eq_right (by decide), ite_eq_left rfl] at e
    set w := -lambertWm1 (val x)
    have k := Real.log_le_sub_one_of_pos (show 0 < w / 2 by positivity)
    rw [Real.log_div w0.ne' (by norm_num)] at k
    linarith only [k, e.1, L0, l2]
  have k := lnRow_spec b hC.1 hC.2 fn (neg_fin g2) (v := val (-q.1)) (L := -L) (w := -lambertWm1 (val x))
    (by rw [abs_neg, hL, vn, val_neg g2, show -val q.1 + -val q.2 - -L = -(val q.1 + val q.2 - L) by ring, abs_neg]; exact e1)
    (by rw [abs_neg, hL, val_neg g2, abs_neg]; exact e2)
    (by rw [sub_self, abs_zero]; positivity) b1 (by rw [show 0x1ffe + j = 0x1ffd + j + 1 by omega]; exact b2)
    (by rw [abs_neg, hL]; linarith only [L0]) hw hW
  have hk : C.k = 1 := by
    have := hC.1; simp only [rwOK, Bool.and_eq_true] at this; exact Nat.eq_of_beq_eq_true this.2
  have s : (C.σ : ℝ) * -lambertWm1 (val x) = lambertWm1 (val x) := by unfold RowCert.σ; rw [hk]; norm_num
  rw [s] at k
  rw [show (0x1ffd#32) = BitVec.ofNat 32 (0x1ffd - 0) from rfl, hr0]
  exact k

/-- The rows of `p`. -/
theorem TabsOK.pRows {D : Tabs} (hD : TabsOK D) : PRows D.T 71 4 17 := by
  refine ⟨?_, fun i h1 h2 => ?_⟩
  · obtain ⟨C, hC⟩ := hD.rows 71 (by norm_num)
    unfold T1OK at hC
    rw [ite_eq_right (by norm_num), ite_eq_left rfl] at hC
    simp only [Bool.and_eq_true] at hC
    exact ⟨C, hC.1.1.1, Nat.eq_of_beq_eq_true hC.1.1.2, hC.1.2, hC.2⟩
  · obtain ⟨C, hC⟩ := hD.rows (71 + i) (by omega)
    unfold T1OK at hC
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left] at hC
    simp only [Bool.and_eq_true] at hC
    exact ⟨C, hC.1.1, hC.1.2, hC.2⟩

/-- `-1/e ≤ x ≤ -1/(2e)`. -/
theorem edge_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {x : Binary64} (fx : Fin64 x) (h0 : -(Real.exp 1)⁻¹ ≤ val x)
    (h1 : wordAbs 0x3fc78b56362cef38 ≤ -val x) :
    Fin64 (pRow b D.T 71#32 x) ∧ |val (pRow b D.T 71#32 x) - lambertWm1 (val x)| ≤ ulp (lambertWm1 (val x)) := by
  rw [waH] at h1
  have x0 : val x < 0 := by linarith only [h1]
  have hw := (eqn14 h0 x0).2
  have a := Real.exp_one_gt_d9
  have p2 : pR (val x) ^ 2 ≤ 1001 / 1000 := by
    rw [pR_sq h0]
    have := mul_le_mul a.le h1 (by norm_num) (Real.exp_pos 1).le
    linarith only [this]
  have hW : -lambertWm1 (val x) ≤ 2 ^ 63 := by
    obtain ⟨w0, e⟩ := (eqn14 h0 x0).1
    rw [ite_eq_right (by decide), ite_eq_left rfl, neg_neg] at e
    have p : 0 < -val x := by linarith only [x0]
    have g := Real.one_sub_inv_le_log_of_pos p
    have g' : (-val x)⁻¹ ≤ 6 := by rw [inv_le_comm₀ p (by norm_num)]; linarith only [h1]
    set w := -lambertWm1 (val x)
    have k := Real.log_le_sub_one_of_pos (show 0 < w / 2 by positivity)
    have l2 := Real.log_two_lt_d9
    rw [Real.log_div w0.ne' (by norm_num)] at k
    linarith only [k, e.1, g, g', l2]
  have k := pRow_spec b hD.pRows (.inr rfl) fx h0 (by linarith only [h1]) (by push_cast; linarith only [p2]) (by norm_num) hw hW
  rw [neg_neg] at k
  exact k

/-! ## The words -/

/-- The model by the words. -/
theorem wm1F_eq (b : Bool) (D : Tabs) (x : Binary64) :
    wm1F b D x =
      if 0x8000000000000001 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbfc78b56362cef38 then
        lnRow b D.T (topR (bits64 (-(lnA b D.W (nrm x).1 (nrm x).2).1)) 0x1ffd#32) (-(lnA b D.W (nrm x).1 (nrm x).2).1)
          (-(lnA b D.W (nrm x).1 (nrm x).2).2)
      else if 0xbfc78b56362cef38 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbfd78b56362cef38 then
        pRow b D.T 71#32 x
      else slow1 x := by
  unfold wm1F
  dsimp only
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
  · rw [subW (by decide), sp64_bits]; exact Iff.rfl
  · rw [subW (by decide), sp64_bits]; exact Iff.rfl

private theorem wm1F_slow (b : Bool) (D : Tabs) {x : Binary64}
    (h : 0xbfd78b56362cef38 ≤ ExecFloat.Binary.toNatBits x ∨ ExecFloat.Binary.toNatBits x < 0x8000000000000001) :
    wm1F b D x = slow1 x := by
  rw [wm1F_eq, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem slow1_nan {x : Binary64} (h : ExecFloat.Binary.toNatBits x ≠ 0x8000000000000000) :
    ExecFloat.Binary.isNaN (slow1 x) = true := by
  unfold slow1
  rw [ite_eq_right]
  · exact sp64_isNaN_nan
  · intro hc; have := congrArg BitVec.toNat hc; rw [sp64_bits] at this; exact h this

/-- **The binary64 `lambertwm1`.** -/
theorem wm1Fn_spec (b : Bool) {D : Tabs} (hD : TabsOK D) (name : String) : Lambertwm1Spec64 (wm1Fn b D name).run 0 := by
  rw [show (wm1Fn b D name).run = wm1F b D from funext (wm1Fn_run b D name)]
  refine ⟨fun x fx h0 x0 => ?_, ?_, ?_, fun x fx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]
    have h64 := toNatBits_lt64 x
    have s := val_word_sign x fx
    have E := below_e.1
    have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := fun hc => by have := s.1 hc; linarith only [this, x0]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun hc => x0.ne (s.2.2.2 hc)
    have ge := fun c (hc : 2 ^ 52 ≤ c) => word_ge fx (c := c) hc
    have lt := fun c (hc : 2 ^ 52 ≤ c) => (word_cmp fx (c := c) hc).1
    rw [abs_of_neg x0] at ge lt
    by_cases a1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc78b56362cef38
    · rw [wm1F_eq, ite_eq_left (by omega)]
      exact small_spec b hD fx x0 (lt _ (by norm_num) a1)
    · have hE : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd78b56362cef38 := by
        by_contra hc
        have := ge _ (by norm_num) hc
        linarith only [this, h0, E]
      rw [wm1F_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
      exact edge_spec b hD fx h0 (ge _ (by norm_num) a1)
  · have e : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x8000000000000000 : Binary64) = 0x8000000000000000 :=
      toNatBits_ofNatBits_lt _ (by norm_num)
    rw [wm1F_slow b D (by rw [e]; norm_num)]
    unfold slow1
    rw [ite_eq_left (BitVec.eq_of_toNat_eq (by rw [sp64_bits, e]; rfl))]
    rfl
  · have e : ExecFloat.Binary.toNatBits zero64 = 0 := by decide
    rw [wm1F_slow b D (by rw [e]; norm_num)]
    exact slow1_nan (by rw [e]; norm_num)
  · have h64 := toNatBits_lt64 x
    have s := val_word_sign x fx
    rcases h0 with h0 | h0
    · have x0 : val x < 0 := by have := inv_pos.2 (Real.exp_pos 1); linarith only [this, h0]
      have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := fun hc => by have := s.1 hc; linarith only [this, x0]
      have hE := out_e fx x0 h0
      rw [wm1F_slow b D (by omega)]
      exact slow1_nan (by omega)
    · have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
        by_contra hc; have := s.2.1 (not_lt.1 hc); linarith only [this, h0]
      rw [wm1F_slow b D (by omega)]
      exact slow1_nan (by omega)
  · have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val
    rw [wm1F_slow b D (by rw [e]; norm_num)]
    exact slow1_nan (by rw [e]; norm_num)
  · have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := sp64_ninf_val
    rw [wm1F_slow b D (by rw [e]; norm_num)]
    exact slow1_nan (by rw [e]; norm_num)
  · have k := sp64_nan_word hx
    rw [wm1F_slow b D (by omega)]
    exact slow1_nan (by omega)

end Mathri.Special.Lambertwm1.F64
