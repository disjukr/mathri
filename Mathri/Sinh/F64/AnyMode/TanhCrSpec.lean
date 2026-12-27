/-
`Mathri.Sinh.thCR` in any rounding mode `m` returns NaN or `tanh x` rounded in `m`, on
`2^-26 ≤ |x|`, `x` finite (`thCR_spec`).
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhCrFn
public import Mathri.Exp.F64.CR.AnyKer
public import Mathri.F64.Mode
import Mathri.Sinh.F64.AnyMode.TanhCrEnd
import Mathri.Sinh.F64.AnyMode.TanhCrSmall
import Mathri.Sinh.F64.AnyMode.TanhCrMid
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.CellSigned
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (E64eWords Ef64Inst acKer acKer_spec)
open Mathri.Expm1 (zwF zw_spec isRound_fin polyArm PolyOK poly_spec polyD expArm ArmOK expArm_spec
  armK powW powW_spec rndM wSignM wWid wFlr armAA wOneM)
open Mathri.Tan (qtDD)

set_option exponentiation.threshold 2000

private theorem sign_spec {x a : Binary64} (hx : Fin64 x) (va : val a = |val x|) :
    ∃ σ : ℝ,
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 = 0#64 ∧ σ = 1 ∨
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 =
          0x8000000000000000#64 ∧ σ = -1) ∧ val x = σ * val a ∧ ∀ y : Binary64, Fin64 y →
      Fin64 (thSign (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64) y) ∧
      val (thSign (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64) y) =
        σ * val y := by
  have hs := val_word_sign x hx
  have hlt := toNatBits_lt64 x
  have hbit : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
    have h : ∀ w : BitVec 64, w &&& 0x8000000000000000#64 =
        if w.toNat < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
      intro w
      rw [show (0x8000000000000000#64 : BitVec 64) = BitVec.twoPow 64 63 by decide,
        BitVec.and_twoPow, show w.getLsbD 63 = w.msb from (BitVec.msb_eq_getLsbD_last w).symm,
        BitVec.msb_eq_decide]
      by_cases h : w.toNat < 2 ^ 63
      · rw [ite_eq_left h, decide_eq_false (by omega)]; rfl
      · rw [ite_eq_right h, decide_eq_true (by omega)]; rfl
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hbit]
  split
  · rename_i h
    refine ⟨1, Or.inl ⟨rfl, rfl⟩, by rw [one_mul, va, abs_of_nonneg (hs.1 h)], fun y fy => ?_⟩
    have e : thSign 0#64 y = y := by
      unfold thSign
      rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 y),
        ExecFloat.Binary.ofNatBits_toNatBits]
    rw [e, one_mul]; exact ⟨fy, rfl⟩
  · rename_i h
    refine ⟨-1, Or.inr ⟨rfl, rfl⟩,
      by rw [neg_one_mul, va, abs_of_nonpos (hs.2.1 (not_lt.1 h)), neg_neg], fun y fy => ?_⟩
    have e : thSign 0x8000000000000000#64 y = -y := sp64_xor_neg y
    rw [e, neg_one_mul]
    exact ⟨neg_fin fy, val_neg fy⟩

/-! ## The far end -/

private theorem th_far (m : Mode) {x : Binary64} {sg : BitVec 64} {σ a : ℝ} (a0 : 20 ≤ a)
    (hσ : sg = 0#64 ∧ σ = 1 ∨ sg = 0x8000000000000000#64 ∧ σ = -1)
    (htanh : Real.tanh (val x) = σ * Real.tanh a) :
    IsRound m (Real.tanh (val x))
      (ExecFloat.Binary.sub (d64 (sg ||| wOneM).toNat) (d64 (sg ||| wThTiny).toNat) m) := by
  have words : Fin64 (d64 (sg ||| wOneM).toNat) ∧ val (d64 (sg ||| wOneM).toNat) = σ ∧
      Fin64 (d64 (sg ||| wThTiny).toNat) ∧
      val (d64 (sg ||| wThTiny).toNat) = σ * (1 / 2 ^ 100) := by
    rcases hσ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    · obtain ⟨f1, v1⟩ := th_word (w := (0#64 ||| wOneM).toNat) (q := 1) (by decide +kernel)
      obtain ⟨f2, v2⟩ := th_word (w := (0#64 ||| wThTiny).toNat) (q := 1 / 2 ^ 100)
        (by decide +kernel)
      push_cast at v1 v2
      exact ⟨f1, v1, f2, by rw [v2, one_mul]⟩
    · obtain ⟨f1, v1⟩ := th_word (w := (0x8000000000000000#64 ||| wOneM).toNat) (q := -1)
        (by decide +kernel)
      obtain ⟨f2, v2⟩ := th_word (w := (0x8000000000000000#64 ||| wThTiny).toNat)
        (q := -(1 / 2 ^ 100)) (by decide +kernel)
      push_cast at v1 v2
      exact ⟨f1, v1, f2, by rw [v2, neg_one_mul]⟩
  obtain ⟨f1, v1, f2, v2⟩ := words
  have σ1 : |σ| = 1 := by rcases hσ with h | h <;> rw [h.2] <;> norm_num
  have σ0 : σ ≠ 0 := abs_pos.1 (by rw [σ1]; norm_num)
  set z : ℝ := σ * (1 - 1 / 2 ^ 100) with hz
  have ez : σ - σ * (1 / 2 ^ 100) = z := by rw [hz]; ring
  have zabs : |z| = 1 - 1 / 2 ^ 100 := by
    rw [hz, abs_mul, σ1, one_mul, abs_of_pos (by norm_num)]
  obtain ⟨f, v⟩ := subM_spec m f1 f2 (by
    rw [v1, v2, ez, zabs]; refine le_trans ?_ th_big
    exact le_trans (sub_le_self _ (by positivity)) (by norm_num))
  rw [v1, v2, ez] at v
  set r : ℝ := Real.tanh a with hr
  have rlo : 1 - 1 / 2 ^ 55 < r ∧ r < 1 := by
    set T := Real.exp (2 * a) with hT
    have T0 : 0 < T := Real.exp_pos _
    have T40 : 2 ^ 56 ≤ T := by
      have a1 : Real.exp 40 ≤ T := Real.exp_le_exp.2 (by linarith only [a0])
      refine le_trans ?_ a1
      have e1 := Real.exp_one_gt_d9
      have : Real.exp 40 = Real.exp 1 ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      exact le_trans (by norm_num : (2 : ℝ) ^ 56 ≤ (2718 / 1000) ^ 40)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [e1]) 40)
    have er : r = 1 - 2 / (T + 1) := by
      have T1 : T + 1 ≠ 0 := by linarith only [T0]
      rw [hr, tanh_expm1, ← hT, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq T1]
      ring
    have q0 : 0 < 2 / (T + 1) := div_pos (by norm_num) (by linarith only [T0])
    have q1 : 2 / (T + 1) < 1 / 2 ^ 55 := by
      rw [div_lt_iff₀ (by linarith only [T0])]
      linarith only [T40, show (1 : ℝ) / 2 ^ 55 * 2 ^ 56 = 2 by norm_num,
        show (0 : ℝ) < 1 / 2 ^ 55 by positivity]
    rw [er]
    exact ⟨by linarith only [q1], by linarith only [q0]⟩
  have vr : Real.tanh (val x) = σ * r := htanh
  have rabs : |σ * r| = r := by
    rw [abs_mul, σ1, one_mul, abs_of_pos (lt_trans (by norm_num) rlo.1)]
  have n1 : g54 (1023 * 2 ^ 53 - 1) = 1 - 1 / 2 ^ 54 := by
    unfold g54
    rw [ite_eq_right (by norm_num),
      show (1023 * 2 ^ 53 - 1) % 2 ^ 53 = 2 ^ 53 - 1 by norm_num,
      show (1023 * 2 ^ 53 - 1) / 2 ^ 53 = 1022 by norm_num,
      show (((1022 : ℕ) : ℤ) - 1076) = -54 by norm_num]
    norm_num
  have n2 : g54 (1023 * 2 ^ 53 - 1 + 1) = 1 := by
    unfold g54
    rw [ite_eq_right (by norm_num),
      show (1023 * 2 ^ 53 - 1 + 1) % 2 ^ 53 = 0 by norm_num,
      show (1023 * 2 ^ 53 - 1 + 1) / 2 ^ 53 = 1023 by norm_num,
      show (((1023 : ℕ) : ℤ) - 1076) = -53 by norm_num]
    norm_num
  have sgnz : z < 0 ↔ σ * r < 0 := by
    have r0 : 0 < r := lt_trans (by norm_num) rlo.1
    have k : (0 : ℝ) < 1 - 1 / 2 ^ 100 := by norm_num
    rcases hσ with h | h <;> rw [hz, h.2]
    · rw [one_mul, one_mul]
      exact ⟨fun h => absurd h (not_lt.2 k.le), fun h => absurd h (not_lt.2 r0.le)⟩
    · rw [neg_one_mul, neg_one_mul, neg_lt_zero, neg_lt_zero]
      exact ⟨fun _ => r0, fun _ => k⟩
  have cell := roundAt_eq_of_cell_signed m (1023 * 2 ^ 53 - 1) sgnz
    (by rw [n1, zabs]; norm_num) (by rw [n2, zabs]; norm_num)
    (b := σ * r)
    (by rw [n1, rabs]; exact lt_trans (by norm_num) rlo.1) (by rw [n2, rabs]; exact rlo.2)
  rw [vr]
  refine isRound_fin f (v.trans cell) ?_
  rw [rabs]
  refine le_trans ?_ (le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 55) rlo.1.le)
  have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-900 : ℤ) ≤ -1 by norm_num)
  rwa [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at this

/-- **`tanh` rounded, or NaN**, on `2^-26 ≤ |x|`, `x` finite. -/
theorem thCR_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : 1 / 2 ^ 26 ≤ |val x|) :
    thCR E m x = altNaN64 ∨ IsRound m (Real.tanh (val x)) (thCR E m x) := by
  have hw := word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa := abs_fin hx
  have va := val_abs hx
  obtain ⟨σ, hσ, vx, sg⟩ := sign_spec hx va
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> rw [h.2] <;> norm_num
  have htanh : Real.tanh (val x) = σ * Real.tanh (val (ExecFloat.Binary.abs x)) := by
    rw [vx]
    rcases hσ with h | h <;> rw [h.2]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
  unfold thCR
  dsimp only
  simp only [wThAbs, wThSign] at *
  simp only [hw, haeq]
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 = sb0 at *
  have cmp20 := word_cmp hx (c := 0x4034000000000000) (by norm_num)
  have w20 : wordAbs 0x4034000000000000 = 20 := by unfold wordAbs; norm_num
  have cmp32 := word_cmp hx (c := 0x3fa0000000000000) (by norm_num)
  have w32 : wordAbs 0x3fa0000000000000 = 1 / 32 := by unfold wordAbs; norm_num
  rw [w20] at cmp20
  rw [w32] at cmp32
  rw [← va] at h0 cmp20 cmp32
  have g20 := ge_of_word hx (c := 0x4034000000000000) (by norm_num)
  have g32 := ge_of_word hx (c := 0x3fa0000000000000) (by norm_num)
  rw [w20, ← va] at g20
  rw [w32, ← va] at g32
  generalize ExecFloat.Binary.abs x = a at *
  by_cases h20 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTh20.toNat
  swap
  · rw [ite_eq_right h20]
    exact Or.inr (th_far m (g20 h20) hσ htanh)
  rw [ite_eq_left h20]
  have a20 : val a < 20 := cmp20.1 h20
  have a0 : 0 ≤ val a := le_trans (by positivity) h0
  obtain ⟨fy, vy⟩ := addM_spec m fa fa (by
    refine le_trans ?_ th_big
    rw [abs_of_nonneg (add_nonneg a0 a0)]
    exact le_trans (add_le_add a20.le a20.le) (by norm_num))
  rw [← two_mul, roundAtM_of_onGrid m (onGrid_two_mul (onGrid_val fa))] at vy
  by_cases h32 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTh32.toNat
  · rw [ite_eq_left h32]
    exact th_small m fy vy h0 (cmp32.1 h32).le hσ1 sg htanh
  · rw [ite_eq_right h32]
    exact th_mid hI m fy vy (g32 h32) a20 hσ1 sg htanh

end Mathri.Sinh
