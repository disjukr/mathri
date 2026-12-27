/-
The fast path of `mathri_expm1_in` without FMA in the caller's rounding mode (`tryFn`) is right in every mode
wherever its lower end is not NaN: `tryIn`, its `Mathri.TryIn`.
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.TryIn
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Expm1.F64.IN.Spec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Expm1.F64.AnyMode.NoFma.Try

open Mathri.IR Mathri.Expm1 Mathri.Exp Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem polyEnds_evalM (m : Mode) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    polyEndsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (polyNfEnv m x ρ) =
      ((endsW m (polyArmNf m x).2.2 (polyArmNf m x).1 (polyArmNf m x).2.1 id).1,
        (endsW m (polyArmNf m x).2.2 (polyArmNf m x).1 (polyArmNf m x).2.1 id).2, ()) := by
  unfold polyEndsIR
  simp only [Exp.evalM, Env.get]
  exact endsWIR_evalM m _ _ _ _ _ id (fun _ _ _ => rfl)

private theorem armEnds_evalM (m : Mode) {Γ : List Ty} (x th fl : Binary64) (sb : BitVec 64)
    (ρ : Env Γ) :
    armEndsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (armNfEnv m x th fl sb ρ) =
      let p := expArmNf m x th fl sb
      ((endsW m p.2.2.1 p.1 p.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)).1,
        (endsW m p.2.2.1 p.1 p.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)).2, ()) := by
  unfold armEndsIR
  simp only [Exp.evalM, Env.get]
  exact endsWIR_evalM m _ _ _ _ _ (fun y => ExecFloat.Binary.mul y _ m) (fun _ _ _ => rfl)

/-- The polynomial path. -/
private theorem poly_encl (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 60 ≤ |val x|)
    (h1 : |val x| ≤ 1 / 16)
    (hn : ¬ ExecFloat.Binary.isNaN
      (endsW m (polyArmNf m x).2.2 (polyArmNf m x).1 (polyArmNf m x).2.1 id).1 = true) :
    EnclX (endsW m (polyArmNf m x).2.2 (polyArmNf m x).1 (polyArmNf m x).2.1 id).1
      (endsW m (polyArmNf m x).2.2 (polyArmNf m x).1 (polyArmNf m x).2.1 id).2
      (Real.exp (val x) - 1) := by
  have H := polyNf_spec m hx h0 h1
  generalize polyArmNf m x = p at H hn ⊢
  have hX : (1 : ℝ) / 2 ^ 60 ≤ |val x| := h0
  have s0 : 1 / 2 ^ 900 ≤ |val p.1| := le_trans (by norm_num) (le_trans
    (div_le_div_of_nonneg_right hX (by norm_num : (0 : ℝ) ≤ 2)) H.s_ge)
  have d0 : 0 ≤ polyD |val x| := (abs_nonneg _).trans H.err
  have δs : polyD |val x| ≤ |val p.1| / 8 := by
    have a := abs_add_le (val p.1) (val p.2.1)
    have b := abs_le_of_sub (show |(Real.exp (val x) - 1) - (val p.1 + val p.2.1)| ≤ polyD |val x| by
      rw [abs_sub_comm]; exact H.err)
    have c := H.fix_err.trans (mul_le_mul_of_nonneg_right
      (by norm_num : (1 : ℝ) / 2 ^ 54 - 1 / 2 ^ 60 ≤ 1 / 100) (abs_nonneg _))
    have := H.l_le
    have := abs_nonneg (val p.1)
    linarith only [a, b, c, d0, this, ‹|val p.2.1| ≤ _›]
  refine endsW_encl m (V := Real.exp (val x) - 1) (v := Real.exp (val x) - 1) (K := 1)
    (δ := polyD |val x|) H.fs H.fl H.fw s0 (H.s_le.trans (by norm_num)) H.l_le
    (H.w_le.trans (by norm_num)) H.err δs H.zw_err one_pos (mul_one _).symm (scales_id _ _) hn

/-- The path of the exp kernel. -/
private theorem arm_encl (m : Mode) {x : Binary64} {p : Binary64 × Binary64 × Binary64 × Binary64}
    {V δ : ℝ} {ie : ℤ} (H : ArmOK p V δ ie) (hv : Real.exp (val x) - 1 = V * 2 ^ ie)
    (hv1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.exp (val x) - 1|)
    (hv2 : |Real.exp (val x) - 1| ≤ 2 ^ (1022 : ℤ))
    (hn : ¬ ExecFloat.Binary.isNaN
      (endsW m p.2.2.1 p.1 p.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)).1 = true) :
    EnclX (endsW m p.2.2.1 p.1 p.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)).1
      (endsW m p.2.2.1 p.1 p.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)).2
      (Real.exp (val x) - 1) := by
  have d0 : 0 ≤ δ := (abs_nonneg _).trans H.err
  have δs : δ ≤ |val p.1| / 8 := by
    have a := abs_add_le (val p.1) (val p.2.1)
    have b := abs_le_of_sub (show |V - (val p.1 + val p.2.1)| ≤ δ by
      rw [abs_sub_comm]; exact H.err)
    have c := H.fix_err.trans (mul_le_mul_of_nonneg_right
      (by norm_num : (1 : ℝ) / 2 ^ 54 - 1 / 2 ^ 60 ≤ 1 / 100) (abs_nonneg _))
    have := H.l_le
    have := abs_nonneg (val p.1)
    linarith only [a, b, c, d0, this, ‹|val p.2.1| ≤ _›]
  rw [hv] at hv1 hv2 ⊢
  refine endsW_encl m (V := V) (v := V * 2 ^ ie) (K := 2 ^ ie) (δ := δ) H.fs H.fl H.fw
    (le_trans (by norm_num) H.s_ge) (H.s_le.trans (by norm_num)) H.l_le
    (H.w_le.trans (by norm_num)) H.err δs H.zw_err (two_zpow_pos _) rfl ?_ hn
  refine scales_pow m H.ft H.vt (le_trans ?_ H.V_ge) hv1 hv2
  rw [show (1 : ℝ) / 2 ^ 12 = 2 ^ (-12 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem exp_far {X : ℝ} (h : X ≤ -40) : Real.exp X < 1 / 2 ^ 53 := by
  have h40 : (2 : ℝ) ^ 53 < Real.exp 40 := by
    rw [show (40 : ℝ) = (40 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 40)
  refine lt_of_le_of_lt (Real.exp_le_exp.2 h) ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) h40

private theorem exp_ovf {X : ℝ} (h : 710 ≤ X) : 2 ^ 1024 ≤ Real.exp X - 1 := by
  have l2 := Real.log_two_lt_d9
  have e : Real.exp (1025 * Real.log 2) = 2 ^ 1025 := by
    rw [show (1025 : ℝ) = (1025 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
  have := Real.exp_le_exp.2 (show 1025 * Real.log 2 ≤ X + 1 / 2 by linarith only [h, l2])
  rw [e, Real.exp_add] at this
  have half : Real.exp (1 / 2) ≤ 7 / 4 := by
    have sq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith only [sq, Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have b := this.trans (mul_le_mul_of_nonneg_left half (Real.exp_pos X).le)
  have two : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := by rw [pow_succ']
  have one : (8 : ℝ) ≤ 2 ^ 1024 := by
    exact le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [two] at b
  generalize (2 : ℝ) ^ 1024 = B at b one ⊢
  linarith only [b, one]

set_option maxRecDepth 4000 in
/-- **The fast path**: in every mode, where the lower end is not NaN, `x` is finite and the ends enclose
`e^x - 1`. -/
theorem tryFn_spec (m : Mode) (x : Binary64)
    (hn : ¬ ExecFloat.Binary.isNaN (tryFn.runM m x).1 = true) :
    Fin64 x ∧ EnclX (tryFn.runM m x).1 (tryFn.runM m x).2 (Real.exp (val x) - 1) := by
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := word64_toNat x
  have hw := toNatBits_lt64 x
  have fin : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 → Fin64 x :=
    fin_of_magword
  revert hn
  simp only [tryFn, Fn1DI.runM, tryIR, Exp.evalM, Env.get, polyNfIR_evalM, kerArmNfIR_evalM,
    polyEnds_evalM, armEnds_evalM, nanPIR_evalM, decide_eq_true_eq]
  rw [hax, hux, show wTinyE.toNat = 0x3c90000000000000 from rfl,
    show wPolyA.toNat = 0x3fb0000000000000 from rfl,
    show wFarE.toNat = 0xc043ffffffffffff from rfl,
    show wNfInf.toNat = 0x7ff0000000000000 from rfl,
    show wNf708.toNat = 0x4086200000000000 from rfl]
  split_ifs with c1 c2 c3 c4 c5 c6 <;> intro hn
  · have hx := fin (lt_trans c1 (by norm_num))
    have t := Mathri.Expm1.abs_cmp hx (c := 0x3c90000000000000) (by norm_num)
      (show wordAbs 0x3c90000000000000 = 1 / 2 ^ 54 by unfold wordAbs; norm_num)
    refine ⟨hx, ?_⟩
    simp only [Exp.evalM_of_noRnd m _ _ (show (endsSIR (Γ := [.u64, .u64, .f64])).noRnd =
      true from rfl), endsSIR_eval]
    exact em_tiny_encl hx (t.1 c1)
  · have hx := fin (lt_trans c2 (by norm_num))
    have t := Mathri.Expm1.abs_cmp hx (c := 0x3c90000000000000) (by norm_num)
      (show wordAbs 0x3c90000000000000 = 1 / 2 ^ 54 by unfold wordAbs; norm_num)
    have s := Mathri.Expm1.abs_cmp hx (c := 0x3fb0000000000000) (by norm_num)
      (show wordAbs 0x3fb0000000000000 = 1 / 16 by unfold wordAbs; norm_num)
    exact ⟨hx, poly_encl m hx (le_trans (by norm_num) (t.2 c1)) (s.1 c2).le hn⟩
  · have hx := fin c4
    have neg : 0xc044000000000000 ≤ ExecFloat.Binary.toNatBits x := by omega
    have t := Mathri.Expm1.abs_cmp hx (c := 0x4044000000000000) (by norm_num)
      (show wordAbs 0x4044000000000000 = 40 by unfold wordAbs; norm_num)
    have a := t.2 (by omega)
    obtain ⟨-, s1, -, -⟩ := val_word_sign x hx
    rw [abs_of_nonpos (s1 (by omega))] at a
    have e := exp_far (X := val x) (by linarith only [a])
    refine ⟨hx, ?_⟩
    rw [constPIR_evalM m _ _ _ _ (by norm_num) (by norm_num)]
    exact encl_farNeg (by linarith only [Real.exp_pos (val x)]) (by linarith only [e])
  · exact absurd (by decide +kernel : ExecFloat.Binary.isNaN nanB = true) hn
  · have hx : Fin64 x := fin (by omega)
    have t := Mathri.Expm1.abs_cmp hx (c := 0x4086200000000000) (by norm_num)
      (show wordAbs 0x4086200000000000 = 708 by unfold wordAbs; norm_num)
    have s := Mathri.Expm1.abs_cmp hx (c := 0x3fb0000000000000) (by norm_num)
      (show wordAbs 0x3fb0000000000000 = 1 / 16 by unfold wordAbs; norm_num)
    have h708 : |val x| < 708 := by
      by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · exact t.1 (by omega)
      · have t40 := Mathri.Expm1.abs_cmp hx (c := 0x4044000000000000) (by norm_num)
          (show wordAbs 0x4044000000000000 = 40 by unfold wordAbs; norm_num)
        exact (t40.1 (by omega)).trans (by norm_num)
    have h16 := s.2 c2
    obtain ⟨ie, V, δ, H, hv⟩ := bigNf_arm m hx h708 h16 (by rw [ux_toNat]; exact c3)
    have v1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.exp (val x) - 1| := by
      have q : (1 : ℝ) / 32 ≤ |Real.exp (val x) - 1| := by
        rcases le_total 0 (val x) with p | p
        · rw [abs_of_nonneg p] at h16
          have := Real.add_one_le_exp (val x)
          rw [abs_of_nonneg (by linarith only [this, p])]
          linarith only [this, h16]
        · rw [abs_of_nonpos p] at h16
          have a : Real.exp (val x) ≤ Real.exp (-(1 / 16)) :=
            Real.exp_le_exp.2 (by linarith only [h16])
          have b : Real.exp (-(1 / 16)) ≤ 16 / 17 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            have := Real.add_one_le_exp (1 / 16 : ℝ)
            linarith only [this]
          rw [abs_of_nonpos (by linarith only [a, b])]
          linarith only [a, b]
      refine le_trans ?_ q
      rw [show (1 : ℝ) / 32 = 2 ^ (-5 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have v2 : |Real.exp (val x) - 1| ≤ 2 ^ (1022 : ℤ) := by
      have l2 := Real.log_two_gt_d9
      have a : Real.exp (val x) ≤ 2 ^ (1022 : ℤ) := by
        rw [show (2 : ℝ) ^ (1022 : ℤ) = Real.exp (1022 * Real.log 2) by
          rw [show (1022 : ℝ) = (1022 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
          rfl]
        have := (le_abs_self (val x)).trans h708.le
        have l : (708 : ℝ) ≤ 1022 * Real.log 2 := by linarith only [l2]
        exact Real.exp_le_exp.2 (this.trans l)
      have one : (1 : ℝ) ≤ 2 ^ (1022 : ℤ) := by
        rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [abs_le]
      generalize (2 : ℝ) ^ (1022 : ℤ) = B at a one ⊢
      constructor <;> linarith only [a, one, Real.exp_pos (val x)]
    exact ⟨hx, arm_encl m H hv v1 v2 hn⟩
  · rw [show (wNfInf - wOvf).toNat = 0x3f69d00000000000 from rfl, BitVec.toNat_sub, hux,
      show wOvf.toNat = 0x4086300000000000 from rfl] at c6
    have hx : Fin64 x := fin (by omega)
    have t := Mathri.Expm1.abs_cmp hx (c := 0x4086300000000000) (by norm_num)
      (show wordAbs 0x4086300000000000 = 710 by unfold wordAbs; norm_num)
    have a := t.2 (by omega)
    obtain ⟨s0, -, -, -⟩ := val_word_sign x hx
    rw [abs_of_nonneg (s0 (by omega))] at a
    refine ⟨hx, ?_⟩
    rw [constPIR_evalM m _ _ _ _ (by norm_num) (by norm_num)]
    exact encl_maxInf (exp_ovf a)
  · exact absurd (by decide +kernel : ExecFloat.Binary.isNaN nanB = true) hn

/-- The `Mathri.TryIn` of `mathri_expm1_in` without FMA. -/
def tryIn : Mathri.TryIn where
  F := expm1In
  onRun := Expm1Spec64In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1DI.runM_nearest f
    change Expm1Spec64In f.run ↔ Expm1Spec64In (f.runM .nearest)
    rw [e]
  fn := tryFn
  anyMode m f hf := by
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have key (x : Binary64) (hx : ¬ Fin64 x) : (expm1In.progs.orElse
        (expm1In.progs.runM m tryFn) f) x = f x := by
      refine ite_eq_left ?_
      by_contra c
      exact hx (tryFn_spec m x c).1
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
    · change EnclX (ite _ (f x) (tryFn.runM m x)).1 (ite _ (f x) (tryFn.runM m x)).2 _
      split_ifs with c
      · exact h1 x hx
      · exact (tryFn_spec m x c).2
    · rw [key x (nan_not_fin hx)]
      exact h2 x hx
    · rw [key _ (by decide +kernel)]; exact h3
    · rw [key _ (by decide +kernel)]; exact h4
  theorem_ := "Mathri.Expm1.F64.AnyMode.NoFma.Try.tryIn"

end Mathri.Expm1.F64.AnyMode.NoFma.Try
