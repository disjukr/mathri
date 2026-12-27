/-
The fast path of `mathri_tanh_in` without FMA in the caller's rounding mode (`thTryFn`) is right in every mode
wherever its lower end is not NaN: `thTryIn`, its `Mathri.TryIn`. The paths are those of `thNf`, on the
quotient of `th_data`, ended by the two-ended test (`thEndTry_rule`).
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.TryEnds
public import Mathri.Sinh.F64.AnyMode.NoFma.TanhTryIn
public import Mathri.Sinh.F64.AnyMode.NoFma.TanhSmall
public import Mathri.Sinh.F64.AnyMode.NoFma.TanhMid
import Mathri.Sinh.F64.AnyMode.NoFma.TanhEndCR
import Mathri.Sinh.F64.AnyMode.NoFma.TanhSpec
import Mathri.Sinh.F64.IN.Big
import Mathri.Sinh.F64.IN.Tiny
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Abs
import Mathri.Sinh.F64.AnyMode.TanhCrEnd
import Mathri.Sinh.F64.AnyMode.TanhPath
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.FastSum
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.Exp (acKerNf acKerNfIR)
open Mathri.Expm1 (wNfInf endsW endsWIR nanB constP constPIR constPIR_evalM nanPIR nanPIR_evalM
  endsWIR_evalM endsW_encl scales_id endsSF_zero encl_one encl_farNeg polyNfIR polyNfIR_evalM polyNfEnv
  kerArmNfIR kerArmNfIR_evalM armNfEnv)

set_option exponentiation.threshold 2000

/-- The end of every path: the two-ended test on the quotient, with the sign of `x`. -/
noncomputable def thEndTry (m : Mode) (sg : BitVec 64) (s l ch cl W : Binary64) : Binary64 × Binary64 :=
  let p := qtNf m s l ch cl
  endsW m (thWidNf m W ch p.1) (thSign sg p.1) (thSign sg p.2) id

theorem thEndTry_rule (m : Mode) {x : Binary64} {sg : BitVec 64} {σ : ℝ} (hσ : |σ| = 1)
    (sgn : ∀ y : Binary64, Fin64 y → Fin64 (thSign sg y) ∧ val (thSign sg y) = σ * val y) :
    ThRule (thEndTry m sg) (Real.tanh (val x)) σ (fun z => Right z (Real.tanh (val x))) := by
  intro s l ch cl W E F fs fl fc fcl fW htanh hE hEF hF hF8 hS hS' hC hC' hch ls lc hW0 hW1 _ _ hn
  have d := th_data m fs fl fc fcl fW hE hEF hF hF8 hS hS' hC hC' hch ls lc hW0 hW1
  dsimp only at d
  unfold thEndTry at hn ⊢
  dsimp only at hn ⊢
  set p := qtNf m s l ch cl with hp
  set w := thWidNf m W ch p.1 with hw
  obtain ⟨fq, ft, fw, wb, qb, -, main, key, q0, tq, q8⟩ := d
  obtain ⟨f1, v1⟩ := sgn p.1 fq
  obtain ⟨f2, v2⟩ := sgn p.2 ft
  have ab : ∀ y : ℝ, |σ * y| = |y| := fun y => by rw [abs_mul, hσ, one_mul]
  have qp : 0 < val p.1 := lt_of_lt_of_le (by positivity) q0
  have a1 : |val (thSign sg p.1)| = val p.1 := by rw [v1, ab, abs_of_pos qp]
  have a2 : |val (thSign sg p.2)| = |val p.2| := by rw [v2, ab]
  have big : (8 : ℝ) ≤ 2 ^ 600 :=
    le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine endsW_encl m (V := σ * (E / F)) (v := Real.tanh (val x)) (K := 1)
    (δ := min (val W * (1 + E / F) / (val ch + val cl) + val p.1 / 2 ^ 88) (val p.1 / 8))
    f1 f2 fw ?_ ?_ ?_ (wb.trans big) ?_ ?_ ?_ one_pos (htanh.trans (mul_one _).symm)
    (scales_id _ _) hn
  · rw [a1]
    refine le_trans ?_ q0
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · rw [a1]; exact (le_abs_self _).trans (qb.trans (le_trans (by norm_num) big))
  · rw [a1, a2]; exact tq
  · rw [v1, v2, ← mul_add, ← mul_sub, ab]
    exact le_min main q8
  · rw [a1]; exact min_le_right _ _
  · rw [a2]
    refine le_trans ?_ key
    gcongr
    exact min_le_left _ _

/-- The model of `thTryFn`. -/
noncomputable def thTryF (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& wThAbs
  if ax.toNat < wTryTiny.toNat then endsSF x (ux ^^^ wThSign)
  else
    let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
    let sg := ux &&& wThSign
    if ax.toNat < wTh20.toNat then
      let y := ExecFloat.Binary.add a a m
      if ax.toNat < wTh32.toNat then thSmallW m y (thEndTry m sg) else thMidW m y (thEndTry m sg)
    else if ax.toNat < wNfInf.toNat then
      if ux.toNat < wSignB.toNat then constP 0x3fefffffffffffff 0x3ff0000000000000
      else constP 0xbff0000000000000 0xbfefffffffffffff
    else (nanB, nanB)

private theorem endsV_evalM (m : Mode) {Γ : List Ty} (w l s : Binary64) (ρ : Env Γ) :
    (endsWIR (v# 2)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons l (.cons s ρ))) =
      ((endsW m w s l id).1, (endsW m w s l id).2, ()) :=
  endsWIR_evalM m _ _ _ _ _ id (fun _ _ _ => rfl)

private theorem thTryFn_runM (m : Mode) (x : Binary64) : thTryFn.runM m x = thTryF m x := by
  unfold thTryFn thTryF Fn1DI.runM thTryIR
  dsimp only [Exp.evalM, Env.get]
  simp only [thEndTry, thSmallW, thMidW, thSign, thWidNf, thEndsIR, Exp.evalM, Env.get, polyNfIR_evalM,
    kerArmNfIR_evalM, qtNfCall_evalM, endsV_evalM, polyNfEnv, armNfEnv, decide_eq_true_eq,
    Exp.evalM_of_noRnd m _ _ (show (endsSIR (Γ := [.u64, .u64, .f64])).noRnd = true from rfl),
    endsSIR_eval,
    constPIR_evalM m _ _ _ _ (by norm_num : (0x3fefffffffffffff : ℕ) < 2 ^ 64)
      (by norm_num : (0x3ff0000000000000 : ℕ) < 2 ^ 64),
    constPIR_evalM m _ _ _ _ (by norm_num : (0xbff0000000000000 : ℕ) < 2 ^ 64)
      (by norm_num : (0xbfefffffffffffff : ℕ) < 2 ^ 64), nanPIR_evalM]
  split_ifs <;> rfl

theorem thTryFn_spec (m : Mode) (x : Binary64)
    (hn : ¬ ExecFloat.Binary.isNaN (thTryFn.runM m x).1 = true) :
    Fin64 x ∧ EnclX (thTryFn.runM m x).1 (thTryFn.runM m x).2 (Real.tanh (val x)) ∧
      (val x = 0 → thTryFn.runM m x = (x, x)) := by
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wThAbs).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    simp only [wThAbs]; exact word64_abs_toNat x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := word64_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have hw := toNatBits_lt64 x
  have fin : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 → Fin64 x :=
    fin_of_magword
  have cmp (hx : Fin64 x) {c : Nat} {T : ℝ} (hc : 2 ^ 52 ≤ c) (hT : wordAbs c = T) :
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < c ↔ |val x| < T := by
    have t := Mathri.Expm1.abs_cmp hx hc hT
    exact ⟨t.1, fun h => not_le.1 fun c => not_le.2 h (t.2 (not_lt.2 c))⟩
  rw [thTryFn_runM] at hn ⊢
  unfold thTryF at hn ⊢
  dsimp only at hn ⊢
  rw [hax, hux, haeq, show wTryTiny.toNat = 0x3e50000000000000 from rfl,
    show wTh20.toNat = 0x4034000000000000 from rfl,
    show wTh32.toNat = 0x3fa0000000000000 from rfl,
    show wNfInf.toNat = 0x7ff0000000000000 from rfl,
    show wSignB.toNat = 2 ^ 63 from rfl] at hn ⊢
  by_cases c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
  · rw [ite_eq_left c1] at hn ⊢
    have hx := fin (lt_trans c1 (by norm_num))
    have h26 : |val x| < 1 / 2 ^ 26 :=
      (cmp hx (c := 0x3e50000000000000) (by norm_num) (by unfold wordAbs; norm_num)).1 c1
    have e : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) ^^^ wThSign =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)) := by
      rw [← sp64_xor_neg x, toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      rfl
    refine ⟨hx, e ▸ tanh_tiny_encl hx h26, fun h => ?_⟩
    rw [e]
    exact endsSF_zero x (mag_zero (neg_fin hx) (by rw [val_neg hx, h, neg_zero]))
  rw [ite_eq_right c1] at hn ⊢
  by_cases c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4034000000000000
  · rw [ite_eq_left c2] at hn ⊢
    have hx := fin (lt_trans c2 (by norm_num))
    have h26 : 1 / 2 ^ 26 ≤ |val x| := not_lt.1 fun c =>
      c1 ((cmp hx (c := 0x3e50000000000000) (by norm_num) (by unfold wordAbs; norm_num)).2 c)
    have h20 : |val x| < 20 :=
      (cmp hx (c := 0x4034000000000000) (by norm_num) (by unfold wordAbs; norm_num)).1 c2
    have h32 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fa0000000000000 ↔ |val x| < 1 / 32 :=
      cmp hx (by norm_num) (by unfold wordAbs; norm_num)
    refine ⟨hx, ?_, fun h => ?_⟩
    swap
    · rw [h, abs_zero] at h26
      exact absurd h26 (by norm_num)
    have fa := abs_fin hx
    have va := val_abs hx
    obtain ⟨σ, hσ, vx, sg⟩ := sign_spec hx va
    rw [show (0x8000000000000000#64 : BitVec 64) = wThSign from rfl] at sg
    have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> rw [h.2] <;> norm_num
    have htanh : Real.tanh (val x) = σ * Real.tanh (val (ExecFloat.Binary.abs x)) := by
      rw [vx]
      rcases hσ with h | h <;> rw [h.2]
      · rw [one_mul, one_mul]
      · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
    have a0 : 0 ≤ val (ExecFloat.Binary.abs x) := by rw [va]; exact abs_nonneg _
    have a20 : val (ExecFloat.Binary.abs x) < 20 := va ▸ h20
    obtain ⟨fy, vy⟩ := addM_spec m fa fa (by
      refine le_trans ?_ th_big
      rw [abs_of_nonneg (add_nonneg a0 a0)]
      exact le_trans (add_le_add a20.le a20.le) (by norm_num))
    rw [← two_mul, roundAtM_of_onGrid m (onGrid_two_mul (onGrid_val fa))] at vy
    have HZ := thEndTry_rule m (x := x) hσ1 sg
    revert hn
    change Right (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fa0000000000000 then _ else _) _
    split_ifs with c3
    · exact thSmallW_rule m fy vy
        (va ▸ le_trans (by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1 / 2 ^ 26) h26) (va ▸ (h32.1 c3).le)
        htanh HZ
    · exact thMidW_rule m fy vy (va ▸ not_lt.1 fun c => c3 (h32.2 c)) a20 htanh HZ
  rw [ite_eq_right c2] at hn ⊢
  by_cases c3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000
  swap
  · rw [ite_eq_right c3] at hn
    exact absurd (by decide +kernel : ExecFloat.Binary.isNaN nanB = true) hn
  rw [ite_eq_left c3]
  have hx := fin c3
  have a : 20 ≤ |val x| := not_lt.1 fun c =>
    c2 ((cmp hx (c := 0x4034000000000000) (by norm_num) (by unfold wordAbs; norm_num)).2 c)
  have t := tanh_ge19 (le_trans (by norm_num : (19 : ℝ) ≤ 20) a)
  obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
  refine ⟨hx, ?_, fun h => ?_⟩
  swap
  · rw [h, abs_zero] at a
    exact absurd a (by norm_num)
  split_ifs with c4
  · rw [abs_of_nonneg (s0 c4)] at t
    exact encl_one t.1 t.2
  · rw [abs_of_nonpos (s1 (not_lt.1 c4)), Real.tanh_neg] at t
    exact encl_farNeg (by linarith only [t.2]) (by linarith only [t.1])

def thTryIn : Mathri.TryIn where
  F := tanhIn
  onRun := TanhSpec64In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1DI.runM_nearest f
    change TanhSpec64In f.run ↔ TanhSpec64In (f.runM .nearest)
    rw [e]
  fn := thTryFn
  anyMode m f hf := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf
    have key (x : Binary64) (hx : ¬ Fin64 x) : (tanhIn.progs.orElse
        (tanhIn.progs.runM m thTryFn) f) x = f x := by
      refine ite_eq_left ?_
      by_contra c
      exact hx (thTryFn_spec m x c).1
    refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · change EnclX (ite _ (f x) (thTryFn.runM m x)).1 (ite _ (f x) (thTryFn.runM m x)).2 _
      split_ifs with c
      · exact h1 x hx
      · exact (thTryFn_spec m x c).2.1
    · rw [key _ (by decide +kernel)]; exact h2
    · rw [key _ (by decide +kernel)]; exact h3
    · rw [key x (nan_not_fin hx)]; exact h4 x hx
    · change ite _ (f x) (thTryFn.runM m x) = (x, x)
      split_ifs with c
      · exact h5 x hx h0
      · exact (thTryFn_spec m x c).2.2 h0
  theorem_ := "Mathri.Sinh.thTryIn"

end Mathri.Sinh
