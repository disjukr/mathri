/-
The faithful binary32 `sind`, `cosd` and `tand` with FMA, for the FMA ladder: the reduction
`Mathri.Special.Deg.dgRedF` and the FMA kernel of `sinf` (`Mathri.Sin.crKFmaM`, in
round-to-nearest), with the wrapper of `Mathri.Special.Deg.dgF`.

The value before the final rounding is within `200·2^-54·|f| + 2^-188` of `f` for `sind` and `cosd`,
and `2^-29·|f|` for `tand` (`dgValF_spec`): below half an ulp of binary32, which is all the faithful
promise needs (`dgFnF_spec`). The correctly rounded programs need the bounds of their TMD axioms and
stay without FMA.
-/
module

public import Mathri.Special.Deg.F32.Spec
public import Mathri.Tan.F32.P0.Err
public import Mathri.Tan.F32.P0.Fn
public import Mathri.Sin.F32.P0.AnyKerFma
import Mathri.IR.Mode
import Mathri.Tan.Quot

@[expose] public section

namespace Mathri.Special.Deg

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model and the program -/

/-- The value before the final rounding (`pfVal`), with the FMA kernel. -/
def pfValF (W : CRWords) : PiFn → Binary64 → BitVec 32 → Binary64
  | .sin, t, i => kerAt (crKFmaM .nearest) W t i
  | .cos, t, i => kerAt (crKFmaM .nearest) W t (i + 64#32)
  | .tan, t, i => tfQGM .nearest (crKFmaM .nearest) W t i

/-- The value of the positive path on `a`. -/
def dgValF (W : CRWords) (fn : PiFn) (a : Binary32) : Binary64 :=
  pfValF W fn (dgRedF a).1 (pfIdx (dgRedF a).2)

/-- `pfValF` in MathriIR, with the index at variable 0 and `t` at variable 1. -/
def pfValFIR {Γ : List Ty} (W : CRWords) : PiFn → Exp (.u32 :: .f64 :: Γ) .f64
  | .sin => crKerFmaIR W
  | .cos => .note (.rem "cos(pi*a) is the sine a quarter turn on: index + 64.") <|
      .let_ "t" (v# 1) (.let_ "ic" (.iadd (v# 1) (.word 64#32)) (crKerFmaIR W))
  | .tan => tfQIRG KerImpl.fma W

theorem pfValFIR_eval {Γ : List Ty} (pool : Nat → Binary32) (W : CRWords) (fn : PiFn)
    (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (pfValFIR W fn).evalP pool (.cons i (.cons t ρ)) = pfValF W fn t i := by
  have h : ∀ {Δ : List Ty} (j : BitVec 32) (s : Binary64) (σ : Env Δ),
      (crKerFmaIR W).evalM .nearest pool (.cons j (.cons s σ)) =
        kerAt (crKFmaM .nearest) W s j := fun j s σ => KerImpl.fma.evalM .nearest W _ pool j s σ
  rw [← Exp.evalM_nearest]
  cases fn with
  | sin => exact h i t ρ
  | cos => simp only [pfValFIR, pfValF, Exp.evalM, Env.get, h]
  | tan => simp only [pfValFIR, pfValF, tfQIRG, tfQGM, Exp.evalM, Env.get, KerImpl.fma, h]

/-- `dgRF` of the binary32 at variable 0. -/
def dgRFIR {Γ : List Ty} : Exp (.f32 :: Γ) .f64 :=
  .let_ "" (.ext (v# 0))
  (.let_ "" (.fma64 (.sub64 (.fma64 (v# 0) (.f64 wI360) (.f64 wC)) (.f64 wC)) (.f64 wM360) (v# 0))
    (.ite (.ult (.bits (v# 2)) (.word 0x4e800000#32)) (v# 1) (v# 0)))

theorem dgRFIR_eval {Γ : List Ty} (a : Binary32) (ρ : Env Γ) :
    dgRFIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = dgRF a := by
  simp only [dgRFIR, Exp.evalP, Env.get, decide_eq_true_eq]; rfl

/-- The reduction of the binary32 at variable 0, passing `[y, kf, r, a, …]` to `k`. -/
def dgYFIR {Γ : List Ty} {s : Ty} (k : Exp (.f64 :: .f64 :: .f64 :: .f32 :: Γ) s) :
    Exp (.f32 :: Γ) s :=
  .let_ "" dgRFIR
  (.let_ "" (.fma64 (v# 0) (.f64 wKD) (.f64 wC))
  (.let_ "" (.fma64 (.sub64 (v# 0) (.f64 wC)) (.f64 wM45) (.mul64 (v# 1) (.f64 w32))) k))

theorem dgYFIR_eval {Γ : List Ty} {s : Ty} (k : Exp (.f64 :: .f64 :: .f64 :: .f32 :: Γ) s)
    (a : Binary32) (ρ : Env Γ) :
    (dgYFIR k).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      k.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (dgYF (dgRF a)).1 (.cons (dgYF (dgRF a)).2 (.cons (dgRF a) (.cons a ρ)))) := by
  simp only [dgYFIR, Exp.evalP, Env.get, dgRFIR_eval]; rfl

/-- The value before the final rounding, in the context `[aw, ux, x]`. -/
def dgValFIR (W : CRWords) (fn : PiFn) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ "" (.ofBits (v# 0))
  (dgYFIR (.let_ "" (.div64 (v# 0) (.f64 w45)) (.let_ "" (.trunc (.bits64 (v# 2))) (pfValFIR W fn))))

theorem dgValFIR_eval (W : CRWords) (fn : PiFn) (aw ux : BitVec 32) (x : Binary32) :
    (dgValFIR W fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons aw (.cons ux (.cons x .nil))) =
      dgValF W fn (ExecFloat.Binary.ofNatBits aw.toNat) := by
  simp only [dgValFIR, Exp.evalP, Env.get, dgYFIR_eval, pfValFIR_eval]; rfl

/-- The function an instance names. -/
def dgFnF (W : CRWords) (fn : PiFn) (name : String) : Fn1 :=
  ⟨name, dgIRG (dgValFIR W fn) fn (pfEx []) .empty⟩

theorem dgFnF_run (W : CRWords) (fn : PiFn) (name : String) (x : Binary32) :
    (dgFnF W fn name).run x = dgFG (dgValF W fn) fn (pfEx []) x :=
  dgIRG_run (V := dgValF W fn) (dgValFIR_eval W fn) fn _ name _ x

/-! ## The error -/

/-- The quotient of two values with relative errors `2^-31`, rounded to binary64. -/
private theorem td_rel {s c : Binary64} {S C : ℝ} (fs : Fin64 s) (fc : Fin64 c)
    (hS1 : |S| ≤ 1) (hC : 1 / 2 ^ 25 ≤ |C|) (hT : 1 / 2 ^ 156 ≤ |S / C|)
    (hs : |val s - S| ≤ 1 / 2 ^ 31 * |S|) (hc : |val c - C| ≤ 1 / 2 ^ 31 * |C|) :
    Fin64 (s / c) ∧ |val (s / c) - S / C| ≤ 1 / 2 ^ 29 * |S / C| := by
  have hC0 : 0 < |C| := lt_of_lt_of_le (by norm_num) hC
  have hCne : C ≠ 0 := abs_pos.1 hC0
  have hc1 : (1 - 1 / 2 ^ 31) * |C| ≤ |val c| := by
    have := abs_sub_abs_le_abs_sub C (val c); rw [abs_sub_comm] at this
    linarith only [this, hc]
  have hc26 : 1 / 2 ^ 26 ≤ |val c| := by linarith only [hc1, hC]
  have hc0 : val c ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hc26)
  have hs2 : |val s| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val s) S; linarith only [this, hs, hS1]
  have hQ : |val s / val c| ≤ 2 ^ 27 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hc26)]
    linarith only [hs2, hc26]
  have fq : Fin64 (s / c) := div_fin fs fc hc0 (hQ.trans (by norm_num))
  refine ⟨fq, ?_⟩
  set T := S / C with hTd
  -- the quotient of the values
  have hd : |val s / val c - T| ≤ 1 / 2 ^ 30 * (1 + 1 / 2 ^ 20) * |T| := by
    have e : (val s / val c - T) * val c = (val s - S) - T * (val c - C) := by
      rw [hTd]; field_simp; ring
    have h1 : |val s / val c - T| * |val c| ≤ 2 / 2 ^ 31 * |T| * |C| := by
      rw [← abs_mul, e]
      refine (abs_sub _ _).trans ?_
      have hST : |S| = |T| * |C| := by rw [hTd, abs_div]; field_simp
      have h2 := mul_le_mul_of_nonneg_left hc (abs_nonneg T)
      rw [← abs_mul] at h2
      rw [hST] at hs
      linarith only [hs, h2]
    have h3 : |val s / val c - T| * ((1 - 1 / 2 ^ 31) * |C|) ≤ 2 / 2 ^ 31 * |T| * |C| :=
      (mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)).trans h1
    have h4 : |val s / val c - T| * (1 - 1 / 2 ^ 31) ≤ 2 / 2 ^ 31 * |T| := by
      refine le_of_mul_le_mul_right ?_ hC0
      rw [mul_assoc]; exact h3
    linarith only [h4, abs_nonneg T, abs_nonneg (val s / val c - T)]
  have eq := roundAt_err (val s / val c)
  rw [← div_val fc fq] at eq
  have hsc : |val s / val c| ≤ |T| + |val s / val c - T| := by
    have := abs_sub_abs_le_abs_sub (val s / val c) T; linarith only [this]
  have := abs_add_le (val (s / c) - val s / val c) (val s / val c - T)
  rw [show val (s / c) - val s / val c + (val s / val c - T) = val (s / c) - T by ring] at this
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  rw [hu] at eq
  linarith only [this, eq, hsc, hd, hη, hT]

/-- The bound of the value with FMA. -/
noncomputable def difFB (fn : PiFn) (R : ℝ) : ℝ :=
  match fn with
  | .tan => 1 / 2 ^ 29 * |R|
  | _ => 200 / 2 ^ 54 * |R| + 1 / 2 ^ 188

private theorem tiny_absF : 3 * (Real.pi / 128 * (1 / 2 ^ 200)) + 1 / 2 ^ 189 ≤ 1 / 2 ^ 188 := by
  linarith only [Real.pi_lt_four]

private theorem degF_red_arg {A : ℝ} {K : ℤ} : Real.pi * A * (128 / Real.pi) - K = 128 * A - K := by
  have := Real.pi_pos.ne'
  field_simp

set_option maxHeartbeats 1000000 in
/-- **The value before the final rounding** is within `difFB` of the exact value: for `tan` where
`|cos(πA)| ≥ 2^-25` and `|tan(πA)| ≥ 2^-156`. -/
theorem pfValF_spec {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn) {A : ℝ} {K : ℤ}
    {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t)
    (htv : |val t - (128 * A - K)| ≤ u * |128 * A - K| + 1 / 2 ^ 200)
    (hT : |128 * A - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (hlow : fn = .tan → 1 / 2 ^ 156 ≤ |Real.sin (Real.pi * A)| * |Real.cos (Real.pi * A)| ∧
      1 / 2 ^ 25 ≤ |Real.cos (Real.pi * A)|) :
    Fin64 (pfValF W fn t i) ∧ |val (pfValF W fn t i) - pifR fn A| ≤ difFB fn (pifR fn A) := by
  obtain ⟨hP, ⟨hard, hW⟩, hencl, hoc, hos⟩ := hI
  have hT' : |Real.pi * A * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20 := by
    rw [degF_red_arg]; exact hT
  have htT : |val t - (Real.pi * A * (128 / Real.pi) - K)| ≤
      4 * u * |Real.pi * A * (128 / Real.pi) - K| + 1 / 2 ^ 200 := by
    rw [degF_red_arg]; refine htv.trans ?_
    have h0 : (0 : ℝ) ≤ u := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [h0]) (abs_nonneg _)) le_rfl
  have hKR : KRoundOK (crKFmaM .nearest) (1 / 2 ^ 189) := KerImpl.fma.round .nearest
  obtain ⟨fs, es⟩ := anyKerM_spec hKR hP hW hencl hoc hos (x := Real.pi * A) hi ht
    (by norm_num) (by norm_num) hT' htT
  have hi' : (i + 64#32).toNat % 256 = ((K + 64) % 256).toNat := by
    rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]
    have := i.isLt
    have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have h2 := Int.emod_nonneg (K + 64) (by norm_num : (256 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (K + 64) (by norm_num : (0 : ℤ) < 256)
    omega
  have eT : (Real.pi * A + Real.pi / 2) * (128 / Real.pi) - ((K + 64 : ℤ) : ℝ) =
      Real.pi * A * (128 / Real.pi) - K := by
    have := Real.pi_pos.ne'
    push_cast; field_simp; ring
  obtain ⟨fc, ec⟩ := anyKerM_spec hKR hP hW hencl hoc hos (x := Real.pi * A + Real.pi / 2) hi' ht
    (δ := 1 / 2 ^ 200) (by norm_num) (by norm_num) (by rw [eT]; exact hT') (by rw [eT]; exact htT)
  rw [Real.sin_add_pi_div_two] at ec
  have es' := es.trans (show _ ≤ 200 / 2 ^ 54 * |Real.sin (Real.pi * A)| + 1 / 2 ^ 188 by
    rw [add_assoc]; exact add_le_add le_rfl tiny_absF)
  have ec' := ec.trans (show _ ≤ 200 / 2 ^ 54 * |Real.cos (Real.pi * A)| + 1 / 2 ^ 188 by
    rw [add_assoc]; exact add_le_add le_rfl tiny_absF)
  cases fn with
  | sin => exact ⟨fs, es'⟩
  | cos => exact ⟨fc, ec'⟩
  | tan =>
    obtain ⟨hSC, hC⟩ := hlow rfl
    have hS1 := Real.abs_sin_le_one (Real.pi * A)
    have hC1 := Real.abs_cos_le_one (Real.pi * A)
    have hS : 1 / 2 ^ 156 ≤ |Real.sin (Real.pi * A)| :=
      hSC.trans (mul_le_of_le_one_right (abs_nonneg _) hC1)
    have hrel : ∀ R v : ℝ, 1 / 2 ^ 156 ≤ |R| → |v - R| ≤ 200 / 2 ^ 54 * |R| + 1 / 2 ^ 188 →
        |v - R| ≤ 1 / 2 ^ 31 * |R| := fun R v hR hv => by linarith only [hR, hv]
    have hC' : 1 / 2 ^ 156 ≤ |Real.cos (Real.pi * A)| := le_trans (by norm_num) hC
    have hTlow : 1 / 2 ^ 156 ≤ |Real.sin (Real.pi * A) / Real.cos (Real.pi * A)| := by
      rw [abs_div, le_div_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
      have := mul_le_mul_of_nonneg_left hC1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 156)
      linarith only [this, hS]
    show Fin64 (tfQGM .nearest (crKFmaM .nearest) W t i) ∧ |_ - Real.tan (Real.pi * A)| ≤
      1 / 2 ^ 29 * |Real.tan (Real.pi * A)|
    rw [Real.tan_eq_sin_div_cos]
    exact td_rel fs fc hS1 hC hTlow (hrel _ _ hS es') (hrel _ _ hC' ec')

/-- `difFB` is below half an ulp. -/
private theorem bnd_scF {R : ℝ} (hR : R ≠ 0) (h1 : |R| ≤ 1) :
    200 / 2 ^ 54 * |R| + 1 / 2 ^ 188 ≤ F32.ulp R / 2 ∧ |R| ≤ 2 ^ 25 ∧
      200 / 2 ^ 54 * |R| + 1 / 2 ^ 188 ≤ 1 := by
  have u1 := ulp_ge_min hR
  have u2 := F32.ulp_ge R
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at u1
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u2
  have h0 := abs_nonneg R
  exact ⟨by linarith only [u1, u2, h0], by linarith only [h1], by linarith only [h1]⟩

/-- **The value of the positive path** at `0 ≤ a < 2^39` off the zeros and poles. -/
theorem dgValF_spec {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn) {a : Binary32}
    (ha : F32.Fin32 a) (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a)
    (h39 : F32.val a < 2 ^ 39) (hns : ¬ difSpecial fn (F32.val a)) :
    Fin64 (dgValF W fn a) ∧
      |val (dgValF W fn a) - pifR fn (F32.val a / 180)| ≤
        F32.ulp (pifR fn (F32.val a / 180)) / 2 ∧
      |val (dgValF W fn a)| ≤ 2 ^ (127 : ℤ) := by
  obtain ⟨K, hidx, hft, htv, hT, -⟩ := dgRedF_spec ha hw h0 h39
  have hg := F32.onGrid_val ha
  set X := F32.val a with hX
  have hlow : fn = .tan → _ := fun hf => deg_lower hg h0 (fun n h => hns (by subst hf; exact ⟨n, h⟩))
  obtain ⟨hvf, hvb⟩ := pfValF_spec hI fn hidx hft htv hT hlow
  change Fin64 (dgValF W fn a) at hvf
  change |val (dgValF W fn a) - _| ≤ _ at hvb
  set v := dgValF W fn a
  have hns' : ¬ pifSpecial fn (X / 180) := fun h => hns ((difSpecial_iff fn X).1 h)
  have hB : difFB fn (pifR fn (X / 180)) ≤ F32.ulp (pifR fn (X / 180)) / 2 ∧
      |pifR fn (X / 180)| ≤ 2 ^ 25 ∧ difFB fn (pifR fn (X / 180)) ≤ 1 := by
    cases fn with
    | sin => exact bnd_scF (sin_pi_ne_zero (fun n h => hns' ⟨n, h⟩)) (Real.abs_sin_le_one _)
    | cos => exact bnd_scF (cos_pi_ne_zero (fun n h => hns' ⟨n, h⟩)) (Real.abs_cos_le_one _)
    | tan =>
      obtain ⟨hSC, hC25⟩ := hlow rfl
      have hC1 := Real.abs_cos_le_one (Real.pi * (X / 180))
      have hS1 := Real.abs_sin_le_one (Real.pi * (X / 180))
      change 1 / 2 ^ 29 * |Real.tan _| ≤ F32.ulp (Real.tan _) / 2 ∧ |Real.tan _| ≤ 2 ^ 25 ∧
        1 / 2 ^ 29 * |Real.tan _| ≤ 1
      rw [Real.tan_eq_sin_div_cos]
      set T := Real.sin (Real.pi * (X / 180)) / Real.cos (Real.pi * (X / 180)) with hTd
      have hC0 : 0 < |Real.cos (Real.pi * (X / 180))| := lt_of_lt_of_le (by norm_num) hC25
      have hTb : |T| ≤ 2 ^ 25 := by
        rw [hTd, abs_div, div_le_iff₀ hC0]; linarith only [hS1, hC25]
      have u' := F32.half_ulp_rel T
      rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at u'
      have := abs_nonneg T
      exact ⟨by linarith only [u', this], hTb, by linarith only [hTb]⟩
  obtain ⟨hBu, hR, hB1⟩ := hB
  refine ⟨hvf, hvb.trans hBu, ?_⟩
  have h1 := abs_sub_abs_le_abs_sub (val v) (pifR fn (X / 180))
  have : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by
    rw [show (2 : ℝ) ^ 26 = 2 ^ (26 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  linarith only [h1, hvb, hR, hB1, this]

/-! ## The promise -/

/-- **At a multiple `a = 45m`** the positive path gives the word that `pfExact` lists. -/
private theorem dgPosF_grid {P : CRTab} {W : CRWords} {fn : PiFn} (h : DgOK P W fn [] (some 0))
    (hz : ([0, 2 ^ 63].all fun z => pfExact.all fun e => ExecFloat.Binary.toNatBits
      (rndF (pfValF W e.1 (ExecFloat.Binary.ofNatBits z) (BitVec.ofNat 32 e.2.1))) == e.2.2) = true)
    {a : Binary32} (ha : F32.Fin32 a) (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39) {m : ℤ} (hm : F32.val a = 45 * m) {w : ℕ}
    (hmem : (fn, (32 * m % 256).toNat, w) ∈ pfExact) :
    ExecFloat.Binary.toNatBits (rndF (dgValF W fn a)) = w := by
  obtain ⟨K, hidx, hft, -, hT, ht0⟩ := dgRedF_spec ha hw h0 h39
  have e : 128 * (F32.val a / 180) = ((32 * m : ℤ) : ℝ) := by rw [hm]; push_cast; ring
  have hK : K = 32 * m := by
    rw [e, show ((32 * m : ℤ) : ℝ) - K = ((32 * m - K : ℤ) : ℝ) by push_cast; ring] at hT
    have h1 : ((|32 * m - K| : ℤ) : ℝ) < 1 := by
      rw [Int.cast_abs]; exact lt_of_le_of_lt hT (by norm_num)
    have h2 : |32 * m - K| < 1 := by exact_mod_cast h1
    have := abs_lt.1 h2
    omega
  subst hK
  have hv0 := ht0 e
  have hmod : ∀ (t : Binary64) (i : BitVec 32),
      pfValF W fn t i = pfValF W fn t (BitVec.ofNat 32 (i.toNat % 256)) := by
    intro t i
    have h1 : (BitVec.ofNat 32 (i.toNat % 256)).toNat = i.toNat % 256 := by
      rw [BitVec.toNat_ofNat]; have := i.isLt; omega
    have h2 : (BitVec.ofNat 32 (i.toNat % 256) + 64#32).toNat % 256 = (i + 64#32).toNat % 256 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, h1]; have := i.isLt
      simp only [show (64#32).toNat = 64 from rfl]; omega
    cases fn <;> simp only [pfValF, tfQGM, kerAt, h.sn, h.cs, h1, h2, Nat.mod_mod]
  unfold dgValF
  rw [hmod, hidx]
  have key : ∀ z ∈ [0, 2 ^ 63], ExecFloat.Binary.toNatBits
      (rndF (pfValF W fn (ExecFloat.Binary.ofNatBits z) (BitVec.ofNat 32 (32 * m % 256).toNat))) =
        w := by
    intro z hz'
    exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 hz z hz') (fn, _, w) hmem)
  rcases eq_zero_word hft hv0 with e | e <;> rw [e]
  · exact key 0 (by simp)
  · exact key (2 ^ 63) (by simp)

/-- **The promise of the faithful programs with FMA** (`DegSpec32`). -/
theorem dgFnF_spec {P : CRTab} {W : CRWords} {fn : PiFn} (h : DgOK P W fn [] (some 0))
    (hz : ([0, 2 ^ 63].all fun z => pfExact.all fun e => ExecFloat.Binary.toNatBits
      (rndF (pfValF W e.1 (ExecFloat.Binary.ofNatBits z) (BitVec.ofNat 32 e.2.1))) == e.2.2) = true)
    (name : String) : DegSpec32 fn (dgFnF W fn name).run (some 0) := by
  refine dgFG_spec (V := dgValF W fn) (ex := pfEx []) ⟨?_, ?_⟩ (dgFnF_run W fn name)
  · intro a ha hw h0 h39 hns
    obtain ⟨hvf, hvb, hv2⟩ := dgValF_spec h.inst fn ha hw h0.le h39 hns
    obtain ⟨hdf, hdv⟩ := rnd_spec hvf hv2
    show Acc32 (some 0) (rndF (dgValF W fn a)) _
    refine ⟨hdf, ?_⟩
    show _ ≤ (2 : ℝ) ^ (0 : ℤ) * _
    rw [zpow_zero, one_mul, hdv]; exact F32.faithful hvb
  · intro a ha hw h0 h39 m hm w hmem
    exact dgPosF_grid h hz ha hw h0 h39 hm hmem

end Mathri.Special.Deg
