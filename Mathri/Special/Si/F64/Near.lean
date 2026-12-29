/-
The binary64 `si` for `|x| < 1/4` (docs/si.md): `Si(x) = x + x·r`, `r = x²·q(x²)`, `q(z) = -1/18 + z/600 - …` (`nearF`, `near_spec`).
-/
module

public import Mathri.Special.Real.SinInt
public import Mathri.Erf.F64.Row.Ker
public import Mathri.F64.EFT
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.Real.ListPoly

@[expose] public section

namespace Mathri.Special.Si.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.SinInt Mathri.Special.Expint FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `r = x²·q(x²)`: the coefficients are `(-1)^k/((2k+1)·(2k+1)!)`, rounded, from `k = 1` on. -/
def rOps : List SL.Op := sl% [x] {
  z := x * x;
  z2 := z * z;
  z4 := z2 * z2;
  p0 := fma(z, 0x3f5b4e81b4e81b4f, 0xbfac71c71c71c71c);
  p1 := fma(z, 0x3e948c5892f7cd83, 0xbefdb8b6f9266dd5);
  p2 := fma(z, 0x3dab2a2edd1e100c, 0xbe2390327a26bdbd);
  b0 := fma(z2, p1, p0);
  q := fma(z4, p2, b0);
  r := z * q; }

/-- The same without FMA. -/
def rOpsN : List SL.Op := sl% [x] {
  z := x * x;
  z2 := z * z;
  z4 := z2 * z2;
  m0 := z * 0x3f5b4e81b4e81b4f;
  p0 := m0 + 0xbfac71c71c71c71c;
  m1 := z * 0x3e948c5892f7cd83;
  p1 := m1 + 0xbefdb8b6f9266dd5;
  m2 := z * 0x3dab2a2edd1e100c;
  p2 := m2 + 0xbe2390327a26bdbd;
  n0 := z2 * p1;
  b0 := n0 + p0;
  n1 := z4 * p2;
  q := n1 + b0;
  r := z * q; }

/-- `r`. -/
def rF (b : Bool) (x : Binary64) : Binary64 :=
  (SL.run (if b then rOps else rOpsN) [x]).getD 0 (SL.word 0)

/-- `Si(x)`. -/
def nearF (b : Bool) (x : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma x (rF b x) x else x + x * rF b x

/-- `nearF`, on `[x, …]`. -/
def nearIR (b : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "r" (if b then SL.compile (Γ := Γ) rOps 1 (SL.varIR (SL.after rOps 1) 0)
    else SL.compile (Γ := Γ) rOpsN 1 (SL.varIR (SL.after rOpsN 1) 0)) <|
  if b then .fma64 (v# 1) (v# 0) (v# 1) else .add64 (v# 1) (.mul64 (v# 1) (v# 0))

theorem nearIR_eval (b : Bool) {Γ : List Ty} (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (nearIR b).evalP pool (.cons x ρ) = nearF b x := by
  cases b
  · have h := (SL.compile_eval pool rOpsN 1 _ (Γ := Γ) (.cons x ρ)).trans (SL.varIR_run pool rOpsN 1 0 _)
    show x + x * _ = _
    exact congrArg (fun r => x + x * r) h
  · have h := (SL.compile_eval pool rOps 1 _ (Γ := Γ) (.cons x ρ)).trans (SL.varIR_run pool rOps 1 0 _)
    show ExecFloat.Binary.fma x _ x = _
    exact congrArg (fun r => ExecFloat.Binary.fma x r x) h

/-! ## The polynomial -/

/-- The polynomial of the words. -/
noncomputable def qW (x : ℝ) : ℝ :=
  x * x * (x * x) * (x * x * (x * x)) * (x * x * wv 0x3dab2a2edd1e100c + wv 0xbe2390327a26bdbd) +
    (x * x * (x * x) * (x * x * wv 0x3e948c5892f7cd83 + wv 0xbefdb8b6f9266dd5) + (x * x * wv 0x3f5b4e81b4e81b4f + wv 0xbfac71c71c71c71c))

private theorem ideal (x : Binary64) (X : ℝ) : (SL.irun rOps [x] [X]).getD 0 0 = X * X * qW X := rfl

private theorem idealN (x : Binary64) (X : ℝ) : (SL.irun rOpsN [x] [X]).getD 0 0 = X * X * qW X := rfl

private theorem wv_of {w : ℕ} {q : ℚ} (h : decodes w q = true) : wv w = q := (of_decodes h).2

/-- The terms of the series. -/
private noncomputable def siS (x : ℝ) : ℝ := ∑ k ∈ Finset.range 7, (-1) ^ k * (x ^ (2 * k + 1) / ((2 * k + 1) * (2 * k + 1).factorial))

/-- `Si` is odd. -/
theorem siR_neg (x : ℝ) : siR (-x) = -siR x := by
  unfold siR
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun t : ℝ => Real.sin t / t
  simp only [Real.sin_neg, neg_div_neg_eq, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

/-- The series. -/
private theorem ser {x : ℝ} (hx : |x| ≤ 1 / 4) : |siS x - siR x| ≤ 1 / 2 ^ 60 * |x| := by
  have he : ((1 / 4 : ℝ)) ^ 13 / (13 + 1).factorial * Real.exp (1 / 4) ≤ 1 / 2 ^ 60 := by
    have h1 : Real.exp (1 / 4) ≤ 3 := (Real.exp_le_exp.2 (by norm_num)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 4 → |siS y - siR y| ≤ 1 / 2 ^ 60 * y := by
    intro y h0 h1
    have k1 := tr_series false (n := 13) he h0 h1
    have e : siS y - siR y = -(trR false y - (if false then Real.eulerMascheroniConstant + Real.log y else 0) -
        ∑ k ∈ Finset.range 13, (trC false (k + 1) : ℝ) * (binC k * y ^ (k + 1))) := by
      unfold siS trR
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, binC, Nat.factorial, trC]
      norm_num
      ring
    rw [e, abs_neg]; exact k1
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx ⊢; exact key x h0 hx
  · rw [abs_of_nonpos h0] at hx ⊢
    have := key (-x) (neg_nonneg.2 h0) hx
    rw [siR_neg, ← abs_neg] at this
    refine le_of_eq_of_le ?_ this
    congr 1
    unfold siS
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring

/-- `x + x·x²·q(x²)` against `Si`. -/
private theorem r_near {x : ℝ} (hx : |x| ≤ 1 / 4) : |x + x * (x * x * qW x) - siR x| ≤ 1 / 2 ^ 59 * |x| := by
  have hs := ser hx
  have hx' : |x| ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; exact hx
  have h := Mathri.Real.abs_pv_le hx' [0, 0, -2001599834386887 / 36028797018963968 - -1 / 18, 0, 7686143364045647 / 4611686018427387904 - 1 / 600, 0, -8365870328212949 / 295147905179352825856 - -1 / 35280, 0, 5783811584937347 / 18889465931478580854784 - 1 / 3265920, 0, -5506571029626301 / 2417851639229258349412352 - -1 / 439084800, 0, 1911551284446211 / 154742504910672534362390528 - 1 / 80951270400, 0]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 2 ^ 61 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  rw [show x + x * (x * x * qW x) - siR x = (x + x * (x * x * qW x) - siS x) +
    (siS x - siR x) by ring]
  refine (abs_add_le _ _).trans ?_
  have h3 : |x + x * (x * x * qW x) - siS x| ≤ 1 / 2 ^ 61 * |x| := by
    have h4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg x)
    rw [← abs_mul] at h4
    unfold qW
    rw [wv_of (w := 0xbfac71c71c71c71c) (q := -2001599834386887 / 36028797018963968) (by decide +kernel),
    wv_of (w := 0x3f5b4e81b4e81b4f) (q := 7686143364045647 / 4611686018427387904) (by decide +kernel),
    wv_of (w := 0xbefdb8b6f9266dd5) (q := -8365870328212949 / 295147905179352825856) (by decide +kernel),
    wv_of (w := 0x3e948c5892f7cd83) (q := 5783811584937347 / 18889465931478580854784) (by decide +kernel),
    wv_of (w := 0xbe2390327a26bdbd) (q := -5506571029626301 / 2417851639229258349412352) (by decide +kernel),
    wv_of (w := 0x3dab2a2edd1e100c) (q := 1911551284446211 / 154742504910672534362390528) (by decide +kernel)]
    unfold siS
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast at h4 ⊢
    refine le_of_eq_of_le ?_ h4
    congr 1; ring
  have := abs_nonneg x
  norm_num at h3 hs ⊢; linarith only [h3, hs, this]

/-! ## The rounding errors -/

/-- `ρ = 1`. -/
def nCfg : SL.Cfg := ⟨2 ^ 256, 0⟩

private theorem nCfg_ok : nCfg.Ok 1 :=
  ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold nCfg; push_cast; norm_num, .inr (by simp [nCfg])⟩

/-- The bounds of `x`. -/
def avX : SL.AV := ⟨2 ^ 254, 0, 0, 0, 1074⟩

/-- The check: the error of `r` is below `1/2^58`. -/
def tOK (ops : List SL.Op) : Bool :=
  match SL.absRun nCfg ops [avX] with
  | some (t :: _) => decide (t.p = 0 ∧ t.e ≤ 4 * 2 ^ 196)
  | _ => false

private theorem tOK_all : tOK rOps = true ∧ tOK rOpsN = true := by decide +kernel

private theorem t_run {ops : List SL.Op} (h : tOK ops = true) {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 1 / 4) :
    Fin64 ((SL.run ops [x]).getD 0 (SL.word 0)) ∧
      |val ((SL.run ops [x]).getD 0 (SL.word 0)) - (SL.irun ops [x] [val x]).getD 0 0| ≤ 1 / 2 ^ 58 := by
  unfold tOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i t rs hr
  obtain ⟨hp, he⟩ := of_decide_eq_true h
  have gx : avX.Good 1 x (val x) := by
    refine ⟨fx, ?_, by simp [avX, mul_nonneg (abs_nonneg _) SL.S_pos.le], by simp [avX], fun h => absurd h (lt_irrefl _)⟩
    rw [SL.S_eq, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
    unfold avX; push_cast; norm_num at this ⊢; linarith only [this]
  have g := SL.absRun_last nCfg_ok (as := [avX]) (xs := [x]) (Xs := [val x]) ⟨gx, trivial⟩ hr
  refine ⟨g.1, ?_⟩
  have := g.2.e
  rw [hp, pow_zero, mul_one, SL.S_eq] at this
  have he' : (t.e : ℝ) ≤ 4 * 2 ^ 196 := by exact_mod_cast he
  have h2 := this.trans he'
  rw [← le_div_iff₀ (by positivity)] at h2
  exact h2.trans (le_of_eq (by norm_num))


/-- `r`. -/
private theorem rF_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 1 / 4) :
    Fin64 (rF b x) ∧ |val (rF b x) - val x * val x * qW (val x)| ≤ 1 / 2 ^ 58 := by
  cases b
  · obtain ⟨f, e⟩ := t_run tOK_all.2 fx hx
    rw [idealN] at e; exact ⟨f, e⟩
  · obtain ⟨f, e⟩ := t_run tOK_all.1 fx hx
    rw [ideal] at e; exact ⟨f, e⟩

/-- `|Si(x)| ≥ 7/8·|x|`. -/
private theorem abs_si {x : ℝ} (hx : |x| ≤ 1 / 4) : 7 / 8 * |x| ≤ |siR x| := by
  have h1 := ser hx
  have h2 : |x - siS x| ≤ 1 / 16 * |x| := by
    have hx' : |x| ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; exact hx
    have h := Mathri.Real.abs_pv_le hx' [0, 0, 1 / 18, 0, -1 / 600, 0, 1 / 35280, 0, -1 / 3265920, 0, 1 / 439084800, 0, -1 / 80951270400, 0]
    have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 16 : ℚ) by decide +kernel))
    simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
    have h4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg x)
    rw [← abs_mul] at h4
    push_cast at h4 ⊢
    refine le_of_eq_of_le ?_ h4
    unfold siS
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    congr 1; push_cast; ring
  have t1 := abs_sub_abs_le_abs_sub x (siR x)
  have t2 := abs_add_le (x - siS x) (siS x - siR x)
  rw [sub_add_sub_cancel] at t2
  have := abs_nonneg x
  norm_num at h1 h2 t2 ⊢; linarith only [h1, h2, t1, t2, this]

/-- **`Si` near `0`.** -/
theorem near_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 1 / 4) :
    Fin64 (nearF b x) ∧ |val (nearF b x) - siR (val x)| ≤ ulp (siR (val x)) := by
  obtain ⟨fr, er⟩ := rF_spec b fx hx
  have hq := r_near hx
  have hu := ulp_ge (siR (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hs := abs_si hx
  have x0 := abs_nonneg (val x)
  set r := val (rF b x)
  -- `x·r` against `x·x²·q(x²)`
  have e1 : |val x * r + val x - siR (val x)| ≤ 1 / 2 ^ 57 * |val x| := by
    have h1 := mul_le_mul_of_nonneg_left er x0
    rw [← abs_mul] at h1
    rw [show val x * r + val x - siR (val x) = val x * (r - val x * val x * qW (val x)) +
      (val x + val x * (val x * val x * qW (val x)) - siR (val x)) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at h1 hq ⊢; linarith only [h1, hq, x0]
  -- `r` is about `x²/18`
  have hr : |r| ≤ 1 / 2 ^ 57 + |val x| ^ 2 := by
    have q1 : |qW (val x)| ≤ 1 := by
      have hx' : |val x| ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; exact hx
      have h := Mathri.Real.abs_pv_le hx' [-2001599834386887 / 36028797018963968, 0, 7686143364045647 / 4611686018427387904, 0, -8365870328212949 / 295147905179352825856, 0, 5783811584937347 / 18889465931478580854784, 0, -5506571029626301 / 2417851639229258349412352, 0, 1911551284446211 / 154742504910672534362390528, 0]
      have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 : ℚ) by decide +kernel))
      simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
      unfold qW
      rw [wv_of (w := 0xbfac71c71c71c71c) (q := -2001599834386887 / 36028797018963968) (by decide +kernel),
    wv_of (w := 0x3f5b4e81b4e81b4f) (q := 7686143364045647 / 4611686018427387904) (by decide +kernel),
    wv_of (w := 0xbefdb8b6f9266dd5) (q := -8365870328212949 / 295147905179352825856) (by decide +kernel),
    wv_of (w := 0x3e948c5892f7cd83) (q := 5783811584937347 / 18889465931478580854784) (by decide +kernel),
    wv_of (w := 0xbe2390327a26bdbd) (q := -5506571029626301 / 2417851639229258349412352) (by decide +kernel),
    wv_of (w := 0x3dab2a2edd1e100c) (q := 1911551284446211 / 154742504910672534362390528) (by decide +kernel)]
      push_cast at h2 ⊢
      refine le_of_eq_of_le ?_ h2
      congr 1; ring
    have h1 := abs_le_of_sub er
    have h2 : |val x * val x * qW (val x)| ≤ |val x| ^ 2 := by
      rw [abs_mul, abs_mul, ← sq]
      exact mul_le_of_le_one_right (by positivity) q1
    have h3 : (1 : ℝ) / 2 ^ 58 ≤ 1 / 2 ^ 57 := by norm_num
    linarith only [h1, h2, h3]
  have r1 : |r| ≤ 1 / 8 := by
    have := pow_le_pow_left₀ x0 hx 2
    norm_num at this hr ⊢; linarith only [this, hr]
  have xr : |val x * r| ≤ |val x| / 8 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left r1 x0; linarith only [this]
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have b1 : |val x * r + val x| ≤ 1 := by
    have := abs_add_le (val x * r) (val x); linarith only [this, xr, hx]
  cases b
  · obtain ⟨f1, v1⟩ := mul_ok fx fr (xr.trans (by linarith only [hx, x0]))
    have e2 : |val (x * rF false x) - val x * r| ≤ 1 / 2 ^ 55 * |val x| := by
      rw [v1]
      rcases le_total (1 / 2 ^ 500 : ℝ) |val x| with h | h
      · have := roundAt_err (val x * r)
        have h2 : η ≤ 1 / 2 ^ 57 * |val x| := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
          rw [show η = 2 ^ (-1075 : ℤ) from rfl, show (1 / 2 ^ 57 * (1 / 2 ^ 500) : ℝ) = 2 ^ (-557 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h3 : u * |val x * r| ≤ 1 / 2 ^ 56 * |val x| := by
          rw [show u = 1 / 9007199254740992 by norm_num]; norm_num at xr ⊢; linarith only [xr]
        norm_num at this h2 h3 ⊢; linarith only [this, h2, h3]
      · have h1 := round_nearest onGrid_zero (val x * r)
        rw [zero_sub, abs_neg] at h1
        have h2 : |r| ≤ 1 / 2 ^ 56 := by
          have := pow_le_pow_left₀ x0 h 2
          have h3 : ((1 : ℝ) / 2 ^ 500) ^ 2 ≤ 1 / 2 ^ 59 := by
            rw [one_div_pow, ← pow_mul]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
          have h4 := hr.trans (add_le_add_right (this.trans h3) _)
          norm_num at h4 ⊢; linarith only [h4]
        refine h1.trans ?_
        rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right (h2.trans (by norm_num)) x0
    have e3 : |val x + val (x * rF false x) - siR (val x)| ≤ 3 / 2 ^ 56 * |val x| := by
      rw [show val x + val (x * rF false x) - siR (val x) = (val (x * rF false x) - val x * r) + (val x * r + val x - siR (val x)) by ring]
      refine (abs_add_le _ _).trans ?_
      norm_num at e1 e2 ⊢; linarith only [e1, e2, x0]
    obtain ⟨f2, v2⟩ := add_ok fx f1 (by
      have t1 := abs_add_le (val x) (val (x * rF false x))
      have t2 := abs_le_of_sub e2
      norm_num at t1 t2 xr hx ⊢; linarith only [t1, t2, xr, hx, x0])
    refine ⟨f2, ?_⟩
    show |val (x + x * rF false x) - _| ≤ _
    rw [v2]
    exact faithful (e3.trans (by norm_num at hu ⊢; linarith only [hu, hs, x0]))
  · have f : Fin64 (ExecFloat.Binary.fma x (rF true x) x) := fma_fin fx fr fx (b1.trans big)
    refine ⟨f, ?_⟩
    show |val (ExecFloat.Binary.fma x (rF true x) x) - _| ≤ _
    rw [fma_val f]
    exact faithful (e1.trans (by norm_num at hu ⊢; linarith only [hu, hs, x0]))

end Mathri.Special.Si.F64
