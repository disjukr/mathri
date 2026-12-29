/-
`log X` as a pair for a normal `X ≠ 1` (`lnF`), with FMA (`b`) or without: the logarithm of `pow` (`Mathri.Pow.F64.Fs`) in
base 2, normalized and multiplied by `log 2`. The error is absolute, about `2^-68` (`lnF_ap`).
-/
module

public import Mathri.Special.Beta.F64.Ops
public import Mathri.Pow.F64.CR.FastPow
public import Mathri.Special.Sech.F64.Fn
public import Mathri.Log.F64.Fn
import Mathri.Pow.F64.CR.FastLog
import Mathri.Pow.F64.CR.FastRow
import Mathri.F64.Dd.F2s
import Mathri.F64.Exact
import Mathri.Log.F64.Spec
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Sech Mathri.Pow.F64.Dd Mathri.Pow.F64.Fs FloatLib.Floats
open Mathri.Log (wLnH wLnL)

set_option exponentiation.threshold 2000

/-- `log2 X` before the product. -/
def lgPair (b : Bool) (T : List (BitVec 64)) (X : Binary64) : Binary64 × Binary64 :=
  f2sF (fsSh (rOf (!b) T X) (ddIn T X).2.1, fsLo (!b) (rOf (!b) T X) (ddIn T X).2.1 (ddIn T X).2.2)

/-- A pair times `log 2`. -/
def mulLn2 (b : Bool) (p : Binary64 × Binary64) : Binary64 × Binary64 :=
  (p.1 * d64 wLnH, ma b p.1 (d64 wLnL) (ma b p.2 (d64 wLnH) (mulE b p.1 (d64 wLnH) (p.1 * d64 wLnH))))

/-- `log X`. -/
def lnF (b : Bool) (T : List (BitVec 64)) (X : Binary64) : Binary64 × Binary64 := mulLn2 b (lgPair b T X)

private theorem lgPair_spec (b : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {X : Binary64} (fX : Fin64 X)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X) (h1 : val X ≠ 1) :
    Fin64 (lgPair b T X).1 ∧ Fin64 (lgPair b T X).2 ∧ 1 / 2 ^ 63 ≤ |val (lgPair b T X).1| ∧ |val (lgPair b T X).1| ≤ 1120 ∧
      |val (lgPair b T X).2| ≤ |val (lgPair b T X).1| / 2 ^ 52 ∧
      |val (lgPair b T X).1 + val (lgPair b T X).2 - Real.logb 2 (val X)| ≤
        153 / 4 / 2 ^ 73 + |val (lgPair b T X).1| / 2 ^ 79 := by
  have H := inL_of_in (Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) (lt_of_lt_of_le (two_zpow_pos _) h) h1)
    (ddIn_specR (!b) hT fX h)
  obtain ⟨g1, g2, -, s1, s2, l1, e, -, -⟩ := fsLog_spec (!b) H
  have hr := H.hr
  unfold lgPair f2sF
  dsimp only
  generalize fsSh (rOf (!b) T X) (ddIn T X).2.1 = sh at *
  generalize fsLo (!b) (rOf (!b) T X) (ddIn T X).2.1 (ddIn T X).2.2 = lo at *
  have hl : |val lo| ≤ |val sh| := l1.trans (div_le_self (abs_nonneg _) (by norm_num))
  obtain ⟨f1, f2, v1, ex, sm⟩ := ddl_f2s g1 g2 (s2.trans (by norm_num)) (.inl hl)
  have r := rn_err (val sh + val lo)
  rw [← v1] at r
  have r1 := abs_le_of_sub r
  have t1 := abs_add_le (val sh) (val lo)
  have t2 := abs_sub_abs_le_abs_sub (val sh) (-val lo)
  rw [sub_neg_eq_add, abs_neg] at t2
  have r2 := abs_sub_abs_le_abs_sub (val sh + val lo) (val (sh + lo))
  rw [abs_sub_comm (val sh + val lo) (val (sh + lo))] at r2
  have hr2 : val (rOf (!b) T X) ^ 2 ≤ 9 / 2 ^ 20 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans (by norm_num)
  have hc : cL (!b) / 2 ^ 53 * val (rOf (!b) T X) ^ 2 ≤ 153 / 4 / 2 ^ 73 := by
    have hc1 : cL (!b) ≤ 425 / 100 := by cases b <;> norm_num [cL]
    have hc0 : 0 ≤ cL (!b) := by cases b <;> norm_num [cL]
    have := mul_le_mul (div_le_div_of_nonneg_right hc1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)) hr2 (sq_nonneg _) (by norm_num)
    exact this.trans (by norm_num)
  refine ⟨f1, f2, by linarith only [r2, t2, r, t1, l1, s1], by linarith only [r1, t1, l1, s2], sm, ?_⟩
  rw [ex]
  refine e.trans (add_le_add hc ?_)
  linarith only [r2, t2, r, t1, l1, s1]

/-- **`log X`**. -/
theorem lnF_ap (b : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {X : Binary64} (fX : Fin64 X)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X) (h1 : val X ≠ 1) {M : ℝ} (hM : |Real.log (val X)| * (129 / 128) + 1 / 2 ^ 60 ≤ M) :
    Ap (lnF b T X) (Real.log (val X)) (27 / 2 ^ 73 + M / 2 ^ 78) M ∧ 1 / 2 ^ 64 ≤ |val (lnF b T X).1| := by
  obtain ⟨f1, f2, a0, a1, a2, e⟩ := lgPair_spec b hT fX h h1
  obtain ⟨gH, gL, eL, bL, H0, H1⟩ := Mathri.Log.lnw64_spec
  have hlog : Real.log (val X) = Real.logb 2 (val X) * Real.log 2 := Mathri.Real.log_eq_logb2 _
  unfold lnF mulLn2
  dsimp only
  generalize (lgPair b T X).1 = p at *
  generalize (lgPair b T X).2 = q at *
  generalize d64 wLnH = H at *
  generalize d64 wLnL = L at *
  set Λ := Real.logb 2 (val X)
  have hL2 := Mathri.Real.log2_lt
  have hL1 := Mathri.Real.log2_gt
  have aH : |val H| = val H := abs_of_pos (by linarith only [H0])
  have t1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 63 := by norm_num
  have t2 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_cast
  have t3 : (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 := by norm_cast
  have t4 : (1120 : ℝ) ≤ 2 ^ 500 := by norm_num
  have t5 : (1120 : ℝ) ≤ 2 ^ 900 := by norm_num
  have pH : |val p * val H| = |val p| * val H := by rw [abs_mul, aH]
  have pH0 := mul_le_mul_of_nonneg_left H0 (abs_nonneg (val p))
  have pH1 := mul_le_mul_of_nonneg_left H1 (abs_nonneg (val p))
  have qH : |val q * val H| ≤ |val p| / 2 ^ 52 * (7 / 10) := by
    rw [abs_mul, aH]; exact mul_le_mul a2 H1 (by linarith only [H0]) (by positivity)
  have pL : |val p * val L| ≤ |val p| * (1 / 2 ^ 55) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left bL (abs_nonneg _)
  obtain ⟨g1, g2, e1, e2⟩ := mulE_wide b f1 gH (t1.trans a0) (by rw [t2]; exact a1.trans t4)
    (by rw [aH]; exact t1.trans (le_trans (by norm_num) H0)) (by rw [aH, t2]; exact H1.trans (le_trans (by norm_num) t4))
    (by rw [t3, pH]; linarith only [pH1, a1, t5])
  rw [pH] at e1 e2
  have z1 : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 250 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have z2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 250 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have z3 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 250 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have e2' := abs_le_of_sub e2
  rw [abs_sub_comm] at e1
  obtain ⟨g3, e3⟩ := ma_wide b f2 gH g2 (qH.trans (by linarith only [a1, t5])) (e2'.trans (by linarith only [e1, pH1, a1, t5, z1, z2]))
  have e3' := abs_le_of_sub e3
  have s3 := abs_add_le (val q * val H) (val (mulE b p H (p * H)))
  obtain ⟨g4, e4⟩ := ma_wide b f1 gL g3 (pL.trans (by linarith only [a1, t5]))
    (e3'.trans (by linarith only [s3, qH, e2', e1, pH1, a1, t5, z1, z2, z3]))
  have e4' := abs_le_of_sub e4
  have s4 := abs_add_le (val p * val L) (val (ma b q H (mulE b p H (p * H))))
  -- the size of the value
  have k1 : |val p| ≤ |Λ| * (1 + 1 / 2 ^ 9) + 1 / 2 ^ 66 := by
    have := abs_sub_abs_le_abs_sub (val p) (Λ - val q)
    rw [show val p - (Λ - val q) = val p + val q - Λ by ring] at this
    have := abs_sub Λ (val q)
    linarith only [this, e, a2, a0, ‹|val p| - |Λ - val q| ≤ _›]
  have hlog' : |Real.log (val X)| = |Λ| * Real.log 2 := by
    rw [hlog, abs_mul, abs_of_pos (show 0 < Real.log 2 by linarith only [hL1])]
  have k2 := mul_le_mul_of_nonneg_left hL1.le (abs_nonneg Λ)
  rw [← hlog'] at k2
  have pM : |val p| * (7 / 10) ≤ M * (129 / 128) := by linarith only [k1, k2, hM, abs_nonneg Λ]
  have pM2 : |val p| * val H * (257 / 256) ≤ M := by
    have h2 := mul_le_mul_of_nonneg_left (show val H ≤ Real.log 2 + 1 / 2 ^ 54 by
      have h3 := (abs_le.1 eL).2; have h4 := (abs_le.1 bL).1; linarith only [h3, h4]) (abs_nonneg (val p))
    have h5 : |val p| * Real.log 2 ≤ |Real.log (val X)| * (1 + 1 / 2 ^ 9) + 1 / 2 ^ 66 := by
      have := mul_le_mul_of_nonneg_right k1 (show 0 ≤ Real.log 2 by linarith only [hL1])
      rw [hlog']; linarith only [this, hL2]
    linarith only [h2, h5, hM, abs_nonneg (Real.log (val X)), k1, k2]
  have e1' := abs_sub_abs_le_abs_sub (val p * val H) (val (p * H))
  rw [pH] at e1'
  have e1'' := abs_le_of_sub (abs_sub_comm (val p * val H) (val (p * H)) ▸ e1)
  rw [pH] at e1''
  refine ⟨⟨g1, g4, ?_, by linarith only [e1'', pM2, z2, pH0, a0], ?_⟩, by linarith only [e1', e1, pH0, z2, a0]⟩
  · have d1 : |(val p + val q - Λ) * Real.log 2| ≤ (153 / 4 / 2 ^ 73 + |val p| / 2 ^ 79) * (6932 / 10000) := by
      rw [abs_mul, abs_of_pos (show 0 < Real.log 2 by linarith only [hL1])]
      exact mul_le_mul e hL2.le (by linarith only [hL1]) (by positivity)
    have d2 : |val p * (val H + val L - Real.log 2)| ≤ |val p| * (1 / 2 ^ 108) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left eL (abs_nonneg _)
    have d3 : |val q * (val H - Real.log 2)| ≤ |val p| / 2 ^ 52 * (1 / 2 ^ 54) := by
      rw [abs_mul]
      refine mul_le_mul a2 ?_ (abs_nonneg _) (by positivity)
      have h3 := abs_le.1 eL; have h4 := abs_le.1 bL
      rw [abs_le]; constructor <;> linarith only [h3.1, h3.2, h4.1, h4.2]
    rw [hlog, show val (p * H) + val (ma b p L (ma b q H (mulE b p H (p * H)))) - Λ * Real.log 2 =
      (val p + val q - Λ) * Real.log 2 + val p * (val H + val L - Real.log 2) + val q * (val H - Real.log 2) +
      (val (mulE b p H (p * H)) - (val p * val H - val (p * H))) +
      (val (ma b q H (mulE b p H (p * H))) - (val q * val H + val (mulE b p H (p * H)))) +
      (val (ma b p L (ma b q H (mulE b p H (p * H)))) - (val p * val L + val (ma b q H (mulE b p H (p * H))))) by ring]
    have j1 := abs_add_le ((val p + val q - Λ) * Real.log 2) (val p * (val H + val L - Real.log 2))
    have j2 := abs_add_le ((val p + val q - Λ) * Real.log 2 + val p * (val H + val L - Real.log 2)) (val q * (val H - Real.log 2))
    have j3 := abs_add_le ((val p + val q - Λ) * Real.log 2 + val p * (val H + val L - Real.log 2) + val q * (val H - Real.log 2))
      (val (mulE b p H (p * H)) - (val p * val H - val (p * H)))
    have j4 := abs_add_le ((val p + val q - Λ) * Real.log 2 + val p * (val H + val L - Real.log 2) + val q * (val H - Real.log 2) +
      (val (mulE b p H (p * H)) - (val p * val H - val (p * H))))
      (val (ma b q H (mulE b p H (p * H))) - (val q * val H + val (mulE b p H (p * H))))
    have j5 := abs_add_le ((val p + val q - Λ) * Real.log 2 + val p * (val H + val L - Real.log 2) + val q * (val H - Real.log 2) +
      (val (mulE b p H (p * H)) - (val p * val H - val (p * H))) +
      (val (ma b q H (mulE b p H (p * H))) - (val q * val H + val (mulE b p H (p * H)))))
      (val (ma b p L (ma b q H (mulE b p H (p * H)))) - (val p * val L + val (ma b q H (mulE b p H (p * H)))))
    linarith only [j1, j2, j3, j4, j5, d1, d2, d3, e2, e3, e4, s3, s4, e3', e2', e1, qH, pL, pM, pH1, z1, z2, z3, a0]
  · linarith only [e4', s4, e3', s3, e2', e1, qH, pL, pM, pH1, z1, z2, z3, a0]

/-! ## The program -/

/-- `lnF` on `[X, …]`. -/
def lnFIR (b : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [ll, s0, r, i, u, ix, X, …]
  .note (.rem "log X as a pair: log2 X = sh + lo, normalized, times log 2.") <|
  ddInIR (!b) T <|
  .let_ "ph" (.mul64 (v# 2) (.f64 wC1h)) <|
  .let_ "sh" (.add64 (v# 2) (v# 0)) <|
  .let_ "r2" (.mul64 (v# 4) (v# 4)) <|
  .let_ "lo" (fsLoIR (!b) (v# 0) (v# 5) (v# 1) (v# 4) (v# 2) (v# 3)) <|
  .let_ "h" (.add64 (v# 2) (v# 0)) <|
  .let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (v# 3))) <|
  .let_ "P" (.mul64 (v# 1) (.f64 wLnH)) <|
  .tcons (v# 0) (.tcons (maIR b (v# 2) (.f64 wLnL) (maIR b (v# 1) (.f64 wLnH) (mulEIR b (v# 2) (.f64 wLnH) (v# 0)))) .tnil)

theorem lnFIR_eval (b : Bool) (T : List (BitVec 64)) {Γ : List Ty} (X : Binary64) (ρ : Env Γ) :
    (lnFIR b T).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons X ρ) = ((lnF b T X).1, (lnF b T X).2, ()) := by
  unfold lnFIR
  rw [Exp.evalP, ddInIR_eval (!b) T X ρ (f := fun r s0 ll => ((mulLn2 b (f2sF (fsSh r s0, fsLo (!b) r s0 ll))).1,
    (mulLn2 b (f2sF (fsSh r s0, fsLo (!b) r s0 ll))).2, ()))]
  · rfl
  · intro ll s0 r i u ix
    simp only [Exp.evalP, Env.get, maIR_evalP, mulEIR_eval, mulLn2, f2sF]
    cases b <;> rfl

end Mathri.Special.Beta.F64
