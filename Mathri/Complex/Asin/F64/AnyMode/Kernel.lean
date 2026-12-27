/-
What the program of the directed modes gets from its kernel: where the guard holds, `N` within
`6.6` units of `asN |x| |y|` and `Im` within 16 ulp of `arsinh (asS |x| |y|)` (`red_spec`), and then
the `atan2` with `N` within 16 ulp (`at_spec`, `ac_spec`).
-/
module

public import Mathri.Complex.Asin.F64.AnyMode.Far
public import Mathri.Complex.Asin.Signs
public import Mathri.IR.Mode
public import Mathri.F64.Result
import Mathri.Complex.AnyModeArith
import Mathri.Asinh.F64.AnyMode.NoFma.Prom
import Mathri.Asinh.F64.AnyMode.NoFma.In
import Mathri.F64.Abs
import Mathri.Atan2.F64.AnyMode.NoFma.Spec
import Mathri.Complex.Asin.F64.Core
import Mathri.Complex.Sqrt.Real
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Complex.Asin.F64.AnyMode

set_option exponentiation.threshold 2000

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val ulp)
open Hypot (norm)
open Mathri.Real (atan2R)
open Mathri.Complex (asN asS)

/-! ## 16 ulp -/

private theorem ulp_le_max (v : ℝ) : ulp v ≤ max (ud * |v|) (1 / 2 ^ 1074) := by
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|
  · exact (Mathri.Complex.ulp_le_rel h).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    push Not at h
    by_cases hv : v = 0
    · subst hv
      have : ulp (0 : ℝ) = 1 / 2 ^ 1074 := by
        unfold F64.ulp
        rw [Formats.BinaryInterchange.Model.ulpAt_zero, F64.fmt_minSub, F64.bpow_two]
        norm_num
      exact this.le
    · have := F64.ulp_le_of_lt hv (E := -1021) (by norm_num)
        (h.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
      exact this.trans (le_of_eq (by norm_num))

/-- A faithful value of a `vh` within `6.7` units of `v ≥ 0` is within 16 ulp of `v`. -/
theorem done {w : Binary64} {vh v : ℝ} (hf : Fin64 w) (h1 : |val w - vh| ≤ ulp vh)
    (h2 : |vh - v| ≤ 67 / 10 * (ud * v)) (v0 : 0 ≤ v) : F64.Close64 w v 4 := by
  refine .inl ⟨hf, ?_⟩
  have u0 := ud_pos
  have uv : 0 ≤ ud * v := mul_nonneg u0.le v0
  have vb : |vh| ≤ v * (1 + 7 * ud) := by
    have a := abs_sub_abs_le_abs_sub vh v
    rw [abs_of_nonneg v0] at a
    have e : v * (1 + 7 * ud) = v + 7 * (ud * v) := by ring
    linarith only [a, h2, e, uv]
  have low1 : ud * v / 2 ≤ ulp v := by
    have a := F64.ulp_ge v
    rw [abs_of_nonneg v0] at a
    have e : (2 : ℝ) ^ (-53 : ℤ) = ud / 2 := by unfold ud; norm_num
    rw [e] at a
    exact le_of_eq_of_le (by ring) a
  have low2 : (1 : ℝ) / 2 ^ 1074 ≤ ulp v := by
    have a := F64.ulp64_ge_min v
    have e : (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 := by
      rw [show (-1074 : ℤ) = -(1074 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
    rwa [e] at a
  have t := abs_sub_le (val w) vh v
  have s : |val w - v| ≤ max (ud * |vh|) (1 / 2 ^ 1074) + 67 / 10 * (ud * v) :=
    t.trans (add_le_add (h1.trans (ulp_le_max vh)) h2)
  have e16 : (2 : ℝ) ^ (4 : ℤ) = 16 := by norm_num
  rw [e16]
  refine s.trans ?_
  have m : ud * |vh| ≤ 101 / 100 * (ud * v) := by
    refine (mul_le_mul_of_nonneg_left vb u0.le).trans ?_
    have c : 1 + 7 * ud ≤ 101 / 100 := by rw [ud_val]; norm_num
    refine le_of_eq_of_le (show ud * (v * (1 + 7 * ud)) = (1 + 7 * ud) * (ud * v) by ring) ?_
    exact mul_le_mul_of_nonneg_right c uv
  have q : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  generalize (1 : ℝ) / 2 ^ 1074 = e at *
  generalize hz : ud * v = z at *
  rcases max_cases (ud * |vh|) e with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith only [m, low1, uv]
  · rcases le_total z (2 * e) with c | c
    · linarith only [low2, c, q]
    · linarith only [low1, c, q]

/-! ## The guard -/

private theorem wv {w : ℕ} {q : ℚ} (h : F64.decodes w q = true) (hq : 0 ≤ q) (hw : w < 2 ^ 63) :
    F64.wordVal w = q := by
  obtain ⟨f, v⟩ := F64.of_decodes h
  have a := Mathri.Asinh.NF.abs_axw f
  rw [v, abs_of_nonneg (by exact_mod_cast hq)] at a
  have e : (Mathri.Asinh.NF.axw (ExecFloat.Binary.ofNatBits w)).toNat = w := by
    rw [Mathri.Asinh.NF.axw_toNat, F64.toNatBits_ofNatBits_lt _ (by omega), Nat.mod_eq_of_lt hw]
  rw [e] at a
  exact a.symm

/-- What the guard says of `X` and `Y`, both with a clear sign bit. -/
def okP (m : Mode) (X Y : Binary64) : Bool :=
  (okE (Γ := [.f64, .f64]) (v# 1) (v# 0)).evalM m pool0 (.cons Y (.cons X .nil))

theorem ok_spec {m : Mode} {x y : Binary64} (h : okP m (abs64F x) (abs64F y) = true) :
    Fin64 x ∧ Fin64 y ∧ val (abs64F x) ≠ 1 ∧ 1 / 2 ^ 990 ≤ val (abs64F y) := by
  have nx : ExecFloat.Binary.toNatBits (abs64F x) < 2 ^ 63 := abs64F_pz x
  have ny : ExecFloat.Binary.toNatBits (abs64F y) < 2 ^ 63 := abs64F_pz y
  have finx : ∀ z, Fin64 (abs64F z) → Fin64 z := fun z h => by
    rw [abs64F_eq] at h
    change ExecFloat.Binary.isFinite z = true
    change ExecFloat.Binary.isFinite (ExecFloat.Binary.abs z) = true at h
    unfold ExecFloat.Binary.isFinite at h ⊢
    rw [ExecFloat.Binary.toModel_abs] at h
    exact (Formats.BinaryInterchange.Model.isFinite_abs _).symm.trans h |>.symm ▸ rfl
  have e : okP m (abs64F x) (abs64F y) =
      if ExecFloat.Binary.toNatBits (abs64F x) < 0x7ff0000000000000 then
        (if ExecFloat.Binary.toNatBits (abs64F x) = 0x3ff0000000000000 then false
        else decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (abs64F y)) -
          0x0210000000000000#64).toNat < 0x7de0000000000000))
      else false := by
    unfold okP okE
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    have a : ∀ z : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)).toNat =
        ExecFloat.Binary.toNatBits z := fun z => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F64.toNatBits_lt64 z)]
    have b : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (abs64F x)) = 0x3ff0000000000000#64 ↔
        ExecFloat.Binary.toNatBits (abs64F x) = 0x3ff0000000000000 := by
      rw [BitVec.toNat_eq, a]; rfl
    have c : (0x7ff0000000000000#64 : BitVec 64).toNat = 0x7ff0000000000000 := by decide
    have d : (0x7de0000000000000#64 : BitVec 64).toNat = 0x7de0000000000000 := by decide
    simp only [a, b, c, d]
  rw [e] at h
  generalize hX : abs64F x = X at *
  generalize hY : abs64F y = Y at *
  split_ifs at h with h1 h2
  have h3 := of_decide_eq_true h
  have yb : 0x0210000000000000 ≤ ExecFloat.Binary.toNatBits Y ∧
      ExecFloat.Binary.toNatBits Y < 0x7ff0000000000000 := by
    have e1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y)).toNat =
        ExecFloat.Binary.toNatBits Y := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F64.toNatBits_lt64 Y)]
    rw [BitVec.toNat_sub, e1] at h3
    have := F64.toNatBits_lt64 Y
    have c : (0x0210000000000000#64 : BitVec 64).toNat = 0x0210000000000000 := by decide
    rw [c] at h3
    omega
  have axX : (Mathri.Asinh.NF.axw X).toNat = ExecFloat.Binary.toNatBits X := by
    rw [Mathri.Asinh.NF.axw_toNat, Nat.mod_eq_of_lt nx]
  have axY : (Mathri.Asinh.NF.axw Y).toNat = ExecFloat.Binary.toNatBits Y := by
    rw [Mathri.Asinh.NF.axw_toNat, Nat.mod_eq_of_lt ny]
  have fX : Fin64 X := (Mathri.Asinh.NF.fin_axw X).2 (by rw [axX]; exact h1)
  have fY : Fin64 Y := (Mathri.Asinh.NF.fin_axw Y).2 (by rw [axY]; exact yb.2)
  refine ⟨finx x (hX ▸ fX), finx y (hY ▸ fY), ?_, ?_⟩
  · have w1 : F64.wordVal 0x3ff0000000000000 = ((1 : ℚ) : ℝ) :=
      wv (by decide +kernel) (by norm_num) (by norm_num)
    rw [Rat.cast_one] at w1
    have aX := Mathri.Asinh.NF.abs_axw fX
    have x0 : 0 ≤ val X := by
      rw [← hX]; rw [← hX] at fX
      rw [(abs64F_spec (finx x fX)).2]; exact abs_nonneg _
    rw [axX, abs_of_nonneg x0] at aX
    rw [aX, ← w1]
    rcases lt_or_gt_of_ne h2 with c | c
    · exact (F64.wordVal_lt c).ne
    · exact (F64.wordVal_lt c).ne'
  · have w2 : F64.wordVal 0x0210000000000000 = ((1 / 2 ^ 990 : ℚ) : ℝ) :=
      wv (by decide +kernel) (by positivity) (by norm_num)
    have aY := Mathri.Asinh.NF.abs_axw fY
    have y0 : 0 ≤ val Y := by
      rw [← hY]; rw [← hY] at fY
      rw [(abs64F_spec (finx y fY)).2]; exact abs_nonneg _
    rw [axY, abs_of_nonneg y0] at aY
    rw [aY]
    refine le_trans (le_of_eq ?_) (F64.wordVal_le yb.1)
    rw [w2]; push_cast; ring

/-! ## The kernel -/

/-- `N` and `Im` as the kernel computes them. -/
noncomputable def redV (m : Mode) (X Y : Binary64) : Binary64 × Binary64 :=
  if (if X < Y then Y else X) < ExecFloat.Binary.ofNatBits 0x5f30000000000000 then
    (nearN m X Y, asinhFn.runM m (nearS m X Y))
  else (Y, farS m X Y)

theorem redE_evalM (m : Mode) (X Y : Binary64) :
    redE.evalM m pool0 (.cons Y (.cons X .nil)) = ((redV m X Y).1, (redV m X Y).2, ()) := by
  have e : redE.evalM m pool0 (.cons Y (.cons X .nil)) =
      if (if decide (X < Y) then Y else X) < ExecFloat.Binary.ofNatBits 0x5f30000000000000 then
        nearE.evalM m pool0 (.cons Y (.cons X .nil))
      else farE.evalM m pool0 (.cons Y (.cons X .nil)) := by
    simp only [redE, Exp.evalM, Env.get, decide_eq_true_eq]
  rw [e, nearE_evalM, farE_evalM]
  unfold redV
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

theorem red_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {X Y : Binary64}
    (hX : Fin64 X) (px : 0 ≤ val X) (h1 : val X ≠ 1) (hY : Fin64 Y) (ly : 1 / 2 ^ 990 ≤ val Y) :
    K (redV m X Y).1 (asN (val X) (val Y)) (66 / 10) ∧
      Fin64 (redV m X Y).2 ∧
      F64.Close64 (redV m X Y).2 (Real.arsinh (asS (val X) (val Y))) 4 := by
  have u0 := ud_pos
  have py : 0 < val Y := lt_of_lt_of_le (by positivity) ly
  have big : F64.wordVal 0x5f30000000000000 = ((2 ^ 500 : ℚ) : ℝ) :=
    wv (by decide +kernel) (by positivity) (by norm_num)
  have c : Fin64 (ExecFloat.Binary.ofNatBits 0x5f30000000000000) ∧
      val (ExecFloat.Binary.ofNatBits 0x5f30000000000000) = 2 ^ 500 := by
    have := F64.of_decodes (w := 0x5f30000000000000) (q := 2 ^ 500) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by push_cast; rfl)⟩
  have fm : Fin64 (if X < Y then Y else X) := by split_ifs <;> assumption
  have mx : val (if X < Y then Y else X) = max (val X) (val Y) := by
    split_ifs with h
    · rw [F64.lt_iff hX hY] at h; rw [max_eq_right h.le]
    · rw [F64.lt_iff hX hY] at h; rw [max_eq_left (not_lt.1 h)]
  unfold redV
  by_cases hn : (if X < Y then Y else X) < ExecFloat.Binary.ofNatBits 0x5f30000000000000
  · rw [ite_eq_left hn]
    rw [F64.lt_iff fm c.1, mx, c.2] at hn
    have bx : val X ≤ 2 ^ 500 := (le_max_left _ _).trans hn.le
    have by' : val Y ≤ 2 ^ 500 := (le_max_right _ _).trans hn.le
    obtain ⟨kn, ks⟩ := near_spec (m := m) hX px bx h1 hY ly by'
    refine ⟨kn, ?_⟩
    dsimp only
    have S0 := Mathri.Complex.asS_nonneg (val X) (val Y)
    have Sb : asS (val X) (val Y) ≤ 2 ^ 501 := by
      have a := (Mathri.Complex.Asin.asS_far (x := val X) py.le).2
      have b := le_of_sq_le_sq a (Mathri.Complex.norm_nonneg' _ _)
      refine b.trans ((Mathri.Complex.norm_le_add _ _).trans ?_)
      rw [abs_of_nonneg px, abs_of_pos py, show (501 : ℕ) = 500 + 1 by norm_num, pow_succ,
        mul_two]
      exact add_le_add bx by'
    have uS : 0 ≤ ud * asS (val X) (val Y) := mul_nonneg u0.le S0
    have e66 : (66 : ℝ) / 10 * ud ≤ 1 := by rw [ud_val]; norm_num
    have Se : |val (nearS m X Y) - asS (val X) (val Y)| ≤
        66 / 10 * ud * asS (val X) (val Y) := by rw [mul_assoc]; exact ks.err
    have St : |val (nearS m X Y)| ≤ 2 ^ 502 := by
      have a := abs_sub_abs_le_abs_sub (val (nearS m X Y)) (asS (val X) (val Y))
      rw [abs_of_nonneg S0] at a
      have b : 66 / 10 * ud * asS (val X) (val Y) ≤ asS (val X) (val Y) :=
        mul_le_of_le_one_left S0 e66
      rw [show (502 : ℕ) = 501 + 1 by norm_num, pow_succ, mul_two]
      linarith only [a, Se, b, Sb]
    have hhi : (Mathri.Asinh.NF.axw (nearS m X Y)).toNat < 0x7fe0000000000000 := by
      by_contra hc
      push Not at hc
      have w6 : F64.wordVal 0x6570000000000000 = ((2 ^ 600 : ℚ) : ℝ) :=
        wv (by decide +kernel) (by positivity) (by norm_num)
      have := Mathri.Asinh.NF.le_abs ks.fin
        (le_trans (show 0x6570000000000000 ≤ 0x7fe0000000000000 by norm_num) hc)
      rw [w6, Rat.cast_pow, Rat.cast_ofNat] at this
      exact absurd (this.trans St) (not_le.2 (pow_lt_pow_right₀ (by norm_num) (by norm_num)))
    obtain ⟨fa, ea, -⟩ := Mathri.Asinh.NF.asinh_nfPN "mathri_casin_asinh" hm ks.fin hhi
    refine ⟨fa, done fa ea ?_ (Real.arsinh_nonneg_iff.2 S0)⟩
    have a := Mathri.Complex.Asin.arsinh_ab (m := val (nearS m X Y)) (t := asS (val X) (val Y))
      (k := 66 / 10 * ud) (g := 0) S0 (mul_nonneg (by norm_num) u0.le) e66 le_rfl
      (by rw [add_zero]; exact Se)
    rw [add_zero, mul_assoc] at a
    refine a.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg u0.le (Real.arsinh_nonneg_iff.2 S0)))
  · rw [ite_eq_right hn]
    rw [F64.lt_iff fm c.1, mx, c.2, not_lt] at hn
    have far : 2 ^ 500 ≤ val X ∨ 2 ^ 500 ≤ val Y := le_max_iff.1 hn
    obtain ⟨kn, ks⟩ := far_spec hm hX px hY ly far
    refine ⟨kn, ks.fin, .inl ⟨ks.fin, ?_⟩⟩
    dsimp only
    have v0 := ks.nn
    have a := F64.ulp_ge (Real.arsinh (asS (val X) (val Y)))
    rw [abs_of_nonneg v0] at a
    refine ks.err.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity)))
    have e : (2 : ℝ) ^ (4 : ℤ) * (2 ^ (-53 : ℤ) * Real.arsinh (asS (val X) (val Y))) =
        8 * (ud * Real.arsinh (asS (val X) (val Y))) := by
      unfold ud
      rw [← mul_assoc, ← mul_assoc]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg u0.le v0)

/-! ## The `atan2` -/

/-- The kernel's relative error of `N`, as `arctan` takes it. -/
private theorem at_rel {N n s : ℝ} (N0 : 0 < N) (s0 : 0 < s) (h : |n - N| ≤ 66 / 10 * (ud * N)) :
    0 < n ∧ |s / n - s / N| ≤ 67 / 10 * ud * (s / N) ∧
      |n / s - N / s| ≤ 66 / 10 * ud * (N / s) := by
  have u0 := ud_pos
  have small : 66 / 10 * ud ≤ 1 / 1000 := by rw [ud_val]; norm_num
  have uN : 66 / 10 * (ud * N) ≤ N / 1000 := by
    have := mul_le_mul_of_nonneg_right small N0.le
    linarith only [this]
  have a := abs_le.1 h
  have n0 : 0 < n := by linarith only [a.1, uN, N0]
  refine ⟨n0, ?_, ?_⟩
  · have e : s / n - s / N = s / N * ((N - n) / n) := by field_simp
    rw [e, abs_mul, abs_of_pos (div_pos s0 N0), mul_comm (67 / 10 * ud)]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos s0 N0).le
    rw [abs_div, abs_of_pos n0, div_le_iff₀ n0, abs_sub_comm]
    refine h.trans ?_
    have c : 67 / 10 * ud * (N - N / 1000) ≤ 67 / 10 * ud * n :=
      mul_le_mul_of_nonneg_left (by linarith only [a.1, uN]) (mul_nonneg (by norm_num) u0.le)
    refine le_trans ?_ c
    have e2 : 67 / 10 * ud * (N - N / 1000) = 67 / 10 * (999 / 1000) * (ud * N) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg u0.le N0.le)
  · have e : n / s - N / s = (n - N) / s := by ring
    rw [e, abs_div, abs_of_pos s0, show 66 / 10 * ud * (N / s) = 66 / 10 * (ud * N) / s by ring]
    exact div_le_div_of_nonneg_right h s0.le

/-- `atan2(s, n)` for `s > 0`, with `n` near `N`. -/
theorem at_spec {N n s : ℝ} (N0 : 0 < N) (s0 : 0 < s) (h : |n - N| ≤ 66 / 10 * (ud * N)) :
    |atan2R s n - atan2R s N| ≤ 67 / 10 * (ud * atan2R s N) ∧ 0 ≤ atan2R s N := by
  obtain ⟨n0, a, -⟩ := at_rel N0 s0 h
  rw [Mathri.Complex.Asin.atan2R_arctan n0, Mathri.Complex.Asin.atan2R_arctan N0]
  have t0 : 0 ≤ s / N := (div_pos s0 N0).le
  refine ⟨?_, Real.arctan_nonneg.2 t0⟩
  have := Mathri.Complex.Asin.arctan_ab (m := s / n) (t := s / N) (k := 67 / 10 * ud) (g := 0) t0
    (mul_nonneg (by norm_num) ud_pos.le) (by rw [ud_val]; norm_num) le_rfl
    (by rw [add_zero]; exact a)
  rwa [add_zero, mul_assoc] at this

/-- `atan2(n, x)` for `n` near `N > 0` and any `x ≠ 0`. -/
theorem ac_spec {N n x : ℝ} (N0 : 0 < N) (x0 : x ≠ 0) (h : |n - N| ≤ 66 / 10 * (ud * N)) :
    |atan2R n x - atan2R N x| ≤ 67 / 10 * (ud * atan2R N x) ∧ 0 ≤ atan2R N x := by
  have s0 : 0 < |x| := abs_pos.2 x0
  obtain ⟨n0, -, a⟩ := at_rel N0 s0 h
  have u0 := ud_pos
  have t0 : 0 ≤ N / |x| := (div_pos N0 s0).le
  have key := Mathri.Complex.Asin.arctan_ab (m := n / |x|) (t := N / |x|) (k := 66 / 10 * ud)
    (g := 0) t0 (mul_nonneg (by norm_num) u0.le) (by rw [ud_val]; norm_num) le_rfl
    (by rw [add_zero]; exact a)
  rw [add_zero] at key
  have A0 : 0 ≤ Real.arctan (N / |x|) := Real.arctan_nonneg.2 t0
  have Ah := Real.arctan_lt_pi_div_two (N / |x|)
  have mono : ∀ θ, Real.arctan (N / |x|) ≤ θ → 66 / 10 * ud * Real.arctan (N / |x|) ≤
      67 / 10 * (ud * θ) := fun θ hθ => by
    have a1 := mul_le_mul_of_nonneg_left hθ (mul_nonneg (show (0 : ℝ) ≤ 66 / 10 by norm_num) u0.le)
    refine a1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg u0.le (A0.trans hθ))
  rcases lt_or_gt_of_ne x0 with c | c
  · have e : ∀ r : ℝ, 0 < r → atan2R r x = Real.pi - Real.arctan (r / |x|) := fun r r0 => by
      unfold atan2R
      rw [ite_eq_right (not_lt.2 c.le), ite_eq_left c, ite_eq_left r0.le, abs_of_neg c, div_neg,
        Real.arctan_neg]
      ring
    rw [e n n0, e N N0]
    refine ⟨?_, by linarith only [Ah, Real.pi_pos]⟩
    rw [show Real.pi - Real.arctan (n / |x|) - (Real.pi - Real.arctan (N / |x|)) =
      -(Real.arctan (n / |x|) - Real.arctan (N / |x|)) by ring, abs_neg]
    exact key.trans (mono _ (by linarith only [Ah]))
  · rw [Mathri.Complex.Asin.atan2R_arctan c, Mathri.Complex.Asin.atan2R_arctan c, abs_of_pos c]
      at *
    exact ⟨key.trans (mono _ le_rfl), A0⟩

end Mathri.Complex.Asin.F64.AnyMode
