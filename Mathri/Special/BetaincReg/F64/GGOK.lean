/-
The program's tables of `G` are within `27/2^60` of it (`gg_near`), from the checks of `Mathri.Special.BetaincReg.F64.GG`: the closer polynomial has the
derivatives of `log G` along `s = 1/2 … B - c` at `n = 0` and along `0 … n`, and its value at `s = 1/2`, `n = 0`, which is `1/Γ(c + 3/2)`.
-/
module

public import Mathri.Special.BetaincReg.F64.GG
public import Mathri.Special.BetaincReg.F64.GamSerSum
public import Mathri.Special.BetaincReg.F64.Tab.KC
import Mathri.Special.BetaincReg.F64.Cert.GG0
import Mathri.Special.BetaincReg.F64.Cert.GG1
import Mathri.Special.BetaincReg.F64.Cert.GG2
import Mathri.Special.BetaincReg.F64.Cert.GG3
import Mathri.Special.BetaincReg.F64.Cert.GG4
import Mathri.Special.BetaincReg.F64.Cert.GG5
import Mathri.Special.BetaincReg.F64.Cert.GG6
import Mathri.Special.BetaincReg.F64.Cert.GG7
import Mathri.Special.BetaincReg.F64.Cert.GGN0
import Mathri.Special.BetaincReg.F64.Cert.GGN1
import Mathri.Special.BetaincReg.F64.Cert.GGN2
import Mathri.Special.BetaincReg.F64.Cert.GGN3
import Mathri.Special.BetaincReg.F64.Cert.GGN4
import Mathri.Special.BetaincReg.F64.Cert.GGN5
import Mathri.Special.BetaincReg.F64.Cert.GGN6
import Mathri.Special.BetaincReg.F64.Cert.GGN7
import Mathri.Special.BetaincReg.F64.Cert.GamS0
import Mathri.Special.BetaincReg.F64.Cert.GamS1
import Mathri.Special.BetaincReg.F64.Cert.GamS2
import Mathri.Special.BetaincReg.F64.Cert.GamS3
import Mathri.Special.BetaincReg.F64.Cert.GamS4
import Mathri.Special.BetaincReg.F64.Cert.GamS5
import Mathri.Special.BetaincReg.F64.Cert.GamS6
import Mathri.Special.BetaincReg.F64.Cert.GamS7
import Mathri.Special.BetaincReg.UniSpec
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.F64 Tab.GG Tab.KC FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open scoped Nat

/-- The exponent of the scale of the cell, the program's words. -/
noncomputable def kcV (c : ℕ) : ℝ := val (d64 (kcH.getD c 0).toNat) + val (d64 (kcL.getD c 0).toNat)

/-- What the tables hold: `2^(K·(B-c-1/2))·Γ(A+B)/(Γ(A)·Γ(1+B)·l^B)`. -/
noncomputable def ggG (c : ℕ) (A B : ℝ) : ℝ :=
  Real.exp (kcV c * Real.log 2 * (B - c - 1 / 2) + (Real.log (Real.Gamma (A + B)) - Real.log (Real.Gamma A) - Real.log (Real.Gamma (1 + B)) -
    B * Real.log (A + (B - 1) / 2)))

/-! ## Derivatives of the series -/

private theorem t1_scl (w : ℝ) (j : ℤ) : ∀ r : List ℤ, t1 Alg.re w (r.map (· * j)) = j * t1 Alg.re w r
  | [] => by simp [t1, tab, re_c]
  | [a] => by simp [t1, tab, re_c, mul_comm]
  | a :: c :: l => by
    have i := t1_scl w j (c :: l)
    simp only [t1, List.map_cons, tab, re_fo, re_add, re_mul, re_c] at i ⊢
    rw [i]; push_cast; ring

private theorem ser_deriv (w x : ℝ) : ∀ (L : List (List ℤ)) (j : ℕ), HasDerivAt (fun x => x ^ (j + 1) * tab Alg.re x (t1 Alg.re w) L)
    (x ^ j * tab Alg.re x (t1 Alg.re w) (sclT (j + 1) L)) x
  | [], j => by simpa [tab, re_c, sclT] using hasDerivAt_const x (0 : ℝ)
  | [a], j => by
    simp only [tab, sclT, t1_scl]
    refine ((hasDerivAt_pow (j + 1) x).mul_const _).congr_deriv ?_
    push_cast; ring
  | a :: c :: l, j => by
    have i := ser_deriv w x (c :: l) (j + 1)
    have h := ((hasDerivAt_pow (j + 1) x).mul_const (t1 Alg.re w a)).add i
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [tab, re_fo, re_add, re_mul, Pi.add_apply]; ring
    · simp only [sclT, tab, re_fo, re_add, re_mul, t1_scl]
      push_cast; ring

private theorem dl_deriv (x : ℝ) : ∀ (L : List ℤ) (j : ℕ), HasDerivAt (fun x => x ^ (j + 1) * t1 Alg.re x L) (x ^ j * t1 Alg.re x (dList (j + 1) L)) x
  | [], j => by simpa [t1, tab, re_c, dList] using hasDerivAt_const x (0 : ℝ)
  | [a], j => by
    simp only [t1, tab, dList, re_c]
    refine ((hasDerivAt_pow (j + 1) x).mul_const _).congr_deriv ?_
    push_cast; ring
  | a :: c :: l, j => by
    have i := dl_deriv x (c :: l) (j + 1)
    have h := ((hasDerivAt_pow (j + 1) x).mul_const (a : ℝ)).add i
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [t1, tab, re_fo, re_add, re_mul, re_c, Pi.add_apply]; ring
    · simp only [t1, dList, tab, re_fo, re_add, re_mul, re_c]
      push_cast; ring

private theorem lip {f : ℝ → ℝ} {a b C : ℝ} (h : ∀ x ∈ Set.uIcc a b, ∃ d, HasDerivAt f d x ∧ |d| ≤ C) : |f b - f a| ≤ C * |b - a| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (C := C) (s := Set.uIcc a b) (x := a) (y := b)
    (fun x hx => (h x hx).choose_spec.1.differentiableAt)
    (fun x hx => by rw [(h x hx).choose_spec.1.deriv]; exact (h x hx).choose_spec.2) (convex_uIcc a b) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Real.norm_eq_abs] using this

private theorem in_z : zI.In 0 := by simpa [zI] using Iv.in_pt 0 (q := 1) one_pos

private theorem rel {r d l e : ℝ} (h : |d - l * r| ≤ e * r) (r1 : 1 ≤ r) : |d / r - l| ≤ e := by
  have r0 : 0 < r := by linarith only [r1]
  rw [show d / r - l = (d - l * r) / r by field_simp, abs_div, abs_of_pos r0, div_le_iff₀ r0]; exact h

/-! ## The closer polynomial -/

section
variable {c : ℕ} {s n : ℝ}

private theorem in01 (h0 : 0 ≤ s) (h1 : s < 1) : (⟨0, 1, 1, 1⟩ : Iv).In s :=
  Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [h0]) (by push_cast; linarith only [h1])

private theorem inM (h0 : 0 ≤ n) (hM : 0 < ggM c) (h1 : n * ggM c < 1) : (⟨0, 1, 1, ggM c⟩ : Iv).In n :=
  Iv.in_up (by norm_num) (Int.natCast_pos.2 hM) (by push_cast; linarith only [h0]) (by push_cast; exact h1)

private theorem along_n (h : ggNOK c = true) (s0 : 0 ≤ s) (s1 : s < 1) (hM : 0 < ggM c) (n0 : 0 ≤ n) (n1 : n * ggM c < 1) :
    1 ≤ t2 Alg.re n s (ggR c) ∧ 1 ≤ t2 Alg.re 0 s (ggR c) ∧
    |Real.log (t2 Alg.re n s (ggR c)) - (c + s) * lnS (c + s) n - Real.log (t2 Alg.re 0 s (ggR c))| ≤ 1 / 2 ^ 54 * n := by
  have M0 : (0 : ℝ) < ggM c := by exact_mod_cast hM
  have sp := fun x (h0 : 0 ≤ x) (h1 : x ≤ n) => ggNBox_spec h (by norm_num) (inM h0 hM ((mul_le_mul_of_nonneg_right h1 M0.le).trans_lt n1)) (in01 s0 s1) in_z
  refine ⟨(sp n n0 le_rfl).choose_spec.2.2, (sp 0 le_rfl n0).choose_spec.2.2, ?_⟩
  have := lip (f := fun x => Real.log (t2 Alg.re x s (ggR c)) - (c + s) * lnS (c + s) x) (a := 0) (b := n) (C := 1 / 2 ^ 54) fun x hx => by
    rw [Set.uIcc_of_le n0] at hx
    obtain ⟨d, e1, e2, e3⟩ := sp x hx.1 hx.2
    have k := ((ser_deriv ((c + s) ^ 2) x gsT 0).div_const (gsD : ℝ)).const_mul (c + s)
    refine ⟨_, (e1.log (by linarith only [e3])).sub ((k.congr_deriv (g' := (c + s) * tab Alg.re x (t1 Alg.re ((c + s) ^ 2)) gsE / gsD) ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)), rel e2 e3⟩
    · rw [pow_zero, one_mul, gsE, mul_div_assoc]
    · simp only [lnS, zero_add, pow_one]
  simpa [lnS, abs_of_nonneg n0] using this

private theorem t2_zero : ∀ R : List (List ℤ), t2 Alg.re 0 s R = t1 Alg.re s (R.headD [])
  | [] => by simp [t2, t1, tab]
  | [a] => by simp [t2, tab]
  | a :: b :: l => by simp [t2, tab, re_fo, re_add, re_mul]

private theorem along_s (h : ggUOK c = true) (s0 : 0 ≤ s) (s1 : s < 1) :
    1 ≤ t2 Alg.re 0 (1 / 2) (ggR c) ∧
    |Real.log (t2 Alg.re 0 s (ggR c)) - Real.log (t2 Alg.re 0 (1 / 2) (ggR c)) - (s - 1 / 2) * ((ggK.getD c 0 : ℤ) : ℝ) / 2 ^ 100 +
      (s - 1 / 2) * t1 Alg.re (s - 1 / 2) (ggL c) / 2 ^ 100| ≤ 1 / 2 ^ 60 * |s - 1 / 2| := by
  simp only [t2_zero]
  have sp := fun x (h0 : 0 ≤ x) (h1 : x < 1) => ggUBox_spec h (by norm_num) (in01 h0 h1) in_z in_z
  refine ⟨(sp (1 / 2) (by norm_num) (by norm_num)).choose_spec.2.2, ?_⟩
  have := lip (f := fun x => Real.log (t1 Alg.re x ((ggR c).headD [])) - (x - 1 / 2) * (((ggK.getD c 0 : ℤ) : ℝ) / 2 ^ 100) +
      (x - 1 / 2) ^ (0 + 1) * t1 Alg.re (x - 1 / 2) (ggL c) / 2 ^ 100) (a := 1 / 2) (b := s) (C := 1 / 2 ^ 60) fun x hx => by
    have x0 : 0 ≤ x := le_trans (le_min (by norm_num) s0) hx.1
    have x1 : x < 1 := lt_of_le_of_lt hx.2 (max_lt (by norm_num) s1)
    obtain ⟨d, e1, e2, e3⟩ := sp x x0 x1
    have k := ((dl_deriv (x - 1 / 2) (ggL c) 0).comp_sub_const x (1 / 2)).div_const (2 ^ 100 : ℝ)
    have k2 := ((hasDerivAt_id x).sub_const (1 / 2)).mul_const (((ggK.getD c 0 : ℤ) : ℝ) / 2 ^ 100)
    refine ⟨_, ((e1.log (by linarith only [e3])).sub k2).add k, ?_⟩
    have := rel e2 e3
    rw [pow_zero, one_mul, one_mul, sub_add]
    exact this
  refine le_of_eq_of_le (congrArg _ ?_) this
  simp only [sub_self, zero_mul, zero_add, pow_one, sub_zero, zero_div, add_zero]
  ring

private theorem ggAv_re : (ggAv c : ℝ) = t1 Alg.re (1 / 2) ((ggR c).headD []) / 2 ^ 100 * (2 * (c + 1) - 1 : ℕ)‼ / 2 ^ (c + 1) := by
  have : ∀ l : List ℤ, ((t1 (α := ℚ) ⟨fun z => z, fun z x => z * x, (· + ·), (· * ·), fun a k => k a⟩ (1 / 2 : ℚ) l : ℚ) : ℝ) = t1 Alg.re (1 / 2) l := by
    intro l
    induction l with
    | nil => simp [t1, tab, re_c]
    | cons a l ih => cases l with
      | nil => simp [t1, tab, re_c]
      | cons b l =>
        simp only [t1, tab, re_fo, re_add, re_mul, re_c] at ih ⊢
        push_cast
        rw [ih]
  rw [ggAv]; push_cast; rw [this]

private theorem anchor (h : ggAOK c = true) (r1 : 1 ≤ t2 Alg.re 0 (1 / 2) (ggR c)) :
    |Real.log (t2 Alg.re 0 (1 / 2) (ggR c)) - 100 * Real.log 2 + Real.log (Real.Gamma (c + 3 / 2))| ≤ 1 / 2 ^ 61 := by
  simp only [ggAOK, decide_eq_true_eq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have a0 : (0 : ℝ) < ggAv c := by exact_mod_cast h0
  have a1 : (1 - 1 / 2 ^ 61 : ℝ) ≤ ggAv c ^ 2 * Mathri.Real.piLo270 := by have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have a2 : (ggAv c : ℝ) ^ 2 * Mathri.Real.piHi270 ≤ 1 + 1 / 2 ^ 61 := by have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  have g : Real.Gamma (c + 3 / 2) = (2 * (c + 1) - 1 : ℕ)‼ * √Real.pi / 2 ^ (c + 1) := by
    rw [← Real.Gamma_nat_add_half]; congr 1; push_cast; ring
  have G0 : 0 < Real.Gamma (c + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have r0 : 0 < t2 Alg.re 0 (1 / 2) (ggR c) := by linarith only [r1]
  have e : t2 Alg.re 0 (1 / 2) (ggR c) / 2 ^ 100 * Real.Gamma (c + 3 / 2) = ggAv c * √Real.pi := by
    rw [g, ggAv_re, t2_zero]; ring
  have sq : (ggAv c * √Real.pi) ^ 2 = ggAv c ^ 2 * Real.pi := by rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
  have p1 := a1.trans (mul_le_mul_of_nonneg_left Mathri.Real.piLo270_lt.le (sq_nonneg (ggAv c : ℝ)))
  have p2 := (mul_le_mul_of_nonneg_left Mathri.Real.lt_piHi270.le (sq_nonneg (ggAv c : ℝ))).trans a2
  have l1 : Real.log (t2 Alg.re 0 (1 / 2) (ggR c)) - 100 * Real.log 2 + Real.log (Real.Gamma (c + 3 / 2)) = Real.log (ggAv c ^ 2 * Real.pi) / 2 := by
    rw [← sq, Real.log_pow, ← e, Real.log_mul (by positivity) G0.ne', Real.log_div r0.ne' (by positivity), Real.log_pow]; push_cast; ring
  rw [l1]
  generalize (ggAv c : ℝ) ^ 2 * Real.pi = q at *
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) p1
  have u := Real.log_le_sub_one_of_pos q0
  have v := Real.one_sub_inv_le_log_of_pos q0
  have w : q⁻¹ ≤ 1 + 2 / 2 ^ 61 := by
    rw [inv_le_iff_one_le_mul₀ q0]
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left p1 (by norm_num))
  rw [abs_le]; constructor <;> linarith only [u, v, w, p2]

private def ggKOK (c : ℕ) : Bool :=
  let z : ℚ := (iv (kcH.getD c 0) + iv (kcL.getD c 0) : ℤ)
  ivOK (kcH.getD c 0) && ivOK (kcL.getD c 0) &&
    decide (0 ≤ z ∧ ((ggK.getD c 0 : ℤ) - 512 : ℚ) * 2 ^ 30 ≤ z * Mathri.Real.ln2Lo ∧ z * Mathri.Real.ln2Hi ≤ ((ggK.getD c 0 : ℤ) + 512 : ℚ) * 2 ^ 30)

private theorem kc_near (h : ggKOK c = true) : |kcV c * Real.log 2 - ((ggK.getD c 0 : ℤ) : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 90 := by
  simp only [ggKOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  have e : (((iv (kcH.getD c 0) + iv (kcL.getD c 0) : ℤ) : ℚ) : ℝ) = 2 ^ 130 * kcV c := by
    rw [kcV, mul_add, ← ivOK_spec h1, ← ivOK_spec h2]; push_cast; rfl
  generalize ((iv (kcH.getD c 0) + iv (kcL.getD c 0) : ℤ) : ℚ) = z at *
  generalize ggK.getD c 0 = K at *
  have a3 := (Rat.cast_le (K := ℝ)).2 h3
  have a4 := (Rat.cast_le (K := ℝ)).2 h4
  have a5 := (Rat.cast_le (K := ℝ)).2 h5
  have l := Mathri.Real.ln2_mem
  rw [Rat.cast_mul z, e] at a4 a5
  rw [e] at a3
  have b1 := a4.trans (mul_le_mul_of_nonneg_left l.1 (by simpa using a3))
  have b2 := (mul_le_mul_of_nonneg_left l.2 (by simpa using a3)).trans a5
  push_cast at b1 b2
  rw [abs_le]
  constructor <;> linarith only [b1, b2]

/-- The logarithm of the closer polynomial. -/
private theorem near_log {A : ℝ} {e : ℕ} (h1 : ggNOK c = true) (h2 : ggUOK c = true) (h3 : ggAOK c = true) (h4 : ggLOK c = true) (h5 : ggKOK c = true)
    (h6 : gsBox (gsD * 2 ^ e) 1296 ⟨1100, 72, 18, ⟨0, 100, 1, 749 + 50 * c⟩, ⟨c * c, 201 * (c + 1) ^ 2, 1, 200⟩, ⟨0, 0, 1, 0⟩⟩ = true)
    (he : (c + 1) * 2 ^ e * 2 ^ 94 ≤ 3 * (15 + c) ^ 34) (s0 : 0 ≤ s) (s1 : s < 1) (B0 : 0 < c + s) (hA : 8 ≤ A) (hn : n = 1 / (A + (c + s - 1) / 2) ^ 2) :
    1 ≤ t2 Alg.re n s (ggR c) ∧ |Real.log (t2 Alg.re n s (ggR c) / 2 ^ 100) - Real.log (ggG c A (c + s))| ≤ 6 / 2 ^ 60 := by
  obtain ⟨l, hl⟩ : ∃ l, l = A + (c + s - 1) / 2 := ⟨_, rfl⟩
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have l1 : (15 + c) / 2 ≤ l := by linarith only [hl, hA, s0]
  have l0 : 0 < l := by linarith only [l1, c0]
  rw [← hl] at hn
  have n0 : 0 ≤ n := by rw [hn]; positivity
  have M56 : 56 ≤ ggM c := by
    rw [ggM, Nat.le_div_iff_mul_le (by norm_num)]
    have := Nat.pow_le_pow_left (Nat.le_add_right 15 c) 2
    omega
  have MR : (ggM c : ℝ) ≤ ((15 + c) ^ 2 - 1) / 4 := by
    have := Nat.cast_div_le (α := ℝ) (m := (15 + c) ^ 2 - 1) (n := 4)
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] at this
    push_cast at this; exact this
  have n1 : n * ggM c < 1 := by
    rw [hn, one_div_mul_eq_div, div_lt_one (by positivity)]
    have := pow_le_pow_left₀ (by positivity) l1 2
    linarith only [this, MR]
  have n2 : n ≤ 1 / 56 := by
    have : n * 56 ≤ n * ggM c := mul_le_mul_of_nonneg_left (by exact_mod_cast M56) n0
    linarith only [this, n1]
  obtain ⟨r1, r2, a⟩ := along_n h1 s0 s1 (by omega) n0 n1
  obtain ⟨r3, b⟩ := along_s h2 s0 s1
  have d := anchor h3 r3
  have hs : |s - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [s0], by linarith only [s1]⟩
  simp only [ggLOK, decide_eq_true_eq] at h4
  have g := lgE_spec (ggc_pos c) (by rw [lt_div_iff₀ (by norm_num)]; push_cast; have : (0 : ℚ) ≤ c := c.cast_nonneg; linarith only [this]) h4 hs
  push_cast at g
  rw [show (2 * (c : ℝ) + 3) / 2 + (s - 1 / 2) = 1 + (c + s) by ring, show (2 * (c : ℝ) + 3) / 2 = c + 3 / 2 by ring] at g
  have hq : A = l + (1 - (c + s)) / 2 := by rw [hl]; ring
  have hp : A + (c + s) = l + (1 + (c + s)) / 2 := by rw [hl]; ring
  have f := gs_near (B := c + s) (C := 2 ^ e) (X := 2 / (15 + c)) B0 (fun x h0 h1 => by
    rw [le_div_iff₀ (by positivity)] at h1
    have := gsBox_spec h6 (by norm_num) (x := x) (w := (c + s) ^ 2) (z := 0)
      (Iv.in_up (by norm_num) (by show (0 : ℤ) < 749 + 50 * c; positivity) (by push_cast; linarith only [h0])
        (by push_cast; rcases h0.eq_or_lt with t | t; · { rw [← t]; norm_num }; · linarith only [h1, t]))
      (Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [mul_nonneg c0 s0, sq_nonneg s])
        (by push_cast; have := pow_le_pow_left₀ B0.le (by linarith only [s1] : c + s ≤ c + 1) 2
            linarith only [this, sq_pos_of_pos (by positivity : (0 : ℝ) < c + 1)]))
      in_z h0 ?_
    · have D0 : (0 : ℝ) < gsD := by norm_num [gsD]
      rwa [Nat.cast_mul, mul_div_cancel_left₀ _ D0.ne', Nat.cast_pow, Nat.cast_ofNat] at this
    · have u : (c + s) * x ≤ 2 := by
        have := mul_le_mul_of_nonneg_right (by linarith only [s1] : c + s ≤ 15 + c) h0
        linarith only [this, h1]
      have := mul_nonneg (by linarith only [u] : 0 ≤ 2 - (c + s) * x) (by have := mul_nonneg B0.le h0; linarith only [this] : 0 ≤ 2 + (c + s) * x)
      rcases h0.eq_or_lt with t | t
      · rw [← t]; norm_num
      · linarith only [this, t, sq_nonneg x]) l0
    (by rw [div_le_div_iff₀ l0 (by positivity)]; linarith only [l1]) (by rw [← hq]; linarith only [hA])
  have f1 : |gsF (c + s) l| ≤ 3 / 2 ^ 60 := by
    refine f.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have p := pow_le_pow_left₀ (by positivity) l1 34
    have he' : ((c : ℝ) + 1) * 2 ^ e * 2 ^ 94 ≤ 3 * (15 + c) ^ 34 := by exact_mod_cast he
    have q := mul_le_mul_of_nonneg_right (by linarith only [s1] : c + s ≤ c + 1) (by positivity : (0 : ℝ) ≤ 2 ^ e)
    rw [div_pow] at p
    generalize ((15 : ℝ) + c) ^ 34 = y at *
    linarith only [p, he', q]
  have kk : |kcV c * Real.log 2 - ((ggK.getD c 0 : ℤ) : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 90 := kc_near h5
  have k2 := mul_le_mul kk hs (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at k2
  have v : lnS (c + s) n = gsV ((c + s) ^ 2) (1 / l) := by rw [lnS, gsV, one_div_pow, hn]
  refine ⟨r1, ?_⟩
  rw [ggG, Real.log_exp, Real.log_div (by linarith only [r1]) (by positivity), Real.log_pow, ← hl, show c + s - c - 1 / 2 = s - 1 / 2 by ring]
  rw [gsF, ← hp, ← hq, ← v] at f1
  have m1 := mul_le_mul_of_nonneg_left n2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54)
  have m2 := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 60)
  have m3 := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 61)
  have a' := abs_le.1 (a.trans m1)
  have b' := abs_le.1 (b.trans m2)
  have g' := abs_le.1 (g.trans m3)
  rw [abs_le] at d f1 k2 ⊢
  push_cast
  constructor <;> linarith only [a'.1, a'.2, b'.1, b'.2, g'.1, g'.2, d.1, d.2, f1.1, f1.2, k2.1, k2.2]

end

private theorem checks : ∀ c < 8, ggOK c = true ∧ ggNOK c = true ∧ ggKOK c = true ∧ ∃ e : ℕ, (c + 1) * 2 ^ e * 2 ^ 94 ≤ 3 * (15 + c) ^ 34 ∧
    gsBox (gsD * 2 ^ e) 1296 ⟨1100, 72, 18, ⟨0, 100, 1, 749 + 50 * c⟩, ⟨c * c, 201 * (c + 1) ^ 2, 1, 200⟩, ⟨0, 0, 1, 0⟩⟩ = true := by
  have k : ∀ c < 8, ggKOK c = true := by decide +kernel
  intro c hc
  have k := k c hc
  interval_cases c
  · exact ⟨cGG0, cGGN0, k, 34, by norm_num, cGamS0⟩
  · exact ⟨cGG1, cGGN1, k, 32, by norm_num, cGamS1⟩
  · exact ⟨cGG2, cGGN2, k, 32, by norm_num, cGamS2⟩
  · exact ⟨cGG3, cGGN3, k, 32, by norm_num, cGamS3⟩
  · exact ⟨cGG4, cGGN4, k, 30, by norm_num, cGamS4⟩
  · exact ⟨cGG5, cGGN5, k, 40, by norm_num, cGamS5⟩
  · exact ⟨cGG6, cGGN6, k, 48, by norm_num, cGamS6⟩
  · exact ⟨cGG7, cGGN7, k, 56, by norm_num, cGamS7⟩

private theorem cell {m : ℕ} {x : ℝ} {M : ℤ} (hM : 0 < M) (h0 : 0 ≤ x) (h1 : x * M < m) : ∃ i < m, (⟨i, i + 1, M, M⟩ : Iv).In x := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have y0 : 0 ≤ x * M := mul_nonneg h0 M0.le
  refine ⟨⌊x * M⌋₊, (Nat.floor_lt y0).2 h1, Iv.in_up hM hM ?_ ?_⟩
  · push_cast; exact Nat.floor_le y0
  · push_cast; exact Nat.lt_floor_add_one _

/-- **The tables of `G`.** -/
theorem gg_near {A B : ℝ} {c : ℕ} (hc : c < 8) (hA : 8 ≤ A) (B0 : 0 < B) (cB : c ≤ B) (Bc : B < c + 1) :
    |ggQ c (B - c) (1 / (A + (B - 1) / 2) ^ 2) - ggG c A B| ≤ 27 / 2 ^ 60 * ggG c A B := by
  obtain ⟨h1, h2, h3, e, h4, h5⟩ := checks c hc
  simp only [ggOK, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := h1
  obtain ⟨s, hs⟩ : ∃ s, s = B - c := ⟨_, rfl⟩
  obtain rfl : B = c + s := by rw [hs]; ring
  obtain ⟨n, hn⟩ : ∃ n, n = 1 / (A + (c + s - 1) / 2) ^ 2 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by linarith only [cB]
  have s1 : s < 1 := by linarith only [Bc]
  obtain ⟨r1, a⟩ := near_log h2 w4 w2 w3 h3 h5 h4 s0 s1 B0 hA hn
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have M56 : 0 < ggM c := by
    rw [ggM]; have := Nat.pow_le_pow_left (Nat.le_add_right 15 c) 2; omega
  have MR : (ggM c : ℝ) ≤ ((15 + c) ^ 2 - 1) / 4 := by
    have := Nat.cast_div_le (α := ℝ) (m := (15 + c) ^ 2 - 1) (n := 4)
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] at this
    push_cast at this; exact this
  have l1 : (15 + c) / 2 ≤ A + (c + s - 1) / 2 := by linarith only [hA, s0]
  have n0 : 0 ≤ n := by rw [hn]; positivity
  have n1 : n * ggM c < 1 := by
    have l0 : 0 < A + (c + s - 1) / 2 := by linarith only [l1, c0]
    rw [hn, one_div_mul_eq_div, div_lt_one (by positivity)]
    have := pow_le_pow_left₀ (by positivity) l1 2
    linarith only [this, MR]
  obtain ⟨i, i1, i2⟩ := cell (m := 4) (M := 4) (x := s) (by norm_num) s0 (by push_cast; linarith only [s1])
  obtain ⟨j, j1, j2⟩ := cell (m := 2) (M := 2 * ggM c) (x := n) (by omega) n0 (by push_cast; linarith only [n1])
  simp only [ggPOK, List.all_eq_true, List.mem_range] at w5
  have p := ggPBox_spec w1 (w5 i i1 j j1) (by norm_num) i2 j2 in_z
  rw [← hs, ← hn]
  generalize t2 Alg.re n s (ggR c) = r at *
  have G0 : 0 < ggG c A (c + s) := Real.exp_pos _
  generalize ggG c A (c + s) = G at *
  have r0 : 0 < r / 2 ^ 100 := by positivity
  generalize r / 2 ^ 100 = q at *
  generalize ggQ c s n = P at *
  rw [← Real.log_div r0.ne' G0.ne'] at a
  have b := Real.abs_exp_sub_one_sub_id_le (a.trans (by norm_num))
  rw [Real.exp_log (div_pos r0 G0)] at b
  have b2 := b.trans ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) a 2))
  have a' := abs_le.1 a
  have b' := abs_le.1 b2
  have q1 : q / G ≤ 1 + 13 / 2 ^ 61 := by norm_num at a' b' ⊢; linarith only [a'.2, b'.2]
  have q2 : 1 - 13 / 2 ^ 61 ≤ q / G := by norm_num at a' b' ⊢; linarith only [a'.1, b'.1]
  rw [div_le_iff₀ G0] at q1
  rw [le_div_iff₀ G0] at q2
  rw [abs_le] at p ⊢
  push_cast at p
  constructor <;> linarith only [p.1, p.2, q1, q2, G0]

end Mathri.Special.BetaincReg.F64
