/-
What the proofs of the binary64 Fresnel integrals share: a value of a straight-line program against its ideal
(`avAt`, `at_good`), a polynomial check on `[0, 2r/2^s]` (`polyPos`), and the power series in `x⁴` (`cS`, `cC`).
-/
module

public import Mathri.Special.Fresnel.F64.Fn
public import Mathri.Special.F64.SLRun
public import Mathri.Real.PiBounds
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Poly Mathri.Special.F64 Mathri.Real Mathri.Special.Fresnel FloatLib.Floats Finset

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- The bounds of the value `i` after a run. -/
def avAt (c : SL.Cfg) (ops : List SL.Op) (as : List SL.AV) (i : ℕ) : Option SL.AV :=
  match SL.absRun c ops as with
  | some rs => rs[i]?
  | none => none

theorem at_good {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {ops : List SL.Op} {as : List SL.AV} {i : ℕ} {a : SL.AV}
    (h : avAt c ops as i = some a) {xs : List Binary64} {Xs : List ℝ} (hg : SL.Goods ρ as xs Xs) :
    a.Good ρ (out ops xs i) ((SL.irun ops xs Xs).getD i 0) := by
  unfold avAt at h
  split at h
  swap; · exact absurd h (by simp)
  rename_i rs hr
  exact SL.goods_get (SL.absRun_good ok ops hg hr) h

/-- The value `i` has `ρ^p` and an error of at most `E·ρ^p`. -/
def erOK (c : SL.Cfg) (ops : List SL.Op) (as : List SL.AV) (i p E : ℕ) : Bool :=
  match avAt c ops as i with
  | some a => decide (a.p = p ∧ a.e ≤ E)
  | none => false

theorem er_spec {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {ops : List SL.Op} {as : List SL.AV} {i p E : ℕ}
    (h : erOK c ops as i p E = true) {xs : List Binary64} {Xs : List ℝ} (hg : SL.Goods ρ as xs Xs) :
    Fin64 (out ops xs i) ∧ |val (out ops xs i) - (SL.irun ops xs Xs).getD i 0| ≤ E / 2 ^ 256 * ρ ^ p := by
  unfold erOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i a ha
  obtain ⟨hp, he⟩ := of_decide_eq_true h
  obtain ⟨f, H⟩ := at_good ok ha hg
  refine ⟨f, ?_⟩
  have := H.e
  rw [hp, SL.S_eq] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (pow_nonneg ok.nonneg p))

/-- A value that is its own ideal. -/
theorem ex_spec {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {ops : List SL.Op} {as : List SL.AV} {i p : ℕ}
    (h : erOK c ops as i p 0 = true) {xs : List Binary64} {Xs : List ℝ} (hg : SL.Goods ρ as xs Xs) :
    Fin64 (out ops xs i) ∧ val (out ops xs i) = (SL.irun ops xs Xs).getD i 0 := by
  obtain ⟨f, e⟩ := er_spec ok h hg
  rw [Nat.cast_zero, zero_div, zero_mul] at e
  exact ⟨f, sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm e (abs_nonneg _)))⟩

/-! ## Polynomials on one side -/

/-- `|w(t) - Σ_{j<N} a_j·t^j| ≤ E/2^P` for `0 ≤ t ≤ 2r/2^s ≤ 1/2`. -/
def polyPos (P : ℕ) (a : ℕ → ℚ) (N : ℕ) (ws : List ℕ) (s : ℕ) (r : ℤ) (E : ℕ) : Bool :=
  decide (ws.length ≤ N ∧ 4 * r ≤ 2 ^ s ∧ 2 ≤ E) && ws.all isFinW && supIv s r r (difL P a 0 N ws) (E - 2)

theorem polyPos_spec {P N s E : ℕ} {a : ℕ → ℚ} {ws : List ℕ} {r : ℤ} (h : polyPos P a N ws s r E = true) {t : ℝ}
    (h0 : 0 ≤ t) (ht : t ≤ 2 * (r : ℝ) / 2 ^ s) : |evw ws t - ∑ j ∈ range N, (a j : ℝ) * t ^ j| ≤ E / 2 ^ P := by
  simp only [polyPos, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hr, hE⟩, hf⟩, hs⟩ := h
  have hr' : 4 * (r : ℝ) ≤ 2 ^ s := by exact_mod_cast hr
  have ht2 : |t| ≤ 1 / 2 := by
    rw [abs_of_nonneg h0]
    exact ht.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hr'])
  have k1 := supIv_spec hs (t := t) (by rw [sub_self, zero_div]; exact h0) (by rw [← two_mul]; exact ht)
  have k2 := difL_spec (P := P) (a := a) ht2 (k := 0) hl hf
  simp only [zero_add] at k2
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  rw [Nat.cast_sub hE, Nat.cast_two] at k1
  rw [le_div_iff₀ hP, mul_comm]
  nth_rewrite 1 [← abs_of_pos hP]
  rw [← abs_mul]
  set X := (2 : ℝ) ^ P * (evw ws t - ∑ j ∈ range N, (a j : ℝ) * t ^ j)
  have := abs_add_le (X - ev (difL P a 0 N ws) t) (ev (difL P a 0 N ws) t)
  rw [sub_add_cancel] at this
  linarith only [this, k1, k2]

/-- A polynomial changes by at most `L` times the change of its argument. -/
theorem poly_lip {a : ℕ → ℚ} {N : ℕ} {r L : ℚ} (h : ∑ j ∈ range N, |a j| * (j * r ^ (j - 1)) ≤ L) {s t : ℝ}
    (hs : |s| ≤ r) (ht : |t| ≤ r) : |∑ j ∈ range N, (a j : ℝ) * s ^ j - ∑ j ∈ range N, (a j : ℝ) * t ^ j| ≤ L * |s - t| := by
  have h' : ∑ j ∈ range N, |(a j : ℝ)| * (j * (r : ℝ) ^ (j - 1)) ≤ L := by exact_mod_cast h
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h' (abs_nonneg _)))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_pow_sub_pow_le s t j).trans ?_) (abs_nonneg _)
  rw [mul_comm |s - t|, mul_assoc, mul_comm |s - t|, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((abs_nonneg s).trans (le_max_left _ _))
    (max_le hs ht) _) (Nat.cast_nonneg _)) (abs_nonneg _)

/-! ## The power series -/

/-- `π/2`. -/
def pH : ℚ := piLo270 / 2

theorem pH_near : 0 ≤ (pH : ℝ) ∧ (pH : ℝ) ≤ 158 / 100 ∧ |Real.pi / 2 - pH| ≤ 1 / 2 ^ 200 := by
  have h1 : ((pH : ℚ) : ℝ) ≤ ((158 / 100 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
  have h2 : ((piHi270 - piLo270 : ℚ) : ℝ) ≤ ((1 / 2 ^ 200 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
  have e : (pH : ℝ) = piLo270 / 2 := by unfold pH; push_cast; rfl
  have a := piLo270_lt
  have b := lt_piHi270
  push_cast at h1 h2
  refine ⟨by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ pH), h1, ?_⟩
  rw [e, abs_of_nonneg (by linarith only [a])]
  linarith only [a, b, h2]

/-- The coefficients of `S(x)/x³` and `C(x)/x` in `x⁴`. -/
def cS (k : ℕ) : ℚ := (-1) ^ k * pH ^ (2 * k + 1) / ((2 * k + 1).factorial * (4 * k + 3))
def cC (k : ℕ) : ℚ := (-1) ^ k * pH ^ (2 * k) / ((2 * k).factorial * (4 * k + 1))

theorem sg_odd (k : ℕ) : sg true (2 * k) = 0 ∧ sg true (2 * k + 1) = (-1) ^ k := by
  unfold sg
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show 2 * (2 * m) % 4 = 0 by omega, show (2 * (2 * m) + 1) % 4 = 1 by omega, pow_mul]; simp
  · rw [show 2 * (2 * m + 1) % 4 = 2 by omega, show (2 * (2 * m + 1) + 1) % 4 = 3 by omega, pow_succ, pow_mul]; simp

theorem sg_even (k : ℕ) : sg false (2 * k) = (-1) ^ k ∧ sg false (2 * k + 1) = 0 := by
  unfold sg
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show 2 * (2 * m) % 4 = 0 by omega, show (2 * (2 * m) + 1) % 4 = 1 by omega, pow_mul]; simp
  · rw [show 2 * (2 * m + 1) % 4 = 2 by omega, show (2 * (2 * m + 1) + 1) % 4 = 3 by omega, pow_succ, pow_mul]; simp

private theorem piS (x : ℝ) : ∀ m : ℕ, x * pi' true (2 * m) (pH * x ^ 2) = x ^ 3 * ∑ k ∈ range m, (cS k : ℝ) * (x ^ 4) ^ k
  | 0 => by simp [pi']
  | m + 1 => by
    have ih := piS x m
    unfold pi' at ih ⊢
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, mul_add, mul_add, ih, mul_add,
      (sg_odd m).1, (sg_odd m).2]
    unfold cS; push_cast
    field_simp; ring

private theorem piC (x : ℝ) : ∀ m : ℕ, x * pi' false (2 * m) (pH * x ^ 2) = x * ∑ k ∈ range m, (cC k : ℝ) * (x ^ 4) ^ k
  | 0 => by simp [pi']
  | m + 1 => by
    have ih := piC x m
    unfold pi' at ih ⊢
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, mul_add, mul_add, ih, mul_add,
      (sg_even m).1, (sg_even m).2]
    unfold cC; push_cast
    field_simp; ring

/-- `S(x) = x³·Σ`, `C(x) = x·Σ` for `0 ≤ x ≤ 1/2`. -/
theorem small_ser {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    |fresnelS x - x ^ 3 * ∑ k ∈ range 11, (cS k : ℝ) * (x ^ 4) ^ k| ≤ x ^ 3 / 2 ^ 80 ∧
      |fresnelC x - x * ∑ k ∈ range 11, (cC k : ℝ) * (x ^ 4) ^ k| ≤ x / 2 ^ 80 := by
  obtain ⟨p0, p1, p2⟩ := pH_near
  have hS := (fr_near true 22 h0 p0 p2).1
  have hC := (fr_near false 22 h0 p0 p2).1
  rw [show 22 = 2 * 11 by rfl, piS] at hS
  rw [show 22 = 2 * 11 by rfl, piC] at hC
  have x2 : x ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ h0 h1 2).trans (by norm_num)
  have x20 := pow_nonneg h0 2
  have t0 : 0 ≤ (pH : ℝ) * x ^ 2 := mul_nonneg p0 x20
  have t1 : (pH : ℝ) * x ^ 2 ≤ 2 / 5 := (mul_le_mul p1 x2 x20 (by norm_num)).trans (by norm_num)
  have t2 : (pH : ℝ) * x ^ 2 ≤ 158 / 100 * x ^ 2 := mul_le_mul_of_nonneg_right p1 x20
  have t3 : ((pH : ℝ) * x ^ 2) ^ 22 / (Nat.factorial 22 : ℕ) ≤ x ^ 2 / 2 ^ 81 := by
    rw [pow_succ]
    have q := mul_le_mul (pow_le_pow_left₀ t0 t1 21) t2 t0 (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    refine q.trans ?_
    have f : Nat.factorial 22 = 1124000727777607680000 := by decide +kernel
    rw [f]; norm_num; linarith only [x20]
  have key : (((pH : ℝ) * x ^ 2) ^ 22 / (Nat.factorial 22 : ℕ) + 1 / 2 ^ 200 * x ^ 2) * x ≤ x ^ 3 / 2 ^ 80 := by
    rw [show x ^ 3 / 2 ^ 80 = x ^ 2 / 2 ^ 80 * x by ring]
    refine mul_le_mul_of_nonneg_right ?_ h0
    norm_num at t3 ⊢; linarith only [t3, x20]
  refine ⟨hS.trans key, hC.trans (key.trans ?_)⟩
  rw [show x ^ 3 / 2 ^ 80 = x ^ 2 * (x / 2 ^ 80) by ring]
  exact mul_le_of_le_one_left (by positivity) (x2.trans (by norm_num))

end Mathri.Special.Fresnel.F64
