/-
Real numbers by integers in the kernel: a ball `⟨m, r⟩` of units `2^-P` holds `x` when `|2^P·x - m| ≤ r` (`In`). The
operations round down and count the loss: `lin a b d` (`(a·x + b·y)/d`), `mulB`. `forceB` evaluates a ball before
it is used. With them `expB` (`e^(±c)`, by its series) and `logB` (`log((q + p)/(q - p))`, by that of `artanh`), for
rational arguments.
-/
module

public import Mathri.Real.PolyBound
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathri.Real.ErfcxTay
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Ball

open Mathri.Poly

/-- Center and radius, in units of `2^-P`. -/
structure B where
  m : ℤ
  r : ℕ

/-- `b` holds `x`. -/
def In (P : ℕ) (b : B) (x : ℝ) : Prop := |2 ^ P * x - b.m| ≤ b.r

variable {P : ℕ} {X Y : B} {x y : ℝ}

def forceB {α : Type} (b : B) (k : B → α) : α := forceZ b.m fun m => forceN b.r fun r => k ⟨m, r⟩

@[simp] theorem forceB_eq {α : Type} (b : B) (k : B → α) : forceB b k = k b := by simp [forceB]

/-- `(a·x + b·y)/d`. -/
def lin (a b : ℤ) (d : ℕ) (X Y : B) : B :=
  ⟨(a * X.m + b * Y.m) / (d : ℤ), (a.natAbs * X.r + b.natAbs * Y.r) / d + 2⟩

theorem floor_err {d : ℕ} (hd : 0 < d) (a : ℤ) : |(a : ℝ) / d - ((a / (d : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm := Int.emod_add_mul_ediv a d
  have h0 := Int.emod_nonneg a (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos a (by exact_mod_cast hd : (0 : ℤ) < d)
  generalize a % (d : ℤ) = r at hm h0 h2
  generalize a / (d : ℤ) = t at hm ⊢
  have h0' : (0 : ℝ) ≤ r := by exact_mod_cast h0
  have h2' : (r : ℝ) ≤ d := by exact_mod_cast h2.le
  have e : (a : ℝ) / d - t = r / d := by rw [← hm]; push_cast; field_simp; ring
  rw [e, abs_of_nonneg (div_nonneg h0' hdR.le), div_le_one hdR]; exact h2'

theorem nat_div_err {d : ℕ} (hd : 0 < d) (a : ℕ) : (a : ℝ) / d ≤ ((a / d : ℕ) : ℝ) + 1 := by
  have := (abs_le.1 (floor_err hd a)).2
  have e : (((a : ℤ) / (d : ℤ) : ℤ) : ℝ) = ((a / d : ℕ) : ℝ) := by norm_cast
  rw [e] at this
  push_cast at this
  linarith only [this]

theorem lin_ok (hX : In P X x) (hY : In P Y y) (a b : ℤ) {d : ℕ} (hd : 0 < d) :
    In P (lin a b d X Y) ((a * x + b * y) / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := floor_err hd (a * X.m + b * Y.m)
  have h2 := nat_div_err hd (a.natAbs * X.r + b.natAbs * Y.r)
  have h3 := mul_le_mul_of_nonneg_left hX (abs_nonneg (a : ℝ))
  have h4 := mul_le_mul_of_nonneg_left hY (abs_nonneg (b : ℝ))
  rw [← abs_mul] at h3 h4
  simp only [In, lin]
  push_cast at h1 h2 ⊢
  simp only [Nat.cast_natAbs, Int.cast_abs] at h2
  have h5 : |(a * (2 ^ P * x - X.m) + b * (2 ^ P * y - Y.m)) / d| ≤ (|(a : ℝ)| * X.r + |(b : ℝ)| * Y.r) / d := by
    rw [abs_div, abs_of_pos hdR]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h3 h4)) hdR.le
  rw [show 2 ^ P * ((a * x + b * y) / d) - (((a * X.m + b * Y.m) / (d : ℤ) : ℤ) : ℝ) =
    (a * (2 ^ P * x - X.m) + b * (2 ^ P * y - Y.m)) / d +
      ((a * X.m + b * Y.m) / d - (((a * X.m + b * Y.m) / (d : ℤ) : ℤ) : ℝ)) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, h5]

/-- `x·y`. -/
def mulB (P : ℕ) (X Y : B) : B :=
  ⟨X.m * Y.m / ((2 ^ P : ℕ) : ℤ), (X.m.natAbs * Y.r + Y.m.natAbs * X.r + X.r * Y.r) / 2 ^ P + 2⟩

theorem mulB_ok (hX : In P X x) (hY : In P Y y) : In P (mulB P X Y) (x * y) := by
  have hp : 0 < 2 ^ P := Nat.two_pow_pos P
  have hdR : (0 : ℝ) < 2 ^ P := by positivity
  have h1 := floor_err hp (X.m * Y.m)
  have h2 := nat_div_err hp (X.m.natAbs * Y.r + Y.m.natAbs * X.r + X.r * Y.r)
  simp only [In, mulB] at hX hY ⊢
  push_cast at h1 h2 ⊢
  simp only [Nat.cast_natAbs, Int.cast_abs] at h2
  set u := 2 ^ P * x - (X.m : ℝ) with hu
  set v := 2 ^ P * y - (Y.m : ℝ) with hv
  have a1 := mul_le_mul_of_nonneg_left hY (abs_nonneg (X.m : ℝ))
  have a2 := mul_le_mul_of_nonneg_left hX (abs_nonneg (Y.m : ℝ))
  have a3 := mul_le_mul hX hY (abs_nonneg _) (Nat.cast_nonneg _)
  rw [← abs_mul] at a1 a2 a3
  have h5 : |(X.m * v + Y.m * u + u * v) / 2 ^ P| ≤
      (|(X.m : ℝ)| * Y.r + |(Y.m : ℝ)| * X.r + X.r * Y.r) / 2 ^ P := by
    rw [abs_div, abs_of_pos hdR]
    refine div_le_div_of_nonneg_right ?_ hdR.le
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)
  have ex : x = (X.m + u) / 2 ^ P := by rw [hu]; field_simp; ring
  have ey : y = (Y.m + v) / 2 ^ P := by rw [hv]; field_simp; ring
  have e : 2 ^ P * (x * y) - ((X.m * Y.m / 2 ^ P : ℤ) : ℝ) = (X.m * v + Y.m * u + u * v) / 2 ^ P +
      ((X.m : ℝ) * Y.m / 2 ^ P - ((X.m * Y.m / 2 ^ P : ℤ) : ℝ)) := by
    rw [ex, ey]; field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, h5]

theorem In.mono (h : In P X x) {r : ℕ} (hr : X.r ≤ r) : In P ⟨X.m, r⟩ x := h.trans (by exact_mod_cast hr)

/-- One more error. -/
def pad (X : B) (e : ℕ) : B := ⟨X.m, X.r + e⟩

theorem pad_ok (h : In P X x) {e : ℕ} (he : |y - x| ≤ e / 2 ^ P) : In P (pad X e) y := by
  have hdR : (0 : ℝ) < 2 ^ P := by positivity
  rw [le_div_iff₀ hdR] at he
  have h1 : |2 ^ P * (y - x)| ≤ e := by rw [abs_mul, abs_of_pos hdR]; linarith only [he]
  simp only [In, pad] at h ⊢
  rw [show 2 ^ P * y - (X.m : ℝ) = (2 ^ P * x - X.m) + 2 ^ P * (y - x) by ring]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add h h1)

/-- An integer. -/
def ofZ (P : ℕ) (n : ℤ) : B := ⟨n * ((2 ^ P : ℕ) : ℤ), 0⟩

theorem ofZ_ok (n : ℤ) : In P (ofZ P n) n := by
  simp only [In, ofZ]; push_cast; rw [mul_comm, sub_self, abs_zero]

/-- A rational number. -/
def ofQ (P : ℕ) (n : ℤ) (d : ℕ) : B := lin n 0 d (ofZ P 1) (ofZ P 0)

theorem ofQ_ok (n : ℤ) {d : ℕ} (hd : 0 < d) : In P (ofQ P n d) (n / d) := by
  have := lin_ok (ofZ_ok (P := P) 1) (ofZ_ok (P := P) 0) n 0 hd
  unfold ofQ; simpa using this

/-! ## The exponential -/

/-- The sum of `n` terms after the `k`th, `T`, and the next one. -/
def expGo (p : ℤ) (q : ℕ) : ℕ → ℕ → B → B → B × B
  | 0, _, T, S => (S, T)
  | n + 1, k, T, S => forceB (lin 1 1 1 S T) fun S => forceB (lin p 0 (q * (k + 1)) T T) fun T => expGo p q n (k + 1) T S

theorem expGo_ok {p : ℤ} {q : ℕ} (hq : 0 < q) : ∀ (n k : ℕ) (T S : B), In P T (((p : ℝ) / q) ^ k / k.factorial) →
    In P S (∑ j ∈ Finset.range k, ((p : ℝ) / q) ^ j / j.factorial) →
    In P (expGo p q n k T S).1 (∑ j ∈ Finset.range (k + n), ((p : ℝ) / q) ^ j / j.factorial) ∧
      In P (expGo p q n k T S).2 (((p : ℝ) / q) ^ (k + n) / (k + n).factorial)
  | 0, k, T, S, hT, hS => ⟨hS, hT⟩
  | n + 1, k, T, S, hT, hS => by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [expGo, forceB_eq]
    have h1 : In P (lin 1 1 1 S T) (∑ j ∈ Finset.range (k + 1), ((p : ℝ) / q) ^ j / j.factorial) := by
      have := lin_ok hS hT 1 1 one_pos
      rw [Finset.sum_range_succ]; simpa using this
    have h2 : In P (lin p 0 (q * (k + 1)) T T) (((p : ℝ) / q) ^ (k + 1) / (k + 1).factorial) := by
      have := lin_ok hT hT p 0 (Nat.mul_pos hq (Nat.succ_pos k))
      convert this using 1
      rw [Nat.factorial_succ, pow_succ]
      generalize ((p : ℝ) / q) ^ k = w
      push_cast; field_simp; ring
    have := expGo_ok hq n (k + 1) _ _ h2 h1
    rwa [show k + 1 + n = k + (n + 1) by ring] at this

/-- `e^(p/q)`, from `n` terms, for `|p/q| ≤ g`. -/
def expB (P n : ℕ) (p : ℤ) (q g : ℕ) : B :=
  match expGo p q n 0 (ofZ P 1) (ofZ P 0) with
  | (S, T) => pad S ((T.m.natAbs + T.r) * 3 ^ g + 1)

theorem abs_le_of_In (h : In P X x) : |x| ≤ ((X.m.natAbs + X.r : ℕ) : ℝ) / 2 ^ P := by
  have hdR : (0 : ℝ) < 2 ^ P := by positivity
  rw [le_div_iff₀ hdR]
  have h1 : |2 ^ P * x| ≤ |2 ^ P * x - X.m| + |(X.m : ℝ)| := by
    have := abs_add_le (2 ^ P * x - (X.m : ℝ)) X.m; rwa [sub_add_cancel] at this
  rw [abs_mul, abs_of_pos hdR] at h1
  have h2 : |2 ^ P * x - (X.m : ℝ)| ≤ X.r := h
  push_cast; rw [Nat.cast_natAbs, Int.cast_abs]; linarith only [h1, h2]

theorem expB_ok {n : ℕ} {p : ℤ} {q g : ℕ} (hq : 0 < q) (hg : p.natAbs ≤ g * q) :
    In P (expB P n p q g) (Real.exp (p / q)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨h1, h2⟩ := expGo_ok (P := P) hq (p := p) n 0 (ofZ P 1) (ofZ P 0) (by simpa using ofZ_ok (P := P) 1)
    (by simpa using ofZ_ok (P := P) 0)
  rw [zero_add] at h1 h2
  unfold expB
  generalize expGo p q n 0 (ofZ P 1) (ofZ P 0) = r at h1 h2
  obtain ⟨S, T⟩ := r
  refine pad_ok h1 ((Mathri.Real.abs_exp_sub_sum_le _ n).trans ?_)
  have h3 := abs_le_of_In h2
  rw [abs_div, abs_pow, Nat.abs_cast] at h3
  have h4 : Real.exp |(p : ℝ) / q| ≤ 3 ^ g := by
    have h5 : |(p : ℝ) / q| ≤ g := by
      rw [abs_div, abs_of_pos hqR, div_le_iff₀ hqR]
      have : ((p.natAbs : ℕ) : ℝ) ≤ g * q := by exact_mod_cast hg
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    refine (Real.exp_le_exp.2 h5).trans ?_
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) g
  have hdR : (0 : ℝ) < 2 ^ P := by positivity
  refine (mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)).trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hdR.le
  push_cast; linarith only []

/-! ## The logarithm -/

/-- `Σ_{j<n} y^(2j+1)/(2j+1)` from the `k`th term on, `y = p/q`. -/
def atGo (p q : ℕ) : ℕ → ℕ → B → B → B × B
  | 0, _, T, S => (S, T)
  | n + 1, k, T, S => forceB (lin (2 * k + 1) 1 (2 * k + 1) S T) fun S =>
      forceB (lin ((p : ℤ) ^ 2) 0 (q ^ 2) T T) fun T => atGo p q n (k + 1) T S

theorem atGo_ok {p q : ℕ} (hq : 0 < q) : ∀ (n k : ℕ) (T S : B), In P T (((p : ℝ) / q) ^ (2 * k + 1)) →
    In P S (∑ j ∈ Finset.range k, ((p : ℝ) / q) ^ (2 * j + 1) / (2 * j + 1)) →
    In P (atGo p q n k T S).1 (∑ j ∈ Finset.range (k + n), ((p : ℝ) / q) ^ (2 * j + 1) / (2 * j + 1)) ∧
      In P (atGo p q n k T S).2 (((p : ℝ) / q) ^ (2 * (k + n) + 1))
  | 0, k, T, S, hT, hS => ⟨hS, hT⟩
  | n + 1, k, T, S, hT, hS => by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [atGo, forceB_eq]
    have h1 : In P (lin (2 * k + 1) 1 (2 * k + 1) S T)
        (∑ j ∈ Finset.range (k + 1), ((p : ℝ) / q) ^ (2 * j + 1) / (2 * j + 1)) := by
      have := lin_ok hS hT (2 * k + 1) 1 (Nat.succ_pos (2 * k))
      convert this using 1
      rw [Finset.sum_range_succ]; push_cast; field_simp
    have h2 : In P (lin ((p : ℤ) ^ 2) 0 (q ^ 2) T T) (((p : ℝ) / q) ^ (2 * (k + 1) + 1)) := by
      have := lin_ok hT hT ((p : ℤ) ^ 2) 0 (pow_pos hq 2)
      convert this using 1
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add, div_pow _ _ 2]
      generalize ((p : ℝ) / q) ^ (2 * k + 1) = w
      push_cast; field_simp; ring
    have := atGo_ok hq n (k + 1) _ _ h2 h1
    rwa [show k + 1 + n = k + (n + 1) by ring] at this

/-- `log((q + p)/(q - p))`, from `n` terms, for `2p ≤ q`. -/
def logB (P n p q : ℕ) : B :=
  match atGo p q n 0 (ofQ P p q) (ofZ P 0) with
  | (S, T) => forceB (pad S (2 * (T.m.natAbs + T.r))) fun S => lin 2 0 1 S S

theorem logB_ok {n p q : ℕ} (hq : 0 < q) (h : 2 * p ≤ q) :
    In P (logB P n p q) (Real.log ((q + p) / (q - p))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : (2 : ℝ) * p ≤ q := by exact_mod_cast h
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have y0 : 0 ≤ (p : ℝ) / q := by positivity
  have y1 : (p : ℝ) / q ≤ 1 / 2 := by rw [div_le_iff₀ hqR]; linarith only [hp]
  obtain ⟨h1, h2⟩ := atGo_ok (P := P) hq (p := p) n 0 (ofQ P p q) (ofZ P 0) (by simpa using ofQ_ok (P := P) p hq)
    (by simpa using ofZ_ok (P := P) 0)
  rw [zero_add] at h1 h2
  have e : Real.log ((q + p) / (q - p)) = 2 * (1 / 2 * Real.log ((1 + (p : ℝ) / q) / (1 - (p : ℝ) / q))) := by
    have : ((q : ℝ) + p) / (q - p) = (1 + (p : ℝ) / q) / (1 - (p : ℝ) / q) := by
      have : (q : ℝ) - p ≠ 0 := by intro h; linarith only [h, hp, hqR]
      field_simp
    rw [this]; ring
  have b1 := Real.sum_range_le_log_div y0 (y1.trans_lt (by norm_num)) n
  have b2 := Real.log_div_le_sum_range_add y0 (y1.trans_lt (by norm_num)) n
  rw [e]
  unfold logB
  generalize atGo p q n 0 (ofQ P p q) (ofZ P 0) = r at h1 h2
  obtain ⟨S, T⟩ := r
  simp only [forceB_eq]
  have h3 := abs_le_of_In h2
  generalize (p : ℝ) / q = y at *
  have hy : 0 ≤ y ^ (2 * n + 1) := by positivity
  rw [abs_of_nonneg hy] at h3
  have h4 : y ^ (2 * n + 1) / (1 - y ^ 2) ≤ 2 * y ^ (2 * n + 1) := by
    have h5 : 1 / 2 ≤ 1 - y ^ 2 := by nlinarith only [y0, y1]
    rw [div_le_iff₀ (by linarith only [h5])]
    have := mul_le_mul_of_nonneg_left h5 hy
    linarith only [this]
  have h6 : In P (pad S (2 * (T.m.natAbs + T.r))) (1 / 2 * Real.log ((1 + y) / (1 - y))) := by
    refine pad_ok h1 ?_
    rw [abs_of_nonneg (by linarith only [b1]), Nat.cast_mul, mul_div_assoc, Nat.cast_ofNat]
    linarith only [b2, h4, h3]
  have := lin_ok h6 h6 2 0 one_pos
  convert this using 1
  push_cast; ring

end Mathri.Special.Ball
