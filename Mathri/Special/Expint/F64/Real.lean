/-
`Ei` and `E₁` as the binary64 programs need them (docs/expint.md), from checks by computation:

* `ser_spec`: `σ·(ln x - cR + binR(σx))`, that is `Ei(x)` for `σ = 1` and `E₁(x)` for `σ = -1`, is
  `σ·ln x + U(x)/2^P` up to `e` for `0 < x ≤ X` (`Mathri.Special.F64.LogRow.LogFn`); the constant from `cR_near`;
* `hR σ w`: `x·e^(-σx)·Ei(σx)·σ` at `x = 1/w`, the slowly varying factor for large `x`: a polynomial up to `e` for
  `0 < w ≤ X` (`hneg_spec`, `hpos_spec`), by the residual of its differential equation `h - σ(w·h + w²·h') = 1`.
-/
module

public import Mathri.Special.Expint.Real
public import Mathri.Special.F64.LogCell
public import Mathri.Special.Real.PolyIv
import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof
import Mathri.Real.ErfcxTay

@[expose] public section

namespace Mathri.Special.Expint.F64

open Mathri.Real Mathri.Poly Mathri.Special.F64.LogRow Mathri.Special.ExpintE1 FloatLib.Numerics

/-! ## The constant -/

/-- `Σ_{j<m} x^j·k!/((k + j + 1)(k + j + 1)!)`. -/
def hs (x : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | m + 1, k => (1 / (k + 1) + x * hs x m (k + 1)) / (k + 1)

theorem hs_eq (x : ℚ) : ∀ m k : ℕ,
    hs x m k = ∑ j ∈ Finset.range m, x ^ j * (k.factorial / ((k + j + 1 : ℕ) * (k + j + 1).factorial : ℚ))
  | 0, k => by simp [hs]
  | m + 1, k => by
    rw [hs, hs_eq x m (k + 1), Finset.sum_range_succ']
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hf : ((k.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have e0 : ((k + 0 + 1).factorial : ℚ) = (k + 1) * k.factorial := by
      rw [add_zero, Nat.factorial_succ]; push_cast; ring
    rw [e0, Finset.mul_sum, add_div, Finset.sum_div, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show k + (j + 1) + 1 = k + 1 + j + 1 by omega]
      push_cast; field_simp; ring
    · push_cast; field_simp; ring

theorem sum_binC (x : ℚ) (n : ℕ) : ∑ k ∈ Finset.range n, (binC k : ℝ) * (x : ℝ) ^ (k + 1) = ((x * hs x n 0 : ℚ) : ℝ) := by
  rw [hs_eq, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binC
  rw [zero_add, Nat.factorial_zero]; push_cast; ring_nf

private theorem exp_le (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by have := Real.exp_one_lt_d9; linarith only [this]) n

/-- `cR ≈ C/2^Q`, from `X` and `n` terms. -/
def cROK (X n : ℕ) (C : ℤ) (Q : ℕ) (δ : ℚ) : Bool :=
  decide (0 < X) && (fun I : RationalInterval =>
    decide (|I.lo + -(X : ℚ) * hs (-X) n 0 - C / 2 ^ Q| + (I.hi - I.lo) + 1 / 2 ^ X +
      (X : ℚ) ^ n / (n + 1).factorial * 3 ^ X * X ≤ δ)) (Enclosure.BinaryGrid.log X 110 240)

theorem cROK_spec {X n : ℕ} {C : ℤ} {Q : ℕ} {δ : ℚ} (h : cROK X n C Q δ = true) : |cR - C / 2 ^ Q| ≤ δ := by
  obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
  have hX := of_decide_eq_true h0
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  push_cast at h'
  obtain ⟨c1, c2⟩ := Enclosure.BinaryGrid.contains_log (X : ℚ) 110 240 (by exact_mod_cast hX)
  rw [Rat.cast_natCast] at c1 c2
  set I := Enclosure.BinaryGrid.log (X : ℚ) 110 240
  have k1 := cR_eq hX'
  have k2 := abs_bin_sub_le (n := n) (σ := -1) (.inr rfl) (X := X)
    (mul_le_mul_of_nonneg_left (exp_le X) (by positivity)) hX'.le le_rfl
  have e := sum_binC (-(X : ℚ)) n
  push_cast at e
  rw [neg_one_mul, e] at k2
  have k3 := expintE1R_nonneg hX'
  have k4 : expintE1R X ≤ 1 / 2 ^ X := by
    refine (expintE1R_le hX').trans ?_
    have a : Real.exp (-(X : ℝ)) ≤ 1 / 2 ^ X := by
      rw [Real.exp_neg, ← one_div, ← Real.exp_one_pow]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith only [this]) X)
    exact (div_le_self (Real.exp_pos _).le (by exact_mod_cast hX)).trans a
  set S : ℝ := -(X : ℝ) * hs (-(X : ℚ)) n 0
  set l := Real.log X
  have k2' := abs_le.1 k2
  have h0' := abs_nonneg ((I.lo : ℝ) + S - C / 2 ^ Q)
  have h1' := abs_le.1 (le_refl |(I.lo : ℝ) + S - C / 2 ^ Q|)
  rw [abs_le]
  constructor <;> linarith only [k1, k2'.1, k2'.2, k3, k4, h1'.1, h1'.2, h', c1, c2]

/-! ## The series -/

theorem ev_eq_sum : ∀ (W : List ℤ) (x : ℝ), ev W x = ∑ k ∈ Finset.range W.length, (W.getD k 0 : ℝ) * x ^ k
  | [], x => by simp [ev]
  | a :: W, x => by
    rw [ev, ev_eq_sum W x, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring

/-- `σ·(ln x - cR + binR(σx))`. -/
noncomputable def serR (σ : ℤ) (x : ℝ) : ℝ := σ * (Real.log x - cR + binR (σ * x))

theorem serR_ei {x : ℝ} (hx : 0 < x) : serR 1 x = expintR x := by
  unfold serR; rw [expintR_eq hx.ne']; push_cast; rw [one_mul, one_mul]; ring

theorem serR_e1 {x : ℝ} (hx : 0 < x) : serR (-1) x = expintE1R x := by
  have := cR_eq hx
  unfold serR; push_cast; rw [neg_one_mul, neg_one_mul]; linarith only [this]

/-- The coefficients of `(σ·binR(σx))/x`, and the constant. -/
def coefOK (σ : ℤ) (P : ℕ) (u0 : ℤ) (W : List ℤ) (C : ℤ) : Bool :=
  decide (u0 = -σ * C) && decide (∀ k < W.length, |(σ : ℚ) ^ k * binC k - W.getD k 0 / 2 ^ P| ≤ 1 / 2 ^ P)

/-- **The series** of `Ei` and `E₁`. -/
theorem ser_spec {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {P : ℕ} {u0 : ℤ} {W : List ℤ} {C : ℤ} (hW : coefOK σ P u0 W C = true)
    {δ : ℚ} (hC : |cR - C / 2 ^ P| ≤ δ) {X : ℕ} (hX : 1 ≤ X) {e : ℚ}
    (he : δ + (X : ℚ) ^ W.length / (W.length + 1).factorial * 3 ^ X * X + (X : ℚ) ^ W.length * X * W.length / 2 ^ P ≤ e) :
    LogFn (serR σ) ⟨σ, P, u0 :: W, X, e⟩ := by
  intro x h0 hx
  dsimp only at hx ⊢
  rw [Rat.cast_natCast] at hx
  obtain ⟨hu, hc⟩ := Bool.and_eq_true_iff.1 hW
  replace hu := of_decide_eq_true hu
  replace hc := of_decide_eq_true hc
  have he' := (Rat.cast_le (K := ℝ)).2 he
  push_cast at he'
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hσR : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by rcases hσ with h | h <;> rw [h] <;> simp
  have hσ1 : |(σ : ℝ)| = 1 := by rcases hσR with h | h <;> rw [h] <;> norm_num
  have hσσ : (σ : ℝ) * σ = 1 := by rcases hσR with h | h <;> rw [h] <;> norm_num
  set n := W.length with hn
  have k1 := abs_bin_sub_le (n := n) hσR (X := X) (mul_le_mul_of_nonneg_left (exp_le X) (by positivity)) h0.le hx
  have k1' : |binR (σ * x) - ∑ k ∈ Finset.range n, (binC k : ℝ) * (σ * x) ^ (k + 1)| ≤
      (X : ℝ) ^ n / (n + 1).factorial * 3 ^ X * X := k1.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have k2 : |σ * ∑ k ∈ Finset.range n, (binC k : ℝ) * (σ * x) ^ (k + 1) - x * ev W x / 2 ^ P| ≤ (X : ℝ) ^ n * X * n / 2 ^ P := by
    rw [ev_eq_sum, ← hn, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ Finset.range n, |σ * ((binC k : ℝ) * (σ * x) ^ (k + 1)) - x * ((W.getD k 0 : ℝ) * x ^ k) / 2 ^ P| ≤
        (X : ℝ) ^ n * X / 2 ^ P := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have c := (Rat.cast_le (K := ℝ)).2 (hc k hk')
      push_cast at c
      have e : σ * ((binC k : ℝ) * (σ * x) ^ (k + 1)) - x * ((W.getD k 0 : ℝ) * x ^ k) / 2 ^ P =
          x ^ (k + 1) * ((σ : ℝ) ^ k * binC k - W.getD k 0 / 2 ^ P) := by
        rw [mul_pow, pow_succ (σ : ℝ) k]
        linear_combination (σ : ℝ) ^ k * x ^ (k + 1) * binC k * hσσ
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < x ^ (k + 1))]
      have p1 : x ^ (k + 1) ≤ (X : ℝ) ^ n * X :=
        (pow_le_pow_left₀ h0.le hx _).trans ((pow_le_pow_right₀ hX1 (show k + 1 ≤ n + 1 by omega)).trans
          (le_of_eq (pow_succ _ _)))
      refine (mul_le_mul p1 c (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have k3 : |σ * (cR - C / 2 ^ P)| ≤ δ := by rw [abs_mul, hσ1, one_mul]; exact hC
  have k4 : |σ * (binR (σ * x) - ∑ k ∈ Finset.range n, (binC k : ℝ) * (σ * x) ^ (k + 1))| ≤
      (X : ℝ) ^ n / (n + 1).factorial * 3 ^ X * X := by rw [abs_mul, hσ1, one_mul]; exact k1'
  have e1 : serR σ x - σ * Real.log x - ev (u0 :: W) x / 2 ^ P =
      σ * (binR (σ * x) - ∑ k ∈ Finset.range n, (binC k : ℝ) * (σ * x) ^ (k + 1)) +
        (σ * ∑ k ∈ Finset.range n, (binC k : ℝ) * (σ * x) ^ (k + 1) - x * ev W x / 2 ^ P) - σ * (cR - C / 2 ^ P) := by
    rw [ev, hu]; unfold serR; push_cast; ring
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith only [k2, k3, k4, he']

/-! ## Large `x` -/

/-- `σ·x·e^(-σx)·Ei(σx)` at `x = 1/w`. -/
noncomputable def hR (σ : ℤ) (w : ℝ) : ℝ := σ * expintR (σ * (1 / w)) * Real.exp (-(σ * (1 / w))) / w

theorem hR_neg {w : ℝ} (hw : 0 < w) : hR (-1) w = expintE1R (1 / w) * Real.exp (1 / w) / w := by
  unfold hR
  have := expintR_neg (show 0 < 1 / w by positivity)
  push_cast
  rw [neg_one_mul (1 / w), this, neg_neg]; ring

theorem hR_pos (w : ℝ) : hR 1 w = expintR (1 / w) * Real.exp (-(1 / w)) / w := by
  unfold hR; push_cast; rw [one_mul, one_mul]

/-- `p - σ·(w·p + w²·p') - 2^P`. -/
def hRes (σ : ℤ) (P : ℕ) (p : List ℤ) : List ℤ :=
  add (add p [-(2 ^ P : ℕ)]) (smul (-σ) (0 :: add p (0 :: deriv p)))

theorem ev_hRes (σ : ℤ) (P : ℕ) (p : List ℤ) (w : ℝ) :
    ev (hRes σ P p) w = ev p w - 2 ^ P - σ * (w * ev p w + w * w * ev (deriv p) w) := by
  simp only [hRes, ev_add, ev_smul, ev]; push_cast; ring

/-- The residual is at most `E` for `0 ≤ w ≤ 2n/2^s`. -/
def hResOK (σ : ℤ) (P : ℕ) (p : List ℤ) (s n E : ℕ) : Bool :=
  force (hRes σ P p) fun r => supP s n r E

theorem hResOK_spec {σ : ℤ} {P : ℕ} {p : List ℤ} {s n E : ℕ} (h : hResOK σ P p s n E = true) {w : ℝ} (h0 : 0 < w)
    (h1 : w ≤ (2 * n : ℕ) / 2 ^ s) : |ev (hRes σ P p) w| ≤ E := by
  unfold hResOK at h
  rw [force_eq] at h
  exact supP_spec h h0 h1

private theorem hasDerivAt_inv' {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x * (1 / x))) x := by
  refine ((hasDerivAt_inv hx.ne').congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp
  · exact Filter.Eventually.of_forall fun y => (one_div y)

/-- The derivative of `e^(σx)·p(1/x)/x`. -/
theorem hasDerivAt_wp (σ : ℤ) (hσ : (σ : ℝ) * σ = 1) (P : ℕ) (p : List ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => Real.exp (σ * x) * (1 / x) * (ev p (1 / x) / 2 ^ P))
      (σ * (Real.exp (σ * x) * (1 / x)) * (1 + ev (hRes σ P p) (1 / x) / 2 ^ P)) x := by
  have a1 := hasDerivAt_inv' hx
  have a2 := ((hasDerivAt_ev p (1 / x)).comp x a1).div_const ((2 : ℝ) ^ P)
  have a3 : HasDerivAt (fun x : ℝ => Real.exp (σ * x)) (Real.exp (σ * x) * σ) x := by
    simpa using ((hasDerivAt_id x).const_mul (σ : ℝ)).exp
  refine ((a3.mul a1).mul a2).congr_deriv ?_
  rw [ev_hRes]
  simp only [Function.comp_apply, Pi.mul_apply]
  have hP : (2 : ℝ) ^ P ≠ 0 := by positivity
  generalize 1 / x = w
  field_simp
  linear_combination (w * w * (ev p w + w * ev (deriv p) w)) * hσ

/-- **`E₁` for large `x`.** -/
theorem hneg_spec {P : ℕ} {p : List ℤ} {s n E : ℕ} (h : hResOK (-1) P p s n E = true) {X e : ℚ}
    (hX : X ≤ (2 * n : ℕ) / 2 ^ s) (hX1 : X ≤ 1) (he : (E : ℚ) / 2 ^ P ≤ e) : LogFn (hR (-1)) ⟨0, P, p, X, e⟩ := by
  intro w h0 hw
  dsimp only at hw ⊢
  rw [Int.cast_zero, zero_mul, sub_zero]
  have hX' : (X : ℝ) ≤ (2 * n : ℕ) / 2 ^ s := by
    have := (Rat.cast_le (K := ℝ)).2 hX; push_cast at this ⊢; exact this
  have hX1' : (X : ℝ) ≤ 1 := by exact_mod_cast hX1
  have he' : (E : ℝ) / 2 ^ P ≤ e := by
    have := (Rat.cast_le (K := ℝ)).2 he; push_cast at this; exact this
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / w := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxw : 1 / x = w := by rw [hx, one_div_one_div]
  set κ : ℝ := (E : ℝ) / 2 ^ P
  have hκ : 0 ≤ κ := by positivity
  set A := l1 p with hA
  set D := fun x : ℝ => Real.exp (-x) * (1 / x) * (ev p (1 / x) / 2 ^ P) - expintE1R x with hD
  have key : ∀ M : ℝ, x ≤ M → |D x| ≤ κ * (Real.exp (-x) * (1 / x)) + (A + 1) * Real.exp (-M) := by
    intro M hM
    have hd : ∀ t : ℝ, x ≤ t → HasDerivAt D (-(Real.exp (-t) * (1 / t)) * (ev (hRes (-1) P p) (1 / t) / 2 ^ P)) t := by
      intro t ht
      have ht0 : 0 < t := hx0.trans_le ht
      have h1 := hasDerivAt_wp (-1) (by norm_num) P p ht0
      have e : (fun x : ℝ => Real.exp (((-1 : ℤ) : ℝ) * x) * (1 / x) * (ev p (1 / x) / 2 ^ P)) =
          fun x : ℝ => Real.exp (-x) * (1 / x) * (ev p (1 / x) / 2 ^ P) := by
        funext y; push_cast; rw [neg_one_mul]
      rw [e] at h1
      refine (h1.sub (hasDerivAt_e1 ht0)).congr_deriv ?_
      push_cast; rw [neg_one_mul]; ring_nf
    have hb : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => κ * (Real.exp (-t) * (1 / t)))
        (-(κ * (Real.exp (-t) * (1 / t)) * (1 + 1 / t))) t := by
      intro t ht0
      refine ((((hasDerivAt_neg t).exp).mul (hasDerivAt_inv' ht0)).const_mul κ).congr_deriv ?_
      ring
    have hwt : ∀ t : ℝ, x ≤ t → 0 < 1 / t ∧ 1 / t ≤ w := fun t ht =>
      ⟨by have := hx0.trans_le ht; positivity, by rw [← hxw]; exact one_div_le_one_div_of_le hx0 ht⟩
    have hrev := Mathri.Special.Shi.barrier (a := -M) (b := -x) (by linarith only [hM])
      (D := fun s => D (-s)) (D' := fun s => -(-(Real.exp (- -s) * (1 / -s)) * (ev (hRes (-1) P p) (1 / -s) / 2 ^ P)))
      (B := fun s => κ * (Real.exp (- -s) * (1 / -s)) + (A + 1) * Real.exp (-M))
      (B' := fun s => -(-(κ * (Real.exp (- -s) * (1 / -s)) * (1 + 1 / -s))))
      (fun s hs => by
        have := (hd (-s) (by linarith only [hs.2])).comp s (hasDerivAt_neg s)
        exact this.congr_deriv (by ring))
      (fun s hs => by
        have := ((hb (-s) (by linarith only [hs.2, hx0])).comp s (hasDerivAt_neg s)).add_const ((A + 1) * Real.exp (-M))
        exact this.congr_deriv (by ring))
      (fun s hs => by
        obtain ⟨t, rfl⟩ : ∃ t, s = -t := ⟨-s, (neg_neg s).symm⟩
        rw [neg_neg t, neg_neg (κ * _ * _)]
        have ht : x ≤ t := by linarith only [hs.2]
        obtain ⟨w0, w1⟩ := hwt t ht
        have hE : 0 < Real.exp (-t) * (1 / t) := mul_pos (Real.exp_pos _) w0
        have hr := hResOK_spec h w0 (w1.trans (hw.trans hX'))
        rw [abs_neg, neg_mul, abs_neg, abs_mul, abs_of_pos hE, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]
        have h2 : |ev (hRes (-1) P p) (1 / t)| / 2 ^ P ≤ κ := div_le_div_of_nonneg_right hr (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 hE.le
        have h4 : 0 ≤ κ * (Real.exp (-t) * (1 / t)) * (1 / t) := by positivity
        linarith only [h3, h4])
      (by
        rw [neg_neg]
        obtain ⟨w0, w1⟩ := hwt M hM
        have hw1 : 1 / M ≤ 1 := w1.trans (hw.trans hX1')
        have hM0 := hx0.trans_le hM
        have hE := Real.exp_pos (-M)
        have h1 := ev_le_l1 p (x := 1 / M) (by rw [abs_of_pos w0]; exact hw1)
        have hP1 : (1 : ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
        have h2 : |ev p (1 / M) / 2 ^ P| ≤ A := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]
          exact (div_le_self (abs_nonneg _) hP1).trans h1
        have h3 : |Real.exp (-M) * (1 / M) * (ev p (1 / M) / 2 ^ P)| ≤ Real.exp (-M) * A := by
          rw [abs_mul, abs_of_pos (mul_pos hE w0)]
          exact mul_le_mul (mul_le_of_le_one_right hE.le hw1) h2 (abs_nonneg _) hE.le
        have h4 := expintE1R_le hM0
        have h5 := expintE1R_nonneg hM0
        have h6 : Real.exp (-M) / M ≤ Real.exp (-M) := by
          rw [div_eq_mul_one_div]; exact mul_le_of_le_one_right hE.le hw1
        have h7 := abs_sub (Real.exp (-M) * (1 / M) * (ev p (1 / M) / 2 ^ P)) (expintE1R M)
        rw [abs_of_nonneg h5] at h7
        have h8 : 0 ≤ κ * (Real.exp (-M) * (1 / M)) := by positivity
        show |Real.exp (-M) * (1 / M) * (ev p (1 / M) / 2 ^ P) - expintE1R M| ≤ _
        linarith only [h3, h4, h6, h7, h8])
    simpa only [neg_neg] using hrev
  have hDx : |D x| ≤ κ * (Real.exp (-x) * (1 / x)) := by
    refine ge_of_tendsto (x := Filter.atTop)
      (f := fun M : ℝ => κ * (Real.exp (-x) * (1 / x)) + (A + 1) * Real.exp (-M)) ?_
      ((Filter.eventually_ge_atTop x).mono key)
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((A : ℝ) + 1)).const_add (κ * (Real.exp (-x) * (1 / x)))
    simpa using h
  rw [hR_neg h0, ← hx]
  have hE := Real.exp_pos x
  have e : expintE1R x * Real.exp x / w - ev p w / 2 ^ P = -(D x) * (Real.exp x / w) := by
    simp only [hD]; rw [hxw, Real.exp_neg]; field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (div_pos hE h0)]
  refine (mul_le_mul_of_nonneg_right hDx (div_pos hE h0).le).trans (le_trans (le_of_eq ?_) he')
  rw [hxw, Real.exp_neg]; field_simp

/-- The start of `hpos_spec`, `x0 = 1/w0`. -/
def startOK (D : Ser) (P : ℕ) (p : List ℤ) (w0 Y κ : ℚ) : Bool :=
  valOK D (1 / w0) Y (1 / 2 ^ 100) && (fun I : RationalInterval =>
    decide (0 ≤ I.lo ∧ I.hi ≤ 1) &&
    decide (|evQ p w0 / 2 ^ P - Y * I.lo / w0| + (|Y| * (I.hi - I.lo) + 1 / 2 ^ 100) / w0 ≤ κ))
    (Enclosure.BinaryGrid.exp (-(1 / w0)) 50 130)

/-- **`Ei` for large `x`.** -/
theorem hpos_spec {D : Ser} (hS : LogFn expintR D) {P : ℕ} {p : List ℤ} {s n E : ℕ} (h : hResOK 1 P p s n E = true)
    {X Y e : ℚ} (hX0 : 0 < X) (hX : X ≤ (2 * n : ℕ) / 2 ^ s) (hX1 : X ≤ 1 / 2) (he : (E : ℚ) / 2 ^ P / (1 - X) ≤ e)
    (h0 : startOK D P p X Y e = true) : LogFn (hR 1) ⟨0, P, p, X, e⟩ := by
  intro w hw0 hw
  dsimp only at hw ⊢
  rw [Int.cast_zero, zero_mul, sub_zero]
  have hX' : (X : ℝ) ≤ (2 * n : ℕ) / 2 ^ s := by
    have := (Rat.cast_le (K := ℝ)).2 hX; push_cast at this ⊢; exact this
  have hX0' : (0 : ℝ) < X := by exact_mod_cast hX0
  have hX1' : (X : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hX1; push_cast at this; exact this
  have he' := (Rat.cast_le (K := ℝ)).2 he
  push_cast at he'
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / w := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxw : 1 / x = w := by rw [hx, one_div_one_div]
  have hab : 1 / (X : ℝ) ≤ x := by rw [hx]; exact one_div_le_one_div_of_le hw0 hw
  have hκ : 0 ≤ (E : ℝ) / 2 ^ P := by positivity
  have he0 : (0 : ℝ) ≤ e := le_trans (div_nonneg hκ (by linarith only [hX1'])) he'
  have hbar := Mathri.Special.Shi.barrier (a := 1 / (X : ℝ)) (b := x) hab
    (D := fun t => Real.exp t * (1 / t) * (ev p (1 / t) / 2 ^ P) - expintR t)
    (D' := fun t => Real.exp t * (1 / t) * (ev (hRes 1 P p) (1 / t) / 2 ^ P))
    (B := fun t => e * (Real.exp t * (1 / t))) (B' := fun t => e * (Real.exp t * (1 / t) * (1 - 1 / t)))
    (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      have h1 := hasDerivAt_wp 1 (by norm_num) P p ht0
      have e : (fun x : ℝ => Real.exp (((1 : ℤ) : ℝ) * x) * (1 / x) * (ev p (1 / x) / 2 ^ P)) =
          fun x : ℝ => Real.exp x * (1 / x) * (ev p (1 / x) / 2 ^ P) := by
        funext y; push_cast; rw [one_mul]
      rw [e] at h1
      refine (h1.sub (hasDerivAt_expintR ht0)).congr_deriv ?_
      push_cast; rw [one_mul]; ring_nf)
    (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      refine (((Real.hasDerivAt_exp t).mul (hasDerivAt_inv' ht0)).const_mul (e : ℝ)).congr_deriv ?_
      ring)
    (fun t ht => by
      have ht0 : 0 < t := lt_trans (by positivity) ht.1
      have w0 : 0 < 1 / t := by positivity
      have w1 : 1 / t ≤ X := by
        have := one_div_le_one_div_of_le (by positivity) ht.1.le
        rwa [one_div_one_div] at this
      have hE : 0 < Real.exp t * (1 / t) := mul_pos (Real.exp_pos _) w0
      have hr := hResOK_spec h w0 (w1.trans hX')
      rw [abs_mul, abs_of_pos hE, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]
      have h2 : |ev (hRes 1 P p) (1 / t)| / 2 ^ P ≤ E / 2 ^ P := div_le_div_of_nonneg_right hr (by positivity)
      have h3 : (E : ℝ) / 2 ^ P ≤ e * (1 - 1 / t) := by
        rw [div_le_iff₀ (by linarith only [hX1'])] at he'
        exact he'.trans (mul_le_mul_of_nonneg_left (by linarith only [w1]) he0)
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hE.le
      linarith only [h4])
    (by
      obtain ⟨s1, s2⟩ := Bool.and_eq_true_iff.1 h0
      obtain ⟨s2, s3⟩ := Bool.and_eq_true_iff.1 s2
      obtain ⟨i0, i1⟩ := of_decide_eq_true s2
      have s3 := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true s3)
      have v := valOK_spec hS s1
      obtain ⟨c1, c2⟩ := Enclosure.BinaryGrid.contains_exp (-(1 / X)) 50 130
      set I := Enclosure.BinaryGrid.exp (-(1 / X)) 50 130
      have i1' : (I.hi : ℝ) ≤ 1 := by exact_mod_cast i1
      push_cast at s3 v c1 c2
      rw [one_div_one_div, ev_cast]
      set q := (evQ p X : ℝ) / 2 ^ P
      set V := expintR (1 / X)
      have hE := Real.exp_pos (1 / (X : ℝ))
      set G := Real.exp (1 / (X : ℝ)) with hG
      have hg : Real.exp (-(1 / (X : ℝ))) = 1 / G := by rw [Real.exp_neg, one_div G]
      rw [hg] at c1 c2
      have e1 : G * X * q - V = G * X * ((q - Y * I.lo / X) - (Y * (1 / G - I.lo) + (V - Y) * (1 / G)) / X) := by
        field_simp; ring
      rw [e1, abs_mul, abs_of_pos (mul_pos hE hX0')]
      rw [mul_comm (e : ℝ)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (le_trans ?_ s3)) (mul_pos hE hX0').le
      refine add_le_add le_rfl ?_
      rw [abs_div, abs_of_pos hX0']
      refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hX0'.le
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [c1] : 0 ≤ 1 / G - (I.lo : ℝ)), abs_of_pos (by positivity : 0 < 1 / G)]
      have t1 := mul_le_mul_of_nonneg_left (show 1 / G - (I.lo : ℝ) ≤ I.hi - I.lo by linarith only [c2]) (abs_nonneg (Y : ℝ))
      have t2 := mul_le_mul v (c2.trans i1') (by positivity) (by positivity)
      linarith only [t1, t2])
  rw [hR_pos, ← hx]
  have hE := Real.exp_pos x
  have e2 : expintR x * Real.exp (-x) / w - ev p w / 2 ^ P =
      -(Real.exp x * (1 / x) * (ev p (1 / x) / 2 ^ P) - expintR x) * (Real.exp (-x) / w) := by
    rw [hxw, Real.exp_neg]; field_simp; ring
  rw [e2, abs_mul, abs_neg, abs_of_pos (div_pos (Real.exp_pos _) hw0)]
  refine (mul_le_mul_of_nonneg_right hbar (div_pos (Real.exp_pos _) hw0).le).trans (le_of_eq ?_)
  rw [hxw, Real.exp_neg]; field_simp

end Mathri.Special.Expint.F64
