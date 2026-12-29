/-
The Taylor coefficients of `e^(-x)·I_n(x)/x^n` about a rational `c = a/d`, computed by the kernel with balls
(`Mathri.Special.Ball`):

* `E_tail`: the rest of an entire series whose terms at least halve;
* `sumsI`: `E (ic n)` and `E (ic (n + 1))` at a rational `s`;
* `momI`: `lapI n k c/k!` for `k < N`, the first two by the series at `s = c²/4`, the others by the recurrence
  (`momI_ok`); `Holds P f l` says that the ball `k` of `l` holds `f k`.
-/
module

public import Mathri.Special.BesselI.Order
public import Mathri.Special.Real.Ball
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace Mathri.Special.BesselI

open Finset Mathri.Special.Ball

/-- **The rest of a series** whose terms from the `N`th on are below `w`, which at least halves. -/
theorem E_tail {a : ℕ → ℝ} (h : Small a) (s : ℝ) {N : ℕ} {w : ℕ → ℝ} (h1 : ∀ k, N ≤ k → |a k * s ^ k| ≤ w k)
    (h2 : ∀ k, N ≤ k → w (k + 1) ≤ w k / 2) : |E a s - ∑ k ∈ range N, a k * s ^ k| ≤ 2 * w N := by
  have hw : ∀ k, w (k + N) ≤ w N * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h2 (k + N) (Nat.le_add_left N k)
      rw [show k + 1 + N = k + N + 1 by ring, pow_succ]; linarith only [this, ih]
  have hs := (h.summable s).sum_add_tsum_nat_add N
  rw [E, ← hs, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hg : HasSum (fun k : ℕ => w N * (1 / 2 : ℝ) ^ k) (w N * 2) := hasSum_geometric_two.mul_left _
  rw [mul_comm 2]
  refine tsum_of_norm_bounded hg fun k => ?_
  rw [Real.norm_eq_abs]
  exact (h1 (k + N) (Nat.le_add_left N k)).trans (hw k)

theorem ic_pos (n k : ℕ) : 0 < ic n k := by unfold ic; positivity

theorem ic_succ (n k : ℕ) : ic n (k + 1) = ic n k / ((k + 1) * (k + 1 + n)) := by
  rw [ic, ic, Nat.factorial_succ k, show k + 1 + n = k + n + 1 by ring, Nat.factorial_succ (k + n)]
  push_cast; field_simp; ring

theorem ic_up (n k : ℕ) : ic (n + 1) k = ic n k / (k + n + 1) := by
  rw [ic, ic, show k + (n + 1) = k + n + 1 by ring, Nat.factorial_succ (k + n)]
  push_cast; field_simp

/-- The terms of `E (ic n)` halve. -/
theorem ic_half {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : 2 * s ≤ N * N) (n k : ℕ) (hk : N ≤ k) :
    ic n (k + 1) * s ^ (k + 1) ≤ ic n k * s ^ k / 2 := by
  have h1 : (N : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (N : ℝ) * N ≤ k * k := mul_le_mul h1 h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h6 : s / ((k + 1) * (k + 1 + n)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ (k : ℝ) * n := mul_nonneg h3 h4
    linarith only [hN, h2, h3, h4, this]
  have h7 : 0 ≤ ic n k * s ^ k := mul_nonneg (ic_pos n k).le (by positivity)
  have := mul_le_mul_of_nonneg_left h6 h7
  rw [ic_succ, pow_succ]
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

theorem E_ic_tail {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : 2 * s ≤ N * N) (n : ℕ) :
    |E (ic n) s - ∑ k ∈ range N, ic n k * s ^ k| ≤ 2 * (ic n N * s ^ N) :=
  E_tail (ic_small n) s (w := fun k => ic n k * s ^ k)
    (fun k _ => (abs_of_nonneg (mul_nonneg (ic_pos n k).le (by positivity))).le) (ic_half hs hN n)

/-! ## The sums -/

/-- The sums after `k` terms, `T` the next term of `E (ic n)`. -/
def sumGo (P n : ℕ) (p q : ℕ) : ℕ → ℕ → B → B → B → B × B × B
  | 0, _, T, X, Y => (X, Y, T)
  | j + 1, k, T, X, Y => forceB (lin 1 1 1 X T) fun X => forceB (lin (k + n + 1) 1 (k + n + 1) Y T) fun Y =>
      forceB (lin p 0 (q * ((k + 1) * (k + 1 + n))) T T) fun T => sumGo P n p q j (k + 1) T X Y

variable {P : ℕ}

theorem sumGo_ok {n p q : ℕ} (hq : 0 < q) : ∀ (j k : ℕ) (T X Y : B), In P T (ic n k * ((p : ℝ) / q) ^ k) →
    In P X (∑ i ∈ range k, ic n i * ((p : ℝ) / q) ^ i) → In P Y (∑ i ∈ range k, ic (n + 1) i * ((p : ℝ) / q) ^ i) →
    In P (sumGo P n p q j k T X Y).1 (∑ i ∈ range (k + j), ic n i * ((p : ℝ) / q) ^ i) ∧
      In P (sumGo P n p q j k T X Y).2.1 (∑ i ∈ range (k + j), ic (n + 1) i * ((p : ℝ) / q) ^ i) ∧
      In P (sumGo P n p q j k T X Y).2.2 (ic n (k + j) * ((p : ℝ) / q) ^ (k + j))
  | 0, _, _, _, _, hT, hX, hY => ⟨hX, hY, hT⟩
  | j + 1, k, T, X, Y, hT, hX, hY => by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [sumGo, forceB_eq]
    have h1 : In P (lin 1 1 1 X T) (∑ i ∈ range (k + 1), ic n i * ((p : ℝ) / q) ^ i) := by
      have := lin_ok hX hT 1 1 one_pos
      rw [sum_range_succ]; simpa using this
    have h2 : In P (lin (k + n + 1) 1 (k + n + 1) Y T) (∑ i ∈ range (k + 1), ic (n + 1) i * ((p : ℝ) / q) ^ i) := by
      have := lin_ok hY hT (k + n + 1) 1 (Nat.succ_pos (k + n))
      convert this using 1
      rw [sum_range_succ, ic_up]; push_cast; field_simp
    have h3 : In P (lin p 0 (q * ((k + 1) * (k + 1 + n))) T T) (ic n (k + 1) * ((p : ℝ) / q) ^ (k + 1)) := by
      have := lin_ok hT hT p 0 (Nat.mul_pos hq (Nat.mul_pos (Nat.succ_pos k) (by omega : 0 < k + 1 + n)))
      convert this using 1
      rw [ic_succ, pow_succ]
      generalize ((p : ℝ) / q) ^ k = w
      push_cast; field_simp; ring
    have := sumGo_ok hq j (k + 1) _ _ _ h3 h1 h2
    rwa [show k + 1 + j = k + (j + 1) by ring] at this

/-- `E (ic n)` and `E (ic (n + 1))` at `p/q`, from `N` terms. -/
def sumsI (P N n p q : ℕ) : B × B :=
  match sumGo P n p q N 0 (ofQ P 1 n.factorial) (ofZ P 0) (ofZ P 0) with
  | (X, Y, T) => (pad X (2 * (T.m.natAbs + T.r)), pad Y (2 * (T.m.natAbs + T.r)))

theorem sumsI_ok {N n p q : ℕ} (hq : 0 < q) (hN : 2 * p ≤ q * (N * N)) :
    In P (sumsI P N n p q).1 (E (ic n) ((p : ℝ) / q)) ∧ In P (sumsI P N n p q).2 (E (ic (n + 1)) ((p : ℝ) / q)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 ≤ (p : ℝ) / q := by positivity
  have hN' : 2 * ((p : ℝ) / q) ≤ N * N := by
    rw [← mul_div_assoc, div_le_iff₀ hqR]; have : ((2 * p : ℕ) : ℝ) ≤ (q * (N * N) : ℕ) := by exact_mod_cast hN
    push_cast at this; linarith only [this]
  obtain ⟨h1, h2, h3⟩ := sumGo_ok (P := P) (n := n) (p := p) hq N 0 (ofQ P 1 n.factorial) (ofZ P 0) (ofZ P 0)
    (by have := ofQ_ok (P := P) 1 (Nat.factorial_pos n)
        convert this using 1; simp [ic])
    (by simpa using ofZ_ok (P := P) 0) (by simpa using ofZ_ok (P := P) 0)
  rw [zero_add] at h1 h2 h3
  unfold sumsI
  generalize sumGo P n p q N 0 (ofQ P 1 n.factorial) (ofZ P 0) (ofZ P 0) = r at h1 h2 h3
  obtain ⟨X, Y, T⟩ := r
  have h4 := abs_le_of_In h3
  have h5 : 0 ≤ ic n N * ((p : ℝ) / q) ^ N := mul_nonneg (ic_pos n N).le (by positivity)
  rw [abs_of_nonneg h5] at h4
  have h6 : ic (n + 1) N * ((p : ℝ) / q) ^ N ≤ ic n N * ((p : ℝ) / q) ^ N := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [ic_up]; exact div_le_self (ic_pos n N).le (by linarith only [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) n])
  constructor
  · refine pad_ok h1 ((E_ic_tail hs hN' n).trans ?_)
    push_cast at h4 ⊢; rw [mul_div_assoc]; linarith only [h4]
  · refine pad_ok h2 ((E_ic_tail hs hN' (n + 1)).trans ?_)
    push_cast at h4 ⊢; rw [mul_div_assoc]; linarith only [h4, h6]

/-! ## The coefficients -/

/-- The ball `k` of `l` holds `f k`. -/
def Holds (P : ℕ) (f : ℕ → ℝ) : List B → Prop
  | [] => True
  | b :: l => In P b (f 0) ∧ Holds P (fun k => f (k + 1)) l

theorem Holds.congr {f g : ℕ → ℝ} : ∀ {l : List B}, Holds P f l → (∀ k, f k = g k) → Holds P g l
  | [], _, _ => trivial
  | _ :: _, h, e => ⟨e 0 ▸ h.1, h.2.congr fun k => e (k + 1)⟩

/-- `j` coefficients from the `k`th on, `X` and `Y` the first two. -/
def recGo (n a d : ℕ) : ℕ → ℕ → B → B → List B
  | 0, _, _, _ => []
  | j + 1, k, X, Y => X :: forceB (lin (((k + 2 * n + 1) * d + 2 * a) * (k + 1) : ℕ) (-((2 * k + 2 * n + 1) * d : ℕ) : ℤ)
      (a * ((k + 1) * (k + 2))) Y X) fun Z => recGo n a d j (k + 1) Y Z

theorem recGo_ok {n a d : ℕ} (ha : 0 < a) (hd : 0 < d) : ∀ (j k : ℕ) (X Y : B),
    In P X (lapI n k ((a : ℝ) / d) / k.factorial) → In P Y (lapI n (k + 1) ((a : ℝ) / d) / (k + 1).factorial) →
    Holds P (fun i => lapI n (k + i) ((a : ℝ) / d) / (k + i).factorial) (recGo n a d j k X Y)
  | 0, _, _, _, _, _ => trivial
  | j + 1, k, X, Y, hX, hY => by
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [recGo, forceB_eq]
    refine ⟨hX, ?_⟩
    have h1 := lin_ok hY hX (((k + 2 * n + 1) * d + 2 * a) * (k + 1) : ℕ) (-((2 * k + 2 * n + 1) * d : ℕ) : ℤ)
      (Nat.mul_pos ha (Nat.mul_pos (Nat.succ_pos k) (by omega : 0 < k + 2)))
    have h2 : In P (lin (((k + 2 * n + 1) * d + 2 * a) * (k + 1) : ℕ) (-((2 * k + 2 * n + 1) * d : ℕ) : ℤ)
        (a * ((k + 1) * (k + 2))) Y X) (lapI n (k + 1 + 1) ((a : ℝ) / d) / (k + 1 + 1).factorial) := by
      convert h1 using 1
      have hr := lapI_rec n k ((a : ℝ) / d)
      have e : lapI n (k + 1 + 1) ((a : ℝ) / d) = ((k + 2 * n + 1 + 2 * ((a : ℝ) / d)) * lapI n (k + 1) ((a : ℝ) / d) -
          (2 * k + 2 * n + 1) * lapI n k ((a : ℝ) / d)) / ((a : ℝ) / d) := by
        rw [← hr]; field_simp
      rw [e, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
      generalize lapI n (k + 1) ((a : ℝ) / d) = u
      generalize lapI n k ((a : ℝ) / d) = v
      push_cast; field_simp; ring
    refine (recGo_ok ha hd j (k + 1) Y _ hY h2).congr fun i => ?_
    rw [show k + 1 + i = k + (i + 1) by ring]

/-- `lapI n k (a/d)/k!` for `k < N`: `Ne` terms of the exponential, `Ns` of the series, `a/d ≤ g`. -/
def momI (P N Ne Ns g n a d : ℕ) : List B :=
  forceB (expB P Ne (-(a : ℤ)) d g) fun e =>
    match sumsI P Ns n (a * a) (4 * (d * d)) with
    | (X, Y) => forceB (lin 1 0 (2 ^ n) (mulB P e X) e) fun M0 =>
        forceB (lin d (-(a : ℤ)) d M0 (lin 1 0 (2 ^ (n + 1)) (mulB P e Y) e)) fun M1 => recGo n a d N 0 M0 M1

/-- The side conditions of `momI`. -/
def momOK (Ns g a d : ℕ) : Bool :=
  decide (0 < a) && decide (0 < d) && decide (a ≤ g * d) && decide (2 * (a * a) ≤ 4 * (d * d) * (Ns * Ns))

theorem momI_ok {N Ne Ns g n a d : ℕ} (h : momOK Ns g a d = true) :
    Holds P (fun k => lapI n k ((a : ℝ) / d) / k.factorial) (momI P N Ne Ns g n a d) := by
  simp only [momOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hd⟩, hg⟩, hN⟩ := h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he := expB_ok (P := P) (n := Ne) (p := -(a : ℤ)) (g := g) hd (by simpa using hg)
  have es : (((a * a : ℕ) : ℝ) / ((4 * (d * d) : ℕ) : ℝ)) = ((a : ℝ) / d) ^ 2 / 4 := by push_cast; field_simp
  obtain ⟨hX, hY⟩ := sumsI_ok (P := P) (n := n) (by positivity : 0 < 4 * (d * d)) hN
  rw [es] at hX hY
  rw [show (((-(a : ℤ) : ℤ)) : ℝ) / d = -((a : ℝ) / d) by push_cast; ring] at he
  unfold momI
  rw [forceB_eq]
  generalize sumsI P Ns n (a * a) (4 * (d * d)) = r at hX hY
  obtain ⟨X, Y⟩ := r
  simp only [forceB_eq]
  have h0 : In P (lin 1 0 (2 ^ n) (mulB P (expB P Ne (-(a : ℤ)) d g) X) (expB P Ne (-(a : ℤ)) d g))
      (lapI n 0 ((a : ℝ) / d)) := by
    have := lin_ok (mulB_ok he hX) he 1 0 (Nat.two_pow_pos n)
    convert this using 1
    rw [lapI_zero_eq]; push_cast; ring
  have h1 : In P (lin 1 0 (2 ^ (n + 1)) (mulB P (expB P Ne (-(a : ℤ)) d g) Y) (expB P Ne (-(a : ℤ)) d g))
      (lapI (n + 1) 0 ((a : ℝ) / d)) := by
    have := lin_ok (mulB_ok he hY) he 1 0 (Nat.two_pow_pos (n + 1))
    convert this using 1
    rw [lapI_zero_eq]; push_cast; ring
  have h2 := lin_ok h0 h1 d (-(a : ℤ)) hd
  refine (recGo_ok ha hd N 0 _ _ (by simpa using h0) ?_).congr fun k => by rw [zero_add]
  convert h2 using 1
  rw [zero_add, lapI_one_eq, Nat.factorial_one, Nat.cast_one, div_one]
  push_cast; field_simp; ring

end Mathri.Special.BesselI
