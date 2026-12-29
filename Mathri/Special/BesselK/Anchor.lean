/-
The Taylor coefficients of `e^x·K_n(x)` about a rational `c = a/d`, `d = 2^j`, computed by the kernel with balls
(`Mathri.Special.Ball`):

* `sumsK`: the four series of `Mathri.Special.BesselK.Ser` at a rational `s`; `logC`: `log c`;
* `momK`: `lapK 0 k c/k!` for `k < N`, the first two by the series at `s = c²/4`, the others by the recurrence
  (`momK_ok`), from a ball of the constant `gK`; `ordK`: those of `lapK n`, `n ≤ 2`;
* `gKOK`: the check of a ball of `gK`, from `0 ≤ K₀(x)` tiny at an integer `x`.
-/
module

public import Mathri.Special.BesselI.Anchor
public import Mathri.Special.BesselK.Ser

@[expose] public section

namespace Mathri.Special.BesselK

open Finset Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselI

variable {P : ℕ}

theorem tc_le (k : ℕ) : 0 ≤ tc k ∧ tc k ≤ k * ic 0 k := by
  obtain ⟨h1, h2⟩ := hsum_bounds k
  refine ⟨by unfold tc; positivity, ?_⟩
  rw [tc, ic, add_zero, ← sq, mul_one_div]
  exact div_le_div_of_nonneg_right h2 (by positivity)

theorem der_tc_le (k : ℕ) : 0 ≤ der tc k ∧ der tc k ≤ ic 0 k := by
  obtain ⟨h1, h2⟩ := hsum_bounds (k + 1)
  rw [der_tc]
  refine ⟨by positivity, ?_⟩
  rw [ic, add_zero, div_le_div_iff₀ (by positivity) (by positivity), Nat.factorial_succ]
  push_cast at h2 ⊢
  have : (0 : ℝ) ≤ (k.factorial : ℝ) * k.factorial := by positivity
  have := mul_le_mul_of_nonneg_right h2 this
  linarith only [this]

theorem E_tc_tail {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (h0 : 0 < N) (hN : 2 * s ≤ N * N) :
    |E tc s - ∑ k ∈ range N, tc k * s ^ k| ≤ 2 * (N * (ic 0 N * s ^ N)) := by
  refine E_tail tc_small s (w := fun k => k * (ic 0 k * s ^ k)) (fun k _ => ?_) fun k hk => ?_
  · rw [abs_of_nonneg (mul_nonneg (tc_le k).1 (by positivity)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tc_le k).2 (by positivity)
  · have h1 : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast h0.trans_le hk
    have h2 : (N : ℝ) * N ≤ k * k := mul_le_mul h1 h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h6 : s / (k + 1) ≤ k / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hN, h2, hk0]
    have h7 : 0 ≤ ic 0 k * s ^ k := mul_nonneg (ic_pos 0 k).le (by positivity)
    have := mul_le_mul_of_nonneg_left h6 h7
    rw [ic_succ, pow_succ]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · push_cast; field_simp; ring
    · ring

theorem E_der_tail {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : 2 * s ≤ N * N) :
    |E (der tc) s - ∑ k ∈ range N, der tc k * s ^ k| ≤ 2 * (ic 0 N * s ^ N) :=
  E_tail tc_small.der s (w := fun k => ic 0 k * s ^ k) (fun k _ => by
    rw [abs_of_nonneg (mul_nonneg (der_tc_le k).1 (by positivity))]
    exact mul_le_mul_of_nonneg_right (der_tc_le k).2 (by positivity)) (ic_half hs hN 0)

/-! ## The sums -/

/-- The four sums, of `E (ic 0)`, `E (ic 1)`, `E tc` and `E (der tc)`. -/
structure Four where
  a : B
  b : B
  c : B
  d : B

/-- The sums after `k` terms, with `H_k` and the next term `T` of `E (ic 0)`. -/
def fourGo (P p q : ℕ) : ℕ → ℕ → B → B → Four → Four × B
  | 0, _, T, _, S => (S, T)
  | j + 1, k, T, H, S =>
      forceB (lin 1 1 1 S.a T) fun a => forceB (lin (k + 1) 1 (k + 1) S.b T) fun b =>
      forceB (lin 1 1 1 S.c (mulB P H T)) fun c => forceB (lin (k + 1) 1 (k + 1) H (ofZ P 1)) fun H =>
      forceB (lin (k + 1) 1 (k + 1) S.d (mulB P H T)) fun d =>
      forceB (lin p 0 (q * ((k + 1) * (k + 1))) T T) fun T => fourGo P p q j (k + 1) T H ⟨a, b, c, d⟩

/-- `S` holds the partial sums of `k` terms. -/
structure FourOK (P : ℕ) (s : ℝ) (k : ℕ) (S : Four) : Prop where
  a : In P S.a (∑ i ∈ range k, ic 0 i * s ^ i)
  b : In P S.b (∑ i ∈ range k, ic 1 i * s ^ i)
  c : In P S.c (∑ i ∈ range k, tc i * s ^ i)
  d : In P S.d (∑ i ∈ range k, der tc i * s ^ i)

theorem fourGo_ok {p q : ℕ} (hq : 0 < q) : ∀ (j k : ℕ) (T H : B) (S : Four), In P T (ic 0 k * ((p : ℝ) / q) ^ k) →
    In P H (hsum k) → FourOK P ((p : ℝ) / q) k S →
    FourOK P ((p : ℝ) / q) (k + j) (fourGo P p q j k T H S).1 ∧
      In P (fourGo P p q j k T H S).2 (ic 0 (k + j) * ((p : ℝ) / q) ^ (k + j))
  | 0, _, _, _, _, hT, _, hS => ⟨hS, hT⟩
  | j + 1, k, T, H, S, hT, hH, hS => by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [fourGo, forceB_eq]
    have h1 : In P (lin 1 1 1 S.a T) (∑ i ∈ range (k + 1), ic 0 i * ((p : ℝ) / q) ^ i) := by
      have := lin_ok hS.a hT 1 1 one_pos
      rw [sum_range_succ]; simpa using this
    have h2 : In P (lin (k + 1) 1 (k + 1) S.b T) (∑ i ∈ range (k + 1), ic 1 i * ((p : ℝ) / q) ^ i) := by
      have := lin_ok hS.b hT (k + 1) 1 (Nat.succ_pos k)
      convert this using 1
      rw [sum_range_succ, show ic 1 k = ic 0 k / (k + 0 + 1) by simpa using ic_up 0 k]; push_cast; field_simp; ring
    have h3 : In P (lin 1 1 1 S.c (mulB P H T)) (∑ i ∈ range (k + 1), tc i * ((p : ℝ) / q) ^ i) := by
      have := lin_ok hS.c (mulB_ok hH hT) 1 1 one_pos
      convert this using 1
      rw [sum_range_succ, tc, ic, add_zero]; push_cast; field_simp
    have h4 : In P (lin (k + 1) 1 (k + 1) H (ofZ P 1)) (hsum (k + 1)) := by
      have := lin_ok hH (ofZ_ok (P := P) 1) (k + 1) 1 (Nat.succ_pos k)
      convert this using 1
      rw [hsum]; push_cast; field_simp
    have h5 : In P (lin (k + 1) 1 (k + 1) S.d (mulB P (lin (k + 1) 1 (k + 1) H (ofZ P 1)) T))
        (∑ i ∈ range (k + 1), der tc i * ((p : ℝ) / q) ^ i) := by
      have := lin_ok hS.d (mulB_ok h4 hT) (k + 1) 1 (Nat.succ_pos k)
      convert this using 1
      rw [sum_range_succ, der_tc, ic, add_zero, Nat.factorial_succ]; push_cast; field_simp
    have h6 : In P (lin p 0 (q * ((k + 1) * (k + 1))) T T) (ic 0 (k + 1) * ((p : ℝ) / q) ^ (k + 1)) := by
      have := lin_ok hT hT p 0 (Nat.mul_pos hq (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)))
      convert this using 1
      rw [ic_succ, pow_succ]
      generalize ((p : ℝ) / q) ^ k = w
      push_cast; field_simp; ring
    have := fourGo_ok hq j (k + 1) _ _ ⟨_, _, _, _⟩ h6 h4 ⟨h1, h2, h3, h5⟩
    rwa [show k + 1 + j = k + (j + 1) by ring] at this

/-- The four series at `p/q`, from `N` terms. -/
def sumsK (P N p q : ℕ) : Four :=
  match fourGo P p q N 0 (ofZ P 1) (ofZ P 0) ⟨ofZ P 0, ofZ P 0, ofZ P 0, ofZ P 0⟩ with
  | (S, T) => forceN (2 * (T.m.natAbs + T.r)) fun e => ⟨pad S.a e, pad S.b e, pad S.c (N * e), pad S.d e⟩

theorem sumsK_ok {N p q : ℕ} (hq : 0 < q) (h0 : 0 < N) (hN : 2 * p ≤ q * (N * N)) :
    In P (sumsK P N p q).a (E (ic 0) ((p : ℝ) / q)) ∧ In P (sumsK P N p q).b (E (ic 1) ((p : ℝ) / q)) ∧
      In P (sumsK P N p q).c (E tc ((p : ℝ) / q)) ∧ In P (sumsK P N p q).d (E (der tc) ((p : ℝ) / q)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 ≤ (p : ℝ) / q := by positivity
  have hN' : 2 * ((p : ℝ) / q) ≤ N * N := by
    rw [← mul_div_assoc, div_le_iff₀ hqR]; have : ((2 * p : ℕ) : ℝ) ≤ (q * (N * N) : ℕ) := by exact_mod_cast hN
    push_cast at this; linarith only [this]
  have z : In P (ofZ P 0) 0 := by simpa using ofZ_ok (P := P) 0
  obtain ⟨h1, h3⟩ := fourGo_ok (P := P) (p := p) hq N 0 (ofZ P 1) (ofZ P 0) ⟨ofZ P 0, ofZ P 0, ofZ P 0, ofZ P 0⟩
    (by simpa [ic] using ofZ_ok (P := P) 1) z ⟨by simpa using z, by simpa using z, by simpa using z, by simpa using z⟩
  rw [zero_add] at h1 h3
  unfold sumsK
  generalize fourGo P p q N 0 (ofZ P 1) (ofZ P 0) ⟨ofZ P 0, ofZ P 0, ofZ P 0, ofZ P 0⟩ = r at h1 h3
  obtain ⟨S, T⟩ := r
  have h4 := abs_le_of_In h3
  have h5 : 0 ≤ ic 0 N * ((p : ℝ) / q) ^ N := mul_nonneg (ic_pos 0 N).le (by positivity)
  rw [abs_of_nonneg h5] at h4
  have h6 : ic 1 N * ((p : ℝ) / q) ^ N ≤ ic 0 N * ((p : ℝ) / q) ^ N := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show ic 1 N = ic 0 N / (N + (0 : ℕ) + 1) from ic_up 0 N]
    exact div_le_self (ic_pos 0 N).le (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) N])
  have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) N)
  simp only [forceN_eq]
  refine ⟨pad_ok h1.a ((E_ic_tail hs hN' 0).trans ?_), pad_ok h1.b ((E_ic_tail hs hN' 1).trans ?_),
    pad_ok h1.c ((E_tc_tail hs h0 hN').trans ?_), pad_ok h1.d ((E_der_tail hs hN').trans ?_)⟩ <;>
  · push_cast at h4 h7 ⊢; rw [mul_div_assoc]; first | linarith only [h4] | linarith only [h4, h6] | (rw [mul_div_assoc]; linarith only [h7])

/-! ## The logarithm -/

/-- `log(a/2^j)` for `2^e ≤ a ≤ 3·2^e`. -/
def logC (P n e j a : ℕ) : B :=
  lin 1 ((e : ℤ) - j) 1 (logB P n (a - 2 ^ e) (a + 2 ^ e)) (logB P n 1 3)

theorem logC_ok {n e j a : ℕ} (h1 : 2 ^ e ≤ a) (h2 : a ≤ 3 * 2 ^ e) :
    In P (logC P n e j a) (Real.log ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast (Nat.two_pow_pos e).trans_le h1
  have he : (0 : ℝ) < 2 ^ e := by positivity
  have k1 := logB_ok (P := P) (n := n) (p := a - 2 ^ e) (q := a + 2 ^ e)
    (Nat.add_pos_right a (Nat.two_pow_pos e)) (by omega)
  have k2 := logB_ok (P := P) (n := n) (p := 1) (q := 3) (by norm_num) (by norm_num)
  have := lin_ok k1 k2 1 ((e : ℤ) - j) one_pos
  unfold logC
  convert this using 1
  rw [Nat.cast_sub h1]
  push_cast
  rw [show ((a : ℝ) + 2 ^ e + (a - 2 ^ e)) / (a + 2 ^ e - (a - 2 ^ e)) = a / 2 ^ e by field_simp; ring,
    show ((3 : ℝ) + 1) / (3 - 1) = 2 by norm_num, Real.log_div ha.ne' he.ne',
    Real.log_div ha.ne' (by positivity), Real.log_pow, Real.log_pow]
  ring

/-! ## The coefficients -/

/-- `j` coefficients from the `k`th on, `X` and `Y` the first two. -/
def recGo (a d : ℕ) : ℕ → ℕ → B → B → List B
  | 0, _, _, _ => []
  | j + 1, k, X, Y => X :: forceB (lin ((((k + 1) * d : ℕ) - (2 * a : ℕ) : ℤ) * (k + 1 : ℕ)) ((2 * k + 1) * d : ℕ)
      (a * ((k + 1) * (k + 2))) Y X) fun Z => recGo a d j (k + 1) Y Z

theorem recGo_ok {a d : ℕ} (ha : 0 < a) (hd : 0 < d) : ∀ (j k : ℕ) (X Y : B),
    In P X (lapK 0 k ((a : ℝ) / d) / k.factorial) → In P Y (lapK 0 (k + 1) ((a : ℝ) / d) / (k + 1).factorial) →
    Holds P (fun i => lapK 0 (k + i) ((a : ℝ) / d) / (k + i).factorial) (recGo a d j k X Y)
  | 0, _, _, _, _, _ => trivial
  | j + 1, k, X, Y, hX, hY => by
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hc : 0 < (a : ℝ) / d := by positivity
    simp only [recGo, forceB_eq]
    refine ⟨hX, ?_⟩
    have h1 := lin_ok hY hX ((((k + 1) * d : ℕ) - (2 * a : ℕ) : ℤ) * (k + 1 : ℕ)) ((2 * k + 1) * d : ℕ)
      (Nat.mul_pos ha (Nat.mul_pos (Nat.succ_pos k) (by omega : 0 < k + 2)))
    have h2 : In P (lin ((((k + 1) * d : ℕ) - (2 * a : ℕ) : ℤ) * (k + 1 : ℕ)) ((2 * k + 1) * d : ℕ)
        (a * ((k + 1) * (k + 2))) Y X) (lapK 0 (k + 1 + 1) ((a : ℝ) / d) / (k + 1 + 1).factorial) := by
      convert h1 using 1
      have hr := lapK_rec hc k
      have e : lapK 0 (k + 1 + 1) ((a : ℝ) / d) = ((k + 1 - 2 * ((a : ℝ) / d)) * lapK 0 (k + 1) ((a : ℝ) / d) +
          (2 * k + 1) * lapK 0 k ((a : ℝ) / d)) / ((a : ℝ) / d) := by
        rw [← hr]; field_simp
      rw [e, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
      generalize lapK 0 (k + 1) ((a : ℝ) / d) = u
      generalize lapK 0 k ((a : ℝ) / d) = v
      push_cast; field_simp; ring
    refine (recGo_ok ha hd j (k + 1) Y _ hY h2).congr fun i => ?_
    rw [show k + 1 + i = k + (i + 1) by ring]

/-- `K₀` at `a/2^j` and `x K₁`, by the sums and the ball `G` of `gK - log x`. -/
def k01 (P : ℕ) (G : B) (S : Four) (a j : ℕ) : B × B :=
  (lin 1 1 1 (mulB P G S.a) S.c, lin (2 * 4 ^ j : ℕ) (-(a * a : ℕ) : ℤ) (2 * 4 ^ j) S.a (lin 1 1 1 (mulB P G S.b) S.d))

/-- `lapK 0 k (a/2^j)/k!` for `k < N`: `Ne` terms of the exponential, `Ns` of the series, `Nl` of the logarithms,
`2^e ≤ a`, `a/2^j ≤ g`, `G₀` a ball of `gK`. -/
def momK (P N Ne Ns Nl g e j : ℕ) (G₀ : B) (a : ℕ) : List B :=
  forceB (expB P Ne a (2 ^ j) g) fun ex => forceB (lin 1 (-1) 1 G₀ (logC P Nl e j a)) fun G =>
    match k01 P G (sumsK P Ns (a * a) (4 * 4 ^ j)) a j with
    | (X, Y) => forceB X fun X => forceB (lin (2 ^ j : ℕ) 0 a Y Y) fun Y =>
        forceB (mulB P ex X) fun M0 => forceB (mulB P ex (lin 1 (-1) 1 Y X)) fun M1 => recGo a (2 ^ j) N 0 M0 M1

/-- The side conditions of `momK`. -/
def momOK (Ns g e j a : ℕ) : Bool :=
  decide (2 ^ e ≤ a) && decide (a ≤ 3 * 2 ^ e) && decide (a ≤ g * 2 ^ j) && decide (0 < Ns) &&
    decide (2 * (a * a) ≤ 4 * 4 ^ j * (Ns * Ns))

theorem k01_ok {G : B} {S : Four} {a j : ℕ} (ha : 0 < a)
    (hG : In P G (gK - Real.log ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))))
    (hS : In P S.a (E (ic 0) (((a * a : ℕ) : ℝ) / ((4 * 4 ^ j : ℕ) : ℝ))) ∧
      In P S.b (E (ic 1) (((a * a : ℕ) : ℝ) / ((4 * 4 ^ j : ℕ) : ℝ))) ∧
      In P S.c (E tc (((a * a : ℕ) : ℝ) / ((4 * 4 ^ j : ℕ) : ℝ))) ∧
      In P S.d (E (der tc) (((a * a : ℕ) : ℝ) / ((4 * 4 ^ j : ℕ) : ℝ)))) :
    In P (k01 P G S a j).1 (kR 0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))) ∧
      In P (k01 P G S a j).2 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ) * kR 1 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hc : 0 < (a : ℝ) / ((2 ^ j : ℕ) : ℝ) := by positivity
  have e4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have es : ((a * a : ℕ) : ℝ) / ((4 * 4 ^ j : ℕ) : ℝ) = ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 2 / 4 := by
    push_cast; rw [e4]; field_simp
  rw [es] at hS
  obtain ⟨h1, h2, h3, h4⟩ := hS
  unfold k01
  constructor
  · have := lin_ok (mulB_ok hG h1) h3 1 1 one_pos
    convert this using 1
    rw [kR_zero_eq hc]; push_cast; ring
  · have := lin_ok h1 (lin_ok (mulB_ok hG h2) h4 1 1 one_pos) (2 * 4 ^ j : ℕ) (-(a * a : ℕ) : ℤ)
      (by positivity : 0 < 2 * 4 ^ j)
    convert this using 1
    rw [kR_one_eq hc]; push_cast; rw [e4]; field_simp; ring

theorem momK_ok {N Ne Ns Nl g e j a : ℕ} {G₀ : B} (hG₀ : In P G₀ gK) (h : momOK Ns g e j a = true) :
    Holds P (fun k => lapK 0 k ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) / k.factorial) (momK P N Ne Ns Nl g e j G₀ a) := by
  simp only [momOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, hg⟩, h0⟩, hN⟩ := h
  have ha : 0 < a := (Nat.two_pow_pos e).trans_le h1
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hc : 0 < (a : ℝ) / ((2 ^ j : ℕ) : ℝ) := by positivity
  have he := expB_ok (P := P) (n := Ne) (p := a) (g := g) (Nat.two_pow_pos j) (by simpa using hg)
  rw [Int.cast_natCast] at he
  have hG : In P (lin 1 (-1) 1 G₀ (logC P Nl e j a)) (gK - Real.log ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))) := by
    have := lin_ok hG₀ (logC_ok (P := P) (n := Nl) (j := j) h1 h2) 1 (-1) one_pos
    convert this using 1; push_cast; ring
  obtain ⟨hX, hY⟩ := k01_ok ha hG (sumsK_ok (P := P) (by positivity : 0 < 4 * 4 ^ j) h0 hN)
  unfold momK
  rw [forceB_eq, forceB_eq]
  generalize k01 P (lin 1 (-1) 1 G₀ (logC P Nl e j a)) (sumsK P Ns (a * a) (4 * 4 ^ j)) a j = r at hX hY
  obtain ⟨X, Y⟩ := r
  simp only [forceB_eq]
  have hY' : In P (lin (2 ^ j : ℕ) 0 a Y Y) (kR 1 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))) := by
    have := lin_ok hY hY (2 ^ j : ℕ) 0 ha
    convert this using 1
    push_cast; field_simp; ring
  have k0 : In P (mulB P (expB P Ne a (2 ^ j) g) X) (lapK 0 0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))) := by
    have := mulB_ok he hX
    rwa [kR_eq_lap, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have k1 : In P (mulB P (expB P Ne a (2 ^ j) g) (lin 1 (-1) 1 (lin (2 ^ j : ℕ) 0 a Y Y) X))
      (lapK 0 1 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))) := by
    have := mulB_ok he (lin_ok hY' hX 1 (-1) one_pos)
    convert this using 1
    rw [kR_eq_lap, kR_eq_lap, lapK_one hc, Real.exp_neg]; push_cast
    have := (Real.exp_pos ((a : ℝ) / 2 ^ j)).ne'
    field_simp; ring
  exact (recGo_ok ha (Nat.two_pow_pos j) N 0 _ _ (by simpa using k0) (by simpa using k1)).congr fun k => by rw [zero_add]

/-- The coefficients of order `n`, from those of order 0 (two more), the first the `k`th. -/
def ordK (n : ℕ) : ℕ → List B → List B
  | k, X :: Y :: Z :: l => (if n = 0 then X else if n = 1 then lin 1 (k + 1 : ℕ) 1 X Y else
      lin 1 (2 * (k + 1) * (k + 2) : ℕ) 1 (lin 1 (4 * (k + 1) : ℕ) 1 X Y) Z) :: ordK n (k + 1) (Y :: Z :: l)
  | _, _ => []

theorem ordK_ok {n : ℕ} (hn : n ≤ 2) {x : ℝ} (hx : 0 < x) : ∀ (l : List B) (k : ℕ),
    Holds P (fun i => lapK 0 (k + i) x / (k + i).factorial) l →
    Holds P (fun i => lapK n (k + i) x / (k + i).factorial) (ordK n k l)
  | [], _, _ | [_], _, _ | [_, _], _, _ => trivial
  | X :: Y :: Z :: l, k, h => by
    have ih := ordK_ok hn hx (Y :: Z :: l) (k + 1) (h.2.congr fun i => by rw [show k + 1 + i = k + (i + 1) by ring])
    refine ⟨?_, ih.congr fun i => by rw [show k + 1 + i = k + (i + 1) by ring]⟩
    have hX := h.1
    have hY := h.2.1
    have hZ := h.2.2.1
    simp only [add_zero, zero_add] at hX hY hZ ⊢
    rw [show k + (1 + 1) = k + 1 + 1 by ring] at hZ
    interval_cases n
    · simpa using hX
    · simp only [one_ne_zero, ite_false, ite_true]
      have := lin_ok hX hY 1 (k + 1 : ℕ) one_pos
      convert this using 1
      rw [lapK_one hx, Nat.factorial_succ]; push_cast; field_simp
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false]
      have := lin_ok (lin_ok hX hY 1 (4 * (k + 1) : ℕ) one_pos) hZ 1 (2 * (k + 1) * (k + 2) : ℕ) one_pos
      convert this using 1
      rw [lapK_two hx, Nat.factorial_succ (k + 1), Nat.factorial_succ]; push_cast; field_simp; ring

/-! ## The constant -/

/-- The check of the ball `⟨g, r⟩` of `gK`, by `K₀(a)`, `2^e ≤ a`. -/
def gKOK (P Ne Ns Nl e a : ℕ) (g : ℤ) (r : ℕ) : Bool :=
  momOK Ns a e 0 a &&
  match sumsK P Ns (a * a) (4 * 4 ^ 0), expB P Ne (-(a : ℤ)) 1 a with
  | S, X => match (k01 P (lin 1 (-1) 1 ⟨g, 0⟩ (logC P Nl e 0 a)) S a 0).1 with
    | V => decide ((V.m.natAbs + V.r + 2 * (X.m.natAbs + X.r) : ℕ) * (2 ^ P : ℕ) ≤ (r : ℤ) * (S.a.m - S.a.r))

theorem gKOK_spec {Ne Ns Nl e a : ℕ} {g : ℤ} {r : ℕ} (h : gKOK P Ne Ns Nl e a g r = true) : In P ⟨g, r⟩ gK := by
  simp only [gKOK, momOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h0⟩, hN⟩, hr⟩ := h
  have ha : 0 < a := (Nat.two_pow_pos e).trans_le h1
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hS := sumsK_ok (P := P) (by positivity : 0 < 4 * 4 ^ 0) h0 hN
  have hX := expB_ok (P := P) (n := Ne) (p := -(a : ℤ)) (q := 1) (g := a) one_pos (by simp)
  have hL := logC_ok (P := P) (n := Nl) (j := 0) h1 h2
  -- the function with `g/2^P` for the constant
  have hG : In P (lin 1 (-1) 1 ⟨g, 0⟩ (logC P Nl e 0 a)) ((g : ℝ) / 2 ^ P - Real.log ((a : ℝ) / ((2 ^ 0 : ℕ) : ℝ))) := by
    have g0 : In P ⟨g, 0⟩ ((g : ℝ) / 2 ^ P) := by
      simp only [In]; rw [mul_div_cancel₀ _ hP.ne', sub_self, abs_zero]; exact le_of_eq (by simp)
    have := lin_ok g0 hL 1 (-1) one_pos
    convert this using 1; push_cast; ring
  have es : ((a * a : ℕ) : ℝ) / ((4 * 4 ^ 0 : ℕ) : ℝ) = (a : ℝ) ^ 2 / 4 := by push_cast; ring
  rw [es] at hS
  obtain ⟨W, hW, hV⟩ : ∃ W : ℝ, W = ((g : ℝ) / 2 ^ P - Real.log a) * E (ic 0) ((a : ℝ) ^ 2 / 4) + E tc ((a : ℝ) ^ 2 / 4) ∧
      In P (lin 1 1 1 (mulB P (lin 1 (-1) 1 ⟨g, 0⟩ (logC P Nl e 0 a)) (sumsK P Ns (a * a) (4 * 4 ^ 0)).a)
        (sumsK P Ns (a * a) (4 * 4 ^ 0)).c) W := by
    refine ⟨_, rfl, ?_⟩
    have := lin_ok (mulB_ok hG hS.1) hS.2.2.1 1 1 one_pos
    convert this using 1
    simp
  have hE := hS.1
  simp only [k01] at hr
  generalize lin 1 1 1 (mulB P (lin 1 (-1) 1 ⟨g, 0⟩ (logC P Nl e 0 a)) (sumsK P Ns (a * a) (4 * 4 ^ 0)).a)
    (sumsK P Ns (a * a) (4 * 4 ^ 0)).c = V at hV hr
  generalize expB P Ne (-(a : ℤ)) 1 a = X at hX hr
  generalize (sumsK P Ns (a * a) (4 * 4 ^ 0)).a = A at hE hr
  have hk := kR_zero_eq haR
  have k1 : kR 0 a ≤ 2 * Real.exp (-a) := by
    refine le_of_mul_le_mul_left ?_ haR
    refine ((mul_le_mul_of_nonneg_left (kR_zero_le_one haR) haR.le).trans (mul_kR_one_bounds haR).2).trans ?_
    have := mul_le_mul_of_nonneg_left (by linarith only [ha1] : 1 + (a : ℝ) ≤ 2 * a) (Real.exp_pos (-(a : ℝ))).le
    linarith only [this]
  have k0 := kR_zero_nonneg a
  have hV' := abs_le_of_In hV
  have hX' := abs_le_of_In hX
  rw [show ((-(a : ℤ) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = -(a : ℝ) by push_cast; ring, abs_of_pos (Real.exp_pos _)] at hX'
  have hr' : (((V.m.natAbs + V.r + 2 * (X.m.natAbs + X.r) : ℕ) * (2 ^ P : ℕ) : ℤ) : ℝ) ≤
      ((r * (A.m - A.r) : ℤ) : ℝ) := by exact_mod_cast hr
  have hE0 := E0_pos (a : ℝ)
  have hEl : ((A.m : ℝ) - A.r) ≤ 2 ^ P * E (ic 0) ((a : ℝ) ^ 2 / 4) := by
    have := (abs_le.1 hE).1; linarith only [this]
  rw [le_div_iff₀ hP] at hV' hX'
  -- the difference
  have key : |2 ^ P * gK - g| * E (ic 0) ((a : ℝ) ^ 2 / 4) ≤ r * E (ic 0) ((a : ℝ) ^ 2 / 4) := by
    have e1 : (2 ^ P * gK - g) * E (ic 0) ((a : ℝ) ^ 2 / 4) = 2 ^ P * kR 0 a - 2 ^ P * W := by
      rw [hk, hW]; field_simp; ring
    have hEp : 0 < E (ic 0) ((a : ℝ) ^ 2 / 4) := zero_lt_one.trans_le hE0
    rw [← abs_of_pos hEp, ← abs_mul, abs_of_pos hEp, e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hP.le k0), abs_mul (2 ^ P : ℝ), abs_of_pos hP]
    have m1 := mul_le_mul_of_nonneg_left k1 hP.le
    have m2 := mul_le_mul_of_nonneg_left hEl (Nat.cast_nonneg (α := ℝ) r)
    push_cast at hr' hV' hX'
    refine le_of_mul_le_mul_right ?_ hP
    have m3 : (2 ^ P * kR 0 a + 2 ^ P * |W|) * 2 ^ P ≤
        ((V.m.natAbs : ℝ) + V.r + 2 * (X.m.natAbs + X.r)) * 2 ^ P :=
      mul_le_mul_of_nonneg_right (by linarith only [m1, hV', hX']) hP.le
    simp only [Nat.cast_natAbs, Int.cast_abs] at m3
    have m4 := m3.trans (hr'.trans m2)
    linarith only [m4]
  exact le_of_mul_le_mul_right key (zero_lt_one.trans_le hE0)

end Mathri.Special.BesselK
