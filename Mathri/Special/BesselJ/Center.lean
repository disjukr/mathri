/-
`J₀`, `J₁`, `Y₀`, `Y₁` at a rational `c = a/2^j`, computed by the kernel with balls (`Mathri.Special.Ball`):

* `sumsJ`: the four series of `Mathri.Special.BesselK.Ser` at `-p/q`;
* `cenJ`, `cenY`, their correctness `cenJ_ok`, `cenY_ok`; `piOK`: a ball of `2/π`.
-/
module

public import Mathri.Special.BesselJ.Real
public import Mathri.Special.BesselK.Anchor
public import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.BesselJ

open Finset Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselI Mathri.Special.BesselK

variable {P : ℕ}

/-- `Mathri.Special.BesselK.fourGo` at `-p/q`. -/
def negGo (P p q : ℕ) : ℕ → ℕ → B → B → Four → Four × B
  | 0, _, T, _, S => (S, T)
  | j + 1, k, T, H, S =>
      forceB (lin 1 1 1 S.a T) fun a => forceB (lin (k + 1) 1 (k + 1) S.b T) fun b =>
      forceB (lin 1 1 1 S.c (mulB P H T)) fun c => forceB (lin (k + 1) 1 (k + 1) H (ofZ P 1)) fun H =>
      forceB (lin (k + 1) 1 (k + 1) S.d (mulB P H T)) fun d =>
      forceB (lin (-(p : ℤ)) 0 (q * ((k + 1) * (k + 1))) T T) fun T => negGo P p q j (k + 1) T H ⟨a, b, c, d⟩

theorem negGo_ok {p q : ℕ} (hq : 0 < q) : ∀ (j k : ℕ) (T H : B) (S : Four), In P T (ic 0 k * (-((p : ℝ) / q)) ^ k) →
    In P H (hsum k) → FourOK P (-((p : ℝ) / q)) k S →
    FourOK P (-((p : ℝ) / q)) (k + j) (negGo P p q j k T H S).1 ∧
      In P (negGo P p q j k T H S).2 (ic 0 (k + j) * (-((p : ℝ) / q)) ^ (k + j))
  | 0, _, _, _, _, hT, _, hS => ⟨hS, hT⟩
  | j + 1, k, T, H, S, hT, hH, hS => by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [negGo, forceB_eq]
    have h1 : In P (lin 1 1 1 S.a T) (∑ i ∈ range (k + 1), ic 0 i * (-((p : ℝ) / q)) ^ i) := by
      have := lin_ok hS.a hT 1 1 one_pos
      rw [sum_range_succ]; simpa using this
    have h2 : In P (lin (k + 1) 1 (k + 1) S.b T) (∑ i ∈ range (k + 1), ic 1 i * (-((p : ℝ) / q)) ^ i) := by
      have := lin_ok hS.b hT (k + 1) 1 (Nat.succ_pos k)
      convert this using 1
      rw [sum_range_succ, show ic 1 k = ic 0 k / (k + 0 + 1) by simpa using ic_up 0 k]; push_cast; field_simp; ring
    have h3 : In P (lin 1 1 1 S.c (mulB P H T)) (∑ i ∈ range (k + 1), tc i * (-((p : ℝ) / q)) ^ i) := by
      have := lin_ok hS.c (mulB_ok hH hT) 1 1 one_pos
      convert this using 1
      rw [sum_range_succ, tc, ic, add_zero]; push_cast; field_simp
    have h4 : In P (lin (k + 1) 1 (k + 1) H (ofZ P 1)) (hsum (k + 1)) := by
      have := lin_ok hH (ofZ_ok (P := P) 1) (k + 1) 1 (Nat.succ_pos k)
      convert this using 1
      rw [hsum]; push_cast; field_simp
    have h5 : In P (lin (k + 1) 1 (k + 1) S.d (mulB P (lin (k + 1) 1 (k + 1) H (ofZ P 1)) T))
        (∑ i ∈ range (k + 1), der tc i * (-((p : ℝ) / q)) ^ i) := by
      have := lin_ok hS.d (mulB_ok h4 hT) (k + 1) 1 (Nat.succ_pos k)
      convert this using 1
      rw [sum_range_succ, der_tc, ic, add_zero, Nat.factorial_succ]; push_cast; field_simp
    have h6 : In P (lin (-(p : ℤ)) 0 (q * ((k + 1) * (k + 1))) T T) (ic 0 (k + 1) * (-((p : ℝ) / q)) ^ (k + 1)) := by
      have := lin_ok hT hT (-(p : ℤ)) 0 (Nat.mul_pos hq (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)))
      convert this using 1
      rw [ic_succ, pow_succ]
      generalize (-((p : ℝ) / q)) ^ k = w
      push_cast; field_simp; ring
    have := negGo_ok hq j (k + 1) _ _ ⟨_, _, _, _⟩ h6 h4 ⟨h1, h2, h3, h5⟩
    rwa [show k + 1 + j = k + (j + 1) by ring] at this

/-- The four series at `-p/q`, from `N` terms. -/
def sumsJ (P N p q : ℕ) : Four :=
  match negGo P p q N 0 (ofZ P 1) (ofZ P 0) ⟨ofZ P 0, ofZ P 0, ofZ P 0, ofZ P 0⟩ with
  | (S, T) => forceN (2 * (T.m.natAbs + T.r)) fun e => ⟨pad S.a e, pad S.b e, pad S.c (N * e), pad S.d e⟩

theorem sumsJ_ok {N p q : ℕ} (hq : 0 < q) (h0 : 0 < N) (hN : 2 * p ≤ q * (N * N)) :
    In P (sumsJ P N p q).a (E (ic 0) (-((p : ℝ) / q))) ∧ In P (sumsJ P N p q).b (E (ic 1) (-((p : ℝ) / q))) ∧
      In P (sumsJ P N p q).c (E tc (-((p : ℝ) / q))) ∧ In P (sumsJ P N p q).d (E (der tc) (-((p : ℝ) / q))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 ≤ (p : ℝ) / q := by positivity
  have hN' : 2 * ((p : ℝ) / q) ≤ N * N := by
    rw [← mul_div_assoc, div_le_iff₀ hqR]; have : ((2 * p : ℕ) : ℝ) ≤ (q * (N * N) : ℕ) := by exact_mod_cast hN
    push_cast at this; linarith only [this]
  have z : In P (ofZ P 0) 0 := by simpa using ofZ_ok (P := P) 0
  obtain ⟨h1, h3⟩ := negGo_ok (P := P) (p := p) hq N 0 (ofZ P 1) (ofZ P 0) ⟨ofZ P 0, ofZ P 0, ofZ P 0, ofZ P 0⟩
    (by simpa [ic] using ofZ_ok (P := P) 1) z ⟨by simpa using z, by simpa using z, by simpa using z, by simpa using z⟩
  rw [zero_add] at h1 h3
  unfold sumsJ
  generalize negGo P p q N 0 (ofZ P 1) (ofZ P 0) ⟨ofZ P 0, ofZ P 0, ofZ P 0, ofZ P 0⟩ = r at h1 h3
  obtain ⟨S, T⟩ := r
  have h4 := abs_le_of_In h3
  set s := (p : ℝ) / q
  have ab : ∀ (a : ℝ) (k : ℕ), |a * (-s) ^ k| = |a| * s ^ k := fun a k => by
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hs]
  have h5 : 0 ≤ ic 0 N * s ^ N := mul_nonneg (ic_pos 0 N).le (by positivity)
  rw [ab, abs_of_pos (ic_pos 0 N)] at h4
  -- the rests of the series
  have t0 : |E (ic 0) (-s) - ∑ k ∈ range N, ic 0 k * (-s) ^ k| ≤ 2 * (ic 0 N * s ^ N) :=
    E_tail (ic_small 0) (-s) (w := fun k => ic 0 k * s ^ k) (fun k _ => by rw [ab, abs_of_pos (ic_pos 0 k)]) (ic_half hs hN' 0)
  have t1 : |E (ic 1) (-s) - ∑ k ∈ range N, ic 1 k * (-s) ^ k| ≤ 2 * (ic 1 N * s ^ N) :=
    E_tail (ic_small 1) (-s) (w := fun k => ic 1 k * s ^ k) (fun k _ => by rw [ab, abs_of_pos (ic_pos 1 k)]) (ic_half hs hN' 1)
  have td : |E (der tc) (-s) - ∑ k ∈ range N, der tc k * (-s) ^ k| ≤ 2 * (ic 0 N * s ^ N) :=
    E_tail tc_small.der (-s) (w := fun k => ic 0 k * s ^ k) (fun k _ => by
      rw [ab, abs_of_nonneg (der_tc_le k).1]; exact mul_le_mul_of_nonneg_right (der_tc_le k).2 (by positivity)) (ic_half hs hN' 0)
  have tt : |E tc (-s) - ∑ k ∈ range N, tc k * (-s) ^ k| ≤ 2 * (N * (ic 0 N * s ^ N)) := by
    refine E_tail tc_small (-s) (w := fun k => k * (ic 0 k * s ^ k)) (fun k _ => ?_) fun k hk => ?_
    · rw [ab, abs_of_nonneg (tc_le k).1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tc_le k).2 (by positivity)
    · have h1 : (N : ℝ) ≤ k := by exact_mod_cast hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast h0.trans_le hk
      have h2 : (N : ℝ) * N ≤ k * k := mul_le_mul h1 h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h6 : s / (k + 1) ≤ k / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hN', h2, hk0]
      have h7 : 0 ≤ ic 0 k * s ^ k := mul_nonneg (ic_pos 0 k).le (by positivity)
      have := mul_le_mul_of_nonneg_left h6 h7
      rw [ic_succ, pow_succ]
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · push_cast; field_simp; ring
      · ring
  have h6 : ic 1 N * s ^ N ≤ ic 0 N * s ^ N := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show ic 1 N = ic 0 N / (N + (0 : ℕ) + 1) from ic_up 0 N]
    exact div_le_self (ic_pos 0 N).le (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) N])
  have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) N)
  simp only [forceN_eq]
  refine ⟨pad_ok h1.a (t0.trans ?_), pad_ok h1.b (t1.trans ?_), pad_ok h1.c (tt.trans ?_), pad_ok h1.d (td.trans ?_)⟩ <;>
  · push_cast at h4 h7 ⊢; rw [mul_div_assoc]; first | linarith only [h4] | linarith only [h4, h6] | (rw [mul_div_assoc]; linarith only [h7])

/-! ## The values -/

theorem in_eq {b : B} {x y : ℝ} (h : In P b x) (e : x = y) : In P b y := e ▸ h

/-- `J₀(c)`, `J₁(c)`, `c = a/2^j`. -/
def cenJ (P N j a : ℕ) : B × B :=
  match sumsJ P N (a * a) (4 * (2 ^ j * 2 ^ j)) with
  | S => (S.a, lin a 0 (2 * 2 ^ j) S.b S.b)

/-- A ball of `2/π`. -/
def piOK (P : ℕ) (T : B) : Bool :=
  decide (((T.m - T.r : ℤ) : ℚ) * Mathri.Real.piHi270 ≤ 2 * 2 ^ P) && decide (2 * 2 ^ P ≤ ((T.m + T.r : ℤ) : ℚ) * Mathri.Real.piLo270) &&
    decide (0 ≤ T.m - T.r)

theorem piOK_spec {T : B} (h : piOK P T = true) : In P T (2 / Real.pi) := by
  simp only [piOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  have h3' : (0 : ℝ) ≤ T.m - T.r := by exact_mod_cast h3
  push_cast at h1' h2'
  have l := Mathri.Real.piLo270_lt
  have u := Mathri.Real.lt_piHi270
  have hp := Real.pi_pos
  have hr : (0 : ℝ) ≤ T.r := Nat.cast_nonneg _
  have e : 2 ^ P * (2 / Real.pi) = 2 * 2 ^ P / Real.pi := by ring
  have a := mul_le_mul_of_nonneg_left u.le h3'
  have b := mul_le_mul_of_nonneg_left l.le (by linarith only [h3', hr] : (0 : ℝ) ≤ T.m + T.r)
  rw [In, e, abs_le]
  constructor
  · have : (T.m : ℝ) - T.r ≤ 2 * 2 ^ P / Real.pi := by rw [le_div_iff₀ hp]; linarith only [a, h1']
    linarith only [this]
  · have : 2 * 2 ^ P / Real.pi ≤ (T.m : ℝ) + T.r := by rw [div_le_iff₀ hp]; linarith only [b, h2']
    linarith only [this]

/-- `Y₀(c)`, `Y₁(c)`, `c = a/2^j`, `2^e ≤ a ≤ 3·2^e`, `G` and `T` balls of `gK` and `2/π`. -/
def cenY (P N Nl e j a : ℕ) (G T : B) : B × B :=
  match sumsJ P N (a * a) (4 * (2 ^ j * 2 ^ j)) with
  | S => forceB (lin 1 (-1) 1 (logC P Nl e j a) G) fun L => forceB (lin a 0 (2 * 2 ^ j) S.b S.b) fun J1 =>
      (mulB P T (lin 1 (-1) 1 (mulB P L S.a) S.c),
        mulB P T (lin 1 (-1) 1 (lin 1 (-(2 ^ j : ℕ) : ℤ) 1 (mulB P L J1) (lin 1 0 a S.a S.a)) (lin a 0 (2 * 2 ^ j) S.d S.d)))

/-- The conditions. -/
def cenOK (N a j : ℕ) : Bool := decide (0 < a) && decide (0 < N) && decide (2 * (a * a) ≤ 4 * (2 ^ j * 2 ^ j) * (N * N))

private theorem arg_eq (a j : ℕ) : -(((a * a : ℕ) : ℝ) / ((4 * (2 ^ j * 2 ^ j) : ℕ) : ℝ)) = -(((a : ℝ) / 2 ^ j) ^ 2 / 4) := by
  push_cast; field_simp

theorem cenJ_ok {N a j : ℕ} (h : cenOK N a j = true) :
    In P (cenJ P N j a).1 (jR 0 ((a : ℝ) / 2 ^ j)) ∧ In P (cenJ P N j a).2 (jR 1 ((a : ℝ) / 2 ^ j)) := by
  simp only [cenOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hN⟩, h1⟩ := h
  obtain ⟨s1, s2, -, -⟩ := sumsJ_ok (P := P) (by positivity) hN h1
  rw [arg_eq] at s1 s2
  refine ⟨by rw [jR_zero]; exact s1, ?_⟩
  have := lin_ok s2 s2 a 0 (by positivity : 0 < 2 * 2 ^ j)
  refine in_eq this ?_
  rw [jR_one]; push_cast; field_simp; ring

theorem cenY_ok {N Nl e a j : ℕ} {G T : B} (hG : In P G gK) (hT : In P T (2 / Real.pi)) (h : cenOK N a j = true)
    (h1 : 2 ^ e ≤ a) (h2 : a ≤ 3 * 2 ^ e) :
    In P (cenY P N Nl e j a G T).1 (yR 0 ((a : ℝ) / 2 ^ j)) ∧ In P (cenY P N Nl e j a G T).2 (yR 1 ((a : ℝ) / 2 ^ j)) := by
  simp only [cenOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hN⟩, h3⟩ := h
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hc : (0 : ℝ) < (a : ℝ) / 2 ^ j := by positivity
  obtain ⟨s1, s2, s3, s4⟩ := sumsJ_ok (P := P) (by positivity) hN h3
  rw [arg_eq] at s1 s2 s3 s4
  rw [← jR_zero] at s1
  have l := logC_ok (P := P) (n := Nl) (j := j) h1 h2
  rw [Nat.cast_pow, Nat.cast_ofNat] at l
  have L := lin_ok l hG 1 (-1) one_pos
  have J1 := lin_ok s2 s2 a 0 (by positivity : 0 < 2 * 2 ^ j)
  simp only [cenY, forceB_eq]
  constructor
  · refine in_eq (mulB_ok hT (lin_ok (mulB_ok L s1) s3 1 (-1) one_pos)) ?_
    rw [yR_zero hc]; push_cast; ring
  · refine in_eq (mulB_ok hT (lin_ok (lin_ok (mulB_ok L J1) (lin_ok s1 s1 1 0 ha) 1 (-(2 ^ j : ℕ) : ℤ) one_pos)
      (lin_ok s4 s4 a 0 (by positivity : 0 < 2 * 2 ^ j)) 1 (-1) one_pos)) ?_
    rw [yR_one hc, jR_one]; push_cast; field_simp; ring

end Mathri.Special.BesselJ
