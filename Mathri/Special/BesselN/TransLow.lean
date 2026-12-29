/-
From the absolute error of a cell of the transition region to one relative to `|f| + 2·|x·f'|`. On the quarter `a = (s + a')/4` of a cell
a certificate (`lowOK`) bounds `|p| + 12.5·|v|` from below by a linear form `(w₁·p + w₂·12.5·v)/8`, `|w₁|, |w₂| ≤ 8` (`rel_of_eb`).
-/
module

public import Mathri.Special.BesselN.EdgePol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

private theorem map_ev (c : ℤ) (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (M.map fun r => r.map (c * ·)) = c * ev2 a b M
  | [] => by simp [ev2]
  | r :: M => by rw [List.map_cons, ev2, map_ev c a b M, smul_ev, ev2]; ring

/-- `4^(rows of M)·M` at `a = (s + a')/4`. -/
def subA (s : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: M => force2 (subA s M) fun P => ad2 1 [r.map (4 ^ (M.length + 1) * ·)] (ad2 1 (P.map fun r => r.map (s * ·)) ([] :: P))

theorem subA_ev (s : ℤ) (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (subA s M) = 4 ^ M.length * ev2 ((s + a) / 4) b M
  | [] => by simp [subA, ev2]
  | r :: M => by
    rw [subA, force2_eq, ad2_ev, ad2_ev, map_ev, ev2, ev2, ev2, ev2, subA_ev s a b M, List.length_cons, smul_ev, ev1]
    push_cast; ring

/-- The matrix of `281250·2^50·(w₁·p + w₂·12.5·v - B)`. -/
def lowM (B w₁ w₂ L : ℤ) (M : List (List ℤ)) : List (List ℤ) :=
  ad2 1 [[-281250 * 1125899906842624 * B]] (ad2 (25 * w₂) (M.map fun r => r.map (281250 * w₁ * ·)) (vM L M))

/-- The certificate of `B ≤ w₁·p + w₂·12.5·v` on the quarter `s` of a cell. -/
def lowOK (m : ℕ) (s B w₁ w₂ L : ℤ) (M : List (List ℤ)) : Bool :=
  decide (|w₁| ≤ 8 ∧ |w₂| ≤ 8) && nnOK m 1 [1] ((force2 (lowM B w₁ w₂ L M) (subA s)).map (pad m))

theorem lowOK_spec {m : ℕ} {s B w₁ w₂ L : ℤ} {M : List (List ℤ)} (h : lowOK m s B w₁ w₂ L M = true) {q S : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 4 / 25) (h1 : (4 * L + 1125 * s) / 5000 ≤ S) (h2 : S ≤ (4 * L + 1125 * (s + 1)) / 5000) :
    (B : ℝ) / 8 ≤ |pT L M q S| + 25 / 2 * |pV L M q S| := by
  rw [lowOK, Bool.and_eq_true, decide_eq_true_eq, force2_eq] at h
  obtain ⟨⟨k1, k2⟩, h⟩ := h
  have k1 : |(w₁ : ℝ)| ≤ 8 := by exact_mod_cast k1
  have k2 : |(w₂ : ℝ)| ≤ 8 := by exact_mod_cast k2
  have n := nnOK_spec h (a := 4 * aS L S - s) (b := 25 / 4 * q) (by rw [aS]; linarith only [h1])
    (by rw [aS]; linarith only [h2]) (by positivity) (by linarith only [hq1])
  rw [pad2_ev, subA_ev, show ((s : ℝ) + (4 * aS L S - s)) / 4 = aS L S by ring] at n
  have n := nonneg_of_mul_nonneg_right n (by positivity)
  rw [lowM, ad2_ev, ad2_ev, map_ev] at n
  simp only [ev2, ev1] at n
  push_cast at n
  have a := (le_abs_self (w₁ * pT L M q S)).trans_eq (abs_mul _ _)
  have b := (le_abs_self (w₂ * pV L M q S)).trans_eq (abs_mul _ _)
  have a' := mul_le_mul_of_nonneg_right k1 (abs_nonneg (pT L M q S))
  have b' := mul_le_mul_of_nonneg_right k2 (abs_nonneg (pV L M q S))
  have e : (B : ℝ) ≤ w₁ * pT L M q S + 25 / 2 * (w₂ * pV L M q S) := by
    rw [pT, pV]; linarith only [n]
  linarith only [e, a, b, a', b']

/-- `c` bounds the error of `p`; the numbers are checked in `ℚ`. -/
def relOK (μ H c : ℚ) (B : ℤ) : Bool := decide (H ≤ (1 / 2 ^ 24) ^ 2 ∧ 0 ≤ c ∧ 0 < μ ∧ H ≤ (μ * c) ^ 2 ∧ (2 ^ 28 + 1) * c ≤ B / 8 - 1 / 1000)

theorem rel_of_eb {μ H c : ℚ} {B L : ℤ} (ok : relOK μ H c B = true) {M : List (List ℤ)} {q S : ℝ} {Φ V : ℝ → ℝ} (hq : 0 < q)
    (hq1 : q ≤ 4 / 25) (low : (B : ℝ) / 8 ≤ |pT L M q S| + 25 / 2 * |pV L M q S|) (hE : EB L M q Φ V μ H S) :
    |Φ S - pT L M q S| ≤ 1 / 2 ^ 28 * (|Φ S| + 2 * |V S / q|) ∧ |V S - pV L M q S| ≤ 1 / 2 ^ 24 := by
  rw [relOK, decide_eq_true_eq] at ok
  obtain ⟨hH, c0, m0, hc, hB⟩ := ok
  have hH : (H : ℝ) ≤ (1 / 2 ^ 24) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hH
    push_cast at this; exact this
  have c0 : (0 : ℝ) ≤ c := by exact_mod_cast c0
  have m0 : (0 : ℝ) < μ := by exact_mod_cast m0
  have hc : (H : ℝ) ≤ (μ * c) ^ 2 := by exact_mod_cast hc
  have hB : (2 ^ 28 + 1) * (c : ℝ) ≤ B / 8 - 1 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 hB
    push_cast at this; exact this
  rw [EB] at hE
  have a : |Φ S - pT L M q S| ≤ c := by
    refine abs_le_of_sq_le_sq ?_ c0
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (μ : ℝ) ^ 2)
    rw [← mul_pow, ← mul_pow]
    linarith only [hE, hc, sq_nonneg (V S - pV L M q S)]
  have b : |V S - pV L M q S| ≤ 1 / 2 ^ 24 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    linarith only [hE, hH, sq_nonneg ((μ : ℝ) * (Φ S - pT L M q S))]
  have vq : 25 / 4 * |V S| ≤ |V S / q| := by
    rw [abs_div, abs_of_pos hq, le_div_iff₀ hq]
    linarith only [mul_le_mul_of_nonneg_left hq1 (abs_nonneg (V S))]
  have s1 := abs_sub_abs_le_abs_sub (pT L M q S) (Φ S)
  have s2 := abs_sub_abs_le_abs_sub (pV L M q S) (V S)
  rw [abs_sub_comm] at s1 s2
  exact ⟨by linarith only [a, b, low, vq, s1, s2, hB], b⟩

/-- `K0·√q·p` against the function from the bound of `Φ`. -/
theorem rel_scale {f₀ f₁ : ℝ → ℝ} {n : ℕ} {q S p : ℝ} (hq : 0 < q)
    (h : |fT f₀ f₁ n q S / K0 - p| ≤ 1 / 2 ^ 28 * (|fT f₀ f₁ n q S / K0| + 2 * |vT f₀ f₁ n q S / K0 / q|)) :
    |K0 * √q * p - sN f₀ f₁ n (xT n q S)| ≤ 1 / 2 ^ 28 * (|sN f₀ f₁ n (xT n q S)| + 2 * |dN f₀ f₁ n (xT n q S)|) := by
  have k := mul_pos K0_pos (Real.sqrt_pos.2 hq)
  have k0 := K0_pos.ne'
  have s0 := (Real.sqrt_pos.2 hq).ne'
  have e1 : sN f₀ f₁ n (xT n q S) = K0 * √q * (fT f₀ f₁ n q S / K0) := by rw [fT]; field_simp
  have e2 : dN f₀ f₁ n (xT n q S) = K0 * √q * (vT f₀ f₁ n q S / K0 / q) := by rw [vT]; field_simp
  have m : ∀ y : ℝ, |K0 * √q * y| = K0 * √q * |y| := fun y => by rw [abs_mul, abs_of_pos k]
  rw [e1, e2, ← mul_sub, m, m, m, abs_sub_comm]
  linarith only [mul_le_mul_of_nonneg_left h k.le]

theorem q_le {n : ℕ} (hn : 16 ≤ n) {q : ℝ} (hq : 0 < q) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1) : q ≤ 4 / 25 := by
  by_contra h
  have n1 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have a := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) (by norm_num : 3 ≠ 0)
  have b := pow_le_pow_left₀ (by norm_num) n1 2
  have c := mul_lt_mul a b (by positivity) (by positivity)
  rw [h3] at c; norm_num at c

end Mathri.Special.BesselN
