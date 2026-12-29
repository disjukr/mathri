/-
Bounds of the Hurwitz zeta function `ζ(k, c) = Σ 1/(c + m)^k` (`Mathri.Real.hz`) at a dyadic
`c = a/2^t`, cheap for the kernel: `S` terms on integers, each rounded down (`sumN`), then the
Euler–Maclaurin formula at `c + S` from the literal list `bernL` of `B_{2i+2}/(2i+2)!`
(`hzNear`, `hzNear_spec`).
-/
module

public import Mathri.Real.LogGamma
public import Mathri.Real.PolyBound
import FloatLib.Numerics.Enclosure.Special.Bernoulli

@[expose] public section

namespace Mathri.Real

open Finset FloatLib.Numerics Mathri.Poly
open scoped Nat

/-- `Σ_{m<S} ⌊2^F/(c + m)^k⌋` for `c = a/2^t`. -/
def sumN (F t k a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.add (sumN F t k a m)
      (Nat.div (Nat.mul (Nat.pow 2 F) (Nat.pow (Nat.pow 2 t) k)) (Nat.pow (Nat.add a (Nat.mul m (Nat.pow 2 t))) k))

private theorem sumN_succ (F t k a m : ℕ) :
    sumN F t k a (m + 1) = sumN F t k a m + 2 ^ F * (2 ^ t) ^ k / (a + m * 2 ^ t) ^ k := rfl

theorem sumN_spec (F t k : ℕ) {a : ℕ} (ha : 0 < a) : ∀ S : ℕ,
    (sumN F t k a S : ℝ) ≤ 2 ^ F * ∑ m ∈ range S, 1 / ((a : ℝ) / 2 ^ t + m) ^ k ∧
      2 ^ F * ∑ m ∈ range S, 1 / ((a : ℝ) / 2 ^ t + m) ^ k ≤ sumN F t k a S + S
  | 0 => by simp [sumN]
  | S + 1 => by
    obtain ⟨h1, h2⟩ := sumN_spec F t k ha S
    have hp : 0 < (a + S * 2 ^ t) ^ k := by positivity
    have e : 2 ^ F * (1 / ((a : ℝ) / 2 ^ t + S) ^ k) =
        ((2 ^ F * (2 ^ t) ^ k : ℕ) : ℝ) / ((a + S * 2 ^ t) ^ k : ℕ) := by
      have : (a : ℝ) / 2 ^ t + S = (a + S * 2 ^ t) / 2 ^ t := by field_simp
      rw [this, div_pow]; push_cast
      field_simp
    have h3 := Nat.cast_div_le (α := ℝ) (m := 2 ^ F * (2 ^ t) ^ k) (n := (a + S * 2 ^ t) ^ k)
    have h4 : ((2 ^ F * (2 ^ t) ^ k : ℕ) : ℝ) / ((a + S * 2 ^ t) ^ k : ℕ) ≤
        ((2 ^ F * (2 ^ t) ^ k / (a + S * 2 ^ t) ^ k : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hp)]
      have := Nat.lt_div_mul_add (a := 2 ^ F * (2 ^ t) ^ k) hp
      have h5 := (Nat.cast_le (α := ℝ)).2 this.le
      push_cast at h5 ⊢
      linarith only [h5]
    rw [sum_range_succ, mul_add, e, sumN_succ]
    push_cast at h3 h4 ⊢
    constructor <;> linarith only [h1, h2, h3, h4]

/-- `B_{2i+2}/(2i+2)!`. -/
def bernL : List ℚ :=
  [1 / 12, -1 / 720, 1 / 30240, -1 / 1209600, 1 / 47900160, -691 / 1307674368000, 1 / 74724249600,
    -3617 / 10670622842880000, 43867 / 5109094217170944000, -174611 / 802857662698291200000,
    77683 / 14101100039391805440000, -236364091 / 1693824136731743669452800000,
    657931 / 186134520519971831808000000]

private theorem bernL_eq : ∀ i < 13, bernL.getD i 0 =
    (bernoulliTable 28).getD (2 * i + 2) 0 / ((2 * i + 2)! : ℕ) := by decide +kernel

private theorem bern_odd (i : ℕ) : bernoulli (2 * i + 3) = 0 :=
  bernoulli_eq_zero_of_odd ⟨i + 1, by omega⟩ (by omega)

/-- `Σ l_i·p·(k+2n+1)(k+2n+2)…/C²…`: the corrections, `p` the factor of the first. -/
def corr (k C2 : ℚ) : List ℚ → ℕ → ℚ → ℚ
  | [], _, _ => 0
  | b :: l, n, p => b * p + corr k C2 l (n + 1) (p * ((k + (2 * n + 1 : ℕ)) * (k + (2 * n + 2 : ℕ)) / C2))

private theorem corr_eq (k C : ℚ) (hC : C ≠ 0) : ∀ (l : List ℚ) (n : ℕ),
    corr k (C * C) l n ((∏ i ∈ range (2 * n + 1), (k + (i : ℚ))) / C ^ (2 * n + 1)) =
      ∑ i ∈ range l.length, l.getD i 0 * ((∏ j ∈ range (2 * (n + i) + 1), (k + (j : ℚ))) / C ^ (2 * (n + i) + 1))
  | [], n => by simp [corr]
  | b :: l, n => by
    have ih := corr_eq k C hC l (n + 1)
    have e : (∏ i ∈ range (2 * n + 1), (k + (i : ℚ))) / C ^ (2 * n + 1) *
        ((k + (2 * n + 1 : ℕ)) * (k + (2 * n + 2 : ℕ)) / (C * C)) =
        (∏ i ∈ range (2 * (n + 1) + 1), (k + (i : ℚ))) / C ^ (2 * (n + 1) + 1) := by
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, prod_range_succ _ (2 * n + 1 + 1),
        prod_range_succ _ (2 * n + 1)]
      generalize ∏ i ∈ range (2 * n + 1), (k + (i : ℚ)) = P
      field_simp
      ring
    rw [corr, e, ih, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show n + 1 + i = n + (i + 1) by ring]

private theorem sum_even (f : ℕ → ℝ) (hf : ∀ i, f (2 * i + 1) = 0) : ∀ K : ℕ,
    ∑ j ∈ range (2 * (K + 1) - 1), f j = ∑ i ∈ range (K + 1), f (2 * i)
  | 0 => by simp
  | K + 1 => by
    rw [show 2 * (K + 1 + 1) - 1 = (2 * (K + 1) - 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_even f hf K, sum_range_succ (n := K + 1), show 2 * (K + 1) - 1 = 2 * K + 1 by omega, hf,
      show 2 * K + 1 + 1 = 2 * (K + 1) by ring, add_zero]

/-- What the formula gives for `ζ(k, C)`. -/
def tailQ (k : ℕ) (C : ℚ) : ℚ :=
  1 / C ^ k * (C / (k - 1) + 1 / 2 + corr k (C * C) bernL 0 (k / C))

theorem tailQ_spec {k : ℕ} (hk : 2 ≤ k) {C : ℚ} (hC : k + 26 ≤ C) :
    |hz k C - tailQ k C| ≤ 4 / 6 ^ 26 := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hCR : (k : ℝ) + 26 ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) < C := by linarith only [hCR, hk1]
  have hC0' : C ≠ 0 := by rintro rfl; simp at hC0
  have h := abs_zeta_sub_le hk1 (k := 13) (by norm_num) (c := C) (by push_cast; linarith only [hCR])
  rw [← hz_eq_zeta k hC0, Real.rpow_neg hC0.le, Real.rpow_natCast] at h
  rw [show 2 * 13 - 1 = 2 * (12 + 1) - 1 from rfl,
    sum_even _ (fun i => by rw [show 2 * i + 1 + 2 = 2 * i + 3 by ring, bern_odd]; simp) 12] at h
  have hc := corr_eq k C hC0' bernL 0
  simp only [mul_zero, zero_add, range_one, prod_singleton, Nat.cast_zero, add_zero, pow_one] at hc
  have e : ((tailQ k C : ℚ) : ℝ) = ((C : ℝ) ^ k)⁻¹ * ((C : ℝ) / (k - 1) + 1 / 2 +
      ∑ i ∈ range (12 + 1), (bernoulli (2 * i + 2) : ℝ) / ((2 * i + 2)! : ℝ) *
        (∏ i ∈ range (2 * i + 1), ((k : ℝ) + (i : ℝ))) / (C : ℝ) ^ (2 * i + 1)) := by
    unfold tailQ
    rw [hc]
    push_cast
    rw [one_div]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < 13 := mem_range.1 hi
    have hb := bernL_eq i hi'
    rw [getD_bernoulliTable (by omega), ← bernoulli_eq_bernoulli'_of_ne_one (by omega)] at hb
    rw [hb]; push_cast; ring
  rw [e]; exact h

/-- `k` of the numerator and the denominator of `q`, evaluated first. -/
def forceQ {α : Type} (q : ℚ) (k : ℤ → ℕ → α) : α := forceZ q.num fun n => forceN q.den fun d => k n d

@[simp] theorem forceQ_eq {α : Type} (q : ℚ) (k : ℤ → ℕ → α) : forceQ q k = k q.num q.den := by
  simp [forceQ]

/-- `|s + 2^F·q - z| + g ≤ e`, on integers, each evaluated once. -/
def nearZ (F s : ℕ) (q : ℚ) (z : ℤ) (g e : ℕ) : Bool :=
  forceN s fun s => forceQ q fun n d =>
    Nat.ble (Nat.add (Int.natAbs (Int.sub (Int.add (Int.mul (Int.ofNat s) (Int.ofNat d))
      (Int.mul (Int.ofNat (Nat.pow 2 F)) n)) (Int.mul z (Int.ofNat d)))) (Nat.mul g d)) (Nat.mul e d)

theorem nearZ_spec {F s : ℕ} {q : ℚ} {z : ℤ} {g e : ℕ} (h : nearZ F s q z g e = true) :
    |(s : ℝ) + 2 ^ F * q - z| + g ≤ e := by
  simp only [nearZ, forceN_eq, forceQ_eq, Nat.ble_eq] at h
  have h' : ((s : ℤ) * q.den + 2 ^ F * q.num - z * q.den).natAbs + g * q.den ≤ e * q.den := h
  have h1 : |(((s : ℤ) * q.den + 2 ^ F * q.num - z * q.den : ℤ) : ℝ)| + g * q.den ≤ e * q.den := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h'
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have e1 : |(s : ℝ) + 2 ^ F * q - z| * q.den = |(((s : ℤ) * q.den + 2 ^ F * q.num - z * q.den : ℤ) : ℝ)| := by
    have : |(s : ℝ) + 2 ^ F * q - z| * q.den = |((s : ℝ) + 2 ^ F * q - z) * q.den| := by
      rw [abs_mul, abs_of_pos hd]
    rw [this, hq]; congr 1; push_cast; field_simp
  rw [← e1, ← add_mul] at h1
  exact le_of_mul_le_mul_right h1 hd

/-- `ζ(k, c)`, `c = a/2^t`, is within `e·2^-F` of `z·2^-F`, from `S` terms. -/
def hzNear (F t a S k : ℕ) (z : ℤ) (e : ℕ) : Bool :=
  forceN (Nat.pow 2 t) fun T => forceN (Nat.add a (Nat.mul S T)) fun A =>
    forceN (Nat.add S (Nat.succ (Nat.div (Nat.mul (Nat.pow 2 F) 4) (Nat.pow 6 26)))) fun g =>
      Nat.ble 2 k && Nat.ble 1 a && Nat.ble (Nat.mul (Nat.add k 26) T) A &&
        nearZ F (sumN F t k a S) (tailQ k ((A : ℚ) / (T : ℚ))) z g e

/-- The first terms of the series. -/
theorem hz_split {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) (S : ℕ) :
    hz k c = ∑ m ∈ range S, 1 / (c + m) ^ k + hz k (c + S) := by
  unfold hz
  rw [← (summable_hz hk hc).sum_add_tsum_nat_add S]
  congr 1
  refine tsum_congr fun m => ?_
  push_cast
  rw [add_assoc, add_comm (S : ℝ)]

theorem hzNear_spec {F t a S k : ℕ} {z : ℤ} {e : ℕ} (h : hzNear F t a S k z e = true) :
    |hz k ((a : ℝ) / 2 ^ t) - z / 2 ^ F| ≤ e / 2 ^ F := by
  simp only [hzNear, forceN_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨hk, ha⟩, hC⟩, h⟩ := h
  replace hC : (k + 26) * 2 ^ t ≤ a + S * 2 ^ t := hC
  replace h : nearZ F (sumN F t k a S) (tailQ k (((a + S * 2 ^ t : ℕ) : ℚ) / (2 ^ t : ℕ))) z
    (S + (2 ^ F * 4 / 6 ^ 26 + 1)) e = true := h
  have hc : (0 : ℝ) < (a : ℝ) / 2 ^ t := by have : (0 : ℝ) < a := by exact_mod_cast ha
                                            positivity
  have h2 : (0 : ℚ) < (2 ^ t : ℕ) := by positivity
  have ht := tailQ_spec hk (C := ((a + S * 2 ^ t : ℕ) : ℚ) / (2 ^ t : ℕ)) (by
    rw [le_div_iff₀ h2]; exact_mod_cast hC)
  have eC : ((((a + S * 2 ^ t : ℕ) : ℚ) / (2 ^ t : ℕ) : ℚ) : ℝ) = (a : ℝ) / 2 ^ t + S := by
    push_cast; field_simp
  rw [eC] at ht
  obtain ⟨s1, s2⟩ := sumN_spec F t k ha S
  have h' := nearZ_spec h
  have hg : (2 : ℝ) ^ F * (4 / 6 ^ 26) ≤ ((2 ^ F * 4 / 6 ^ 26 + 1 : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := 2 ^ F * 4) (show 0 < 6 ^ 26 by norm_num)
    have h5 := (Nat.cast_le (α := ℝ)).2 this.le
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast at h5 ⊢
    linarith only [h5]
  have hF : (0 : ℝ) < 2 ^ F := by positivity
  rw [hz_split hk hc S, ← mul_le_mul_iff_of_pos_right hF, div_mul_cancel₀ _ hF.ne']
  rw [show |∑ m ∈ range S, 1 / ((a : ℝ) / 2 ^ t + m) ^ k + hz k ((a : ℝ) / 2 ^ t + S) - z / 2 ^ F| * 2 ^ F =
    |2 ^ F * ∑ m ∈ range S, 1 / ((a : ℝ) / 2 ^ t + m) ^ k + 2 ^ F * hz k ((a : ℝ) / 2 ^ t + S) - z| by
    rw [← abs_of_pos hF, ← abs_mul, abs_of_pos hF]; congr 1; field_simp]
  have t2 := mul_le_mul_of_nonneg_left ht hF.le
  rw [← abs_of_pos hF, ← abs_mul, abs_of_pos hF] at t2
  rw [Nat.cast_add S (_ + 1)] at h'
  obtain ⟨a1, a2⟩ := abs_le.1 t2
  have h3 := abs_le.1 (le_sub_iff_add_le.2 h')
  rw [abs_le]
  constructor <;> linarith only [a1, a2, h3.1, h3.2, s1, s2, hg]

end Mathri.Real
