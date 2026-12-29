/-
The model of `(s - 1)·ζ(s)` on `s = c + x`, `|x| ≤ 1`, that the kernel computes from the Euler–Maclaurin
formula (`emF`), for an integer `c` of either sign: at negative `s` too the formula holds, with enough
terms, and the integers have the bits that cancel. Its data are the logarithms of the integers and the
numbers `B_j/j!` (`EmData`), checked in `Mathri.Special.RiemannZeta.EmData`.

`emF_ok`: it is a model (`DOk`) of `emMain`, the formula without its remainder times `s - 1`;
`emMain_near`: how far `emMain` is from `(s - 1)·ζ(s)`; `emMain_zero`: it vanishes at the trivial zeros.
-/
module

public import Mathri.Special.RiemannZeta.Diff
public import Mathri.Special.RiemannZeta.EulerMac
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.Poly Finset
open scoped Nat

/-- Logarithms in units of `2^-bits` (`logs[n]` of `n`) and `B_{j+2}/(j+2)!` as pairs `(a, b)`. -/
structure EmData where
  bits : ℕ
  logs : List ℤ
  betas : List (ℤ × ℕ)

/-- What the data promise, for the integers up to `M`. -/
structure EmData.Ok (E : EmData) (M : ℕ) : Prop where
  log : ∀ n : ℕ, 1 ≤ n → n ≤ M → (0 : ℝ) ≤ 2 ^ E.bits * Real.log n - (E.logs.getD n 0 : ℤ) ∧
    2 ^ E.bits * Real.log n - (E.logs.getD n 0 : ℤ) ≤ 1
  log_le : ∀ n : ℕ, 1 ≤ n → n ≤ M → Real.log n ≤ 3
  beta : ∀ j < E.betas.length, 0 < (E.betas.getD j (0, 1)).2 ∧
    ((E.betas.getD j (0, 1)).1 : ℝ) / (E.betas.getD j (0, 1)).2 = (bernoulli (j + 2) : ℝ) / (j + 2)!

/-- The model of `n^-(c+x)`. -/
def powT (E : EmData) (K m n : ℕ) (c : ℤ) : IMod :=
  forceZ (E.logs.getD n 0 / 2 ^ (E.bits - K)) fun L => iforce (iexp K L (m + 1)) fun T =>
    if 0 ≤ c then iscale 1 (n ^ c.toNat) T else iscale (n ^ (-c).toNat : ℕ) 1 T

theorem powT_ok {E : EmData} {M : ℕ} (hE : E.Ok M) {K m n : ℕ} (hK : K ≤ E.bits) (h1 : 1 ≤ n) (hn : n ≤ M)
    (hm : 5 ≤ m + 1) (c : ℤ) : DOk K (fun x => (n : ℝ) ^ (-(c + x))) (powT E K m n c) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hl : |2 ^ K * Real.log n - ((E.logs.getD n 0 / 2 ^ (E.bits - K) : ℤ) : ℝ)| ≤ 1 := by
    obtain ⟨l1, l2⟩ := hE.log n h1 hn
    have e1 : E.bits - K = d := by omega
    rw [e1]
    rw [hd, pow_add] at l1 l2
    generalize E.logs.getD n 0 = L at *
    have hp : (0 : ℤ) < 2 ^ d := by positivity
    have q1 := Int.emod_add_mul_ediv L (2 ^ d)
    have q2 := Int.emod_nonneg L hp.ne'
    have q3 : L % 2 ^ d + 1 ≤ 2 ^ d := Int.emod_lt_of_pos L hp
    have hpR : (0 : ℝ) < 2 ^ d := by positivity
    have r1 : ((L % 2 ^ d : ℤ) : ℝ) + 2 ^ d * ((L / 2 ^ d : ℤ) : ℝ) = L := by exact_mod_cast q1
    have r2 : (0 : ℝ) ≤ ((L % 2 ^ d : ℤ) : ℝ) := by exact_mod_cast q2
    have r3 : ((L % 2 ^ d : ℤ) : ℝ) + 1 ≤ 2 ^ d := by exact_mod_cast q3
    generalize ((L % 2 ^ d : ℤ) : ℝ) = r at *
    generalize ((L / 2 ^ d : ℤ) : ℝ) = q at *
    have k1 : 0 ≤ 2 ^ d * (2 ^ K * Real.log n - q) := by linarith only [r1, r2, l1]
    have k2 : 2 ^ d * (2 ^ K * Real.log n - q) ≤ 2 ^ d * 1 := by linarith only [r1, r3, l2]
    rw [abs_le]
    have k3 := nonneg_of_mul_nonneg_right k1 hpR
    exact ⟨by linarith only [k3], le_of_mul_le_mul_left k2 hpR⟩
  have h3 : |Real.log n| ≤ 3 := by
    rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h1))]; exact hE.log_le n h1 hn
  have h := dexp_ok (K := K) hl h3 hm
  have ex : ∀ x : ℝ, (n : ℝ) ^ (-((c : ℝ) + x)) = (n : ℝ) ^ (-c) * Real.exp (-(x * Real.log n)) := by
    intro x
    rw [neg_add, Real.rpow_add hn0, ← Real.rpow_intCast, Real.rpow_def_of_pos hn0 (-x)]
    push_cast; congr 2; ring
  unfold powT
  rw [forceZ_eq, iforce_eq]
  split_ifs with hc
  · refine (dscale_ok 1 (b := n ^ c.toNat) (by positivity) h).congr fun x _ => ?_
    rw [ex]; congr 1
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hc
    simp [zpow_neg]
  · refine (dscale_ok ((n ^ (-c).toNat : ℕ) : ℤ) (b := 1) one_pos h).congr fun x _ => ?_
    rw [ex]; congr 1
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -c by omega)
    rw [hk]; simp

/-- The model of `Σ_{1 ≤ i ≤ j} i^-(c+x)`. -/
def sumT (E : EmData) (K m : ℕ) (c : ℤ) : ℕ → IMod
  | 0 => ⟨[], 0⟩
  | j + 1 => iforce (sumT E K m c j) fun S => iforce (powT E K m (j + 1) c) fun T => iadd S T

theorem dzero_ok (K : ℕ) : DOk K (fun _ => 0) ⟨[], 0⟩ :=
  ⟨fun _ => 0, by simp, by simp, fun x _ => by simp [ev]⟩

theorem sumT_ok {E : EmData} {M : ℕ} (hE : E.Ok M) {K m : ℕ} (hK : K ≤ E.bits) (hm : 5 ≤ m + 1) (c : ℤ) :
    ∀ j ≤ M, DOk K (fun x => ∑ i ∈ range j, ((i + 1 : ℕ) : ℝ) ^ (-(c + x))) (sumT E K m c j)
  | 0, _ => by simpa [sumT] using dzero_ok K
  | j + 1, h => by
    simp only [sumT, iforce_eq]
    refine (dadd_ok (sumT_ok hE hK hm c j (by omega))
      (powT_ok hE hK (n := j + 1) (by omega) h hm c)).congr fun x _ => ?_
    rw [sum_range_succ]

/-- `Σ_j β_j·s(s+1)…(s+j)/N^(j+1)`, by Horner's rule. -/
noncomputable def corrR (N : ℕ) : List (ℤ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (a, b) :: r, s => s / N * ((a : ℝ) / b + corrR N r (s + 1))

theorem corrR_eq (N : ℕ) : ∀ (l : List (ℤ × ℕ)) (s : ℝ), corrR N l s =
    ∑ j ∈ range l.length, ((l.getD j (0, 1)).1 : ℝ) / (l.getD j (0, 1)).2 * rise s (j + 1) / N ^ (j + 1)
  | [], s => by simp [corrR]
  | (a, b) :: r, s => by
    rw [corrR, corrR_eq N r, List.length_cons, sum_range_succ', mul_add, mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      have : rise s (j + 1 + 1) = s * rise (s + 1) (j + 1) := by
        unfold rise; rw [prod_range_succ', mul_comm]
        push_cast; rw [add_zero]; congr 1
        exact prod_congr rfl fun i _ => by ring
      rw [this, pow_succ _ (j + 1)]; simp only [List.getD_cons_succ]; ring
    · simp [rise]; ring

/-- The model of `W·Σ_j …`, `W` that of `N^-(c+x)`. -/
def corrT (N D : ℕ) (W : IMod) : List (ℤ × ℕ) → ℤ → IMod
  | [], _ => ⟨[], 0⟩
  | (a, b) :: r, c => iforce (corrT N D W r (c + 1)) fun T =>
    iforce (if a = 0 then T else iadd (iscale a b W) T) fun U =>
    iforce (dlin c 1 U) fun V => iforce (iscale 1 N V) fun X => itake (D + 1) X

theorem corrT_ok {K N D : ℕ} (hN : 0 < N) {w : ℝ → ℝ} {W : IMod} (hW : DOk K w W) :
    ∀ (l : List (ℤ × ℕ)) (c : ℤ), (∀ j < l.length, 0 < (l.getD j (0, 1)).2) →
    DOk K (fun x => w x * corrR N l (c + x)) (corrT N D W l c)
  | [], c, _ => by simpa [corrT, corrR] using dzero_ok K
  | (a, b) :: r, c, hb => by
    have hr := corrT_ok hN hW r (c + 1) (D := D) fun j hj => by simpa using hb (j + 1) (by simpa using hj)
    have h0 : 0 < b := by simpa using hb 0 (by simp)
    simp only [corrT, iforce_eq]
    refine ditake_ok D (DOk.congr (dscale_ok 1 hN (dlin_ok c 1
      (f := fun x => (a : ℝ) / b * w x + w x * corrR N r ((c + 1 : ℤ) + x)) ?_)) fun x _ => ?_)
    · split_ifs with ha
      · exact hr.congr fun x _ => by simp [ha]
      · exact dadd_ok (dscale_ok a h0 hW) hr
    · rw [corrR]; push_cast
      rw [show (c : ℝ) + 1 + x = c + x + 1 by ring]; ring

/-- The Euler–Maclaurin formula times `s - 1`, without its remainder, at `s = c + x`. -/
noncomputable def emMain (N k : ℕ) (c x : ℝ) : ℝ :=
  (c - 1 + x) * (∑ i ∈ range (N - 1), ((i + 1 : ℕ) : ℝ) ^ (-(c + x)) +
    (N : ℝ) ^ (-(c + x)) * emCorr N k (c + x)) + N * (N : ℝ) ^ (-(c + x))

/-- Its model. -/
def emF (E : EmData) (K N k m D : ℕ) (c : ℤ) : IMod :=
  iforce (powT E K m N c) fun W =>
  iforce (corrT N D W (E.betas.take (2 * k - 1)) c) fun T =>
  iforce (sumT E K m c (N - 1)) fun S =>
  iforce (iadd S (iadd (iscale 1 2 W) T)) fun X =>
  iforce (dlin (c - 1) 1 X) fun Y => iadd Y (iscale N 1 W)

/-- **The kernel's model of the formula.** -/
theorem emF_ok {E : EmData} {M : ℕ} (hE : E.Ok M) {K N k m D : ℕ} (hK : K ≤ E.bits) (hN : 0 < N)
    (hNM : N ≤ M) (hm : 5 ≤ m + 1) (hk : 2 * k - 1 ≤ E.betas.length) (c : ℤ) :
    DOk K (emMain N k c) (emF E K N k m D c) := by
  have hlen : (E.betas.take (2 * k - 1)).length = 2 * k - 1 := by rw [List.length_take]; omega
  have hget : ∀ j < 2 * k - 1, (E.betas.take (2 * k - 1)).getD j (0, 1) = E.betas.getD j (0, 1) := by
    intro j hj; simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  have hW := powT_ok hE hK hN hNM hm c
  have hT := corrT_ok (D := D) hN hW (E.betas.take (2 * k - 1)) c fun j hj => by
    rw [hlen] at hj; rw [hget j hj]; exact (hE.beta j (by omega)).1
  have hS := sumT_ok hE hK hm c (N - 1) (by omega)
  simp only [emF, iforce_eq]
  refine (dadd_ok (dlin_ok (c - 1) 1 (dadd_ok hS (dadd_ok (dscale_ok 1 (b := 2) two_pos hW) hT)))
    (dscale_ok N one_pos hW)).congr fun x _ => ?_
  rw [emMain, emCorr, corrR_eq, hlen]
  have e : ∑ j ∈ range (2 * k - 1), (((E.betas.take (2 * k - 1)).getD j (0, 1)).1 : ℝ) /
      ((E.betas.take (2 * k - 1)).getD j (0, 1)).2 * rise (c + x) (j + 1) / N ^ (j + 1) =
      ∑ j ∈ range (2 * k - 1), (bernoulli (j + 2) : ℝ) / (j + 2)! * rise (c + x) (j + 1) / N ^ (j + 1) := by
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [hget j hj, (hE.beta j (by omega)).2]
  rw [e]; push_cast; ring

/-- The bound of the remainder over `|x| ≤ 1`: `4/6^(2k)·Π(|c+i|+1)·N^(2-2k-c)/(c-2+2k)`; at a trivial zero
`c` without the factor that vanishes there. -/
def remB (N k : ℕ) (c : ℤ) : ℚ :=
  4 / 6 ^ (2 * k) * (∏ i ∈ range (2 * k), if c + i = 0 ∧ c < 0 then 1 else |(c + i : ℚ)| + 1) *
    (N : ℚ) ^ (2 - 2 * (k : ℤ) - c) / (c - 2 + 2 * k)

private theorem rise_abs_le {k : ℕ} {c : ℤ} {x : ℝ} (hx : |x| ≤ 1) (y : ℝ)
    (hy : |x| ≤ y) (h1 : 1 ≤ y ∨ (c < 0 ∧ ∃ i ∈ range (2 * k), c + (i : ℤ) = 0)) :
    |rise (c + x) (2 * k)| ≤ y *
      ((∏ i ∈ range (2 * k), if c + i = 0 ∧ c < 0 then 1 else |(c + i : ℚ)| + 1 : ℚ) : ℝ) := by
  have hy0 : 0 ≤ y := (abs_nonneg x).trans hy
  have hf : ∀ i : ℕ, |(c : ℝ) + x + i| ≤ |((c : ℝ) + i)| + 1 := fun i => by
    rw [show (c : ℝ) + x + i = (c + i) + x by ring]
    exact (abs_add_le _ _).trans (by linarith only [hx])
  unfold rise
  rw [abs_prod, Rat.cast_prod]
  by_cases hz : c < 0 ∧ ∃ i ∈ range (2 * k), c + (i : ℤ) = 0
  · obtain ⟨hc, i, hi, h0⟩ := hz
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase (range (2 * k)) _ hi, ite_eq_left ⟨h0, hc⟩, Rat.cast_one, one_mul]
    have h0' : (c : ℝ) + i = 0 := by exact_mod_cast h0
    refine mul_le_mul (by rw [show (c : ℝ) + x + i = (c + i) + x by ring, h0', zero_add]; exact hy)
      (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_) (prod_nonneg fun _ _ => abs_nonneg _) hy0
    have hj' : ¬(c + (j : ℤ) = 0 ∧ c < 0) := fun h => (mem_erase.1 hj).1 (by omega)
    rw [ite_eq_right hj']; push_cast; exact hf j
  · have h1' : 1 ≤ y := h1.resolve_right hz
    have hP : 0 ≤ ∏ i ∈ range (2 * k), |(c : ℝ) + x + i| := prod_nonneg fun _ _ => abs_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1' ?_)
    · rw [one_mul]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
      rw [ite_eq_right fun h => hz ⟨h.2, j, hj, h.1⟩]; push_cast; exact hf j
    · refine prod_nonneg fun j _ => ?_
      split_ifs <;> push_cast <;> positivity

/-- **`emMain` is `(s - 1)·ζ(s)`** up to the remainder of the formula, which has the factor `x` at a
trivial zero (`y = |x|` there, `y = 1` elsewhere). -/
theorem emMain_near {N k : ℕ} {c : ℤ} {x : ℝ} (hN : 0 < N) (hk : k ≠ 0) (hc : 2 < c + 2 * (k : ℤ)) (hx : |x| ≤ 1)
    (hs : (c : ℝ) + x ≠ 1) (y : ℝ) (hy : |x| ≤ y)
    (h1 : 1 ≤ y ∨ (c < 0 ∧ ∃ i ∈ range (2 * k), c + (i : ℤ) = 0)) :
    |(c - 1 + x) * zetaR (c + x) - emMain N k c x| ≤ |(c : ℝ) - 1 + x| * (y * (remB N k c : ℚ)) := by
  have hx' := abs_le.1 hx
  have hcR : (2 : ℝ) < c + 2 * k := by exact_mod_cast hc
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith only [hN1]
  have h := zeta_em_le (s := c + x) hN hk (by linarith only [hcR, hx'.1]) hs
  have e0 : (c - 1 + x) * zetaR (c + x) - emMain N k c x = (c - 1 + x) * (zetaR (c + x) -
      (∑ n ∈ range (N - 1), ((n + 1 : ℕ) : ℝ) ^ (-(c + x : ℝ)) + (N : ℝ) ^ (1 - (c + x : ℝ)) / (c + x - 1) +
        (N : ℝ) ^ (-(c + x : ℝ)) * emCorr N k (c + x))) := by
    have hd : (c : ℝ) + x - 1 ≠ 0 := sub_ne_zero.2 hs
    have e1 : (N : ℝ) ^ (1 - (c + x : ℝ)) = N * (N : ℝ) ^ (-(c + x : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
    rw [emMain, e1, show (c : ℝ) - 1 + x = c + x - 1 by ring]
    field_simp; ring
  rw [e0, abs_mul]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (abs_nonneg _)
  have hr := rise_abs_le (k := k) hx y hy h1
  set P := ((∏ i ∈ range (2 * k), if c + i = 0 ∧ c < 0 then 1 else |(c + i : ℚ)| + 1 : ℚ) : ℝ) with hP
  have h6 : 4 / (2 * Real.pi) ^ (2 * k) ≤ 4 / 6 ^ (2 * k) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.pi_gt_three]) _)
  have h7 : (N : ℝ) ^ (1 - (c + x : ℝ) - 2 * k) / (c + x + 2 * k - 1) ≤
      (N : ℝ) ^ (2 - 2 * (k : ℤ) - c) / (c - 2 + 2 * k) := by
    refine div_le_div₀ (by positivity) ?_ (by linarith only [hcR]) (by linarith only [hx'.1])
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [hx'.1])
  have h8 : 0 ≤ y * P := (abs_nonneg _).trans hr
  have h9 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - (c + x : ℝ) - 2 * k) / (c + x + 2 * k - 1) :=
    div_nonneg (by positivity) (by linarith only [hcR, hx'.1])
  have e2 : y * ((remB N k c : ℚ) : ℝ) = 4 / 6 ^ (2 * k) * (y * P) *
      ((N : ℝ) ^ (2 - 2 * (k : ℤ) - c) / (c - 2 + 2 * k)) := by
    rw [remB, hP]; push_cast; ring
  rw [e2]
  exact mul_le_mul (mul_le_mul h6 hr (abs_nonneg _) (by positivity)) h7 h9 (by positivity)

theorem zetaR_trivial (m : ℕ) : zetaR (-(2 * ((m : ℝ) + 1))) = 0 := by
  unfold zetaR
  have := riemannZeta_neg_two_mul_nat_add_one m
  rw [show ((-(2 * ((m : ℝ) + 1)) : ℝ) : ℂ) = -2 * ((m : ℂ) + 1) by push_cast; ring, this, Complex.zero_re]

/-- The formula vanishes at the trivial zeros. -/
theorem emMain_zero {N k m : ℕ} (hN : 0 < N) (hk : 2 * (m + 1) < 2 * k) :
    emMain N k ((-(2 * ((m : ℤ) + 1)) : ℤ) : ℝ) 0 = 0 := by
  have ec : ((-(2 * ((m : ℤ) + 1)) : ℤ) : ℝ) = -(2 * ((m : ℝ) + 1)) := by push_cast; ring
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hkR : ((m : ℝ) + 1) + 1 ≤ k := by exact_mod_cast (show m + 1 + 1 ≤ k by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := zeta_eq_em (s := -(2 * ((m : ℝ) + 1))) hN (k := k) (by omega) (by linarith only [hkR])
    (by linarith only [hm])
  have hr : rise (-(2 * ((m : ℝ) + 1))) (2 * k) = 0 :=
    prod_eq_zero (mem_range.2 hk) (by push_cast; ring)
  rw [zetaR_trivial, hr, zero_div, zero_mul, sub_zero] at h
  have hd : -(2 * ((m : ℝ) + 1)) - 1 ≠ 0 := by linarith only [hm]
  have e1 : (N : ℝ) ^ (1 - -(2 * ((m : ℝ) + 1))) = N * (N : ℝ) ^ (-(-(2 * ((m : ℝ) + 1)))) := by
    rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
  rw [e1] at h
  rw [emMain, ec, add_zero, add_zero]
  generalize (N : ℝ) ^ (-(-(2 * ((m : ℝ) + 1)))) = w at *
  have h2 := congrArg (fun z => (-(2 * ((m : ℝ) + 1)) - 1) * z) h
  simp only [mul_zero] at h2
  rw [mul_add, mul_add, mul_div_cancel₀ _ hd] at h2
  linarith only [h2]

end Mathri.Special.RiemannZeta
