/-
The rest of Stirling's formula, `log Γ(z) - ((z - 1/2)·log z - z + log(2π)/2)` for `z ≥ 8`, in a double: a polynomial of `s = 128/z² - 1` by `1/z`
(`sdl_ok`).
-/
module

public import Mathri.Special.BetaincReg.F64.HornerE
public import Mathri.Special.BetaincReg.F64.LnF
public import Mathri.Special.GammaInc.Cmp
import Mathri.Special.BetaincReg.F64.Frac2D
import Mathri.Special.BetaincReg.F64.Frac2E
public import Mathri.Special.BetaincReg.F64.LowD
import Mathri.Real.StirlingK
import Mathri.Real.TaylorModel
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg Mathri.Special.GammaInc
open Mathri.Real

set_option exponentiation.threshold 2000

def sdW : List (BitVec 64) :=
  [0x3fb553ea0d6c39e1, 0xbef6a7a422698ee4, 0x3e698f1bdd46f48a, 0xbdf2ade4e3b66c06, 0x3d894e3a1301fed2, 0xbd2b0b7eedbb89ca, 0x3cd4c1bf975f0773,
    0xbc855e1a052755da]

/-- The program, from `i = 1/z`. -/
def sdl (b : Bool) (i : Binary64) : Binary64 :=
  hF b (pFm b (d64 0x4060000000000000) (i * i) (d64 0xbff0000000000000)) (fun w : BitVec 64 => d64 w.toNat) sdW * i

/-! ## The polynomial -/

private def bL : List ℚ := (List.range 13).map fun i => (FloatLib.Numerics.bernoulliTable 27).getD (2 * i + 2) 0 / ((2 * i + 2) * (2 * i + 1)) / 128 ^ i

private def wL : List ℚ := sdW.map fun w => iv w / 2 ^ 130

private theorem chk : sdW.all ivOK = true ∧ pabs (padd (pshift bL 1) (psmul (-1) wL)) 1 ≤ 1 / 2 ^ 56 ∧ pabs (pshift bL 1) 1 ≤ 1 / 11 := by decide +kernel

private theorem hR_pv (x : ℝ) : ∀ l : List (BitVec 64), l.all ivOK = true → hR x (fun w => val (d64 w.toNat)) l = pv (l.map fun w => (iv w : ℚ) / 2 ^ 130) x
  | [], _ => by simp [hR]
  | w :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have i := hR_pv x l h.2
    simp only [hR, List.foldr_cons, List.map_cons, pv_cons] at i ⊢
    rw [i, eq_div_of_mul_eq (by norm_num) ((mul_comm _ _).trans (ivOK_spec h.1).symm)]
    push_cast; ring

private theorem corr {z : ℝ} (hz : 0 < z) : stirCorrK 13 z = pv bL (128 / z ^ 2) * (1 / z) := by
  have b : ∀ j, j < 27 → j ≠ 1 → (bernoulli j : ℝ) = ((FloatLib.Numerics.bernoulliTable 27).getD j 0 : ℚ) := fun j hj h1 => by
    rw [FloatLib.Numerics.getD_bernoulliTable hj, bernoulli_eq_bernoulli'_of_ne_one h1]
  have g : ∀ (f : ℕ → ℚ) (x : ℝ) (n : ℕ), pv ((List.range n).map f) x = ∑ i ∈ Finset.range n, (f i : ℝ) * x ^ i := fun f x n => by
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, pv_cons, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Function.comp, Nat.succ_eq_add_one]; ring
      · simp
  unfold stirCorrK bL
  rw [g, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  unfold stirA
  rw [b (2 * i + 2) (by omega) (by omega)]
  push_cast
  rw [div_pow]
  field_simp
  ring

private theorem rest {z : ℝ} (hz : 8 ≤ z) : |stirEK 13 z| ≤ 1 / 2 ^ 62 := by
  refine (abs_stirEK_le (K := 13) (by norm_num) (by linarith)).trans ?_
  have hD : stirDK 13 ≤ 1 / 2 ^ 62 * (25 * 8 ^ 25) := by
    unfold stirDK
    rw [div_le_iff₀ (by positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 (2 * 13)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num [Nat.factorial]
  have h9 := pow_le_pow_left₀ (by norm_num) hz 25
  rw [div_le_iff₀ (by have : 0 < z := by linarith
                      positivity)]
  refine hD.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  norm_num at h9 ⊢; linarith only [h9]

/-- The polynomial, exactly. -/
private theorem near {z s : ℝ} (hz : 8 ≤ z) (hs : 1 + s = 128 / z ^ 2) :
    |s| ≤ 1 ∧ |hR s (fun w => val (d64 w.toNat)) sdW * (1 / z) - lnG z| ≤ 9 / 2 ^ 62 ∧ |lnG z| ≤ 1 / 87 ∧ |hR s (fun w => val (d64 w.toNat)) sdW| ≤ 1 / 10 := by
  have z0 : 0 < z := by linarith
  have q0 : 0 < 128 / z ^ 2 := by positivity
  have q1 : 128 / z ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; have := pow_le_pow_left₀ (by norm_num) hz 2; linarith
  have s1 : |s| ≤ ((1 : ℚ) : ℝ) := by push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨c0, c1, c2⟩ := chk
  have c1' := (Rat.cast_le (K := ℝ)).2 c1
  have c2' := (Rat.cast_le (K := ℝ)).2 c2
  have h1 := abs_pv_le s1 (padd (pshift bL 1) (psmul (-1) wL))
  have h2 := abs_pv_le s1 (pshift bL 1)
  have E := hR_pv s sdW c0
  have l := corr z0
  rw [← hs] at l
  rw [pv_padd, pv_psmul, pv_pshift] at h1
  rw [pv_pshift] at h2
  push_cast at h1 h2 c1' c2'
  change _ = pv wL s at E
  rw [E]
  have G : lnG z = pv bL (1 + s) * (1 / z) + stirEK 13 z := by rw [← l]; unfold stirEK lnG; ring
  have r := rest hz
  have i0 : 0 < 1 / z := by positivity
  have i1 : 1 / z ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hz
  generalize pv bL (1 + s) = A at *
  generalize pv wL s = W at *
  have h1' := h1.trans c1'
  have h2' := h2.trans c2'
  have t1 : |(W - A) * (1 / z)| ≤ 1 / 2 ^ 56 * (1 / 8) := by
    rw [abs_mul, abs_of_pos i0]
    exact mul_le_mul (by rw [show W - A = -(A + -1 * W) by ring, abs_neg]; exact h1') i1 i0.le (by positivity)
  have t2 : |A * (1 / z)| ≤ 1 / 11 * (1 / 8) := by rw [abs_mul, abs_of_pos i0]; exact mul_le_mul h2' i1 i0.le (by positivity)
  refine ⟨by simpa using s1, ?_, ?_, ?_⟩
  · rw [G, show W * (1 / z) - (A * (1 / z) + stirEK 13 z) = (W - A) * (1 / z) - stirEK 13 z by ring]
    refine ((abs_sub _ _).trans (add_le_add t1 r)).trans (by norm_num)
  · rw [G]; exact ((abs_add_le _ _).trans (add_le_add t2 r)).trans (by norm_num)
  · rw [show W = A - (A + -1 * W) by ring]; exact ((abs_sub _ _).trans (add_le_add h2' h1')).trans (by norm_num)

theorem lnG_87 {z : ℝ} (hz : 8 ≤ z) : |lnG z| ≤ 1 / 87 := (near hz (s := 128 / z ^ 2 - 1) (by ring)).2.2.1

/-! ## The rounding -/

private def sdA (b : Bool) : Option SL.AV := hA b (avB (2 ^ 256) (2 ^ 208)) cA sdW

private theorem sdA_ok : ∀ b, (sdA b).any (fun r => r.p == 0 && decide (r.e ≤ 2 ^ 203 / 7)) = true := by decide +kernel

theorem sdl_ok (b : Bool) {i : Binary64} {z : ℝ} (hz : 8 ≤ z) (fi : Fin64 i) (ei : Re 3 (1 / 2 ^ 1074) (val i) (1 / z)) :
    Fin64 (sdl b i) ∧ |val (sdl b i) - lnG z| ≤ 1 / 11 / 2 ^ 53 ∧ |lnG z| ≤ 1 / 87 := by
  have z0 : 0 < z := by linarith
  unfold sdl
  have i0 : 0 < 1 / z := by positivity
  have i1 : 1 / z ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hz
  have ai : |1 / z| = 1 / z := abs_of_pos i0
  have e75 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 200 := by norm_num
  have p75 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  have Ei : |val i - 1 / z| ≤ 3 / 2 ^ 53 * (1 / z) + 1 / 2 ^ 1074 := by have : |_ - _| ≤ _ := ei; rwa [ai] at this
  -- the square
  obtain ⟨f2, e2⟩ := Re.pr fi fi ei ei (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) p75.le p75.le (by rw [ai]; generalize (1 : ℝ) / 2 ^ 1074 = q at *; norm_num at e75; nlinarith)
    (by rw [abs_of_pos (mul_pos i0 i0)]; exact (mul_le_mul i1 i1 i0.le (by norm_num)).trans (by norm_num))
  have e2' : |val (i * i) - 1 / z * (1 / z)| ≤ _ := e2
  obtain ⟨s, hs⟩ : ∃ s, 1 + s = 128 / z ^ 2 := ⟨128 / z ^ 2 - 1, by ring⟩
  obtain ⟨s1, n1, n2, n3⟩ := near hz hs
  have N : 1 / z * (1 / z) = (1 + s) / 128 := by rw [hs]; field_simp
  have N1 : 1 / z * (1 / z) ≤ 1 / 64 := (mul_le_mul i1 i1 i0.le (by norm_num)).trans (by norm_num)
  have N0 : 0 < 1 / z * (1 / z) := mul_pos i0 i0
  rw [abs_of_pos N0, ai] at e2'
  have e2s : |val (i * i) - 1 / z * (1 / z)| ≤ 702 / 100 / 2 ^ 53 * (1 / 64) := by
    refine e2'.trans ?_
    generalize 1 / z * (1 / z) = M at *
    generalize 1 / z = I at *
    generalize (1 : ℝ) / 2 ^ 1074 = q at *
    have : q * I + q * I + q * q ≤ q := by nlinarith
    norm_num at e75 ⊢; linarith
  clear e2' e2
  obtain ⟨m1, g⟩ : |val (i * i)| ≤ 101 / 6400 ∧ |128 * val (i * i) + -1 - s| ≤ 1404 / 100 / 2 ^ 53 := by
    rw [N] at e2s N1 N0
    have t := abs_le.1 e2s
    generalize val (i * i) = v at *
    clear ei Ei n1 n2 n3 hs N e75 p75 e2s
    constructor <;> rw [abs_le] <;> constructor <;> norm_num at t ⊢ <;> linarith only [t.1, t.2, N1, N0]
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x4060000000000000) (q := 128) (by decide +kernel)
  obtain ⟨f9, v9⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  have v8 : val (d64 0x4060000000000000) = 128 := by have h : val (d64 0x4060000000000000) = _ := v8; rw [h]; norm_num
  have v9 : val (d64 0xbff0000000000000) = -1 := by have h : val (d64 0xbff0000000000000) = _ := v9; rw [h]; norm_num
  have p2 : |val (d64 0x4060000000000000) * val (i * i)| ≤ 3 := by
    rw [v8, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    linarith
  obtain ⟨f3, e3⟩ := pFm_any b f8 f2 f9 (p2.trans (by norm_num)) (by rw [v9]; norm_num)
  have e3' : |val (pFm b (d64 0x4060000000000000) (i * i) (d64 0xbff0000000000000)) - s| ≤ 2 ^ 208 / 2 ^ 256 := by
    have a := abs_sub_le (val (pFm b (d64 0x4060000000000000) (i * i) (d64 0xbff0000000000000)))
        (val (d64 0x4060000000000000) * val (i * i) + val (d64 0xbff0000000000000)) s
    have c := abs_add_le (val (d64 0x4060000000000000) * val (i * i)) (val (d64 0xbff0000000000000))
    rw [← v8, ← v9] at g
    have h1 : |val (d64 0x4060000000000000) * val (i * i) + val (d64 0xbff0000000000000)| ≤ 101 / 100 := by
      have := abs_add_le (val (d64 0x4060000000000000) * val (i * i) + val (d64 0xbff0000000000000) - s) s
      rw [sub_add_cancel] at this
      norm_num at g this ⊢; linarith
    have h2 : |val (d64 0x4060000000000000) * val (i * i)| ≤ 202 / 100 := by
      rw [v8, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
      linarith
    generalize |val (d64 0x4060000000000000) * val (i * i) + val (d64 0xbff0000000000000)| = Q1 at *
    generalize |val (d64 0x4060000000000000) * val (i * i)| = Q2 at *
    have : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 200 := by norm_num
    generalize (1 : ℝ) / 2 ^ 1073 = q at *
    norm_num at a g e3 this ⊢; linarith
  -- the polynomial
  obtain ⟨r, h2, h3⟩ := (Option.any_eq_true _ _).1 (sdA_ok b)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
  obtain ⟨rp, re⟩ := h3
  have g1 : (avB (2 ^ 256) (2 ^ 208)).Good 1 (pFm b (d64 0x4060000000000000) (i * i) (d64 0xbff0000000000000)) s := avB_good f3 (s1.trans (by norm_num))
      (e3'.trans (by norm_num))
  have g2 := hA_good (b := b) (f := fun w : BitVec 64 => d64 w.toNat) (r := fun w => val (d64 w.toNat)) g1 cA_good sdW h2
  have e' := g2.2.e
  rw [rp, pow_zero, mul_one, SL.S_eq] at e'
  have re' : (r.e : ℝ) ≤ 2 ^ 203 / 7 := (Nat.cast_le.2 re).trans (Nat.cast_div_le.trans (by norm_num))
  have fe := g2.1
  generalize hF b _ _ sdW = H at *
  generalize hR s _ sdW = R at *
  have eH : |val H - R| ≤ 1 / 7 / 2 ^ 53 := by norm_num at e' re' ⊢; linarith
  have aH : |val H| ≤ 11 / 100 := by
    have := abs_add_le (val H - R) R; rw [sub_add_cancel] at this; norm_num at eH ⊢; linarith
  have aI : |val i| ≤ 126 / 1000 := by
    have := abs_add_le (val i - 1 / z) (1 / z); rw [sub_add_cancel, ai] at this
    clear n1 e2s N N1 N0
    generalize (1 : ℝ) / 2 ^ 1074 = q at *
    norm_num at e75 Ei this i1 ⊢; linarith
  have pp : |val H * val i| ≤ 11 / 100 * (126 / 1000) := by rw [abs_mul]; exact mul_le_mul aH aI (abs_nonneg _) (by norm_num)
  obtain ⟨f4, v4, -⟩ := op_mul fe fi (pp.trans (by norm_num))
  have r4 := u_eta (val H * val i)
  rw [← v4] at r4
  refine ⟨f4, ?_, n2⟩
  have k1 : |(val H - R) * val i| ≤ 1 / 7 / 2 ^ 53 * (126 / 1000) := by rw [abs_mul]; exact mul_le_mul eH aI (abs_nonneg _) (by positivity)
  have k2 : |R * (val i - 1 / z)| ≤ 1 / 10 * (3 / 2 ^ 53 * (1 / 8) + 1 / 2 ^ 200) := by
    rw [abs_mul]
    refine mul_le_mul n3 (Ei.trans ?_) (abs_nonneg _) (by norm_num)
    exact add_le_add (mul_le_mul_of_nonneg_left i1 (by positivity)) e75
  rw [show val (H * i) - lnG (z) = (val (H * i) - val H * val i) + ((val H - R) * val i + R * (val i - 1 / z)) + (R * (1 / z) - lnG (z)) by ring]
  have t1 := abs_add_three (val (H * i) - val H * val i) ((val H - R) * val i + R * (val i - 1 / z)) (R * (1 / z) - lnG (z))
  have t2 := abs_add_le ((val H - R) * val i) (R * (val i - 1 / z))
  refine t1.trans ?_
  generalize (1 : ℝ) / 2 ^ 1074 = q at *
  generalize |R * (1 / z) - lnG (z)| = Y1 at *
  generalize |R * (val i - 1 / z)| = Y2 at *
  norm_num at t2 k1 k2 r4 pp n1 e75 ⊢; linarith

end Mathri.Special.BetaincReg.F64
