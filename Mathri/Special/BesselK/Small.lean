/-
The modified Bessel functions `K_n`, `n ≤ 2`, near zero by polynomials with rational coefficients in `s = x²`: with
`l = log x - gK`,

    x^n·K_n(x) = s^[n > 0]·l·pv (sA n) s + pv (sC n) s

within `2^-49·(|l| + 1)` for `0 < x ≤ 1/2` (`small_ok`).
-/
module

public import Mathri.Special.BesselK.Ser
public import Mathri.Special.BesselK.Anchor
public import Mathri.Real.ListPoly

@[expose] public section

namespace Mathri.Special.BesselK

open Finset Mathri.Real Mathri.Special.BesselI

/-- `1/(k!·(k + n)!)`. -/
def icQ (n k : ℕ) : ℚ := 1 / (k.factorial * (k + n).factorial)

/-- `H_k`. -/
def hQ : ℕ → ℚ
  | 0 => 0
  | k + 1 => hQ k + 1 / (k + 1)

theorem hQ_cast (k : ℕ) : (hQ k : ℝ) = hsum k := by
  induction k with
  | zero => simp [hQ, hsum]
  | succ k ih => rw [hQ, hsum, ← ih]; push_cast; rfl

/-- The coefficients in `s = 4·(s/4)`. -/
def ser (f : ℕ → ℚ) : List ℚ := (List.range 8).map fun k => f k / 4 ^ k

theorem pv_ser {f : ℕ → ℚ} {a : ℕ → ℝ} (h : ∀ k, (f k : ℝ) = a k) (s : ℝ) :
    pv (ser f) s = ∑ k ∈ range 8, a k * (s / 4) ^ k := by
  rw [ser, pv_map_range]
  exact sum_congr rfl fun k _ => by push_cast; rw [h, div_pow]; ring

def e0 : List ℚ := ser (icQ 0)
def e1 : List ℚ := ser (icQ 1)
def tQ : List ℚ := ser fun k => hQ k * icQ 0 k
def dQ : List ℚ := ser fun k => hQ (k + 1) * icQ 1 k

private theorem tail_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : ic 0 8 * (s / 4) ^ 8 ≤ 1 / 2 ^ 60 := by
  have a : (s / 4) ^ 8 ≤ (1 / 16) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith only [h1]) 8
  have b := mul_le_mul_of_nonneg_left a (ic_pos 0 8).le
  refine b.trans ?_
  norm_num [ic, Nat.factorial]

theorem e0_ok {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |E (ic 0) (s / 4) - pv e0 s| ≤ 1 / 2 ^ 56 := by
  rw [e0, pv_ser (a := ic 0) fun k => by rw [icQ, ic]; push_cast; rfl]
  refine (E_ic_tail (N := 8) (by positivity) (by norm_num; linarith only [h1]) 0).trans ?_
  have := tail_le h0 h1
  norm_num at this ⊢; linarith only [this]

theorem e1_ok {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |E (ic 1) (s / 4) - pv e1 s| ≤ 1 / 2 ^ 56 := by
  rw [e1, pv_ser (a := ic 1) fun k => by rw [icQ, ic]; push_cast; rfl]
  refine (E_ic_tail (N := 8) (by positivity) (by norm_num; linarith only [h1]) 1).trans ?_
  have := tail_le h0 h1
  have h2 : ic 1 8 ≤ ic 0 8 := by norm_num [ic, Nat.factorial]
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (s / 4) ^ 8)
  norm_num at this h3 ⊢; linarith only [this, h3]

theorem tQ_ok {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |E tc (s / 4) - pv tQ s| ≤ 1 / 2 ^ 56 := by
  rw [tQ, pv_ser (a := tc) fun k => by rw [icQ, tc]; push_cast; rw [hQ_cast, add_zero]; ring]
  refine (E_tc_tail (N := 8) (by positivity) (by norm_num) (by norm_num; linarith only [h1])).trans ?_
  have := tail_le h0 h1
  norm_num at this ⊢; linarith only [this]

theorem dQ_ok {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |E (der tc) (s / 4) - pv dQ s| ≤ 1 / 2 ^ 56 := by
  rw [dQ, pv_ser (a := der tc) fun k => by rw [icQ, der_tc]; push_cast; rw [hQ_cast]; ring]
  refine (E_der_tail (N := 8) (by positivity) (by norm_num; linarith only [h1])).trans ?_
  have := tail_le h0 h1
  norm_num at this ⊢; linarith only [this]

/-- `s·p`. -/
def shs (p : List ℚ) : List ℚ := 0 :: p

theorem pv_shs (p : List ℚ) (t : ℝ) : pv (shs p) t = t * pv p t := by rw [shs, pv_cons, Rat.cast_zero, zero_add]

/-- The factor of `l`, for `n > 0` less a factor `s`. -/
def sA' : ℕ → List ℚ
  | 0 => psmul (-1) e0
  | 1 => psmul (1 / 2) e1
  | _ => padd e1 (psmul (-1) e0)

/-- The rest. -/
def sC : ℕ → List ℚ
  | 0 => tQ
  | 1 => padd e0 (psmul (-1 / 2) (shs dQ))
  | _ => padd (psmul 2 e0) (padd (psmul (-1) (shs dQ)) (shs tQ))

private theorem mul_small {a d e : ℝ} (h : |d| ≤ e) : |a * d| ≤ |a| * e := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem small_ok {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1 / 2) {n : ℕ} (hn : n ≤ 2) :
    |x ^ n * kR n x - ((if n = 0 then 1 else x ^ 2) * ((Real.log x - gK) * pv (sA' n) (x ^ 2)) + pv (sC n) (x ^ 2))| ≤
      1 / 2 ^ 50 * (|Real.log x - gK| + 1) := by
  have s0 : 0 ≤ x ^ 2 := by positivity
  have s1 : x ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hx.le h1 2; norm_num at this ⊢; exact this
  have a0 := e0_ok s0 s1
  have a1 := e1_ok s0 s1
  have a2 := tQ_ok s0 s1
  have a3 := dQ_ok s0 s1
  have k0 := kR_zero_eq hx
  have k1 := kR_one_eq hx
  have l0 := abs_nonneg (Real.log x - gK)
  set l := Real.log x - gK
  rw [show gK - Real.log x = -l by simp [l]] at k0
  set s := x ^ 2
  have sm : ∀ {d e : ℝ}, |d| ≤ e → |s * d| ≤ e := fun {d e} h => by
    rw [abs_mul, abs_of_nonneg s0]
    exact (mul_le_of_le_one_left (abs_nonneg _) (s1.trans (by norm_num))).trans h
  have b0 := mul_small (a := l) a0
  have b1 := mul_small (a := l) a1
  have T0 : |kR 0 x - (l * (-1 * pv e0 s) + pv tQ s)| ≤ |l| * (1 / 2 ^ 56) + 1 / 2 ^ 56 := by
    rw [k0, show -l * E (ic 0) (s / 4) + E tc (s / 4) - (l * (-1 * pv e0 s) + pv tQ s) =
      (E tc (s / 4) - pv tQ s) - l * (E (ic 0) (s / 4) - pv e0 s) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [b0, a2]
  have T1 : |x * kR 1 x - (s * (l * (1 / 2 * pv e1 s)) + (pv e0 s + -1 / 2 * (s * pv dQ s)))| ≤
      |l| * (1 / 2 ^ 56) + 2 * (1 / 2 ^ 56) := by
    rw [k1, show E (ic 0) (s / 4) + 2 * (s / 4) * (l * E (ic 1) (s / 4) - E (der tc) (s / 4)) -
        (s * (l * (1 / 2 * pv e1 s)) + (pv e0 s + -1 / 2 * (s * pv dQ s))) =
      (E (ic 0) (s / 4) - pv e0 s) + 1 / 2 * (s * (l * (E (ic 1) (s / 4) - pv e1 s))) -
        1 / 2 * (s * (E (der tc) (s / 4) - pv dQ s)) by ring]
    have c1 := sm b1
    have c2 := sm a3
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul (1 / 2), abs_mul (1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num at a0 c1 c2 ⊢
    linarith only [a0, c1, c2, l0]
  interval_cases n
  · simp only [sA', sC, pv_psmul, ite_true]
    push_cast
    rw [pow_zero, one_mul, one_mul]
    refine T0.trans ?_
    norm_num; linarith only [l0]
  · simp only [sA', sC, pv_psmul, pv_padd, pv_shs, one_ne_zero, ite_false]
    push_cast
    rw [pow_one]
    refine T1.trans ?_
    norm_num; linarith only [l0]
  · simp only [sA', sC, pv_psmul, pv_padd, pv_shs, two_ne_zero, ite_false]
    push_cast
    have e : x ^ 2 * kR 2 x = s * kR 0 x + 2 * (x * kR 1 x) := by
      rw [kR_two hx]; field_simp; ring
    have c := sm T0
    rw [e, show s * kR 0 x + 2 * (x * kR 1 x) - (s * (l * (pv e1 s + -1 * pv e0 s)) +
        (2 * pv e0 s + (-1 * (s * pv dQ s) + s * pv tQ s))) =
      s * (kR 0 x - (l * (-1 * pv e0 s) + pv tQ s)) +
        2 * (x * kR 1 x - (s * (l * (1 / 2 * pv e1 s)) + (pv e0 s + -1 / 2 * (s * pv dQ s)))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul 2, abs_two]
    norm_num at c T1 ⊢; linarith only [l0, c, T1]

/-! ## Sizes -/

theorem size_ok {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1 / 2) (hg0 : 11 / 100 ≤ gK) (hg1 : gK ≤ 12 / 100) :
    4 / 5 ≤ |Real.log x - gK| ∧ x * |Real.log x - gK| ≤ 1 ∧ |Real.log x - gK| = |Real.log x| + gK ∧
      |Real.log x - gK| ≤ kR 0 x ∧ 1 / 2 ≤ x * kR 1 x ∧ x * kR 1 x ≤ 1 ∧ 1 ≤ x ^ 2 * kR 2 x ∧ x ^ 2 * kR 2 x ≤ 5 / 2 := by
  have l1 : Real.log x ≤ -(69 / 100) := by
    have a := Real.log_le_log hx h1
    have b := Real.log_two_gt_d9
    rw [one_div, Real.log_inv] at a
    norm_num at b; linarith only [a, b]
  have l2 : 1 - 1 / x ≤ Real.log x := by
    have := Real.one_sub_inv_le_log_of_pos hx; rwa [one_div]
  have e1 : |Real.log x| = -Real.log x := abs_of_neg (by linarith only [l1])
  have e2 : |Real.log x - gK| = -Real.log x + gK := by rw [abs_of_neg (by linarith only [l1, hg0])]; ring
  obtain ⟨m1, m2⟩ := mul_kR_one_bounds hx
  have x1 : 1 / 2 ≤ x * kR 1 x := by
    refine le_trans ?_ m1
    have := Real.add_one_le_exp (-x); linarith only [this, h1]
  have x2 : x * kR 1 x ≤ 1 := by
    refine m2.trans ?_
    have := Real.add_one_le_exp x
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos x)]; linarith only [this]
  have hl : x * |Real.log x - gK| ≤ 1 := by
    rw [e2]
    have := mul_le_mul_of_nonneg_left l2 hx.le
    have e : x * (1 - 1 / x) = x - 1 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left hg1 hx.le
    rw [e] at this; linarith only [this, h3, hx]
  have k0 : |Real.log x - gK| ≤ kR 0 x := by
    rw [kR_zero_eq hx, e2, show gK - Real.log x = -Real.log x + gK by ring]
    have a := E0_pos x
    have b : 0 ≤ E tc (x ^ 2 / 4) := tsum_nonneg fun k => mul_nonneg (tc_le k).1 (by positivity)
    have := mul_le_mul_of_nonneg_left a (by linarith only [l1, hg0] : 0 ≤ -Real.log x + gK)
    linarith only [this, b]
  have e3 : x ^ 2 * kR 2 x = x * (x * kR 0 x) + 2 * (x * kR 1 x) := by rw [kR_two hx]; field_simp
  have k3 : 0 ≤ x * kR 0 x := mul_nonneg hx.le (kR_zero_nonneg x)
  have k01 : kR 0 x ≤ kR 1 x := by
    rw [kR_eq_lap, kR_eq_lap, lapK_one hx]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (lapK_nonneg hx 1)) (Real.exp_pos _).le
  have k4 : x * (x * kR 0 x) ≤ 1 / 2 * 1 := mul_le_mul h1 ((mul_le_mul_of_nonneg_left k01 hx.le).trans x2) k3 (by norm_num)
  refine ⟨by rw [e2]; linarith only [l1, hg0], hl, by rw [e1, e2], k0, x1, x2, ?_, ?_⟩
  · rw [e3]; linarith only [mul_nonneg hx.le k3, x1]
  · rw [e3]; linarith only [k4, x2]

end Mathri.Special.BesselK
