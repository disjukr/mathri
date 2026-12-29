/-
The auxiliary functions of the binary64 Fresnel integrals from `47/8` on: `PF x = (1/4 + P(x⁻⁴))/x` and
`PG x = Q(x⁻⁴)/x³` give `S` and `C` within `2^-59` (`aux_near`). They are close to 16 terms of the asymptotic series,
whose rest is small from the anchor `47/8` on (`Mathri.Special.Fresnel.asy_near`), where `S` and `C` are computed.
-/
module

public import Mathri.Special.Fresnel.F64.Kit
public import Mathri.Special.Fresnel.Asy
import Mathri.Special.Fresnel.F64.Cert.Anchor

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.Erf Mathri.Special.F64 Mathri.Real Mathri.Special.Fresnel Finset

noncomputable def PF (x : ℝ) : ℝ := 1 / x * (1 / 4 + evw fFW ((1 / x) ^ 4))
noncomputable def PG (x : ℝ) : ℝ := (1 / x) ^ 3 * evw fGW ((1 / x) ^ 4)

/-- `1/π`. -/
def iP : ℚ := 1 / piLo270

private theorem iP_near : 0 < (iP : ℝ) ∧ (iP : ℝ) ≤ 1 / 3 ∧ |1 / Real.pi - iP| ≤ 1 / 2 ^ 200 := by
  have p0 : (3 : ℝ) < piLo270 := by exact_mod_cast (by decide +kernel : (3 : ℚ) < piLo270)
  have h2 : ((1 / piLo270 - 1 / piHi270 : ℚ) : ℝ) ≤ ((1 / 2 ^ 200 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
  have e : (iP : ℝ) = 1 / piLo270 := by unfold iP; push_cast; rfl
  have a := piLo270_lt
  have b := lt_piHi270
  push_cast at h2
  have p1 : (0 : ℝ) < piLo270 := by linarith only [p0]
  have q1 : 1 / Real.pi ≤ 1 / (piLo270 : ℝ) := one_div_le_one_div_of_le p1 a.le
  have q2 : 1 / (piHi270 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos b.le
  refine ⟨by rw [e]; positivity, by rw [e]; exact one_div_le_one_div_of_le (by norm_num) p0.le, ?_⟩
  rw [e, abs_sub_comm, abs_of_nonneg (by linarith only [q1])]
  linarith only [q2, h2]

/-- The coefficients of the asymptotic series in `x⁻⁴`, the first of `F` less `1/4`. -/
def qF (n : ℕ) : ℚ := (-1) ^ n * oddF n * iP ^ (2 * n + 1) - if n = 0 then 1 / 4 else 0
def qG (n : ℕ) : ℚ := (-1) ^ n * ((4 * n + 1) * oddF n) * iP ^ (2 * n + 2)

private theorem pol_F : polyPos 100 qF 16 fFW 60 (2 ^ 59 / 1191) (3 * 2 ^ 42) = true := by decide +kernel
private theorem pol_G : polyPos 100 qG 16 fGW 60 (2 ^ 59 / 1191) (3 * 2 ^ 42) = true := by decide +kernel

/-! ## The series with rational coefficients -/

/-- The coefficients of `x·f` and `x³·g`. -/
def rF (n : ℕ) : ℚ := (-1) ^ n * oddF n * iP ^ (2 * n + 1)

private theorem pow_near (k : ℕ) : |(1 / Real.pi) ^ (k + 1) - (iP : ℝ) ^ (k + 1)| ≤ (k + 1) / 2 ^ 200 := by
  obtain ⟨p0, p1, p2⟩ := iP_near
  have q1 : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith only [Real.pi_gt_three]
  have q0 : 0 < 1 / Real.pi := one_div_pos.2 Real.pi_pos
  refine (abs_pow_sub_pow_le _ _ (k + 1)).trans ?_
  have m : max |1 / Real.pi| |(iP : ℝ)| ^ (k + 1 - 1) ≤ 1 := by
    refine pow_le_one₀ (le_trans (abs_nonneg _) (le_max_left _ _)) (max_le ?_ ?_)
    · rw [abs_of_pos q0]; exact q1
    · rw [abs_of_pos p0]; linarith only [p1]
  calc _ ≤ 1 / 2 ^ 200 * ((k + 1 : ℕ) : ℝ) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right p2 (Nat.cast_nonneg _)) m
        (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by positivity)
    _ = _ := by push_cast; ring

private theorem sum_near {c : ℕ → ℝ} {k : ℕ → ℕ} {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000) {L : ℝ}
    (hL : ∑ n ∈ range 16, |c n| * ((k n + 1 : ℕ) : ℝ) * (1 / 1000 : ℝ) ^ n ≤ L) :
    |∑ n ∈ range 16, c n * (1 / Real.pi) ^ (k n + 1) * v ^ n - ∑ n ∈ range 16, c n * (iP : ℝ) ^ (k n + 1) * v ^ n| ≤ L / 2 ^ 200 := by
  rw [← sum_sub_distrib]
  have key : ∑ n ∈ range 16, |c n * (1 / Real.pi) ^ (k n + 1) * v ^ n - c n * (iP : ℝ) ^ (k n + 1) * v ^ n| ≤
      ∑ n ∈ range 16, |c n| * ((k n + 1 : ℕ) : ℝ) * (1 / 1000 : ℝ) ^ n / 2 ^ 200 := sum_le_sum fun n _ => ?_
  · refine (abs_sum_le_sum_abs _ _).trans (key.trans ?_)
    rw [← sum_div]; exact div_le_div_of_nonneg_right hL (by positivity)
  · rw [show c n * (1 / Real.pi) ^ (k n + 1) * v ^ n - c n * (iP : ℝ) ^ (k n + 1) * v ^ n =
      c n * ((1 / Real.pi) ^ (k n + 1) - (iP : ℝ) ^ (k n + 1)) * v ^ n by ring, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
    have a := mul_le_mul (mul_le_mul_of_nonneg_left (pow_near (k n)) (abs_nonneg (c n))) (pow_le_pow_left₀ h0 h1 n) (pow_nonneg h0 n)
      (by positivity)
    refine a.trans (le_of_eq ?_); push_cast; ring

private theorem inv4 {x : ℝ} (hx : 47 / 8 ≤ x) : 0 < 1 / x ∧ 1 / x ≤ 8 / 47 ∧ (1 / x) ^ 4 ≤ (8 / 47) ^ 4 := by
  have x0 : 0 < x := by linarith only [hx]
  have h : 1 / x ≤ 8 / 47 := by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx]
  have p : 0 < 1 / x := one_div_pos.2 x0
  exact ⟨p, h, pow_le_pow_left₀ p.le h 4⟩

/-- 16 terms of the asymptotic series by their rational coefficients. -/
theorem asy_rat {x : ℝ} (hx : 47 / 8 ≤ x) :
    |asyF 16 x - 1 / x * ∑ n ∈ range 16, (rF n : ℝ) * ((1 / x) ^ 4) ^ n| ≤ 1 / 2 ^ 160 ∧
      |asyG 16 x - (1 / x) ^ 3 * ∑ n ∈ range 16, (qG n : ℝ) * ((1 / x) ^ 4) ^ n| ≤ 1 / 2 ^ 160 := by
  obtain ⟨p, h, w⟩ := inv4 hx
  have x0 : x ≠ 0 := by linarith only [hx]
  have hπ := Real.pi_pos.ne'
  have v0 : 0 ≤ (1 / x) ^ 4 := by positivity
  have w' : (1 / x) ^ 4 ≤ 1 / 1000 := w.trans (by norm_num)
  have eF : asyF 16 x = 1 / x * ∑ n ∈ range 16, ((-1) ^ n * (oddF n : ℝ)) * (1 / Real.pi) ^ (2 * n + 1) * ((1 / x) ^ 4) ^ n := by
    unfold asyF; rw [mul_sum]; refine sum_congr rfl fun n _ => ?_
    rw [← pow_mul, pow_succ x, one_div_pow, one_div_pow]; field_simp
  have eG : asyG 16 x = (1 / x) ^ 3 * ∑ n ∈ range 16, ((-1) ^ n * ((4 * n + 1) * (oddF n : ℝ))) * (1 / Real.pi) ^ (2 * n + 1 + 1) * ((1 / x) ^ 4) ^ n := by
    unfold asyG; rw [mul_sum]; refine sum_congr rfl fun n _ => ?_
    rw [← pow_mul, one_div_pow, one_div_pow, one_div_pow]; field_simp; ring
  have lF : ∑ n ∈ range 16, |(-1) ^ n * (oddF n : ℝ)| * ((2 * n + 1 : ℕ) : ℝ) * (1 / 1000 : ℝ) ^ n ≤ 2 ^ 38 := by
    have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : ∑ n ∈ range 16, |(-1) ^ n * (oddF n : ℚ)| * ((2 * n + 1 : ℕ) : ℚ) * (1 / 1000) ^ n ≤ 2 ^ 38)
    push_cast at this ⊢; exact this
  have lG : ∑ n ∈ range 16, |(-1) ^ n * ((4 * n + 1) * (oddF n : ℝ))| * ((2 * n + 1 + 1 : ℕ) : ℝ) * (1 / 1000 : ℝ) ^ n ≤ 2 ^ 38 := by
    have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel :
      ∑ n ∈ range 16, |(-1) ^ n * ((4 * n + 1) * (oddF n : ℚ))| * ((2 * n + 1 + 1 : ℕ) : ℚ) * (1 / 1000) ^ n ≤ 2 ^ 38)
    push_cast at this ⊢; exact this
  have a := sum_near (k := fun n => 2 * n) v0 w' lF
  have b := sum_near (k := fun n => 2 * n + 1) v0 w' lG
  have rF' : ∑ n ∈ range 16, (rF n : ℝ) * ((1 / x) ^ 4) ^ n = ∑ n ∈ range 16, ((-1) ^ n * (oddF n : ℝ)) * (iP : ℝ) ^ (2 * n + 1) * ((1 / x) ^ 4) ^ n :=
    sum_congr rfl fun n _ => by unfold rF; push_cast; ring
  have qG' : ∑ n ∈ range 16, (qG n : ℝ) * ((1 / x) ^ 4) ^ n =
      ∑ n ∈ range 16, ((-1) ^ n * ((4 * n + 1) * (oddF n : ℝ))) * (iP : ℝ) ^ (2 * n + 1 + 1) * ((1 / x) ^ 4) ^ n :=
    sum_congr rfl fun n _ => by unfold qG; push_cast; ring
  constructor
  · rw [eF, rF', ← mul_sub, abs_mul, abs_of_pos p]
    exact (mul_le_mul h a (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [eG, qG', ← mul_sub, abs_mul, abs_of_pos (pow_pos p 3)]
    exact (mul_le_mul (pow_le_pow_left₀ p.le h 3) b (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-! ## The anchor -/

/-- The series at `47/8`. -/
def aF : ℚ := 8 / 47 * ∑ n ∈ range 16, rF n * ((8 / 47) ^ 4) ^ n
def aG : ℚ := (8 / 47) ^ 3 * ∑ n ∈ range 16, qG n * ((8 / 47) ^ 4) ^ n

open Cert in
private theorem anc_ok : |ySa + aF * yca + aG * ysa - 1 / 2| ≤ 1 / 2 ^ 70 ∧ |yCa + aG * yca - aF * ysa - 1 / 2| ≤ 1 / 2 ^ 70 ∧
    |aF| ≤ 1 ∧ |aG| ≤ 1 := by decide +kernel

private theorem anchor : Near (asyF 16) (asyG 16) (1 / 2 ^ 69) (47 / 8) := by
  obtain ⟨h1, h2, h3, h4⟩ := frOK_spec Cert.anchor_ok
  obtain ⟨a1, a2⟩ := asy_rat (x := 47 / 8) le_rfl
  obtain ⟨k1, k2, k3, k4⟩ := anc_ok
  rw [show (1 : ℝ) / (47 / 8) = 8 / 47 by norm_num] at a1 a2
  have eF : 8 / 47 * ∑ n ∈ range 16, (rF n : ℝ) * ((8 / 47 : ℝ) ^ 4) ^ n = (aF : ℝ) := by unfold aF; push_cast; rfl
  have eG : (8 / 47 : ℝ) ^ 3 * ∑ n ∈ range 16, (qG n : ℝ) * ((8 / 47 : ℝ) ^ 4) ^ n = (aG : ℝ) := by unfold aG; push_cast; rfl
  rw [eF] at a1; rw [eG] at a2
  have x0 : ((47 : ℕ) : ℝ) / 2 ^ 3 = 47 / 8 := by norm_num
  rw [x0] at h1 h2 h3 h4
  replace k1 := (Rat.cast_le (K := ℝ)).2 k1
  replace k2 := (Rat.cast_le (K := ℝ)).2 k2
  replace k3 := (Rat.cast_le (K := ℝ)).2 k3
  replace k4 := (Rat.cast_le (K := ℝ)).2 k4
  push_cast at h1 h2 h3 h4 k1 k2 k3 k4
  have s1 := Real.abs_sin_le_one (Real.pi / 2 * (47 / 8) ^ 2)
  have c1 := Real.abs_cos_le_one (Real.pi / 2 * (47 / 8) ^ 2)
  -- a product against its approximation
  have pr : ∀ {A a t y : ℝ}, |A - a| ≤ 1 / 2 ^ 160 → |a| ≤ 1 → |t| ≤ 1 → |t - y| ≤ 1 / 2 ^ 118 → |A * t - a * y| ≤ 1 / 2 ^ 117 := fun {A a t y} e1 e2 e3 e4 => by
    rw [show A * t - a * y = (A - a) * t + a * (t - y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul e1 e3 (abs_nonneg _) (by norm_num)) (mul_le_mul e2 e4 (abs_nonneg _) (by norm_num))).trans (by norm_num)
  have b1 := pr a1 k3 c1 h4
  have b2 := pr a2 k4 s1 h3
  have b3 := pr a2 k4 c1 h4
  have b4 := pr a1 k3 s1 h3
  constructor
  · unfold US
    generalize fresnelS (47 / 8) = V at *
    generalize asyF 16 (47 / 8) * Real.cos (Real.pi / 2 * (47 / 8) ^ 2) = X at *
    generalize asyG 16 (47 / 8) * Real.sin (Real.pi / 2 * (47 / 8) ^ 2) = Y at *
    rw [abs_le] at *
    norm_num at h1 b1 b2 k1 ⊢
    constructor <;> linarith only [h1.1, h1.2, b1.1, b1.2, b2.1, b2.2, k1.1, k1.2]
  · unfold UC
    generalize fresnelC (47 / 8) = V at *
    generalize asyG 16 (47 / 8) * Real.cos (Real.pi / 2 * (47 / 8) ^ 2) = X at *
    generalize asyF 16 (47 / 8) * Real.sin (Real.pi / 2 * (47 / 8) ^ 2) = Y at *
    rw [abs_le] at *
    norm_num at h2 b3 b4 k2 ⊢
    constructor <;> linarith only [h2.1, h2.2, b3.1, b3.2, b4.1, b4.2, k2.1, k2.2]

private theorem tail_q : (oddF 16 : ℝ) / Real.pi ^ (2 * 16) / (47 / 8) ^ (4 * 16 - 1) ≤ 1 / 2 ^ 65 := by
  have h : (oddF 16 : ℝ) / Real.pi ^ 32 ≤ (oddF 16 : ℝ) / 3 ^ 32 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 32)
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : (oddF 16 : ℚ) / 3 ^ 32 / (47 / 8) ^ 63 ≤ 1 / 2 ^ 65)
  push_cast at this; exact this

/-- **`S` and `C` by `PF` and `PG`.** -/
theorem aux_near {x : ℝ} (hx : 47 / 8 ≤ x) : Near PF PG (11 / 10 / 2 ^ 59) x := by
  have h := asy_near (N := 16) (by norm_num) (by norm_num) hx anchor
  obtain ⟨p, q, w⟩ := inv4 hx
  obtain ⟨a1, a2⟩ := asy_rat hx
  have v0 : 0 ≤ (1 / x) ^ 4 := by positivity
  have w' : (1 / x) ^ 4 ≤ 2 * ((2 ^ 59 / 1191 : ℤ) : ℝ) / 2 ^ 60 := by
    rw [show (2 : ℤ) ^ 59 / 1191 = 484014065745947 by norm_num]
    exact w.trans (by norm_num)
  have b1 := polyPos_spec pol_F v0 w'
  have b2 := polyPos_spec pol_G v0 w'
  have e : ∑ n ∈ range 16, (rF n : ℝ) * ((1 / x) ^ 4) ^ n = 1 / 4 + ∑ n ∈ range 16, (qF n : ℝ) * ((1 / x) ^ 4) ^ n := by
    rw [sum_range_succ' _ 15, sum_range_succ' (fun n => (qF n : ℝ) * ((1 / x) ^ 4) ^ n) 15]
    have e1 : ∀ n : ℕ, qF (n + 1) = rF (n + 1) := fun n => by unfold qF rF; rw [ite_eq_right (Nat.succ_ne_zero n), sub_zero]
    have e0 : ((qF 0 : ℚ) : ℝ) = rF 0 - 1 / 4 := by unfold qF rF; push_cast; simp
    simp only [e1]; rw [e0]; ring
  rw [e] at a1
  have c1 : |PF x - asyF 16 x| ≤ 103 / 100 / 2 ^ 59 := by
    unfold PF
    generalize ∑ n ∈ range 16, (qF n : ℝ) * ((1 / x) ^ 4) ^ n = B at a1 b1
    generalize evw fFW ((1 / x) ^ 4) = W at b1
    rw [show 1 / x * (1 / 4 + W) - asyF 16 x = 1 / x * (W - B) - (asyF 16 x - 1 / x * (1 / 4 + B)) by ring]
    have : |1 / x * (W - B)| ≤ 8 / 47 * (3 / 2 ^ 58) := by
      rw [abs_mul, abs_of_pos p]; exact mul_le_mul q (b1.trans (by push_cast; norm_num)) (abs_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans ((add_le_add this a1).trans (by norm_num))
  have c2 : |PG x - asyG 16 x| ≤ 3 / 100 / 2 ^ 59 := by
    unfold PG
    generalize ∑ n ∈ range 16, (qG n : ℝ) * ((1 / x) ^ 4) ^ n = B at a2 b2
    generalize evw fGW ((1 / x) ^ 4) = W at b2
    rw [show (1 / x) ^ 3 * W - asyG 16 x = (1 / x) ^ 3 * (W - B) - (asyG 16 x - (1 / x) ^ 3 * B) by ring]
    have : |(1 / x) ^ 3 * (W - B)| ≤ (8 / 47) ^ 3 * (3 / 2 ^ 58) := by
      rw [abs_mul, abs_of_pos (pow_pos p 3)]
      exact mul_le_mul (pow_le_pow_left₀ p.le q 3) (b2.trans (by push_cast; norm_num)) (abs_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans ((add_le_add this a2).trans (by norm_num))
  have n := h.change c1 c2
  have T := tail_q
  exact ⟨n.1.trans (by norm_num at T ⊢; linarith only [T]), n.2.trans (by norm_num at T ⊢; linarith only [T])⟩

end Mathri.Special.Fresnel.F64
