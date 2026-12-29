/-
The polynomials of `Mathri.Special.BesselN.F32.OscData` against their functions, by the partial sums of the power series with integer
coefficients (`polOK`):

* `at_near`: `t + t³·b(t²)` is within `t³·2.3e-14` of `arctan t` for `t² ≤ (1 + 2^-21)/3`;
* `co_near`, `si_near`: `cos(π·h)` and `sin(π·h)` for `|h| ≤ 1/2`, within `2.3e-10` and `5.5e-11·|h|`.
-/
module

public import Mathri.Special.BesselN.F32.OscData
public import Mathri.Special.BesselN.F32.RowsCell
import Mathri.Special.BesselN.F32.RowsRnd
import Mathri.Real.Atan
import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.RiemannZeta FloatLib.Floats Finset
open _root_.Real (arctan cos sin pi)
open scoped _root_.Real

set_option exponentiation.threshold 3000
set_option maxRecDepth 100000

theorem pvF_le {cs : List Binary64} {h : ℝ} (hh : |h| ≤ 1) : |pvF cs h| ≤ absF cs := by
  induction cs with
  | nil => simp [pvF, absF]
  | cons c cs ih =>
    change |val c + h * pvF cs h| ≤ |val c| + absF cs
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans ih

/-- The polynomial of the words `W` is within `e/2^60` of `Q/L` for `(b - a)/2^s ≤ w ≤ (b + a)/2^s`. -/
def polOK (W : List ℕ) (Q : List ℤ) (L s : ℕ) (b a : ℤ) (e : ℕ) : Bool :=
  force (W.map (wz 120)) fun P => wordsOK 120 W P && decide (l1 P ≤ 2 ^ 130) &&
    force (add (smul L P) (smul (-(2 ^ 120)) Q)) fun D => force (comp s b a D) fun C => supLe C (e * L * 2 ^ 60 * 2 ^ (s * (D.length - 1)))

theorem polOK_spec {W : List ℕ} {Q : List ℤ} {L s : ℕ} {b a : ℤ} {e : ℕ} (h : polOK W Q L s b a e = true) (hL : 0 < L)
    (hD : 0 < (add (smul L (W.map (wz 120))) (smul (-(2 ^ 120)) Q)).length) :
    ((∀ c ∈ fls W, Fin64 c) ∧ absF (fls W) ≤ 2 ^ 10) ∧ ∀ x : ℝ, |x| ≤ 1 →
      |pvF (fls W) ((b + a * x) / 2 ^ s) - ev Q ((b + a * x) / 2 ^ s) / L| ≤ (e : ℝ) / 2 ^ 60 := by
  simp only [polOK, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨f, w, l⟩ := wordsOK_spec h1
  refine ⟨⟨f, le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 120)⟩, fun x hx => ?_⟩
  · have : ((l1 (W.map (wz 120)) : ℕ) : ℝ) ≤ (2 ^ 130 : ℕ) := by exact_mod_cast h2
    rw [l]; norm_num at this ⊢; exact this
  have b1 := supLe_spec h3 hx
  have b2 := ev_comp s b a x (add (smul L (W.map (wz 120))) (smul (-(2 ^ 120)) Q))
  rw [ev_add, ev_smul, ev_smul, ← w] at b2
  generalize (add (smul L (W.map (wz 120))) (smul (-(2 ^ 120)) Q)).length = m at *
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at b1
  generalize ev (comp _ _ _ _) x = V at *
  generalize pvF (fls W) _ = p at *
  generalize ev Q _ = q at *
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [show s * (m + 1) = s * m + s by ring, pow_add] at b2
  have S0 : (0 : ℝ) < 2 ^ (s * m) := by positivity
  have T0 : (0 : ℝ) < 2 ^ s := by positivity
  push_cast at b1 b2
  generalize (2 : ℝ) ^ (s * m) = S at *
  generalize (2 : ℝ) ^ s = T at *
  have b3 : V = S * (L * (2 ^ 120 * p) + -2 ^ 120 * q) := by
    refine mul_left_cancel₀ T0.ne' ?_; rw [b2]; ring
  rw [b3, show S * (L * (2 ^ 120 * p) + -2 ^ 120 * q) = S * L * 2 ^ 120 * (p - q / L) by field_simp; ring, abs_mul,
    abs_of_pos (by positivity)] at b1
  refine le_of_mul_le_mul_left (b1.trans (le_of_eq ?_)) (by positivity : 0 < S * L * 2 ^ 120)
  norm_num; ring

private theorem ev_app (x : ℝ) (c : ℤ) : ∀ p : List ℤ, ev (p ++ [c]) x = ev p x + c * x ^ p.length
  | [] => by simp [ev]
  | a :: p => by rw [List.cons_append, ev, ev_app x c p, ev, List.length_cons]; ring

/-- A polynomial with the coefficients `f 0, …, f (n - 1)`. -/
theorem ev_range (f : ℕ → ℤ) (x : ℝ) : ∀ n : ℕ, ev ((List.range n).map f) x = ∑ k ∈ range n, f k * x ^ k
  | 0 => by simp [ev]
  | n + 1 => by rw [List.range_succ, List.map_append, List.map_singleton, ev_app, ev_range f x n, sum_range_succ]; simp

/-! ## The series -/

/-- `(arctan √w/√w - 1)/w = Σ (-1)^(k + 1)·w^k/(2k + 3)`, times the common denominator `atDen`. -/
def atDen : ℕ := 6414924694381721303722858446525
def atNum (k : ℕ) : ℤ := (-1) ^ (k + 1) * ((atDen / (2 * k + 3) : ℕ) : ℤ)

/-- `10^20·π`, rounded down. -/
def pi0 : ℕ := 314159265358979323846

def coL : ℕ := 10 ^ 480 * Nat.factorial 24
def coQ (j : ℕ) : ℤ := (-1) ^ j * ((pi0 ^ (2 * j) * 10 ^ (40 * (12 - j)) * (Nat.factorial 24 / Nat.factorial (2 * j)) : ℕ) : ℤ)
def siL : ℕ := 10 ^ 500 * Nat.factorial 25
def siQ (j : ℕ) : ℤ := (-1) ^ j * ((pi0 ^ (2 * j + 1) * 10 ^ (40 * (12 - j)) * (Nat.factorial 25 / Nat.factorial (2 * j + 1)) : ℕ) : ℤ)

private theorem atQ_eq : ∀ k < 35, atNum k * (2 * k + 3) = (-1) ^ (k + 1) * atDen := by decide +kernel
private theorem coQ_eq : ∀ j < 13, coQ j * (10 ^ (40 * j) * (Nat.factorial (2 * j) : ℕ)) = (-1) ^ j * pi0 ^ (2 * j) * coL := by decide +kernel
private theorem siQ_eq : ∀ j < 13, siQ j * (10 ^ (40 * j + 20) * (Nat.factorial (2 * j + 1) : ℕ)) = (-1) ^ j * pi0 ^ (2 * j + 1) * siL := by
  decide +kernel

private theorem at_ok : polOK OscData.atW ((List.range 35).map atNum) atDen 24 2796206 2796206 26000 = true := by decide +kernel
private theorem co_ok : polOK OscData.coW ((List.range 13).map coQ) coL 3 1 1 256000000 = true := by decide +kernel
private theorem si_ok : polOK OscData.siW ((List.range 13).map siQ) siL 3 1 1 62500000 = true := by decide +kernel

private theorem len_pos {W : List ℕ} {f : ℕ → ℤ} {L : ℤ} {n : ℕ} :
    0 < (add (smul L (W.map (wz 120))) (smul (-(2 ^ 120)) ((List.range (n + 1)).map f))).length := by
  rw [List.range_succ_eq_map, List.map_cons, smul, smul, List.map_cons]
  rcases (W.map (wz 120)).map (L * ·) with _ | ⟨c, r⟩ <;> simp [add]

private theorem sum_div {f : ℕ → ℤ} {L : ℕ} {g : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, (f k : ℝ) / L = g k) (w : ℝ) :
    ev ((List.range n).map f) w / L = ∑ k ∈ range n, g k * w ^ k := by
  rw [ev_range, Finset.sum_div]
  exact sum_congr rfl fun k hk => by rw [← h k (mem_range.1 hk)]; ring

theorem at_fin : (∀ c ∈ fls OscData.atW, Fin64 c) ∧ absF (fls OscData.atW) ≤ 2 ^ 10 := (polOK_spec at_ok (by decide) len_pos).1
theorem co_fin : (∀ c ∈ fls OscData.coW, Fin64 c) ∧ absF (fls OscData.coW) ≤ 2 ^ 10 := (polOK_spec co_ok (by decide +kernel) len_pos).1
theorem si_fin : (∀ c ∈ fls OscData.siW, Fin64 c) ∧ absF (fls OscData.siW) ≤ 2 ^ 10 := (polOK_spec si_ok (by decide +kernel) len_pos).1

/-- `h + h³·b(h²)` against `arctan h`. -/
theorem at_near {h : ℝ} (h0 : 0 ≤ h) (h1 : h ^ 2 ≤ (1 + 1 / 2 ^ 21) / 3) :
    |h + h * h ^ 2 * pvF (fls OscData.atW) (h ^ 2) - arctan h| ≤ h * h ^ 2 * (23 / 10 ^ 15) := by
  set w := h ^ 2 with hw
  have w0 : 0 ≤ w := sq_nonneg h
  have w1 : w ≤ 0.33334 := h1.trans (by norm_num)
  have hh : |h| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (by rw [← hw]; linarith only [w1])
  have a := (polOK_spec at_ok (by decide) len_pos).2 (w * 2 ^ 24 / 2796206 - 1)
    (abs_le.2 ⟨by linarith only [show 0 ≤ w * 2 ^ 24 / 2796206 by positivity], by
      rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; norm_num at h1 ⊢; linarith only [h1]⟩)
  rw [show (((2796206 : ℤ) : ℝ) + ((2796206 : ℤ) : ℝ) * (w * 2 ^ 24 / 2796206 - 1)) / 2 ^ 24 = w by push_cast; field_simp; ring,
    sum_div (g := fun k => (-1) ^ (k + 1) / (2 * k + 3)) fun k hk => by
      have e : ((atNum k * (2 * k + 3) : ℤ) : ℝ) = ((-1) ^ (k + 1) * atDen : ℤ) := by exact_mod_cast atQ_eq k hk
      push_cast at e
      rw [div_eq_div_iff (by norm_num [atDen]) (by positivity), e]] at a
  have b := Mathri.Real.atan_series_err hh 36
  rw [sum_range_succ', abs_of_nonneg h0, ← hw] at b
  have e : ∑ k ∈ range 35, (-1 : ℝ) ^ (k + 1) * h ^ (2 * (k + 1) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 1) =
      h * w * ∑ k ∈ range 35, (-1) ^ (k + 1) / (2 * k + 3) * w ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hw, ← pow_mul, show h ^ (2 * (k + 1) + 1) = h * h ^ 2 * h ^ (2 * k) by ring]
    push_cast; rw [show (2 : ℝ) * (k + 1) + 1 = 2 * k + 3 by ring]; ring
  rw [e] at b
  have r : h * w ^ 36 / (1 - w) ≤ h * w * (1 / 10 ^ 16) := by
    rw [div_le_iff₀ (by linarith only [w1]), pow_succ w 35]
    have p : w ^ 35 ≤ 0.33334 ^ 35 := pow_le_pow_left₀ w0 w1 35
    have p2 : w ^ 35 ≤ 1 / 10 ^ 16 * (1 - w) := p.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left
      (by linarith only [w1] : (0.6 : ℝ) ≤ 1 - w) (by norm_num)))
    calc h * (w ^ 35 * w) = h * w * w ^ 35 := by ring
      _ ≤ h * w * (1 / 10 ^ 16 * (1 - w)) := mul_le_mul_of_nonneg_left p2 (by positivity)
      _ = _ := by ring
  have c := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ h * w)
  rw [← abs_of_nonneg (by positivity : 0 ≤ h * w), ← abs_mul, abs_of_nonneg (by positivity : 0 ≤ h * w)] at c
  have b := b.trans r
  norm_num at b
  have hw0 : 0 ≤ h * w := by positivity
  rw [abs_le] at b c ⊢
  constructor
  · norm_num at c ⊢; linarith only [b.1, b.2, c.1, c.2, hw0]
  · norm_num at c ⊢; linarith only [b.1, b.2, c.1, c.2, hw0]

private theorem pi0_near : |(pi0 : ℝ) / 10 ^ 20 - π| ≤ 1 / 10 ^ 20 := by
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  rw [abs_le, pi0]; norm_num at a b ⊢; constructor <;> linarith only [a, b]

private theorem x_near {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1 / 4) :
    |8 * z - 1| ≤ 1 ∧ (((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (8 * z - 1)) / 2 ^ 3 = z :=
  ⟨abs_le.2 ⟨by linarith only [z0], by linarith only [z1]⟩, by push_cast; ring⟩

/-- `cos(π·h)` by the polynomial at `h²`. -/
theorem co_near {h : ℝ} (h1 : |h| ≤ 1 / 2) : |pvF (fls OscData.coW) (h ^ 2) - cos (π * h)| ≤ 23 / 10 ^ 11 := by
  have z1 : h ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg h) h1 2).trans (by norm_num)
  obtain ⟨x1, x2⟩ := x_near (sq_nonneg h) z1
  have a := (polOK_spec co_ok (by decide +kernel) len_pos).2 _ x1
  set q : ℝ := pi0 / 10 ^ 20 with hq
  rw [x2, sum_div (g := fun j => (-1) ^ j / (Nat.factorial (2 * j) : ℕ) * q ^ (2 * j)) fun j hj => by
      have e : ((coQ j * (10 ^ (40 * j) * (Nat.factorial (2 * j) : ℕ)) : ℤ) : ℝ) = ((-1) ^ j * pi0 ^ (2 * j) * coL : ℤ) := by
        exact_mod_cast coQ_eq j hj
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_ofNat] at e
      have L0 : ((coL : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by decide +kernel : coL ≠ 0)
      have F0 : ((Nat.factorial (2 * j) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hq, div_pow, ← pow_mul, show 20 * (2 * j) = 40 * j by ring, div_mul_div_comm, div_eq_div_iff L0 (by positivity)]
      linear_combination e] at a
  have t := Mathri.Real.abs_cos_sub_taylor_le (q * h) 25
  rw [show 25 + 1 = 2 * 12 + 2 from rfl, Mathri.Real.cos_taylor_even] at t
  have e : ∑ j ∈ range (12 + 1), (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * (q * h) ^ (2 * j) =
      ∑ j ∈ range 13, (-1) ^ j / (Nat.factorial (2 * j) : ℕ) * q ^ (2 * j) * (h ^ 2) ^ j :=
    sum_congr rfl fun j _ => by rw [mul_pow, ← pow_mul]; ring
  rw [e] at t
  have qh : |q * h| ≤ 2 := by
    rw [abs_mul]
    have : |q| ≤ 4 := by rw [hq, pi0]; norm_num
    exact (mul_le_mul this h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have r : |q * h| ^ (2 * 12 + 2) / ((2 * 12 + 2).factorial : ℝ) ≤ 1 / 10 ^ 18 := by
    rw [div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ (abs_nonneg _) qh _).trans (by norm_num [Nat.factorial])
  have c : |cos (q * h) - cos (π * h)| ≤ 1 / 10 ^ 20 := (Real.abs_cos_sub_cos_le _ _).trans (by
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul pi0_near h1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have t := t.trans r
  rw [abs_le] at a t c ⊢
  constructor
  · norm_num at a t c ⊢; linarith only [a.1, a.2, t.1, t.2, c.1, c.2]
  · norm_num at a t c ⊢; linarith only [a.1, a.2, t.1, t.2, c.1, c.2]

/-- `sin(π·h)` by the polynomial at `h²`. -/
theorem si_near {h : ℝ} (h1 : |h| ≤ 1 / 2) : |h * pvF (fls OscData.siW) (h ^ 2) - sin (π * h)| ≤ |h| * (55 / 10 ^ 12) := by
  have z1 : h ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg h) h1 2).trans (by norm_num)
  obtain ⟨x1, x2⟩ := x_near (sq_nonneg h) z1
  have a := (polOK_spec si_ok (by decide +kernel) len_pos).2 _ x1
  set q : ℝ := pi0 / 10 ^ 20 with hq
  rw [x2, sum_div (g := fun j => (-1) ^ j / (Nat.factorial (2 * j + 1) : ℕ) * q ^ (2 * j + 1)) fun j hj => by
      have e : ((siQ j * (10 ^ (40 * j + 20) * (Nat.factorial (2 * j + 1) : ℕ)) : ℤ) : ℝ) = ((-1) ^ j * pi0 ^ (2 * j + 1) * siL : ℤ) := by
        exact_mod_cast siQ_eq j hj
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_ofNat] at e
      have L0 : ((siL : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by decide +kernel : siL ≠ 0)
      have F0 : ((Nat.factorial (2 * j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hq, div_pow, ← pow_mul, show 20 * (2 * j + 1) = 40 * j + 20 by ring, div_mul_div_comm, div_eq_div_iff L0 (by positivity)]
      linear_combination e] at a
  have t := Mathri.Real.abs_sin_sub_taylor_le (q * h) 25
  rw [show 25 + 1 = 2 * 12 + 2 from rfl, Mathri.Kernel.sin_taylor_odd] at t
  have e : ∑ j ∈ range (12 + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * (q * h) ^ (2 * j + 1) =
      h * ∑ j ∈ range 13, (-1) ^ j / (Nat.factorial (2 * j + 1) : ℕ) * q ^ (2 * j + 1) * (h ^ 2) ^ j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [mul_pow, ← pow_mul]; ring
  rw [e] at t
  have q4 : |q| ≤ 4 := by rw [hq, pi0]; norm_num
  have qh : |q * h| ≤ 2 := by
    rw [abs_mul]; exact (mul_le_mul q4 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have r : |q * h| ^ (2 * 12 + 2) / ((2 * 12 + 2).factorial : ℝ) ≤ |h| * (1 / 10 ^ 18) := by
    rw [div_le_iff₀ (by positivity), pow_succ]
    calc |q * h| ^ 25 * |q * h| ≤ 2 ^ 25 * (4 * |h|) := by
          refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) qh _) ?_ (abs_nonneg _) (by norm_num)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right q4 (abs_nonneg _)
      _ = |h| * (2 ^ 25 * 4) := by ring
      _ ≤ |h| * (1 / 10 ^ 18 * ((2 * 12 + 2).factorial : ℝ)) := mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (abs_nonneg _)
      _ = _ := by ring
  have c : |sin (q * h) - sin (π * h)| ≤ |h| * (1 / 10 ^ 20) := (Real.abs_sin_sub_sin_le _ _).trans (by
    rw [← sub_mul, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left pi0_near (abs_nonneg _))
  have t := t.trans r
  have a := mul_le_mul_of_nonneg_left a (abs_nonneg h)
  rw [← abs_mul, mul_sub] at a
  have hn := abs_nonneg h
  rw [abs_le] at a t c ⊢
  constructor
  · norm_num at a t c ⊢; linarith only [a.1, a.2, t.1, t.2, c.1, c.2, hn]
  · norm_num at a t c ⊢; linarith only [a.1, a.2, t.1, t.2, c.1, c.2, hn]

end Mathri.Special.BesselN.F32
