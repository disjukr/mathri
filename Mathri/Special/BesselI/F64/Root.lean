/-
A pair over a square root, for the binary64 modified Bessel functions of large arguments: `V/√A` from a pair for `V`, with
`r ≈ 1/√A` (`rootP`, `rootP_spec`). `q = p·r` misses `V/√A` by `(p - q·√A + l)/√A`, and `√A = s + (A - s²)/(2s) + …` for the
rounded root `s`.
-/
module

public import Mathri.Special.BesselI.F64.Pair
public import Mathri.Special.Beta.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Special.BesselI.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `c - x·y`, where that is small. -/
def rsE (b : Bool) (x y c : Binary64) : Binary64 := if b then ma true (-x) y c else (c - x * y) - mulE false x y (x * y)

/-- `rsE`. -/
def rsEIR (b : Bool) {Γ : List Ty} (x y c : Exp Γ .f64) : Exp Γ .f64 :=
  if b then maIR true (.neg64 x) y c else .sub64 (.sub64 c (.mul64 x y)) (mulEIR false x y (.mul64 x y))

/-- `(p + l)/√A`: `s` is the rounded `√A`, `r` about `1/√A`. -/
def rootP (b : Bool) (A s r p l : Binary64) : Binary64 × Binary64 :=
  let q := p * r
  let d := rsE b s s A * r * d64 0x3fe0000000000000
  (q, ma b (-q) d (rsE b q s p + l) * r)

private theorem tiny : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 700 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
private theorem big : (2 : ℝ) ^ 600 * 64 ≤ 2 ^ 900 := by norm_num
private theorem big' : (2 : ℝ) ^ 900 * 64 ≤ 2 ^ 1000 := by norm_num

/-- **The residual.** -/
theorem rsE_spec (b : Bool) {x y c : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fc : Fin64 c) (hx0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val x|)
    (hx1 : |val x| ≤ 2 ^ (500 : ℤ)) (hy0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val y|) (hy1 : |val y| ≤ 2 ^ (500 : ℤ))
    (hc0 : 1 / 2 ^ 500 ≤ val c) (hc1 : val c ≤ 2 ^ 600) (h : |val c - val x * val y| ≤ val c / 2 ^ 47) :
    Fin64 (rsE b x y c) ∧ |val (rsE b x y c) - (val c - val x * val y)| ≤ val c / 2 ^ 96 := by
  have c0 : 0 < val c := lt_of_lt_of_le (by positivity) hc0
  have t2 : (1 : ℝ) / 2 ^ 700 ≤ val c / 2 ^ 200 := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hc0 (by positivity)); norm_num
  have t := tiny.trans t2
  have hxy : |val x * val y| ≤ val c * 2 := by
    have := abs_sub (val c) (val c - val x * val y)
    rw [sub_sub_cancel, abs_of_pos c0] at this
    linarith only [this, h, c0]
  have B := big
  have B' := big'
  cases b
  · obtain ⟨f1, f2, e1, e2⟩ := mulE_wide false fx fy hx0 hx1 hy0 hy1 (hxy.trans (by
      rw [show (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 by norm_cast]; linarith only [hc1, B]))
    have u1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 998 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
    have u2 : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 998 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
    have s1 : |val c - val (x * y)| ≤ val c / 2 ^ 46 := by
      have := abs_add_le (val c - val x * val y) (val x * val y - val (x * y))
      rw [sub_add_sub_cancel, abs_sub_comm (val x * val y)] at this
      linarith only [this, h, e1, hxy, t, u1, c0]
    obtain ⟨f3, -, e3⟩ := op_sub fc f1 (s1.trans (by linarith only [hc1, B, B', c0]))
    have s2 : |val (c - x * y) - val (mulE false x y (x * y))| ≤ val c / 2 ^ 45 := by
      have a1 := abs_sub (val (c - x * y)) (val (mulE false x y (x * y)))
      have a2 := abs_le_of_sub e3
      have a3 := abs_le_of_sub e2
      rw [abs_sub_comm] at e1
      linarith only [a1, a2, a3, e1, s1, hxy, t, u1, u2, c0]
    obtain ⟨f4, -, e4⟩ := op_sub f3 f2 (s2.trans (by linarith only [hc1, B, B', c0]))
    simp only [rsE, Bool.false_eq_true, ite_false]
    refine ⟨f4, ?_⟩
    set X := val (c - x * y - mulE false x y (x * y))
    have a1 := abs_sub (X - (val (c - x * y) - val (mulE false x y (x * y))) + (val (c - x * y) - (val c - val (x * y))))
      (val (mulE false x y (x * y)) - (val x * val y - val (x * y)))
    have a2 := abs_add_le (X - (val (c - x * y) - val (mulE false x y (x * y)))) (val (c - x * y) - (val c - val (x * y)))
    rw [show X - (val c - val x * val y) = X - (val (c - x * y) - val (mulE false x y (x * y))) +
      (val (c - x * y) - (val c - val (x * y))) - (val (mulE false x y (x * y)) - (val x * val y - val (x * y))) by ring]
    linarith only [a1, a2, e2, e3, e4, s1, s2, hxy, t, u1, u2, c0]
  · have e : val (-x) * val y + val c = val c - val x * val y := by rw [val_neg fx]; ring
    have en : |val (-x) * val y| = |val x * val y| := by rw [val_neg fx, neg_mul, abs_neg]
    have hb : |val (-x) * val y + val c| ≤ 2 ^ (1023 : ℤ) := by
      rw [e]; refine h.trans (le_trans (b := 2 ^ 1000) (by linarith only [hc1, B, B', c0]) ?_)
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have f := fma_fin (neg_fin fx) fy fc hb
    have r := roundAt_err (val (-x) * val y + val c)
    rw [← fma_val f, e] at r
    simp only [rsE, ite_true, ma]
    refine ⟨f, r.trans ?_⟩
    have u1 : η ≤ 1 / 2 ^ 998 := by
      rw [show η = 2 ^ (-1075 : ℤ) from rfl, zpow_neg, ← one_div, show (2 : ℝ) ^ (1075 : ℤ) = 2 ^ 1075 by norm_cast]
      exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
    rw [show u = 1 / 2 ^ 53 by norm_num]
    linarith only [h, u1, t, c0]

/-- The errors. -/
private theorem real {σ A V s r q p l d0 m d e0 w1 w3 c ε ν ρ : ℝ} (hσ : 1 ≤ σ) (hσ' : σ ≤ 2 ^ 270) (hA : A = σ * σ) (hV : 1 / 2 ^ 90 ≤ V)
    (h1 : |p + l - V| ≤ ε * V) (hl : |l| ≤ ν * V) (e1 : ε ≤ 1 / 2 ^ 50) (n0 : 0 ≤ ν) (n1 : ν ≤ 1 / 2 ^ 8) (r1 : ρ ≤ 1 / 2 ^ 49)
    (hs : |s - σ| ≤ σ / 2 ^ 52) (hr : |r - 1 / σ| ≤ ρ / σ) (kq : |q - p * r| ≤ |p * r| / 2 ^ 53 + 1 / 2 ^ 700)
    (k0 : |d0 - (A - s * s)| ≤ A / 2 ^ 96) (k1 : |m - d0 * r| ≤ |d0 * r| / 2 ^ 53 + 1 / 2 ^ 700)
    (k2 : |d - m * (1 / 2)| ≤ |m * (1 / 2)| / 2 ^ 53 + 1 / 2 ^ 700) (k3 : |e0 - (p - q * s)| ≤ p / 2 ^ 96)
    (k4 : |w1 - (e0 + l)| ≤ |e0 + l| / 2 ^ 53 + 1 / 2 ^ 700)
    (k5 : |w3 - (-q * d + w1)| ≤ |-q * d + w1| / 2 ^ 53 + |-q * d| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + 1 / 2 ^ 700)
    (k6 : |c - w3 * r| ≤ |w3 * r| / 2 ^ 53 + 1 / 2 ^ 700) :
    |q + c - V / σ| ≤ (ε + ν * (ρ + 4 / 2 ^ 53) + 1 / 2 ^ 90) * (V / σ) ∧ |c| ≤ (ν + 1 / 2 ^ 44) * (V / σ) := by
  have σ0 : 0 < σ := by linarith only [hσ]
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have ρ0 : 0 ≤ ρ := by
    have := (abs_nonneg _).trans hr
    by_contra hc; have := div_neg_of_neg_of_pos (not_le.1 hc) σ0; linarith only [this, (abs_nonneg _).trans hr]
  -- the floor, times `σ`
  have τ1 : (1 : ℝ) / 2 ^ 700 ≤ V / 2 ^ 600 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hV (by positivity)); norm_num
  have τ2 : σ * (1 / 2 ^ 700) ≤ V / 2 ^ 300 := by
    refine (mul_le_mul_of_nonneg_right hσ' (by positivity)).trans (le_trans ?_ (div_le_div_of_nonneg_right hV (by positivity)))
    norm_num
  have τ3 : (1 : ℝ) / 2 ^ 700 ≤ σ / 2 ^ 700 := div_le_div_of_nonneg_right hσ (by positivity)
  have hp : |p| ≤ V * (65 / 64) := by
    have a := abs_sub_abs_le_abs_sub p (V - l)
    rw [show p - (V - l) = p + l - V by ring] at a
    have b := abs_sub V l
    rw [abs_of_pos V0] at b
    have c1 := mul_le_mul_of_nonneg_right e1 V0.le
    have c2 := mul_le_mul_of_nonneg_right n1 V0.le
    linarith only [a, b, c1, c2, h1, hl, V0]
  have p0 : 0 ≤ p := by
    have a := (abs_le.1 h1).1
    have b := (abs_le.1 hl).2
    have c1 := mul_le_mul_of_nonneg_right e1 V0.le
    have c2 := mul_le_mul_of_nonneg_right n1 V0.le
    linarith only [a, b, c1, c2, V0]
  rw [abs_of_nonneg p0] at hp
  -- `σ·r ≈ 1`
  have hr1 : |σ * r - 1| ≤ ρ := by
    have := mul_le_mul_of_nonneg_left hr σ0.le
    rw [← abs_of_pos σ0, ← abs_mul, abs_of_pos σ0, mul_sub, mul_one_div_cancel σ0.ne', mul_div_cancel₀ _ σ0.ne'] at this
    exact this
  have hr2 : |σ * r| ≤ 1 + 1 / 2 ^ 49 := by
    have := abs_le_of_sub hr1; rw [abs_one] at this; linarith only [this, r1]
  -- products with `r`
  have R : ∀ x : ℝ, σ * |x * r| ≤ |x| * (1 + 1 / 2 ^ 49) := fun x => by
    rw [show σ * |x * r| = |x| * |σ * r| by rw [abs_mul, abs_mul σ, abs_of_pos σ0]; ring]
    exact mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)
  have S : ∀ x : ℝ, σ * |x| = |σ * x| := fun x => by rw [abs_mul, abs_of_pos σ0]
  -- `σ·q ≈ p`
  have q1 : |σ * q - p| ≤ V / 2 ^ 48 := by
    have a := mul_le_mul_of_nonneg_left kq σ0.le
    rw [S, mul_add, mul_div_assoc'] at a
    have b := R p
    rw [abs_of_nonneg p0] at b
    have b2 : |p * (σ * r - 1)| ≤ V * (65 / 64) * (1 / 2 ^ 49) := by
      rw [abs_mul, abs_of_nonneg p0]; exact mul_le_mul hp (hr1.trans r1) (abs_nonneg _) (by positivity)
    have t := abs_add_le (σ * (q - p * r)) (p * (σ * r - 1))
    rw [show σ * (q - p * r) + p * (σ * r - 1) = σ * q - p by ring] at t
    linarith only [a, b, b2, t, τ2, hp, V0]
  have q2 : |σ * q| ≤ V * (33 / 32) := by have := abs_le_of_sub q1; rw [abs_of_nonneg p0] at this; linarith only [this, hp, V0]
  have Q : ∀ {x k : ℝ}, |x| ≤ σ * k → 0 ≤ k → |q * x| ≤ V * (33 / 32) * k := fun {x k} h k0 => by
    have : |q * x| ≤ |σ * q| * k := by
      rw [abs_mul, abs_mul, abs_of_pos σ0]
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg q)).trans (le_of_eq (by ring))
    exact this.trans (mul_le_mul_of_nonneg_right q2 k0)
  -- `d ≈ σ - s`
  have s1 : |σ - s| ≤ σ * (1 / 2 ^ 52) := by rw [abs_sub_comm]; exact hs.trans (le_of_eq (by ring))
  have A1 : |A - s * s| ≤ σ * σ * (3 / 2 ^ 52) := by
    rw [hA, show σ * σ - s * s = (σ - s) * (2 * σ - (σ - s)) by ring, abs_mul]
    have a := abs_sub (2 * σ) (σ - s)
    rw [abs_of_pos (by linarith only [σ0] : 0 < 2 * σ)] at a
    refine (mul_le_mul s1 (show _ ≤ σ * 3 by linarith only [a, s1, σ0]) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hσσ : 0 < σ * σ := mul_pos σ0 σ0
  rw [hA] at k0
  have D0 : |d0| ≤ σ * σ * (4 / 2 ^ 52) := by have := abs_le_of_sub k0; rw [hA] at A1; linarith only [this, A1, hσσ]
  have D1 : |d0 * r| ≤ σ * (5 / 2 ^ 52) := by
    refine le_of_mul_le_mul_left ((R d0).trans ?_) σ0
    refine (mul_le_mul_of_nonneg_right D0 (by positivity)).trans ?_
    rw [show σ * (σ * (5 / 2 ^ 52)) = σ * σ * (5 / 2 ^ 52) by ring]; linarith only [hσσ]
  have D2 : |d0 * r - 2 * (σ - s)| ≤ σ * (1 / 2 ^ 94) := by
    refine le_of_mul_le_mul_left ?_ σ0
    rw [S, show σ * (d0 * r - 2 * (σ - s)) = (d0 - (σ * σ - s * s)) * (σ * r) + (σ * σ - s * s) * (σ * r - 1) - (σ - s) * (σ - s) by ring]
    have a1 := abs_sub ((d0 - (σ * σ - s * s)) * (σ * r) + (σ * σ - s * s) * (σ * r - 1)) ((σ - s) * (σ - s))
    have a2 := abs_add_le ((d0 - (σ * σ - s * s)) * (σ * r)) ((σ * σ - s * s) * (σ * r - 1))
    have b1 : |(d0 - (σ * σ - s * s)) * (σ * r)| ≤ σ * σ / 2 ^ 96 * (1 + 1 / 2 ^ 49) := by
      rw [abs_mul]; exact mul_le_mul k0 hr2 (abs_nonneg _) (by positivity)
    have b2 : |(σ * σ - s * s) * (σ * r - 1)| ≤ σ * σ * (3 / 2 ^ 52) * (1 / 2 ^ 49) := by
      rw [abs_mul]; rw [hA] at A1; exact mul_le_mul A1 (hr1.trans r1) (abs_nonneg _) (by positivity)
    have b3 : |(σ - s) * (σ - s)| ≤ σ * (1 / 2 ^ 52) * (σ * (1 / 2 ^ 52)) := by
      rw [abs_mul]; exact mul_le_mul s1 s1 (abs_nonneg _) (by positivity)
    rw [show σ * (1 / 2 ^ 52) * (σ * (1 / 2 ^ 52)) = σ * σ * (1 / 2 ^ 104) by ring] at b3
    rw [show σ * (σ * (1 / 2 ^ 94)) = σ * σ * (1 / 2 ^ 94) by ring]
    linarith only [a1, a2, b1, b2, b3, hσσ]
  have D3 : |d - (σ - s)| ≤ σ * (1 / 2 ^ 94) := by
    have a1 := abs_le_of_sub k1
    have a2 : |m * (1 / 2)| = |m| / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [a2] at k2
    have a3 : |(m - d0 * r) * (1 / 2) + (d0 * r - 2 * (σ - s)) * (1 / 2)| ≤ |m - d0 * r| / 2 + |d0 * r - 2 * (σ - s)| / 2 := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have a4 := abs_add_le (d - m * (1 / 2)) ((m - d0 * r) * (1 / 2) + (d0 * r - 2 * (σ - s)) * (1 / 2))
    rw [show d - m * (1 / 2) + ((m - d0 * r) * (1 / 2) + (d0 * r - 2 * (σ - s)) * (1 / 2)) = d - (σ - s) by ring] at a4
    linarith only [a1, a3, a4, k1, k2, D1, D2, τ3, σ0]
  have D4 : |d| ≤ σ * (2 / 2 ^ 52) := by have := abs_le_of_sub D3; linarith only [this, s1, σ0]
  -- the parts of the correction
  have E1 : |p - q * s| ≤ V / 2 ^ 47 := by
    have a := abs_sub (q * (σ - s)) (σ * q - p)
    rw [show q * (σ - s) - (σ * q - p) = p - q * s by ring] at a
    have := Q s1 (by positivity)
    linarith only [a, this, q1, V0]
  have E2 := abs_le_of_sub k3
  have E3 := abs_add_le e0 l
  have E4 := abs_le_of_sub k4
  have nV : 0 ≤ ν * V := by positivity
  have nV8 := mul_le_mul_of_nonneg_right n1 V0.le
  have w1b : |w1| ≤ ν * V + V / 2 ^ 46 := by linarith only [E1, E2, E3, E4, hl, hp, τ1, V0, nV8]
  have G1 : |-q * d| ≤ V * (33 / 32) * (2 / 2 ^ 52) := by rw [neg_mul, abs_neg]; exact Q D4 (by positivity)
  have G2 := abs_add_le (-q * d) w1
  have G3 : |q * (d - (σ - s))| ≤ V * (33 / 32) * (1 / 2 ^ 94) := Q D3 (by positivity)
  have X1 : |w3 - (p + l - σ * q)| ≤ 2 / 2 ^ 53 * (ν * V) + V / 2 ^ 92 := by
    have a1 := abs_sub ((w3 - (-q * d + w1)) + (w1 - (e0 + l)) + (e0 - (p - q * s))) (q * (d - (σ - s)))
    have a2 := abs_add_le ((w3 - (-q * d + w1)) + (w1 - (e0 + l))) (e0 - (p - q * s))
    have a3 := abs_add_le (w3 - (-q * d + w1)) (w1 - (e0 + l))
    rw [show w3 - (p + l - σ * q) = (w3 - (-q * d + w1)) + (w1 - (e0 + l)) + (e0 - (p - q * s)) - q * (d - (σ - s)) by ring]
    linarith only [a1, a2, a3, k3, k4, k5, E1, E2, E3, w1b, G1, G2, G3, hl, hp, τ1, V0, nV8]
  have W3 : |w3| ≤ ν * V + V / 2 ^ 45 := by
    have a := abs_le_of_sub k5
    linarith only [a, G1, G2, w1b, τ1, V0, nV8]
  -- together, times `σ`
  have C1 : |σ * c - w3 * (σ * r)| ≤ (1 + 1 / 2 ^ 48) / 2 ^ 53 * (ν * V + V / 2 ^ 45) + V / 2 ^ 300 := by
    have a := mul_le_mul_of_nonneg_left k6 σ0.le
    rw [S, mul_add, mul_div_assoc'] at a
    have b := R w3
    rw [show σ * (c - w3 * r) = σ * c - w3 * (σ * r) by ring] at a
    linarith only [a, b, W3, τ2, V0, nV]
  have C2 : |w3 * (σ * r - 1)| ≤ (ν * V + V / 2 ^ 45) * ρ := by
    rw [abs_mul]; exact mul_le_mul W3 hr1 (abs_nonneg _) (by positivity)
  have C3 : V / 2 ^ 45 * ρ ≤ V / 2 ^ 45 * (1 / 2 ^ 49) := mul_le_mul_of_nonneg_left r1 (by positivity)
  have C4 : ν * V * ρ ≤ ν * V * (1 / 2 ^ 49) := mul_le_mul_of_nonneg_left r1 nV
  have K : |σ * (q + c) - V| ≤ (ε + ν * (ρ + 4 / 2 ^ 53) + 1 / 2 ^ 90) * V := by
    have a1 := abs_add_le ((σ * c - w3 * (σ * r)) + w3 * (σ * r - 1) + (w3 - (p + l - σ * q))) (p + l - V)
    have a2 := abs_add_le ((σ * c - w3 * (σ * r)) + w3 * (σ * r - 1)) (w3 - (p + l - σ * q))
    have a3 := abs_add_le (σ * c - w3 * (σ * r)) (w3 * (σ * r - 1))
    rw [show σ * (q + c) - V = (σ * c - w3 * (σ * r)) + w3 * (σ * r - 1) + (w3 - (p + l - σ * q)) + (p + l - V) by ring]
    rw [show (ε + ν * (ρ + 4 / 2 ^ 53) + 1 / 2 ^ 90) * V = ε * V + ν * V * ρ + 4 / 2 ^ 53 * (ν * V) + 1 / 2 ^ 90 * V by ring]
    linarith only [a1, a2, a3, C1, C2, C3, X1, h1, V0, nV, nV8]
  have K2 : |σ * c| ≤ (ν + 1 / 2 ^ 44) * V := by
    have a1 := abs_add_le (σ * c - w3 * (σ * r)) (w3 * (σ * r - 1) + w3)
    rw [show σ * c - w3 * (σ * r) + (w3 * (σ * r - 1) + w3) = σ * c by ring] at a1
    have a2 := abs_add_le (w3 * (σ * r - 1)) w3
    rw [add_mul]
    linarith only [a1, a2, C1, C2, C3, C4, W3, V0, nV8]
  constructor
  · refine le_of_mul_le_mul_left ?_ σ0
    rw [S, show σ * (q + c - V / σ) = σ * (q + c) - V by field_simp,
      show σ * ((ε + ν * (ρ + 4 / 2 ^ 53) + 1 / 2 ^ 90) * (V / σ)) = (ε + ν * (ρ + 4 / 2 ^ 53) + 1 / 2 ^ 90) * V by field_simp]
    exact K
  · refine le_of_mul_le_mul_left ?_ σ0
    rw [S, show σ * ((ν + 1 / 2 ^ 44) * (V / σ)) = (ν + 1 / 2 ^ 44) * V by field_simp]
    exact K2

/-- The quotient as a residual sees it. -/
private theorem quo {σ s r q p : ℝ} (hσ : 1 ≤ σ) (hσ' : σ ≤ 2 ^ 270) (p0 : 1 / 2 ^ 92 ≤ p) (hs : |s - σ| ≤ σ / 2 ^ 52)
    (hr : |σ * r - 1| ≤ 1 / 2 ^ 49) (kq : |q - p * r| ≤ |p * r| / 2 ^ 53 + 1 / 2 ^ 700) :
    |p - q * s| ≤ p / 2 ^ 47 ∧ p / 2 ≤ σ * q ∧ σ * q ≤ 2 * p := by
  have σ0 : 0 < σ := by linarith only [hσ]
  have hp : 0 < p := lt_of_lt_of_le (by positivity) p0
  have τ : σ * (1 / 2 ^ 700) ≤ p / 2 ^ 300 := by
    refine (mul_le_mul_of_nonneg_right hσ' (by positivity)).trans (le_trans ?_ (div_le_div_of_nonneg_right p0 (by positivity)))
    norm_num
  have h2 : |σ * r| ≤ 1 + 1 / 2 ^ 49 := by have := abs_le_of_sub hr; rwa [abs_one] at this
  have a : |σ * q - p * (σ * r)| ≤ p * (1 + 1 / 2 ^ 49) / 2 ^ 53 + p / 2 ^ 300 := by
    have a := mul_le_mul_of_nonneg_left kq σ0.le
    rw [show σ * |q - p * r| = |σ * q - p * (σ * r)| by rw [← abs_of_pos σ0, ← abs_mul, abs_of_pos σ0]; congr 1; ring, mul_add,
      mul_div_assoc', show σ * |p * r| = p * |σ * r| by rw [abs_mul, abs_mul, abs_of_pos σ0, abs_of_pos hp]; ring] at a
    have := mul_le_mul_of_nonneg_left h2 hp.le
    linarith only [a, this, τ]
  have b : |p * (σ * r - 1)| ≤ p * (1 / 2 ^ 49) := by rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left hr hp.le
  have c : |σ * q - p| ≤ p * (3 / 2 ^ 50) := by
    have := abs_add_le (σ * q - p * (σ * r)) (p * (σ * r - 1))
    rw [show σ * q - p * (σ * r) + p * (σ * r - 1) = σ * q - p by ring] at this
    linarith only [this, a, b, hp]
  obtain ⟨c1, c2⟩ := abs_le.1 c
  refine ⟨?_, by linarith only [c1, hp], by linarith only [c2, hp]⟩
  have q0 : 0 < q := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos σ0.le (not_lt.1 h); linarith only [this, c1, hp]
  have d : |q * (σ - s)| ≤ p * (2 / 2 ^ 52) := by
    rw [abs_mul, abs_of_pos q0, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left hs q0.le
    rw [show q * (σ / 2 ^ 52) = σ * q / 2 ^ 52 by ring] at this
    linarith only [this, c2, hp]
  have := abs_sub (q * (σ - s)) (σ * q - p)
  rw [show q * (σ - s) - (σ * q - p) = p - q * s by ring] at this
  linarith only [this, c, d, hp]

private theorem half_ok : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel); exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem zb : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 ∧ (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by
  constructor
  · norm_cast
  · rw [zpow_neg, one_div]; norm_cast

/-- A rounding in the form of `real`. -/
private theorem to700 {x y : ℝ} (h : |x - y| ≤ 1 / 2 ^ 53 * |y| + 1 / 2 ^ 1000) : |x - y| ≤ |y| / 2 ^ 53 + 1 / 2 ^ 700 := by
  have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  linarith only [h, this]

/-- **The pair over the root.** -/
theorem rootP_spec (b : Bool) {A s r p l : Binary64} {σ V ε ν ρ : ℝ} (hP : Pr p l V ε ν) (fA : Fin64 A) (fs : Fin64 s) (fr : Fin64 r)
    (hσ : 1 ≤ σ) (hσ' : σ ≤ 2 ^ 270) (hA : val A = σ * σ) (hV : 1 / 2 ^ 90 ≤ V) (hV' : V ≤ 2 ^ 20) (e1 : ε ≤ 1 / 2 ^ 50) (n0 : 0 ≤ ν)
    (n1 : ν ≤ 1 / 2 ^ 8) (r1 : ρ ≤ 1 / 2 ^ 49) (hs : |val s - σ| ≤ σ / 2 ^ 52) (hr : |val r - 1 / σ| ≤ ρ / σ) :
    Pr (rootP b A s r p l).1 (rootP b A s r p l).2 (V / σ) (ε + ν * (ρ + 4 / 2 ^ 53) + 1 / 2 ^ 90) (ν + 1 / 2 ^ 44) := by
  obtain ⟨f2, v2⟩ := half_ok
  have σ0 : 0 < σ := by linarith only [hσ]
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have c1 := mul_le_mul_of_nonneg_right e1 V0.le
  have c2 := mul_le_mul_of_nonneg_right n1 V0.le
  have hl2 := hP.lo.trans c2
  have hp0 : V * (31 / 32) ≤ val p := by
    linarith only [(abs_le.1 hP.err).1, (abs_le.1 hl2).2, c1, V0]
  have hp1 : val p ≤ V * (33 / 32) := by
    linarith only [(abs_le.1 hP.err).2, (abs_le.1 hl2).1, c1, V0]
  have p0 : 0 < val p := by linarith only [hp0, V0]
  have hr1 : |σ * val r - 1| ≤ 1 / 2 ^ 49 := by
    have := mul_le_mul_of_nonneg_left hr σ0.le
    rw [← abs_of_pos σ0, ← abs_mul, abs_of_pos σ0, mul_sub, mul_one_div_cancel σ0.ne', mul_div_cancel₀ _ σ0.ne'] at this
    exact this.trans r1
  have r2 : |val r| ≤ 2 := by
    have a : σ * |val r| ≤ σ * 2 := by
      rw [← abs_of_pos σ0, ← abs_mul, abs_of_pos σ0]
      have := abs_le_of_sub hr1; rw [abs_one] at this; linarith only [this, hσ]
    exact le_of_mul_le_mul_left a σ0
  have s0 : σ / 2 ≤ val s := by linarith only [(abs_le.1 hs).1, σ0]
  have s1 : val s ≤ 2 * σ := by linarith only [(abs_le.1 hs).2, σ0]
  have as : |val s| = val s := abs_of_pos (by linarith only [s0, σ0])
  have B : (2 : ℝ) ^ 541 * 64 ≤ 2 ^ 600 := by norm_num
  have B1 : (2 : ℝ) ^ 600 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have σσ : σ * σ ≤ 2 ^ 540 := (mul_le_mul hσ' hσ' σ0.le (by positivity)).trans (by norm_num)
  have σσ1 : 1 ≤ σ * σ := by rw [← one_mul (1 : ℝ)]; exact mul_le_mul hσ hσ (by norm_num) σ0.le
  -- the quotient
  have pr : |val p * val r| ≤ 2 ^ 30 := by
    rw [abs_mul, abs_of_pos p0]; exact (mul_le_mul hp1 r2 (abs_nonneg _) (by positivity)).trans (by linarith only [hV', V0])
  obtain ⟨fq, -, kq⟩ := op_mul hP.fp fr (pr.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have kq := to700 kq
  obtain ⟨x1, x2, x3⟩ := quo hσ hσ' (by linarith only [hp0, hV]) hs hr1 kq
  have q0 : 0 < val (p * r) := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos σ0.le (not_lt.1 h); linarith only [this, x2, p0]
  have q1 : val (p * r) ≤ 2 ^ 22 := by
    have := mul_le_mul_of_nonneg_right hσ q0.le
    linarith only [this, x3, hp1, hV', V0]
  have q2 : 1 / 2 ^ 484 ≤ val (p * r) := by
    refine le_of_mul_le_mul_left ?_ σ0
    refine le_trans ?_ x2
    have := mul_le_mul_of_nonneg_right hσ' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 484)
    have t : (2 : ℝ) ^ 270 * (1 / 2 ^ 484) ≤ 1 / 2 ^ 200 := by norm_num
    linarith only [this, t, hp0, hV]
  -- the root's residual
  have h0 : |val A - val s * val s| ≤ val A / 2 ^ 47 := by
    rw [hA, show σ * σ - val s * val s = (σ - val s) * (σ + val s) by ring, abs_mul, abs_sub_comm,
      abs_of_pos (by linarith only [s0, σ0] : 0 < σ + val s)]
    refine (mul_le_mul hs (show _ ≤ 3 * σ by linarith only [s1]) (by linarith only [s0, σ0]) (by positivity)).trans ?_
    linarith only [σσ1]
  obtain ⟨z1, z2⟩ := zb
  have sL : (2 : ℝ) ^ (-484 : ℤ) ≤ |val s| := by
    rw [z2, as]; have : (1 : ℝ) / 2 ^ 484 ≤ 1 / 2 := by norm_num
    linarith only [this, s0, hσ]
  have sU : |val s| ≤ 2 ^ (500 : ℤ) := by
    rw [z1, as]; have : (2 : ℝ) ^ 270 * 2 ≤ 2 ^ 500 := by norm_num
    linarith only [this, s1, hσ']
  obtain ⟨f3, k0⟩ := rsE_spec b fs fs fA sL sU sL sU (by rw [hA]; exact le_trans (by norm_num) σσ1)
    (by rw [hA]; linarith only [σσ, B]) h0
  have d0b : |val (rsE b s s A)| ≤ σ * σ := by
    have := abs_le_of_sub k0; rw [hA] at this h0; linarith only [this, h0, σσ1]
  have mb : |val (rsE b s s A) * val r| ≤ 2 ^ 541 := by
    rw [abs_mul]; exact (mul_le_mul d0b r2 (abs_nonneg _) (by linarith only [σσ1])).trans (by linarith only [σσ])
  obtain ⟨f4, -, k1⟩ := op_mul f3 fr (mb.trans (by linarith only [B, B1]))
  have k1 := to700 k1
  have mb1 := abs_le_of_sub k1
  have hb : |val (rsE b s s A * r) * val (d64 0x3fe0000000000000)| ≤ 2 ^ 542 := by
    rw [v2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (1 : ℝ) / 2 ^ 700 ≤ 2 ^ 541 := by norm_num
    linarith only [mb, mb1, this]
  obtain ⟨f5, -, k2⟩ := op_mul f4 f2 (hb.trans (by linarith only [B, B1]))
  have k2 := to700 k2
  have db := abs_le_of_sub k2
  rw [v2] at k2
  -- the quotient's
  obtain ⟨f6, k3⟩ := rsE_spec b fq fs hP.fp (by rw [z2, abs_of_pos q0]; exact q2) (by rw [z1, abs_of_pos q0]; exact q1.trans (by norm_num))
    sL sU (le_trans (by norm_num) (show 1 / 2 ^ 91 ≤ val p by linarith only [hp0, hV])) (by linarith only [hp1, hV', V0, B]) x1
  have e0b : |val (rsE b (p * r) s p)| ≤ 2 ^ 21 := by
    have := abs_le_of_sub k3; linarith only [this, x1, hp1, hV', p0]
  have s2 := abs_add_le (val (rsE b (p * r) s p)) (val l)
  have B2 : (2 : ℝ) ^ 30 ≤ 2 ^ 600 := by norm_num
  obtain ⟨f7, -, k4⟩ := op_add f6 hP.fq (by linarith only [s2, e0b, hl2, hV', B1, B2])
  have k4 := to700 k4
  have w1b := abs_le_of_sub k4
  have t7 : (1 : ℝ) / 2 ^ 700 ≤ 1 := by norm_num
  have B3 : (2 : ℝ) ^ 600 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have qd : |val (-(p * r)) * val (rsE b s s A * r * d64 0x3fe0000000000000)| ≤ 2 ^ 565 := by
    rw [val_neg fq, abs_mul, abs_neg, abs_of_pos q0]
    refine (mul_le_mul q1 (show _ ≤ (2 : ℝ) ^ 543 by linarith only [db, hb, t7, (by norm_num : (1 : ℝ) ≤ 2 ^ 541)]) (abs_nonneg _) (by positivity)).trans
      (by norm_num)
  have B4 : (2 : ℝ) ^ 565 * 64 ≤ 2 ^ 600 := by norm_num
  have w1c : |val (rsE b (p * r) s p + l)| ≤ 2 ^ 30 := by linarith only [w1b, s2, e0b, hl2, hV', t7]
  obtain ⟨f8, k5⟩ := ma_wide b (neg_fin fq) f5 f7 (qd.trans (by linarith only [B4, B3])) (w1c.trans (by linarith only [B2, B3]))
  have k5' := abs_le_of_sub k5
  have s3 := abs_add_le (val (-(p * r)) * val (rsE b s s A * r * d64 0x3fe0000000000000)) (val (rsE b (p * r) s p + l))
  have t8 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 700 := tiny
  have w3b : |val (ma b (-(p * r)) (rsE b s s A * r * d64 0x3fe0000000000000) (rsE b (p * r) s p + l))| ≤ 2 ^ 600 := by
    linarith only [k5', s3, qd, w1c, B4, B2, t8, t7, (by norm_num : (2 : ℝ) ^ 30 * 64 ≤ 2 ^ 600)]
  obtain ⟨f9, -, k6⟩ := op_mul f8 fr (by
    rw [abs_mul]; exact (mul_le_mul w3b r2 (abs_nonneg _) (by positivity)).trans (by norm_num))
  have k6 := to700 k6
  rw [val_neg fq] at k5
  obtain ⟨r3, r4⟩ := real hσ hσ' hA hV hP.err hP.lo e1 n0 n1 r1 hs hr kq k0 k1 k2 k3 k4 (k5.trans (by linarith only [t8])) k6
  exact ⟨fq, f9, r3, r4⟩

end Mathri.Special.BesselI.F64
