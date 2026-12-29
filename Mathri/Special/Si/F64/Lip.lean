/-
How `x·f(x)` and `x·g(x)` change with `w = 1/x ≤ 33/256` (`fw_lip`, `gw_lip`), and their size (`fw_bd`, `gw_bd`), by
computation from their polynomials.
-/
module

public import Mathri.Special.Si.F64.FG
import Mathri.Special.Si.F64.Cert.SerFG

@[expose] public section

namespace Mathri.Special.Si.F64

open Mathri.Real Mathri.Poly Mathri.Special.F64.LogRow Mathri.Special.Si.F64.Cert.SerFG

set_option maxRecDepth 100000

set_option exponentiation.threshold 3000

private theorem ev_lip {q : List ℤ} {s n R : ℕ} (h : supP s n (deriv q) R = true) {u v : ℝ} (u0 : 0 < u) (u1 : u ≤ (2 * n : ℕ) / 2 ^ s)
    (v0 : 0 < v) (v1 : v ≤ (2 * n : ℕ) / 2 ^ s) : |ev q v - ev q u| ≤ R * |v - u| := by
  have hd : ∀ x ∈ Set.Ioc (0 : ℝ) ((2 * n : ℕ) / 2 ^ s), HasDerivWithinAt (ev q) (ev (deriv q) x) (Set.Ioc (0 : ℝ) ((2 * n : ℕ) / 2 ^ s)) x :=
    fun x _ => (hasDerivAt_ev q x).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ioc (0 : ℝ) ((2 * n : ℕ) / 2 ^ s), ‖ev (deriv q) x‖ ≤ (R : ℝ) := fun x hx => supP_spec h hx.1 hx.2
  have := (convex_Ioc (0 : ℝ) ((2 * n : ℕ) / 2 ^ s)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb ⟨u0, u1⟩ ⟨v0, v1⟩
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at this

private theorem cF : supP 7 9 (deriv (add ((2 ^ 200 : ℕ) :: pf) [0, 0, 13 * 2 ^ 197])) (27 * 2 ^ 191) = true := by decide +kernel

private theorem cG : supP 8 17 (deriv (add (0 :: pg) [0, -57 * 2 ^ 194])) (113 * 2 ^ 190) = true := by decide +kernel

private theorem bF : supP 7 9 ((2 ^ 200 : ℕ) :: pf) (257 * 2 ^ 192) = true := by decide +kernel

private theorem bG : supP 7 9 (0 :: pg) (9 * 2 ^ 194) = true := by decide +kernel

private theorem near {h : ℝ → ℝ} {p : List ℤ} (H : LogFn h ⟨0, 200, p, 33 / 256, 1 / 2 ^ 86⟩) {w : ℝ} (w0 : 0 < w) (w1 : w ≤ 33 / 256) :
    |h w - ev p w / 2 ^ 200| ≤ 1 / 2 ^ 86 := by
  have := H w w0 (by push_cast; exact w1)
  dsimp only at this
  rw [Int.cast_zero, zero_mul, sub_zero] at this
  push_cast at this; exact this

private theorem X1 {w : ℝ} (w1 : w ≤ 33 / 256) : w ≤ (2 * 9 : ℕ) / 2 ^ 7 := w1.trans (by norm_num)

private theorem hF : LogFn fw ⟨0, 200, (2 ^ 200 : ℕ) :: pf, 33 / 256, 1 / 2 ^ 86⟩ := hfg.1

private theorem hG : LogFn gw ⟨0, 200, 0 :: pg, 33 / 256, 1 / 2 ^ 86⟩ := hfg.2

theorem fw_bd {w : ℝ} (w0 : 0 < w) (w1 : w ≤ 33 / 256) : |fw w| ≤ 129 / 128 := by
  have h1 := near hF w0 w1
  have h2 := supP_spec bF w0 (X1 w1)
  have h3 : |ev ((2 ^ 200 : ℕ) :: pf) w / 2 ^ 200| ≤ 257 / 256 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200), div_le_iff₀ (by positivity)]
    refine h2.trans (le_of_eq (by norm_num))
  have := abs_sub_abs_le_abs_sub (fw w) (ev ((2 ^ 200 : ℕ) :: pf) w / 2 ^ 200)
  norm_num at h1 h3 this ⊢; linarith only [h1, h3, this]

theorem gw_bd {w : ℝ} (w0 : 0 < w) (w1 : w ≤ 33 / 256) : |gw w| ≤ 5 / 32 := by
  have h1 := near hG w0 w1
  have h2 := supP_spec bG w0 (X1 w1)
  have h3 : |ev (0 :: pg) w / 2 ^ 200| ≤ 9 / 64 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200), div_le_iff₀ (by positivity)]
    refine h2.trans (le_of_eq (by norm_num))
  have := abs_sub_abs_le_abs_sub (gw w) (ev (0 :: pg) w / 2 ^ 200)
  norm_num at h1 h3 this ⊢; linarith only [h1, h3, this]

/-- `(x·f)' ≈ -13/4·w`. -/
theorem fw_lip {u v : ℝ} (u0 : 0 < u) (u1 : u ≤ 33 / 256) (v0 : 0 < v) (v1 : v ≤ 33 / 256) :
    |fw v - fw u + 13 / 8 * (v ^ 2 - u ^ 2)| ≤ 27 / 512 * |v - u| + 1 / 2 ^ 85 := by
  have h1 := near hF u0 u1
  have h2 := near hF v0 v1
  have h3 := ev_lip cF u0 (X1 u1) v0 (X1 v1)
  have e : ∀ x : ℝ, ev (add ((2 ^ 200 : ℕ) :: pf) [0, 0, 13 * 2 ^ 197]) x = ev ((2 ^ 200 : ℕ) :: pf) x + 13 / 8 * 2 ^ 200 * x ^ 2 := by
    intro x; rw [ev_add]; simp only [ev]; push_cast; ring
  rw [e, e] at h3
  have h4 : |(ev ((2 ^ 200 : ℕ) :: pf) v / 2 ^ 200 - ev ((2 ^ 200 : ℕ) :: pf) u / 2 ^ 200) + 13 / 8 * (v ^ 2 - u ^ 2)| ≤ 27 / 512 * |v - u| := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 200)
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200)]
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · congr 1; field_simp; ring
    · push_cast; ring
  generalize ev ((2 ^ 200 : ℕ) :: pf) v / 2 ^ 200 = a at h2 h4
  generalize ev ((2 ^ 200 : ℕ) :: pf) u / 2 ^ 200 = b at h1 h4
  rw [show fw v - fw u + 13 / 8 * (v ^ 2 - u ^ 2) = (fw v - a) - (fw u - b) + ((a - b) + 13 / 8 * (v ^ 2 - u ^ 2)) by ring]
  have t1 := abs_add_le ((fw v - a) - (fw u - b)) ((a - b) + 13 / 8 * (v ^ 2 - u ^ 2))
  have t2 := abs_sub (fw v - a) (fw u - b)
  norm_num at t1 t2 h1 h2 h4 ⊢; linarith only [t1, t2, h1, h2, h4]

/-- `(x·g)' ≈ 57/64`. -/
theorem gw_lip {u v : ℝ} (u0 : 0 < u) (u1 : u ≤ 33 / 256) (v0 : 0 < v) (v1 : v ≤ 33 / 256) :
    |gw v - gw u - 57 / 64 * (v - u)| ≤ 113 / 1024 * |v - u| + 1 / 2 ^ 85 := by
  have h1 := near hG u0 u1
  have h2 := near hG v0 v1
  have h3 := ev_lip cG u0 (u1.trans (by norm_num)) v0 (v1.trans (by norm_num))
  have e : ∀ x : ℝ, ev (add (0 :: pg) [0, -57 * 2 ^ 194]) x = ev (0 :: pg) x - 57 / 64 * 2 ^ 200 * x := by
    intro x; rw [ev_add]; simp only [ev]; push_cast; ring
  rw [e, e] at h3
  have h4 : |(ev (0 :: pg) v / 2 ^ 200 - ev (0 :: pg) u / 2 ^ 200) - 57 / 64 * (v - u)| ≤ 113 / 1024 * |v - u| := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 200)
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200)]
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · congr 1; field_simp; ring
    · push_cast; ring
  generalize ev (0 :: pg) v / 2 ^ 200 = a at h2 h4
  generalize ev (0 :: pg) u / 2 ^ 200 = b at h1 h4
  rw [show gw v - gw u - 57 / 64 * (v - u) = (gw v - a) - (gw u - b) + ((a - b) - 57 / 64 * (v - u)) by ring]
  have t1 := abs_add_le ((gw v - a) - (gw u - b)) ((a - b) - 57 / 64 * (v - u))
  have t2 := abs_sub (gw v - a) (gw u - b)
  norm_num at t1 t2 h1 h2 h4 ⊢; linarith only [t1, t2, h1, h2, h4]

end Mathri.Special.Si.F64
