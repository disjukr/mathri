/-
The doubles of the S row: `c = 1/a + 1/b`, `m = (b - a)/(a + b)`, `w = D/(bx + a(1-x))` and what `sLow` takes of them, with their errors
(`lowD_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.DWDiv
public import Mathri.Special.BetaincReg.Unif
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- `1/a + 1/b`. -/
def ldC (a c : Binary64) : Binary64 := d64 0x3ff0000000000000 / a + d64 0x3ff0000000000000 / c
/-- `(b - a)/(a + b)`. -/
def ldM (as cs : Binary64) (r : Pair) : Binary64 := (cs - as) / r.1
/-- `D/(bx + a(1-x))`. -/
def ldW (as cs : Binary64) (x y ds : Pair) : Binary64 := ds.1 / (cs * x.1 + as * y.1)

/-- Within `k·2^-53` relatively and `s` absolutely. -/
def Re (k s v z : ℝ) : Prop := |v - z| ≤ k / 2 ^ 53 * |z| + s

variable {k j s t v z w y K : ℝ}

theorem Re.mono (h : Re k s v z) (h1 : k ≤ K) (h2 : s ≤ t) : Re K t v z :=
  le_trans h (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity)) (abs_nonneg z)) h2)

theorem Re.abs (h : Re k s v z) (hk : k ≤ 2 ^ 10) : |v| ≤ (1 + 1 / 2 ^ 43) * |z| + s := by
  have t := abs_add_le (v - z) z
  rw [sub_add_cancel] at t
  have h' : |v - z| ≤ k / 2 ^ 53 * |z| + s := h
  have q := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ 2 ^ 53)) (abs_nonneg z)
  have e : (2 : ℝ) ^ 10 / 2 ^ 53 = 1 / 2 ^ 43 := by norm_num
  rw [e] at q
  linarith only [t, h', q]

/-- A rounding on top. -/
theorem Re.rnd {r η : ℝ} (h : Re k s v z) (hr : |r - v| ≤ 1 / 2 ^ 53 * |v| + η) (hk : k ≤ 16) (hs : 0 ≤ s) :
    Re (k + 1 + 1 / 2 ^ 48) (2 * s + η) r z := by
  have a := (abs_sub_le r v z).trans (add_le_add hr h)
  have b := Re.abs h (hk.trans (by norm_num))
  have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have k1 := mul_le_mul_of_nonneg_right hk (abs_nonneg z)
  have t := abs_sub_abs_le_abs_sub v z
  have h' : |v - z| ≤ k / 2 ^ 53 * |z| + s := h
  unfold Re
  rw [show (k + 1 + 1 / 2 ^ 48) / 2 ^ 53 * |z| = k / 2 ^ 53 * |z| + 1 / 2 ^ 53 * |z| + 1 / 2 ^ 101 * |z| by ring]
  have q : k / 2 ^ 53 * |z| = 1 / 2 ^ 53 * (k * |z|) := by ring
  rw [q] at h' ⊢
  have a' : |r - z| ≤ 1 / 2 ^ 53 * |v| + η + (1 / 2 ^ 53 * (k * |z|) + s) := a.trans (by rw [q])
  have v1 := mul_le_mul_of_nonneg_left (show |v| ≤ |z| + (1 / 2 ^ 53 * (k * |z|) + s) by linarith only [t, h']) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have z0 := abs_nonneg z
  norm_num at a' v1 k1 ⊢
  linarith only [a', v1, k1, hs, z0]

/-- A product, the second factor relatively. -/
theorem Re.mul (h : Re k s v z) (g : Re j 0 w y) (h0 : 0 ≤ k) (hk : k ≤ 16) (j0 : 0 ≤ j) (hj : j ≤ 16) (hs : 0 ≤ s) :
    Re (k + j + 1 / 2 ^ 44) (2 * s * |y|) (v * w) (z * y) := by
  have h' : |v - z| ≤ k / 2 ^ 53 * |z| + s := h
  have g' : |w - y| ≤ j / 2 ^ 53 * |y| + 0 := g
  rw [add_zero] at g'
  have z0 := abs_nonneg z
  have y0 := abs_nonneg y
  have a1 : |(v - z) * (w - y)| ≤ (k / 2 ^ 53 * |z| + s) * (j / 2 ^ 53 * |y|) := by rw [abs_mul]; exact mul_le_mul h' g' (abs_nonneg _) (by positivity)
  have a2 : |(v - z) * y| ≤ (k / 2 ^ 53 * |z| + s) * |y| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h' y0
  have a3 : |z * (w - y)| ≤ |z| * (j / 2 ^ 53 * |y|) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left g' z0
  have t := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)
  unfold Re
  rw [show v * w - z * y = (v - z) * (w - y) + (v - z) * y + z * (w - y) by ring]
  refine t.trans ?_
  rw [abs_mul]
  have zy : 0 ≤ |z| * |y| := by positivity
  have sy : 0 ≤ s * |y| := by positivity
  have kj : k * j ≤ 256 := (mul_le_mul hk hj j0 (by norm_num)).trans (by norm_num)
  have b1 := mul_le_mul_of_nonneg_right kj zy
  have b2 := mul_le_mul_of_nonneg_right hj sy
  rw [show (k / 2 ^ 53 * |z| + s) * (j / 2 ^ 53 * |y|) + (k / 2 ^ 53 * |z| + s) * |y| + |z| * (j / 2 ^ 53 * |y|) =
    1 / 2 ^ 106 * (k * j * (|z| * |y|)) + 1 / 2 ^ 53 * (j * (s * |y|)) + (k + j) / 2 ^ 53 * (|z| * |y|) + s * |y| by ring,
    show (k + j + 1 / 2 ^ 44) / 2 ^ 53 * (|z| * |y|) + 2 * s * |y| = (k + j) / 2 ^ 53 * (|z| * |y|) + 1 / 2 ^ 97 * (|z| * |y|) + 2 * (s * |y|) by ring]
  norm_num at b1 b2 ⊢
  linarith only [b1, b2, zy, sy]

/-- The inverse. -/
theorem Re.inv (g : Re j 0 w y) (j0 : 0 ≤ j) (hj : j ≤ 16) (y0 : 0 < y) : 0 < w ∧ Re (j + 1 / 2 ^ 44) 0 w⁻¹ y⁻¹ := by
  have g' : |w - y| ≤ j / 2 ^ 53 * |y| + 0 := g
  rw [add_zero, abs_of_pos y0] at g'
  have q := mul_le_mul_of_nonneg_right hj y0.le
  have e : j / 2 ^ 53 * y = 1 / 2 ^ 53 * (j * y) := by ring
  have w1 : (1 - 1 / 2 ^ 49) * y ≤ w := by
    have := (abs_le.1 g').1
    rw [e] at this; norm_num at this q ⊢; linarith only [this, q]
  have w0 : 0 < w := lt_of_lt_of_le (by norm_num; exact y0) w1
  refine ⟨w0, ?_⟩
  unfold Re
  rw [add_zero, abs_of_pos (inv_pos.2 y0), show w⁻¹ - y⁻¹ = -(w - y) / (w * y) by field_simp; ring, abs_div, abs_neg, abs_of_pos (mul_pos w0 y0),
    div_le_iff₀ (mul_pos w0 y0), show (j + 1 / 2 ^ 44) / 2 ^ 53 * y⁻¹ * (w * y) = (j + 1 / 2 ^ 44) / 2 ^ 53 * w by field_simp]
  refine g'.trans ?_
  have := mul_le_mul_of_nonneg_left w1 (show 0 ≤ (j + 1 / 2 ^ 44) / 2 ^ 53 by positivity)
  refine le_trans ?_ this
  rw [e, show (j + 1 / 2 ^ 44) / 2 ^ 53 * ((1 - 1 / 2 ^ 49) * y) = 1 / 2 ^ 53 * (j * y) - 1 / 2 ^ 102 * (j * y) + (1 / 2 ^ 97 - 1 / 2 ^ 146) * y by ring]
  norm_num at q ⊢; linarith only [q, y0]

/-- A quotient by a relatively known number. -/
theorem Re.div (h : Re k s v z) (g : Re j 0 w y) (h0 : 0 ≤ k) (hk : k ≤ 16) (j0 : 0 ≤ j) (hj : j ≤ 15) (hs : 0 ≤ s) (y0 : 0 < y) :
    Re (k + j + 1 / 2 ^ 43) (2 * s / y) (v / w) (z / y) := by
  have i := (Re.inv g j0 (hj.trans (by norm_num)) y0).2
  have m := Re.mul h i h0 hk (by positivity) (by norm_num; linarith only [hj]) hs
  rw [abs_of_pos (inv_pos.2 y0)] at m
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  exact m.mono (by norm_num; linarith only) le_rfl

/-- A sum of numbers of one sign. -/
theorem Re.add (h : Re k s v z) (g : Re k t w y) (z0 : 0 ≤ z) (y0 : 0 ≤ y) : Re k (s + t) (v + w) (z + y) := by
  have h' : |v - z| ≤ k / 2 ^ 53 * |z| + s := h
  have g' : |w - y| ≤ k / 2 ^ 53 * |y| + t := g
  unfold Re
  rw [abs_of_nonneg (add_nonneg z0 y0), show v + w - (z + y) = v - z + (w - y) by ring]
  rw [abs_of_nonneg z0] at h'
  rw [abs_of_nonneg y0] at g'
  exact ((abs_add_le _ _).trans (add_le_add h' g')).trans (le_of_eq (by ring))

/-- The head of a normalized exact pair. -/
theorem Re.hd {p : Pair} {X : ℝ} (h : Dw 0 p X) (n : Nm p) : Re (1 + 1 / 2 ^ 40) 0 (val p.1) X := by
  have e := h.err
  rw [zero_div, zero_mul] at e
  have e' : val p.1 + val p.2 = X := by have := abs_nonpos_iff.1 e; linarith only [this]
  have n' : |val p.2| ≤ |val p.1| / 2 ^ 53 := n
  unfold Re
  rw [add_zero, show val p.1 - X = -val p.2 by rw [← e']; ring, abs_neg]
  have t := abs_sub_abs_le_abs_sub (val p.1) (val p.1 + val p.2)
  rw [show val p.1 - (val p.1 + val p.2) = -val p.2 by ring, abs_neg, e'] at t
  have x0 := abs_nonneg X
  norm_num at n' ⊢; linarith only [n', t, x0]

theorem Re.fin {f : ℝ} (h : Re k s v z) (hk : k ≤ 16) (hz : |z| ≤ f) (hs : s ≤ 1) (hf : f ≤ 2 ^ 999) : |v| ≤ 2 ^ 1000 := by
  have t := Re.abs h (hk.trans (by norm_num))
  have e : (2 : ℝ) ^ 1000 = 2 * 2 ^ 999 := by norm_num
  have e2 : (8 : ℝ) ≤ 2 ^ 999 := by norm_num
  rw [e]
  generalize (2 : ℝ) ^ 999 = M at *
  norm_num at t; linarith only [t, hz, hs, hf, e2, abs_nonneg z]

theorem u_eta (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1075 := by
  have h := roundAt_err z
  rw [show u = 1 / 2 ^ 53 by rw [u_eq]; norm_num, show η = 1 / 2 ^ 1075 by unfold η; norm_num] at h
  exact h

theorem op_quo {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (y0 : val y ≠ 0) (h : |val x / val y| ≤ 2 ^ 1000) :
    Fin64 (x / y) ∧ |val (x / y) - val x / val y| ≤ 1 / 2 ^ 53 * |val x / val y| + 1 / 2 ^ 1075 := by
  have f := div_fin fx fy y0 (h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  exact ⟨f, by rw [div_val fy f]; exact u_eta _⟩

end Mathri.Special.BetaincReg.F64
