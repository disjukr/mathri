/-
The errors of the kernel of the directed modes (`Mathri.Complex.Asin.F64.AnyMode.Fn`), in units of
`2^-52` of the value: the roots `h₁`, `h₂` are within `2 + t²` units, `t = p/h`, the sums `a`, `c`
under `√` within `3.02`, and `M`, `T` within `6.6`, in any mode.
-/
module

public import Mathri.Complex.Asin.Bounds
public import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Asin.F64.AnyMode

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val OnGrid)
open Hypot (norm)

/-- One unit: the relative error of a directed operation. -/
noncomputable def ud : ℝ := 2 ^ (-52 : ℤ)

theorem ud_val : ud = 1 / 4503599627370496 := by unfold ud; norm_num

theorem ud_pos : 0 < ud := by unfold ud; positivity

/-- `w` is finite and within `k` units of `v`. -/
structure K (w : Binary64) (v k : ℝ) : Prop where
  fin : Fin64 w
  err : |val w - v| ≤ k * (ud * v)
  nn : 0 ≤ v

/-- A magnitude at which the operations keep their relative errors. -/
def Mid (v : ℝ) : Prop := 1 / 2 ^ 990 ≤ v ∧ v ≤ 2 ^ 1010

theorem K.mono {w : Binary64} {v k l : ℝ} (h : K w v k) (hkl : k ≤ l) : K w v l :=
  ⟨h.fin, h.err.trans (mul_le_mul_of_nonneg_right hkl (mul_nonneg ud_pos.le h.nn)), h.nn⟩

private theorem two_u : 2 * F64.u = ud := by unfold F64.u ud; norm_num

theorem big_le : (2 : ℝ) ^ 1011 ≤ 2 ^ (1023 : ℤ) := by
  have u0 : 0 < ud := ud_pos
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_ofNat 2 1023]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- The size of a computed operand's result: twice the value is enough. -/
private theorem size {z v k : ℝ} (hz : |z - v| ≤ k * (ud * v)) (hk : k ≤ 20) (hv : 0 ≤ v) :
    |z| ≤ v * (1 + 20 * ud) := by
  have u0 : 0 < ud := ud_pos
  have h1 := mul_le_mul_of_nonneg_right hk (mul_nonneg (show (0 : ℝ) ≤ ud from ud_pos.le) hv)
  obtain ⟨a, b⟩ := abs_le.1 (hz.trans h1)
  have h3 : 0 ≤ v * (1 - 20 * ud) := mul_nonneg hv (by rw [ud_val]; norm_num)
  rw [abs_le]
  constructor <;> linarith only [a, b, h3, hv]

theorem fits {z v k : ℝ} (hz : |z - v| ≤ k * (ud * v)) (hk : k ≤ 20) (hv : 0 ≤ v)
    (hi : v ≤ 2 ^ 1010) : |z| ≤ 2 ^ (1023 : ℤ) := by
  have u0 : 0 < ud := ud_pos
  refine (size hz hk hv).trans (le_trans ?_ big_le)
  rw [pow_succ (2 : ℝ) 1010]
  refine mul_le_mul hi (by rw [ud_val]; norm_num) ?_ (by positivity)
  have : (0 : ℝ) ≤ ud := by positivity
  linarith only [this]

/-- A rounding of `z`, itself within `k` units of `v`. -/
theorem rnd {w : Binary64} {z v k : ℝ} (hf : Fin64 w)
    (hw : |val w - z| ≤ 2 * F64.u * |z| + 2 * F64.η) (hz : |z - v| ≤ k * (ud * v)) (hk : k ≤ 20)
    (hv : 1 / 2 ^ 990 ≤ v) : K w v (k + 1 + 1 / 2 ^ 20) := by
  have u0 : 0 < ud := ud_pos
  have v0 : 0 ≤ v := le_trans (by positivity) hv
  refine ⟨hf, ?_, v0⟩
  rw [two_u] at hw
  have s := mul_le_mul_of_nonneg_left (size hz hk v0) (show (0 : ℝ) ≤ ud from ud_pos.le)
  have t := abs_sub_le (val w) z v
  have small : ud * (20 * ud) ≤ 1 / 2 ^ 21 * ud := by rw [ud_val]; norm_num
  have s2 := mul_le_mul_of_nonneg_right small v0
  have e3 : 2 * F64.η ≤ 1 / 2 ^ 21 * (ud * v) := by
    have : 2 * F64.η ≤ 1 / 2 ^ 21 * (ud * (1 / 2 ^ 990)) := by
      have e : 2 * F64.η = 1 / 2 ^ 1074 := by
        unfold F64.η
        rw [show (-1075 : ℤ) = -(1075 : ℕ) by norm_num, zpow_neg, zpow_natCast,
          show (2 : ℝ) ^ 1075 = 2 * 2 ^ 1074 from pow_succ' 2 1074, mul_inv, one_div, ← mul_assoc,
          mul_inv_cancel₀ (two_ne_zero), one_mul]
      have e4 : (1 : ℝ) / 2 ^ 21 * (ud * (1 / 2 ^ 990)) = 1 / 2 ^ 1063 := by
        have : ud = 1 / 2 ^ 52 := by
          unfold ud
          rw [show (-52 : ℤ) = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
        rw [this, one_div_mul_one_div, one_div_mul_one_div, ← pow_add, ← pow_add]
      rw [e, e4]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)
  have e5 : (k + 1 + 1 / 2 ^ 20) * (ud * v) = k * (ud * v) + ud * v + 1 / 2 ^ 20 * (ud * v) := by
    ring
  rw [e5]
  have e6 : ud * (v * (1 + 20 * ud)) = ud * v + ud * (20 * ud) * v := by ring
  have e7 : (1 : ℝ) / 2 ^ 21 * ud * v = 1 / 2 ^ 21 * (ud * v) := by ring
  have e8 : (1 : ℝ) / 2 ^ 20 * (ud * v) = 1 / 2 ^ 21 * (ud * v) + 1 / 2 ^ 21 * (ud * v) := by ring
  rw [e6] at s
  rw [e7] at s2
  rw [e8]
  linarith only [hw, hz, s, t, s2, e3]

variable (m : Mode) {a b : Binary64} {x y j k : ℝ}

theorem K.of_val {w : Binary64} (h : Fin64 w) (h0 : 0 ≤ val w) : K w (val w) 0 :=
  ⟨h, by simp, h0⟩

theorem K.mul (ha : K a x j) (hb : K b y k) (j0 : 0 ≤ j) (hj : j ≤ 8) (k0 : 0 ≤ k) (hk : k ≤ 8)
    (hv : Mid (x * y)) : K (ExecFloat.Binary.mul a b m) (x * y) (j + k + 1 + 1 / 2 ^ 19) := by
  have u0 : 0 < ud := ud_pos
  have hz : |val a * val b - x * y| ≤ (j + k + 1 / 2 ^ 20) * (ud * (x * y)) := by
    have e : val a * val b - x * y =
        (val a - x) * y + x * (val b - y) + (val a - x) * (val b - y) := by ring
    have h1 := mul_le_mul_of_nonneg_right ha.err hb.nn
    have h2 := mul_le_mul_of_nonneg_left hb.err ha.nn
    have h3 := mul_le_mul ha.err hb.err (abs_nonneg _)
      (mul_nonneg j0 (mul_nonneg ud_pos.le ha.nn))
    have h4 : j * k * ud ≤ 1 / 2 ^ 20 := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hj hk k0 (by norm_num)) (by positivity)) ?_
      rw [ud_val]; norm_num
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (show (0 : ℝ) ≤ ud from ud_pos.le)
      (mul_nonneg ha.nn hb.nn))
    have e2 : j * (ud * x) * (k * (ud * y)) = j * k * ud * (ud * (x * y)) := by ring
    rw [e2] at h3
    have t1 := abs_add_le ((val a - x) * y + x * (val b - y)) ((val a - x) * (val b - y))
    have t2 := abs_add_le ((val a - x) * y) (x * (val b - y))
    rw [abs_mul, abs_of_nonneg hb.nn, abs_mul x, abs_of_nonneg ha.nn] at t2
    rw [abs_mul (val a - x)] at t1
    rw [e]
    have e3 : (j + k + 1 / 2 ^ 20) * (ud * (x * y)) = j * (ud * x) * y + x * (k * (ud * y)) +
        1 / 2 ^ 20 * (ud * (x * y)) := by ring
    rw [e3]
    linarith only [t1, t2, h1, h2, h3, h5]
  have hjk : j + k + 1 / 2 ^ 20 ≤ 20 := by
    have : (1 : ℝ) / 2 ^ 20 ≤ 1 := by norm_num
    linarith only [this, hj, hk]
  obtain ⟨f, e⟩ := F64.mulM_err m ha.fin hb.fin (fits hz hjk (mul_nonneg ha.nn hb.nn) hv.2)
  have r := rnd f e hz hjk hv.1
  exact r.mono (by
    have : (1 : ℝ) / 2 ^ 20 + 1 / 2 ^ 20 = 1 / 2 ^ 19 := by norm_num
    linarith only [this])

theorem K.add (ha : K a x k) (hb : K b y k) (hk : k ≤ 8) (hv : Mid (x + y)) :
    K (ExecFloat.Binary.add a b m) (x + y) (k + 1 + 1 / 2 ^ 20) := by
  have u0 : 0 < ud := ud_pos
  have hz : |val a + val b - (x + y)| ≤ k * (ud * (x + y)) := by
    have e : val a + val b - (x + y) = (val a - x) + (val b - y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e2 : k * (ud * (x + y)) = k * (ud * x) + k * (ud * y) := by ring
    rw [e2]
    exact add_le_add ha.err hb.err
  have hk' : k ≤ 20 := hk.trans (by norm_num)
  obtain ⟨f, e⟩ := F64.addM_err m ha.fin hb.fin (fits hz hk' (add_nonneg ha.nn hb.nn) hv.2)
  exact rnd f e hz hk' hv.1

/-- The error of a quotient, without the rounding. -/
theorem quot_err {p q : ℝ} (ha : |p - x| ≤ j * (ud * x)) (hb : |q - y| ≤ k * (ud * y))
    (j0 : 0 ≤ j) (hj : j ≤ 8) (k0 : 0 ≤ k) (hk : k ≤ 8) (x0 : 0 ≤ x) (y0 : 0 < y) :
    q ≠ 0 ∧ |p / q - x / y| ≤ (j + k + 1 / 2 ^ 20) * (ud * (x / y)) := by
  have u0 : 0 < ud := ud_pos
  have ku : k * ud ≤ 8 * ud := mul_le_mul_of_nonneg_right hk (by positivity)
  have q1 : y * (1 - k * ud) ≤ q := by
    have := (abs_le.1 hb).1
    linarith only [this]
  have q0 : 0 < q := lt_of_lt_of_le (mul_pos y0 (by
    have : 8 * ud < 1 := by rw [ud_val]; norm_num
    linarith only [this, ku])) q1
  refine ⟨q0.ne', ?_⟩
  have e : p / q - x / y = ((p - x) * y - x * (q - y)) / (q * y) := by
    have := q0.ne'; have := y0.ne'; field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos q0 y0), div_le_iff₀ (mul_pos q0 y0)]
  have h1 := mul_le_mul_of_nonneg_right ha y0.le
  have h2 := mul_le_mul_of_nonneg_left hb x0
  have t := abs_sub ((p - x) * y) (x * (q - y))
  rw [abs_mul, abs_of_pos y0, abs_mul x, abs_of_nonneg x0] at t
  have key : j + k ≤ (j + k + 1 / 2 ^ 20) * (1 - k * ud) := by
    have h3 : (j + k + 1 / 2 ^ 20) * (k * ud) ≤ 17 * (8 * ud) := by
      refine mul_le_mul ?_ ku (mul_nonneg k0 (by positivity)) (by norm_num)
      have : (1 : ℝ) / 2 ^ 20 ≤ 1 := by norm_num
      linarith only [this, hj, hk]
    have h4 : 17 * (8 * ud) ≤ 1 / 2 ^ 20 := by rw [ud_val]; norm_num
    linarith only [h3, h4]
  have h5 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ (j + k + 1 / 2 ^ 20) * (ud * (x / y)) * y by
    have : (0 : ℝ) ≤ j + k + 1 / 2 ^ 20 := by positivity
    have := div_nonneg x0 y0.le
    positivity)
  have h6 := mul_le_mul_of_nonneg_right key (show (0 : ℝ) ≤ ud * (x * y) by positivity)
  have e1 : (j + k + 1 / 2 ^ 20) * (ud * (x / y)) * y * (y * (1 - k * ud)) =
      (j + k + 1 / 2 ^ 20) * (1 - k * ud) * (ud * (x * y)) := by
    have := y0.ne'; field_simp
  have e2 : (j + k + 1 / 2 ^ 20) * (ud * (x / y)) * (q * y) =
      (j + k + 1 / 2 ^ 20) * (ud * (x / y)) * y * q := by ring
  have e3 : j * (ud * x) * y + x * (k * (ud * y)) = (j + k) * (ud * (x * y)) := by ring
  rw [e2]
  rw [e1] at h5
  linarith only [t, h1, h2, h5, h6, e3]

theorem K.div (ha : K a x j) (hb : K b y k) (j0 : 0 ≤ j) (hj : j ≤ 8) (k0 : 0 ≤ k) (hk : k ≤ 8)
    (y0 : 0 < y) (hv : Mid (x / y)) :
    K (ExecFloat.Binary.div a b m) (x / y) (j + k + 1 + 1 / 2 ^ 19) := by
  have u0 : 0 < ud := ud_pos
  obtain ⟨q0, hz⟩ := quot_err ha.err hb.err j0 hj k0 hk ha.nn y0
  have hjk : j + k + 1 / 2 ^ 20 ≤ 20 := by
    have : (1 : ℝ) / 2 ^ 20 ≤ 1 := by norm_num
    linarith only [this, hj, hk]
  obtain ⟨f, e⟩ := F64.divM_err m ha.fin hb.fin q0
    (fits hz hjk (div_nonneg ha.nn y0.le) hv.2)
  have r := rnd f e hz hjk hv.1
  exact r.mono (by
    have : (1 : ℝ) / 2 ^ 20 + 1 / 2 ^ 20 = 1 / 2 ^ 19 := by norm_num
    linarith only [this])

/-- The root of a value within `k` units is within `k/2`, before rounding. -/
theorem root_err {p v e : ℝ} (hp : |p - v| ≤ e) (he : e ≤ 40 * (ud * v)) (v0 : 0 < v) :
    0 ≤ p ∧ |√p - √v| ≤ (1 + 1 / 2 ^ 30) * (e / (2 * √v)) := by
  have u0 : 0 < ud := ud_pos
  have h40 : 40 * ud ≤ 1 / 2 ^ 40 := by rw [ud_val]; norm_num
  have h1 := mul_le_mul_of_nonneg_right h40 v0.le
  have e0 : 0 ≤ e := (abs_nonneg _).trans hp
  have hp2 : |p - v| ≤ 1 / 2 ^ 40 * v := hp.trans (he.trans (le_of_eq_of_le (by ring) h1))
  have p1 : v * (1 - 1 / 2 ^ 40) ≤ p := by
    have := (abs_le.1 hp2).1
    linarith only [this]
  have p0 : 0 ≤ p := le_trans (mul_nonneg v0.le (by norm_num)) p1
  refine ⟨p0, ?_⟩
  have sv := Real.sqrt_pos.2 v0
  have sp : √v * (1 - 1 / 2 ^ 40) ≤ √p := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt v0.le]
    exact le_trans (mul_le_mul_of_nonneg_left (by norm_num) v0.le) p1
  have d : |√p - √v| * (√p + √v) = |p - v| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg p) sv.le), ← abs_mul]
    congr 1
    linear_combination Real.sq_sqrt p0 - Real.sq_sqrt v0.le
  have s2 : 2 * √v * (1 - 1 / 2 ^ 41) ≤ √p + √v := by linarith only [sp]
  have h2 := mul_le_mul_of_nonneg_left s2 (abs_nonneg (√p - √v))
  rw [d] at h2
  have h3 := h2.trans hp
  have e1 : (1 + 1 / 2 ^ 30) * (e / (2 * √v)) = (1 + 1 / 2 ^ 30) * e / (2 * √v) := by ring
  rw [e1, le_div_iff₀ (by positivity)]
  have h4 : |√p - √v| * (2 * √v) * (1 - 1 / 2 ^ 41) ≤ e := le_of_eq_of_le (by ring) h3
  have c : (1 : ℝ) ≤ (1 + 1 / 2 ^ 30) * (1 - 1 / 2 ^ 41) := by norm_num
  have h5 := mul_le_mul_of_nonneg_left c
    (show (0 : ℝ) ≤ |√p - √v| * (2 * √v) by positivity)
  have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 30 by positivity)
  refine le_trans (le_of_eq_of_le (by ring) h5) (le_of_eq_of_le (by ring) h6)

theorem K.sqrt (ha : K a x k) (hk : k ≤ 8) (x0 : 0 < x) (hv : Mid (√x)) :
    K (ExecFloat.Binary.sqrt a m) (√x) (k / 2 + 1 + 1 / 2 ^ 19) := by
  have u0 : 0 < ud := ud_pos
  have he : k * (ud * x) ≤ 40 * (ud * x) :=
    mul_le_mul_of_nonneg_right (hk.trans (by norm_num)) (mul_nonneg (by positivity) x0.le)
  obtain ⟨p0, h⟩ := root_err ha.err he x0
  have sx := Real.sqrt_pos.2 x0
  have e1 : k * (ud * x) / (2 * √x) = k / 2 * (ud * √x) := by
    have := Real.mul_self_sqrt x0.le
    rw [div_eq_iff (by positivity)]
    linear_combination (-(k * ud)) * this
  rw [e1] at h
  have k0 : 0 ≤ k := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ha.err)
    (mul_pos (by positivity) x0)
  have hz : |√(val a) - √x| ≤ (k / 2 + 1 / 2 ^ 20) * (ud * √x) := by
    refine h.trans ?_
    have c : (1 + 1 / 2 ^ 30) * (k / 2) ≤ k / 2 + 1 / 2 ^ 20 := by
      have : (1 : ℝ) / 2 ^ 30 * 4 ≤ 1 / 2 ^ 20 := by norm_num
      have h2 := mul_le_mul_of_nonneg_left (show k / 2 ≤ 4 by linarith only [hk])
        (show (0 : ℝ) ≤ 1 / 2 ^ 30 by positivity)
      linarith only [this, h2]
    have := mul_le_mul_of_nonneg_right c (show 0 ≤ ud * √x by positivity)
    exact le_of_eq_of_le (by ring) this
  have hk' : k / 2 + 1 / 2 ^ 20 ≤ 20 := by
    have : (1 : ℝ) / 2 ^ 20 ≤ 1 := by norm_num
    linarith only [this, hk]
  obtain ⟨f, e⟩ := F64.sqrtM_err m ha.fin p0
  have r := rnd f e hz hk' hv.1
  exact r.mono (by
    have : (1 : ℝ) / 2 ^ 20 + 1 / 2 ^ 20 = 1 / 2 ^ 19 := by norm_num
    linarith only [this])

theorem onGrid_half {v : ℝ} (hv : OnGrid v) (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v * (1 / 2)|) :
    OnGrid (v * (1 / 2)) := by
  have u0 : 0 < ud := ud_pos
  obtain ⟨M, e, rfl, hM, he⟩ := hv
  have e2 : (M : ℝ) * 2 ^ e * (1 / 2) = M * 2 ^ (e - 1) := by
    rw [zpow_sub_one₀ (by norm_num), one_div, mul_assoc]
  refine ⟨M, e - 1, e2, hM, ?_⟩
  by_contra c
  rw [e2, abs_mul, abs_of_pos (F64.two_zpow_pos _), ← Int.cast_abs] at h
  have hM' : ((|M| : ℤ) : ℝ) < 2 ^ (53 : ℤ) := by exact_mod_cast hM
  have : ((|M| : ℤ) : ℝ) * 2 ^ (e - 1) < 2 ^ (-1000 : ℤ) := by
    refine (mul_lt_mul_of_pos_right hM' (F64.two_zpow_pos _)).trans_le ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact absurd h (not_le.2 this)

/-- Halving is exact. -/
theorem K.half {w c : Binary64} {v : ℝ} (h : K w v k) (hk : k ≤ 20) (hc : Fin64 c)
    (vc : val c = 1 / 2) (lo : 1 / 2 ^ 990 ≤ v) (hi : v ≤ 2 ^ 1010) :
    K (ExecFloat.Binary.mul w c m) (v * (1 / 2)) k := by
  have u0 : 0 < ud := ud_pos
  have v0 := h.nn
  have h1 := mul_le_mul_of_nonneg_right hk (mul_nonneg (show (0 : ℝ) ≤ ud from ud_pos.le) v0)
  have h2 : v * (1 / 2) ≤ val w := by
    have := (abs_le.1 (h.err.trans h1)).1
    have h3 : 0 ≤ v * (1 / 2 - 20 * ud) := mul_nonneg v0 (by rw [ud_val]; norm_num)
    linarith only [this, h3]
  have w0 : 0 ≤ val w := le_trans (mul_nonneg v0 (by norm_num)) h2
  have big : |val w * val c| ≤ 2 ^ (1023 : ℤ) := by
    have := fits h.err hk v0 hi
    rw [vc, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    have h5 := abs_nonneg (val w)
    generalize (2 : ℝ) ^ (1023 : ℤ) = top at this ⊢
    linarith only [h5, this]
  have low : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val w * (1 / 2)| := by
    rw [abs_of_nonneg (mul_nonneg w0 (by norm_num))]
    have e : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 := by
      rw [show (-1000 : ℤ) = -(1000 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
    have h4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 990 * (1 / 2) * (1 / 2) := by
      rw [one_div_mul_one_div, one_div_mul_one_div, ← pow_succ, ← pow_succ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    rw [e]
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    exact (mul_le_mul_of_nonneg_right lo (by norm_num)).trans h2
  obtain ⟨f, ev⟩ := F64.mulM_exact m h.fin hc big (by
    rw [vc]; exact onGrid_half (F64.onGrid_val h.fin) low)
  refine ⟨f, ?_, mul_nonneg v0 (by norm_num)⟩
  rw [ev, vc, ← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
  have := mul_le_mul_of_nonneg_right h.err (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  exact le_of_le_of_eq this (by ring)

end Mathri.Complex.Asin.F64.AnyMode
