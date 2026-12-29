/-
`T/sin φ` of `ellint_3f` in binary64 (`tauB`): with `b² = |ν - 1|(1 - m/ν) sin²φ` and `D = Δ cos φ`, `arctan(b/D)/b` for `ν ≤ 1`
(`tauB_at`) and `log(1 + 2l(l + h)/|D² - b²|)/(2b)` for `ν > 1` (`tauB_lg`), `l ≤ h` the two of `b` and `D`. Both are computed, a select takes one.
`|D² - b²| = |w|(1 - m sin²φ/ν)`, `w = 1 - ν sin²φ`, of which `|w|` is not let below `2^-52 cos²φ`: the logarithm is finite next to the pole,
and does not depend on the sign of `w`.
-/
module

public import Mathri.Special.Real.EllPTau
public import Mathri.Special.Ellint3.F32.Log
public import Mathri.Special.Ellint3.F32.Step
import Mathri.F64.Abs
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The greater and the less. -/
def mx (x y : Binary64) : Binary64 := if x < y then y else x
def mn (x y : Binary64) : Binary64 := if x < y then x else y

/-- The argument of the logarithm, less 1: of `lo ≤ hi`, `c² = cc`, `w` and `p = 1 - m sin²φ/ν`. -/
def argL (hi lo cc w p : Binary64) : Binary64 :=
  d64 0x4000000000000000 * lo * (hi + lo) / (mx (ExecFloat.Binary.abs w) (d64 0x3cb0000000000000 * cc) * p)

def tauB (c D s2 n1 oN p : Binary64) : Binary64 :=
  let b := ExecFloat.Binary.sqrt ((ExecFloat.Binary.abs (n1 * oN) + d64 0x35f0000000000000) * s2)
  let E := D * c
  let a := atn (mn E b / mx E b)
  let cc := c * c
  (if d64 0 < n1 then d64 0x3fe0000000000000 * lg (argL (mx E b) (mn E b) cc (cc - n1 * s2) p)
    else if E < b then d64 0x3ff921fb54442d18 - a else a) / b

variable {k : ℝ} {n : ℕ} {x y : Binary64} {X Y : ℝ}

theorem mx_ap (k0 : 0 ≤ k) (hx : Ap k n x X) (hy : Ap k n y Y) : Ap k n (mx x y) (max X Y) ∧ (val (mx x y) = max (val x) (val y)) := by
  have v : val (mx x y) = max (val x) (val y) := by
    unfold mx; split_ifs with h <;> rw [lt_iff hx.fin hy.fin] at h
    · exact (max_eq_right h.le).symm
    · exact (max_eq_left (not_lt.1 h)).symm
  have f : Fin64 (mx x y) := by unfold mx; split_ifs <;> [exact hy.fin; exact hx.fin]
  refine ⟨⟨f, le_max_of_le_left hx.nn, ?_, max_le hx.hi hy.hi, ?_⟩, v⟩
  · rcases max_cases X Y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> [exact hx.lo; exact hy.lo]
  · rw [v]
    have a := abs_le.1 hx.err
    have b := abs_le.1 hy.err
    have K : 0 ≤ k / 2 ^ 52 := by positivity
    rcases le_total X Y with h | h
    · rw [max_eq_right h, abs_le]
      have := mul_le_mul_of_nonneg_left h K
      exact ⟨by linarith only [b.1, le_max_right (val x) (val y)], by
        refine sub_le_iff_le_add.2 (max_le ?_ (by linarith only [b.2])); linarith only [a.2, this, h]⟩
    · rw [max_eq_left h, abs_le]
      have := mul_le_mul_of_nonneg_left h K
      exact ⟨by linarith only [a.1, le_max_left (val x) (val y)], by
        refine sub_le_iff_le_add.2 (max_le (by linarith only [a.2]) ?_); linarith only [b.2, this, h]⟩

theorem mn_ap (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 20) (hx : Ap k n x X) (hy : Ap k n y Y) : Ap k n (mn x y) (min X Y) ∧ (val (mn x y) = min (val x) (val y)) := by
  have v : val (mn x y) = min (val x) (val y) := by
    unfold mn; split_ifs with h <;> rw [lt_iff hx.fin hy.fin] at h
    · exact (min_eq_left h.le).symm
    · exact (min_eq_right (not_lt.1 h)).symm
  have f : Fin64 (mn x y) := by unfold mn; split_ifs <;> [exact hx.fin; exact hy.fin]
  refine ⟨⟨f, le_min hx.nn hy.nn, ?_, (min_le_left _ _).trans hx.hi, ?_⟩, v⟩
  · rcases min_cases X Y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> [exact hx.lo; exact hy.lo]
  · rw [v]
    have a := abs_le.1 hx.err
    have b := abs_le.1 hy.err
    have K : 0 ≤ k / 2 ^ 52 := by positivity
    have K1 : k / 2 ^ 52 ≤ 1 := by norm_num at hk ⊢; linarith only [hk]
    rcases le_total X Y with h | h
    · rw [min_eq_left h, abs_le]
      have := mul_nonneg (sub_nonneg.2 K1) (sub_nonneg.2 h)
      exact ⟨by
        refine le_sub_iff_add_le.2 (le_min (by linarith only [a.1]) ?_); linarith only [b.1, this],
        by linarith only [a.2, min_le_left (val x) (val y)]⟩
    · rw [min_eq_right h, abs_le]
      have := mul_nonneg (sub_nonneg.2 K1) (sub_nonneg.2 h)
      exact ⟨by
        refine le_sub_iff_add_le.2 (le_min ?_ (by linarith only [b.1])); linarith only [a.1, this],
        by linarith only [b.2, min_le_right (val x) (val y)]⟩

/-- What the arguments approximate: `C = cos φ`, `Δ`, `σ = sin²φ`. -/
structure TIn (ν m σ C Δ : ℝ) (c D s2 n1 oN p : Binary64) : Prop where
  C0 : 0 < C
  hC : C ^ 2 = 1 - σ
  Δ0 : 0 < Δ
  hΔ : Δ ^ 2 = 1 - m * σ
  m0 : 0 ≤ m
  m1 : m ≤ 1
  s0 : 0 < σ
  hν : |ν| ≤ 2 ^ 128
  hc : Ap 1024 64 c C
  hD : Ap 4098 64 D Δ
  hs : Ap 2050 160 s2 σ
  h1 : Rp 1 130 n1 (ν - 1)
  hN : Ap 8 130 oN (1 - m / ν)
  hp : Ap 8192 140 p (1 - m / ν * σ)
  low : 1 / 2 ^ 74 ≤ Δ * C
  hN2 : 1 - m / ν ≤ 2
  hN3 : 1 / 2 ^ 30 ≤ 1 - m / ν
  hP : ν = 1 ∨ 1 / 2 ^ 50 ≤ |(ν - 1) * (1 - m / ν)|
  one : ν = 1 → 1 / 2 ^ 26 ≤ C

/-- `b`. -/
noncomputable def bR (ν m σ : ℝ) : ℝ := √(|(ν - 1) * (1 - m / ν)| * σ)

variable {ν m σ C Δ : ℝ} {c D s2 n1 oN p : Binary64}

theorem tiny_ap : Ap 0 160 (d64 0x35f0000000000000) (1 / 2 ^ 160) := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x35f0000000000000) (q := 1 / 2 ^ 160) (by decide +kernel)
  exact Ap.exact f (by rw [show val (d64 0x35f0000000000000) = val (ExecFloat.Binary.ofNatBits 0x35f0000000000000) from rfl, e]; push_cast; ring)
    (by positivity) (.inr le_rfl) (by norm_num)

theorem abs_apR (h : Rp k n x X) : Ap k n (ExecFloat.Binary.abs x) |X| :=
  ⟨abs_fin h.fin, abs_nonneg _, h.lo.imp_left fun e => by rw [e, abs_zero], h.hi, by
    rw [val_abs h.fin]; exact (abs_abs_sub_abs_le_abs_sub _ _).trans h.err⟩

/-- `b`, for `ν ≠ 1`. -/
theorem b_ap (h : TIn ν m σ C Δ c D s2 n1 oN p) (hne : ν ≠ 1) :
    Ap 1040 210 (ExecFloat.Binary.sqrt ((ExecFloat.Binary.abs (n1 * oN) + d64 0x35f0000000000000) * s2)) (bR ν m σ) := by
  have P := abs_apR ((h.h1.mul h.hN.rp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  have lo := h.hP.resolve_left hne
  unfold bR
  set K := |(ν - 1) * (1 - m / ν)|
  have t := (P.mono (by norm_num : (1 : ℝ) + 8 + 2 ≤ 11) le_rfl).add ((tiny_ap.mono (by norm_num : (0 : ℝ) ≤ 11) (by norm_num : 160 ≤ 130 + 130))) (by norm_num) (by norm_num)
  have t' : Ap 13 260 (ExecFloat.Binary.abs (n1 * oN) + d64 0x35f0000000000000) K := by
    refine ⟨t.fin, P.nn, P.lo, P.hi, ?_⟩
    have a := abs_le.1 t.err
    norm_num at a lo ⊢
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, lo]
  have q := t'.mul h.hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ((q.mono (le_refl _) (by norm_num : 260 + 160 ≤ 2 * 210)).sqrt (by norm_num) (by norm_num)).mono (by norm_num) le_rfl

theorem E_ap (h : TIn ν m σ C Δ c D s2 n1 oN p) : Ap 5124 128 (D * c) (Δ * C) :=
  (h.hD.mul h.hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)

end Mathri.Special.Ellint3.F32
