/-
Halvings of a tangent in a pair (`tHalf_pr`), for `Mathri.Special.F64.EllHalf`.
-/
module

public import Mathri.Special.F64.EllPoly
public import Mathri.Special.F64.DqDiv
public import Mathri.Special.F64.EllFast
public import Mathri.Special.F64.EllStep
public import Mathri.Special.Real.EllGaussRatio
import Mathri.Special.F64.Plain
import Mathri.Real.Atan
import Mathri.Real.ArcTiny
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real _root_.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1`. -/
def pOne : Pair := (d64 0x3ff0000000000000, d64 0)

/-- `t/(1 + √(1 + t²))`, normalised. -/
def tHalf (b : Bool) (t : Pair) : Pair :=
  let q := pDiv b t (pAd2 pOne (pSqrt b (pAd2 pOne (pMul b t t))))
  pF2 q.1 q.2

/-- `8·arctan t`. -/
def at8 (b : Bool) (t : Pair) : Pair :=
  let z := t.1 * t.1
  let e := d64 0x4020000000000000
  pF2 (e * t.1) (pFm b (d64 0x4010000000000000 * t.1 * z) (alF b z) (e * t.2))

/-- The angle of the last state. -/
def thP (b : Bool) (s : Pair) (a U C : Pair) : Pair :=
  let q := pDiv b (pMul b a s) (pAd2 U C)
  at8 b (tHalf b (tHalf b (pF2 q.1 q.2)))

variable {K t X : ℝ} {p q : Pair} {n : ℕ}

theorem pOne_pr : Pr 0 0 pOne 1 := by
  obtain ⟨fo, vo⟩ := dq_one_ok
  have fz : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (show decodes 0 0 = true by decide +kernel); exact ⟨this.1, by rw [this.2]; norm_num⟩
  refine ⟨fo, fz.1, by norm_num, by norm_num, ?_, ?_⟩ <;> simp only [pOne, vo, fz.2, abs_zero, add_zero, sub_self] <;> positivity

/-- A quotient normalised. -/
theorem Pr.nrm (h : Pr K n p X) (hK : K ≤ 2 ^ 40) (hn : n ≤ 190) : Prn K n (pF2 p.1 p.2) X :=
  pr_f2 h.fh h.fl h.lo h.hi ((h.head (hK.trans (by norm_num))).trans (mul_le_mul_of_nonneg_right (by norm_num) h.pos.le))
    (h.ln.trans (mul_le_mul_of_nonneg_right (by norm_num) h.pos.le)) h.err (hK.trans (by norm_num)) (by omega)

/-- **A halving.** -/
theorem tHalf_pr (b : Bool) (h : Prn K n p t) (K0 : 0 ≤ K) (hK : K ≤ 2 ^ 30) (hn : n ≤ 90) (t1 : t ≤ 1) :
    Prn (4 * K + 200) (n + 2) (tHalf b p) (t / (1 + √(1 + t ^ 2))) := by
  have t0 := h.pos
  have R1 : 1 ≤ √(1 + t ^ 2) := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg t])
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ t0.le t1
  have R2 : √(1 + t ^ 2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith only [t2])
  have b30 : (2 : ℝ) ^ 30 * 8 + 1000 ≤ 2 ^ 40 := by norm_num
  have m := h.toPr.mul b h.toPr K0 K0 (hK.trans (by norm_num)) (hK.trans (by norm_num)) (by omega) (by rw [← sq]; linarith only [t2])
  rw [← sq] at m
  have s := (pOne_pr.mono (k' := K + K + 32) (n' := 0) (by linarith only [K0]) le_rfl).ad2 m.toPr (by linarith only [hK, b30, K0]) (by norm_num) (by linarith only [t2])
  have r := s.toPr.sqrt b (n := 0) (by linarith only [K0]) (by linarith only [hK, b30, K0]) (by norm_num)
  have d := (pOne_pr.mono (k' := (K + K + 32 + 2) / 2 + 32) (n' := 0) (by linarith only [K0]) le_rfl).ad2 r (by linarith only [hK, b30, K0]) (by norm_num) (by linarith only [R2])
  have q := Pr.div b h d K0 (by linarith only [K0]) (hK.trans (by norm_num)) (by linarith only [hK, b30, K0]) (by omega) (by norm_num) (by
    rw [div_le_iff₀ (by linarith only [R1])]; linarith only [t1, R1])
  have lo : 1 / 2 ^ (n + 2) ≤ t / (1 + √(1 + t ^ 2)) := by
    rw [le_div_iff₀ (by linarith only [R1]), pow_add]
    have := mul_le_mul_of_nonneg_left (show 1 + √(1 + t ^ 2) ≤ 4 by linarith only [R2]) (show (0 : ℝ) ≤ 1 / (2 ^ n * 2 ^ 2) by positivity)
    refine this.trans (le_trans (le_of_eq ?_) h.lo)
    field_simp; norm_num
  have := q.nrm (by linarith only [hK, b30, K0]) (by omega)
  exact ⟨⟨this.fh, this.fl, lo, this.hi, this.ln, this.err.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [K0]) (by positivity)) this.pos.le)⟩, this.nm⟩

/-- The size after a halving. -/
theorem half_le {t c : ℝ} (t0 : 0 ≤ t) (c0 : 0 < c) (h : t * (1 - c ^ 2) ≤ 2 * c) : t / (1 + √(1 + t ^ 2)) ≤ c := by
  have R : t / c - 1 ≤ √(1 + t ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (t / c - 1) ^ 2 - (1 + t ^ 2) = t / c ^ 2 * (t * (1 - c ^ 2) - 2 * c) := by field_simp; ring
    have q := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t / c ^ 2 by positivity) (sub_nonpos.2 h)
    linarith only [this, q]
  have := Real.sqrt_nonneg (1 + t ^ 2)
  rw [div_le_iff₀ (by linarith only [this])]
  have := mul_le_mul_of_nonneg_left R c0.le
  rw [mul_sub, mul_div_cancel₀ _ c0.ne'] at this
  linarith only [this]

end Mathri.Special.F64
