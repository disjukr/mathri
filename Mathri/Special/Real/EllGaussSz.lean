/-
How small the quantities of a step of Gauss's transformation are when `b ≥ 5/11·a` already (`Mathri.Real.GMid`): `α` is
the mean, `d = (a - b)/2 ≤ 3/8·α`, and then `(α - β)/2`, `(U' - V')/2` and the correction of `C²` of the next step are
below `0.0366` and `0.0015` relatively. These bounds are what allows plain doubles there.
-/
module

public import Mathri.Special.Real.EllGaussSt
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real

variable {s c a b U V C : ℝ}

/-- `b` near `a`, and the start's `c ≤ C`. -/
structure GMid (s c a b U V C : ℝ) : Prop extends GSt s a b U V C where
  a1 : a ≤ 1
  hb : 5 / 11 * a ≤ b
  c0 : 0 ≤ c
  cC : c ≤ C
  n0 : 1 - 1 / 2 ^ 50 ≤ s ^ 2 + c ^ 2
  s1 : s ≤ 1 + 1 / 2 ^ 50
  s0' : 0 < s

/-- A bound of a square root by squares. -/
private theorem le_of_sq {x y : ℝ} (y0 : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := le_of_sq_le_sq h y0

theorem GMid.U_ge (h : GMid s c a b U V C) : (1 - 1 / 2 ^ 40) * a ≤ U := by
  refine le_of_sq h.U0.le ?_
  rw [h.hU]
  have a0 := h.a0
  have h1 : a ^ 2 * c ^ 2 ≤ C ^ 2 := by
    have q := pow_le_pow_left₀ h.c0 h.cC 2
    have : a ^ 2 ≤ 1 := pow_le_one₀ a0.le h.a1
    have := mul_le_mul_of_nonneg_right this (sq_nonneg c)
    linarith only [this, q]
  have h2 := mul_le_mul_of_nonneg_left h.n0 (sq_nonneg a)
  have h3 : (1 - 1 / 2 ^ 40 : ℝ) ^ 2 ≤ 1 - 1 / 2 ^ 50 := by norm_num
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg a)
  rw [mul_pow]; linarith only [h1, h2, h4]

theorem GMid.V_ge (h : GMid s c a b U V C) : (1 - 1 / 2 ^ 40) * b ≤ V := by
  refine le_of_sq h.V0.le ?_
  rw [h.hV]
  have b0 := h.b0
  have h1 : b ^ 2 * c ^ 2 ≤ C ^ 2 := by
    have q := pow_le_pow_left₀ h.c0 h.cC 2
    have : b ^ 2 ≤ 1 := pow_le_one₀ b0.le (h.ab.trans h.a1)
    have := mul_le_mul_of_nonneg_right this (sq_nonneg c)
    linarith only [this, q]
  have h2 := mul_le_mul_of_nonneg_left h.n0 (sq_nonneg b)
  have h3 : (1 - 1 / 2 ^ 40 : ℝ) ^ 2 ≤ 1 - 1 / 2 ^ 50 := by norm_num
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg b)
  rw [mul_pow]; linarith only [h1, h2, h4]

/-- The next state is as near. -/
theorem GMid.next (h : GMid s c a b U V C) : GMid s c ((a + b) / 2) √(a * b) ((U + V) / 2) (gV s a b U V C) (gC s a b U V C) := by
  have n := h.toGSt.next
  have a0 := h.a0
  have b0 := h.b0
  refine ⟨n, by linarith only [h.a1, h.ab], ?_, h.c0, h.cC.trans ?_, h.n0, h.s1, h.s0'⟩
  · have q : b ≤ √(a * b) := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_right h.ab b0.le)
    linarith only [q, h.hb, h.ab, a0, b0]
  · refine le_of_sq n.C0 ?_
    have A0 := h.A0; have B0 := h.B0
    rw [h.gC_sq, le_div_iff₀ (mul_pos A0 B0)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
    linarith only [sq_nonneg (U + a * s - (V + b * s))]

/-- `C'/a' ≤ C/b'`. -/
theorem GSt.C_ratio (h : GSt s a b U V C) : gC s a b U V C * √(a * b) ≤ C * ((a + b) / 2) := by
  have a0 := h.a0; have b0 := h.b0; have A0 := h.A0; have B0 := h.B0
  refine le_of_sq (by have := h.C0; positivity) ?_
  rw [mul_pow, mul_pow, h.gC_sq, Real.sq_sqrt (mul_nonneg a0.le b0.le), div_mul_eq_mul_div, div_le_iff₀ (mul_pos A0 B0)]
  -- `bA ≤ aB` and `aA ≥ bB`
  have vu : b * U ≤ a * V := by
    refine le_of_sq (mul_nonneg a0.le h.V0.le) ?_
    rw [mul_pow, mul_pow, h.hU, h.hV]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b0.le h.ab 2) (sq_nonneg C)
    linarith only [this]
  have uv : V ≤ U := by
    refine le_of_sq h.U0.le ?_
    rw [h.hU, h.hV]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b0.le h.ab 2) (sq_nonneg s)
    linarith only [this]
  have p1 : 0 ≤ a * (V + b * s) - b * (U + a * s) := by linarith only [vu]
  have p2 : 0 ≤ a * (U + a * s) - b * (V + b * s) := by
    have i1 := mul_le_mul h.ab uv h.V0.le a0.le
    have i2 := mul_le_mul_of_nonneg_right (mul_le_mul h.ab h.ab b0.le a0.le) h.s0
    linarith only [i1, i2]
  have p := mul_nonneg (sq_nonneg C) (mul_nonneg p1 p2)
  linarith only [p]

/-- **The sizes after the step.** -/
structure GTiny (s α β U V d f e : ℝ) : Prop where
  d0 : 0 ≤ d
  d1 : d ≤ 3 / 8 * α
  β2 : β ^ 2 = α ^ 2 - d ^ 2
  β1 : 927 / 1000 * α ≤ β
  U1 : (1 - 1 / 2 ^ 40) * α ≤ U
  V1 : 926 / 1000 * α ≤ V
  hf : f = (α - β) / 2
  f0 : 0 ≤ f
  f1 : f ≤ 365 / 10000 * α
  he : e = (U - V) / 2
  he' : e = d ^ 2 * s ^ 2 / (2 * (U + V))
  e0 : 0 ≤ e
  e1 : e ≤ 366 / 10000 * α * s ^ 2

theorem GMid.tiny (h : GMid s c a b U V C) :
    GTiny s ((a + b) / 2) √(a * b) ((U + V) / 2) (gV s a b U V C) ((a - b) / 2) (((a + b) / 2 - √(a * b)) / 2) (((U + V) / 2 - gV s a b U V C) / 2) := by
  have n := h.next
  have a0 := h.a0
  have b0 := h.b0
  have α0 : 0 < (a + b) / 2 := by linarith only [a0, b0]
  have sq := Real.sq_sqrt (mul_nonneg a0.le b0.le)
  have β2 : √(a * b) ^ 2 = ((a + b) / 2) ^ 2 - ((a - b) / 2) ^ 2 := by rw [sq]; ring
  have d0 : 0 ≤ (a - b) / 2 := by linarith only [h.ab]
  have d1 : (a - b) / 2 ≤ 3 / 8 * ((a + b) / 2) := by linarith only [h.hb]
  have d2 := pow_le_pow_left₀ d0 d1 2
  have β1 : 927 / 1000 * ((a + b) / 2) ≤ √(a * b) := by
    refine le_of_sq (Real.sqrt_nonneg _) ?_
    rw [β2]
    have := sq_nonneg ((a + b) / 2)
    linarith only [d2, this]
  have βα : √(a * b) ≤ (a + b) / 2 := by
    refine le_of_sq α0.le ?_
    rw [β2]; linarith only [sq_nonneg ((a - b) / 2)]
  have V1 : 926 / 1000 * ((a + b) / 2) ≤ gV s a b U V C := by
    have := n.V_ge
    linarith only [this, β1, α0]
  have U1 := n.U_ge
  have UV := n.toGSt.half_sub.2
  have e : ((U + V) / 2 - gV s a b U V C) / 2 = ((a - b) / 2) ^ 2 * s ^ 2 / (2 * ((U + V) / 2 + gV s a b U V C)) := by
    rw [UV, β2]; congr 1; ring
  have D0 : 0 < 2 * ((U + V) / 2 + gV s a b U V C) := by linarith only [n.U0, n.V0]
  have s2 : 0 ≤ s ^ 2 := sq_nonneg s
  refine ⟨d0, d1, β2, β1, U1, V1, rfl, by linarith only [βα], ?_, rfl, e, ?_, ?_⟩
  · have k : ((a + b) / 2 - √(a * b)) / 2 * (2 * ((a + b) / 2 + √(a * b))) = ((a - b) / 2) ^ 2 := by linear_combination -β2
    have k2 := mul_le_mul_of_nonneg_left (show 1927 / 1000 * ((a + b) / 2) ≤ (a + b) / 2 + √(a * b) by linarith only [β1])
      (show 0 ≤ (a + b) / 2 - √(a * b) by linarith only [βα])
    have k3 : ((a + b) / 2 - √(a * b)) * (1927 / 1000) * ((a + b) / 2) ≤ (9 / 64 * ((a + b) / 2)) * ((a + b) / 2) := by linarith only [k, k2, d2]
    have := le_of_mul_le_mul_right k3 α0
    linarith only [this, α0]
  · rw [e]; positivity
  · rw [e, div_le_iff₀ D0]
    have k1 := mul_le_mul_of_nonneg_right d2 s2
    have k2 := mul_le_mul_of_nonneg_left (show 1925 / 1000 * ((a + b) / 2) ≤ (U + V) / 2 + gV s a b U V C by linarith only [U1, V1, α0])
      (show 0 ≤ (a + b) / 2 * s ^ 2 by positivity)
    have k3 : 0 ≤ ((a + b) / 2) ^ 2 * s ^ 2 := by positivity
    linarith only [k1, k2, k3]

end Mathri.Real
