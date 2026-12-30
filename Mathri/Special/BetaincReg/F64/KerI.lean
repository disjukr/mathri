/-
The kernel's input with `A` at most `2^834` (`KIn`) and what all its paths start with: `l`, `R`, the scaled `y`, `S = l·y`, its logarithm and `1/l²` (`KIn.pre`).
-/
module

public import Mathri.Special.BetaincReg.F64.KerR
public import Mathri.Special.BetaincReg.F64.Front
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `R = 2·l·y/(1+x)`. -/
noncomputable def rR0 (A B X : ℝ) : ℝ := 2 * lm A B * (1 - X) / (1 + X)

/-- The input: `A = a`, or `a + 8` for two parameters below 8; `X` is `x`, `yx` is `2·y/(1+x)` rounded. -/
structure KIn (bo : Bool) (a B : Binary64) (ap y x : Pair) (yx : Binary64) (A X : ℝ) : Prop where
  fa : Fin64 a
  a0 : 0 < val a
  eA : A = val a + if bo then 8 else 0
  A8 : 8 ≤ A
  a8 : bo = true → val a ≤ 8
  yb : bo = true → 1 / 2 ^ 60 ≤ 1 - X
  A1 : A ≤ 2 ^ 834
  hap : Dw 0 ap A
  nap : Nm ap
  fB : Fin64 B
  B0 : 1 / 2 ^ 780 ≤ val B
  B8 : val B < 8
  hy : Dw 8 y (1 - X)
  ny : Nm y
  hx : Dw 8 x X
  nx : Nm x
  X0 : 1 / 2 ^ 1080 ≤ X
  Y0 : 1 / 2 ^ 1080 ≤ 1 - X
  yA : A ≤ 2 ^ 281 ∨ 1 / 2 ^ 885 ≤ 1 - X
  fyx : Fin64 yx
  hyx : |val yx - 2 * (1 - X) / (1 + X)| ≤ 1 / 2 ^ 40 * (2 * (1 - X) / (1 + X)) + 1 / 2 ^ 1000
  fR : Fin64 ((lamP ap B).1 * yx)
  hR : |val ((lamP ap B).1 * yx) - rR0 A (val B) X| ≤ 1 / 2 ^ 42 * rR0 A (val B) X + 1 / 2 ^ 700
  R1 : val ((lamP ap B).1 * yx) < 1500

/-- `y` is scaled. -/
def kt (R : Binary64) : Bool := decide (R < d64 0x1a70000000000000)

/-- What the paths start with. -/
structure KPre (b : Bool) (B : Binary64) (ap y : Pair) (R : Binary64) (A X : ℝ) : Prop where
  Y0 : 0 < 1 - X
  X0 : 0 < X
  B0 : 0 < val B
  hl : Dw 8 (lamP ap B) (lm A (val B))
  nl : Nm (lamP ap B)
  L7 : 15 / 2 ≤ lm A (val B)
  AL : A ≤ 16 / 15 * lm A (val B)
  LA : lm A (val B) ≤ A + 4
  aY : A * (1 - X) ≤ 1501
  lY : lm A (val B) * (1 - X) = rR0 A (val B) X * (1 + X) / 2
  R1 : rR0 A (val B) X ≤ 1501
  R0 : 0 < rR0 A (val B) X
  hy : Dw 8 (pSd y (w300 (kt R))) ((1 - X) * s300 (kt R))
  ny : Nm (pSd y (w300 (kt R)))
  y0 : 1 / 2 ^ 885 ≤ (1 - X) * s300 (kt R)
  y1 : (1 - X) * s300 (kt R) < 1
  ty : kt R = true → A * ((1 - X) * s300 (kt R)) ≤ 1 / 2 ^ 290
  tR : kt R = true → val R ≤ 1 / 2 ^ 600
  hS : Dw 32 (pMul b (lamP ap B) (pSd y (w300 (kt R)))) (lm A (val B) * ((1 - X) * s300 (kt R)))
  hlS : Da (1 / 2 ^ 70) (m300 (kt R) (lg2 b (pMul b (lamP ap B) (pSd y (w300 (kt R)))))) (Real.logb 2 (lm A (val B) * (1 - X)))
  lS : |Real.logb 2 (lm A (val B) * (1 - X))| ≤ 1200
  lS1 : Real.logb 2 (lm A (val B) * (1 - X)) ≤ 11

theorem KIn.pre (b : Bool) {bo : Bool} {a B : Binary64} {ap y x : Pair} {yx : Binary64} {A X : ℝ} (h : KIn bo a B ap y x yx A X) :
    KPre b B ap y ((lamP ap B).1 * yx) A X := by
  obtain ⟨R, eR⟩ : ∃ R, R = (lamP ap B).1 * yx := ⟨_, rfl⟩
  have fR := h.fR
  have hR := h.hR
  have R1 := h.R1
  rw [← eR] at fR hR R1 ⊢
  obtain ⟨r, er⟩ : ∃ r, r = rR0 A (val B) X := ⟨_, rfl⟩
  rw [← er] at hR
  have hR := abs_le.1 hR
  have p1080 : (0 : ℝ) < 1 / 2 ^ 1080 := by positivity
  have x0 : 0 < X := lt_of_lt_of_le p1080 h.X0
  have y0 : 0 < 1 - X := lt_of_lt_of_le p1080 h.Y0
  have b0 : 0 < val B := lt_of_lt_of_le (by positivity) h.B0
  obtain ⟨hl, nl⟩ := lamP_spec h.hap h.nap h.A8 (h.A1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h.fB (le_trans (by norm_num) h.B0) h.B8.le
  obtain ⟨L, eL⟩ : ∃ L, L = lm A (val B) := ⟨_, rfl⟩
  have eL' : L = A + (val B - 1) / 2 := eL
  have A8 := h.A8
  have B8 := h.B8
  have L7 : 15 / 2 ≤ L := by linarith only [eL', A8, b0]
  have AL : A ≤ 16 / 15 * L := by linarith only [eL', A8, b0]
  have LA : L ≤ A + 4 := by linarith only [eL', B8]
  have L0 : 0 < L := by linarith only [L7]
  have x1 : 0 < 1 + X := by linarith only [x0]
  have lY : L * (1 - X) = r * (1 + X) / 2 := by rw [er, rR0, ← eL]; field_simp
  have r0 : 0 < r := by rw [er, rR0, ← eL]; positivity
  have r2 : r ≤ 15001 / 10 := by linarith only [hR.1, R1, (by norm_num : (1 : ℝ) / 2 ^ 700 ≤ 1 / 100)]
  have r1 : r ≤ 1501 := by linarith only [r2]
  have rX := mul_pos r0 x0
  have rX1 := mul_le_mul_of_nonneg_left (by linarith only [y0] : X ≤ 1) r0.le
  have Lr : L * (1 - X) ≤ r := by linarith only [lY, rX1]
  have aY : A * (1 - X) ≤ 1501 := by linarith only [mul_le_mul_of_nonneg_right (by linarith only [eL', b0] : A ≤ L + 1 / 2) y0.le, Lr, r2, x0]
  have rL : r ≤ 2 * (L * (1 - X)) := by linarith only [lY, rX]
  -- the scaling
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x1a70000000000000) (q := 1 / 2 ^ 600) (by decide +kernel)
  push_cast at v1
  have lt := lt_iff fR f1
  rw [v1] at lt
  obtain ⟨t, et⟩ : ∃ t, t = kt R := ⟨_, rfl⟩
  have tT : t = true → val R < 1 / 2 ^ 600 := fun c => lt.1 (by rw [et] at c; exact of_decide_eq_true c)
  have tF : t = false → 1 / 2 ^ 600 ≤ val R := fun c => not_lt.1 fun k => by rw [et] at c; exact absurd (lt.2 k) (of_decide_eq_false c)
  have e700 : (1 : ℝ) / 2 ^ 600 = 2 ^ 100 * (1 / 2 ^ 700) := by norm_num
  have p700 : (0 : ℝ) < 1 / 2 ^ 700 := by positivity
  have s0 := s300_pos t
  have sT : t = true → s300 t = 2 ^ 300 := fun c => by rw [c]; simp [s300]
  have sF : t = false → s300 t = 1 := fun c => by rw [c]; simp [s300]
  have rT : t = true → r ≤ 2 * (1 / 2 ^ 600) := fun c => by linarith only [hR.1, tT c, e700, p700]
  have rF : t = false → 1 / 2 * (1 / 2 ^ 600) ≤ r := fun c => by linarith only [hR.2, tF c, e700, p700, r1]
  have hd := (Dw.head h.hy (by norm_num)).1
  rw [abs_of_pos y0] at hd
  obtain ⟨hy, ny⟩ := scU_spec t h.hy h.ny (by linarith only [hd, x0, (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 600), y0, (by norm_num : (2 : ℝ) ≤ 2 ^ 600)])
  have ty : t = true → A * ((1 - X) * s300 t) ≤ 1 / 2 ^ 290 := fun c => by
    rw [sT c]
    have k := mul_le_mul_of_nonneg_right AL y0.le
    have k2 : A * (1 - X) ≤ 4 * (1 / 2 ^ 600) := by linarith only [k, Lr, rT c, p700, e700]
    have := mul_le_mul_of_nonneg_right k2 (by positivity : (0 : ℝ) ≤ 2 ^ 300)
    have e : (4 : ℝ) * (1 / 2 ^ 600) * 2 ^ 300 ≤ 1 / 2 ^ 290 := by norm_num
    linarith only [this, e]
  have ylo : 1 / 2 ^ 885 ≤ (1 - X) * s300 t := by
    cases t with
    | true =>
      rw [sT rfl]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h.Y0 (by positivity))
      norm_num
    | false =>
      rw [sF rfl, mul_one]
      rcases h.yA with k | k
      · have a1 : L ≤ 2 ^ 282 := by linarith only [LA, k, (by norm_num : (4 : ℝ) ≤ 2 ^ 281)]
        have a2 := mul_le_mul_of_nonneg_right a1 y0.le
        have a3 : (1 : ℝ) / 2 ^ 885 * 2 ^ 282 * 4 ≤ 1 / 2 ^ 600 := by norm_num
        have a4 : 1 / 2 ^ 885 * 2 ^ 282 ≤ (1 - X) * 2 ^ 282 := by linarith only [a2, a3, rF rfl, rL]
        exact le_of_mul_le_mul_right a4 (by positivity)
      · exact k
  have yhi : (1 - X) * s300 t < 1 := by
    cases t with
    | true =>
      have k := ty rfl
      have p : 0 < (1 - X) * s300 true := mul_pos y0 s0
      have := mul_le_mul_of_nonneg_right A8 p.le
      linarith only [this, k, p, (by norm_num : (1 : ℝ) / 2 ^ 290 ≤ 1)]
    | false => rw [sF rfl, mul_one]; linarith only [x0]
  -- `S`
  have big : (2 : ℝ) ^ 834 * 16 ≤ 2 ^ 890 := by norm_num
  have o834 : (1 : ℝ) ≤ 2 ^ 834 := one_le_pow₀ (by norm_num)
  have o890 : (2000 : ℝ) ≤ 2 ^ 890 := by norm_num
  have rl : Rg L := ⟨by rw [abs_of_pos L0]; linarith only [L7, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1)], by rw [abs_of_pos L0]; linarith only [LA, h.A1, big, o834]⟩
  have yp : 0 < (1 - X) * s300 t := mul_pos y0 s0
  have ry : Rg ((1 - X) * s300 t) := ⟨by rw [abs_of_pos yp]; exact le_trans (by norm_num) ylo, by rw [abs_of_pos yp]; linarith only [yhi, o890]⟩
  have Sp : 0 < L * ((1 - X) * s300 t) := mul_pos L0 yp
  have rS : Rg (L * ((1 - X) * s300 t)) := by
    refine ⟨?_, ?_⟩ <;> rw [abs_of_pos Sp]
    · have := mul_le_mul_of_nonneg_right L7 yp.le
      have e : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 885 := by norm_num
      linarith only [this, ylo, e]
    · cases t with
      | true =>
        have k := ty rfl
        have := mul_le_mul_of_nonneg_right LA yp.le
        linarith only [this, k, yhi, o890, (by norm_num : (1 : ℝ) / 2 ^ 290 ≤ 1)]
      | false => rw [sF rfl, mul_one]; linarith only [Lr, r1, o890]
  obtain ⟨hS, nS⟩ := Dw.mul b hl hy (by norm_num) (by norm_num) (by rw [← eL]; exact rl) ry (by rw [← eL]; exact rS)
  rw [← eL] at hl hS
  have hS := hS.mono (by norm_num : (8 : ℝ) + 8 + 2 ≤ 32)
  obtain ⟨g1, g2⟩ := lg300_spec b t (X := L * (1 - X)) (by rw [mul_assoc]; exact hS) nS (mul_pos L0 y0) (by rw [mul_assoc]; exact rS) (by norm_num)
  rw [et] at hy ny ylo yhi ty hS g1
  refine ⟨y0, x0, b0, by rw [← eL]; exact hl, nl, by rw [← eL]; exact L7, by rw [← eL]; exact AL, by rw [← eL]; exact LA, aY, by rw [← eL, ← er]; exact lY,
    by rw [← er]; exact r1, by rw [← er]; exact r0, hy, ny, ylo, yhi, ty, fun c => (tT (et.trans c)).le, by rw [← eL]; exact hS, ?_, by rw [← eL]; exact g2, ?_⟩
  · rw [← eL]
    refine g1.mono ?_
    have : (if kt R then (900 : ℝ) else 0) ≤ 900 := by split_ifs <;> norm_num
    linarith only [this, g2]
  · rw [← eL]
    have k := Real.logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos L0 y0) (by linarith only [Lr, r1] : L * (1 - X) ≤ 2 ^ 11)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at k

end Mathri.Special.BetaincReg.F64
