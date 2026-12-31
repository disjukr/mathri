/-
A point `z ≤ 1/2` of at most 25 bits, and what is computed there first: `y = 1 - z`, `d = (a+b) z - a` and `s = z b + (a - z a)`, with both
products exact (`Zp.near`); the side (`Zp.side`).
-/
module

public import Mathri.Special.BetaincInv.F32.AtF
public import Mathri.Special.BetaincReg.F32.Mid
import Mathri.Special.BetaincReg.F32.Far
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.Special.BetaincReg.F32.Side
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-! ## Comparisons -/

theorem le_of_lt64 {x y : Binary64} (h : x < y) : x ≤ y :=
  ExecFloat.Binary.le_iff_compare_eq_lt_or_eq.2 (.inl (ExecFloat.Binary.lt_iff_compare_eq_lt.1 h))

/-- What is below a finite number in magnitude is one. -/
theorem fin_of_ab {x y : Binary64} (hy : Fin64 y) (h : ExecFloat.Binary.abs x < y) : Fin64 x := by
  have f : Model.isFinite (ExecFloat.Binary.toModel y) = true := hy
  have fn := Model.isNaN_eq_false_of_isFinite_eq_true _ f
  have fi := Model.isInfinite_eq_false_of_isFinite_eq_true _ f
  rw [ExecFloat.Binary.lt_iff_compare_eq_lt, ExecFloat.Binary.toModel_abs] at h
  change Model.isFinite (ExecFloat.Binary.toModel x) = true
  generalize ExecFloat.Binary.toModel x = m at *
  generalize ExecFloat.Binary.toModel y = n at *
  by_contra c
  by_cases k : Model.isNaN (Model.abs m) = true
  · simp [Model.compare, k] at h
  · rw [Bool.not_eq_true] at k
    rw [Model.compare_eq_some_compareNonNaN _ _ k fn] at h
    simp [Model.compareNonNaN, fi] at h
    have s0 : (Model.abs m).signBit = false := Model.signBit_abs_of_supportsSignedZero m (by decide)
    have i : m.isInfinite = true := by
      by_contra i
      rw [Model.isNaN_abs] at k
      exact c (Model.isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false _ k (by simpa using i))
    simp [i, s0] at h

/-! ## The point -/

/-- `Z = z`, a multiple of `2^-150` with 25 bits, `2^-149 ≤ z ≤ 1/2`. -/
structure Zp (Z : Binary64) (z : ℝ) : Prop where
  f : Fin64 Z
  v : val Z = z
  g : ∃ m e : ℤ, z = m * 2 ^ e ∧ |m| ≤ 2 ^ 25 ∧ -150 ≤ e
  lo : 1 / 2 ^ 149 ≤ z
  hi : z ≤ 1 / 2

section
variable {A B Z : Binary64} {a b z : ℝ}

theorem Zp.mul (h : Zp Z z) (g : G24 a) : OnGrid (z * a) := by
  obtain ⟨m, e, e1, m1, e2⟩ := h.g
  obtain ⟨n, d, e3, n1, d2⟩ := g
  rw [e1, e3, show (m : ℝ) * 2 ^ e * (n * 2 ^ d) = ((m * n : ℤ) : ℝ) * 2 ^ (e + d) by rw [zpow_add₀ (by norm_num)]; push_cast; ring]
  refine onGrid_of_int _ _ ?_ (by omega)
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul m1 n1 (abs_nonneg _) (by norm_num)) (by norm_num)

theorem G24.int150 (g : G24 a) : ∃ n : ℤ, a = n * (1 / 2 ^ 150) := by
  obtain ⟨m, e, h1, -, h3⟩ := g
  refine ⟨m * 2 ^ (e + 150).toNat, ?_⟩
  rw [h1]; push_cast
  rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ (by norm_num), show (2 : ℝ) ^ (150 : ℤ) = 2 ^ 150 by norm_cast]
  field_simp

theorem Zp.int150 (h : Zp Z z) : ∃ n : ℤ, z = n * (1 / 2 ^ 150) := by
  obtain ⟨m, e, h1, -, h3⟩ := h.g
  refine ⟨m * 2 ^ (e + 150).toNat, ?_⟩
  rw [h1]; push_cast
  rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ (by norm_num), show (2 : ℝ) ^ (150 : ℤ) = 2 ^ 150 by norm_cast]
  field_simp

/-- `d` is 0 or not small. -/
theorem Zp.grid (h : Zp Z z) (hA : Ar A a) (hB : Ar B b) : (a + b) * z - a = 0 ∨ 1 / 2 ^ 300 ≤ |(a + b) * z - a| := by
  obtain ⟨m, hm⟩ := hA.g.int150
  obtain ⟨n, hn⟩ := hB.g.int150
  obtain ⟨k, hk⟩ := h.int150
  have e : (a + b) * z - a = (((m + n) * k - m * 2 ^ 150 : ℤ) : ℝ) * (1 / 2 ^ 300) := by
    rw [hm, hn, hk]; push_cast; ring_nf
  rw [e]
  rcases eq_or_ne ((m + n) * k - m * 2 ^ 150) 0 with c | c
  · left; rw [c]; simp
  · right
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 300)]
    have : (1 : ℝ) ≤ |(((m + n) * k - m * 2 ^ 150 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs c
    exact le_mul_of_one_le_left (by positivity) this

theorem Zp.y0 (h : Zp Z z) : 1 / 2 ≤ 1 - z := by linarith only [h.hi]

theorem Zp.xy (h : Zp Z z) : XYIn Z (cN 1 - Z) z := by
  obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
  push_cast at v1
  have f := sub_fin f1 h.f (big (by
    rw [v1, h.v, abs_of_pos (lt_of_lt_of_le (by norm_num) h.y0)]
    have := h.lo
    have : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
    norm_num; linarith only [h.lo, this]))
  exact ⟨h.f, f, .inl ⟨h.v, by rw [sub_val f, v1, h.v]⟩⟩

/-- **The point.** -/
theorem Zp.at (h : Zp Z z) (hA : Ar A a) (hB : Ar B b) {R : Binary64} (hR : Fin64 R ∧ val R = Model.roundAt fmt (a + b)) :
    At A B Z (cN 1 - Z) (lamF A B Z) R a b z ∧ ((a + b) * z - a = 0 → val (lamF A B Z) = 0) := by
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) h.lo
  obtain ⟨d1, d2, d3⟩ := lam_near' ⟨hA.f, hA.v⟩ ⟨hB.f, hB.v⟩ ⟨h.f, h.v⟩ (h.mul hB.g) (h.mul hA.g) hA.pos hB.pos z0 hA.hi hB.hi (by linarith only [h.hi])
  exact ⟨{ A := hA, B := hB, XY := h.xy, x0 := h.lo, y0 := le_trans (by norm_num) h.y0, D := ⟨d1, d2⟩, R := hR }, d3⟩

/-- `s`. -/
theorem Zp.s (h : Zp Z z) (hA : Ar A a) (hB : Ar B b) : Nr 4 (s0F A B Z) (z * b + (a - z * a)) := by
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) h.lo
  have pr : ∀ {C : Binary64} {c : ℝ}, Ar C c → Fin64 (Z * C) ∧ val (Z * C) = z * c ∧ 0 < z * c ∧ z * c ≤ c / 2 := fun {C c} hC => by
    have p := mul_pos z0 hC.pos
    have q : z * c ≤ c / 2 := by have := mul_le_mul_of_nonneg_right h.hi hC.pos.le; linarith only [this]
    have f := mul_fin h.f hC.f (big (by
      rw [h.v, hC.v, abs_of_pos p]; have := hC.hi; norm_num at this ⊢; linarith only [this, q, hC.pos]))
    exact ⟨f, by rw [mul_val f, h.v, hC.v, roundAt_of_onGrid (h.mul hC.g)], p, q⟩
  obtain ⟨f1, v1, p1, q1⟩ := pr hB
  obtain ⟨f2, v2, p2, q2⟩ := pr hA
  have la := hA.lo
  have a1 := hA.hi
  have b1 := hB.hi
  have ap := hA.pos
  have P : Nr 0 (Z * B) (z * b) := by
    have := Nr.exact f1 (by rw [v1]; exact p1.le) 0; rwa [v1] at this
  have fQ := sub_fin hA.f f2 (big (by rw [hA.v, v2, abs_of_pos (by linarith only [q2, ap])]; norm_num at a1 ⊢; linarith only [a1, p2]))
  have Q : Nr 1 (A - Z * A) (a - z * a) := by
    refine ⟨fQ, (abs_of_pos (by linarith only [q2, ap])).le, ?_⟩
    have r := rn64 (a - z * a)
    rw [sub_val fQ, hA.v, v2]
    refine r.trans ?_
    rw [abs_of_pos (by linarith only [q2, ap])]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 150) := by
      rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have w : (1 : ℝ) / 2 ^ 150 ≤ a - z * a := by norm_num at la ⊢; linarith only [la, q2]
    have m := mul_le_mul_of_nonneg_left w (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    refine (add_le_add le_rfl (this.trans m)).trans (le_of_eq ?_)
    norm_num; ring
  exact (Nr.add (P.mono (by norm_num) le_rfl) Q (mid_of (n := 151) (by norm_num) (by norm_num at la ⊢; linarith only [la, q2, p1]) (by norm_num at a1 b1 ⊢; linarith only [a1, b1, q1, p2]))
    (by norm_num)).mono (by norm_num) le_rfl

/-- **The side.** -/
theorem Zp.side (h : Zp Z z) (hA : Ar A a) (hB : Ar B b) {R : Binary64} (hR : Fin64 R ∧ val R = Model.roundAt fmt (a + b))
    (hc : 8 ≤ a → 8 ≤ b → s0F A B Z < c64 w3 * ExecFloat.Binary.abs (lamF A B Z)) :
    (sideIF A B Z (cN 1 - Z) R (lamF A B Z) = true → SideOk b a (1 - z)) ∧ (sideIF A B Z (cN 1 - Z) R (lamF A B Z) = false → SideOk a b z) := by
  obtain ⟨P, z0⟩ := h.at hA hB hR
  have G := h.grid hA hB
  have S := h.s hA hB
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 300) := by
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t400 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 54 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hD := P.D
  have zp : 0 < z := lt_of_lt_of_le (by positivity) h.lo
  have yp : 0 < 1 - z := lt_of_lt_of_le (by norm_num) h.y0
  have ap := hA.pos
  have bp := hB.pos
  have H := sideIF_ok (A := A) (B := B) (X := Z) (Y := cN 1 - Z) (R := R) (D := lamF A B Z) (x := z) hA.f hB.f (P.XY.nr P.x0) (P.XY.symm.nr P.y0)
    (by rw [hA.v, hB.v]; exact P.nR) (by rw [hA.v]; exact ap) (by rw [hA.v]; exact hA.hi) (by rw [hB.v]; exact bp) (by rw [hB.v]; exact hB.hi) P.x0 P.y0
    (by rw [hA.v, hB.v]; exact hD)
    (by
      rw [hA.v, hB.v]
      rcases G with g | g
      · exact .inr ⟨z0 g, g⟩
      · exact .inl (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) g))
    (by
      rw [hA.v, hB.v]
      intro a8 b8
      have c := hc a8 b8
      obtain ⟨fD, kD⟩ := hD
      generalize lamF A B Z = D at *
      set d := (a + b) * z - a with hd
      obtain ⟨f3, v3⟩ := of_decodes (w := w3) (q := 3 + 1 / 2 ^ 20) (by decide +kernel)
      have v3' : val (c64 w3) = 3 + 1 / 2 ^ 20 := by rw [v3]; norm_num
      have va : Fin64 (ExecFloat.Binary.abs D) ∧ val (ExecFloat.Binary.abs D) = |val D| := ⟨abs_fin fD, val_abs fD⟩
      have dM : |d| ≤ 2 ^ 130 := by
        have k1 := mul_pos (add_pos ap bp) zp
        have k2 := mul_pos (add_pos ap bp) yp
        have a1 := hA.hi
        have b1 := hB.hi
        rw [abs_le]; norm_num at a1 b1 ⊢; constructor <;> linarith only [k1, k2, a1, b1, ap, bp, hd]
      have p1 := mul_pos zp bp
      have p2 := mul_pos ap yp
      have kS := abs_le.1 S.2.2
      have t1 := abs_sub_abs_le_abs_sub (val D) d
      have kd : |val D| ≤ (1 + 7 / 2 ^ 54) * |d| ∧ (d ≠ 0 → (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 54 * |d|) := by
        rcases G with g | g
        · rw [z0 g, g]; simp
        · have := t1000.trans (mul_le_mul t400 g (by positivity) (by positivity))
          refine ⟨?_, fun _ => this⟩
          generalize (1 : ℝ) / 2 ^ 1000 = z' at *
          norm_num at this kD ⊢; linarith only [this, t1, kD]
      have b2 : |val (c64 w3) * val (ExecFloat.Binary.abs D)| = (3 + 1 / 2 ^ 20) * |val D| := by
        rw [v3', va.2, abs_mul, abs_abs, abs_of_pos (by norm_num)]
      have fW := mul_fin f3 va.1 (big (by rw [b2]; have := kd.1; norm_num at this dM ⊢; linarith only [this, dM]))
      have kW := rn64 (val (c64 w3) * val (ExecFloat.Binary.abs D))
      rw [b2, ← mul_val fW, v3', va.2] at kW
      rw [lt_iff S.1 fW] at c
      have d0 : d ≠ 0 := fun h0 => by
        have e : val (c64 w3 * ExecFloat.Binary.abs D) = 0 := by
          rw [mul_val fW, va.2, z0 h0, abs_zero, mul_zero]; exact roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))
        rw [e] at c
        have := kS.1; norm_num at this; linarith only [this, c, p1, p2]
      have k1 := (abs_le.1 kW).2
      have k2 := kd.1
      have k3 := kS.1
      have k4 := kd.2 d0
      have := abs_nonneg d
      generalize (1 : ℝ) / 2 ^ 1000 = z' at *
      norm_num at k1 k2 k3 k4 ⊢
      linarith only [k1, k2, k3, k4, c, this])
  rwa [hA.v, hB.v] at H

end

end Mathri.Special.BetaincInv.F32
