/-
A short polynomial for the arctangent (`raF`), and the place `θ·128/π` in the table to within 0.073 of a cell (`atT_ok`).
-/
module

public import Mathri.Special.F64.Wp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathri.Special.F64.WpMore
import Mathri.Special.Ellint3.F64.Term
import Mathri.Special.Real.EllGaussAng
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real _root_.Real

set_option exponentiation.threshold 2000

/-- `128/π·arctan v = v·R(v²)`, nearly, `|v| ≤ 1`. -/
noncomputable def raR (z : ℝ) : ℝ := 2665549 / 65536 - 839154 / 65536 * z + 355407 / 65536 * z ^ 2 - 84621 / 65536 * z ^ 3

private theorem ra_der {z p : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 10002 / 10000) (hp : |p - 40.74366| ≤ 1 / 100000) :
    |(2665549 / 65536 - 3 * (839154 / 65536) * z + 5 * (355407 / 65536) * z ^ 2 - 7 * (84621 / 65536) * z ^ 3) * (1 + z) - p| ≤ 72 / 1000 := by
  have a := sq_nonneg (2 * (2 * z - 1) ^ 2 - 1)
  have b := mul_nonneg (sq_nonneg (2 * z - 1)) (mul_nonneg h0 (sub_nonneg.2 h1))
  have c := pow_le_pow_left₀ h0 h1 2
  have d := pow_le_pow_left₀ h0 h1 3
  have e := pow_le_pow_left₀ h0 h1 4
  have p2 := pow_nonneg h0 2
  have p3 := pow_nonneg h0 3
  have p4 := pow_nonneg h0 4
  have q := abs_le.1 hp
  rw [abs_le]
  constructor <;> ring_nf at a b ⊢ <;> norm_num at c d e <;> linarith only [a, b, c, d, e, p2, p3, p4, h0, h1, q.1, q.2]

theorem ra_atan {v : ℝ} (h : |v| ≤ (20001 / 20000)) (hp : |128 / π - 40.74366| ≤ 1 / 100000) : |v * raR (v ^ 2) - 128 / π * arctan v| ≤ 7202 / 100000 := by
  have D : ∀ x ∈ Set.Icc (-((20001 / 20000) : ℝ)) ((20001 / 20000)), HasDerivWithinAt (fun v => v * raR (v ^ 2) - 128 / π * arctan v)
      ((2665549 / 65536 - 3 * (839154 / 65536) * x ^ 2 + 5 * (355407 / 65536) * (x ^ 2) ^ 2 - 7 * (84621 / 65536) * (x ^ 2) ^ 3) - 128 / π * (1 / (1 + x ^ 2)))
      (Set.Icc (-((20001 / 20000))) ((20001 / 20000))) x := fun x _ => by
    have e : (fun v => v * raR (v ^ 2) - 128 / π * arctan v) =
        fun v => 2665549 / 65536 * v - 839154 / 65536 * v ^ 3 + 355407 / 65536 * v ^ 5 - 84621 / 65536 * v ^ 7 - 128 / π * arctan v := by
      funext v; unfold raR; ring
    rw [e]
    refine HasDerivAt.hasDerivWithinAt ?_
    have := ((((hasDerivAt_id x).const_mul (2665549 / 65536 : ℝ)).sub ((hasDerivAt_pow 3 x).const_mul (839154 / 65536 : ℝ))).add
      ((hasDerivAt_pow 5 x).const_mul (355407 / 65536 : ℝ))).sub ((hasDerivAt_pow 7 x).const_mul (84621 / 65536 : ℝ)) |>.sub ((hasDerivAt_arctan x).const_mul (128 / π))
    refine this.congr_deriv ?_
    push_cast; ring
  have B : ∀ x ∈ Set.Icc (-((20001 / 20000) : ℝ)) ((20001 / 20000)),
      ‖(2665549 / 65536 - 3 * (839154 / 65536) * x ^ 2 + 5 * (355407 / 65536) * (x ^ 2) ^ 2 - 7 * (84621 / 65536) * (x ^ 2) ^ 3) - 128 / π * (1 / (1 + x ^ 2))‖ ≤ 72 / 1000 :=
      fun x hx => by
    have x2 : x ^ 2 ≤ 20001 / 20000 * (20001 / 20000) := by
      rw [← sq_abs, sq]
      have : |x| ≤ 20001 / 20000 := by rw [abs_le]; constructor <;> linarith only [hx.1, hx.2]
      exact mul_le_mul this this (abs_nonneg _) (by norm_num)
    have z0 := sq_nonneg x
    have q : (0 : ℝ) < 1 + x ^ 2 := by linarith only [z0]
    have := ra_der z0 (x2.trans (by norm_num)) hp
    rw [Real.norm_eq_abs, mul_one_div, sub_div' q.ne', abs_div, abs_of_pos q, div_le_iff₀ q]
    linarith only [this, z0]
  have := (convex_Icc (-((20001 / 20000) : ℝ)) ((20001 / 20000))).norm_image_sub_le_of_norm_hasDerivWithin_le D B
    (x := 0) (y := v) (by constructor <;> norm_num) (abs_le.1 h)
  simp only [zero_mul, arctan_zero, mul_zero, sub_zero, Real.norm_eq_abs] at this
  linarith only [this, h]

private theorem pi_128 : |128 / π - 40.74366| ≤ 1 / 100000 := by
  have a := pi_gt_d20
  have b := pi_lt_d20
  have p := pi_pos
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ p]; norm_num at b ⊢; linarith only [b]
  · rw [sub_le_iff_le_add, div_le_iff₀ p]; norm_num at a ⊢; linarith only [a]

/-- `R` in binary64. -/
def raF (b : Bool) (z : Binary64) : Binary64 :=
  pFm b (z * z) (pFm b z (d64 0xbff4a8d000000000) (d64 0x4015b13c00000000)) (pFm b z (d64 0xc0299be400000000) (d64 0x4044562680000000))

/-- `θ·128/π - 0.6875`, at least 0, for `θ = arctan(y/x)`. -/
def atT (b : Bool) (y x : Binary64) : Binary64 :=
  let v := (y - x) / (y + x)
  let t := pFm b v (raF b (v * v)) (d64 0x403f500000000000)
  if t < d64 0 then d64 0 else t

private theorem raF_ok (b : Bool) {z : Binary64} (fz : Fin64 z) (h : |val z| ≤ 2) : Fin64 (raF b z) ∧ |val (raF b z) - raR (val z)| ≤ 1 / 2 ^ 40 := by
  obtain ⟨f0, v0⟩ := of_decodes (w := 0x4044562680000000) (q := 2665549 / 65536) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xc0299be400000000) (q := -839154 / 65536) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x4015b13c00000000) (q := 355407 / 65536) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0xbff4a8d000000000) (q := -84621 / 65536) (by decide +kernel)
  push_cast at v0 v1 v2 v3
  have big : (64 : ℝ) * 64 ≤ 2 ^ 500 := by norm_num
  have t0 : (3 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  have m3 : |val z * (-84621 / 65536)| ≤ 2 * 2 := wp_bmul h (by rw [abs_le]; norm_num)
  have m1 : |val z * (-839154 / 65536)| ≤ 2 * 13 := wp_bmul h (by rw [abs_le]; norm_num)
  have m2 : |val z * val z| ≤ 2 * 2 := wp_bmul h h
  obtain ⟨g1, e1⟩ := fm_tight b fz f3 f2 (by rw [v3]; linarith only [m3, big]) (by rw [v2, abs_of_pos (by norm_num)]; linarith only [big])
  obtain ⟨g2, e2⟩ := fm_tight b fz f1 f0 (by rw [v1]; linarith only [m1, big]) (by rw [v0, abs_of_pos (by norm_num)]; linarith only [big])
  obtain ⟨g3, -, e3⟩ := op_mul fz fz (by linarith only [m2, big, (by norm_num : (2 : ℝ) ^ 500 ≤ 2 ^ 1000)])
  rw [v3, v2] at e1
  rw [v1, v0] at e2
  set A := val (pFm b z (d64 0xbff4a8d000000000) (d64 0x4015b13c00000000)) with hA
  set B := val (pFm b z (d64 0xc0299be400000000) (d64 0x4044562680000000)) with hB
  set C := val (z * z) with hC
  have a1 := (abs_add_le (val z * (-84621 / 65536)) (355407 / 65536)).trans (add_le_add m3 (by rw [abs_of_pos (by norm_num)] : |(355407 / 65536 : ℝ)| ≤ 355407 / 65536))
  have a2 := (abs_add_le (val z * (-839154 / 65536)) (2665549 / 65536)).trans (add_le_add m1 (by rw [abs_of_pos (by norm_num)] : |(2665549 / 65536 : ℝ)| ≤ 2665549 / 65536))
  have E1 : |A - (val z * (-84621 / 65536) + 355407 / 65536)| ≤ 1 / 2 ^ 48 := by linarith only [e1, a1, m3, t0]
  have E2 : |B - (val z * (-839154 / 65536) + 2665549 / 65536)| ≤ 1 / 2 ^ 46 := by linarith only [e2, a2, m1, t0]
  have E3 : |C - val z * val z| ≤ 1 / 2 ^ 50 := by linarith only [e3, m2, t0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60)]
  have b1 : |A| ≤ 10 := by
    have := abs_add_le (A - (val z * (-84621 / 65536) + 355407 / 65536)) (val z * (-84621 / 65536) + 355407 / 65536)
    rw [sub_add_cancel] at this; linarith only [this, E1, a1]
  have b2 : |B| ≤ 70 := by
    have := abs_add_le (B - (val z * (-839154 / 65536) + 2665549 / 65536)) (val z * (-839154 / 65536) + 2665549 / 65536)
    rw [sub_add_cancel] at this; linarith only [this, E2, a2]
  have b3 : |C| ≤ 5 := by
    have := abs_add_le (C - val z * val z) (val z * val z)
    rw [sub_add_cancel] at this; linarith only [this, E3, m2]
  have m4 := wp_bmul b3 b1
  obtain ⟨g4, e4⟩ := fm_tight b g3 g1 g2 (by rw [← hC, ← hA]; linarith only [m4, big]) (by rw [← hB]; linarith only [b2, big])
  rw [← hA, ← hB, ← hC] at e4
  have a4 := abs_add_le (C * A) B
  refine ⟨g4, ?_⟩
  change |val (pFm b (z * z) _ _) - _| ≤ _
  have s1 := wp_bmul E3 b1
  have s2 := wp_bmul m2 E1
  rw [show ∀ w : ℝ, w - raR (val z) = (w - (C * A + B)) + ((C - val z * val z) * A + val z * val z * (A - (val z * (-84621 / 65536) + 355407 / 65536))) +
    (B - (val z * (-839154 / 65536) + 2665549 / 65536)) by intro w; unfold raR; ring]
  have u1 := abs_add_three (val (pFm b (z * z) (pFm b z (d64 0xbff4a8d000000000) (d64 0x4015b13c00000000)) (pFm b z (d64 0xc0299be400000000) (d64 0x4044562680000000))) - (C * A + B))
    ((C - val z * val z) * A + val z * val z * (A - (val z * (-84621 / 65536) + 355407 / 65536))) (B - (val z * (-839154 / 65536) + 2665549 / 65536))
  have u2 := abs_add_le ((C - val z * val z) * A) (val z * val z * (A - (val z * (-84621 / 65536) + 355407 / 65536)))
  linarith only [u1, u2, s1, s2, e4, a4, m4, b2, E2, t0]

/-- The quotient `v`. -/
private theorem v_ok {y x : Binary64} {Y X : ℝ} (fy : Fin64 y) (fx : Fin64 x) (Y0 : 0 < Y) (X0 : 0 < X) (hY : |val y - Y| ≤ 1 / 2 ^ 42 * Y) (hX : |val x - X| ≤ 1 / 2 ^ 42 * X)
    (lo : 1 / 2 ^ 800 ≤ X) (yh : Y ≤ 2 ^ 800) (xh : X ≤ 2 ^ 800) :
    Fin64 ((y - x) / (y + x)) ∧ |val ((y - x) / (y + x)) - (Y - X) / (Y + X)| ≤ 1 / 2 ^ 39 := by
  have a := abs_le.1 hY
  have b := abs_le.1 hX
  have big : (2 : ℝ) ^ 800 * 8 ≤ 2 ^ 1000 := by norm_num
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * X := by linarith only [lo, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 800))]
  obtain ⟨f1, -, e1⟩ := op_sub fy fx (by rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, yh, xh, big, Y0, X0])
  obtain ⟨f2, -, e2⟩ := op_add fy fx (by rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, yh, xh, big, Y0, X0])
  have S0 : 0 < Y + X := by linarith only [Y0, X0]
  have c1 : |val y - val x| ≤ 2 * (Y + X) := by rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, Y0, X0]
  have c2 : |val y + val x| ≤ 2 * (Y + X) := by rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, Y0, X0]
  have d1 : |val (y - x) - (Y - X)| ≤ 1 / 2 ^ 41 * (Y + X) := by
    have := abs_le.1 e1
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, a.1, a.2, b.1, b.2, c1, tn, Y0, X0]
  have d2 : |val (y + x) - (Y + X)| ≤ 1 / 2 ^ 41 * (Y + X) := by
    have := abs_le.1 e2
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, a.1, a.2, b.1, b.2, c2, tn, Y0, X0]
  set V := (Y - X) / (Y + X) with hV
  have hV1 : |V| ≤ 1 := by rw [hV, abs_div, abs_of_pos S0, div_le_one S0, abs_le]; constructor <;> linarith only [Y0, X0]
  have VS : V * (Y + X) = Y - X := div_mul_cancel₀ _ S0.ne'
  have D := abs_le.1 d2
  have E0 : 0 < val (y + x) := by linarith only [D.1, S0]
  have q : |val (y - x) / val (y + x) - V| ≤ 1 / 2 ^ 40 * (1 + 1 / 2 ^ 20) := by
    rw [div_sub' E0.ne', abs_div, abs_of_pos E0, div_le_iff₀ E0]
    have m := wp_bmul hV1 d2
    rw [show val (y - x) - val (y + x) * V = (val (y - x) - (Y - X)) - V * (val (y + x) - (Y + X)) by rw [← VS]; ring]
    have := abs_sub (val (y - x) - (Y - X)) (V * (val (y + x) - (Y + X)))
    linarith only [this, m, d1, D.1, S0]
  have q1 := abs_add_le (val (y - x) / val (y + x) - V) V
  rw [sub_add_cancel] at q1
  have o1 : (2 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have f := div_fin f1 f2 E0.ne' ((q1.trans (by linarith only [q, hV1, o1]) : |val (y - x) / val (y + x)| ≤ 2 ^ 1000).trans big900)
  refine ⟨f, ?_⟩
  have r := rerr (val (y - x) / val (y + x))
  rw [← div_val f2 f] at r
  have := abs_add_le (val ((y - x) / (y + x)) - val (y - x) / val (y + x)) (val (y - x) / val (y + x) - V)
  rw [sub_add_sub_cancel] at this
  linarith only [this, r, q, q1, hV1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60)]

/-- `arctan` of the quotient. -/
private theorem at_shift {Y X : ℝ} (Y0 : 0 < Y) (X0 : 0 < X) : arctan ((Y - X) / (Y + X)) = arctan (Y / X) - π / 4 := by
  have t0 : 0 < Y / X := div_pos Y0 X0
  have h1 := arctan_pos.2 t0
  have h2 := arctan_lt_pi_div_two (Y / X)
  have p := pi_pos
  have c0 := cos_arctan_pos (Y / X)
  have := arctan_tan (x := arctan (Y / X) - π / 4) (by linarith only [h1, p]) (by linarith only [h2, p])
  rw [← this, tan_eq_sin_div_cos, sin_sub, cos_sub, cos_pi_div_four, sin_pi_div_four]
  have e : sin (arctan (Y / X)) = Y / X * cos (arctan (Y / X)) := by
    have := tan_arctan (Y / X)
    rw [tan_eq_sin_div_cos, div_eq_iff c0.ne'] at this
    exact this
  rw [e]
  congr 1
  have : 0 < √2 := by positivity
  field_simp
  ring

theorem atT_ok (b : Bool) {y x : Binary64} {Y X : ℝ} (fy : Fin64 y) (fx : Fin64 x) (Y0 : 0 < Y) (X0 : 0 < X) (hY : |val y - Y| ≤ 1 / 2 ^ 42 * Y) (hX : |val x - X| ≤ 1 / 2 ^ 42 * X)
    (lo : 1 / 2 ^ 800 ≤ X) (yh : Y ≤ 2 ^ 800) (xh : X ≤ 2 ^ 800) :
    Fin64 (atT b y x) ∧ 0 ≤ val (atT b y x) ∧ val (atT b y x) ≤ 634 / 10 ∧ 128 / π * arctan (Y / X) - 6875 / 10000 - 73 / 1000 ≤ val (atT b y x) ∧
      (val (atT b y x) = 0 ∨ val (atT b y x) ≤ 128 / π * arctan (Y / X) - 6875 / 10000 + 73 / 1000) := by
  obtain ⟨f1, e1⟩ := v_ok fy fx Y0 X0 hY hX lo yh xh
  set v := (y - x) / (y + x) with hv
  set V := (Y - X) / (Y + X) with hV
  have S0 : 0 < Y + X := by linarith only [Y0, X0]
  have hV1 : |V| ≤ 1 := by rw [hV, abs_div, abs_of_pos S0, div_le_one S0, abs_le]; constructor <;> linarith only [Y0, X0]
  have v1 : |val v| ≤ 1 + 1 / 2 ^ 39 := by
    have := abs_add_le (val v - V) V
    rw [sub_add_cancel] at this; linarith only [this, e1, hV1]
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x403f500000000000) (q := 501 / 16) (by decide +kernel)
  obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at vc vz
  have m1 := wp_bmul v1 v1
  have big : (100 : ℝ) ≤ 2 ^ 500 := by norm_num
  have t0 : (3 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  obtain ⟨f2, -, e2⟩ := op_mul f1 f1 (m1.trans (by norm_num))
  have z1 : |val (v * v) - val v ^ 2| ≤ 1 / 2 ^ 50 := by
    rw [sq]; linarith only [e2, m1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60)]
  have z2 : val v ^ 2 ≤ 1 + 1 / 2 ^ 37 := by
    have := (le_abs_self _).trans m1
    rw [sq]; linarith only [this]
  have z3 := abs_le.1 z1
  have z0 := sq_nonneg (val v)
  obtain ⟨f3, e3⟩ := raF_ok b f2 (by rw [abs_le]; constructor <;> linarith only [z3.1, z3.2, z2, z0])
  have L : |raR (val (v * v)) - raR (val v ^ 2)| ≤ 1 / 2 ^ 40 := by
    set c := val v ^ 2
    set a := val (v * v)
    have a2 : |a| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [z3.1, z3.2, z2, z0]
    have c2 : |c| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [z2, z0]
    have m1 := wp_bmul a2 a2
    have m2 := wp_bmul a2 c2
    have m3 := wp_bmul c2 c2
    have q : |-(839154 / 65536) + 355407 / 65536 * (a + c) - 84621 / 65536 * (a * a + a * c + c * c)| ≤ 64 := by
      have := abs_le.1 m1; have := abs_le.1 m2; have := abs_le.1 m3; have := abs_le.1 a2; have := abs_le.1 c2
      rw [abs_le]; constructor <;> linarith
    rw [show raR a - raR c = (a - c) * (-(839154 / 65536) + 355407 / 65536 * (a + c) - 84621 / 65536 * (a * a + a * c + c * c)) by unfold raR; ring]
    exact (wp_bmul z1 q).trans (by norm_num)
  have R1 : |raR (val v ^ 2)| ≤ 41 := by
    have z2 : val v ^ 2 ≤ 1001 / 1000 := z2.trans (by norm_num)
    have s2 := mul_le_mul_of_nonneg_left z2 z0
    have s3 := mul_le_mul_of_nonneg_left z2 (mul_nonneg z0 z0)
    have s4 := mul_nonneg z0 z0
    have s5 := mul_nonneg s4 z0
    unfold raR
    rw [abs_le]; constructor <;> linarith only [z2, z0, s2, s3, s4, s5]
  set P := val (raF b (v * v)) with hP
  have P1 : |P - raR (val v ^ 2)| ≤ 1 / 2 ^ 39 := by
    have := abs_add_le (P - raR (val (v * v))) (raR (val (v * v)) - raR (val v ^ 2))
    rw [sub_add_sub_cancel] at this; linarith only [this, e3, L]
  have P2 : |P| ≤ 42 := by
    have := abs_add_le (P - raR (val v ^ 2)) (raR (val v ^ 2))
    rw [sub_add_cancel] at this; linarith only [this, P1, R1]
  have m2 := wp_bmul v1 P2
  obtain ⟨f4, e4⟩ := fm_tight b f1 f3 fc (by rw [← hP]; linarith only [m2, big]) (by rw [vc, abs_of_pos (by norm_num)]; linarith only [big])
  rw [← hP, vc] at e4
  set t := pFm b v (raF b (v * v)) (d64 0x403f500000000000) with ht
  have a1 := abs_add_le (val v * P) (501 / 16)
  rw [abs_of_pos (show (0 : ℝ) < 501 / 16 by norm_num)] at a1
  have H := ra_atan (v := val v) (v1.trans (by norm_num)) pi_128
  have K := arctan_lip (val v) V
  have K2 : |128 / π * arctan (val v) - 128 / π * arctan V| ≤ 41 * (1 / 2 ^ 39) := by
    rw [← mul_sub]
    exact wp_bmul (by have := abs_le.1 pi_128; rw [abs_le]; constructor <;> linarith only [this.1, this.2]) (K.trans e1)
  have G := wp_bmul v1 P1
  have T : |val t - (128 / π * arctan V + 501 / 16)| ≤ 73 / 1000 := by
    rw [show val t - (128 / π * arctan V + 501 / 16) = (val t - (val v * P + 501 / 16)) + val v * (P - raR (val v ^ 2)) +
      (val v * raR (val v ^ 2) - 128 / π * arctan (val v)) + (128 / π * arctan (val v) - 128 / π * arctan V) by ring]
    have u1 := abs_add_le ((val t - (val v * P + 501 / 16)) + val v * (P - raR (val v ^ 2)) + (val v * raR (val v ^ 2) - 128 / π * arctan (val v))) (128 / π * arctan (val v) - 128 / π * arctan V)
    have u2 := abs_add_three (val t - (val v * P + 501 / 16)) (val v * (P - raR (val v ^ 2))) (val v * raR (val v ^ 2) - 128 / π * arctan (val v))
    linarith only [u1, u2, e4, a1, m2, H, K2, G, t0]
  have S : 128 / π * arctan V + 501 / 16 = 128 / π * arctan (Y / X) - 6875 / 10000 := by
    rw [hV, at_shift Y0 X0]; field_simp; ring
  rw [S] at T
  have T := abs_le.1 T
  have θ : 128 / π * arctan (Y / X) < 64 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]; linarith only [arctan_lt_pi_div_two (Y / X)]
  have E : atT b y x = if t < d64 0 then d64 0 else t := rfl
  rw [E]
  split
  · rename_i h
    rw [lt_iff f4 fz, vz] at h
    rw [vz]
    exact ⟨fz, le_rfl, by norm_num, by linarith only [T.1, T.2, h], .inl rfl⟩
  · rename_i h
    rw [lt_iff f4 fz, vz, not_lt] at h
    exact ⟨f4, h, by linarith only [T.2, θ], by linarith only [T.1], .inr (by linarith only [T.2])⟩

end Mathri.Special.Ellint3.F64
