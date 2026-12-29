/-
`arctan(Y/X)` of pairs `Y`, `X > 0` (`atP`, `atP_ok`): a cell of `π/128`, the tangent of the rest, and its series.
-/
module

public import Mathri.Special.Ellint3.F64.AtSer
public import Mathri.Special.Ellint3.F64.AtIdx
public import Mathri.Special.Ellint3.F64.AtTab
public import Mathri.Special.F64.WpDiv
import Mathri.Special.Ellint3.F64.AtRow
import Mathri.Special.Ellint3.F64.Sub
import Mathri.Special.Ellint3.F64.Log
import Mathri.Special.F64.WpMore
import Mathri.Special.Real.EllPTau
import Mathri.Special.Real.RcSer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real _root_.Real

set_option exponentiation.threshold 2000

/-- The tangent of the rest, from the sine and cosine of the cell. -/
def atU (b : Bool) (y x S C : Pair) : Pair :=
  pNrm (pDiv b (rAdd (pMul b y C) (pNeg (pMul b x S))) (rAdd (rMul b x C) (rMul b y S)))

def atP (b : Bool) (y x : Pair) : Pair :=
  let J := atT b y.1 x.1 + d64 0x4338000000000000
  let j := ExecFloat.Binary.toNatBits J % 64
  pAd2 (tA (J - d64 0x4338000000000000)) (aSer b (atU b y x (tS j) (tC j)))

/-! ## Reals -/

/-- `arctan` of a number near by. -/
theorem atan_near {t t' δ : ℝ} (t0 : 0 < t) (h : |t' - t| ≤ δ * t) (hδ : δ ≤ 1 / 2 ^ 40) : |arctan t' - arctan t| ≤ (1 + 1 / 2 ^ 30) * δ * arctan t := by
  have d0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) t0
  have D : ∀ x ∈ Set.Icc (t - δ * t) (t + δ * t), HasDerivWithinAt arctan (1 / (1 + x ^ 2)) (Set.Icc (t - δ * t) (t + δ * t)) x := fun x _ => (hasDerivAt_arctan x).hasDerivWithinAt
  have B : ∀ x ∈ Set.Icc (t - δ * t) (t + δ * t), ‖1 / (1 + x ^ 2)‖ ≤ (1 + 1 / 2 ^ 30) / (1 + t ^ 2) := fun x hx => by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have a : (1 - 1 / 2 ^ 40) * t ≤ x := by have := mul_le_mul_of_nonneg_right hδ t0.le; linarith only [this, hx.1]
    have b := pow_le_pow_left₀ (by positivity) a 2
    rw [mul_pow] at b
    have c := sq_nonneg t
    norm_num at b ⊢
    linarith only [b, c]
  have m := abs_le.1 h
  have z : 0 ≤ δ * t := by positivity
  have := (convex_Icc (t - δ * t) (t + δ * t)).norm_image_sub_le_of_norm_hasDerivWithin_le D B (x := t) (y := t')
    ⟨by linarith only [z], by linarith only [z]⟩ ⟨by linarith only [m.1], by linarith only [m.2]⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  refine this.trans ?_
  have e := mul_le_mul_of_nonneg_left (le_arctan t0.le) (show 0 ≤ (1 + 1 / 2 ^ 30) * δ by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) (le_trans (le_of_eq ?_) e)
  ring

/-- The rotation by the angle of the cell. -/
theorem rot {Y X φ : ℝ} (Y0 : 0 < Y) (X0 : 0 < X) (f0 : 0 ≤ φ) (f1 : φ ≤ π / 2) (h1 : φ < arctan (Y / X)) (h2 : arctan (Y / X) - φ ≤ 3094 / 100000) :
    0 < Y * cos φ - X * sin φ ∧ 0 < X * cos φ + Y * sin φ ∧ arctan ((Y * cos φ - X * sin φ) / (X * cos φ + Y * sin φ)) = arctan (Y / X) - φ ∧
      (Y * cos φ - X * sin φ) / (X * cos φ + Y * sin φ) ≤ 31 / 1000 ∧
      (2809 / 1000000 ≤ arctan (Y / X) - φ → |Y * cos φ| + |-(X * sin φ)| ≤ 360 * |Y * cos φ + -(X * sin φ)|) := by
  set θ := arctan (Y / X) with hθ
  have c0 : 0 < cos θ := cos_arctan_pos _
  have e : Y * cos θ = X * sin θ := by
    have := tan_arctan (Y / X)
    rw [← hθ, tan_eq_sin_div_cos, div_eq_div_iff c0.ne' X0.ne'] at this
    linarith only [this]
  have p := pi_gt_three
  obtain ⟨R, hR⟩ : ∃ R, R = X / cos θ := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have eX : X = R * cos θ := by rw [hR]; field_simp
  have eY : Y = R * sin θ := by rw [hR]; field_simp; linarith only [e]
  have n1 : Y * cos φ - X * sin φ = R * sin (θ - φ) := by rw [eX, eY, sin_sub]; ring
  have n2 : X * cos φ + Y * sin φ = R * cos (θ - φ) := by rw [eX, eY, cos_sub]; ring
  have n3 : Y * cos φ + X * sin φ = R * sin (θ + φ) := by rw [eX, eY, sin_add]; ring
  have s0 : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith only [h1]) (by linarith only [h2, p])
  have k0 : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith only [h1, p], by linarith only [h2, p]⟩
  have cf : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith only [f0, p], f1⟩
  have sf : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi f0 (by linarith only [f1, p])
  have q : (Y * cos φ - X * sin φ) / (X * cos φ + Y * sin φ) = tan (θ - φ) := by
    rw [n1, n2, tan_eq_sin_div_cos, mul_div_mul_left _ _ R0.ne']
  have A : arctan (tan (θ - φ)) = θ - φ := arctan_tan (by linarith only [h1, p]) (by linarith only [h2, p])
  refine ⟨by rw [n1]; positivity, by rw [n2]; positivity, by rw [q, A], ?_, fun h3 => ?_⟩
  · rw [q]
    by_contra hh
    rw [not_le] at hh
    have := arctan_strictMono hh
    rw [A] at this
    have := le_arctan (x := 31 / 1000) (by norm_num)
    norm_num at this
    linarith
  · rw [abs_neg, abs_of_nonneg (mul_nonneg Y0.le cf), abs_of_nonneg (mul_nonneg X0.le sf), n3, ← sub_eq_add_neg, n1, abs_of_pos (by positivity)]
    have a := sin_gt_sub_cube (x := θ - φ) (by linarith only [h1])
    have b := pow_le_pow_left₀ (by linarith only [h1]) h2 2
    have c := mul_le_mul_of_nonneg_left b (show 0 ≤ θ - φ by linarith only [h1])
    have d : 1 ≤ 360 * sin (θ - φ) := by
      rw [show (θ - φ) * (θ - φ) ^ 2 = (θ - φ) ^ 3 by ring] at c
      norm_num at c
      linarith only [a, c, h3]
    have := mul_le_mul_of_nonneg_left ((sin_le_one (θ + φ)).trans d) R0.le
    linarith only [this]

/-! ## The program -/

variable {k l : ℝ} {n : ℕ} {y x : Pair} {Y X : ℝ}

/-- The tangent of the rest. -/
theorem atU_ok (b : Bool) (hy : Wp 0 2 n y Y) (hx : Wp 0 2 n x X) (Y0 : 0 < Y) (X0 : 0 < X) (X1 : X ≤ 2 ^ 60) (hn : n ≤ 221) {j : ℕ} (hj : j ≤ 63)
    (h1 : j * π / 128 < arctan (Y / X)) (h2 : arctan (Y / X) - j * π / 128 ≤ 3094 / 100000) (h3 : j = 0 ∨ 2809 / 1000000 ≤ arctan (Y / X) - j * π / 128) :
    ∃ I, 0 < I ∧ I ≤ 31 / 1000 ∧ arctan I = arctan (Y / X) - j * π / 128 ∧ Wp (2 ^ 24 - 2 ^ 20) (9 / 8) (2 * n + 24) (atU b y x (tS j) (tC j)) I := by
  have hS := tS_ok hj
  have hC := tC_ok hj
  have cg := cos_ge hj
  have j1 : (j : ℝ) ≤ 63 := by exact_mod_cast hj
  have p := pi_pos
  have q := mul_le_mul_of_nonneg_right j1 p.le
  set φ := (j : ℝ) * π / 128 with hφ
  have f0 : 0 ≤ φ := by positivity
  obtain ⟨N0, D0, e, I1, hA⟩ := rot Y0 X0 f0 (by rw [hφ]; linarith only [q, p]) h1 h2
  have hA : |Y * cos φ| + |-(X * sin φ)| ≤ 360 * |Y * cos φ + -(X * sin φ)| := by
    rcases h3 with rfl | h3
    · have : φ = 0 := by rw [hφ]; simp
      rw [this]; simp only [sin_zero, mul_zero, neg_zero, abs_zero, add_zero]
      linarith only [abs_nonneg (Y * cos 0)]
    · exact hA h3
  have c0 : cos φ ≠ 0 := by linarith only [cg]
  have zs : sin φ = 0 → φ = 0 := fun h => by
    by_contra h'
    exact (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne f0 (Ne.symm h')) (by rw [hφ]; linarith only [q, p])).ne' h
  have s1 := (abs_sin_le_one φ).trans (by norm_num : (1 : ℝ) ≤ 2 ^ 60)
  have a1 := hy.mul b hC (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega)
    (fun h => absurd h (not_or.2 ⟨Y0.ne', c0⟩))
  have a2 := (hx.mul b hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega)
    (fun _ => ⟨by rw [abs_of_pos X0]; exact X1, s1⟩)).neg
  have a3 := hx.rmul b hC (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega)
    (fun h => absurd h (not_or.2 ⟨X0.ne', c0⟩))
  have a4 := hy.rmul b hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (fun h => by
    have z := zs (h.resolve_left Y0.ne')
    rw [z, sin_zero, cos_zero, mul_zero, mul_zero, sub_zero, add_zero, mul_one, mul_one, div_le_iff₀ X0] at I1
    exact ⟨by rw [abs_of_pos Y0]; linarith only [I1, X1, X0], s1⟩)
  have b1 := wp_can (A := 360) (a1.mono (k' := 2 ^ 15 + 64) (by norm_num) le_rfl le_rfl) (a2.mono (k' := 2 ^ 15 + 64) (by norm_num) le_rfl le_rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) hA (mul_ne_zero Y0.ne' c0)
  have b2 := (a3.mono (k' := 2 ^ 15 + 64) (l' := 132) (by norm_num) (by norm_num) le_rfl).radd (a4.mono (k' := 2 ^ 15 + 64) (l' := 132) (by norm_num) (by norm_num) le_rfl)
    (by
      have : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi f0 (by rw [hφ]; linarith only [q, p])
      have : 0 ≤ cos φ := by linarith only [cg]
      positivity) (by norm_num) (by norm_num) (by norm_num) (by omega)
  rw [← sub_eq_add_neg] at b1
  have d := (b1.div b b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) N0.ne' D0.ne').nrm (by norm_num) (by norm_num) (by omega)
  exact ⟨_, div_pos N0 D0, I1, e, d.mono (by norm_num) le_rfl (by omega)⟩

theorem atP_self (b : Bool) (hy : Wp 0 2 n y Y) (hx : Wp 0 2 n x X) (Y0 : 0 < Y) (X0 : 0 < X) (X1 : X ≤ 2 ^ 60) (hn : n ≤ 221) :
    Wp (35 / 10000 * 2 ^ 47) (9 / 8) (2 * n + 26) (atP b y x) (arctan (Y / X)) := by
  have e1 := hy.head' (by norm_num) (by norm_num)
  have e2 := hx.head' (by norm_num) (by norm_num)
  have g1 := hy.hi
  have g2 := hx.hi
  have g3 := hx.lo.resolve_left X0.ne'
  rw [abs_of_pos Y0] at e1 g1
  rw [abs_of_pos X0] at e2 g2 g3
  have w := wp_two (show n ≤ 800 by omega)
  obtain ⟨ft, t0, t1, t2, t3⟩ := atT_ok b hy.fh hx.fh Y0 X0 e1 e2 (w.1.trans g3) (g1.trans w.2) (g2.trans w.2)
  obtain ⟨j, hj, hw, fJ, vJ, near⟩ := cell_ok ft t0 (by linarith only [t1])
  have p := pi_pos
  have p1 := pi_lt_d4
  have p2 := pi_gt_d4
  have nr := abs_le.1 near
  have θ0 := arctan_pos.2 (div_pos Y0 X0)
  obtain ⟨c, hc⟩ : ∃ c, c = 128 / π * arctan (Y / X) - j := ⟨_, rfl⟩
  have eθ : arctan (Y / X) - j * π / 128 = c * (π / 128) := by rw [hc]; field_simp
  have c1 : c ≤ 12605 / 10000 := by linarith only [hc, t2, nr.2]
  have c2 : (j = 0 ∧ 0 < c) ∨ 1145 / 10000 ≤ c := by
    rcases t3 with h | h
    · left
      have : (j : ℝ) < 1 := by linarith only [nr.1, h]
      have : j = 0 := by have : j < 1 := by exact_mod_cast this
                         omega
      refine ⟨this, ?_⟩
      rw [hc, this]; push_cast; rw [sub_zero]; positivity
    · right; linarith only [h, hc, nr.1]
  have c0 : 0 < c := by rcases c2 with h | h; exacts [h.2, by linarith only [h]]
  obtain ⟨I, I0, I1, eI, hU⟩ := atU_ok b hy hx Y0 X0 X1 hn hj (by have := mul_pos c0 (show 0 < π / 128 by positivity); linarith only [this, eθ])
    (by rw [eθ]
        have := mul_le_mul c1 (show π / 128 ≤ 3.1416 / 128 by linarith only [p1]) (by positivity) (by norm_num)
        norm_num at this ⊢; linarith only [this])
    (c2.imp (fun h => h.1) fun h => by
      rw [eθ]
      have := mul_le_mul h (show 3.1415 / 128 ≤ π / 128 by linarith only [p2]) (by norm_num) c0.le
      norm_num at this ⊢; linarith only [this])
  have a := aSer_ok b hU I0 I1 (by norm_num) (by norm_num) (by omega)
  have eq : I * rcI (I ^ 2) = arctan I := (arctan_rcI I).symm
  rw [eq] at a
  have q := (tA_ok hj fJ vJ).mono (k' := 34999 / 10000000 * 2 ^ 47) (l' := 64) (n' := 2 * n + 24 + 1) (by norm_num) le_rfl (by omega)
  have r := q.ad2 (a.mono (k' := 34999 / 10000000 * 2 ^ 47) (l' := 64) (by norm_num) (by norm_num) le_rfl)
    (mul_nonneg (by positivity) (arctan_nonneg.2 I0.le)) (by norm_num) (by norm_num) (by norm_num) (by omega)
  rw [eI, add_sub_cancel] at r
  have ej : ExecFloat.Binary.toNatBits (atT b y.1 x.1 + d64 0x4338000000000000) % 64 = j := by rw [hw]; omega
  unfold atP
  simp only [ej]
  exact r.mono (by norm_num) le_rfl le_rfl

/-- **The arctangent of a quotient of pairs.** -/
theorem atP_ok (b : Bool) {ky kx : ℝ} (hy : Wp ky (9 / 8) n y Y) (hx : Wp kx (9 / 8) n x X) (Y0 : 0 < Y) (X0 : 0 < X) (X1 : X ≤ 2 ^ 59) (hn : n ≤ 220)
    (ky0 : 0 ≤ ky) (kx0 : 0 ≤ kx) (hky : ky ≤ 2 ^ 44) (hkx : kx ≤ 2 ^ 44) :
    Wp (ky + kx + 36 / 10000 * 2 ^ 47) 2 (2 * n + 29) (atP b y x) (arctan (Y / X)) := by
  have sy := (hy.self (hky.trans (by norm_num)) (by norm_num) (by norm_num)).mono (l' := 2) le_rfl (by norm_num) le_rfl
  have sx := (hx.self (hkx.trans (by norm_num)) (by norm_num) (by norm_num)).mono (l' := 2) le_rfl (by norm_num) le_rfl
  have ey : |pvl y - Y| ≤ ky / 2 ^ 100 * Y := by have := hy.err; rwa [abs_of_pos Y0] at this
  have ex : |pvl x - X| ≤ kx / 2 ^ 100 * X := by have := hx.err; rwa [abs_of_pos X0] at this
  have by1 : ky / 2 ^ 100 ≤ 1 / 2 ^ 56 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at hky ⊢; linarith only [hky]
  have bx1 : kx / 2 ^ 100 ≤ 1 / 2 ^ 56 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at hkx ⊢; linarith only [hkx]
  obtain ⟨α, hα⟩ : ∃ α, α = ky / 2 ^ 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = kx / 2 ^ 100 := ⟨_, rfl⟩
  have α0 : 0 ≤ α := by rw [hα]; positivity
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  rw [← hα] at ey by1
  rw [← hβ] at ex bx1
  have my := mul_le_mul_of_nonneg_right by1 Y0.le
  have mx := mul_le_mul_of_nonneg_right bx1 X0.le
  have uy := abs_le.1 ey
  have ux := abs_le.1 ex
  have Y0' : 0 < pvl y := by linarith only [uy.1, my, Y0]
  have X0' : 0 < pvl x := by linarith only [ux.1, mx, X0]
  have r := atP_self b sy sx Y0' X0' (by linarith only [ux.2, mx, X1, X0]) (by omega)
  have t : |pvl y / pvl x - Y / X| ≤ (1 + 1 / 2 ^ 50) * (α + β) * (Y / X) := by
    rw [div_sub_div _ _ X0'.ne' X0.ne', abs_div, abs_of_pos (mul_pos X0' X0), div_le_iff₀ (mul_pos X0' X0)]
    rw [show pvl y * X - pvl x * Y = (pvl y - Y) * X - (pvl x - X) * Y by ring,
      show (1 + 1 / 2 ^ 50) * (α + β) * (Y / X) * (pvl x * X) = (1 + 1 / 2 ^ 50) * (α + β) * Y * pvl x by field_simp]
    have a := wp_bmul ey (abs_of_pos X0).le
    have c := wp_bmul ex (abs_of_pos Y0).le
    have d := abs_sub ((pvl y - Y) * X) ((pvl x - X) * Y)
    have f := mul_le_mul_of_nonneg_left (show (1 - 1 / 2 ^ 56) * X ≤ pvl x by linarith only [ux.1, mx]) (show 0 ≤ (α + β) * Y by positivity)
    have g : 0 ≤ (α + β) * Y * X := by positivity
    linarith only [a, c, d, f, g]
  have θ0 := arctan_pos.2 (div_pos Y0 X0)
  have m := atan_near (div_pos Y0 X0) t (by linarith only [by1, bx1])
  refine (r.tr (X := arctan (Y / X)) (j := ky + kx + 2 ^ 16) ?_ (by norm_num at hky hkx ⊢; linarith only [hky, hkx]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono
    (by norm_num; linarith only) (by norm_num) (by omega)
  rw [abs_of_pos θ0]
  refine m.trans (mul_le_mul_of_nonneg_right ?_ θ0.le)
  have : (α + β) * 2 ^ 100 = ky + kx := by rw [hα, hβ]; field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [this, by1, bx1, α0, β0]

end Mathri.Special.Ellint3.F64
