/-
`ellint_2f` is within one ulp (`ell2F_spec`): the core of `Mathri.Special.Ellint2.F32.Core` in the program of `Mathri.Special.Ellint1.F32.Fn`.
-/
module

public import Mathri.Special.Ellint2.F32.Fn
public import Mathri.Special.Ellint2.Spec
import Mathri.Special.Real.EllRed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Ellint2.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Sin Mathri.Special.Ellint1.F32 FloatLib.Floats

theorem ampE (m : ℝ) : Amp (incE m) where
  shift := incE_shift m
  neg := incE_neg m
  mono _ r0 r1 := incE_mono m r0 r1

/-- Near 0 `E(φ) = φ` within `2^-24`. -/
theorem incE_tiny {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) {x : ℝ} (hx : |x| < 1 / 2 ^ 12) : |x - incE m x| ≤ 1 / 2 ^ 24 * |incE m x| := by
  have key : ∀ y : ℝ, 0 ≤ y → y < 1 / 2 ^ 12 → incE m y ≤ y ∧ y * (1 - 3 / 5 * (1 / 2 ^ 24)) ≤ incE m y := fun y y0 y1 => by
    have p := Real.pi_gt_three
    have s1 : ∀ θ ∈ Set.Icc (0 : ℝ) y, m * Real.sin θ ^ 2 ≤ 1 / 2 ^ 24 := fun θ hθ => by
      have a := Real.sin_le hθ.1
      have b := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith only [hθ.2, y1, p, show (1 : ℝ) / 2 ^ 12 ≤ 1 by norm_num])
      have c := pow_le_pow_left₀ b (a.trans (hθ.2.trans y1.le)) 2
      have d := mul_le_mul m1 c (sq_nonneg _) zero_le_one
      norm_num at d ⊢; linarith only [d]
    have ci : IntervalIntegrable (fun θ => √(1 - m * Real.sin θ ^ 2)) MeasureTheory.volume 0 y :=
      (by fun_prop : Continuous fun θ => √(1 - m * Real.sin θ ^ 2)).intervalIntegrable _ _
    constructor
    · have := intervalIntegral.integral_mono_on (a := 0) (b := y) y0 ci (g := fun _ => (1 : ℝ)) (by simp) fun θ _ =>
        Real.sqrt_le_one.2 (by have : 0 ≤ m * Real.sin θ ^ 2 := by positivity
                               linarith only [this])
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at this
    · have := intervalIntegral.integral_mono_on (a := 0) (b := y) y0 (f := fun _ => (1 - 3 / 5 * (1 / 2 ^ 24) : ℝ)) (by simp) ci fun θ hθ => by
        have t := s1 θ hθ
        refine Real.le_sqrt_of_sq_le ?_
        norm_num at t ⊢; linarith only [t]
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    obtain ⟨a, b⟩ := key x h hx
    have c : 0 ≤ incE m x := le_trans (mul_nonneg h (by norm_num)) b
    rw [abs_of_nonneg (by linarith only [a]), abs_of_nonneg c]
    linarith only [a, b, h]
  · rw [abs_of_nonpos h] at hx
    obtain ⟨a, b⟩ := key (-x) (by linarith only [h]) hx
    have c : 0 ≤ incE m (-x) := le_trans (mul_nonneg (by linarith only [h]) (by norm_num)) b
    rw [incE_neg] at a b c
    rw [abs_of_nonpos (by linarith only [a]), abs_of_nonpos (by linarith only [c])]
    linarith only [a, b, h]

theorem one_cl : Cl (d64 0x3ff0000000000000) 1 := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  refine ⟨f, le_rfl, by norm_num, ?_⟩
  rw [show val (d64 0x3ff0000000000000) = val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) from rfl, e]; norm_num

/-- `E(1, φ) = sin φ` up to `π/2`. -/
theorem one_at {σ : ℝ} (h1 : σ ≤ 1) : incE 1 (Real.arcsin √σ) = √σ * 1 := by
  rw [incE_one (Real.arcsin_nonneg.2 (Real.sqrt_nonneg _)) (Real.arcsin_le_pi_div_two _),
    Real.sin_arcsin (by linarith only [Real.sqrt_nonneg σ]) (Real.sqrt_le_one.2 h1), mul_one]

/-- **`|k| = 1`.** -/
theorem one2_spec {x : Binary32} (hx : F32.Fin32 x) {s c mf m1 : Binary64} (h : SC s c (F32.val x)) :
    Pow.Close32 (one2 x s c mf m1) (incE 1 (F32.val x)) 0 := by
  obtain ⟨l1, l2⟩ := ax_pi hx
  have a := one_at (Real.sin_sq_le_one (F32.val x))
  unfold one2 shF
  by_cases hp : ax x < 0x3fc90fdb#32
  · rw [ite_eq_left hp]
    exact smF_spec (incE_neg 1) h (by linarith only [l1 hp]) a one_cl
  · rw [ite_eq_right hp]
    obtain ⟨fX, eX⟩ := ext_spec hx
    have b : |val (extF x)| ≤ 2 ^ 128 := by
      rw [eX]; have := (F32.abs_val_lt x hx).le; rwa [show (128 : ℤ) = ((128 : ℕ) : ℤ) by norm_num, zpow_natCast] at this
    have k := one_at (σ := 1) le_rfl
    rw [Real.sqrt_one, Real.arcsin_one, one_mul] at k
    rw [← eX] at h a ⊢
    exact bgF_spec (ampE 1) fX h (by rw [eX]; exact l2 hp) b a one_cl k one_cl

variable {sinD cosD : Binary64 → Binary64} {p q : ℤ}

/-- **`ellint_2f`** is within one ulp. -/
theorem ell2F_spec (b b' : Bool) (hs : SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9) :
    Spec32 (ellF b (corE b') one2 sinD cosD) 0 := by
  refine ⟨fun k x hk hx h1 => ?_, fun k x hk h1 hx => ?_, fun k x h => ellF_nan b h⟩
  · by_cases hx1 : |F32.val x| < 1 / 2 ^ 12
    · rw [ellF_id b hk h1 (.inl ⟨hx, hx1⟩)]
      exact close_id hx (incE_tiny (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1) hx1)
    · rcases h1.lt_or_eq with h | h
      · exact ellF_reg (G := incE) hs hc hp hq b (corE_ok b') (fun m _ _ => ampE m) hk h hx (not_lt.1 hx1)
      · obtain ⟨s, c, hsc, e⟩ := ellF_one (cor := corE b') (one := one2) hs hc hp hq b hk h hx (not_lt.1 hx1)
        rw [e, show F32.val k ^ 2 = 1 by rw [← sq_abs, h]; norm_num]
        exact one2_spec hx hsc
  · refine ellF_id b hk h1 ?_
    rcases hx with hx | hx | hx
    · exact .inr (.inl hx)
    · exact .inr (.inr hx)
    · exact .inl ⟨hx.1, by rw [hx.2, abs_zero]; positivity⟩

end Mathri.Special.Ellint2.F32
