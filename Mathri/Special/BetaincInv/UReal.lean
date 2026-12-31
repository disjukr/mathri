/-
The uniform form for real numbers, `a, b ≥ 8`, `3|d| ≤ x·b + (1-x)·a`, `d = (a+b)·x - a`: the tail `J` on the side of `d` is `e^-E·T` within
`2^-26·J` (`ur_real`), `T` between `0.23·erfcx(√E)` and `0.581` (`uT_bd`), and the slope of `log J` in `log(x/(1-x))` is
`x^a·(1-x)^b/B(a, b)/J = e^-E/J·G(a+b)/(G(a)·G(b)·√(2πc))` (`dn_ue`), at least `5/4` (`slope_low`).
-/
module

public import Mathri.Special.BetaincReg.Unif
public import Mathri.Special.BetaincReg.F32.Out
public import Mathri.Special.BetaincReg.F32.MidE
import Mathri.Special.BetaincReg.Dens
import Mathri.Special.BetaincReg.F32.Mid
import Mathri.Special.Gelu.Real
import Mathri.Real.Erfcx
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincInv

open FloatLib.Numerics Mathri.Real Mathri.Special.GammaInc Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- `d/(x·b + (1-x)·a)`. -/
noncomputable def uw (a b x : ℝ) : ℝ := ((a + b) * x - a) / (x * b + (a - x * a))
/-- `E`. -/
noncomputable def uE (a b x : ℝ) : ℝ := ue a b (uw a b x)
/-- The correction. -/
noncomputable def uR (a b x : ℝ) : ℝ := sR (uc a b) (uw a b x) (um a b) * √(uc a b / (2 * Real.pi))
/-- `T`. -/
noncomputable def uT (s : Bool) (a b x : ℝ) : ℝ := 1 / 2 * erfcx √(uE a b x) + (if s then -1 else 1) * uR a b x

/-- What is known of the point. -/
structure UPt (a b x : ℝ) : Prop where
  a8 : 8 ≤ a
  b8 : 8 ≤ b
  x0 : 0 < x
  x1 : x < 1
  h3 : 3 * |(a + b) * x - a| ≤ x * b + (a - x * a)

section
variable {a b x : ℝ} {s : Bool}

theorem UPt.s0 (h : UPt a b x) : 0 < x * b + (a - x * a) := by
  have p1 := mul_pos h.x0 (by linarith only [h.b8] : 0 < b)
  have p2 := mul_pos (by linarith only [h.a8] : 0 < a) (by linarith only [h.x1] : 0 < 1 - x)
  linarith only [p1, p2]

theorem uE_eq (h : UPt a b x) : F32.eS a ((a + b) * x - a) + F32.eS b (-((a + b) * x - a)) = uE a b x :=
  eS_ue (by linarith only [h.a8]) (by linarith only [h.b8]) h.x0 h.x1

theorem uE_nonneg (h : UPt a b x) : 0 ≤ uE a b x := by
  have a0 : 0 < a := by linarith only [h.a8]
  have b0 : 0 < b := by linarith only [h.b8]
  have k1 := le_abs_self ((a + b) * x - a)
  have k2 := neg_abs_le ((a + b) * x - a)
  rw [← uE_eq h]
  have q : ∀ {a d : ℝ}, 0 < a → -(a / 2) ≤ d → 0 ≤ F32.eS a d := fun {a d} a0 h1 => by
    have hl : 1 / 2 ≤ 1 + d / a := by have : -(1 / 2) ≤ d / a := by rw [le_div_iff₀ a0]; linarith only [h1]
                                      linarith only [this]
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith only [hl] : 0 < 1 + d / a)) a0.le
    rw [add_sub_cancel_left, mul_div_cancel₀ _ a0.ne'] at this
    unfold F32.eS; linarith only [this]
  have p1 := mul_pos h.x0 b0
  have p2 := mul_pos a0 (by linarith only [h.x1] : 0 < 1 - x)
  have p3 := mul_pos h.x0 a0
  have p4 := mul_pos b0 (by linarith only [h.x1] : 0 < 1 - x)
  exact add_nonneg (q a0 (by linarith only [h.h3, k2, p1, p2, p3])) (q b0 (by linarith only [h.h3, k1, p1, p2, p4]))

/-- **What the uniform form approximates.** -/
theorem ur_real (h : UPt a b x) (h0 : s = false → (a + b) * x - a ≤ 0) (h1 : s = true → 0 ≤ (a + b) * x - a) :
    |Real.exp (-uE a b x) * uT s a b x - co s (betainc a b x)| ≤ 1 / 2 ^ 26 * co s (betainc a b x) := by
  have a0 : 0 < a := by linarith only [h.a8]
  have b0 : 0 < b := by linarith only [h.b8]
  have S00 := h.s0
  have k1 := le_abs_self ((a + b) * x - a)
  have k2 := neg_abs_le ((a + b) * x - a)
  have w1 : -(1 / 3) ≤ uw a b x := by unfold uw; rw [le_div_iff₀ S00]; linarith only [h.h3, k2]
  have w2 : uw a b x ≤ 1 / 3 := by unfold uw; rw [div_le_iff₀ S00]; linarith only [h.h3, k1]
  have ex : ux a b (uw a b x) = x := by
    have e1 : 1 + uw a b x = 2 * (x * b) / (x * b + (a - x * a)) := by
      unfold uw; rw [eq_div_iff S00.ne', add_mul, div_mul_cancel₀ _ S00.ne']; ring
    have e2 : 1 - uw a b x = 2 * (a - x * a) / (x * b + (a - x * a)) := by
      unfold uw; rw [eq_div_iff S00.ne', sub_mul, div_mul_cancel₀ _ S00.ne']; ring
    unfold ux
    rw [e1, e2, div_eq_iff (by
      have p1 := mul_pos h.x0 b0
      have p2 : 0 < a - x * a := by have := mul_pos a0 (by linarith only [h.x1] : 0 < 1 - x); linarith only [this]
      positivity)]
    field_simp; ring
  have eT : erfc √(ue a b (uw a b x)) = Real.exp (-ue a b (uw a b x)) * erfcx √(ue a b (uw a b x)) := by
    rw [erfc_eq_exp_mul_erfcx, Real.sq_sqrt (show 0 ≤ ue a b (uw a b x) from uE_nonneg h)]
  unfold uT uR uE
  cases s with
  | false =>
    have u := unif (w := uw a b x) h.a8 h.b8 w1 (div_nonpos_of_nonpos_of_nonneg (h0 rfl) S00.le)
    rw [ex, ua, eT] at u
    simp only [co, Bool.false_eq_true, ite_false]
    convert u using 2; ring
  | true =>
    have u := unif' (w := uw a b x) h.a8 h.b8 (div_nonneg (h1 rfl) S00.le) w2
    rw [ex, eT] at u
    simp only [co, ite_true]
    convert u using 2; ring

theorem uc_bd (h : UPt a b x) : 0 < uc a b ∧ uc a b ≤ 1 / 4 := by
  have a0 : 0 < a := by linarith only [h.a8]
  have b0 : 0 < b := by linarith only [h.b8]
  have h1 := one_div_le_one_div_of_le (by norm_num) h.a8
  have h2 := one_div_le_one_div_of_le (by norm_num) h.b8
  unfold uc; exact ⟨by positivity, by linarith only [h1, h2]⟩

/-- `c·E ≤ 1/2`. -/
theorem uc_E (h : UPt a b x) : uc a b * uE a b x ≤ 1 / 2 := by
  have a0 : 0 < a := by linarith only [h.a8]
  have b0 : 0 < b := by linarith only [h.b8]
  have r0 : 0 < a + b := by positivity
  have k := eS_le a0 b0 h.x0 h.x1
  rw [uE_eq h] at k
  have xy : 0 < x * (1 - x) := mul_pos h.x0 (by linarith only [h.x1])
  refine (mul_le_mul_of_nonneg_left k (uc_bd h).1.le).trans ?_
  have e : uc a b * (((a + b) * x - a) ^ 2 / ((a + b) * (x * (1 - x)))) = ((a + b) * x - a) ^ 2 / (a * b * (x * (1 - x))) := by
    unfold uc; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have q := pow_le_pow_left₀ (by positivity) h.h3 2
  rw [mul_pow, sq_abs] at q
  have e2 : (x * b + (a - x * a)) ^ 2 = ((a + b) * x - a) ^ 2 + 4 * (a * b * (x * (1 - x))) := by ring
  rw [e2] at q; linarith only [q]

/-- The sizes. -/
theorem uT_bd (h : UPt a b x) (hS : |sR (uc a b) (uw a b x) (um a b)| ≤ 81 / 200) :
    |uR a b x| ≤ 27 / 100 * erfcx √(uE a b x) ∧ √(uc a b / (2 * Real.pi)) ≤ 13 / 20 * erfcx √(uE a b x) ∧
      23 / 100 * erfcx √(uE a b x) ≤ uT s a b x ∧ uT s a b x ≤ 581 / 1000 := by
  obtain ⟨c0, c1⟩ := uc_bd h
  obtain ⟨qe, Sq⟩ := cor_le c0 c1 (uE_nonneg h) (uc_E h) hS
  have q0 := Real.sqrt_nonneg (uc a b / (2 * Real.pi))
  have q1 : √(uc a b / (2 * Real.pi)) ≤ 1 / 5 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    have := Real.pi_gt_d4
    norm_num at this ⊢; linarith only [this, c1]
  have e1 : erfcx √(uE a b x) ≤ 1 := by
    have h := Gelu.erfcx_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (Real.sqrt_nonneg (uE a b x))) (Real.sqrt_nonneg (uE a b x))
    rwa [show erfcx 0 = 1 by rw [erfcx, show erfc 0 = 1 by unfold erfc; rw [erf_zero]; ring]; simp] at h
  have r : |uR a b x| = |sR (uc a b) (uw a b x) (um a b)| * √(uc a b / (2 * Real.pi)) := by unfold uR; rw [abs_mul, abs_of_nonneg q0]
  have Sq2 : |uR a b x| ≤ 81 / 200 * √(uc a b / (2 * Real.pi)) := by rw [r]; exact mul_le_mul_of_nonneg_right hS q0
  rw [← r] at Sq
  have k := abs_le.1 Sq
  have l := abs_le.1 Sq2
  refine ⟨Sq, qe, ?_, ?_⟩ <;> unfold uT <;> cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    linarith only [k.1, k.2, l.1, l.2, q1, e1]

/-- **The density.** -/
theorem dn_ue (h : UPt a b x) : dn a b x = Real.exp (-uE a b x) * (Real.exp (lg a b) / √(2 * Real.pi * uc a b)) := by
  have a0 : 0 < a := by linarith only [h.a8]
  have b0 : 0 < b := by linarith only [h.b8]
  have r0 : 0 < a + b := by positivity
  have pp := Real.pi_pos
  have k := dn_fac (c := true) (d := true) (e := true) (fun _ => rfl) (fun _ => rfl) a0 b0 h.x0 h.x1
  simp only [nz, rz, hzz, oz, ez, ite_true] at k
  have e1 : a / (2 * Real.pi) * (b / (2 * Real.pi)) / ((a + b) / (2 * Real.pi)) = (2 * Real.pi * uc a b)⁻¹ := by
    unfold uc; field_simp; ring
  have e2 : a * Real.log (x * (a + b) / a) + b * Real.log ((1 - x) * (a + b) / b) + (0 + 0) = -uE a b x := by
    rw [← uE_eq h]; unfold F32.eS
    rw [show 1 + ((a + b) * x - a) / a = x * (a + b) / a by field_simp; ring, show 1 + -((a + b) * x - a) / b = (1 - x) * (a + b) / b by field_simp; ring]
    ring
  rw [k, e1, e2, Real.sqrt_inv, ← Real.exp_add, ← Real.exp_sub, show -lnG a + -lnG b - -lnG (a + b) = lg a b by unfold lg; ring]
  ring

/-- **The slope is at least `5/4`.** -/
theorem slope_low (h : UPt a b x) (hS : |sR (uc a b) (uw a b x) (um a b)| ≤ 81 / 200) (h0 : s = false → (a + b) * x - a ≤ 0)
    (h1 : s = true → 0 ≤ (a + b) * x - a) : 0 < co s (betainc a b x) ∧ 5 / 4 ≤ dn a b x / co s (betainc a b x) := by
  obtain ⟨c0, c1⟩ := uc_bd h
  obtain ⟨-, -, t0, t1⟩ := uT_bd (s := s) h hS
  have R := abs_le.1 (ur_real h h0 h1)
  have x0 := Real.exp_pos (-uE a b x)
  have ep := erfcx_pos √(uE a b x)
  have T0 : 0 < uT s a b x := by linarith only [t0, ep]
  have xT := mul_pos x0 T0
  have J0 : 0 < co s (betainc a b x) := by
    have := R.2; norm_num at this; linarith only [this, xT]
  refine ⟨J0, ?_⟩
  rw [le_div_iff₀ J0, dn_ue h]
  have g := (g_near h.a8 h.b8).2
  have p0 : 0 < √(2 * Real.pi * uc a b) := Real.sqrt_pos.2 (by positivity)
  have p1 : √(2 * Real.pi * uc a b) ≤ 1254 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have k := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 2 * Real.pi)
    have := Real.pi_lt_d4
    norm_num at this ⊢; linarith only [k, this]
  have q : 749 / 1000 ≤ Real.exp (lg a b) / √(2 * Real.pi * uc a b) := by rw [le_div_iff₀ p0]; linarith only [g, p1]
  have m := mul_le_mul_of_nonneg_left q x0.le
  have m2 := mul_le_mul_of_nonneg_left t1 x0.le
  have r := R.1
  norm_num at r; linarith only [r, m, m2, x0]
end

end Mathri.Special.BetaincInv
