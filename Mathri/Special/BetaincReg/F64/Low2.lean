/-
The numbers fraction 2 starts from on the low side: `x` or, where `D` is positive, the mean in its place (`LfX`, `lfx_ex`), and `1/max(L, G)`,
`G = √(ac/(a+c))` (`lfI_ok`).
-/
module

public import Mathri.Special.BetaincReg.F64.LowIn
public import Mathri.Special.BetaincReg.F64.LowT
public import Mathri.Special.BetaincReg.F64.Frac2R
public import Mathri.Special.BetaincReg.F64.Frac2F
import Mathri.Special.BetaincReg.F64.LowS
import Mathri.F64.EndsX
import Mathri.F64.Ovf
import Mathri.Special.BetaincReg.F64.LowN
import Mathri.Special.BetaincReg.F64.LowMean
import Mathri.Special.BetaincReg.F64.PhiL
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- `Z` stands for `X` and is not above the mean. -/
structure LfX (a c X D Z B : ℝ) : Prop where
  z0 : 0 < Z
  z1 : Z < 1
  hB : B = (a + c) * Z - a
  B0 : B ≤ 0
  dx : |X - Z| ≤ 1 / 2 ^ 108 * Z
  dy : |X - Z| ≤ 1 / 2 ^ 108 * (1 - Z)
  dD : |D - B| ≤ 1 / 2 ^ 106
  bD : |B| ≤ |D|
  hP : |lPhi a c D - lPhi a c B| ≤ 1 / 2 ^ 209
  hs : B = D ∧ Z = X ∨ B = 0 ∧ 0 < D

theorem lfx_ex {a c X D : ℝ} (a0 : 8 ≤ a) (c0 : 8 ≤ c) (x0 : 0 < X) (x1 : X < 1) (hD : D = (a + c) * X - a) (d1 : D ≤ 1 / 2 ^ 106) : ∃ Z B, LfX a c X D Z B := by
  have ap : 0 < a := by linarith only [a0]
  have cp : 0 < c := by linarith only [c0]
  have s0 := add_pos ap cp
  rcases le_or_gt D 0 with g | g
  · exact ⟨X, D, x0, x1, hD, g, by rw [sub_self, abs_zero]; positivity, by rw [sub_self, abs_zero]; have := sub_pos.2 x1; positivity,
      by rw [sub_self, abs_zero]; positivity, le_rfl, by rw [sub_self, abs_zero]; positivity, .inl ⟨rfl, rfl⟩⟩
  · have e : X - a / (a + c) = D / (a + c) := by rw [hD]; field_simp
    have e2 : 1 - a / (a + c) = c / (a + c) := by field_simp; ring
    have k : ∀ z : ℝ, 8 ≤ z → |X - a / (a + c)| ≤ 1 / 2 ^ 108 * (z / (a + c)) := fun z hz => by
      rw [e, abs_div, abs_of_pos g, abs_of_pos s0, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ s0.le
      norm_num at d1 ⊢; linarith only [d1, hz]
    refine ⟨a / (a + c), 0,
        by positivity, by rw [div_lt_one s0]; linarith only [cp], by field_simp; ring, le_rfl, k a a0, by rw [e2]; exact k c c0, by rw [sub_zero, abs_of_pos g]; exact d1,
      by rw [abs_zero]; exact abs_nonneg D, ?_, .inr ⟨rfl, g⟩⟩
    have p1 := phi_small a0 c0 (D := D) (by rw [abs_of_pos g]; exact d1)
    have p2 := phi_small a0 c0 (D := 0) (by rw [abs_zero]; positivity)
    exact ((abs_sub _ _).trans (add_le_add p1 p2)).trans (by norm_num)

variable {a c X D Z B : ℝ}

/-- Where the exponent is not large, `x` is not small. -/
theorem LfX.lo (h : LfX a c X D Z B) (a0 : 8 ≤ a) (c0 : 8 ≤ c) (hP : lPhi a c B ≤ 1251) :
    a ≤ 2 ^ 228 * ((a + c) * Z) ∧ (2 ^ 20 < a → a ≤ 2 * ((a + c) * Z)) := by
  have ap : 0 < a := by linarith only [a0]
  have cp : 0 < c := by linarith only [c0]
  have s0 := add_pos ap cp
  have b1 : -a < B := by rw [h.hB]; linarith only [mul_pos s0 h.z0]
  have u1 : -1 < B / a := by rw [lt_div_iff₀ ap]; linarith only [b1]
  have u0 : B / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.B0 ap.le
  have v0 : 0 ≤ -B / c := div_nonneg (by linarith only [h.B0]) cp.le
  have p2 := mul_nonneg cp.le (psi_lo (U := -B / c) (by linarith only [v0])).1
  obtain ⟨p, q, -⟩ := psi_lo u1
  have U : (a + c) * Z = (1 + B / a) * a := by rw [h.hB]; field_simp; ring
  have hU : a * (B / a - Real.log (1 + B / a)) ≤ 1251 := by unfold lPhi at hP; linarith only [hP, p2]
  rw [U]
  generalize B / a = w at *
  constructor
  · have : 1 / 2 ^ 228 ≤ 1 + w := by
      by_contra! hc
      have l := Real.log_le_log (by linarith only [u1]) hc.le
      rw [one_div, Real.log_inv, Real.log_pow] at l
      have l2 := Real.log_two_gt_d9
      have q := mul_le_mul_of_nonneg_left (show 157 ≤ w - Real.log (1 + w) by push_cast at l; linarith only [l, l2, u1]) ap.le
      linarith only [q, hU, a0]
    have := mul_le_mul_of_nonneg_right this ap.le
    norm_num at this ⊢; linarith only [this]
  · intro ha
    by_contra! hc
    have w2 : w < -(1 / 2) := by
      by_contra! g
      have := mul_le_mul_of_nonneg_right g ap.le
      linarith only [this, hc]
    have : 1 / 8 ≤ w - Real.log (1 + w) := le_trans (by nlinarith only [w2]) (q u0)
    have := mul_le_mul_of_nonneg_left this ap.le
    norm_num at ha; linarith only [this, hU, ha]

/-! ## `1/max(L, G)` -/

/-- `1/max(L, √(1/c))`. -/
def lfI (a c d : Binary64) : Binary64 :=
  let g := ExecFloat.Binary.sqrt (dK 1 / ldC a c)
  dK 1 / (if g < -d then -d else g)

theorem div_fin' {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h0 : val y ≠ 0) (hr : |val x / val y| ≤ Model.toReal (Model.posMaxFinite fmt)) : Fin64 (x / y) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee fx fy ?_ hr
  cases hz : (ExecFloat.Binary.toModel y).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) h0

theorem lfI_ok {a c d : Binary64} (fa : Fin64 a) (fc : Fin64 c) (a0 : 8 ≤ val a) (c0 : 8 ≤ val c) (fd : Fin64 d) (l1 : -val d ≤ 2 ^ 700) :
    ∃ g : ℝ, |g - √(1 / uc (val a) (val c))| ≤ 1 / 2 ^ 40 * √(1 / uc (val a) (val c)) ∧ Fin64 (lfI a c d) ∧ |val (lfI a c d) * max (-val d) g - 1| ≤ 1 / 2 ^ 40 := by
  obtain ⟨fo, vo⟩ := dK1
  unfold lfI
  obtain ⟨fC, eC⟩ := ldC_ok fa fc a0 c0
  have ap : 0 < val a := by linarith only [a0]
  have cp : 0 < val c := by linarith only [c0]
  have Cp := c_pos ap cp
  have C1 : uc (val a) (val c) ≤ 1 / 4 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) a0
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) c0
    unfold uc; linarith only [h1, h2]
  have C0' : 1 / 2 ^ 1023 ≤ uc (val a) (val c) := by
    have h1 := one_div_le_one_div_of_le ap (val_le_1024 fa)
    have h2 := one_div_le_one_div_of_le cp (val_le_1024 fc)
    unfold uc
    exact le_trans (by norm_num) (add_le_add h1 h2)
  have C0 : 1 / 2 ^ 1024 ≤ uc (val a) (val c) := by
    have := one_div_le_one_div_of_le ap (val_le_1024 fa)
    have : 0 < 1 / val c := by positivity
    unfold uc; linarith
  generalize ldC a c = k at *
  have hC : (1 - 1 / 2 ^ 46) * uc (val a) (val c) ≤ val k ∧ val k ≤ (1 + 1 / 2 ^ 46) * uc (val a) (val c) := by
    have h : |val k - uc (val a) (val c)| ≤ (2 + 1 / 2 ^ 48) / 2 ^ 53 * |uc (val a) (val c)| + 1 / 2 ^ 1072 := eC
    rw [abs_of_pos Cp] at h
    have g2 : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 2 ^ 48 * uc (val a) (val c) := by
      have := mul_le_mul_of_nonneg_left C0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
      exact le_trans (by norm_num) this
    have := abs_le.1 (h.trans (add_le_add_right g2 _))
    norm_num at this ⊢; constructor <;> linarith only [this.1, this.2, Cp]
  generalize uc (val a) (val c) = C at *
  have k0 : 0 < val k := lt_of_lt_of_le (mul_pos (by norm_num) Cp) hC.1
  -- `1/c`
  have I0 : 0 < 1 / C := by positivity
  have I4 : 4 ≤ 1 / C := by rw [le_div_iff₀ Cp]; linarith only [C1]
  have I1 : 1 / C ≤ 2 ^ 1023 := by
    have := one_div_le_one_div_of_le (by positivity) C0'
    rwa [one_div_one_div] at this
  have q1 : (1 - 1 / 2 ^ 45) * (1 / C) ≤ 1 / val k ∧ 1 / val k ≤ (1 + 1 / 2 ^ 45) * (1 / C) := by
    rw [mul_one_div, mul_one_div, div_le_div_iff₀ Cp k0, div_le_div_iff₀ k0 Cp]
    norm_num at hC ⊢; constructor <;> linarith only [hC.1, hC.2, Cp]
  have fq : Fin64 (dK 1 / k) := div_fin' fo fC k0.ne' (by
    rw [vo, abs_of_pos (by positivity), posMax_eq]
    refine q1.2.trans ((mul_le_mul_of_nonneg_left I1 (by positivity)).trans (by norm_num)))
  have vq := div_val fC fq
  have eq := u_eta (val (dK 1) / val k)
  rw [← vq, vo, abs_of_pos (one_div_pos.2 k0)] at eq
  have e75 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 50 := by norm_num
  have q2 : (1 - 1 / 2 ^ 44) ^ 2 * (1 / C) ≤ val (dK 1 / k) ∧ val (dK 1 / k) ≤ (1 + 1 / 2 ^ 44) ^ 2 * (1 / C) := by
    have t := abs_le.1 eq
    generalize (1 : ℝ) / 2 ^ 1075 = e at *
    generalize 1 / C = I at *
    generalize 1 / val k = J at *
    norm_num at t q1 e75 ⊢; constructor <;> linarith only [t.1, t.2, q1.1, q1.2, e75, I4]
  -- its root
  have r0 : 0 ≤ val (dK 1 / k) := le_trans (by positivity) q2.1
  have fs := sqrt_fin fq r0
  have es := u_eta (√(val (dK 1 / k)))
  rw [← sqrt_val fq r0] at es
  have G2 : 2 ≤ √(1 / C) := Real.le_sqrt_of_sq_le (by linarith only [I4])
  have G1 : √(1 / C) ≤ 2 ^ 512 := by
    rw [Real.sqrt_le_left (by positivity)]; exact I1.trans (by norm_num)
  have s1 : (1 - 1 / 2 ^ 44) * √(1 / C) ≤ √(val (dK 1 / k)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt I0.le]; exact q2.1
  have s2 : √(val (dK 1 / k)) ≤ (1 + 1 / 2 ^ 44) * √(1 / C) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt I0.le]; exact q2.2
  have eg : |val (ExecFloat.Binary.sqrt (dK 1 / k)) - √(1 / C)| ≤ 1 / 2 ^ 42 * √(1 / C) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at es
    have t := abs_le.1 es
    generalize √(val (dK 1 / k)) = R at *
    generalize √(1 / C) = G at *
    generalize (1 : ℝ) / 2 ^ 1075 = e at *
    rw [abs_le]; norm_num at t s1 s2 e75 ⊢; constructor <;> linarith only [t.1, t.2, s1, s2, e75, G2]
  generalize ExecFloat.Binary.sqrt (dK 1 / k) = g at *
  generalize √(1 / C) = G at *
  refine ⟨val g, eg.trans (by norm_num; linarith only [G2]), ?_⟩
  -- the larger one
  have fn := neg_fin fd
  have vn : val (-d) = -val d := val_neg fd
  have g' := abs_le.1 eg
  have g1 : 1 ≤ val g := by norm_num at g'; linarith only [g'.1, G2]
  have g3 : val g ≤ 2 ^ 700 := by
    have : (2 : ℝ) ^ 513 ≤ 2 ^ 700 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have : (2 : ℝ) ^ 513 = 2 * 2 ^ 512 := by norm_num
    norm_num at g'; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = if g < -d then -d else g := ⟨_, rfl⟩
  have m : Fin64 M ∧ val M = max (-val d) (val g) := by
    rw [hM]
    split_ifs with t <;> rw [lt_iff fs fn, vn] at t
    · exact ⟨fn, by rw [vn, max_eq_left t.le]⟩
    · exact ⟨fs, by rw [max_eq_right (not_lt.1 t)]⟩
  change Fin64 (dK 1 / (if g < -d then -d else g)) ∧ |val (dK 1 / (if g < -d then -d else g)) * _ - 1| ≤ _
  rw [← hM]
  have m1 : 1 ≤ val M := by rw [m.2]; exact g1.trans (le_max_right _ _)
  have m2 : val M ≤ 2 ^ 700 := by rw [m.2]; exact max_le l1 g3
  have mp : 0 < val M := by linarith only [m1]
  have j1 : 1 / val M ≤ 1 := (div_le_one mp).2 m1
  obtain ⟨f, e⟩ := op_quo fo m.1 mp.ne' (by rw [vo, abs_of_pos (by positivity)]; exact j1.trans (one_le_pow₀ (by norm_num)))
  refine ⟨f, ?_⟩
  rw [vo, abs_of_pos (one_div_pos.2 mp)] at e
  rw [← m.2, show val (dK 1 / M) * val M - 1 = (val (dK 1 / M) - 1 / val M) * val M by field_simp, abs_mul, abs_of_pos mp]
  refine (mul_le_mul_of_nonneg_right e mp.le).trans ?_
  rw [add_mul, mul_assoc, one_div_mul_cancel mp.ne']
  have := mul_le_mul_of_nonneg_left m2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1075)
  exact (add_le_add_right this _).trans (by norm_num)

end Mathri.Special.BetaincReg.F64
