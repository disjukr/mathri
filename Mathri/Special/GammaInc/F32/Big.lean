/-
`a ≥ 8`: Temme's form around `x = a` (`temQ_ok`, `temP_ok`), and the series and the fraction further away (`farP_ok`, `farQ_ok`).
-/
module

public import Mathri.Special.GammaInc.F32.BigS
import Mathri.Special.GammaInc.Top
import Mathri.Special.Gelu.Real
import Mathri.Real.Erfcx
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data

private theorem half_ok : decodes wHalf (1 / 2) = true ∧ decodes w150 150 = true := by decide +kernel

theorem v150 : Fin64 (c64 w150) ∧ val (c64 w150) = 150 := by
  obtain ⟨f, v⟩ := of_decodes half_ok.2; exact ⟨f, by rw [v]; norm_num⟩

private theorem erfcx_z : erfcx 0 = 1 := by
  rw [erfcx, show erfc 0 = 1 by unfold erfc; rw [erf_zero]; ring]; simp

private theorem erfcx_ge {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 15) : 1 / 100 ≤ erfcx t := by
  refine le_trans ?_ (Gelu.erfcx_anti (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 15)) h)
  have k := Gelu.erfcx_lower (by norm_num : (0 : ℝ) ≤ 15)
  have p : √Real.pi ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_lt_four]
  have q : 1 ≤ 2 / √Real.pi := by rw [le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]; linarith only [p]
  norm_num at k; linarith only [k, q]

private theorem erfcx_near {E : Binary64} {e : ℝ} (hE : Nr 16384 E e) (h0 : e = 0 ∨ Mid e)
    (h200 : e ≤ 200) : Nr 540800 (ecF (ExecFloat.Binary.sqrt E)) (erfcx √e) := by
  have S := Nr.sqrt hE h0 (by norm_num)
  obtain ⟨f, s1, s2⟩ := S
  have t0 := Real.sqrt_nonneg e
  have p := erfcx_pos √e
  have le1 : ∀ t : ℝ, 0 ≤ t → erfcx t ≤ 1 := fun t ht => by
    rw [← erfcx_z]; exact Gelu.erfcx_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have v0 : 0 ≤ val (ExecFloat.Binary.sqrt E) := by
    have := (abs_le.1 s2).1; norm_num at this; linarith only [this, t0]
  have k : |erfcx (val (ExecFloat.Binary.sqrt E)) - erfcx √e| ≤ (16386 : ℝ) / 2 ^ 52 * erfcx √e := by
    rcases eq_or_lt_of_le t0 with h | h
    · rw [← h] at s2 ⊢
      have : val (ExecFloat.Binary.sqrt E) = 0 := by simpa using s2
      rw [this, sub_self, abs_zero]; have := erfcx_pos 0; positivity
    · refine (Gelu.erfcx_rel h (by positivity) (by norm_num) s2).trans (mul_le_mul_of_nonneg_right (by norm_num) p.le)
  have v20 : val (ExecFloat.Binary.sqrt E) ≤ 2 ^ 20 := by
    have h15 : √e ≤ 15 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [h200]
    have := (abs_le.1 s2).2; norm_num at this ⊢; linarith only [this, h15]
  obtain ⟨g, -, c⟩ := ecF_near f v0 v20
  refine ⟨g, by rw [abs_of_pos p], ?_⟩
  have k2 := (abs_le.1 k).2
  have s3 := abs_sub_le (val (ecF (ExecFloat.Binary.sqrt E))) (erfcx (val (ExecFloat.Binary.sqrt E))) (erfcx √e)
  norm_num at c k k2 s3 ⊢
  linarith only [c, k, k2, s3, p]

/-- The bracket: `erfcx(√e)/2 ± S·r`, near a `T` that is at least `0.48·r`. -/
private theorem brack {A W E : Binary64} {e w : ℝ} (fA : Fin64 A) (a8 : 8 ≤ val A) (aM : val A ≤ 2 ^ 128)
    (hW : Ab 3 W w |w|) (hw : |w| ≤ 1 / 3) (hE : Nr 16384 E e) (h0 : e = 0 ∨ Mid e) (h200 : e ≤ 200) (q : Bool) {T : ℝ}
    (eT : T = 1 / 2 * erfcx √e + if q then sm (1 / val A) (s0 :: S1) w * (1 / √(2 * Real.pi * val A)) else
      -(sm (1 / val A) (s0 :: S1) w * (1 / √(2 * Real.pi * val A)))) (hT : 12 / 25 * (1 / √(2 * Real.pi * val A)) ≤ T) :
    Nr 2170000 (c64 wHalf * ecF (ExecFloat.Binary.sqrt E) + if q then sF A W * rtF A else -(sF A W * rtF A)) T ∧ T ≤ 2 := by
  have a0 : 0 < val A := by linarith only [a8]
  have EC := erfcx_near hE h0 h200
  have hH : Nr 0 (c64 wHalf) (1 / 2) := by
    obtain ⟨f, v⟩ := of_decodes half_ok.1
    refine ⟨f, by rw [abs_of_pos (by norm_num)], ?_⟩
    rw [v]; norm_num
  have t0 := Real.sqrt_nonneg e
  have lo := erfcx_ge t0 (by rw [Real.sqrt_le_left (by norm_num)]; linarith only [h200])
  have hi : erfcx √e ≤ 1 := by
    rw [← erfcx_z]; exact Gelu.erfcx_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 t0) t0
  have H := hH.mul EC (mid_of (n := 10) (by norm_num) (by norm_num; linarith only [lo]) (by norm_num; linarith only [hi])) (by norm_num)
  have q1 : 1 ≤ 2 * Real.pi * val A := by
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le a0.le
    linarith only [this, a8]
  have r1 : 1 / √(2 * Real.pi * val A) ≤ 1 := (div_le_one (Real.sqrt_pos.2 (by positivity))).2 (Real.one_le_sqrt.2 q1)
  have r2 : 1 / 2 ^ 131 ≤ 1 / √(2 * Real.pi * val A) := by
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have := mul_le_mul (by linarith only [Real.pi_lt_four] : 2 * Real.pi ≤ 8) aM a0.le (by norm_num)
    exact this.trans (by norm_num)
  have R := (sF_near fA a8 aM hW hw).mul (rt_near fA a8 aM) (mid_of (n := 140) (by norm_num) (by norm_num at r2 ⊢; linarith only [r2])
    (by have : (1 : ℝ) ≤ 2 ^ 140 := one_le_pow₀ (by norm_num)
        linarith only [r1, this])) (by norm_num)
  set r := 1 / √(2 * Real.pi * val A)
  set s := sm (1 / val A) (s0 :: S1) w
  obtain ⟨R1, R2, R3⟩ := R
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) r2
  have hs := abs_le.1 R2
  have R' : Ab 540801 (if q then sF A W * rtF A else -(sF A W * rtF A)) (if q then s * r else -(s * r)) (3 / 5 * r) := by
    have w : ((146 + 5 + 1 : ℕ) : ℝ) / 2 ^ 52 * (3 / 5 * r) ≤ ((540801 : ℕ) : ℝ) / 2 ^ 52 * (3 / 5 * r) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    cases q
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨neg_fin R1, by rw [abs_neg]; exact R2, by rw [val_neg R1, ← neg_sub', abs_neg]; exact R3.trans w⟩
    · simp only [ite_true]
      exact ⟨R1, R2, R3.trans w⟩
  have hv : |(if q then s * r else -(s * r))| ≤ 3 / 5 * r := R'.2.1
  have hv' := abs_le.1 hv
  generalize (if q then s * r else -(s * r)) = i at *
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  refine ⟨?_, by rw [eT]; linarith only [hv'.2, hi, r1]⟩
  rw [eT]
  refine ((H.mono (m := 540801) (by norm_num) le_rfl).addK (K := 4) R' ?_ ?_ ?_ (by norm_num)).mono (by norm_num) le_rfl
  · rw [← eT]
    refine mid_of (n := 140) (by norm_num) (by norm_num at r2 ⊢; linarith only [r2, hT]) ?_
    rw [eT]; norm_num; linarith only [hv'.2, hi, r1]
  · rw [← eT, abs_of_pos T0]
  · rw [← eT]; push_cast; linarith only [hv'.1, hT, eT, T0]

/-- `E ≤ 150`: what `E` and `exp(-E)` are worth. -/
private theorem e_small {e : ℝ} {E : Binary64} (hE : Nr 16384 E e) (h : val E ≤ 150) :
    e ≤ 200 ∧ |val E - e| ≤ 151 / 2 ^ 38 := by
  obtain ⟨-, -, h2⟩ := hE
  have a := (abs_le.1 h2).1
  have b : e ≤ 150 * (1 + 1 / 2 ^ 30) := by norm_num at a ⊢; linarith only [a, h]
  exact ⟨by norm_num at b; linarith only [b], h2.trans (by norm_num at b ⊢; linarith only [b])⟩

private theorem split {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (s : ℝ) :
    Real.exp (-(a * phi l)) * (1 / 2 * erfcx √(a * phi l) + s * (1 / √(2 * Real.pi * a))) = erfc √(a * phi l) / 2 + ee a l * s := by
  rw [erfc_eq_exp_mul_erfcx, Real.sq_sqrt (mul_nonneg ha.le (phi_nonneg hl)), ee]; ring

/-- **Temme's form**, `Q` for `x ≥ a` and `P` for `x ≤ a`. -/
theorem tem_ok {K : Ker} (hK : KerOK K) {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (a8 : 8 ≤ val A) (aM : val A ≤ 2 ^ 128)
    (h1 : val A / 2 ≤ val X) (h2 : val X ≤ 2 * val A) (hd : val X = val A ∨ 1 / 2 ^ 200 ≤ |val X - val A|) (q : Bool)
    (hq : if q then val A ≤ val X else val X ≤ val A)
    (hE : val (eF A (X - A) ((X - A) / (X + A))) ≤ 150) :
    Rt (48 / 10 ^ 10) 1 (temF K q A ((X - A) / (X + A)) (eF A (X - A) ((X - A) / (X + A))))
      (if q then igammac (val A) (val X) else igamma (val A) (val X)) := by
  have a0 : 0 < val A := by linarith only [a8]
  have x0 : 0 < val X := by linarith only [a0, h1]
  obtain ⟨-, hW, -, w3, -⟩ := w_near fA fX a8 aM h1 h2 hd
  obtain ⟨E1, E2⟩ := e_near fA fX a8 aM h1 h2 hd
  set l := val X / val A with hl
  have xl : val X = val A * l := by rw [hl]; field_simp
  have l0 : 0 < l := by positivity
  have l1 : 1 / 2 ≤ l := by rw [hl, div_le_div_iff₀ (by norm_num) a0]; linarith only [h1]
  have l2 : l ≤ 2 := by rw [hl, div_le_iff₀ a0]; exact h2
  have e0 := mul_nonneg a0.le (phi_nonneg l0)
  obtain ⟨e200, eE⟩ := e_small E1 hE
  obtain ⟨-, g2, -⟩ := gOK a8
  set r := 1 / √(2 * Real.pi * val A) with hr
  have r0 : 0 < r := by positivity
  have ee1 : ee (val A) l = Real.exp (-(val A * phi l)) * r := by rw [ee, hr]; ring
  have p := Real.exp_pos (-(val A * phi l))
  have eep := ee_pos a0 l
  -- the bracket and what it approximates
  obtain ⟨T, eT, tT⟩ : ∃ T, T = 1 / 2 * erfcx √(val A * phi l) + (if q then sm (1 / val A) (s0 :: S1) (cw l) * r else
      -(sm (1 / val A) (s0 :: S1) (cw l) * r)) ∧
      |Real.exp (-(val A * phi l)) * T - (if q then igammac (val A) (val X) else igamma (val A) (val X))| ≤
        1 / 2 ^ 28 * (if q then igammac (val A) (val X) else igamma (val A) (val X)) := by
    refine ⟨_, rfl, ?_⟩
    cases q
    · simp only [Bool.false_eq_true, ite_false] at hq ⊢
      have t := temme_left a8 l1 (by rw [hl, div_le_one a0]; exact hq)
      rw [← xl] at t
      have := split a0 l0 (-(ss (val A) l))
      rw [neg_mul, mul_neg, ← sub_eq_add_neg _ (ee (val A) l * _)] at this
      rw [← this] at t
      exact t
    · simp only [ite_true] at hq ⊢
      have t := temme_right a8 (by rw [hl, one_le_div a0]; exact hq) l2
      rw [← xl] at t
      rw [← split a0 l0 (ss (val A) l)] at t
      exact t
  set R := (if q then igammac (val A) (val X) else igamma (val A) (val X)) with hR
  have hRl : 49 / 100 * ee (val A) l ≤ R := by
    rw [hR]
    cases q
    · simp only [Bool.false_eq_true, ite_false]
      have t := xdens_le_P a0 x0
      rw [xl, dens_eq a0 l0, ← xl] at t
      refine le_trans ?_ t
      have : val X * (ee (val A) l / l * Real.exp (-lnG (val A))) / val A = ee (val A) l * Real.exp (-lnG (val A)) := by
        rw [xl]; field_simp
      rw [xl, ← xl, this]
      have := mul_le_mul_of_nonneg_left g2 eep.le
      linarith only [this, eep]
    · simp only [ite_true]
      have t := dens_le_Q (by linarith only [a8] : 1 ≤ val A) x0
      rw [xl, dens_eq a0 l0, ← xl] at t
      refine le_trans ?_ t
      have k1 : ee (val A) l / 2 ≤ ee (val A) l / l := div_le_div_of_nonneg_left eep.le l0 l2
      have := mul_le_mul k1 g2 (by norm_num) (by positivity)
      linarith only [this]
  have R0 : 0 < R := lt_of_lt_of_le (by positivity) hRl
  have R1 : R ≤ 1 := by
    rw [hR]; cases q
    · exact igamma_le_one a0 x0.le
    · exact igammac_le_one a0 x0.le
  have hT : 12 / 25 * r ≤ T := by
    have t := (abs_le.1 tT).1
    refine le_of_mul_le_mul_left ?_ p
    rw [ee1] at hRl
    norm_num at t ⊢; linarith only [t, hRl, R0, mul_pos p r0]
  obtain ⟨B, Tb⟩ := brack fA a8 aM hW w3 E1 E2 e200 q eT hT
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have T2 : T ≤ 2 ^ 190 := Tb.trans (by norm_num)
  have X1 := ex_rt hK (d := 151 / 2 ^ 38) (T := -(eF A (X - A) ((X - A) / (X + A)))) (t := -(val A * phi l)) (neg_fin E1.1)
    (by rw [val_neg E1.1, ← neg_sub', abs_neg]; exact eE) (by norm_num) (by linarith only [e0])
  have M := X1.mul (nr_rt B T0.le 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((Real.exp_le_one_iff.2 (by linarith only [e0])).trans (by norm_num)) T2 (by norm_num)
  exact (M.near (d := 1 / 2 ^ 28) (by norm_num) (by norm_num) R0.le (by norm_num) tT).mono (by norm_num) le_rfl

end Mathri.Special.GammaInc.F32
