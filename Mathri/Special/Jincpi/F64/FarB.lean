/-
The far path of the binary64 `jincpi`, but for its sine: the scaling by `2^-3k`, of which the last rounding may be to a subnormal
number, and the value for a pair about the sine (`ampJ_spec`).
-/
module

public import Mathri.Special.Jincpi.F64.FarA
import Mathri.Special.F64.BackAbs
import Mathri.Special.F64.UlpRel
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.BesselI.F64 Mathri.Special.BesselJ.F64 Mathri.Special.RiemannZeta Mathri.Poly

set_option exponentiation.threshold 2000

/-- `v·2^(-3k)`: `2^-k` in the word, `4^-k` by a product. -/
def dnJ (v : Binary64) (K : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - K >>> 1).toNat * pF 0 K

private theorem zl {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

/-- The two factors. -/
private theorem dn_parts {v : Binary64} (fv : Fin64 v) {k : ℕ} (hk : k ≤ 511) (h0 : (2 : ℝ) ^ (-92 : ℤ) ≤ |val v|) (h1 : |val v| ≤ 2 ^ (10 : ℤ)) :
    ∃ v' : Binary64, dnJ v (BitVec.ofNat 64 (k * 2 ^ 53)) = v' * pF 0 (BitVec.ofNat 64 (k * 2 ^ 53)) ∧ Fin64 v' ∧ val v' = val v * 2 ^ (-(k : ℤ)) ∧
      Fin64 (pF 0 (BitVec.ofNat 64 (k * 2 ^ 53))) ∧ val (pF 0 (BitVec.ofNat 64 (k * 2 ^ 53))) = 2 ^ (-(2 * k : ℕ) : ℤ) ∧ |val v'| ≤ 2 ^ (10 : ℤ) := by
  have w : BitVec.ofNat 64 (k * 2 ^ 53) >>> 1 = BitVec.ofNat 64 (k * 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨f, e⟩ := dn_spec fv (k := k) (by omega) ((zl (by omega)).trans h0)
  obtain ⟨fP, vP⟩ := pF_spec (s := 0) (by norm_num) hk
  refine ⟨_, by unfold dnJ; rw [w], f, e, fP, by rw [vP]; norm_num, ?_⟩
  rw [e, abs_mul, abs_of_pos (two_zpow_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).trans h1

/-- **The scaling.** -/
theorem dnJ_spec {v : Binary64} (fv : Fin64 v) {k : ℕ} (hk : k ≤ 511) {z P : ℝ} (vz : val v = Model.roundAt fmt z) (h : |z - P| ≤ 29 / 2 ^ 59 * |P|)
    (h0 : 1 / 2 ^ 90 ≤ |P|) (h1 : |P| ≤ 8) :
    Fin64 (dnJ v (BitVec.ofNat 64 (k * 2 ^ 53))) ∧ |val (dnJ v (BitVec.ofNat 64 (k * 2 ^ 53))) - P * 2 ^ (-(3 * k : ℕ) : ℤ)| ≤ ulp (P * 2 ^ (-(3 * k : ℕ) : ℤ)) := by
  have u0 := ulp_ge P
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u0
  have P0 := abs_nonneg P
  have e90 : (1 : ℝ) / 2 ^ 90 = 2 ^ (-90 : ℤ) := by norm_num
  have fa : |val v - P| ≤ ulp P := by rw [vz]; exact faithful (h.trans (by linarith only [u0, P0]))
  have rel := ulp_le_rel_mul (v := P) ((zl (by norm_num : (-1000 : ℤ) ≤ -90)).trans (e90 ▸ h0))
  have a0 : (2 : ℝ) ^ (-92 : ℤ) ≤ |val v| := by
    have a := abs_sub_abs_le_abs_sub P (val v)
    rw [abs_sub_comm] at a
    rw [show (2 : ℝ) ^ (-92 : ℤ) = 1 / 2 ^ 92 by norm_num]
    linarith only [a, fa, rel, h0]
  have a1 : |val v| ≤ 2 ^ (10 : ℤ) := by
    have a := abs_le_of_sub (fa.trans rel)
    rw [show (2 : ℝ) ^ (10 : ℤ) = 1024 by norm_num]
    linarith only [a, h1]
  obtain ⟨v', eR, fv', vv', fP, vP, bv'⟩ := dn_parts fv hk a0 a1
  have fR : Fin64 (dnJ v (BitVec.ofNat 64 (k * 2 ^ 53))) := by
    rw [eR]
    refine mul_fin fv' fP ?_
    rw [vP, abs_mul, abs_of_pos (two_zpow_pos _)]
    exact ((mul_le_of_le_one_right (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).trans bv').trans (zl (by norm_num))
  refine ⟨fR, ?_⟩
  have e3 : (2 : ℝ) ^ (-(k : ℤ)) * 2 ^ (-(2 * k : ℕ) : ℤ) = 2 ^ (-(3 * k : ℕ) : ℤ) := by rw [← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have vR : val (dnJ v (BitVec.ofNat 64 (k * 2 ^ 53))) = Model.roundAt fmt (val v * 2 ^ (-(3 * k : ℕ) : ℤ)) := by
    rw [eR] at fR ⊢; rw [mul_val fR, vv', vP, mul_assoc, e3]
  have p3 := two_zpow_pos (-(3 * k : ℕ) : ℤ)
  rcases le_or_gt k 99 with hk' | hk'
  · -- nothing is lost
    have lo : ∀ {y : ℝ}, (2 : ℝ) ^ (-92 : ℤ) ≤ |y| → (2 : ℝ) ^ (-1022 : ℤ) ≤ |y * 2 ^ (-(3 * k : ℕ) : ℤ)| := by
      intro y hy
      rw [abs_mul, abs_of_pos p3]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hy p3.le)
      rw [← zpow_add₀ (by norm_num)]; exact zl (by omega)
    have P92 : (2 : ℝ) ^ (-92 : ℤ) ≤ |P| := (zl (by norm_num)).trans (e90 ▸ h0)
    rw [vR, roundAt_mul_two_zpow _ ((zl (by norm_num)).trans a0) (lo a0), roundAt_of_onGrid (onGrid_val fv), ← sub_mul, abs_mul, abs_of_pos p3,
      ulp_mul_two_zpow _ ((zl (by norm_num)).trans P92) (lo P92)]
    exact mul_le_mul_of_nonneg_right fa p3.le
  · -- `back_abs` for the sign that is positive
    have p1 := two_zpow_pos (-(k : ℤ))
    have key : ∀ {R : Binary64} {y σ : ℝ}, Fin64 R → |val R| ≤ 2 ^ (10 : ℤ) → val R = Model.roundAt fmt y * 2 ^ (-(k : ℤ)) → (2 : ℝ) ^ (-90 : ℤ) ≤ σ →
        |y - σ| ≤ 29 / 2 ^ 59 * σ → |val (R * pF 0 (BitVec.ofNat 64 (k * 2 ^ 53))) - σ * 2 ^ (-(3 * k : ℕ) : ℤ)| ≤ ulp (σ * 2 ^ (-(3 * k : ℕ) : ℤ)) := by
      intro R y σ fR' bR vR' s0 hs
      have σ0 : 0 < σ := (two_zpow_pos _).trans_le s0
      have y0 : (2 : ℝ) ^ (-91 : ℤ) ≤ y := by
        have := (abs_le.1 hs).1
        rw [show (2 : ℝ) ^ (-90 : ℤ) = 2 * 2 ^ (-91 : ℤ) by rw [show (-90 : ℤ) = 1 + -91 by norm_num, zpow_add₀ (by norm_num), zpow_one]] at s0
        linarith only [this, s0, σ0]
      have yp : 0 < y := (two_zpow_pos _).trans_le y0
      have vR2 : val R = Model.roundAt fmt (y * 2 ^ (-(k : ℤ))) := by
        rw [vR', roundAt_mul_two_zpow _ (by rw [abs_of_pos yp]; exact (zl (by norm_num)).trans y0)]
        rw [abs_of_pos (mul_pos yp p1)]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right y0 p1.le)
        rw [← zpow_add₀ (by norm_num)]; exact zl (by omega)
      have back := back_abs (σ := σ * 2 ^ (-(k : ℤ))) (z := y * 2 ^ (-(k : ℤ))) (k := (-(2 * k : ℕ) : ℤ)) fR' (bR.trans (zl (by norm_num))) fP vP vR2 (by omega)
        (mul_pos σ0 p1) (by
          rw [← sub_mul, abs_mul, abs_of_pos p1, ← mul_assoc]
          have := mul_le_mul_of_nonneg_right hs p1.le
          linarith only [this, two_zpow_pos (-1081 - (-(2 * k : ℕ) : ℤ))])
      rw [mul_assoc, e3] at back
      rcases back with ⟨-, b⟩ | ⟨b, -⟩
      · rwa [zpow_zero, one_mul] at b
      · exfalso
        have f : Fin64 (R * pF 0 (BitVec.ofNat 64 (k * 2 ^ 53))) := by
          refine mul_fin fR' fP ?_
          rw [vP, abs_mul, abs_of_pos (two_zpow_pos _)]
          exact ((mul_le_of_le_one_right (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).trans bR).trans (zl (by norm_num))
        rw [b, infOf64, ite_eq_right (not_lt.2 (mul_pos σ0 p3).le)] at f
        exact absurd f (by decide +kernel)
    rcases le_or_gt 0 P with hP | hP
    · rw [abs_of_nonneg hP] at h h0
      rw [eR]; exact key fv' bv' (by rw [vv', vz]) (e90 ▸ h0) h
    · rw [abs_of_neg hP] at h h0
      have r := key (R := -v') (y := -z) (σ := -P) (neg_fin fv') (by rw [val_neg fv', abs_neg]; exact bv')
        (by rw [val_neg fv', vv', vz, Model.roundAt_neg_nearest, neg_mul]) (e90 ▸ h0) (by rw [show -z - -P = -(z - P) by ring, abs_neg]; exact h)
      have f' : Fin64 (-v' * pF 0 (BitVec.ofNat 64 (k * 2 ^ 53))) := by
        refine mul_fin (neg_fin fv') fP ?_
        rw [vP, val_neg fv', abs_mul, abs_neg, abs_of_pos (two_zpow_pos _)]
        exact ((mul_le_of_le_one_right (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).trans bv').trans (zl (by norm_num))
      rw [eR] at fR ⊢
      rw [mul_val f', val_neg fv', neg_mul, Model.roundAt_neg_nearest, ← mul_val fR, neg_mul, ulp_neg, ← abs_neg] at r
      convert r using 2; ring

/-- The value for the pair `W` of the sine. -/
def ampJ (b : Bool) (x : Binary64) (W : Binary64 × Binary64) : Binary64 :=
  let K := kW (wd x)
  let B := bF (wd x)
  let y := d64 0x3ff0000000000000 / B
  let Y := y * pF 3 K
  let d := divP b B y kH (ampC b kH kL FarData.btJ (Y * Y))
  dnJ (farV b (ampF b B y d.1 d.2) W) K

/-- The amplitude polynomial. -/
noncomputable def betaJ (t : ℝ) : ℝ := 1 + t * t * pvF (fls FarData.btJ) (t * t)

private theorem btJ_abs : absF (fls FarData.btJ) ≤ 5 / 2 ^ 14 := by
  obtain ⟨-, -, l⟩ := wordsOK_spec FarData.btJ_ok
  have h : l1 FarData.btJZ * 2 ^ 14 ≤ 5 * 2 ^ 97 := by decide +kernel
  have h' : (l1 FarData.btJZ : ℝ) * 2 ^ 14 ≤ 5 * 2 ^ 97 := by exact_mod_cast h
  rw [le_div_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 97)
  rw [← mul_assoc, l, mul_comm _ (5 : ℝ)]; exact h'

theorem betaJ_mem {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 128 / 255) : 1 - 1 / 2 ^ 13 ≤ betaJ t ∧ betaJ t ≤ 1 + 1 / 2 ^ 13 := by
  have tt0 := mul_nonneg t0.le t0.le
  have tt : t * t ≤ (128 / 255) ^ 2 := by rw [pow_two]; exact mul_le_mul t1 t1 t0.le (by norm_num)
  have q := (abs_pvF_le (h := t * t) (by rw [abs_of_nonneg tt0]; exact tt.trans (by norm_num)) (fls FarData.btJ)).trans btJ_abs
  have m := mul_le_mul tt q (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg tt0, ← abs_mul, abs_of_nonneg tt0] at m
  have := abs_le.1 (m.trans (by norm_num : ((128 : ℝ) / 255) ^ 2 * (5 / 2 ^ 14) ≤ 1 / 2 ^ 13))
  unfold betaJ; constructor <;> linarith only [this.1, this.2]

/-- **The amplitude, the product and the scaling**, for a pair `W` about the sine `S`. -/
theorem ampJ_spec (b : Bool) {x : Binary64} (fx : Fin64 x)
    (hx : 255 / 16 ≤ val x) {W : Binary64 × Binary64} {S G δ ρ : ℝ} (w1 : Fin64 W.1) (w2 : Fin64 W.2) (wS : 1 / 2 ^ 71 ≤ |S|) (S1 : |S| ≤ 1)
    (we : |val W.1 + val W.2 - S| ≤ δ * |S|) (wl : |val W.2| ≤ 1 / 2 ^ 6 * (63 / 64 * |S|)) (δ0 : 0 ≤ δ) (ρ0 : 0 ≤ ρ) (hδ : δ + 2 * ρ ≤ 111 / 5 / 2 ^ 59)
    (hG : |G - CJ / (val x * √(val x)) * betaJ (8 / val x) * S| ≤ ρ * (CJ / (val x * √(val x)) * betaJ (8 / val x) * |S|)) :
    Fin64 (ampJ b x W) ∧ |val (ampJ b x W) - G| ≤ ulp G := by
  have x0 : 0 < val x := by linarith only [hx]
  unfold ampJ
  dsimp only
  obtain ⟨k, hk5, eK, fB, vB, B1, B4, fy, ey', -, -, fY, vY', r9⟩ := baseJ b fx hx
  rw [eK] at fY vY' ⊢
  generalize bF (wd x) = B at *
  have B0 : 0 < val B := by linarith only [B1]
  have t0 : 0 < 8 / val x := by positivity
  have t1 : 8 / val x ≤ 128 / 255 := by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx]
  obtain ⟨fT, eT⟩ := sq_near fY t0 (t1.trans (by norm_num)) vY' r9
  clear vY' r9
  generalize d64 0x3ff0000000000000 / B = y at *
  generalize y * pF 3 (BitVec.ofNat 64 (k * 2 ^ 53)) = Y at *
  have hβ := betaJ_mem t0 t1
  unfold betaJ at hβ hG
  generalize 8 / val x = t at *
  generalize Y * Y = T at *
  obtain ⟨fc, fl, hc, hl⟩ := kH_ok
  obtain ⟨hC0, hC1⟩ := CJ_mem
  have tt : t * t ≤ (128 / 255) ^ 2 := by rw [pow_two]; exact mul_le_mul t1 t1 t0.le (by norm_num)
  obtain ⟨P, -⟩ := ampC_spec b (h := t * t) fc fl fT hC0 (hC1.trans (by norm_num)) hc hl (mul_nonneg t0.le t0.le) (tt.trans (by norm_num)) eT (by decide)
    (wordsOK_spec FarData.btJ_ok).1 btJ_abs (by norm_num) ((mul_le_mul_of_nonneg_right tt (by norm_num)).trans (by norm_num))
  generalize 1 + t * t * pvF (fls FarData.btJ) (t * t) = β at *
  have V0 : 1 / 5 ≤ CJ * β := le_trans (by norm_num) (mul_le_mul hC0 hβ.1 (by norm_num) (by linarith only [hC0]))
  have V1 : CJ * β ≤ 1 := (mul_le_mul hC1 hβ.2 (by linarith only [hβ.1]) (by norm_num)).trans (by norm_num)
  have Q0 := divP_spec b P fB fy B1 B4.le ey' (by linarith only [V0]) (V1.trans (by norm_num)) (by norm_num) (by norm_num) le_rfl
  have b4 : 1 / 4 ≤ 1 / val B := one_div_le_one_div_of_le B0 B4.le
  have D0 : 1 / 20 ≤ CJ * β / val B := by rw [div_eq_mul_one_div (CJ * β)]; exact le_trans (by norm_num : (1 : ℝ) / 20 ≤ 1 / 5 * (1 / 4)) (mul_le_mul V0 b4 (by norm_num) (by linarith only [V0]))
  have D1 : CJ * β / val B ≤ 1 := (div_le_self (by linarith only [V0]) B1).trans V1
  have Q := ampF_gen b Q0 fB fy B1 B4.le ey' (le_trans (by norm_num) D0) (D1.trans (by norm_num)) (by norm_num) (by norm_num) le_rfl
  have s1 : 1 ≤ √(val B) := Real.one_le_sqrt.2 B1
  have s2 : √(val B) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [B4]⟩
  have s0 : 0 < √(val B) := by linarith only [s1]
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have p3 : (0 : ℝ) < 2 ^ (3 * k) := by positivity
  have sx : √(val x) = √(val B) * 2 ^ k := by
    rw [← vB, Real.sqrt_mul B0.le, show (2 : ℝ) ^ (2 * k) = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm], Real.sqrt_sq pk.le]
  have U0 : 1 / 40 ≤ CJ * β / val B / √(val B) := by rw [le_div_iff₀ s0]; linarith only [D0, s2]
  have U1 : CJ * β / val B / √(val B) ≤ 1 := (div_le_self (by linarith only [D0]) s1).trans D1
  have eU : CJ / (val x * √(val x)) * β = CJ * β / val B / √(val B) / 2 ^ (3 * k) := by
    rw [sx, ← vB, show (2 : ℝ) ^ (3 * k) = 2 ^ (2 * k) * 2 ^ k by rw [← pow_add]; congr 1; ring]; field_simp
  rw [eU] at hG
  set U := CJ * β / val B / √(val B)
  have hG' : |G * 2 ^ (3 * k) - U * S| ≤ ρ * (U * |S|) := by
    have := mul_le_mul_of_nonneg_right hG p3.le
    rw [← abs_of_pos p3, ← abs_mul, abs_of_pos p3] at this
    convert this using 1
    · congr 1; field_simp
    · field_simp
  have ρ1 : ρ ≤ 1 / 2 ^ 20 := by linarith only [hδ, δ0]
  obtain ⟨S', eS, dS, h3, h4⟩ := shift_sin (by linarith only [U0]) hG' we wl δ0 (by linarith only [hδ, ρ0]) ρ0 ρ1
  have ρS := mul_le_mul_of_nonneg_right ρ1 (abs_nonneg S)
  have sS : 1 / 2 ^ 72 ≤ |S'| := by
    have a := abs_sub_abs_le_abs_sub S S'
    rw [abs_sub_comm] at a
    linarith only [a, dS, wS, ρS]
  have sS1 : |S'| ≤ 2 := by
    have a := abs_sub_abs_le_abs_sub S' S
    linarith only [a, dS, S1, ρS]
  obtain ⟨g1, g2, g3, g4⟩ := mulW_spec b Q w1 w2 (le_trans (by norm_num) U0) (U1.trans (by norm_num)) le_rfl (by norm_num) (by norm_num)
    (le_trans (by norm_num) sS) sS1 h3 h4 (by linarith only [hδ])
  obtain ⟨fv, vv, -⟩ := op_add g1 g2 (g3.trans (by
    have T : (2 : ℝ) ^ 4 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [T]))
  obtain ⟨r1, r2⟩ := dnJ_spec (P := U * S') fv hk5 vv (g4.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (abs_nonneg _))) (by
      rw [abs_mul, abs_of_pos (by linarith only [U0])]
      exact le_trans (by norm_num) (mul_le_mul U0 sS (by norm_num) (by linarith only [U0]))) (by
      rw [abs_mul, abs_of_pos (by linarith only [U0])]
      exact (mul_le_mul U1 sS1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
  rw [← eS, show G * 2 ^ (3 * k) * 2 ^ (-(3 * k : ℕ) : ℤ) = G by rw [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ p3.ne', mul_one]] at r2
  exact ⟨r1, r2⟩

end Mathri.Special.Jincpi.F64
