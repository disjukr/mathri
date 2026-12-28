/-
The short Horner `cnHs` (`Mathri.Compoundn.cnHs`) as a straight-line word program (`gCnHs`) on
8 limbs of `U` and the word of the sign. It is defined for every `U` (the limbs of an arm that
is not taken are garbage), and computes `cnHs` for `U ≤ 2^236`.
-/
module

public import Mathri.IR.LinShrV
public import Mathri.IR.LinHorner
public import Mathri.Compoundn.F64.CR.Hs
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.Pow

variable {Γ₀ : List Ty}

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- One step of the short Horner: `c ± ⌊U·q/2^288⌋` in 8 limbs, `+` when `neg ≠ 0`. -/
def gCnHorStep (neg : ℕ) (U q : List ℕ) (c : ℕ) : Gen (List ℕ) := do
  let C ⇐ constLimbs c 8
  gHorSel 8 8 9 0 neg U q C

/-- **The short Horner** `cnHs` on the 8 limbs `U` and the sign word `neg`: `M` in 11 limbs. -/
def gCnHs (D : PAccData) (mask neg : ℕ) (U : List ℕ) : Gen (List ℕ) := do
  let cs := cnCs D
  let q4 ⇐ Gen.noted "Short Horner for |log2(1 +- u)|*2^320 with u = U/2^288 <= 2^-52, from five"
      (Gen.noted "coefficients, top one first."
      (constLimbs (cs.getD 4 0) 8))
  let q3 ⇐ gCnHorStep neg U q4 (cs.getD 3 0)
  let q2 ⇐ gCnHorStep neg U q3 (cs.getD 2 0)
  let q1 ⇐ gCnHorStep neg U q2 (cs.getD 1 0)
  let q0 ⇐ gCnHorStep neg U q1 (cs.getD 0 0)
  let P ⇐ Gen.noted "\nM = floor(U*q/2^223)." (mulLimbs mask U q0)
  let c31 ⇐ Gen.emit (.const (ow 31))
  let M ⇐ shrWin mask c31 ((P.drop 6).take 10)
  let zr ⇐ Gen.emit (.const 0)
  return M ++ [zr, zr]

/-- The exact value of one step. -/
def cnStepV (nb : Bool) (U q c : ℕ) : ℕ :=
  if nb then c + U * q / 2 ^ 288 else c - U * q / 2 ^ 288

/-- What a coefficient of the short Horner satisfies. -/
def CnCoefB (c : ℕ) : Prop := 2 ^ 250 ≤ c ∧ c + 2 ^ 210 ≤ 2 ^ 256

/-- **A step**: 8 limbs whatever the input, `cnStepV` under the bounds. -/
theorem gCnHorStep_spec (ρ₀ : Env Γ₀) {neg : ℕ} {nb : Bool} (U q : List ℕ) (c : ℕ)
    (hU : U.length = 8) (hq : q.length = 8) :
    Spec ρ₀ (gCnHorStep neg U q c)
      (fun vs => Has vs neg (ow (if nb then 1 else 0)) ∧ Limbs vs U ∧ Limbs vs q)
      (fun o vs => Limbs vs o ∧ o.length = 8 ∧ (CnCoefB c → lval vs U ≤ 2 ^ 236 →
        lval vs q < 2 ^ 256 →
        lval vs o = cnStepV nb (lval vs U) (lval vs q) c ∧
          cnStepV nb (lval vs U) (lval vs q) c < 2 ^ 256 ∧
          c - 2 ^ 204 ≤ cnStepV nb (lval vs U) (lval vs q) c)) := by
  unfold gCnHorStep
  refine Spec.start fun vs0 ⟨hneg, hUl, hql⟩ => ?_
  refine Spec.gen_step (constLimbs_spec ρ₀ c 8) (fun _ _ => trivial) fun C vs1 e1 ⟨hC1, hC2, hC3⟩ => ?_
  have h256 : (2 : ℕ) ^ (32 * 8) = 2 ^ 256 := by norm_num
  have hU0 : lval vs0 U < 2 ^ 256 := by have := lval_lt hUl; rwa [hU, h256] at this
  have hq0 : lval vs0 q < 2 ^ 256 := by have := lval_lt hql; rwa [hq, h256] at this
  have hP : lval vs0 U * lval vs0 q / 2 ^ (32 * 9 + 0) < 2 ^ (32 * 8) := by
    refine Nat.div_lt_of_lt_mul ?_
    calc lval vs0 U * lval vs0 q < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul'' hU0 hq0
      _ ≤ 2 ^ (32 * 9 + 0) * 2 ^ (32 * 8) := by
        rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  refine Spec.last (gHorSel_mod ρ₀ (nu := 8) (n := 8) (k := 9) (r := 0) (by norm_num) (by norm_num)
      (nb := nb) (U := lval vs0 U) (H := lval vs0 q) (A := c % 2 ^ (32 * 8)) hP)
    (fun vs hv => ⟨hneg.mono (e1.trans hv), LV.mono ⟨hUl, hU, rfl⟩ (e1.trans hv),
      LV.mono ⟨hql, hq, rfl⟩ (e1.trans hv), LV.mono ⟨hC1, hC2, hC3⟩ hv⟩) fun o vs hv ⟨ho1, ho2, ho3⟩ => ?_
  refine ⟨ho1, ho2, fun hc hUb hqb => ?_⟩
  rw [lval_mono hUl (e1.trans hv)] at hUb ⊢
  rw [lval_mono hql (e1.trans hv)] at hqb ⊢
  rw [show 32 * 9 + 0 = 288 by norm_num, h256] at ho3
  have ht : lval vs0 U * lval vs0 q / 2 ^ 288 ≤ 2 ^ 204 := by
    refine Nat.div_le_of_le_mul ?_
    calc lval vs0 U * lval vs0 q ≤ 2 ^ 236 * 2 ^ 256 := Nat.mul_le_mul hUb hqb.le
      _ = 2 ^ 288 * 2 ^ 204 := by rw [← pow_add, ← pow_add]
  obtain ⟨hc1, hc2⟩ := hc
  clear hP hU0 hq0
  unfold cnStepV
  generalize lval vs0 U * lval vs0 q / 2 ^ 288 = t at ho3 ht ⊢
  have hcm : c % 2 ^ 256 = c := Nat.mod_eq_of_lt (by omega)
  rw [hcm] at ho3
  rw [ho3]
  cases nb
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

/-- The coefficients of the short Horner are in range. -/
theorem cnCs_bounds {D : PAccData} (hD : PAccOK D) :
    ∃ d0 d1 d2 d3 d4 : ℕ, cnCs D = [d0, d1, d2, d3, d4] ∧ CnCoefB d0 ∧ CnCoefB d1 ∧
      CnCoefB d2 ∧ CnCoefB d3 ∧ CnCoefB d4 := by
  obtain ⟨hCl, hC, -, -⟩ := paCoefOK_spec hD.coef
  obtain ⟨c0, c1, c2, c3, c4, r, hl⟩ : ∃ a b c d e r, D.C = a :: b :: c :: d :: e :: r := by
    rcases hm : D.C with - | ⟨a, - | ⟨b, - | ⟨c, - | ⟨d, - | ⟨e, r⟩⟩⟩⟩⟩
    all_goals first
      | exact ⟨a, b, c, d, e, r, rfl⟩
      | (rw [hm] at hCl; simp at hCl)
  have key : ∀ c : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
      |(c : ℝ) - 2 ^ 288 / ((j : ℕ) * Real.log 2)| ≤ 1 → CnCoefB (c / 2 ^ 33) := by
    intro c j hj1 hj h
    have hl1 := Mathri.Real.log2_gt
    have hl2 : Real.log 2 < 7 / 10 := by
      have := Real.log_two_lt_d9; linarith only [this]
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hj5 : (j : ℝ) ≤ 5 := by exact_mod_cast hj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjL : (0 : ℝ) < j * Real.log 2 := mul_pos hj0 (by linarith only [hl1])
    have a := abs_le.1 h
    have lo : (2 : ℝ) ^ 285 ≤ 2 ^ 288 / (j * Real.log 2) := by
      rw [le_div_iff₀ hjL]
      have h1 : (j : ℝ) * Real.log 2 ≤ 5 * (7 / 10) :=
        mul_le_mul hj5 hl2.le (by linarith only [hl1]) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 ^ 285 by positivity)
      exact h2.trans (by norm_num)
    have hi : (2 : ℝ) ^ 288 / (j * Real.log 2) ≤ 2 ^ 288 * (3 / 2) := by
      rw [div_le_iff₀ hjL]
      have h1 : 1 * (69 / 100) ≤ (j : ℝ) * Real.log 2 :=
        mul_le_mul hj1' (by linarith only [hl1]) (by norm_num) hj0.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 ^ 288 * (3 / 2) by positivity)
      exact le_trans (by norm_num) h2
    have c1 : 2 ^ 283 ≤ c := by
      have e : (2 : ℝ) ^ 283 + 1 ≤ 2 ^ 285 := by norm_num
      have : (2 : ℝ) ^ 283 ≤ c := by linarith only [a.1, lo, e]
      exact_mod_cast this
    have c2 : c ≤ 2 ^ 289 - 2 ^ 250 := by
      have e : (2 : ℝ) ^ 288 * (3 / 2) + 1 ≤ 2 ^ 289 - 2 ^ 250 := by norm_num
      have : (c : ℝ) ≤ ((2 ^ 289 - 2 ^ 250 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by norm_num))]
        push_cast
        linarith only [a.2, hi, e]
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]; exact c1
    · have h1 : c / 2 ^ 33 ≤ (2 ^ 289 - 2 ^ 250) / 2 ^ 33 := Nat.div_le_div_right c2
      have e : (2 ^ 289 - 2 ^ 250) / 2 ^ 33 + 2 ^ 210 ≤ 2 ^ 256 := by norm_num
      omega
  have g : ∀ j < 5, |(D.C.getD j 0 : ℝ) - 2 ^ 288 / ((j + 1 : ℕ) * Real.log 2)| ≤ 1 :=
    fun j hj => hC j (by omega)
  have g0 := g 0 (by norm_num)
  have g1 := g 1 (by norm_num)
  have g2 := g 2 (by norm_num)
  have g3 := g 3 (by norm_num)
  have g4 := g 4 (by norm_num)
  rw [hl] at g0 g1 g2 g3 g4
  refine ⟨c0 / 2 ^ 33, c1 / 2 ^ 33, c2 / 2 ^ 33, c3 / 2 ^ 33, c4 / 2 ^ 33,
    by unfold cnCs; rw [hl]; rfl, key c0 1 (by norm_num) (by norm_num) g0,
    key c1 2 (by norm_num) (by norm_num) g1, key c2 3 (by norm_num) (by norm_num) g2,
    key c3 4 (by norm_num) (by norm_num) g3, key c4 5 (by norm_num) (by norm_num) g4⟩

/-- **The short Horner as a word program**: 11 limbs below `2^288` whatever the input, `cnHs` for
`U ≤ 2^236`. -/
theorem gCnHs_spec (ρ₀ : Env Γ₀) {D : PAccData} (hD : PAccOK D) {mask one neg : ℕ} {nb : Bool}
    (U : List ℕ) (hU : U.length = 8) :
    Spec ρ₀ (gCnHs D mask neg U)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs neg (ow (if nb then 1 else 0)) ∧
        Limbs vs U)
      (fun o vs => Limbs vs o ∧ o.length = 11 ∧ lval vs o < 2 ^ 288 ∧
        (lval vs U ≤ 2 ^ 236 → lval vs o = cnHs D nb (lval vs U))) := by
  obtain ⟨d0, d1, d2, d3, d4, hcs, b0, b1, b2, b3, b4⟩ := cnCs_bounds hD
  unfold gCnHs
  simp only [hcs]
  refine Spec.start fun vs0 ⟨hm, hone, hneg, hUl⟩ => ?_
  set Uv := lval vs0 U with hUv
  have c4 : d4 < 2 ^ 256 := by have := b4.2; omega
  refine Spec.gen_step (constLimbs_spec ρ₀ d4 8) (fun _ _ => trivial)
    fun q4 vs1 e1 ⟨h41, h42, h43⟩ => ?_
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le c4 (by norm_num))] at h43
  refine Spec.gen_step (gCnHorStep_spec ρ₀ (nb := nb) U q4 d3 hU h42)
    (fun vs hv => ⟨hneg.mono (by ext_tac),
      Limbs.mono hUl (by ext_tac), Limbs.mono h41 hv⟩)
    fun q3 vs2 e2 ⟨h31, h32, h33⟩ => ?_
  refine Spec.gen_step (gCnHorStep_spec ρ₀ (nb := nb) U q3 d2 hU h32)
    (fun vs hv => ⟨hneg.mono (by ext_tac),
      Limbs.mono hUl (by ext_tac), Limbs.mono h31 hv⟩)
    fun q2 vs3 e3 ⟨h21, h22, h23⟩ => ?_
  refine Spec.gen_step (gCnHorStep_spec ρ₀ (nb := nb) U q2 d1 hU h22)
    (fun vs hv => ⟨hneg.mono (by ext_tac),
      Limbs.mono hUl (by ext_tac), Limbs.mono h21 hv⟩)
    fun q1 vs4 e4 ⟨h11, h12, h13⟩ => ?_
  refine Spec.gen_step (gCnHorStep_spec ρ₀ (nb := nb) U q1 d0 hU h12)
    (fun vs hv => ⟨hneg.mono (by ext_tac),
      Limbs.mono hUl (by ext_tac), Limbs.mono h11 hv⟩)
    fun q0 vs5 e5 ⟨h01, h02, h03⟩ => ?_
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) U q0 (by rw [hU, h02]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hUl (by ext_tac), Limbs.mono h01 hv⟩)
    fun P vs6 e6 ⟨hP1, hP2, hP3⟩ => ?_
  rw [hU, h02] at hP2
  refine Spec.emit_step (w := ow 31) (fun _ _ => rfl) fun c31 vs7 e7 hc => ?_
  have hW : Limbs vs7 ((P.drop 6).take 10) :=
    Limbs.mono (Limbs.take (Limbs.drop hP1 6) 10) (by ext_tac)
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := mask) (k := c31) (K := ow 31) (r := 31) rfl
      (by norm_num) ((P.drop 6).take 10))
    (fun vs hv => ⟨hm.mono (by ext_tac), hc.mono hv, Limbs.mono hW hv⟩)
    fun M vs8 e8 ⟨hM1, hM2, hM3⟩ => ?_
  have hWn : ((P.drop 6).take 10).length = 10 := by simp [hP2]
  rw [hWn] at hM2 hM3
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs9 e9 hzr => ?_
  refine Spec.ret fun vs hv => ?_
  have hz : Has vs zr 0 := hzr.mono hv
  have hzl : Limbs vs [zr, zr] :=
    Limbs.append (Limbs.of_has hz (by decide)) (Limbs.of_has hz (by decide))
  have hMl : Limbs vs M := Limbs.mono hM1 (by ext_tac)
  have hUv' : lval vs U = Uv := lval_mono hUl (by ext_tac)
  have hz2 : lval vs [zr, zr] = 0 := by simp only [lval, hz.2]; rfl
  have hMz : lval vs (M ++ [zr, zr]) = lval vs M := by
    rw [lval_append, hz2, Nat.mul_zero, Nat.add_zero]
  have hMb : lval vs M < 2 ^ 288 := by
    have := lval_lt hMl; rwa [hM2] at this
  refine ⟨hMl.append hzl, by simp [hM2], by rw [hMz]; exact hMb, fun hb => ?_⟩
  rw [hUv'] at hb
  rw [hUv', hMz]
  -- the values of the steps
  have v4 : lval vs1 q4 = d4 := h43
  have hU1 : lval vs1 U = Uv := lval_mono hUl e1
  have s3 := h33
  rw [lval_mono hUl (show Ext vs0 vs2 by ext_tac), lval_mono h41 e2, v4, ← hUv] at s3
  obtain ⟨v3, m3, -⟩ := s3 b3 hb c4
  have s2 := h23
  rw [lval_mono hUl (show Ext vs0 vs3 by ext_tac), lval_mono h31 e3, v3, ← hUv] at s2
  obtain ⟨v2, m2, -⟩ := s2 b2 hb m3
  have s1 := h13
  rw [lval_mono hUl (show Ext vs0 vs4 by ext_tac), lval_mono h21 e4, v2, ← hUv] at s1
  obtain ⟨v1, m1, -⟩ := s1 b1 hb m2
  have s0 := h03
  rw [lval_mono hUl (show Ext vs0 vs5 by ext_tac), lval_mono h11 e5, v1, ← hUv] at s0
  obtain ⟨v0, m0, -⟩ := s0 b0 hb m1
  rw [lval_mono hUl (show Ext vs0 vs6 by ext_tac), lval_mono h01 e6, v0, ← hUv] at hP3
  have hq0 : cnHs D nb Uv = Uv * cnStepV nb Uv (cnStepV nb Uv (cnStepV nb Uv
      (cnStepV nb Uv d4 d3) d2) d1) d0 / 2 ^ 223 := by
    unfold cnHs
    rw [hcs]
    simp only [cnHor, cnStepV]
  rw [hq0]
  set Q := cnStepV nb Uv (cnStepV nb Uv (cnStepV nb Uv (cnStepV nb Uv d4 d3) d2) d1) d0 with hQ
  have hPlt : Uv * Q < 2 ^ 492 := by
    calc Uv * Q ≤ 2 ^ 236 * Q := Nat.mul_le_mul_right _ hb
      _ < 2 ^ 236 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left m0 (by positivity)
      _ = 2 ^ 492 := by rw [← pow_add]
  have hMv : lval vs M = Uv * Q / 2 ^ 223 := by
    rw [lval_mono hM1 (show Ext vs8 vs by ext_tac), hM3,
      lval_mono (Limbs.take (Limbs.drop hP1 6) 10) (show Ext vs6 vs8 by ext_tac),
      lval_take (Limbs.drop hP1 6), lval_drop hP1, hP3,
      show 32 * 10 = 320 by norm_num, show 32 * 6 = 192 by norm_num,
      show 32 * (10 - 1) = 288 by norm_num]
    have h1 : Uv * Q / 2 ^ 192 < 2 ^ 320 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact hPlt.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    rw [Nat.mod_eq_of_lt h1, Nat.div_div_eq_div_mul, ← pow_add]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact hPlt.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  exact hMv

end Mathri.Compoundn
