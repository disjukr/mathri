/-
`a·(u - log(1 + u))` as a pair for `|u| > 1/16`, by the logarithm in pairs (`phL_spec`), and the choice between this and the polynomial of
`Mathri.Special.BetaincReg.F64.Phi` (`eph_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.Phi
public import Mathri.Special.BetaincReg.F64.LogExp
public import Mathri.Special.BetaincReg.F64.Log1m
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.F64.Abs
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-! ## The real function -/

/-- `u - log(1 + u)` from below. -/
theorem psi_lo {U : ℝ} (h : -1 < U) : 0 ≤ U - Real.log (1 + U) ∧ (U ≤ 0 → U ^ 2 / 2 ≤ U - Real.log (1 + U)) ∧
    (0 ≤ U → U ^ 2 / (2 * (1 + U)) ≤ U - Real.log (1 + U)) := by
  have p : 0 < 1 + U := by linarith only [h]
  have p0 : 0 ≤ U - Real.log (1 + U) := by linarith only [Real.log_le_sub_one_of_pos p]
  refine ⟨p0, fun hU => ?_, fun hU => ?_⟩
  · have h1 := Real.le_log_one_add_of_nonneg (x := -U / (1 + U)) (div_nonneg (by linarith only [hU]) p.le)
    rw [show 1 + -U / (1 + U) = (1 + U)⁻¹ by field_simp; ring, Real.log_inv, show 2 * (-U / (1 + U)) / (-U / (1 + U) + 2) = 2 * -U / (2 + U) by
      field_simp; ring] at h1
    have h2 : -U + U ^ 2 / 2 ≤ 2 * -U / (2 + U) := by
      rw [le_div_iff₀ (by linarith only [h]), show (-U + U ^ 2 / 2) * (2 + U) = 2 * -U + U * U ^ 2 / 2 by ring]
      linarith only [mul_nonneg (neg_nonneg.2 hU) (sq_nonneg U)]
    linarith only [h1, h2]
  · have h1 := Real.self_le_sinh_iff.2 (Real.log_nonneg (by linarith only [hU] : 1 ≤ 1 + U))
    rw [Real.sinh_log p] at h1
    rw [show U ^ 2 / (2 * (1 + U)) = U - (1 + U - (1 + U)⁻¹) / 2 by field_simp; ring]
    linarith only [h1]

/-- For `u` not small the function is not small either. -/
theorem psi_big {U : ℝ} (h : -1 < U) (hU : 1 / 17 ≤ |U|) : |U| ≤ 36 * (U - Real.log (1 + U)) ∧ 1 ≤ 612 * (U - Real.log (1 + U)) := by
  obtain ⟨-, h1, h2⟩ := psi_lo h
  rcases le_total U 0 with c | c
  · have := h1 c
    rw [abs_of_nonpos c] at hU ⊢
    have m := mul_le_mul_of_nonneg_left hU (neg_nonneg.2 c)
    rw [show -U * -U = U ^ 2 by ring] at m
    constructor <;> linarith only [this, m, hU]
  · have := h2 c
    rw [abs_of_nonneg c] at hU ⊢
    have m : U / 36 ≤ U ^ 2 / (2 * (1 + U)) := by
      rw [le_div_iff₀ (by linarith only [c])]
      have := mul_le_mul_of_nonneg_left hU c
      linarith only [this]
    constructor <;> linarith only [this, m, hU]

/-! ## The program -/

/-- `(u - log o)·min(a, 2^40)`. -/
noncomputable def phL (b : Bool) (a : Binary64) (u o : Pair) : Pair :=
  let o := if o.1 < d64 0x26f0000000000000 then (d64 0x26f0000000000000, d64 0) else o
  pMulD b (pAd2 u (pNeg (pMul b (lg2 b o) ln2P))) (if a < d64 0x4270000000000000 then a else d64 0x4270000000000000)

/-- `a (u - log o)`, `u = d/a`, `o = 1 + u`. -/
noncomputable def eph (b : Bool) (d : Pair) (a : Binary64) (u o : Pair) : Pair := if d64 0x3fb0000000000000 < ExecFloat.Binary.abs u.1 then phL b a u o else phS b d u

variable {b : Bool} {d u o : Pair} {a : Binary64} {D U U0 D0 O k : ℝ}

theorem phL_spec (b : Bool) (hu : Dw 0 u U0) (ho : Dw k o (1 + U)) (no : Nm o) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 10) (h1 : -1 < U) (hO : 1 / 2 ^ 399 ≤ 1 + U)
    (hU : 1 / 17 ≤ |U|) (hU' : |U| ≤ 2 ^ 600) (fa : Fin64 a) (A0 : 1 ≤ val a) (A1 : val a ≤ 2 ^ 40) (hD : D = val a * U)
    (eU : val a * |U0 - U| ≤ 1 / 2 ^ 90 * |D| + 1 / 2 ^ 107) :
    Da (1 / 2 ^ 67 * (val a * (U - Real.log (1 + U))) + 1 / 2 ^ 102 * |U| + 1 / 2 ^ 200) (phL b a u o) (val a * (U - Real.log (1 + U))) := by
  have O0 : 0 < 1 + U := lt_of_lt_of_le (by positivity) hO
  have O1 : 1 + U ≤ 2 ^ 601 := by have := (le_abs_self U).trans hU'; norm_num at this ⊢; linarith only [this]
  have aO : |1 + U| = 1 + U := abs_of_pos O0
  have rO : Rg (1 + U) := ⟨by rw [aO]; exact le_trans (by norm_num) hO, by rw [aO]; exact O1.trans (by norm_num)⟩
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x26f0000000000000) (q := 1 / 2 ^ 400) (by decide +kernel)
  obtain ⟨fm, vm⟩ := of_decodes (w := 0x4270000000000000) (q := 2 ^ 40) (by decide +kernel)
  push_cast at vc vm
  -- the clamps
  have c1 : ¬ o.1 < d64 0x26f0000000000000 := by
    rw [lt_iff ho.fh fc, not_lt, show val (d64 0x26f0000000000000) = 1 / 2 ^ 400 from vc]
    have h := (Dw.head ho (hk.trans (by norm_num))).2.2
    rw [aO] at h
    have := (abs_le.1 h).1
    have e : (1 : ℝ) / 2 ^ 400 = 1 / 2 * (1 / 2 ^ 399) := by norm_num
    rw [e]; linarith only [this, hO, O0]
  obtain ⟨z, hz, fz, vz⟩ : ∃ z, z = (if a < d64 0x4270000000000000 then a else d64 0x4270000000000000) ∧ Fin64 z ∧ val z = val a := by
    refine ⟨_, rfl, ?_⟩
    split_ifs with h
    · exact ⟨fa, rfl⟩
    · rw [lt_iff fa fm, not_lt] at h
      exact ⟨fm, le_antisymm h (A1.trans (le_of_eq (Eq.symm vm)))⟩
  unfold phL
  simp only [ite_eq_right c1, ← hz]
  -- the logarithm
  obtain ⟨p0, -⟩ := psi_lo h1
  obtain ⟨q1, q2⟩ := psi_big h1 hU
  have L0 := Mathri.Real.log2_pos
  have L1 := Real.log_two_lt_d9
  have L2 := Mathri.Real.log2_gt
  obtain ⟨l, hl⟩ : ∃ l, l = Real.logb 2 (1 + U) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log (1 + U) := ⟨_, rfl⟩
  have lΛ : l * Real.log 2 = Λ := by rw [hl, hΛ]; unfold Real.logb; exact div_mul_cancel₀ _ L0.ne'
  have l1 : |l| ≤ 601 := by
    rw [hl, abs_le]
    constructor
    · rw [Real.le_logb_iff_rpow_le (by norm_num) O0]
      refine le_trans (le_of_eq ?_) ((show (1 : ℝ) / 2 ^ 601 ≤ 1 / 2 ^ 399 by norm_num).trans hO)
      rw [Real.rpow_neg (by norm_num), one_div]; congr 1; exact_mod_cast Real.rpow_natCast 2 601
    · rw [Real.logb_le_iff_le_rpow (by norm_num) O0]
      refine O1.trans (le_of_eq ?_); exact_mod_cast (Real.rpow_natCast 2 601).symm
  have g1 := lg2_spec b ho no O0 rO (hk.trans (by norm_num))
  rw [← hl] at g1
  rw [← hΛ] at p0 q1 q2 ⊢
  have l2 : |l| ≤ 3 / 2 * |Λ| := by
    rw [← lΛ, abs_mul, abs_of_pos L0]
    have := mul_le_mul_of_nonneg_left (show (2 : ℝ) / 3 ≤ Real.log 2 by linarith only [L2]) (abs_nonneg l)
    linarith only [this]
  have y1 : |Λ| ≤ 37 * (U - Λ) := by
    have := T (abs_of_nonneg p0).le (le_refl |U|)
    have := T ((abs_neg _).trans_le (abs_of_nonneg p0).le) (le_refl |U|)
    rw [show -(U - Λ) + U = Λ by ring] at this
    linarith only [this, q1]
  have n0 := ln2P_ok.1
  have ne := n0.err
  have ns := n0.self
  have g1e := g1.err
  have g1s := g1.self
  generalize val ln2P.1 + val ln2P.2 = n at ne ns
  generalize val (lg2 b o).1 + val (lg2 b o).2 = t at g1e g1s
  rw [abs_of_pos L0] at ne
  have ne' : |n - Real.log 2| ≤ 1 / 2 ^ 104 := ne.trans (by norm_num; linarith only [L1])
  have n1 : |n| ≤ 1 := by
    have := T ne' (abs_of_pos L0).le; rw [sub_add_cancel] at this; norm_num at this; linarith only [this, L1]
  have te : |t - l| ≤ (3 / 2 * |Λ| + 65 + 3 / 2 * k) / 2 ^ 100 := g1e.trans (by gcongr)
  have t1 : |t| ≤ 2 ^ 10 := by
    have := T g1e l1; rw [sub_add_cancel] at this
    norm_num at this hk ⊢; linarith only [this, hk, l1]
  have g2 := pMul_any (M := 2 ^ 10) b g1s ns (by norm_num) (by norm_num) t1 (n1.trans (by norm_num))
  have tn : |t * n - Λ| ≤ (3 / 2 * |Λ| + 65 + 3 / 2 * k) / 2 ^ 100 * 1 + 3 / 2 * |Λ| * (1 / 2 ^ 104) := by
    rw [← lΛ, show t * n - l * Real.log 2 = (t - l) * n + l * (n - Real.log 2) by ring, lΛ]
    exact T (P te n1) (P l2 ne')
  have g3 := Da.to g2 tn
  have tn2 := T tn (le_refl |Λ|)
  rw [sub_add_cancel] at tn2
  have y0 := abs_nonneg Λ
  generalize |t * n| = tq at g3 tn2
  have g4 : Da ((8 * |Λ| + 100 + 2 * k) / 2 ^ 100) (pMul b (lg2 b o) ln2P) Λ := g3.mono (by norm_num at tn2 ⊢; linarith only [tn2, y0, k0])
  -- the sum
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |U0 - U| := ⟨_, rfl⟩
  rw [← hδ] at eU
  have δ0 : 0 ≤ δ := by rw [hδ]; exact abs_nonneg _
  have u0 := abs_nonneg U
  obtain ⟨A, hA⟩ : ∃ A, A = val a := ⟨_, rfl⟩
  rw [← hA] at vz A0 A1 hD eU ⊢
  have aD : |D| = A * |U| := by rw [hD, abs_mul, abs_of_nonneg (by linarith only [A0])]
  rw [aD] at eU
  have big : (2 : ℝ) ^ 602 ≤ 2 ^ 899 := by norm_num
  have δ1 : δ ≤ 1 / 2 ^ 50 * |U| + 1 := by
    have h1 := mul_le_mul_of_nonneg_right A0 δ0
    have h2 := mul_le_mul_of_nonneg_right A1 u0
    norm_num at eU h2 ⊢; linarith only [eU, h1, h2]
  have big1 : (2 : ℝ) ^ 20 ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e602 : (2 : ℝ) ^ 602 = 4 * 2 ^ 600 := by norm_num
  have y2 : |Λ| ≤ 602 := by
    rw [← lΛ]; refine (P l1 (abs_of_pos L0).le).trans ?_; linarith only [L1]
  have hu' : Da δ u U := (Da.to hu hδ.ge).mono (by rw [zero_div, zero_mul, zero_add])
  have b1 : |U| + δ ≤ 2 * 2 ^ 600 := by norm_num at δ1 hU' big1 ⊢; linarith only [δ1, hU', big1]
  have b2 : |-Λ| + (8 * |Λ| + 100 + 2 * k) / 2 ^ 100 ≤ 2 ^ 20 := by rw [abs_neg]; norm_num at hk ⊢; linarith only [y2, hk]
  obtain ⟨g5, -⟩ := Da.add hu' (Da.neg g4) (b1.trans (by linarith only [big, e602, big1])) (b2.trans (by linarith only [big, e602, big1]))
  rw [abs_neg, ← sub_eq_add_neg] at g5
  have g5s := g5.self
  have g5e := g5.err
  generalize pAd2 u (pNeg (pMul b (lg2 b o) ln2P)) = q at g5s g5e ⊢
  generalize val q.1 + val q.2 = s at g5s g5e
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = U - Λ := ⟨_, rfl⟩
  rw [← hΨ] at p0 q1 q2 y1 g5e ⊢
  have s1 : |s| ≤ 2 ^ 602 := by
    have := T g5e ((abs_of_nonneg p0).le.trans (show Ψ ≤ |U| + |Λ| by rw [hΨ]; linarith only [le_abs_self U, neg_abs_le Λ]))
    rw [sub_add_cancel] at this
    norm_num at this b1 b2 hU' big1 e602 ⊢; linarith only [this, b1, b2, hU', y2, big1]
  have az : |A| ≤ 2 ^ 602 := by rw [abs_of_nonneg (by linarith only [A0])]; exact A1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have aA : |A| = A := abs_of_nonneg (by linarith only [A0])
  have g6 := pMulD_wide (M := 2 ^ 602) b g5s fz (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by norm_num)) s1 (by rw [vz]; exact az)
    (by rw [vz]; exact (P s1 (aA.le.trans A1)).trans (by norm_num))
  rw [vz, show (2 : ℝ) ^ 602 / 2 ^ 870 = 1 / 2 ^ 268 by norm_num] at g6
  -- times `a`
  have A0' : 0 ≤ A := by linarith only [A0]
  have h := mul_le_mul_of_nonneg_left g5e A0'
  have near : |s * A - A * Ψ| = A * |s - Ψ| := by rw [show s * A - A * Ψ = A * (s - Ψ) by ring, abs_mul, aA]
  have R0 : 0 ≤ A * Ψ := mul_nonneg A0' p0
  have m1 := mul_le_mul_of_nonneg_left q1 A0'
  have m2 := mul_le_mul_of_nonneg_left q2 A0'
  have m3 := mul_le_mul_of_nonneg_left y1 A0'
  have m4 := mul_le_mul_of_nonneg_left hk A0'
  obtain ⟨R, hR⟩ : ∃ R, R = A * Ψ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = A * |U| := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = A * |Λ| := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = A * δ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = A * k := ⟨_, rfl⟩
  rw [show A * (δ + (8 * |Λ| + 100 + 2 * k) / 2 ^ 100 + 1 / 2 ^ 100 * (|U| + δ + (|Λ| + (8 * |Λ| + 100 + 2 * k) / 2 ^ 100))) =
    A * δ + (8 * (A * |Λ|) + 100 * A + 2 * (A * k)) / 2 ^ 100 +
      1 / 2 ^ 100 * (A * |U| + A * δ + (A * |Λ| + (8 * (A * |Λ|) + 100 * A + 2 * (A * k)) / 2 ^ 100)) by ring, ← hX, ← hY, ← hZ, ← hV] at h
  rw [show A * (36 * Ψ) = 36 * (A * Ψ) by ring, ← hX, ← hR] at m1
  rw [show A * (612 * Ψ) = 612 * (A * Ψ) by ring, mul_one, ← hR] at m2
  rw [show A * (37 * Ψ) = 37 * (A * Ψ) by ring, ← hY, ← hR] at m3
  rw [← hV] at m4
  rw [← hZ, ← hX] at eU
  rw [← hR] at R0 near ⊢
  have E1 : |s * A - R| ≤ 1 / 2 ^ 75 * R + 1 / 2 ^ 107 * (1 + 1 / 2 ^ 90) := by
    rw [near]; refine h.trans ?_
    norm_num at eU m4 ⊢; linarith only [eU, m1, m2, m3, m4, R0]
  have E2 := T E1 (abs_of_nonneg R0).le
  rw [sub_add_cancel] at E2
  refine Da.mono (Da.to g6 E1) ?_
  generalize |s * A| = w at E2 ⊢
  norm_num at E2 hU ⊢; linarith only [E2, R0, hU]

theorem eph_spec (b : Bool) (hd : Dw 0 d D0) (hu : Dw 0 u U0) (ho : Dw k o (1 + U)) (no : Nm o) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 10) (h1 : -1 < U)
    (hO : 1 / 2 ^ 399 ≤ 1 + U) (hU' : |U| ≤ 2 ^ 600) (hD0 : |D0| ≤ 2 ^ 600) (fa : Fin64 a) (A0 : 1 ≤ val a) (A1 : 1 / 17 ≤ |U| → val a ≤ 2 ^ 40)
    (hD : D = val a * U) (eD : |D0 - D| ≤ 1 / 2 ^ 90 * |D| + 1 / 2 ^ 107) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2 ^ 400) (δ2 : |D| * δ ≤ 1 / 2 ^ 230)
    (eU : |U0 - U| ≤ 1 / 2 ^ 90 * |U| + 3 / 2 ^ 109 / val a + δ) :
    Da (1 / 2 ^ 67 * (val a * (U - Real.log (1 + U))) + 1 / 2 ^ 102 * |U| + 1 / 2 ^ 200) (eph b d a u o) (val a * (U - Real.log (1 + U))) := by
  have A0' : 0 < val a := by linarith only [A0]
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x3fb0000000000000) (q := 1 / 16) (by decide +kernel)
  push_cast at vc
  have aD : |D| = val a * |U| := by rw [hD, abs_mul, abs_of_pos A0']
  have i1 : 3 / 2 ^ 109 / val a ≤ 3 / 2 ^ 109 := div_le_self (by positivity) A0
  have near : |U0 - U| ≤ 1 / 2 ^ 90 * |U| + 1 / 2 ^ 107 := eU.trans (by norm_num at i1 δ1 ⊢; linarith only [i1, δ1])
  have hh := (Dw.head hu (by norm_num)).2.2
  have tri := abs_le.1 (abs_abs_sub_abs_le U0 U)
  have tri' := abs_le.1 (abs_abs_sub_abs_le (val u.1) U0)
  have x0 := abs_nonneg U
  have x1 := abs_nonneg U0
  unfold eph
  split_ifs with h
  · rw [lt_iff fc (abs_fin hu.fh), val_abs hu.fh, show val (d64 0x3fb0000000000000) = 1 / 16 from vc] at h
    have w0 : 1 / 17 ≤ |U| := by norm_num at near hh ⊢; linarith only [tri.2, tri'.2, near, hh, h, x0, x1]
    refine phL_spec b hu ho no k0 hk h1 hO w0 hU' fa A0 (A1 w0) hD ?_
    have t := mul_le_mul_of_nonneg_left eU A0'.le
    have t1 := mul_le_mul (A1 w0) δ1 δ0 (by norm_num)
    rw [show val a * (1 / 2 ^ 90 * |U| + 3 / 2 ^ 109 / val a + δ) = 1 / 2 ^ 90 * |D| + 3 / 2 ^ 109 + val a * δ by rw [aD]; field_simp] at t
    norm_num at t t1 ⊢; linarith only [t, t1]
  · rw [lt_iff fc (abs_fin hu.fh), val_abs hu.fh, show val (d64 0x3fb0000000000000) = 1 / 16 from vc, not_lt] at h
    have w0 : |U0| ≤ 4096 / 65536 * (1 + 1 / 2 ^ 40) := by norm_num at hh ⊢; linarith only [tri'.1, hh, h, x1]
    exact (phS_spec b hd hu hD0 (by norm_num at w0 ⊢; linarith only [w0]) (by norm_num at near w0 ⊢; linarith only [tri.1, near, w0, x0]) A0 hD eD near (by
      have t := mul_le_mul_of_nonneg_left eU (abs_nonneg D)
      rw [show |D| * (1 / 2 ^ 90 * |U| + 3 / 2 ^ 109 / val a + δ) = 1 / 2 ^ 90 * (|D| * |U|) + 3 / 2 ^ 109 * |U| + |D| * δ by rw [aD]; field_simp] at t
      norm_num at t δ2 ⊢; linarith only [t, δ2, x0])).1

end Mathri.Special.BetaincReg.F64
