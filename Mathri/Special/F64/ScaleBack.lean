/-
A rounded value `RN(z)` times `2^k`, rounded again: within an ulp of `σ·2^k` where `z` is within
`3·2^-56` relatively of `σ`, in the subnormal range and past an overflow too (`sback_spec`). It is
`Mathri.F64.XLog.sscale` for a coarser `z`.
-/
module

public import Mathri.IR
public import Mathri.F64.Result
public import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Ovf
import Mathri.F64.Word
import Mathri.F64.Special
import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `R·C`, an overflow by the magnitude. -/
def sback (R C : Binary64) : Binary64 := if R < d64 0 then -(-R * C) else R * C

/-- `sback`. -/
def sbackIR {Γ : List Ty} (R C : Exp Γ .f64) : Exp Γ .f64 :=
  .unpack (ts := [.f64, .f64]) (names := ["R", "back"]) (.tcons R (.tcons C .tnil))
    (.ite (.lt64 (v# 1) (.f64 0)) (.neg64 (.mul64 (.neg64 (v# 1)) (v# 0))) (.mul64 (v# 1) (v# 0)))

attribute [local irreducible] ExecFloat.Binary.ofNatBits in
theorem sbackIR_eval {Γ : List Ty} (R C : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (sbackIR R C).evalP pool ρ = sback (R.evalP pool ρ) (C.evalP pool ρ) := by
  simp only [sbackIR, sback, Exp.evalP, Env.get, Env.pushT, List.reverseAux, d64, decide_eq_true_eq]

private theorem zl {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

/-- The sizes of a rounded value. -/
private theorem rn_size {σ z : ℝ} (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ σ) (h2 : |z - σ| ≤ 3 / 2 ^ 56 * σ) :
    |Model.roundAt fmt z - σ| ≤ ulp σ ∧ 2 ^ (-902 : ℤ) ≤ Model.roundAt fmt z := by
  have σ0 : 0 < σ := lt_of_lt_of_le (two_zpow_pos _) h1
  have hu := ulp_ge σ
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos σ0] at hu
  refine ⟨faithful (h2.trans (by linarith only [hu, σ0])), ?_⟩
  have g : OnGrid ((2 : ℝ) ^ (-902 : ℤ)) := by
    have := onGrid_of_int 1 (-902) (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul] at this
  refine rn_ge g ?_
  have e : (2 : ℝ) ^ (-900 : ℤ) = 4 * 2 ^ (-902 : ℤ) := by
    rw [show (-900 : ℤ) = 2 + -902 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have := (abs_le.1 h2).1
  have p := two_zpow_pos (-902)
  linarith only [this, h1, e, p, σ0]

/-- **A rounded value times `2^k`**, for a positive one. -/
theorem round_back {σ z : ℝ} {k : ℤ} (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ σ) (h2 : |z - σ| ≤ 3 / 2 ^ 56 * σ) :
    |Model.roundAt fmt (Model.roundAt fmt z * 2 ^ k) - σ * 2 ^ k| ≤ ulp (σ * 2 ^ k) := by
  have p := two_zpow_pos k
  have σ0 : 0 < σ := lt_of_lt_of_le (two_zpow_pos _) h1
  obtain ⟨hR, hRl⟩ := rn_size h1 h2
  have gR := onGrid_roundAt z
  have hu := ulp_ge σ
  set R := Model.roundAt fmt z
  have R0 : 0 < R := lt_of_lt_of_le (two_zpow_pos _) hRl
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ R := (zl (by norm_num)).trans hRl
  have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ := (zl (by norm_num)).trans h1
  have hs0 : 0 < σ * 2 ^ k := mul_pos σ0 p
  have hRk : |R * 2 ^ k - σ * 2 ^ k| ≤ ulp σ * 2 ^ k := by
    rw [← sub_mul, abs_mul, abs_of_pos p]; exact mul_le_mul_of_nonneg_right hR p.le
  have umin := ulp64_ge_min (σ * 2 ^ k)
  have e74 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  have p75 := two_zpow_pos (-1075)
  -- a value below the normal range is scaled down
  have kneg : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (-1022 : ℤ) ≤ v → v * 2 ^ k < 2 ^ (-1022 : ℤ) → k ≤ -1 := by
    intro v v0 hv h
    by_contra hc
    have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) (by omega)
    have h5 := mul_le_mul_of_nonneg_left h4 v0.le
    linarith only [h, hv, h5]
  -- there the first error is at most half the least ulp
  have small : σ * 2 ^ k < 2 ^ (-1022 : ℤ) → |R * 2 ^ k - σ * 2 ^ k| ≤ 2 ^ (-1075 : ℤ) := by
    intro h
    have h3 : |σ| < 2 ^ (-1022 - k) := by
      rw [abs_of_pos σ0, zpow_sub₀ (by norm_num), lt_div_iff₀ p]; exact h
    have hk1 := kneg σ σ0 n2 h
    have := ulp_le_of_lt σ0.ne' (by omega) h3
    refine hRk.trans ((mul_le_mul_of_nonneg_right this p.le).trans (le_of_eq ?_))
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  by_cases hN : (2 : ℝ) ^ (-1022 : ℤ) ≤ R * 2 ^ k
  · have e : Model.roundAt fmt (R * 2 ^ k) = R * 2 ^ k := by
      rw [roundAt_mul_two_zpow k (by rw [abs_of_pos R0]; exact n1)
        (by rw [abs_of_pos (mul_pos R0 p)]; exact hN), roundAt_of_onGrid gR]
    rw [e]
    by_cases hS : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ * 2 ^ k
    · rw [ulp_mul_two_zpow k (by rw [abs_of_pos σ0]; exact n2) (by rw [abs_of_pos hs0]; exact hS)]
      exact hRk
    · have := small (not_le.1 hS)
      linarith only [this, umin, e74, p75]
  · refine faithful ?_
    by_cases hS : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ * 2 ^ k
    · -- `R` fell just below the power of two `P`, so `z` is near it
      have hk1 := kneg R R0 n1 (not_le.1 hN)
      obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (-1022 - k) := ⟨_, rfl⟩
      have hPk : P * 2 ^ k = 2 ^ (-1022 : ℤ) := by
        rw [hP, ← zpow_add₀ (by norm_num)]; congr 1; ring
      have gP : OnGrid P := by
        have := onGrid_of_int 1 (-1022 - k) (by norm_num) (by omega)
        rwa [Int.cast_one, one_mul, ← hP] at this
      have hRP : R < P := by
        by_contra hc
        exact hN (hPk ▸ mul_le_mul_of_nonneg_right (not_lt.1 hc) p.le)
      have hσP : P ≤ σ := by
        by_contra hc
        have := mul_lt_mul_of_pos_right (not_le.1 hc) p
        rw [hPk] at this; exact absurd hS (not_le.2 this)
      have hzP : z < P := by
        by_contra hc
        exact absurd (rn_ge gP (not_lt.1 hc)) (not_le.2 hRP)
      have hn := round_nearest gP z
      rw [abs_of_pos (by linarith only [hzP] : 0 < P - z)] at hn
      have h4 := (abs_le.1 h2).1
      have h5 : σ ≤ 101 / 100 * P := by linarith only [h4, hzP, σ0]
      have h3 : |R - σ| ≤ 7 / 2 ^ 56 * P := by
        have := abs_sub_le R z σ
        linarith only [this, hn, h2, h4, hσP, h5]
      rw [← sub_mul, abs_mul, abs_of_pos p]
      have h6 := mul_le_mul_of_nonneg_right h3 p.le
      have e22 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 53 * 2 ^ (-1075 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      rw [mul_assoc, hPk, e22] at h6
      generalize (2 : ℝ) ^ (-1075 : ℤ) = η' at *
      linarith only [h6, umin, e74, p75]
    · have := small (not_le.1 hS)
      linarith only [this, umin, e74]

private theorem max_eq : max64 = (Model.posMaxFinite fmt).toReal := by
  rw [max64_def, posMax_eq, show ((2 : ℝ) ^ (971 : ℤ)) = 2 ^ 971 from zpow_natCast 2 971]; norm_num

private theorem back_pos {R C : Binary64} {σ z : ℝ} {k : ℤ} (fR : Fin64 R) (fC : Fin64 C)
    (vC : val C = 2 ^ k) (vR : val R = Model.roundAt fmt z) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ σ)
    (h2 : |z - σ| ≤ 3 / 2 ^ 56 * σ) :
    0 < val R ∧ ((Fin64 (R * C) ∧ |val (R * C) - σ * 2 ^ k| ≤ 2 ^ (0 : ℤ) * ulp (σ * 2 ^ k)) ∨
      (R * C = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
        max64 < σ * 2 ^ k + 2 ^ (0 : ℤ) * ulp (σ * 2 ^ k))) := by
  have pk := two_zpow_pos k
  have hσ : 0 < σ := lt_of_lt_of_le (two_zpow_pos _) h1
  rw [zpow_zero, one_mul]
  obtain ⟨a, al⟩ := rn_size h1 h2
  have b := round_back (k := k) h1 h2
  rw [← vR] at a al b
  have hR0 : 0 < val R := lt_of_lt_of_le (two_zpow_pos _) al
  refine ⟨hR0, ?_⟩
  rcases mul_ovf fR fC (by rw [vC]; exact mul_pos hR0 pk) with ⟨f, v⟩ | ⟨f, hm⟩
  · refine .inl ⟨f, ?_⟩
    rw [v, vC]; exact b
  · refine .inr ⟨f, ?_⟩
    rw [vC, ← max_eq] at hm
    by_cases hs : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ * 2 ^ k
    · rw [ulp_mul_two_zpow k (by rw [abs_of_pos hσ]; exact (zl (by norm_num)).trans h1)
        (by rw [abs_of_pos (mul_pos hσ pk)]; exact hs)]
      have h3 := mul_le_mul_of_nonneg_right (abs_le.1 a).2 pk.le
      linarith only [h3, hm]
    · -- impossible: the value is large
      exfalso
      have m1 : (2 : ℝ) ^ (1000 : ℤ) ≤ max64 := by
        rw [max_eq]; exact (zl (by norm_num)).trans big_le_posMax
      have h3 : |σ| < 2 ^ (-1022 - k) := by
        rw [abs_of_pos hσ, zpow_sub₀ (by norm_num), lt_div_iff₀ pk]; exact not_le.1 hs
      have hk1 : k ≤ -1 := by
        by_contra hc
        have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) (by omega)
        have h5 := mul_le_mul_of_nonneg_left h4 hσ.le
        have h6 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-900 : ℤ) := zl (by norm_num)
        linarith only [not_le.1 hs, h1, h5, h6]
      have h4 := mul_le_mul_of_nonneg_right (abs_le.1 a).2 pk.le
      have h5 := mul_le_mul_of_nonneg_right (ulp_le_of_lt hσ.ne' (by omega) h3) pk.le
      rw [← zpow_add₀ (by norm_num), show -1022 - k - 53 + k = (-1075 : ℤ) by ring] at h5
      have h6 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by simpa using zl (show (-1022 : ℤ) ≤ 0 by norm_num)
      have h7 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 := by simpa using zl (show (-1075 : ℤ) ≤ 0 by norm_num)
      have h8 : (4 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zl (by norm_num)
      linarith only [h4, h5, h6, h7, h8, m1, hm, not_le.1 hs]

private theorem z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this

/-- **`sback`**: a rounding of `z ≈ σ` times `2^k`. -/
theorem sback_spec {R C : Binary64} {σ z : ℝ} {k : ℤ} (fR : Fin64 R) (fC : Fin64 C)
    (vC : val C = 2 ^ k) (vR : val R = Model.roundAt fmt z) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |σ|)
    (h2 : |z - σ| ≤ 3 / 2 ^ 56 * |σ|) : Close64 (sback R C) (σ * 2 ^ k) 0 := by
  have pk := two_zpow_pos k
  unfold sback
  rcases le_total 0 σ with hs | hs
  · rw [abs_of_nonneg hs] at h1 h2
    obtain ⟨R0, b⟩ := back_pos fR fC vC vR h1 h2
    have hn : ¬ R < d64 0 := fun j => by
      have := (lt_iff fR z0.1).1 j; rw [z0.2] at this; linarith only [this, R0]
    rw [ite_eq_right hn]
    have hp := mul_nonneg hs pk.le
    rcases b with j | ⟨j1, j2⟩
    · exact .inl j
    · refine .inr ⟨?_, by rw [abs_of_nonneg hp]; exact j2⟩
      rw [j1, infOf64, ite_eq_right (not_lt.2 hp)]
  · rw [abs_of_nonpos hs] at h1 h2
    have vn : val (-R) = Model.roundAt fmt (-z) := by
      rw [val_neg fR, vR]; exact (Model.roundAt_neg_nearest fmt z).symm
    obtain ⟨R0, b⟩ := back_pos (neg_fin fR) fC vC vn h1 (by
      rw [show -z - -σ = -(z - σ) by ring, abs_neg]; exact h2)
    have hn : R < d64 0 := (lt_iff fR z0.1).2 (by
      rw [z0.2]; rw [val_neg fR] at R0; linarith only [R0])
    have σ0 : 0 < -σ := lt_of_lt_of_le (two_zpow_pos _) h1
    rw [ite_eq_left hn]
    have hp : σ * 2 ^ k < 0 := mul_neg_of_neg_of_pos (by linarith only [σ0]) pk
    rcases b with ⟨f, j⟩ | ⟨j1, j2⟩
    · rw [neg_mul, ulp_neg] at j
      refine .inl ⟨neg_fin f, ?_⟩
      rw [val_neg f, show -val (-R * C) - σ * 2 ^ k = -(val (-R * C) - -(σ * 2 ^ k)) by ring, abs_neg]
      exact j
    · rw [neg_mul, ulp_neg] at j2
      refine .inr ⟨?_, by rw [abs_of_neg hp]; exact j2⟩
      rw [j1, infOf64, ite_eq_left hp]
      decide

end Mathri.Special.F64
