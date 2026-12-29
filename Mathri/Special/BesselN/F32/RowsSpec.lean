/-
The rows of the binary32 `J_n` and `Y_n` keep their promise: for `2 ≤ n ≤ 15`, `x > 0` of binary32 and `d = x² - n²` with `d < 64` or
`d³ ≤ 100·n⁴·(1 + 2^-40)`, `rowJ` is within `2^-27·(|J_n x| + |x·J_n'(x)|) + 2^-180` (`rowJ_spec`), and `rowY` within
`2^-27·(|Y_n x| + |x·Y_n'(x)|)`, or both are at most `-2^180` (`rowY_spec`).
-/
module

public import Mathri.Special.BesselN.F32.Rows
public import Mathri.Special.BesselN.F32.RowsParts
public import Mathri.Special.BesselN.Order
import Mathri.Special.BesselN.F32.RowsLog
import Mathri.Special.BesselN.F32.RowsOps
import Mathri.Special.BesselN.F32.RowsReal
import Mathri.Special.BesselN.F32.RowsRealY
import Mathri.Special.BesselN.Cross
import Mathri.Special.BesselN.Lim
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open RowsData Mathri.Poly Mathri.Special.BesselJ Mathri.Special.BesselK

set_option exponentiation.threshold 2000

/-! ## `J_n` -/

theorem rowJ_spec (fma : Bool) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {i : BitVec 32} (hi : i.toNat = n - 2) {x : Binary64}
    (fx : Fin64 x) (gx : F32.OnGrid (val x)) (x0 : 0 < val x) (hx : InRow n (val x)) :
    Fin64 (rowJ fma T S i x) ∧ |val (rowJ fma T S i x) - jR n (val x)| ≤
      1 / 2 ^ 27 * (|jR n (val x)| + |dN (jR 0) (jR 1) n (val x)|) + 1 / 2 ^ 180 := by
  obtain ⟨p, A, Mg, M, α, β, ρ, Z, P⟩ := parts fma h2 h15 hi fx gx x0.le hx
  have X0 : 0 < val x ^ n := by positivity
  unfold rowJ
  set q := pwF (i + 2#32) x (x * x)
  set Gh := rowG fma T i (tF fma (x * x) (rwF S i 0))
  have q1 : |val q| ≤ 2 ^ 67 := by
    have := abs_le_of_sub P.q.err
    rw [abs_of_pos X0] at this
    have X1 := P.X1
    have k : (1 : ℝ) / 2 ^ 690 ≤ 1 := by norm_num
    norm_num at this X1 ⊢; linarith only [this, X1, k]
  have f : Fin64 (q * Gh) := mul_fin P.q.fin P.fG (le_1023 (k := 168) (by
    rw [abs_mul]; exact (mul_le_mul q1 P.G1 (abs_nonneg _) (by positivity)).trans (by norm_num)) (by norm_num))
  have r := rn_err (val q * val Gh)
  rw [← mul_val f] at r
  have := j_main X0.le P.q.err P.G P.g P.B r P.J
  rw [dN_jR n x0, dj_e, jR_g]
  exact ⟨f, this⟩

/-! ## `Y_n` -/

theorem rowY_spec (fma : Bool) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {i : BitVec 32} (hi : i.toNat = n - 2) {x : Binary64}
    (fx : Fin64 x) (gx : F32.OnGrid (val x)) (x0 : 1 / 2 ^ 150 ≤ val x) (hx : InRow n (val x)) :
    Fin64 (rowY fma T S i x) ∧ (|val (rowY fma T S i x) - yR n (val x)| ≤
      1 / 2 ^ 27 * (|yR n (val x)| + |dN (yR 0) (yR 1) n (val x)|) ∨
      (val (rowY fma T S i x) ≤ -2 ^ 180 ∧ yR n (val x) ≤ -2 ^ 180)) := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨p, A, Mg, M, α, β, ρ, Z, P⟩ := parts fma h2 h15 hi fx gx xp.le hx
  have X0 : 0 < val x ^ n := by positivity
  obtain ⟨fL, eL, l1, l2, L1⟩ := kl_ok fma fx x0 P.x1
  obtain ⟨fq, vq⟩ := atL_ok P.q.fin
  have hY : val x ^ n * yR n (val x) = (2 * Real.log (val x) * (val x ^ n) ^ 2 * gR n (val x ^ 2) - hR n (val x ^ 2)) / Real.pi := by
    rw [yR_h n xp, ← pow_mul, ← pow_mul, mul_comm 2 n]
  have eq' := abs_le.1 P.q.err
  have X1 := P.X1
  have tiny : (1 : ℝ) / 2 ^ 690 ≤ 1 / 2 ^ 260 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have q0 : 1 / 2 ^ 200 ≤ val (atL (pwF (i + 2#32) x (x * x))) := by rw [vq]; exact le_max_right _ _
  have q1 : val (atL (pwF (i + 2#32) x (x * x))) ≤ 2 ^ 67 := by
    rw [vq]; refine max_le ?_ (by norm_num)
    norm_num at eq' X1 tiny ⊢; linarith only [eq'.2, X1, tiny]
  obtain ⟨w, D, fv, hw, hD, hv⟩ := yV_ok fma fq P.fG P.fH q0 q1 P.G1
    (P.HA.trans ((mul_le_mul_of_nonneg_left P.A2 zero_le_two).trans (by norm_num))) fL L1
  change Fin64 (rowY fma T S i x) at fv
  change |val (rowY fma T S i x) - _| ≤ _ at hv
  refine ⟨fv, ?_⟩
  rcases le_or_gt (1 / 2 ^ 199) (val x ^ n) with hX | hX
  · left
    have e : |val (atL (pwF (i + 2#32) x (x * x))) - val x ^ n| ≤ 1 / 2 ^ 49 * val x ^ n := by
      have h0 : 1 / 2 ^ 200 ≤ val (pwF (i + 2#32) x (x * x)) := by
        norm_num at eq' hX tiny ⊢; linarith only [eq'.1, hX, tiny]
      rw [vq, max_eq_left h0]
      refine P.q.err.trans ?_
      norm_num at hX tiny ⊢; linarith only [hX, tiny]
    have T0 := y_main X0 X1 e P.G P.g P.B hw l2 eL P.H P.HA P.A1 hD hv P.b hY P.ρ0
    refine wr_close X0 P.gM P.e T0 ?_ ?_
    · refine le_trans ?_ P.Y
      have M0 : 0 ≤ M := (abs_nonneg _).trans P.gM
      have b := log_size h2 xp P.x1 P.Z1 P.Zy
      have c : 0 ≤ M * (α + 17 * (Mg + α) / 2 ^ 36) := by have := P.α0; have := P.Mg0; positivity
      have d := mul_le_mul_of_nonneg_right b c
      rw [← pow_mul, mul_comm 2 n, pow_mul] at d
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [d]
    · have := wr_d wr_jy xp n
      rwa [dN_jR n xp, dj_e, sN_jR n xp, jR_g, sN_yR n xp] at this
  · right
    have ys : val x ^ 2 ≤ 1 / 2 ^ 20 := by
      by_contra hc
      have hc := not_le.1 hc
      have x15 : val x ≤ 1 := by
        by_contra h; have := one_le_pow₀ (not_le.1 h).le (n := n); norm_num at hX this; linarith only [this, hX]
      have k1 : (val x ^ 2) ^ 15 ≤ (val x ^ 2) ^ n := pow_le_pow_of_le_one (by positivity) (pow_le_one₀ xp.le x15) h15
      have k2 := pow_le_pow_left₀ (by positivity) hc.le 15
      have k3 : (val x ^ 2) ^ n = val x ^ n * val x ^ n := by rw [← pow_mul, mul_comm 2 n, pow_mul, sq]
      have k4 := mul_le_mul hX.le hX.le X0.le (by positivity)
      rw [k3] at k1
      have := (k2.trans k1).trans k4
      norm_num at this
    obtain ⟨z1, z2, z3⟩ := P.z ys
    refine y_tiny X0 hX.le q0 ?_ P.G1 (P.g.trans (by linarith only [P.B, P.α0])) hw l1 L1 z1 z2 z3 hD hv hY
    rw [vq]; refine max_le ?_ (by norm_num)
    norm_num at eq' hX tiny ⊢; linarith only [eq'.2, hX, tiny]

end Mathri.Special.BesselN.F32
