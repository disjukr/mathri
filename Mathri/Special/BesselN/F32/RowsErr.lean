/-
The rounding errors of the argument `t` (`tF_ok`) and of the polynomials (`est5`) of the rows of `J_n` and `Y_n`.
-/
module

public import Mathri.Special.BesselN.F32.Rows
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The argument -/

private theorem mone_spec : Fin64 (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) = -1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem clamp1 {z : ℝ} (h0 : 0 ≤ z) (h2 : z ≤ 2) : |Model.roundAt fmt (z + -1)| ≤ 1 := by
  rw [abs_le]
  exact ⟨rn_ge (by simpa using onGrid_int (-1) (by norm_num)) (by linarith only [h0]), rn_le onGrid_one (by linarith only [h2])⟩

theorem tF_ok (fma : Bool) {y K : Binary64} {Y : ℝ} (fy : Fin64 y) (fK : Fin64 K) (Y0 : 0 < Y) (y0 : 0 ≤ val y) (y1 : val y ≤ Y)
    (K0 : 0 ≤ val K) (K1 : val K * Y ≤ 2) (K2 : 2 ≤ val K * Y + 1 / 2 ^ 52) :
    Fin64 (tF fma y K) ∧ |val (tF fma y K)| ≤ 1 ∧ |val (tF fma y K) - (2 * (val y / Y) - 1)| ≤ 6 / 2 ^ 53 := by
  obtain ⟨f1, v1⟩ := mone_spec
  have p0 : 0 ≤ val y * val K := mul_nonneg y0 K0
  have p2 : val y * val K ≤ 2 := by have := mul_le_mul_of_nonneg_right y1 K0; linarith only [this, K1]
  have w0 : 0 ≤ val y / Y := by positivity
  have w1 : val y / Y ≤ 1 := (div_le_one Y0).2 y1
  have e1 : |val y * val K - 2 * (val y / Y)| ≤ 1 / 2 ^ 52 := by
    rw [show val y * val K - 2 * (val y / Y) = val y / Y * (val K * Y - 2) by field_simp, abs_mul, abs_of_nonneg w0]
    exact (mul_le_of_le_one_left (abs_nonneg _) w1).trans
      (abs_le.2 ⟨by linarith only [K2], by linarith only [K1, (by positivity : (0 : ℝ) < 1 / 2 ^ 52)]⟩)
  have b1 : ∀ {z : ℝ}, |z| ≤ 2 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1023)
    rwa [zpow_one] at this)
  have n200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 := by norm_num
  cases fma with
  | true =>
    have hr : |val y * val K + val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64)| ≤ 1 := by
      rw [v1, abs_le]; constructor <;> linarith only [p0, p2]
    have key : Fin64 (tF true y K) ∧ val (tF true y K) = Model.roundAt fmt (val y * val K + -1) := by
      rw [← v1]
      change Fin64 (ExecFloat.Binary.fma y K _ .nearest) ∧ val (ExecFloat.Binary.fma y K _ .nearest) = _
      unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
      rw [ExecFloat.Binary.toModel_fma]
      exact Model.fma_finite_roundAt fmt_ieee fy fK f1 ((b1 (hr.trans one_le_two)).trans big_le_posMax)
    refine ⟨key.1, by rw [key.2]; exact clamp1 p0 p2, ?_⟩
    rw [v1] at hr
    have r := rn_err (val y * val K + -1)
    rw [← key.2] at r
    have t := abs_sub_le (val (tF true y K)) (val y * val K + -1) (2 * (val y / Y) - 1)
    rw [show val y * val K + -1 - (2 * (val y / Y) - 1) = val y * val K - 2 * (val y / Y) by ring] at t
    norm_num at r t e1 hr n200 ⊢; linarith only [r, t, e1, hr, n200]
  | false =>
    have fp := mul_fin fy fK (b1 (by rwa [abs_of_nonneg p0]))
    have vp := mul_val fp
    have q0 : 0 ≤ val (y * K) := by rw [vp]; exact rn_ge (by simpa using onGrid_int 0 (by norm_num)) p0
    have q2 : val (y * K) ≤ 2 := by
      rw [vp]; exact rn_le (by have := onGrid_int 2 (by norm_num); rwa [Int.cast_ofNat] at this) p2
    have hr : |val (y * K) + -1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [q0, q2]
    have f2 : Fin64 (tF false y K) := add_fin fp f1 (b1 (by rw [v1]; exact hr.trans one_le_two))
    have v2 : val (tF false y K) = Model.roundAt fmt (val (y * K) + val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64)) :=
      add_val f2
    rw [v1] at v2
    refine ⟨f2, by rw [v2]; exact clamp1 q0 q2, ?_⟩
    have r1 := rn_err (val y * val K)
    have r2 := rn_err (val (y * K) + -1)
    rw [← vp, abs_of_nonneg p0] at r1
    rw [← v2] at r2
    have t1 := abs_sub_le (val (tF false y K)) (val (y * K) + -1) (2 * (val y / Y) - 1)
    have t2 := abs_sub_le (val (y * K)) (val y * val K) (2 * (val y / Y))
    rw [show val (y * K) + -1 - (2 * (val y / Y) - 1) = val (y * K) - 2 * (val y / Y) by ring] at t1
    norm_num at r1 r2 t1 t2 e1 hr n200 p2 ⊢; linarith only [r1, r2, t1, t2, e1, hr, n200, p2]

/-! ## The polynomials -/

private theorem sq_step {a : Binary64} {g ε : ℝ} (fa : Fin64 a) (ha : |val a| ≤ 1) (hg : |g| ≤ 1) (he : |val a - g| ≤ ε) :
    Fin64 (a * a) ∧ |val (a * a)| ≤ 1 ∧ |val (a * a) - g ^ 2| ≤ 2 * ε + (1 / 2 ^ 53 + 1 / 2 ^ 200) := by
  have h1 : |val a * val a| ≤ 1 := by rw [abs_mul]; have := mul_le_mul ha ha (abs_nonneg _) zero_le_one; rwa [one_mul] at this
  obtain ⟨f, v⟩ := mul_ok fa fa (h1.trans (by norm_num))
  refine ⟨f, ?_, ?_⟩
  · rw [v, abs_le]
    obtain ⟨b1, b2⟩ := abs_le.1 h1
    exact ⟨rn_ge (by simpa using onGrid_int (-1) (by norm_num)) b1, rn_le onGrid_one b2⟩
  · have r := rn_err (val a * val a)
    rw [← v] at r
    have h2 : |val a * val a - g ^ 2| ≤ 2 * ε := by
      rw [show val a * val a - g ^ 2 = (val a - g) * (val a + g) by ring, abs_mul]
      have h3 : |val a + g| ≤ 2 := (abs_add_le _ _).trans (by linarith only [ha, hg])
      have := mul_le_mul he h3 (abs_nonneg _) ((abs_nonneg _).trans he)
      linarith only [this]
    have t := abs_sub_le (val (a * a)) (val a * val a) (g ^ 2)
    linarith only [r, h1, h2, t]

theorem pw5_ok {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1) :
    ∀ j < 5, Fin64 (pw5 t j) ∧ |val (pw5 t j)| ≤ 1 ∧ |val (pw5 t j) - val t ^ 2 ^ j| ≤ 1 / 2 ^ 49 := by
  have hp : ∀ n, |val t ^ n| ≤ 1 := fun n => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
  obtain ⟨f1, a1, e1⟩ := sq_step ft ht ht (ε := 0) (by rw [sub_self, abs_zero])
  obtain ⟨f2, a2, e2⟩ := sq_step f1 a1 (hp 2) e1
  rw [← pow_mul] at e2
  obtain ⟨f3, a3, e3⟩ := sq_step f2 a2 (hp _) e2
  rw [← pow_mul] at e3
  obtain ⟨f4, a4, e4⟩ := sq_step f3 a3 (hp _) e3
  rw [← pow_mul] at e4
  intro j hj
  interval_cases j
  · exact ⟨ft, ht, by rw [show val t ^ 2 ^ 0 = val t by ring]; simp [pw5]⟩
  · exact ⟨f1, a1, e1.trans (by norm_num)⟩
  · exact ⟨f2, a2, e2.trans (by norm_num)⟩
  · exact ⟨f3, a3, e3.trans (by norm_num)⟩
  · exact ⟨f4, a4, e4.trans (by norm_num)⟩

theorem est5 (fma : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1) {k : ℕ} (hk : k ≤ 5) {cs : List Binary64}
    (hc : ∀ c ∈ cs, Fin64 c) (hl : cs.length ≤ 2 ^ k) (hA : absF cs ≤ 2 ^ 100) :
    Fin64 (est .nearest fma (pw5 t) k cs) ∧
      |val (est .nearest fma (pw5 t) k cs) - pvF cs (val t)| ≤ k / 2 ^ 48 * absF cs + 1 / 2 ^ 900 := by
  obtain ⟨f, e⟩ := est_spec .nearest fma ht k (by omega) (fun j hj => pw5_ok ft ht j (by omega)) cs hc hl (hA.trans (by norm_num))
  refine ⟨f, e.trans (add_le_add (le_of_eq (by ring)) ?_)⟩
  have : (4 : ℝ) ^ k ≤ 4 ^ 5 := pow_le_pow_right₀ (by norm_num) hk
  exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)

end Mathri.Special.BesselN.F32
