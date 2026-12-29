/-
The kernel `cel` of `comp_ellint_3f` (`Mathri.Special.CompEllint3.F32.Step`): relatively within `98318·2^-52` of the integral, and of
the other sign for a factor of the other sign (`cel_spec`).
-/
module

public import Mathri.Special.CompEllint3.F32.Step
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.CompEllint3.F32

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {K : ℝ} {Q N : ℕ}

/-- What follows a factor of the other sign. -/
def Opp (x y : Binary64) : Prop := Fin64 x ∧ val x = -val y

private theorem big_abs {k j : ℝ} {n l : ℕ} {a b : Binary64} {A B : ℝ} (ha : Ap k n a A) (hb : Ap j l b B) (hk : k ≤ 2 ^ 20) (hj : j ≤ 2 ^ 20)
    (hn : n + l ≤ 1000) : |val a * val b| ≤ 2 ^ (1023 : ℤ) := by
  rw [abs_mul]
  refine (mul_le_mul (ha.abs_le (hk.trans (by norm_num))) (hb.abs_le (hj.trans (by norm_num))) (abs_nonneg _) (by have := ha.nn; positivity)).trans ?_
  have h := mul_le_mul ha.hi hb.hi hb.nn (by positivity)
  rw [← pow_add] at h
  have h2 : (2 : ℝ) ^ (n + l) ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) hn
  have h3 : (4 : ℝ) * 2 ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; norm_num
  linarith only [h, h2, h3]

theorem Opp.mul {k j : ℝ} {n l : ℕ} {x a b : Binary64} {A B : ℝ} (h : Opp x a) (ha : Ap k n a A) (hb : Ap j l b B) (hk : k ≤ 2 ^ 20)
    (hj : j ≤ 2 ^ 20) (hn : n + l ≤ 1000) : Opp (x * b) (a * b) := by
  have g := big_abs ha hb hk hj hn
  have f1 := mul_fin ha.fin hb.fin g
  have f2 := mul_fin h.1 hb.fin (by rw [h.2, neg_mul, abs_neg]; exact g)
  exact ⟨f2, by rw [mul_val f1, mul_val f2, h.2, neg_mul, Model.roundAt_neg_nearest]⟩

theorem Opp.div {k j : ℝ} {n l : ℕ} {x a b : Binary64} {A B : ℝ} (h : Opp x a) (ha : Ap k n a A) (hb : Ap j l b B) (hB : 0 < B) (hk : k ≤ 2 ^ 20)
    (hj : j ≤ 2 ^ 20) (hn : n + l ≤ 1000) : Opp (x / b) (a / b) := by
  have b1 : B / 2 ≤ val b := by
    have d1 : j / 2 ^ 52 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; norm_num at hj ⊢; linarith only [hj]
    have := mul_le_mul_of_nonneg_right d1 hB.le
    linarith only [(abs_le.1 hb.err).1, this]
  have b0 : 0 < val b := lt_of_lt_of_le (by positivity) b1
  have g : |val a / val b| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_div, abs_of_pos b0, div_le_iff₀ b0]
    refine (ha.abs_le (hk.trans (by norm_num))).trans ?_
    have h1 : 1 ≤ 2 ^ l * B := by
      have := mul_le_mul_of_nonneg_left (hb.lo.resolve_left hB.ne') (by positivity : (0 : ℝ) ≤ 2 ^ l)
      rwa [mul_one_div_cancel (by positivity)] at this
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ n * (2 ^ l * B) := le_mul_of_one_le_right (by positivity) h1
    rw [← mul_assoc, ← pow_add] at h2
    have h3 : (2 : ℝ) ^ (n + l) * B ≤ 2 ^ 1000 * B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hB.le
    have h4 : (4 : ℝ) * 2 ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
      rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; norm_num
    have h5 := mul_le_mul h4 b1 (by positivity) (by positivity)
    linarith only [ha.hi, h2, h3, h5]
  have f1 := div_fin ha.fin hb.fin b0.ne' g
  have f2 := div_fin h.1 hb.fin b0.ne' (by rw [h.2, neg_div, abs_neg]; exact g)
  exact ⟨f2, by rw [div_val hb.fin f1, div_val hb.fin f2, h.2, neg_div, Model.roundAt_neg_nearest]⟩

/-- The value of the last state. -/
theorem fin_spec {q M : ℕ} {f : Binary64} {F : ℝ} {s : St} {S : CS} (hf : Ap 4 M f F) (h : Sta K Q N 6 s S) (hR : Rg q S) (hK : 0 ≤ K) (hK' : K ≤ 2 ^ 17)
    (hpi : Ap 1 1 (d64 0x3ff921fb54442d18) (Real.pi / 2)) (h18 : 18 ≤ Q) (hN : Q ≤ N) (hM : M + N + Q + 60 ≤ 1000) :
    Ap (4 * K + 30) (M + N + Q + 60) (fin f s) (F * S.Z) ∧ ∀ x, Opp x f → Opp (fin x s) (fin f s) := by
  have b0 : 0 < S.b := lt_of_lt_of_le (by positivity) hR.b0
  have a0 : 0 < S.a := b0.trans_le hR.ab
  have P0 : 0 < S.P := lt_of_lt_of_le (by positivity) hR.P0
  have l0 : K ≤ 2 ^ 20 := hK'.trans (by norm_num)
  norm_num at hK'
  have T : ∀ {x : ℝ}, x ≤ 5 * K + 20 → x ≤ 2 ^ 20 := fun h => h.trans (by norm_num; linarith only [hK'])
  have c64 : Ap 0 6 (d64 0x4050000000000000) 64 := by
    obtain ⟨f, e⟩ := of_decodes (w := 0x4050000000000000) (q := 64) (by decide +kernel)
    exact Ap.exact f (by exact_mod_cast e) (by norm_num) (.inr (by norm_num)) (by norm_num)
  have t := (c64.mul h.a le_rfl hK (by norm_num) l0 (by norm_num)).mono (show _ ≤ K + 2 by linarith only []) (show _ ≤ 18 by norm_num)
  have n1 := (h.A.mul t hK (by linarith only [hK]) l0 (T (by linarith only [hK])) (by omega)).add
    (h.W.mono (show K ≤ K + (K + 2) + 2 by linarith only [hK]) (show N ≤ N + 18 by omega)) (T (by linarith only [hK])) (by omega)
  have d1 := (t.mono le_rfl h18).add (h.P.mono (show K ≤ K + 2 by linarith only []) le_rfl) (T (by linarith only [hK])) (by omega)
  have d := t.mul d1 (by linarith only [hK]) (by linarith only [hK]) (T (by linarith only [hK])) (T (by linarith only [hK])) (by omega)
  have p0 := hf.mul hpi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
  have p := p0.mul n1 (by norm_num) (by linarith only [hK])
    (by norm_num) (T (by linarith only [hK])) (by omega)
  have v := p.div d (by positivity) (by linarith only [hK]) (by linarith only [hK]) (T (by linarith only [hK])) (T (by linarith only [hK])) (by omega)
  have e : F * (Real.pi / 2) * (2 ^ 6 * S.A * (64 * S.a) + 4 ^ 6 * S.W) / (64 * S.a * (64 * S.a + 2 ^ 6 * S.P)) = F * S.Z := by
    unfold CS.Z; field_simp; ring
  rw [e] at v
  exact ⟨v.mono (by linarith only []) (by omega), fun x hx =>
    ((hx.mul hf hpi (by norm_num) (by norm_num) (by omega)).mul p0 n1 (by norm_num) (T (by linarith only [hK])) (by omega)).div p d (by positivity)
      (T (by linarith only [hK])) (T (by linarith only [hK])) (by omega)⟩

private theorem pow4 {w j : ℕ} (hj : j ≤ 5) (h : decodes w (4 ^ j : ℚ) = true) : Ap 0 12 (d64 w) (4 ^ j) := by
  obtain ⟨f, e⟩ := of_decodes h
  have p : (4 : ℝ) ^ j ≤ 4 ^ 5 := pow_le_pow_right₀ (by norm_num) hj
  have p1 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  exact Ap.exact f (by exact_mod_cast e) (by positivity) (.inr (le_trans (by norm_num) p1)) (p.trans (by norm_num))

/-- **The kernel**: `f` times the integral. -/
theorem cel_spec {q M : ℕ} {f b P r α : Binary64} {F B Pr Al : ℝ} (hf : Ap 4 M f F) (hb : Ap 5 12 b B) (hP : Ap 8 Q P Pr) (hr : Ap 8 Q r Pr⁻¹)
    (hα : Ap 0 0 α Al) (hpi : Ap 1 1 (d64 0x3ff921fb54442d18) (Real.pi / 2)) (hB : 1 / 2 ^ 12 ≤ B) (hB1 : B ≤ 1) (hP0 : 1 / 2 ^ 13 ≤ Pr) (hP1 : Pr ≤ 2 ^ q)
    (hq : 13 ≤ q) (hQ : q + 6 ≤ Q) (hM : M + 8 * Q + 264 ≤ 1000) (hQ' : Q ≤ 80) :
    Ap 98318 (M + 8 * Q + 264) (cel f b P r α) (F * (CS.next^[6] (s0 B Pr Al)).Z) ∧ ∀ x, Opp x f → Opp (cel x b P r α) (cel f b P r α) := by
  have P0 : 0 < Pr := lt_of_lt_of_le (by positivity) hP0
  have R0 : Rg q (s0 B Pr Al) := ⟨le_rfl, hB, hB1, hP0, hP1, hα.nn, (inv_pos.2 P0).le⟩
  have h1 := fst_spec hb hP hr hα R0 hq hQ hQ'
  have R1 := R0.next hq
  have h2 := stp_spec h1 R1 (by norm_num) (by norm_num) (pow4 (j := 1) (by norm_num) (w := 0x4010000000000000) (by decide +kernel)) hq hQ (by norm_num) (by omega) (by omega)
  have R2 := R1.next hq
  have h3 := stp_spec h2 R2 (by norm_num) (by norm_num) (pow4 (j := 2) (by norm_num) (w := 0x4030000000000000) (by decide +kernel)) hq hQ (by norm_num) (by omega) (by omega)
  have R3 := R2.next hq
  have h4 := stp_spec h3 R3 (by norm_num) (by norm_num) (pow4 (j := 3) (by norm_num) (w := 0x4050000000000000) (by decide +kernel)) hq hQ (by norm_num) (by omega) (by omega)
  have R4 := R3.next hq
  have h5 := stp_spec h4 R4 (by norm_num) (by norm_num) (pow4 (j := 4) (by norm_num) (w := 0x4070000000000000) (by decide +kernel)) hq hQ (by norm_num) (by omega) (by omega)
  have R5 := R4.next hq
  have h6 := stp_spec h5 R5 (by norm_num) (by norm_num) (pow4 (j := 5) (by norm_num) (w := 0x4090000000000000) (by decide +kernel)) hq hQ (by norm_num) (by omega) (by omega)
  have R6 := R5.next hq
  have v := fin_spec hf h6 R6 (by norm_num) (by norm_num) hpi (by omega) (by omega) (by omega)
  exact ⟨v.1.mono (by norm_num) (by omega), v.2⟩

end Mathri.Special.CompEllint3.F32
