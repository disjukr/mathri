/-
The programs of `Mathri.Expm1.F64.AnyMode.Base` for a base with `BaseOK`, on `|x| < bnd`: in
round-down, round-up and round-toward-zero `bxF` is faithful (`bx_spec`) and keeps `±0`
(`bx_zero`), and `bxCRF` returns NaN or `e^(x·λ) - 1` rounded in the mode for `2^-56 ≤ |x|`
(`bxCR_spec`).
-/
module

public import Mathri.Expm1.F64.AnyMode.BaseTiny
public import Mathri.Expm1.F64.AnyMode.BaseArm
import Mathri.Expm1.F64.AnyMode.BaseScaled
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Expm1.F64.Poly
import Mathri.F64.ModeZiv

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The two endings of a double-double -/

private theorem b70 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 70 := by
  rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem ddFix_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {p : Binary64 × Binary64 × Binary64} {V δ : ℝ} (H : DDOK p V δ) :
    Fin64 (fixDD m p.1 p.2.1) ∧ |val (fixDD m p.1 p.2.1) - V| ≤ ulp V := by
  have low : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 70 := by
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  exact fixDD_faithful hm H.fs H.fl (low.trans H.s_ge) (H.s_le.trans big) H.l_le
    (low.trans H.V_ge) (H.err.trans H.fix_err)

theorem ddZw_spec (m : Mode) {p : Binary64 × Binary64 × Binary64} {V δ : ℝ} (H : DDOK p V δ) :
    zwF m p.1 p.2.1 p.2.2 id = altNaN64 ∨ IsRound m V (zwF m p.1 p.2.1 p.2.2 id) := by
  have h80 : (1 : ℝ) ≤ 2 ^ 80 := one_le_pow₀ (by norm_num)
  have h4 : |val p.2.1| ≤ 1 := by
    have := H.l_le.trans (div_le_div_of_nonneg_right H.s_le (by norm_num : (0 : ℝ) ≤ 4))
    linarith only [this]
  rcases zw_spec m id H.fs H.fl H.fw (H.s_le.trans h80) (h4.trans h80) (H.w_le.trans h80) H.err
    H.zw_err with h | ⟨y, e, fy, vy⟩
  · exact Or.inl h
  · exact Or.inr (by rw [e]; exact isRound_fin fy vy (b70.trans H.V_ge))

/-! ## The programs -/

/-- The exp path of a base. -/
private theorem base_big {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < bnd) (hT : T ≤ |val x|) (hF : -F < val x) :
    ∃ (ie : ℤ) (V δ : ℝ), ArmOK (expArm m x (ker m x).1 (ker m x).2.1 (ker m x).2.2) V δ ie ∧
      Real.exp (val x * lam) - 1 = V * 2 ^ ie := by
  obtain ⟨ie, hie1, hie2, hsc, fth, ffl, h1, h2, hfl, hv⟩ := hB.kerSpec m x hx hxa
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  have hw := toNatBits_lt64 x
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  set E := Real.exp (val x * lam) with hE
  have h32 : 1 / 32 ≤ |val x| * lam :=
    hB.poly_lo.trans (mul_le_mul_of_nonneg_right hT hlam0.le)
  have hT0 : 1 / 2 ^ 60 ≤ E := by
    have a : Real.exp (-(F * lam)) ≤ E := Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_right hF.le hlam0.le
      rwa [neg_mul] at this)
    refine le_trans ?_ a
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hB.far_hi
  have e32 : Real.exp (1 / 32) ≥ 33 / 32 := by
    have := Real.add_one_le_exp (1 / 32 : ℝ); linarith only [this]
  have hsign : wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat ↔
      2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
    rw [show wSignM.toNat = 2 ^ 63 - 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    omega
  have h2' : |val (ker m x).1 + val (ker m x).2.1 - E * 2 ^ (-ie)| ≤
      27 * val (ker m x).1 / 2 ^ 66 := hv
  obtain ⟨δ, H⟩ := expArm_spec m (x := x) (T := E) hie1 hie2 hsc fth ffl h1 h2 hfl h2' hT0
    (fun h => by
      have hx0 := s2 (hsign.1 h)
      rw [abs_of_nonpos hx0, neg_mul] at h32
      have a : E ≤ Real.exp (-(1 / 32)) := Real.exp_le_exp.2 (by linarith only [h32])
      refine a.trans ?_
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith only [e32])
    (fun h => by
      have hx0 := s1 (by rw [hsign] at h; omega)
      rw [abs_of_nonneg hx0] at h32
      have a : Real.exp (1 / 32) ≤ E := Real.exp_le_exp.2 h32
      linarith only [a, e32])
  refine ⟨ie, _, δ, H, ?_⟩
  rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]

/-- The words of a base's program against values. -/
private theorem base_words {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) {x : Binary64} (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < B.aPoly.toNat → |val x| < T) ∧
    (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < B.aPoly.toNat → T ≤ |val x|) ∧
    (B.farU.toNat < (ux64 x).toNat → val x ≤ -F) ∧
    (¬ B.farU.toNat < (ux64 x).toNat → -F < val x ∨ |val x| < F) := by
  have P := abs_cmp hx hB.poly_word hB.poly_val
  obtain ⟨c, hc, ec, eF⟩ := hB.far_word
  have Q := abs_cmp hx hc eF
  have hw := toNatBits_lt64 x
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  obtain ⟨w1, w2, w3⟩ := word_cmp hx hc
  rw [ux_toNat, ec]
  refine ⟨P.1, P.2, fun h => ?_, fun h => ?_⟩
  · have h0 := s2 (by omega)
    have h' : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have := Q.2 (not_lt.2 h')
    rw [abs_of_nonpos h0] at this
    linarith only [this]
  · by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · left
      have h0 := s1 hs
      have F0 : 0 < F := eF ▸ wordAbs_pos c
      have T0 : -F < 0 := by linarith only [F0]
      linarith only [h0, T0]
    · right
      exact Q.1 (by omega)

/-- **The faithful program** of a base in the directed modes, on `|x| < bnd`. -/
theorem bx_spec {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < bnd) :
    Fin64 (bxF B ker m x) ∧ |val (bxF B ker m x) - (Real.exp (val x * lam) - 1)| ≤
      ulp (Real.exp (val x * lam) - 1) := by
  obtain ⟨p1, p2, q1, q2⟩ := base_words hB hx
  have h56 := abs_cmp hx (c := wTinyB.toNat) (T := 1 / 2 ^ 56) (by decide)
    (by unfold wordAbs; norm_num [show wTinyB.toNat = 0x3c70000000000000 from rfl])
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  unfold bxF
  rw [show (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from
    word64_abs_toNat x]
  split_ifs with hp ht hs hf
  · exact sub_spec hB hx hs
  · refine scaled_spec hB hm hx ?_ (h56.1 ht).le
    by_cases h53 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53
    · rw [val_small hx h53, abs_mul]
      have e : |(if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (1 : ℝ) else -1)| = 1 := by
        split_ifs <;> simp
      rw [e, one_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos _).le)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hs) (two_zpow_pos _).le
    · have h := (abs_cmp hx (c := 2 ^ 53) (by norm_num) (T := 2 ^ (-1021 : ℤ))
        (by unfold wordAbs; norm_num)).2 h53
      refine le_trans ?_ h
      have : (B.aSub.toNat : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hB.sub_hi
      refine (mul_le_mul_of_nonneg_right this (two_zpow_pos _).le).trans (le_of_eq ?_)
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      norm_num
  · obtain ⟨δ, H⟩ := bxArm_spec hB m hx (h56.2 ht) (p1 hp)
    exact ddFix_spec hm H
  · have h0 := q1 hf
    have F0 : 0 < F := by
      obtain ⟨c, -, -, eF⟩ := hB.far_word
      exact eF ▸ wordAbs_pos c
    have he : Real.exp (val x * lam) < 1 / 2 ^ 55 :=
      lt_of_le_of_lt (Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right h0 hlam0.le
        rwa [neg_mul] at this)) hB.far_lo
    obtain ⟨f, -, e⟩ := far_spec (m := m) (T := Real.exp (val x * lam)) hx
      (by linarith only [(abs_lt.1 hxa).1, hB.bnd_le]) (by linarith only [h0, F0])
      (Real.exp_pos _) he
    exact ⟨f, e⟩
  · have hF : -F < val x := by
      rcases q2 hf with h | h
      · exact h
      · exact (abs_lt.1 h).1
    obtain ⟨ie, V, δ, H, hv⟩ := base_big hB m hx hxa (p2 hp) hF
    exact armFix_spec hm H hv

/-- `±0` is kept. -/
theorem bx_zero {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    bxF B ker m x = x := by
  have w0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    by_contra h
    exact (val_word_sign x hx).2.2.1 h h0
  have h1 : 0 < B.aSub.toNat := lt_of_lt_of_le (by norm_num) hB.sub_lo
  have h2 : 0 < B.aPoly.toNat := lt_of_lt_of_le (by norm_num) hB.poly_word
  unfold bxF
  rw [show (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from
    word64_abs_toNat x, w0, ite_eq_left h2, ite_eq_left (by decide : 0 < wTinyB.toNat),
    ite_eq_left h1]
  exact sub_zero_eq hB w0

/-- **The correctly rounding program** of a base: NaN, or `e^(x·λ) - 1` rounded in the mode, on
`2^-56 ≤ |x| < bnd`. -/
theorem bxCR_spec {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hx0 : 1 / 2 ^ 56 ≤ |val x|) (hxa : |val x| < bnd) :
    bxCRF B ker m x = altNaN64 ∨ IsRound m (Real.exp (val x * lam) - 1) (bxCRF B ker m x) := by
  obtain ⟨p1, p2, q1, q2⟩ := base_words hB hx
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  unfold bxCRF
  rw [show (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from
    word64_abs_toNat x]
  split_ifs with hp hf
  · obtain ⟨δ, H⟩ := bxArm_spec hB m hx hx0 (p1 hp)
    exact ddZw_spec m H
  · have h0 := q1 hf
    have F0 : 0 < F := by
      obtain ⟨c, -, -, eF⟩ := hB.far_word
      exact eF ▸ wordAbs_pos c
    have he : Real.exp (val x * lam) < 1 / 2 ^ 55 :=
      lt_of_le_of_lt (Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right h0 hlam0.le
        rwa [neg_mul] at this)) hB.far_lo
    obtain ⟨f, v, -⟩ := far_spec (m := m) (T := Real.exp (val x * lam)) hx
      (by linarith only [(abs_lt.1 hxa).1, hB.bnd_le]) (by linarith only [h0, F0])
      (Real.exp_pos _) he
    refine Or.inr (isRound_fin f v ?_)
    have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h55 : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 := by norm_num
    rw [abs_sub_comm]
    exact h900.trans (le_trans (by linarith only [he, h55]) (le_abs_self _))
  · have hF : -F < val x := by
      rcases q2 hf with h | h
      · exact h
      · exact (abs_lt.1 h).1
    obtain ⟨ie, V, δ, H, hv⟩ := base_big hB m hx hxa (p2 hp) hF
    exact armZw_spec m H hv

end Mathri.Expm1
