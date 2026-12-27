/-
The programs of `Mathri.Expm1.F64.AnyMode.NoFma.Base` for a base with `BaseOK` and `SqOK`: in
round-down, round-up and round-toward-zero `bxNfF` is faithful on every finite `x` up to overflow and
`+∞` above (`bxNf_spec`), keeps `±0` (`bxNf_zero`), and `bxNfCRF` returns NaN or `e^(x·λ) - 1` rounded
in the mode for `2^-1021 ≤ |x|` (`bxNfCR_spec`).
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Base
public import Mathri.Expm1.F64.AnyMode.BaseSpec
import Mathri.Expm1.F64.AnyMode.NoFma.BaseScaled
import Mathri.Expm1.F64.AnyMode.NoFma.BaseArm
import Mathri.Expm1.F64.AnyMode.NoFma.BaseSq
import Mathri.Expm1.F64.AnyMode.NoFma.BaseTinyCR
import Mathri.Expm1.F64.AnyMode.NoFma.Arm
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.ModeZiv

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- What the large arguments of a base need: the words `wSq` (value `s`) where the squared path starts,
`wTop` (value `q`) of the largest finite result, and the next one (value `n`). -/
structure SqOK (B : BaseNfW) (lam F bnd s q n : ℝ) : Prop where
  sq_word : 2 ^ 52 ≤ B.wSq.toNat
  sq_lt : B.wSq.toNat < 2 ^ 63
  sq_val : wordAbs B.wSq.toNat = s
  sq_lam : 690 ≤ s * lam
  sq_bnd : s ≤ bnd
  sq_far : F ≤ s
  top_word : 2 ^ 52 ≤ B.wTop.toNat
  top_lt : B.wTop.toNat < 0x7fe0000000000000
  top_val : wordAbs B.wTop.toNat = q
  top_lam : q * lam + 1 / 2 ^ 46 ≤ 1024 * Real.log 2
  top_bnd : q / 2 < bnd
  next_val : wordAbs (B.wTop.toNat + 1) = n
  far40 : 40 ≤ F * lam
  sq_top : s ≤ q
  top_next : q < n

/-- The exp path of a base. -/
theorem baseNf_big {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < bnd) (hT : T ≤ |val x|) (hF : -F < val x) :
    ∃ (ie : ℤ) (V δ : ℝ), ArmOK (expArmNf m x (ker m x).1 (ker m x).2.1 (ker m x).2.2) V δ ie ∧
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
  obtain ⟨δ, H⟩ := expArmNf_spec m (x := x) (T := E) hie1 hie2 hsc fth ffl h1 h2 hfl h2' hT0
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
theorem baseNf_words {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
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

/-! ## The programs -/

/-- No binary64 is between `q` and `n`. -/
theorem sqOK_cases {B : BaseNfW} {lam F bnd s q n : ℝ} (hS : SqOK B lam F bnd s q n)
    {x : Binary64} (hx : Fin64 x) : val x ≤ q ∨ n ≤ val x := by
  refine (le_or_gt (val x) q).imp id fun h => ?_
  have q0 : 0 ≤ q := hS.top_val ▸ (wordAbs_pos _).le
  have x0 : 0 ≤ val x := q0.trans h.le
  have c := word_cmp hx (c := B.wTop.toNat) hS.top_word
  have hw : B.wTop.toNat + 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra h'
    have : |val x| ≤ q := by
      rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ B.wTop.toNat by omega)
        with d | d
      · exact hS.top_val ▸ (c.1 d).le
      · exact hS.top_val ▸ (c.2.1 d).le
    rw [abs_of_nonneg x0] at this
    exact absurd this (not_le.2 h)
  have := (abs_cmp hx (c := B.wTop.toNat + 1) (hS.top_word.trans (Nat.le_succ _))
    hS.next_val).2 (not_lt.2 hw)
  rwa [abs_of_nonneg x0] at this

/-- **The faithful program** of a base in the directed modes. -/
theorem bxNf_spec {B : BaseNfW} {ker : BaseKer} {lam T F bnd s q n : ℝ}
    (hB : BaseOK B.toBaseW ker lam T F bnd) (hS : SqOK B lam F bnd s q n)
    {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    (val x < n → Fin64 (bxNfF B ker m x) ∧
        |val (bxNfF B ker m x) - (Real.exp (val x * lam) - 1)| ≤
          ulp (Real.exp (val x * lam) - 1)) ∧
      (n ≤ val x → bxNfF B ker m x = inf64) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  obtain ⟨p1, p2, q1, q2⟩ := baseNf_words hB hx
  have h56 := abs_cmp hx (c := wTinyB.toNat) (T := 1 / 2 ^ 56) (by decide)
    (by unfold wordAbs; norm_num [show wTinyB.toNat = 0x3c70000000000000 from rfl])
  have hSq := abs_cmp hx (c := B.wSq.toNat) hS.sq_word hS.sq_val
  have Ts : T ≤ s := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_le.1 h).le hlam0.le
    linarith only [this, hS.sq_lam, hB.poly_hi, show (0 : ℝ) ≤ 1 / 2 ^ 20 by positivity]
  have fin : ∀ z : Binary64, val x ≤ q → Fin64 z →
      |val z - (Real.exp (val x * lam) - 1)| ≤ ulp (Real.exp (val x * lam) - 1) →
      (val x < n → Fin64 z ∧ |val z - (Real.exp (val x * lam) - 1)| ≤
        ulp (Real.exp (val x * lam) - 1)) ∧ (n ≤ val x → z = inf64) :=
    fun z hq f e => ⟨fun _ => ⟨f, e⟩, fun h => absurd (lt_of_lt_of_le hS.top_next h)
      (not_lt.2 hq)⟩
  have small : |val x| < s → val x ≤ q := fun h =>
    (le_abs_self _).trans (h.le.trans hS.sq_top)
  unfold bxNfF
  rw [show (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from
    word64_abs_toNat x]
  split_ifs with hp ht hf hsq htop
  · have hq := small (lt_of_lt_of_le (p1 hp) Ts)
    unfold bxTinyNf
    rw [show (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from
      word64_abs_toNat x]
    split_ifs with hs
    · obtain ⟨f, e⟩ := sub_spec hB hx hs
      exact fin _ hq f e
    · have h0 : (B.aSub.toNat : ℝ) * 2 ^ (-1074 : ℤ) ≤ |val x| := by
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
      obtain ⟨f, e⟩ := scaledNf_spec hB hm hx h0 (h56.1 ht).le
      exact fin _ hq f e
  · obtain ⟨δ, H⟩ := bxArmNf_spec hB m hx (h56.2 ht) (p1 hp)
    obtain ⟨f, e⟩ := ddFix_spec hm H
    exact fin _ (small (lt_of_lt_of_le (p1 hp) Ts)) f e
  · have h0 := q1 hf
    have F40 : val x * lam ≤ -40 := by
      have := mul_le_mul_of_nonneg_right h0 hlam0.le
      linarith only [this, hS.far40]
    obtain ⟨f, -, e⟩ := farNf_spec m F40
    have neg : val x ≤ 0 := by
      by_contra h
      have := mul_pos (not_le.1 h) hlam0
      linarith only [this, F40]
    have q0 : (0 : ℝ) ≤ q := by
      have h2 := hS.sq_lam
      have h3 := hS.sq_top
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (h3.trans (not_le.1 h).le) hlam0.le
      linarith only [this, h2]
    exact fin _ (neg.trans q0) f e
  · have hxa : |val x| < s := hSq.1 hsq
    have hF : -F < val x := by
      rcases q2 hf with h | h
      · exact h
      · exact (abs_lt.1 h).1
    obtain ⟨ie, V, δ, H, hv⟩ := baseNf_big hB m hx (lt_of_lt_of_le hxa hS.sq_bnd) (p2 hp) hF
    obtain ⟨f, e⟩ := armFix_spec hm H hv
    exact fin _ (small hxa) f e
  all_goals
    have hs' : s ≤ |val x| := hSq.2 hsq
    have hF : -F < val x := by
      rcases q2 hf with h | h
      · exact h
      · exact absurd (lt_of_lt_of_le h (hS.sq_far.trans hs')) (lt_irrefl _)
    have s0 : 0 < s := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hlam0.le
      linarith only [this, hS.sq_lam]
    have xpos : 0 ≤ val x := by
      by_contra h
      rw [abs_of_neg (not_le.1 h)] at hs'
      linarith only [hs', hF, hS.sq_far]
    have xs : s ≤ val x := by rwa [abs_of_nonneg xpos] at hs'
    have hw := toNatBits_lt64 x
    have pos : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra h
      have := (val_word_sign x hx).2.1 (not_lt.1 h)
      linarith only [this, xs, s0]
    rw [ux_toNat] at htop
  · have hn := (abs_cmp hx (c := B.wTop.toNat + 1) (by have := hS.top_word; omega) hS.next_val).2
      (by omega)
    rw [abs_of_nonneg xpos] at hn
    refine ⟨fun h => absurd h (not_lt.2 hn), fun _ => emNfOvf_eq m⟩
  · have c := word_cmp hx (c := B.wTop.toNat) hS.top_word
    have hq : val x ≤ q := by
      refine (le_abs_self _).trans ?_
      rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ B.wTop.toNat by omega)
        with d | d
      · exact hS.top_val ▸ (c.1 d).le
      · exact hS.top_val ▸ (c.2.1 d).le
    have xq := mul_le_mul_of_nonneg_right hq hlam0.le
    have sx := mul_le_mul_of_nonneg_right xs hlam0.le
    obtain ⟨f, e⟩ := sqBase_spec hB hm hx (by linarith only [sx, hS.sq_lam])
      (by linarith only [xq, hS.top_lam]) (by
        rw [abs_of_nonneg (by linarith only [xpos])]
        linarith only [hq, hS.top_bnd]) rfl
    exact fin _ hq f e

/-- `±0` is kept. -/
theorem bxNf_zero {B : BaseNfW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B.toBaseW ker lam T F bnd) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : val x = 0) : bxNfF B ker m x = x := by
  have w0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    by_contra h
    exact (val_word_sign x hx).2.2.1 h h0
  have h1 : 0 < B.aSub.toNat := lt_of_lt_of_le (by norm_num) hB.sub_lo
  have h2 : 0 < B.aPoly.toNat := lt_of_lt_of_le (by norm_num) hB.poly_word
  unfold bxNfF bxTinyNf
  rw [show (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from
    word64_abs_toNat x, w0, ite_eq_left h2, ite_eq_left (by decide : 0 < wTinyB.toNat),
    ite_eq_left h1]
  exact sub_zero_eq hB w0

/-- **The correctly rounding program** of a base: NaN, or `e^(x·λ) - 1` rounded in the mode, on
`2^-1021 ≤ |x|`, finite. -/
theorem bxNfCR_spec {B : BaseNfW} {ker : BaseKer} {lam T F bnd s q n : ℝ}
    (hB : BaseOK B.toBaseW ker lam T F bnd) (hS : SqOK B lam F bnd s q n) (m : Mode)
    {x : Binary64} (hx : Fin64 x) (hx0 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x|) :
    bxNfCRF B ker m x = altNaN64 ∨ IsRound m (Real.exp (val x * lam) - 1) (bxNfCRF B ker m x) := by
  obtain ⟨p1, p2, q1, q2⟩ := baseNf_words hB hx
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  have h56 := abs_cmp hx (c := wTinyB.toNat) (T := 1 / 2 ^ 56) (by decide)
    (by unfold wordAbs; norm_num [show wTinyB.toNat = 0x3c70000000000000 from rfl])
  have hSq := abs_cmp hx (c := B.wSq.toNat) hS.sq_word hS.sq_val
  unfold bxNfCRF
  rw [show (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from
    word64_abs_toNat x]
  split_ifs with hp ht hf hsq
  · exact tinyNfCR_spec hB m hx hx0 (h56.1 ht).le
  · obtain ⟨δ, H⟩ := bxArmNf_spec hB m hx (h56.2 ht) (p1 hp)
    exact ddZw_spec m H
  · have h0 := q1 hf
    have F40 : val x * lam ≤ -40 := by
      have := mul_le_mul_of_nonneg_right h0 hlam0.le
      linarith only [this, hS.far40]
    obtain ⟨f, v, -⟩ := farNf_spec m F40
    refine Or.inr (isRound_fin f v ?_)
    have he : Real.exp (val x * lam) ≤ 1 / 2 := by
      have a : Real.exp (val x * lam) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith only [F40])
      refine a.trans ?_
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this])
    have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [abs_sub_comm]
    exact h900.trans (le_trans (by linarith only [he]) (le_abs_self _))
  · have hF : -F < val x := by
      rcases q2 hf with h | h
      · exact h
      · exact (abs_lt.1 h).1
    obtain ⟨ie, V, δ, H, hv⟩ := baseNf_big hB m hx (lt_of_lt_of_le (hSq.1 hsq) hS.sq_bnd) (p2 hp) hF
    exact armZw_spec m H hv
  · exact Or.inl rfl

end Mathri.Expm1
