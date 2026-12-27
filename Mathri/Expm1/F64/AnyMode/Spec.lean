/-
The programs of `Mathri.Expm1.F64.AnyMode.Fn` keep their promises on finite `|x| < 708` in
round-down, round-up and round-toward-zero: `emAnyF` is faithful and keeps `±0` (`emAny_spec`), and
`emAnyCRF` returns NaN or `e^x - 1` rounded in the mode for `2^-54 ≤ |x|` (`emAnyCR_spec`).
-/
module

public import Mathri.Expm1.F64.AnyMode.Fn
public import Mathri.Exp.F64.Inst
import Mathri.Exp.F64.CR.AnyKer
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.CellSigned
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The words -/

theorem abs_word (x : Binary64) :
    (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  word64_abs_toNat x

theorem ux_toNat (x : Binary64) : (ux64 x).toNat = ExecFloat.Binary.toNatBits x := by
  unfold ux64; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

/-- A word comparison of `|x|` against a normal constant of value `T`. -/
theorem abs_cmp {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c) {T : ℝ}
    (hT : wordAbs c = T) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < c → |val x| < T) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < c → T ≤ |val x|) := by
  obtain ⟨h1, h2, h3⟩ := word_cmp hx hc
  refine ⟨fun h => hT ▸ h1 h, fun h => ?_⟩
  rcases lt_or_eq_of_le (not_lt.1 h) with h' | h'
  · exact hT ▸ (h3 h').le
  · exact hT ▸ (h2 h'.symm).ge

/-- The word of the bound `708`. -/
theorem emAny_cond {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 <
    0x4086200000000000) : Fin64 x ∧ |val x| < 708 := by
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  exact ⟨hf, (abs_cmp hf (c := 0x4086200000000000) (by norm_num)
    (show wordAbs 0x4086200000000000 = 708 by unfold wordAbs; norm_num)).1 h⟩

/-! ## The far end -/

/-- `-1 + 2^-100·|x|` and `T - 1` round alike for `-1100 < x < 0` and `0 < T < 2^-55`. -/
theorem far_spec {m : Mode} {x : Binary64} {T : ℝ} (hx : Fin64 x) (h1 : -1100 < val x)
    (h2 : val x < 0) (he0 : 0 < T) (he : T < 1 / 2 ^ 55) :
    Fin64 (ExecFloat.Binary.fma x (d64 wNegFar) (d64 wMOne) m) ∧
      val (ExecFloat.Binary.fma x (d64 wNegFar) (d64 wMOne) m) = Model.roundAt fmt (T - 1) m ∧
      |val (ExecFloat.Binary.fma x (d64 wNegFar) (d64 wMOne) m) - (T - 1)| ≤ ulp (T - 1) := by
  obtain ⟨fn, vn⟩ : Fin64 (d64 wNegFar) ∧ val (d64 wNegFar) = -(1 / 2 ^ 100) := by
    obtain ⟨f, v⟩ := of_decodes (w := wNegFar) (q := -(1 / 2 ^ 100)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fo, vo⟩ : Fin64 (d64 wMOne) ∧ val (d64 wMOne) = -1 := by
    obtain ⟨f, v⟩ := of_decodes (w := wMOne) (q := -1) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  set X := val x with hXd
  set z := X * -(1 / 2 ^ 100) + -1 with hz
  set V := T - 1 with hVd
  have ht0 : 0 < X * -(1 / 2 ^ 100) := by
    exact mul_pos_of_neg_of_neg h2 (by norm_num)
  have ht : X * -(1 / 2 ^ 100) < 1 / 2 ^ 55 := by
    have : X * -(1 / 2 ^ 100) ≤ 1100 * (1 / 2 ^ 100) := by
      rw [mul_neg, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [h1]) (by norm_num)
    exact this.trans_lt (by norm_num)
  have hzn : z < 0 := by
    rw [hz]; linarith only [ht, show (1 : ℝ) / 2 ^ 55 < 1 by norm_num]
  have hVn : V < 0 := by
    rw [hVd]; linarith only [he, show (1 : ℝ) / 2 ^ 55 < 1 by norm_num]
  have big : |z| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    rw [abs_of_neg hzn, hz]; linarith only [ht0]
  obtain ⟨f, v⟩ := fmaM_val m hx fn fo (by rw [← hXd, vn, vo, ← hz]; exact big)
  rw [← hXd, vn, vo, ← hz] at v
  -- both lie in the last cell below `1`
  set n : ℕ := 1023 * 2 ^ 53 - 1 with hnd
  have g0 : g54 n = 1 - 1 / 2 ^ 54 := by
    have e1 : ¬ n < 2 ^ 53 := by omega
    have e2 : n % 2 ^ 53 = 2 ^ 53 - 1 := by omega
    have e3 : n / 2 ^ 53 = 1022 := by omega
    unfold g54
    rw [ite_eq_right e1, e2, e3,
      show ((1022 : ℕ) : ℤ) - 1076 = -54 by norm_num]
    norm_num
  have g1 : g54 (n + 1) = 1 := by
    have e0 : n + 1 = 1023 * 2 ^ 53 := by omega
    have e1 : ¬ n + 1 < 2 ^ 53 := by omega
    have e2 : (n + 1) % 2 ^ 53 = 0 := by omega
    have e3 : (n + 1) / 2 ^ 53 = 1023 := by omega
    unfold g54
    rw [ite_eq_right e1, e2, e3,
      show ((1023 : ℕ) : ℤ) - 1076 = -53 by norm_num]
    norm_num
  have h55 : (1 : ℝ) / 2 ^ 55 < 1 / 2 ^ 54 := by norm_num
  have hr : Model.roundAt fmt z m = Model.roundAt fmt V m := by
    refine roundAt_eq_of_cell_signed m n (by simp only [hzn, hVn]) ?_ ?_ ?_ ?_
    · rw [g0, abs_of_neg hzn, hz]; linarith only [ht, h55]
    · rw [g1, abs_of_neg hzn, hz]; linarith only [ht0]
    · rw [g0, abs_of_neg hVn, hVd]; linarith only [he, h55]
    · rw [g1, abs_of_neg hVn, hVd]; linarith only [he0]
  refine ⟨f, v.trans hr, ?_⟩
  have gm : OnGrid (-1 : ℝ) := by
    simpa using onGrid_neg (by simpa using onGrid_int 1 (by norm_num) : OnGrid (1 : ℝ))
  have gm' : OnGrid (-(1 - 1 / 2 ^ 53) : ℝ) := by
    refine onGrid_neg ?_
    have := onGrid_of_int (2 ^ 53 - 1) (-53) (by norm_num) (by norm_num)
    rwa [show (((2 ^ 53 - 1 : ℤ)) : ℝ) * 2 ^ (-53 : ℤ) = 1 - 1 / 2 ^ 53 by norm_num] at this
  have hV1 : -1 ≤ V := by rw [hVd]; linarith only [he0]
  have hV2 : V ≤ -(1 - 1 / 2 ^ 53) := by
    rw [hVd]; linarith only [he, show (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 53 by norm_num]
  obtain ⟨r1, r2⟩ := roundAtM_between m gm gm' hV1 hV2
  have hu : (1 : ℝ) / 2 ^ 53 ≤ ulp V := by
    have := ulp_ge_pow (v := V) (E := -1) (by
      rw [abs_of_neg hVn, hVd, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
      linarith only [he, show (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 by norm_num])
    rwa [show (2 : ℝ) ^ (-1 - 52 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  rw [v, hr]
  refine le_trans ?_ hu
  rw [abs_le]
  constructor <;> linarith only [r1, r2, hV1, hV2]

theorem exp_small {t : ℝ} (h : t ≤ -40) : Real.exp t < 1 / 2 ^ 55 := by
  have a : Real.exp t ≤ Real.exp (-40) := Real.exp_le_exp.2 h
  have b : Real.exp (-40) < 1 / 2 ^ 55 := by
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have e1 := Real.exp_one_gt_d9
    have : Real.exp 40 = Real.exp 1 ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact lt_of_lt_of_le (by norm_num : (2 : ℝ) ^ 55 < (2718 / 1000) ^ 40)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [e1]) 40)
  linarith only [a, b]

/-! ## The exp path -/

private theorem big_arm {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 708) (h16 : 1 / 16 ≤ |val x|) (hfar : ¬ wFarE.toNat < (ux64 x).toNat) :
    ∃ (ie : ℤ) (V δ : ℝ), ArmOK (expArm m x (acKer E m x).1 (acKer E m x).2.1 (acKer E m x).2.2)
      V δ ie ∧ Real.exp (val x) - 1 = V * 2 ^ ie := by
  obtain ⟨ie, hie1, hie2, hsc, fth, ffl, h1, h2, hfl, hv⟩ := acKer_spec hI m hx hxa
  have hw := toNatBits_lt64 x
  rw [ux_toNat, show wFarE.toNat = 0xc043ffffffffffff from rfl] at hfar
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  set T := Real.exp (val x) with hTd
  have hT : T * 2 ^ (-ie) = (2 : ℝ) ^ (val x / Real.log 2 - ie) := by
    rw [hTd, Mathri.Real.exp_eq_two_rpow, sub_eq_add_neg, Mathri.Real.two_rpow_add,
      ← Real.rpow_intCast]
    norm_num
  have hlow : -40 ≤ val x := by
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · linarith only [s1 hs]
    · have h40 := (abs_cmp hx (c := 0x4044000000000000) (by norm_num)
        (show wordAbs 0x4044000000000000 = 40 by unfold wordAbs; norm_num)).1 (by omega)
      linarith only [(abs_lt.1 h40).1]
  have hT0 : 1 / 2 ^ 60 ≤ T := by
    have a : Real.exp (-40) ≤ T := Real.exp_le_exp.2 hlow
    refine le_trans ?_ a
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
    have e1 := Real.exp_one_lt_d9
    have : Real.exp 40 = Real.exp 1 ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [e1] :
      Real.exp 1 ≤ 2719 / 1000) 40) (by norm_num)
  have e16 : Real.exp (1 / 16) ≥ 17 / 16 := by
    have := Real.add_one_le_exp (1 / 16 : ℝ); linarith only [this]
  have hsign : wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat ↔
      2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
    rw [show wSignM.toNat = 2 ^ 63 - 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    omega
  have h2' : |val (acKer E m x).1 + val (acKer E m x).2.1 - T * 2 ^ (-ie)| ≤
      27 * val (acKer E m x).1 / 2 ^ 66 := by
    rw [hT]; linarith only [hv, h1]
  obtain ⟨δ, H⟩ := expArm_spec m (x := x) (T := T) hie1 hie2 hsc fth ffl h1 h2 hfl h2' hT0
    (fun h => by
      have hx0 := s2 (hsign.1 h)
      rw [abs_of_nonpos hx0] at h16
      have a : T ≤ Real.exp (-(1 / 16)) := Real.exp_le_exp.2 (by linarith only [h16])
      refine a.trans ?_
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith only [e16])
    (fun h => by
      have hx0 := s1 (by rw [hsign] at h; omega)
      rw [abs_of_nonneg hx0] at h16
      have a : Real.exp (1 / 16) ≤ T := Real.exp_le_exp.2 h16
      linarith only [a, e16])
  refine ⟨ie, _, δ, H, ?_⟩
  rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]

/-! ## The programs -/

/-- `e^x - 1 ≈ x` for `|x| < 2^-54`. -/
private theorem tiny_spec {x : ℝ} (h : |x| < 1 / 2 ^ 54) :
    |x - (Real.exp x - 1)| ≤ ulp (Real.exp x - 1) := by
  set V := Real.exp x - 1 with hV
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := x) (h.le.trans (by norm_num))
  rw [← hV, ← sq_abs] at h2
  have hsq : |x| ^ 2 ≤ |x| * (1 / 2 ^ 54) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
  have h3 : |x| * (1 - 1 / 2 ^ 54) ≤ |V| := by
    have := abs_sub_abs_le_abs_sub x V
    rw [abs_sub_comm x] at this
    linarith only [this, h2, hsq]
  have h4 := ulp_ge V
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h4
  rw [abs_sub_comm]
  have := abs_nonneg x
  linarith only [h2, hsq, h3, h4, this]

/-- **The faithful program** in the directed modes, on `|x| < 708`. -/
theorem emAny_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 708) :
    Fin64 (emAnyF E m x) ∧
      |val (emAnyF E m x) - (Real.exp (val x) - 1)| ≤ ulp (Real.exp (val x) - 1) := by
  have h16 := abs_cmp hx (c := wPolyA.toNat) (T := 1 / 16) (by decide)
    (by unfold wordAbs; norm_num [show wPolyA.toNat = 0x3fb0000000000000 from rfl])
  have h54 := abs_cmp hx (c := wTinyA.toNat) (T := 1 / 2 ^ 54) (by decide)
    (by unfold wordAbs; norm_num [show wTinyA.toNat = 0x3c90000000000000 from rfl])
  unfold emAnyF
  rw [abs_word]
  split_ifs with hp ht hf
  · exact ⟨hx, tiny_spec (h54.1 ht)⟩
  · exact polyFix_spec hm hx (le_trans (by norm_num) (h54.2 ht)) (h16.1 hp).le
  · rw [ux_toNat, show wFarE.toNat = 0xc043ffffffffffff from rfl] at hf
    have hw := toNatBits_lt64 x
    have h40 := (abs_cmp hx (c := 0x4044000000000000) (by norm_num)
      (show wordAbs 0x4044000000000000 = 40 by unfold wordAbs; norm_num)).2 (by omega)
    have h0 := (val_word_sign x hx).2.1 (by omega)
    rw [abs_of_nonpos h0] at h40
    obtain ⟨f, -, e⟩ := far_spec (m := m) (T := Real.exp (val x)) hx
      (by linarith only [(abs_lt.1 hxa).1]) (by linarith only [h40]) (Real.exp_pos _)
      (exp_small (by linarith only [h40]))
    exact ⟨f, e⟩
  · obtain ⟨ie, V, δ, H, hv⟩ := big_arm hI m hx hxa (h16.2 hp) hf
    exact armFix_spec hm H hv

/-- `±0` is kept. -/
theorem emAny_zero (E : E64eWords) (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    emAnyF E m x = x := by
  have h54 := abs_cmp hx (c := wTinyA.toNat) (T := 1 / 2 ^ 54) (by decide)
    (by unfold wordAbs; norm_num [show wTinyA.toNat = 0x3c90000000000000 from rfl])
  have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyA.toNat := by
    by_contra h
    have := h54.2 h
    rw [h0, abs_zero] at this
    exact absurd this (not_le.2 (by positivity))
  unfold emAnyF
  rw [abs_word, ite_eq_left (lt_trans ht (by decide)), ite_eq_left ht]

/-- **The correctly rounding program**: NaN, or `e^x - 1` rounded in the mode, on
`2^-54 ≤ |x| < 708`. -/
theorem emAnyCR_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hx0 : 1 / 2 ^ 54 ≤ |val x|) (hxa : |val x| < 708) :
    emAnyCRF E m x = altNaN64 ∨ IsRound m (Real.exp (val x) - 1) (emAnyCRF E m x) := by
  have h16 := abs_cmp hx (c := wPolyA.toNat) (T := 1 / 16) (by decide)
    (by unfold wordAbs; norm_num [show wPolyA.toNat = 0x3fb0000000000000 from rfl])
  unfold emAnyCRF
  rw [abs_word]
  split_ifs with hp hf
  · exact polyZw_spec m hx (le_trans (by norm_num) hx0) (h16.1 hp).le
  · rw [ux_toNat, show wFarE.toNat = 0xc043ffffffffffff from rfl] at hf
    have hw := toNatBits_lt64 x
    have h40 := (abs_cmp hx (c := 0x4044000000000000) (by norm_num)
      (show wordAbs 0x4044000000000000 = 40 by unfold wordAbs; norm_num)).2 (by omega)
    have h0 := (val_word_sign x hx).2.1 (by omega)
    rw [abs_of_nonpos h0] at h40
    obtain ⟨f, v, -⟩ := far_spec (m := m) (T := Real.exp (val x)) hx
      (by linarith only [(abs_lt.1 hxa).1]) (by linarith only [h40]) (Real.exp_pos _)
      (exp_small (by linarith only [h40]))
    refine Or.inr (isRound_fin f v ?_)
    have he : Real.exp (val x) ≤ 1 / 2 := by
      have a : Real.exp (val x) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith only [h40])
      refine a.trans ?_
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this])
    have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [abs_sub_comm]
    exact h900.trans (le_trans (by linarith only [he]) (le_abs_self _))
  · obtain ⟨ie, V, δ, H, hv⟩ := big_arm hI m hx hxa (h16.2 hp) hf
    exact armZw_spec m H hv

end Mathri.Expm1
