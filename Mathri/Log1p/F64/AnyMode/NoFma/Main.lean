/-
`crFn` and `pnFn` of `Mathri.Log1p.F64.AnyMode.NoFma.Fn` on every input: `cr` is NaN or rounded in the
mode from `lo` on (`crFn_spec`), `pN` is faithful, with the special values (`pnFn_spec`).
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.Run
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log.LFN Mathri.NoFma
  Mathri.Log1p.AnyMode FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem ulp_norm {v : ℝ} (hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) : ulp v ≤ |v| / 2 ^ 52 := by
  have v0 : 0 < |v| := lt_of_lt_of_le (two_zpow_pos _) hv
  obtain ⟨E, h1, h2⟩ := exists_mem_Ico_zpow v0 (one_lt_two (α := ℝ))
  have hE : -1022 < E + 1 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (hv.trans_lt h2)
  have := ulp_le_of_lt (abs_pos.1 v0) (by omega) h2
  refine this.trans ?_
  rw [show E + 1 - 53 = E + -52 by ring, zpow_add₀ (by norm_num),
    show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num, mul_one_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- A faithful `v·2^200`, times `2^-200`, is faithful. -/
theorem down_faithful (m : Mode) {z : Binary64} {v : ℝ} (fz : Fin64 z)
    (er : |val z - v * 2 ^ 200| ≤ ulp (v * 2 ^ 200)) (h1 : 5 / 4 * 2 ^ (-1022 : ℤ) ≤ |v|)
    (h2 : |v| ≤ 1) : Fin64 (ExecFloat.Binary.mul z (d64 wLpDown) m) ∧
      |val (ExecFloat.Binary.mul z (d64 wLpDown) m) - v| ≤ ulp v := by
  obtain ⟨fdn, vdn⟩ := wLpDown_spec
  have e200 : (2 : ℝ) ^ (200 : ℤ) = 2 ^ 200 := zpow_natCast _ _
  have p := two_zpow_pos (-1022)
  have v1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| :=
    le_trans (le_mul_of_one_le_left p.le (by norm_num : (1 : ℝ) ≤ 5 / 4)) h1
  have v2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ (200 : ℤ)| := by
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
    exact v1.trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_zpow₀ (by norm_num) (by norm_num)))
  have hu : ulp (v * 2 ^ 200) = ulp v * 2 ^ 200 := by
    rw [← e200]; exact ulp_mul_two_zpow 200 v1 v2
  have us : ulp v ≤ |v| / 2 ^ 52 := ulp_norm v1
  have er' : |val z / 2 ^ 200 - v| ≤ ulp v := by
    have e : val z / 2 ^ 200 - v = (val z - v * 2 ^ 200) / 2 ^ 200 := by field_simp
    rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity),
      div_le_iff₀ (by positivity), ← hu]
    exact er
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z / 2 ^ 200| := by
    have a := abs_sub_abs_le_abs_sub v (val z / 2 ^ 200)
    rw [abs_sub_comm v] at a
    linarith only [a, er', us, h1, p]
  have zv : val z * val (d64 wLpDown) = val z / 2 ^ 200 := by rw [vdn]; ring
  have bz : |val z / 2 ^ 200| ≤ 2 := by
    have a := abs_sub_abs_le_abs_sub (val z / 2 ^ 200) v
    linarith only [a, er', us, h2, abs_nonneg v]
  have two : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rwa [zpow_one] at this
  obtain ⟨f, vr⟩ := mulM_spec m fz fdn (by rw [zv]; exact bz.trans two)
  have low' : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z * 2 ^ (-200 : ℤ)| := by
    have : val z * 2 ^ (-200 : ℤ) = val z / 2 ^ 200 := by rw [zpow_neg, e200, div_eq_mul_inv]
    rwa [this]
  have zl : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z| := by
    refine low.trans ?_
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
  have k := roundAtM_mul_two_zpow m (-200) zl low'
  rw [roundAtM_of_onGrid m (onGrid_val fz), zpow_neg, e200, ← div_eq_mul_inv] at k
  refine ⟨f, ?_⟩
  rw [vr, zv, k]; exact er'

/-! ## `cr` -/

private theorem ite_evalM3 (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c a b).evalM m pool ρ = if c.evalM m pool ρ = true then a.evalM m pool ρ
      else b.evalM m pool ρ := by rw [Exp.evalM]

private theorem ax_cond (m : Mode) (pool : Nat → Binary32) (x : Binary64) (w : BitVec 64) :
    (Exp.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word w) :
      Exp [.f64] .bool).evalM m pool (.cons x .nil) = true ↔ AxLt x w := by
  simp only [Exp.evalM, Env.get, AxLt, decide_eq_true_eq]

private theorem ux_cond (m : Mode) (pool : Nat → Binary32) (x : Binary64) (w : BitVec 64) :
    (Exp.ult (.bits64 (v# 0)) (.word w) : Exp [.f64] .bool).evalM m pool (.cons x .nil) = true ↔
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < w.toNat := by
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]

/-- The word of a finite `x > -1` is below that of `-1`. -/
theorem ux_of_gt {x : Binary64} (hx : Fin64 x) (h : -1 < val x) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat := by
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  change _ < 0xbff0000000000000
  by_contra c
  rw [not_lt] at c
  obtain ⟨-, s2, -, -⟩ := val_word_sign x hx
  have neg := s2 (le_trans (by norm_num) c)
  have := le_abs_of_ax hx (T := 1023) (by norm_num) (by norm_num) (by omega)
  rw [show (((1023 : ℕ) : ℤ) - 1023) = 0 by norm_num, zpow_zero, abs_of_nonpos neg] at this
  linarith only [this, h]

/-- From the word of `-1` on, `x` is at most `-1`, or not a number of the domain. -/
theorem le_of_ux {x : Binary64} (hx : Fin64 x)
    (h : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat) :
    val x ≤ -1 := by
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, not_lt] at h
  change 0xbff0000000000000 ≤ _ at h
  obtain ⟨-, s2, -, -⟩ := val_word_sign x hx
  have neg := s2 (le_trans (by norm_num) h)
  have := le_abs_of_ax hx (T := 1023) (by norm_num) (by norm_num) (by omega)
  rw [show (((1023 : ℕ) : ℤ) - 1023) = 0 by norm_num, zpow_zero, abs_of_nonpos neg] at this
  linarith only [this]

private theorem nan_round (m : Mode) (pool : Nat → Binary32) (ρ : Env [.f64]) :
    (Exp.ofBits64 (.word 0x7ff8000000000000#64) : Exp [.f64] .f64).evalM m pool ρ = altNaN64 := by
  simp only [Exp.evalM]; rfl

/-- **NaN or rounded in the mode**, from `lo` on. -/
theorem crFn_spec {A : LPN} {L : ℝ} (hA : LPNOK A L) (m : Mode) (name : String) {x : Binary64} (hx : Fin64 x)
    (ht : AxLt x wLpTiny → (tinyCrIR A).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        altNaN64 ∨ IsRound m (Real.log (1 + val x) / L)
          ((tinyCrIR A).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil))) :
    (crFn A name).runM m x = altNaN64 ∨ IsRound m (Real.log (1 + val x) / L) ((crFn A name).runM m x) := by
  set pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w with hpool
  have e : (crFn A name).runM m x =
      if AxLt x wLpTiny then (tinyCrIR A).evalM m pool (.cons x .nil)
      else if AxLt x wLpSmall then (smallIR A (crEndIR A)).evalM m pool (.cons x .nil)
      else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
        then (bigIR A id (crEndIR A)).evalM m pool (.cons x .nil) else altNaN64 := by
    unfold Fn1D.runM crFn
    dsimp only
    rw [Exp.evalM, ite_evalM3]
    by_cases a : AxLt x wLpTiny
    · rw [ite_eq_left ((ax_cond m pool x _).2 a), ite_eq_left a]
    rw [ite_eq_right (mt (ax_cond m pool x _).1 a), ite_eq_right a, ite_evalM3]
    by_cases b : AxLt x wLpSmall
    · rw [ite_eq_left ((ax_cond m pool x _).2 b), ite_eq_left b]
    rw [ite_eq_right (mt (ax_cond m pool x _).1 b), ite_eq_right b, ite_evalM3]
    by_cases c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
    · rw [ite_eq_left ((ux_cond m pool x _).2 c), ite_eq_left c]
    rw [ite_eq_right (mt (ux_cond m pool x _).1 c), ite_eq_right c]
    exact nan_round m _ _
  rw [e]
  split_ifs with a b c
  · exact ht a
  · rw [smallCR_evalM m pool A x b]
    have sm := small_range hx b
    have h1 : -1 < val x := by
      have := abs_le.1 sm
      linarith only [this.1, show (1 : ℝ) / 2 ^ 8 < 1 by norm_num]
    exact lp_cr m hA hx h1 a
  · rw [bigCR_evalM m pool A x b]
    have h1 : -1 < val x := by
      by_contra h
      have hw := toNatBits_lt64 x
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at c
      change _ < 0xbff0000000000000 at c
      obtain ⟨s1, -, -, -⟩ := val_word_sign x hx
      have : val x < 0 := lt_of_le_of_lt (not_lt.1 h) (by norm_num)
      have hneg : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
        by_contra k
        exact absurd (s1 (by omega)) (not_le.2 this)
      have big := big_range hx b
      have lo : 1 ≤ |val x| := by rw [abs_of_neg this]; linarith only [not_lt.1 h]
      have k := abs_lt_of_ax hx (T := 1023) (by norm_num) (show
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 by omega)
      rw [show (((1023 : ℕ) : ℤ) - 1023) = 0 by norm_num, zpow_zero] at k
      linarith only [k, lo]
    exact lp_cr m hA hx h1 a
  · exact .inl rfl

/-! ## `pN` -/

/-- A finite `x` with a word below that of `-1` is above `-1`. -/
theorem gt_of_ux {x : Binary64} (hx : Fin64 x)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat) :
    -1 < val x := by
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at h
  change _ < 0xbff0000000000000 at h
  obtain ⟨s1, -, -, -⟩ := val_word_sign x hx
  by_cases k : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have := s1 k; linarith only [this]
  · have a := abs_lt_of_ax hx (T := 1023) (by norm_num) (show
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 by omega)
    rw [show (((1023 : ℕ) : ℤ) - 1023) = 0 by norm_num, zpow_zero] at a
    exact (abs_lt.1 a).1

/-- What the integer arm needs: the arguments of the program of every mode of the same base. -/
structure LPInt (A : LPN) (L : ℝ) (B : LPArgs) : Prop where
  ok : LPOK B L
  e : B.e = A.e
  wT : A.e = false → B.wT = A.wSub ∧ B.C = A.C
  /-- zero is in the integer arm -/
  pos : A.e = false → 0 < A.wSub.toNat
  /-- from `wSub` on the result is normal -/
  sub : A.e = false → ∀ x : Binary64, Fin64 x → |val x| ≤ 1 / 2 ^ 56 → ¬ AxLt x A.wSub →
    5 / 4 * 2 ^ (-1022 : ℤ) ≤ |Real.log (1 + val x) / L|

private theorem intIR_evalM {A : LPN} {B : LPArgs} (m : Mode) (pool : Nat → Binary32)
    (hB : B.e = false) (hC : B.C = A.C) (hw : B.wT = A.wSub) {x : Binary64} (h : AxLt x A.wSub) :
    (intIR A).evalM m pool (.cons x .nil) = lpTiny B m x := by
  unfold AxLt at h
  rw [← hw] at h
  unfold lpTiny
  simp only [hB, Bool.false_eq_true, ↓reduceIte, h, intIR, lpInt, hC, Exp.evalM, Env.get,
    decide_eq_true_eq]

/-- The tiny arm of `pN` is faithful, and `x` at zero. -/
theorem tinyPn_spec {A : LPN} {L : ℝ} (hA : LPNOK A L) {B : LPArgs} (hB : LPInt A L B) (m : Mode)
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (pool : Nat → Binary32) {x : Binary64}
    (hx : Fin64 x) (h1 : |val x| ≤ 1 / 2 ^ 56) :
    (Fin64 ((tinyPnIR A).evalM m pool (.cons x .nil)) ∧
      |val ((tinyPnIR A).evalM m pool (.cons x .nil)) - Real.log (1 + val x) / L| ≤
        ulp (Real.log (1 + val x) / L)) ∧
      (val x = 0 → (tinyPnIR A).evalM m pool (.cons x .nil) = x) := by
  have T := lp_tiny m hm hB.ok hx h1
  cases he : A.e
  swap
  · have e : (tinyPnIR A).evalM m pool (.cons x .nil) = x := by
      simp only [tinyPnIR, he, ↓reduceIte, Exp.evalM, Env.get]
    have e' : lpTiny B m x = x := by simp only [lpTiny, hB.e, he, ↓reduceIte]
    rw [e]; rw [e'] at T; exact ⟨T.1, fun _ => rfl⟩
  have eB : B.e = false := hB.e.trans he
  have ev : (tinyPnIR A).evalM m pool (.cons x .nil) =
      if AxLt x A.wSub then (intIR A).evalM m pool (.cons x .nil)
      else ExecFloat.Binary.mul (fixDD m (tinyH A m x) (tinyL A m x)) (d64 wLpDown) m := by
    simp only [tinyPnIR, he, Bool.false_eq_true, ↓reduceIte]
    rw [ite_evalM3]
    by_cases a : AxLt x A.wSub
    · rw [ite_eq_left ((ax_cond m pool x _).2 a), ite_eq_left a]
    rw [ite_eq_right (mt (ax_cond m pool x _).1 a), ite_eq_right a, tinyIR_evalM]
    rfl
  rw [ev]
  by_cases a : AxLt x A.wSub
  · rw [ite_eq_left a, intIR_evalM m pool eB (hB.wT he).2 (hB.wT he).1 a]; exact T
  rw [ite_eq_right a]
  have hv := hB.sub he x hx h1 a
  obtain ⟨-, -, -, -, -, -, hL1, -⟩ := lp_consts hA.all.all
  have H := tiny_near m hA hx h1 hv
  obtain ⟨ff, fe⟩ := H.faithful (by norm_num) hm
  refine ⟨down_faithful m ff fe hv (tiny_value hL1 h1).1, fun h0 => absurd hv ?_⟩
  have p := two_zpow_pos (-1022)
  rw [h0, add_zero, Real.log_one, zero_div, abs_zero, not_le]
  exact mul_pos (by norm_num) p

/-- **Faithful** on every finite `x > -1`, with the special values. -/
theorem pnFn_spec {A : LPN} {L : ℝ} (hA : LPNOK A L) {B : LPArgs} (hB : LPInt A L B) (m : Mode)
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (name : String) :
    (∀ x : Binary64, Fin64 x → -1 < val x → Fin64 ((pnFn A name).runM m x) ∧
      |val ((pnFn A name).runM m x) - Real.log (1 + val x) / L| ≤ ulp (Real.log (1 + val x) / L)) ∧
    (pnFn A name).runM m inf64 = inf64 ∧
    (pnFn A name).runM m (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = ninf64 ∧
    (∀ x : Binary64, ¬ (Fin64 x ∧ -1 ≤ val x) → x ≠ inf64 →
      ExecFloat.Binary.isNaN ((pnFn A name).runM m x) = true) ∧
    (∀ x : Binary64, Fin64 x → val x = 0 → (pnFn A name).runM m x = x) := by
  set pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w with hpool
  have inf_c : ∀ x : Binary64, (Exp.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
      (.word 0x7ff0000000000000#64) : Exp [.f64] .bool).evalM m pool (.cons x .nil) = true ↔
      AxLt x 0x7ff0000000000000#64 := fun x => ax_cond m pool x _
  have eq_c : ∀ x : Binary64, (Exp.eq (.bits64 (v# 0)) (.word 0xbff0000000000000#64) :
      Exp [.f64] .bool).evalM m pool (.cons x .nil) = true ↔
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0xbff0000000000000#64 := fun x => by
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  have e : ∀ x, (pnFn A name).runM m x =
      if AxLt x wLpTiny then (tinyPnIR A).evalM m pool (.cons x .nil)
      else if AxLt x wLpSmall then (smallIR A pnEndIR).evalM m pool (.cons x .nil)
      else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
        then (if AxLt x 0x7ff0000000000000#64 then (bigIR A id pnEndIR).evalM m pool (.cons x .nil)
          else x)
      else if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0xbff0000000000000#64 then ninf64
      else altNaN64 := by
    intro x
    unfold Fn1D.runM pnFn
    dsimp only
    rw [Exp.evalM, ite_evalM3]
    by_cases a : AxLt x wLpTiny
    · rw [ite_eq_left ((ax_cond m pool x _).2 a), ite_eq_left a]
    rw [ite_eq_right (mt (ax_cond m pool x _).1 a), ite_eq_right a, ite_evalM3]
    by_cases b : AxLt x wLpSmall
    · rw [ite_eq_left ((ax_cond m pool x _).2 b), ite_eq_left b]
    rw [ite_eq_right (mt (ax_cond m pool x _).1 b), ite_eq_right b, ite_evalM3]
    by_cases c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
    · rw [ite_eq_left ((ux_cond m pool x _).2 c), ite_eq_left c, ite_evalM3]
      by_cases d : AxLt x 0x7ff0000000000000#64
      · rw [ite_eq_left ((inf_c x).2 d), ite_eq_left d]
      rw [ite_eq_right (mt (inf_c x).1 d), ite_eq_right d]
      simp only [Exp.evalM, Env.get]
    rw [ite_eq_right (mt (ux_cond m pool x _).1 c), ite_eq_right c, ite_evalM3]
    by_cases d : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0xbff0000000000000#64
    · rw [ite_eq_left ((eq_c x).2 d), ite_eq_left d]
      simp only [Exp.evalM]; rfl
    rw [ite_eq_right (mt (eq_c x).1 d), ite_eq_right d]
    simp only [Exp.evalM]; rfl
  have fax : ∀ x : Binary64, AxLt x 0x7ff0000000000000#64 ↔ Fin64 x := fun x => by
    unfold AxLt
    rw [ax_toNat]
    exact ⟨fun h => fin_of_magword h, fun h => word_fin h⟩
  have lift : ∀ {x : Binary64} {w : BitVec 64}, w.toNat ≤ (0x7ff0000000000000#64).toNat →
      AxLt x w → Fin64 x := fun hw h => (fax _).1 (lt_of_lt_of_le h hw)
  have finite : ∀ x : Binary64, Fin64 x → -1 < val x →
      Fin64 ((pnFn A name).runM m x) ∧
        |val ((pnFn A name).runM m x) - Real.log (1 + val x) / L| ≤ ulp (Real.log (1 + val x) / L) := by
    intro x hx h1
    rw [e]
    by_cases a : AxLt x wLpTiny
    · rw [ite_eq_left a]
      exact (tinyPn_spec hA hB m hm pool hx (tiny_le hx a)).1
    rw [ite_eq_right a]
    by_cases b : AxLt x wLpSmall
    · rw [ite_eq_left b, smallPN_evalM m pool A x b]
      exact lp_pn m hm hA hx h1 a
    rw [ite_eq_right b, ite_eq_left (ux_of_gt hx h1), ite_eq_left ((fax x).2 hx),
      bigPN_evalM m pool A x b]
    exact lp_pn m hm hA hx h1 a
  refine ⟨finite, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · have w : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := by decide +kernel
    rw [e, ite_eq_right (by unfold AxLt; rw [w]; decide),
      ite_eq_right (by unfold AxLt; rw [w]; decide), ite_eq_left (by rw [w]; decide),
      ite_eq_right (by unfold AxLt; rw [w]; decide)]
  · have w : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) =
        0xbff0000000000000 := by decide +kernel
    rw [e, ite_eq_right (by unfold AxLt; rw [w]; decide),
      ite_eq_right (by unfold AxLt; rw [w]; decide), ite_eq_right (by rw [w]; decide),
      ite_eq_left (by rw [w])]
  · have nanw : ExecFloat.Binary.isNaN altNaN64 = true := by decide +kernel
    have notfin : AxLt x wLpSmall → False := fun b => by
      have fx := lift (by decide) b
      have sm := abs_le.1 (small_range fx b)
      exact hx ⟨fx, by linarith only [sm.1, show (1 : ℝ) / 2 ^ 8 < 1 by norm_num]⟩
    rw [e]
    by_cases a : AxLt x wLpTiny
    · rw [ite_eq_left a]
      exact absurd (notfin (lt_trans a (by decide))) id
    rw [ite_eq_right a]
    by_cases b : AxLt x wLpSmall
    · exact absurd (notfin b) id
    rw [ite_eq_right b]
    by_cases c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
    · rw [ite_eq_left c]
      by_cases d : AxLt x 0x7ff0000000000000#64
      · have fx := (fax x).1 d
        exact absurd (show Fin64 x ∧ -1 ≤ val x from ⟨fx, (gt_of_ux fx c).le⟩) hx
      rw [ite_eq_right d]
      have nf : ¬ Fin64 x := fun h => d ((fax x).2 h)
      by_contra hn
      rw [Bool.not_eq_true] at hn
      have w := word_inf (Bool.not_eq_true _ ▸ nf) hn
      have hw := toNatBits_lt64 x
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at c
      change _ < 0xbff0000000000000 at c
      have w' : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 := by omega
      exact hi (by rw [← ExecFloat.Binary.ofNatBits_toNatBits x, w']; rfl)
    rw [ite_eq_right c]
    by_cases f : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0xbff0000000000000#64
    · have w : ExecFloat.Binary.toNatBits x = 0xbff0000000000000 := by
        have := congrArg BitVec.toNat f
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)] at this
      have ex : x = ExecFloat.Binary.ofNatBits 0xbff0000000000000 := by
        rw [← w, ExecFloat.Binary.ofNatBits_toNatBits]
      obtain ⟨f1, v1⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
      push_cast at v1
      exact absurd (show Fin64 x ∧ -1 ≤ val x by rw [ex]; exact ⟨f1, v1.ge⟩) hx
    rw [ite_eq_right f]
    exact nanw
  · have h1 : (-1 : ℝ) < val x := by rw [h0]; norm_num
    have tn : AxLt x wLpTiny := by
      unfold AxLt
      rw [ax_toNat, word_zero hx h0]
      decide
    rw [e, ite_eq_left tn]
    exact (tinyPn_spec hA hB m hm pool hx (tiny_le hx tn)).2 h0

end Mathri.Log1p.AnyMode.NoFma
