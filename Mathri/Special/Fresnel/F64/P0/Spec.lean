/-
**The binary64 `fresnel_s` and `fresnel_c`** (`frFn_spec`): within an ulp for every finite `x`.
-/
module

public import Mathri.Special.Fresnel.Spec64
public import Mathri.Special.Fresnel.F64.Fn
import Mathri.Special.Fresnel.F64.Small
import Mathri.Special.Fresnel.F64.Tiny
import Mathri.Special.Fresnel.F64.AsyPoly
import Mathri.Special.Fresnel.F64.Far
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Scale
import Mathri.F64.Near
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.Fresnel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Tiny and huge arguments -/

/-- `|S(x)| ≤ 8/5·x³` and `|C(x) - x| ≤ 8/5·x³`. -/
private theorem first {x : ℝ} (h0 : 0 ≤ x) : |fresnelS x| ≤ 8 / 5 * x ^ 3 ∧ |x - fresnelC x| ≤ 8 / 5 * x ^ 3 := by
  obtain ⟨p0, p1, p2⟩ := pH_near
  have hS := (fr_near true 1 h0 p0 p2).1
  have hC := (fr_near false 1 h0 p0 p2).1
  have eS : pi' true 1 ((pH : ℝ) * x ^ 2) = 0 := by unfold pi'; simp [sg]
  have eC : pi' false 1 ((pH : ℝ) * x ^ 2) = 1 := by unfold pi'; simp [sg]
  rw [eS, mul_zero, sub_zero] at hS
  rw [eC, mul_one, abs_sub_comm] at hC
  have key : (((pH : ℝ) * x ^ 2) ^ 1 / (Nat.factorial 1 : ℕ) + 1 / 2 ^ 200 * x ^ 2) * x ≤ 8 / 5 * x ^ 3 := by
    have a := mul_le_mul_of_nonneg_right p1 (pow_nonneg h0 3)
    have b := pow_nonneg h0 3
    rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, show ((pH : ℝ) * x ^ 2 + 1 / 2 ^ 200 * x ^ 2) * x = pH * x ^ 3 + 1 / 2 ^ 200 * x ^ 3 by ring]
    norm_num at a ⊢; linarith only [a, b]
  exact ⟨hS.trans key, hC.trans key⟩

private theorem evw_bd {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : ∀ ws : List ℕ, (∀ w ∈ ws, |val (SL.word w)| ≤ 2 ^ 70) → |evw ws t| ≤ 2 ^ 71
  | [], _ => by unfold evw; rw [abs_zero]; positivity
  | w :: ws, h => by
    have ih := evw_bd h0 h1 ws fun v hv => h v (List.mem_cons_of_mem _ hv)
    have a := h w List.mem_cons_self
    unfold evw
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]
    have b := mul_le_mul h1 ih (abs_nonneg _) (by norm_num)
    norm_num at a b ⊢; linarith only [a, b]

private theorem word_bd {w : ℕ} (h : isFinW w = true ∧ |dq w| ≤ 2 ^ 70) : |val (SL.word w)| ≤ 2 ^ 70 := by
  rw [show val (SL.word w) = _ from (of_decodes (decodes_dq h.1)).2]
  have := (Rat.cast_le (K := ℝ)).2 h.2
  push_cast at this; exact this

private theorem words_ok : (∀ w ∈ fFW, isFinW w = true ∧ |dq w| ≤ 2 ^ 70) ∧ (∀ w ∈ fGW, isFinW w = true ∧ |dq w| ≤ 2 ^ 70) := by decide +kernel

/-- `S` and `C` next to `1/2` from `2^53` on. -/
private theorem huge (c : Bool) {x : ℝ} (h : 2 ^ 53 ≤ x) : |1 / 2 - fresnel c x| ≤ ulp (fresnel c x) := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h
  obtain ⟨n1, n2⟩ := aux_near (x := x) (le_trans (by norm_num) h)
  have v0 : 0 < 1 / x := one_div_pos.2 x0
  have v1 : 1 / x ≤ 1 / 2 ^ 53 := one_div_le_one_div_of_le (by positivity) h
  have t0 : 0 ≤ (1 / x) ^ 4 := by positivity
  have t1 : (1 / x) ^ 4 ≤ (1 / 2 ^ 53) ^ 4 := pow_le_pow_left₀ v0.le v1 4
  have tail : ∀ w ws, isFinW w = true → |dq w| ≤ 11 / 100 → (∀ v ∈ ws, isFinW v = true ∧ |dq v| ≤ 2 ^ 70) → |evw (w :: ws) ((1 / x) ^ 4)| ≤ 111 / 1000 := by
    intro w ws f1 f2 f3
    have b := evw_bd t0 (t1.trans (by norm_num)) ws fun v hv => word_bd (f3 v hv)
    have a : |val (SL.word w)| ≤ 11 / 100 := by
      rw [show val (SL.word w) = _ from (of_decodes (decodes_dq f1)).2]
      have := (Rat.cast_le (K := ℝ)).2 f2
      push_cast at this; exact this
    unfold evw
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg t0]
    exact (add_le_add a (mul_le_mul t1 b (abs_nonneg _) (by positivity))).trans (by norm_num)
  have tF : |evw fFW ((1 / x) ^ 4)| ≤ 111 / 1000 := tail _ _ (by decide +kernel) (by decide +kernel) (fun v hv => words_ok.1 v (List.mem_cons_of_mem _ hv))
  have tG : |evw fGW ((1 / x) ^ 4)| ≤ 111 / 1000 := tail _ _ (by decide +kernel) (by decide +kernel) (fun v hv => words_ok.2 v (List.mem_cons_of_mem _ hv))
  have hF : |PF x| ≤ 37 / 100 / 2 ^ 53 := by
    unfold PF
    rw [abs_mul, abs_of_pos v0]
    refine (mul_le_mul v1 ((abs_add_le _ _).trans (add_le_add le_rfl tF)) (abs_nonneg _) (by positivity)).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num
  have hG : |PG x| ≤ 1 / 2 ^ 100 := by
    unfold PG
    rw [abs_mul, abs_of_pos (pow_pos v0 3)]
    exact (mul_le_mul (pow_le_pow_left₀ v0.le v1 3) tG (abs_nonneg _) (by positivity)).trans (by norm_num)
  have pr : ∀ {A E t : ℝ}, |A| ≤ E → |t| ≤ 1 → |A * t| ≤ E := fun {A E t} h1 h2 => by
    rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans (by rw [mul_one])
  have s1 := Real.abs_sin_le_one (Real.pi / 2 * x ^ 2)
  have c1 := Real.abs_cos_le_one (Real.pi / 2 * x ^ 2)
  have E : |1 / 2 - fresnel c x| ≤ 9 / 10 / 2 ^ 54 := by
    cases c
    · have a := pr hF c1
      have b := pr hG s1
      unfold US at n1
      show |1 / 2 - fresnelS x| ≤ _
      generalize PF x * _ = X at *
      generalize PG x * _ = Y at *
      rw [abs_le] at *
      norm_num at n1 a b ⊢
      constructor <;> linarith only [n1.1, n1.2, a.1, a.2, b.1, b.2]
    · have a := pr hF s1
      have b := pr hG c1
      unfold UC at n2
      show |1 / 2 - fresnelC x| ≤ _
      generalize PF x * _ = X at *
      generalize PG x * _ = Y at *
      rw [abs_le] at *
      norm_num at n2 a b ⊢
      constructor <;> linarith only [n2.1, n2.2, a.1, a.2, b.1, b.2]
  have V : (2 : ℝ) ^ (-2 : ℤ) ≤ |fresnel c x| := by
    refine le_trans ?_ (le_abs_self _)
    have := (abs_le.1 E).2
    norm_num at this ⊢; linarith only [this]
  have u := ulp_ge_pow V
  norm_num at u E ⊢; linarith only [u, E]

/-! ## The function of `|x|` -/

private theorem vLS : wordAbs wLS.toNat = 1 / 2 ^ 40 := by unfold wordAbs; rw [show wLS.toNat = 983 * 2 ^ 52 from rfl]; norm_num
private theorem vLC : wordAbs wLC.toNat = 1 / 2 ^ 30 := by unfold wordAbs; rw [show wLC.toNat = 993 * 2 ^ 52 from rfl]; norm_num
private theorem vH : wordAbs wH.toNat = 1 / 2 := by unfold wordAbs; rw [show wH.toNat = 1022 * 2 ^ 52 from rfl]; norm_num
private theorem vX0 : wordAbs wX0.toNat = 47 / 8 := by unfold wordAbs; rw [show wX0.toNat = 1025 * 2 ^ 52 + 0x7800000000000 from rfl]; norm_num
private theorem v53 : wordAbs w53.toNat = 2 ^ 53 := by unfold wordAbs; rw [show w53.toNat = 1076 * 2 ^ 52 from rfl]; norm_num
private theorem vT0 : wordAbs wT0.toNat = 1 / 2 ^ 360 := by unfold wordAbs; rw [show wT0.toNat = 663 * 2 ^ 52 from rfl]; norm_num

private theorem word_le {a c : ℕ} (ha : 2 ^ 52 ≤ a) (h : a ≤ c) : wordAbs a ≤ wordAbs c := by
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · exact (wordAbs_lt ha h).le

/-- The sum of the row's parts. -/
private theorem row_round {q : Binary64 × Binary64} {V : ℝ} (h : Fin64 q.1 ∧ Fin64 q.2 ∧ |val q.1 + val q.2 - V| ≤ 1 / 2 ^ 54 * |V|) (hV : |V| ≤ 8) :
    Fin64 (q.1 + q.2) ∧ |val (q.1 + q.2) - V| ≤ ulp V := by
  obtain ⟨f1, f2, e⟩ := h
  have k := abs_add_le (val q.1 + val q.2 - V) V
  rw [sub_add_cancel] at k
  obtain ⟨f, v⟩ := add_ok f1 f2 (by norm_num at e ⊢; linarith only [k, e, hV])
  have u := ulp_ge V
  have e' : |val q.1 + val q.2 - V| ≤ ulp V / 2 := by norm_num at u e ⊢; linarith only [u, e]
  exact ⟨f, by rw [v]; exact faithful e'⟩

private theorem abs_fresnel_le (c : Bool) {x : ℝ} (h : 0 ≤ x) : |fresnel c x| ≤ x := by
  have k : ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ 1) → |∫ t in (0 : ℝ)..x, f t| ≤ x := fun f hf => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 1) (f := f) fun t _ => hf t
    rw [Real.norm_eq_abs, one_mul, sub_zero, abs_of_nonneg h] at this
    exact this
  cases c
  · exact k _ fun t => Real.abs_sin_le_one _
  · exact k _ fun t => Real.abs_cos_le_one _

/-- Below the thresholds. -/
private def wLo (c : Bool) : BitVec 64 := if c then wLC else wT0

/-- **Every other finite word.** -/
private theorem absF_spec (b c : Bool) {T : List (BitVec 64)}
    (hT : ∀ i < 277, ∃ D C, TayRow.Tay (fresnel c) D.c C ∧ decide (C.u + C.v ≤ C.b) = true ∧ decide (C.v - C.u ≤ C.b) = true ∧ rowChk T i D C = true)
    {x : Binary64} (fx : Fin64 x) (h0 : (wLo c).toNat ≤ (absW x).toNat) :
    Fin64 (absF b c T (absW x)) ∧ |val (absF b c T (absW x)) - fresnel c (wordAbs (absW x).toNat)| ≤ ulp (fresnel c (wordAbs (absW x).toNat)) := by
  have l52 : 2 ^ 52 ≤ (wLo c).toNat := by unfold wLo; cases c <;> decide
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [← sp64_absW]; exact l52.trans h0
  obtain ⟨fa, wa, va, -⟩ := sp64_abs fx hn
  rw [← sp64_absW] at wa va hn
  have hI : (absW x).toNat < wIn.toNat := by rw [sp64_absW]; exact sp64_fin_lt fx
  generalize absW x = ax at *
  have n53 : w53.toNat = 1076 * 2 ^ 52 := rfl
  have nLS : wLS.toNat = 983 * 2 ^ 52 := rfl
  have nLC : wLC.toNat = 993 * 2 ^ 52 := rfl
  have nO : wO.toNat = 1023 * 2 ^ 52 := rfl
  have nIn : wIn.toNat = 2047 * 2 ^ 52 := rfl
  have hr : (ax - if c then wLC else wLS).toNat < (w53 - if c then wLC else wLS).toNat ↔ (if c then wLC else wLS).toNat ≤ ax.toNat ∧ ax.toNat < w53.toNat := by
    have := ax.isLt
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.toNat_sub, n53, nLS, nLC] <;> omega
  unfold absF
  simp only [hr]
  have fb : (bits64 (d64 ax.toNat : Binary64)).toNat = ax.toNat := by rw [sp64_bits, wa]
  by_cases h1 : (if c then wLC else wLS).toNat ≤ ax.toNat ∧ ax.toNat < w53.toNat
  swap
  · -- the rest
    rw [ite_eq_right h1]
    have big : ¬ ax.toNat < w53.toNat → Fin64 (bigF ax) ∧ |val (bigF ax) - fresnel c (wordAbs ax.toNat)| ≤ ulp (fresnel c (wordAbs ax.toNat)) := fun h => by
      unfold bigF
      rw [ite_eq_right (by omega), half_word.2]
      exact ⟨half_word.1, huge c (by rw [← v53]; exact word_le (by decide) (not_lt.1 h))⟩
    unfold coldF
    cases c
    · have h0' : wT0.toNat ≤ ax.toNat := h0
      simp only [Bool.false_eq_true, ite_false] at h1 ⊢
      by_cases k1 : ax.toNat < wO.toNat
      · rw [ite_eq_left k1, ite_eq_right (by omega)]
        exact tiny_spec b h0' (by omega)
      · rw [ite_eq_right k1]; exact big (by omega)
    · have h0' : wLC.toNat ≤ ax.toNat := h0
      simp only [ite_true] at h1 ⊢
      rw [ite_eq_right (by omega)]
      exact big (by omega)
  rw [ite_eq_left h1]
  by_cases h2 : ax.toNat < wH.toNat
  · -- the small arguments
    rw [ite_eq_left h2]
    have m2 : val (d64 ax.toNat) ≤ 1 / 2 := by rw [va, ← vH]; exact word_le hn h2.le
    rw [← va]
    cases c
    · refine smS_spec b fa ?_ m2
      rw [va, ← vLS]; exact word_le (by decide) h1.1
    · refine smC_spec b fa (le_trans (by norm_num : (1 : ℝ) / 2 ^ 31 ≤ 1 / 2 ^ 30) ?_) m2
      rw [va, ← vLC]; exact word_le (by decide) h1.1
  rw [ite_eq_right h2]
  by_cases h3 : ax.toNat < wX0.toNat
  · -- the table
    rw [ite_eq_left h3]
    have m1 : 1 / 2 ≤ val (d64 ax.toNat) := by rw [va, ← vH]; exact word_le (by decide) (not_lt.1 h2)
    have m2 : val (d64 ax.toNat) ≤ 47 / 8 := by rw [va, ← vX0]; exact word_le hn h3.le
    rw [← va]
    exact row_round (cell_spec b hT fa m1 m2) ((abs_fresnel_le c (by linarith only [m1])).trans (by linarith only [m2]))
  · -- the asymptotic range
    rw [ite_eq_right h3]
    have m1 : 47 / 8 ≤ val (d64 ax.toNat) := by rw [va, ← vX0]; exact word_le (by decide) (not_lt.1 h3)
    rw [← va]
    exact farF_spec b c fa m1 (by rw [fb]; exact h1.2)

/-! ## Every input -/

/-- `|x|` with the sign of `x`. -/
private theorem sgn_abs (x : Binary64) : a64Sgn (d64 (absW x).toNat) x = x := by
  have h : bits64 (d64 (absW x).toNat) = absW x := by
    apply BitVec.eq_of_toNat_eq
    rw [sp64_bits]; exact toNatBits_ofNatBits_lt _ (absW x).isLt
  unfold a64Sgn
  rw [h]
  have e : absW x ^^^ (bits64 x &&& wSgn64) = bits64 x := by
    unfold absW wSgn64
    generalize bits64 x = w
    ext i hi
    have h2 : ((0x7fffffffffffffff#64).getLsbD i ^^ (0x8000000000000000#64).getLsbD i) = true :=
      (by decide : ∀ j : Fin 64, ((0x7fffffffffffffff#64).getLsbD j ^^ (0x8000000000000000#64).getLsbD j) = true) ⟨i, hi⟩
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and]
    revert h2
    cases w.getLsbD i <;> cases (0x7fffffffffffffff#64).getLsbD i <;> cases (0x8000000000000000#64).getLsbD i <;> decide
  rw [e, sp64_bits, ExecFloat.Binary.ofNatBits_toNatBits]

/-- The least arguments: `0` for `S`, `x` for `C`. -/
private theorem low (b c : Bool) (T : List (BitVec 64)) {ax : BitVec 64} (h : ax.toNat < (wLo c).toNat) :
    absF b c T ax = if c then d64 ax.toNat else d64 0 := by
  have n53 : w53.toNat = 1076 * 2 ^ 52 := rfl
  have nLS : wLS.toNat = 983 * 2 ^ 52 := rfl
  have nLC : wLC.toNat = 993 * 2 ^ 52 := rfl
  have nT0 : wT0.toNat = 663 * 2 ^ 52 := rfl
  have nO : wO.toNat = 1023 * 2 ^ 52 := rfl
  unfold wLo at h
  unfold absF coldF
  cases c
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    rw [ite_eq_right (by rw [BitVec.toNat_sub, BitVec.toNat_sub]; omega), ite_eq_left (by omega), ite_eq_left h]
  · simp only [ite_true] at h ⊢
    rw [ite_eq_right (by rw [BitVec.toNat_sub, BitVec.toNat_sub]; omega), ite_eq_left (by omega)]

/-- From `∞` on. -/
private theorem high (b c : Bool) (T : List (BitVec 64)) {ax : BitVec 64} (h : wIn.toNat ≤ ax.toNat) (h' : ax.toNat < 2 ^ 63) :
    absF b c T ax = bigF ax := by
  have n53 : w53.toNat = 1076 * 2 ^ 52 := rfl
  have nLS : wLS.toNat = 983 * 2 ^ 52 := rfl
  have nLC : wLC.toNat = 993 * 2 ^ 52 := rfl
  have nIn : wIn.toNat = 2047 * 2 ^ 52 := rfl
  have nO : wO.toNat = 1023 * 2 ^ 52 := rfl
  unfold absF coldF
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by rw [BitVec.toNat_sub, BitVec.toNat_sub]; omega), ite_eq_right (by omega)]
  · simp only [ite_true]
    rw [ite_eq_right (by rw [BitVec.toNat_sub, BitVec.toNat_sub]; omega), ite_eq_right (by omega)]

private theorem fin_spec (b c : Bool) {T : List (BitVec 64)}
    (hT : ∀ i < 277, ∃ D C, TayRow.Tay (fresnel c) D.c C ∧ decide (C.u + C.v ≤ C.b) = true ∧ decide (C.v - C.u ≤ C.b) = true ∧ rowChk T i D C = true)
    {x : Binary64} (fx : Fin64 x) : Fin64 (frF b c T x) ∧ |val (frF b c T x) - fresnel c (val x)| ≤ 2 ^ (0 : ℤ) * ulp (fresnel c (val x)) := by
  unfold frF
  by_cases h : (wLo c).toNat ≤ (absW x).toNat
  · have r := absF_spec b c hT fx h
    have l52 : 2 ^ 52 ≤ (wLo c).toNat := by unfold wLo; cases c <;> decide
    rw [sp64_absW] at r h
    exact sp64_odd (fresnel_neg c) fx (l52.trans h) r.1 r.2
  · rw [low b c T (not_le.1 h), zpow_zero, one_mul]
    have ev : ∀ t : ℝ, abs (t - fresnel c t) = abs (abs t - fresnel c (abs t)) := fun t => by
      rcases abs_choice t with q | q
      · rw [q]
      · rw [q, fresnel_neg, show -t - -fresnel c t = -(t - fresnel c t) by ring, abs_neg]
    have eu : ulp (fresnel c |val x|) = ulp (fresnel c (val x)) := by
      rcases abs_choice (val x) with q | q
      · rw [q]
      · rw [q, fresnel_neg, ulp_neg]
    have lt : |val x| < wordAbs (wLo c).toNat :=
      (word_cmp fx (by unfold wLo; cases c <;> decide)).1 (by rw [← sp64_absW]; exact not_le.1 h)
    obtain ⟨g1, g2⟩ := first (abs_nonneg (val x))
    have a0 := abs_nonneg (val x)
    cases c
    · simp only [Bool.false_eq_true, ite_false]
      obtain ⟨z1, z2⟩ : Fin64 (d64 0) ∧ val (d64 0) = 0 := sp64_zero64
      have zz : Fin64 (a64Sgn (d64 0) x) ∧ val (a64Sgn (d64 0) x) = 0 := by
        rw [sp64_sgn]
        split_ifs
        · exact ⟨z1, z2⟩
        · exact ⟨neg_fin z1, by rw [val_neg z1]; rw [z2, neg_zero]⟩
      refine ⟨zz.1, ?_⟩
      rw [zz.2, zero_sub, abs_neg]
      have e : abs (fresnel false (val x)) = abs (fresnelS (abs (val x))) := by
        rcases abs_choice (val x) with q | q
        · rw [q]; rfl
        · rw [q]; show _ = |fresnel false (-val x)|; rw [fresnel_neg, abs_neg]
      rw [e]
      refine g1.trans (le_trans ?_ (ulp64_ge_min _))
      have l2 : |val x| ≤ 1 / 2 ^ 360 := by rw [← vT0]; exact lt.le
      have := pow_le_pow_left₀ a0 l2 3
      refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans ?_
      have e1 : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ 6 * (1 / 2 ^ 1080) := by
        rw [zpow_neg, show ((1074 : ℤ)) = ((1074 : ℕ) : ℤ) from rfl, zpow_natCast, show (1080 : ℕ) = 6 + 1074 from rfl, pow_add]
        generalize (2 : ℝ) ^ 1074 = y
        rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
      rw [e1, one_div_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · simp only [ite_true]
      rw [sgn_abs]
      refine ⟨fx, ?_⟩
      rw [ev, ← eu]
      have l2 : |val x| ≤ 1 / 2 ^ 30 := by rw [← vLC]; exact lt.le
      refine g2.trans (le_trans ?_ (ulp_ge _))
      show _ ≤ _ * abs (fresnelC (abs (val x)))
      have l3 : |val x| ^ 3 ≤ |val x| * (1 / 2 ^ 60) := by
        rw [pow_succ', show (1 : ℝ) / 2 ^ 60 = (1 / 2 ^ 30) ^ 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 l2 2) a0
      have l4 := abs_sub_abs_le_abs_sub (abs (val x)) (fresnelC (abs (val x)))
      rw [abs_abs] at l4
      norm_num at l3 g2 l4 ⊢; linarith only [l3, g2, l4, a0]

/-- What the checks of a table give. -/
def TabOK (c : Bool) (T : List (BitVec 64)) : Prop :=
  ∀ i < 277, ∃ D C, TayRow.Tay (fresnel c) D.c C ∧ decide (C.u + C.v ≤ C.b) = true ∧ decide (C.v - C.u ≤ C.b) = true ∧ rowChk T i D C = true

theorem tabs_of {TS TC : List (BitVec 64)} (h : RowsOK TS TC) : TabOK false TS ∧ TabOK true TC := by
  have k : ∀ i < 277, ∃ D S C, (TayRow.Tay fresnelS D.c S ∧ decide (S.u + S.v ≤ S.b) = true ∧ decide (S.v - S.u ≤ S.b) = true ∧ rowChk TS i D S = true) ∧
      (TayRow.Tay fresnelC D.c C ∧ decide (C.u + C.v ≤ C.b) = true ∧ decide (C.v - C.u ≤ C.b) = true ∧ rowChk TC i D C = true) := by
    intro i hi
    obtain ⟨D, S, C, h1, h2, h3⟩ := h i hi
    obtain ⟨t1, t2⟩ := tayOK_spec h1
    simp only [tayOK, Bool.and_eq_true] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨es, -⟩, b1⟩, b2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h1
    obtain ⟨-, eu, ev, eb⟩ := of_decide_eq_true es
    exact ⟨D, S, C, ⟨t1, b1, b2, h2⟩, t2, by rw [eu, ev, eb]; exact b1, by rw [eu, ev, eb]; exact b2, h3⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨D, S, C, h1, -⟩ := k i hi; exact ⟨D, S, h1⟩
  · obtain ⟨D, S, C, -, h2⟩ := k i hi; exact ⟨D, C, h2⟩

/-- **The binary64 `fresnel_s` and `fresnel_c`.** -/
theorem frFn_spec (b c : Bool) {T : List (BitVec 64)} (hT : TabOK c T) (name : String) : FresnelSpec64 c (frFn b c T name).run 0 := by
  rw [show (frFn b c T name).run = frF b c T from funext (frFn_run b c T name)]
  refine ⟨fun x fx => fin_spec b c hT fx, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · have k := sp64_nan_word hx
    have k1 : wIn.toNat < (absW x).toNat := by rw [sp64_absW, show wIn.toNat = 0x7ff0000000000000 from rfl]; omega
    unfold frF
    rw [high b c T k1.le (by rw [sp64_absW]; exact Nat.mod_lt _ (by norm_num))]
    unfold bigF
    rw [ite_eq_left k1, sp64_sgn]
    split_ifs <;> decide
  · unfold frF
    rw [show absW inf64 = wIn by decide +kernel, high b c T le_rfl (by decide)]
    unfold bigF
    rw [ite_eq_right (lt_irrefl _)]; decide +kernel
  · unfold frF
    rw [show absW ninf64 = wIn by decide +kernel, high b c T le_rfl (by decide)]
    unfold bigF
    rw [ite_eq_right (lt_irrefl _)]; decide +kernel
  · have z : (absW x).toNat = 0 := by rw [sp64_absW]; exact sp64_zero fx h0
    have e := sgn_abs x
    unfold frF
    rw [low b c T (by rw [z]; unfold wLo; cases c <;> decide)]
    rw [z] at e ⊢
    cases c <;> exact e

end Mathri.Special.Fresnel.F64
