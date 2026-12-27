/-
The programs `crFn` and `pnFn` of `Mathri.Log1p.F64.AnyMode.NoFma.Fn` on every input: `cr` is NaN or
rounded in the mode from `lo` on (`crFn_spec`), `pN` faithful with the special values (`pnFn_spec`).
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.Tiny
public import Mathri.Log1p.F64.AnyMode.Tiny
import Mathri.F64.TinyStep
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Special
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log.LFN Mathri.NoFma
  Mathri.Log1p.AnyMode FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## Small results -/

/-- The rounding of a value of `[2^-1022, 1]` in magnitude is what the operations give. -/
theorem isRound_small (m : Mode) {z : Binary64} {v : ℝ} (fz : Fin64 z)
    (vz : val z = Model.roundAt fmt v m) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) (h2 : |v| ≤ 1) :
    IsRound m v z := by
  have g1 : OnGrid (1 : ℝ) := by
    have := onGrid_int 1 (by norm_num); rwa [Int.cast_one] at this
  have gs : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by
    simpa using onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
  have p := two_zpow_pos (-1022)
  have mono : ∀ {a b : ℝ}, a ≤ b → Model.roundAt fmt a m ≤ Model.roundAt fmt b m :=
    fun h => Model.roundAt_mono fmt h m
  have le1 : |Model.roundAt fmt v m| ≤ 1 := by
    have a := abs_le.1 h2
    refine abs_le.2 ⟨?_, ?_⟩
    · have := mono a.1; rwa [roundAtM_of_onGrid m (onGrid_neg g1)] at this
    · have := mono a.2; rwa [roundAtM_of_onGrid m g1] at this
  have ne : Model.roundAt fmt v m ≠ 0 := by
    rcases le_abs.1 h1 with h | h
    · have := mono h
      rw [roundAtM_of_onGrid m gs] at this
      exact (p.trans_le this).ne'
    · have := mono (show v ≤ -2 ^ (-1022 : ℤ) by linarith only [h])
      rw [roundAtM_of_onGrid m (onGrid_neg gs)] at this
      linarith only [this, p]
  have m1 : (1 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  unfold IsRound
  rw [ite_eq_left (le1.trans m1)]
  exact ⟨fz, vz, fun h => absurd h ne⟩

/-- `log(1 + x)/L` of a tiny `x`, in `[2^-1022, 1]` if `|x|` is large enough. -/
theorem tiny_value {x : ℝ} {L : ℝ} (hL1 : 69 / 100 ≤ L) (h1 : |x| ≤ 1 / 2 ^ 56) :
    |Real.log (1 + x) / L| ≤ 1 ∧ |x| * (99 / 100) / L ≤ |Real.log (1 + x) / L| := by
  have hL0 : 0 < L := by linarith only [hL1]
  have ax := abs_nonneg x
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -x) (by
    rw [abs_neg]; exact lt_of_le_of_lt h1 (by norm_num)) 1
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, pow_one,
    div_one, sub_neg_eq_add, abs_neg, Nat.reduceAdd, sq_abs] at h2
  have e : -x + Real.log (1 + x) = Real.log (1 + x) - x := by ring
  rw [e] at h2
  have h3 : x ^ 2 / (1 - |x|) ≤ |x| / 2 ^ 55 := by
    rw [div_le_iff₀ (by linarith only [h1]), ← sq_abs, sq]
    have m1 := mul_le_mul_of_nonneg_left h1 ax
    have m2 : |x| / 2 ^ 56 ≤ |x| / 2 ^ 55 * (1 - |x|) := by
      have := mul_le_mul_of_nonneg_left h1 ax
      linarith only [this, ax]
    linarith only [m1, m2]
  have h4 := h2.trans h3
  have a := abs_sub_abs_le_abs_sub x (Real.log (1 + x))
  rw [abs_sub_comm x] at a
  have b := abs_sub_abs_le_abs_sub (Real.log (1 + x)) x
  rw [abs_div, abs_of_pos hL0]
  constructor
  · rw [div_le_one hL0]; linarith only [b, h4, h1, ax, hL1]
  · exact div_le_div_of_nonneg_right (by linarith only [a, h4, ax]) hL0.le

/-- `|x|` against the word `w`. -/
theorem of_axLt {x : Binary64} (hx : Fin64 x) {w : BitVec 64} {e : ℤ} {T : ℕ} (hT : 1 ≤ T)
    (h : AxLt x w) (hw : w.toNat ≤ T * 2 ^ 52) (he : (T : ℤ) - 1023 = e) : |val x| ≤ 2 ^ e := by
  unfold AxLt at h
  rw [ax_toNat] at h
  rw [← he]
  exact (abs_lt_of_ax hx hT (lt_of_lt_of_le h hw)).le

theorem tiny_le {x : Binary64} (hx : Fin64 x) (h : AxLt x wLpTiny) : |val x| ≤ 1 / 2 ^ 56 := by
  have := of_axLt hx (e := -56) (T := 967) (by norm_num) h (by decide +kernel) (by norm_num)
  rwa [zpow_neg, ← one_div] at this

/-- A finite `x` of word at least `w`. -/
theorem of_not_axLt {x : Binary64} (hx : Fin64 x) {w : BitVec 64} {T : ℕ} (hT : 1 ≤ T) (hT' : T < 2048)
    (h : ¬ AxLt x w) (hw : T * 2 ^ 52 ≤ w.toNat) : 2 ^ ((T : ℤ) - 1023) ≤ |val x| := by
  unfold AxLt at h
  rw [ax_toNat, not_lt] at h
  exact le_abs_of_ax hx hT hT' (hw.trans h)

/-! ## The tiny arms -/

private theorem ite_evalM'' (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c a b).evalM m pool ρ = if c.evalM m pool ρ = true then a.evalM m pool ρ
      else b.evalM m pool ρ := by rw [Exp.evalM]

/-- The tiny arm of `cr` for `e`: one step off `2^200 x`, scaled back. -/
theorem tinyCr_e {A : LPN} (he : A.e = true) (m : Mode)
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h1 : |val x| ≤ 1 / 2 ^ 56) (h0 : 2 ^ (-1021 : ℤ) ≤ |val x|) (pool : Nat → Binary32) :
    IsRound m (Real.log (1 + val x)) ((tinyCrIR A).evalM m pool (.cons x .nil)) := by
  obtain ⟨fup, vup⟩ := wLpUp_spec
  obtain ⟨fmn, vmn⟩ := of_decodes (w := 0x0010000000000000) (q := 1 / 2 ^ 1022) (by decide +kernel)
  push_cast at vup vmn
  have e200 : (2 : ℝ) ^ (200 : ℤ) = 2 ^ 200 := zpow_natCast _ _
  have ax := abs_nonneg (val x)
  have ev : (tinyCrIR A).evalM m pool (.cons x .nil) = ExecFloat.Binary.mul
      (ExecFloat.Binary.sub (tinyXs m x) (ExecFloat.Binary.ofNatBits 0x0010000000000000) m)
      (d64 wLpDown) m := by
    simp only [tinyCrIR, he, ↓reduceIte, Exp.evalM, Env.get, tinyXs, d64]
  rw [ev]
  -- `xs`
  set X := val x * 2 ^ 200 with hX
  have aX : |X| = |val x| * 2 ^ 200 := by
    rw [hX, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
  have Xhi : |X| ≤ 2 ^ 144 := by
    rw [aX, show (2 : ℝ) ^ 144 = 1 / 2 ^ 56 * 2 ^ 200 by norm_num]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have Xlo : (2 : ℝ) ^ (-821 : ℤ) ≤ |X| := by
    rw [aX, show (-821 : ℤ) = -1021 + 200 by norm_num, zpow_add₀ (by norm_num), e200]
    exact mul_le_mul_of_nonneg_right h0 (by positivity)
  have big : ∀ {y : ℝ}, |y| ≤ 2 ^ 146 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => by
    refine h.trans ?_
    rw [show (2 : ℝ) ^ 146 = 2 ^ (146 : ℤ) from (zpow_natCast _ _).symm]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have gX : OnGrid X := by
    obtain ⟨n, e, h, hn, he⟩ := onGrid_val hx
    exact ⟨n, e + 200, by rw [hX, h, zpow_add₀ (by norm_num), e200]; ring, hn, by omega⟩
  have h200 : val x * val (d64 wLpUp) = X := by rw [vup]
  obtain ⟨fxs, vxs⟩ := mulM_exact m hx fup (by
    rw [h200]; exact big (Xhi.trans (by norm_num))) (by rw [h200]; exact gX)
  rw [h200] at vxs
  change Fin64 (tinyXs m x) at fxs
  change val (tinyXs m x) = X at vxs
  set xs := tinyXs m x
  -- `v`
  set y := Real.log (1 + val x) with hy
  set v := y * 2 ^ 200 with hv
  have hx0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos _).trans_le h0)
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -val x) (by
    rw [abs_neg]; exact lt_of_le_of_lt h1 (by norm_num)) 1
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, pow_one,
    div_one, sub_neg_eq_add, abs_neg, Nat.reduceAdd, sq_abs] at h2
  have e : -val x + Real.log (1 + val x) = y - val x := by rw [hy]; ring
  rw [e] at h2
  have h3 : val x ^ 2 / (1 - |val x|) ≤ |val x| / 2 ^ 55 := by
    rw [div_le_iff₀ (by linarith only [h1]), ← sq_abs, sq]
    have m1 := mul_le_mul_of_nonneg_left h1 ax
    have m2 : |val x| / 2 ^ 56 ≤ |val x| / 2 ^ 55 * (1 - |val x|) := by
      have := mul_le_mul_of_nonneg_left h1 ax
      linarith only [this, ax]
    linarith only [m1, m2]
  have h4 := h2.trans h3
  have ylt : y < val x := by
    have := Real.log_lt_sub_one_of_pos (x := 1 + val x) (by
      have := abs_le.1 h1
      linarith only [this.1, show (1 : ℝ) / 2 ^ 56 < 1 by norm_num]) (by
      intro h; exact hx0 (by linarith only [h]))
    rw [hy]; linarith only [this]
  have hclose : |v - val xs| ≤ |val xs| / 2 ^ 54 := by
    have e : v - X = (y - val x) * 2 ^ 200 := by rw [hv, hX]; ring
    rw [vxs, e, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity), aX]
    have := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
    have := mul_nonneg ax (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
    linarith only [this, ‹|y - val x| * 2 ^ 200 ≤ |val x| / 2 ^ 55 * 2 ^ 200›]
  have vneg : v - val xs < 0 := by
    have e : v - X = (y - val x) * 2 ^ 200 := by rw [hv, hX]; ring
    rw [vxs, e]; exact mul_neg_of_neg_of_pos (by linarith only [ylt]) (by positivity)
  set out := decide (val x < 0) with hout
  have hside : 0 < (v - val xs) * (if out then val xs else -val xs) := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · have : val xs < 0 := by rw [vxs]; exact mul_neg_of_neg_of_pos h (by positivity)
      simp only [hout, h, decide_true, ↓reduceIte]
      exact mul_pos_of_neg_of_neg vneg this
    · have : 0 < val xs := by rw [vxs]; exact mul_pos h (by positivity)
      simp only [hout, not_lt.2 h.le, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact mul_pos_of_neg_of_neg vneg (neg_neg_of_pos this)
  have hs := stepM_isRound hm (out := out) fxs
    (by rw [vxs]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) Xlo)
    (by rw [vxs]; refine Xhi.trans ?_
        rw [← zpow_natCast (2 : ℝ) 144]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    hside hclose
  -- the step is `xs - 2^-1022`
  obtain ⟨ft, vt⟩ : Fin64 (ExecFloat.Binary.ofNatBits (stepW out (BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits xs))).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (stepW out (BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits xs))).toNat : Binary64) = -(1 / 2 ^ 1022) := by
    have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xs)).toNat = ExecFloat.Binary.toNatBits xs := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 _)
    obtain ⟨s1, s2, -, -⟩ := val_word_sign xs fxs
    have X0 : val xs ≠ 0 := by rw [vxs]; exact mul_ne_zero hx0 (by positivity)
    have key : stepW out (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xs)) = 0x8010000000000000#64 := by
      have hsign : (val x < 0) ↔ ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xs) < 0x8000000000000000#64 := by
        rw [BitVec.lt_def, hw]
        constructor
        · intro h hlt
          have := s1 hlt
          have : val xs < 0 := by rw [vxs]; exact mul_neg_of_neg_of_pos h (by positivity)
          linarith only [this, ‹0 ≤ val xs›]
        · intro h
          have := s2 (not_lt.1 h)
          rcases lt_or_gt_of_ne hx0 with k | k
          · exact k
          · have : 0 < val xs := by rw [vxs]; exact mul_pos k (by positivity)
            linarith only [this, ‹val xs ≤ 0›]
      unfold stepW minNormalW
      by_cases h : val x < 0
      · have hn := hsign.1 h
        simp only [hout, h, decide_true, ↓reduceIte, and_sign_ge _ hn]
        decide
      · have hp : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xs) < 0x8000000000000000#64 := by
          by_contra c; exact h (hsign.2 c)
        have hn : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xs) ^^^ 0x8000000000000000#64) <
            0x8000000000000000#64 := by
          rw [xor_sign_lt_iff64]; exact not_not_intro hp
        simp only [hout, h, decide_false, Bool.false_eq_true, ↓reduceIte, and_sign_ge _ hn]
        decide
    rw [key]
    obtain ⟨f, w⟩ := of_decodes (w := 0x8010000000000000) (q := -(1 / 2 ^ 1022)) (by decide +kernel)
    push_cast at w
    exact ⟨f, w⟩
  have bnd : |X - 1 / 2 ^ 1022| ≤ 2 ^ 146 := by
    have a := abs_sub X (1 / 2 ^ 1022)
    have b : |(1 : ℝ) / 2 ^ 1022| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    have c : (2 : ℝ) ^ 146 = 2 ^ 144 * 4 := by norm_num
    have d : (1 : ℝ) ≤ 2 ^ 144 := one_le_pow₀ (by norm_num)
    linarith only [a, b, c, d, Xhi]
  have valeq : val (stepM m out xs) = Model.roundAt fmt (X - 1 / 2 ^ 1022) m ∧ Fin64 (stepM m out xs) := by
    have h := addM_spec m fxs ft (big (by rw [vxs, vt, ← sub_eq_add_neg]; exact bnd))
    rw [vxs, vt, ← sub_eq_add_neg] at h
    exact ⟨h.2, h.1⟩
  obtain ⟨fs, vs⟩ := subM_spec m fxs fmn (big (by rw [vxs, vmn]; exact bnd))
  rw [vxs, vmn] at vs
  -- rounding of `v`
  have hy1 : |y| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub y (val x)
    linarith only [this, h4, h1, ax]
  have hy2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |y| := by
    have a := abs_sub_abs_le_abs_sub (val x) y
    rw [abs_sub_comm (val x)] at a
    have b : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (-1022 : ℤ) * 2 := by
      rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    have := two_zpow_pos (-1022)
    linarith only [a, h4, h0, b, ax, this]
  have rv : val (stepM m out xs) = Model.roundAt fmt v m := by
    have hv900 : |Model.roundAt fmt v m| ≤ maxR := by
      have b : |v| ≤ 2 ^ (200 : ℤ) := by
        rw [hv, e200, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
        exact mul_le_of_le_one_left (by positivity) hy1
      have g : OnGrid ((2 : ℝ) ^ (200 : ℤ)) := by
        simpa using onGrid_of_int 1 200 (by norm_num) (by norm_num)
      have a := abs_le.1 b
      have m2 : (2 : ℝ) ^ (200 : ℤ) ≤ maxR := by
        rw [maxR, posMax_eq, e200]; norm_num
      refine (abs_le.2 ⟨?_, ?_⟩).trans m2
      · have := Model.roundAt_mono fmt a.1 m
        rwa [roundAtM_of_onGrid m (onGrid_neg g)] at this
      · have := Model.roundAt_mono fmt a.2 m
        rwa [roundAtM_of_onGrid m g] at this
    unfold IsRound at hs
    rw [ite_eq_left hv900] at hs
    exact hs.2.1
  have eq : val (ExecFloat.Binary.sub xs (ExecFloat.Binary.ofNatBits 0x0010000000000000) m) =
      Model.roundAt fmt v m := by rw [vs, ← rv, valeq.1]
  obtain ⟨fr, vr⟩ := down_round m fs eq hy2 hy1
  exact isRound_small m fr vr hy2 hy1

/-- The lower end of the test is finite. -/
theorem lb_fin (m : Mode) {E h l : Binary64} {v e B : ℝ} (H : NearDD E h l v e B)
    (hv : |v| ≤ 2 ^ 200) : Fin64 (lbDD m (ExecFloat.Binary.mul h E m) h l) := by
  have big : ∀ {y : ℝ}, |y| ≤ 2 ^ 210 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => by
    refine h.trans ?_
    rw [show (2 : ℝ) ^ 210 = 2 ^ (210 : ℤ) from (zpow_natCast _ _).symm]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have v0 := abs_nonneg v
  have hB : B ≤ 1 := by
    have := H.hBe; have := H.he1
    linarith only [H.hBe, H.he1, H.hB0]
  have bvb : |val h + val l - v| ≤ |v| := H.hv.trans (mul_le_of_le_one_left v0 hB)
  have bh : |val h| ≤ 3 * 2 ^ 200 := by
    have a := abs_sub_abs_le_abs_sub (val h + val l) v
    have b := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [abs_neg, sub_neg_eq_add] at b
    have := H.hl
    linarith only [a, b, bvb, this, hv, v0]
  have bl : |val l| ≤ 2 ^ 200 := by linarith only [H.hl, hv, v0]
  have bE : |val E| ≤ 1 := by
    rw [H.hE, abs_le]
    have e1 := H.he1
    have := H.hBe
    have := H.hB0
    exact ⟨by linarith only [‹B + 36 / 2 ^ 69 ≤ 998 / 1000 * e›, this], e1.trans (by norm_num)⟩
  have q : |val h * val E| ≤ 3 * 2 ^ 200 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) bE).trans bh
  have c : (2 : ℝ) ^ 210 = 2 ^ 200 * 1024 := by rw [show 210 = 200 + 10 from rfl, pow_add]; norm_num
  have p : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
  obtain ⟨fw, ew⟩ := mulM_err m H.fh H.fE (big (q.trans (by linarith only [c, p])))
  have hu : (2 : ℝ) * Mathri.F64.u ≤ 1 := by rw [Mathri.F64.u]; norm_num
  have hη : 2 * η ≤ 1 := by
    rw [η, show (2 : ℝ) * 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by
      rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have bw : |val (ExecFloat.Binary.mul h E m)| ≤ 7 * 2 ^ 200 := by
    have a := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul h E m)) (val h * val E)
    have b := mul_le_mul_of_nonneg_right hu (abs_nonneg (val h * val E))
    linarith only [a, b, ew, q, hη, p]
  set w := ExecFloat.Binary.mul h E m
  have q2 : |val l - val w| ≤ 8 * 2 ^ 200 := by
    have := abs_sub (val l) (val w); linarith only [this, bl, bw]
  obtain ⟨fa, ea⟩ := subM_err m H.fl fw (big (q2.trans (by linarith only [c, p])))
  have ba : |val (ExecFloat.Binary.sub l w m)| ≤ 17 * 2 ^ 200 := by
    have a := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.sub l w m)) (val l - val w)
    have b := mul_le_mul_of_nonneg_right hu (abs_nonneg (val l - val w))
    linarith only [a, b, ea, q2, hη, p]
  have q3 : |val h + val (ExecFloat.Binary.sub l w m)| ≤ 2 ^ 210 := by
    have := abs_add_le (val h) (val (ExecFloat.Binary.sub l w m))
    linarith only [this, bh, ba, c, p]
  exact (addM_err m H.fh fa (big q3)).1

/-- The tiny arm of `cr` for another base: the test, scaled back. -/
theorem tinyCr_b {A : LPN} {L : ℝ} (hA : LPNOK A L) (he : A.e = false) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (h1 : |val x| ≤ 1 / 2 ^ 56)
    (hv : 5 / 4 * 2 ^ (-1022 : ℤ) ≤ |Real.log (1 + val x) / L|) (pool : Nat → Binary32) :
    (tinyCrIR A).evalM m pool (.cons x .nil) = altNaN64 ∨
      IsRound m (Real.log (1 + val x) / L) ((tinyCrIR A).evalM m pool (.cons x .nil)) := by
  have H := tiny_near m hA hx h1 hv
  have ev : (tinyCrIR A).evalM m pool (.cons x .nil) =
      if zivEq m (ExecFloat.Binary.mul (tinyH A m x) (d64 wE63) m) (tinyH A m x) (tinyL A m x) then
        ExecFloat.Binary.mul (lbDD m (ExecFloat.Binary.mul (tinyH A m x) (d64 wE63) m) (tinyH A m x)
          (tinyL A m x)) (d64 wLpDown) m
      else altNaN64 := by
    simp only [tinyCrIR, he, Bool.false_eq_true, ↓reduceIte, tinyIR_evalM, Exp.evalM, Env.get,
      decide_eq_true_eq]
    unfold zivEq lbDD ubDD altNaN64 d64
    rfl
  rw [ev]
  split_ifs with hc
  swap
  · exact .inl rfl
  right
  have z := zivDDN_spec m H
  unfold zivDDN at z
  rw [ite_eq_left hc] at z
  obtain ⟨c0h', -, -, -, -, -, hL1, -⟩ := lp_consts hA.all.all
  have hy := tiny_value hL1 h1
  have hy2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.log (1 + val x) / L| := by
    have := two_zpow_pos (-1022)
    linarith only [hv, this]
  set v := Real.log (1 + val x) / L
  set lb := lbDD m (ExecFloat.Binary.mul (tinyH A m x) (d64 wE63) m) (tinyH A m x) (tinyL A m x)
  have key : Fin64 lb ∧ val lb = Model.roundAt fmt (v * 2 ^ 200) m := by
    have big : |Model.roundAt fmt (v * 2 ^ 200) m| ≤ maxR := by
      have e200 : (2 : ℝ) ^ (200 : ℤ) = 2 ^ 200 := zpow_natCast _ _
      have b : |v * 2 ^ 200| ≤ 2 ^ (200 : ℤ) := by
        rw [e200, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
        exact mul_le_of_le_one_left (by positivity) hy.1
      have g : OnGrid ((2 : ℝ) ^ (200 : ℤ)) := by
        simpa using onGrid_of_int 1 200 (by norm_num) (by norm_num)
      have a := abs_le.1 b
      have m2 : (2 : ℝ) ^ (200 : ℤ) ≤ maxR := by rw [maxR, posMax_eq, e200]; norm_num
      refine (abs_le.2 ⟨?_, ?_⟩).trans m2
      · have := Model.roundAt_mono fmt a.1 m
        rwa [roundAtM_of_onGrid m (onGrid_neg g)] at this
      · have := Model.roundAt_mono fmt a.2 m
        rwa [roundAtM_of_onGrid m g] at this
    rcases z with h | h
    · have f := lb_fin m H (by
        have e200 : (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) := (zpow_natCast _ _).symm
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
        exact mul_le_of_le_one_left (by positivity) hy.1)
      change Fin64 lb at f
      rw [h] at f
      exact absurd f (nan_not_fin (by decide +kernel))
    · unfold IsRound at h
      rw [ite_eq_left big] at h
      exact ⟨h.1, h.2.1⟩
  obtain ⟨fr, vr⟩ := down_round m key.1 key.2 hy2 hy.1
  exact isRound_small m fr vr hy2 hy.1

end Mathri.Log1p.AnyMode.NoFma
