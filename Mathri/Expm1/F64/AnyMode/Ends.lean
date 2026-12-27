/-
The two endings, in any rounding mode `m`, of a double-double `s + l` in the scale `two = 2^k` of
the results of `expm1`, `exp2m1` and `exp10m1`:

* `fixDD m s l · two` is faithful when `s + l` is within `(2^-54 - 2^-60)` of the result,
  relatively (`fix_scaled`);
* `zwF m s l w` moves `s + l` down and up by the width `w` and returns `lb · two` when both round to
  the same `lb`, else NaN: the result rounded in `m` (`zw_spec`, `zw_scaled`). The width is given by
  the program, per input, and need only cover the error of `s + l` and the two roundings of the
  test.
-/
module

public import Mathri.Promise.AltDir64
public import Mathri.F64.ModeDD
public import Mathri.F64.ModeOut
public import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR

set_option exponentiation.threshold 2000

/-! ## Powers of two from the exponent word -/

/-- The word of `1`. -/
def wOneM : BitVec 64 := 0x3ff0000000000000#64

/-- `2^k` as a binary64, from `K = k·2^52`. -/
def powW (K : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (wOneM + K).toNat

theorem powW_spec {K : BitVec 64} {k : ℤ} (hK : K = BitVec.ofInt 64 (k * 2 ^ 52))
    (h1 : -1022 ≤ k) (h2 : k ≤ 1023) : Fin64 (powW K) ∧ val (powW K) = 2 ^ k := by
  obtain ⟨f1, v1⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have hb : ExecFloat.Binary.toNatBits (d64 0x3ff0000000000000) = 0x3ff0000000000000 := by
    decide +kernel
  have hk : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) h1
  have hk' : (2 : ℝ) ^ k < 2 ^ (1024 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
  have h := scale_word f1 k (by
    rw [v1]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans_eq (zpow_zero (2 : ℝ)))
    (by rw [v1, one_mul]; exact hk) (by rw [v1, one_mul]; exact hk')
  rw [hb, v1, one_mul, ← hK] at h
  exact h

/-- A product with `2^k` that stays normal is exact. -/
theorem mul_powW (m : Mode) {y two : Binary64} {k : ℤ} (fy : Fin64 y) (ft : Fin64 two)
    (vt : val two = 2 ^ k) (hk : -100 ≤ k) (hy1 : 1 / 2 ^ 100 ≤ |val y|)
    (hb : |val y * 2 ^ k| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.mul y two m) ∧
      val (ExecFloat.Binary.mul y two m) = val y * 2 ^ k := by
  have h100 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 100 := by
    rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h200 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y * 2 ^ k| := by
    rw [abs_mul, abs_of_pos (two_zpow_pos k)]
    have h1 : (2 : ℝ) ^ (-100 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk
    have h2 := mul_le_mul hy1 h1 (two_zpow_pos _).le (abs_nonneg _)
    refine le_trans ?_ h2
    rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hr := roundAtM_mul_two_zpow m k (v := val y) (h100.trans hy1) h200
  rw [roundAtM_of_onGrid m (onGrid_val fy)] at hr
  obtain ⟨f, v⟩ := mulM_spec m fy ft (by rw [vt]; exact hb)
  exact ⟨f, by rw [v, vt, hr]⟩

/-! ## The faithful ending -/

/-- **The correction, scaled**: faithful for `v = V·2^k`. -/
theorem fix_scaled {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {s l two : Binary64}
    {V v : ℝ} {k : ℤ} (fs : Fin64 s) (fl : Fin64 l) (ft : Fin64 two) (vt : val two = 2 ^ k)
    (hk : -100 ≤ k) (hk2 : k ≤ 1021) (hs1 : 1 / 2 ^ 20 ≤ |val s|) (hs2 : |val s| ≤ 2 ^ 80)
    (hl : |val l| ≤ |val s| / 4) (hV1 : 1 / 2 ^ 12 ≤ |V|) (hV2 : |V| ≤ 3 ∨ (k ≤ 0 ∧ |V| ≤ 2 ^ 80))
    (hV : |val s + val l - V| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |V|) (hv : v = V * 2 ^ k) :
    Fin64 (ExecFloat.Binary.mul (fixDD m s l) two m) ∧
      |val (ExecFloat.Binary.mul (fixDD m s l) two m) - v| ≤ ulp v := by
  have b1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 20 := by
    rw [show (1 : ℝ) / 2 ^ 20 = 2 ^ (-20 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have b2000 : (2 : ℝ) ^ 80 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 80 = 2 ^ (80 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have b12 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 12 :=
    b1000.trans (by norm_num)
  obtain ⟨fy, ey⟩ := fixDD_faithful hm fs fl (b1000.trans hs1) (hs2.trans b2000) hl
    (b12.trans hV1) hV
  set y := fixDD m s l
  have hu : ulp V ≤ |V| / 2 ^ 50 := by
    have hV0 : V ≠ 0 := by
      rintro rfl; norm_num at hV1
    obtain ⟨E, h1, h2⟩ := exists_binade hV0
    have hE : -13 ≤ E := by
      have : (2 : ℝ) ^ (-12 : ℤ) < 2 ^ (E + 1) := lt_of_le_of_lt (by simpa using hV1) h2
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      omega
    have := ulp_le_of_lt hV0 (E := E + 1) (by omega) h2
    refine this.trans ?_
    rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_right h1 (two_zpow_pos (-52)).le
    refine this.trans ?_
    rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
    have := abs_nonneg V
    linarith only [this]
  have hyV : |val y - V| ≤ |V| / 2 ^ 50 := ey.trans hu
  have hy1 : |V| / 2 ≤ |val y| := by
    have := abs_sub_abs_le_abs_sub V (val y)
    rw [abs_sub_comm] at this
    linarith only [this, hyV, abs_nonneg V]
  have hy2 : |val y| ≤ |V| * 2 := by
    have := abs_le_of_sub hyV
    linarith only [this, abs_nonneg V]
  have hb : |val y * 2 ^ k| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, abs_of_pos (two_zpow_pos k)]
    rcases hV2 with h3 | ⟨hk0, h80⟩
    · have h6 : |val y| ≤ 4 := by
        have := abs_le_of_sub hyV
        linarith only [this, h3, abs_nonneg V]
      have := mul_le_mul h6 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk2)
        (two_zpow_pos k).le (by norm_num)
      refine this.trans_eq ?_
      norm_num
    · have h6 : |val y| ≤ 2 ^ (81 : ℤ) := by
        have : (2 : ℝ) ^ (81 : ℤ) = 2 ^ 80 * 2 := by norm_num
        linarith only [hy2, h80, this]
      have := mul_le_mul h6 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk0)
        (two_zpow_pos k).le (two_zpow_pos _).le
      refine this.trans ?_
      rw [zpow_zero, mul_one]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, e⟩ := mul_powW m fy ft vt hk (le_trans (by
    have : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 12 / 2 := by norm_num
    linarith only [this, hV1]) hy1) hb
  have h22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 12 := b12.trans' (zpow_le_zpow_right₀
    (by norm_num) (by norm_num))
  have hVk : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V * 2 ^ k| := by
    rw [abs_mul, abs_of_pos (two_zpow_pos k)]
    have h1 : (2 : ℝ) ^ (-100 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk
    have h2 := mul_le_mul hV1 h1 (two_zpow_pos _).le (abs_nonneg _)
    refine le_trans ?_ h2
    rw [show (1 : ℝ) / 2 ^ 12 = 2 ^ (-12 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨f, ?_⟩
  rw [e, hv, ulp_mul_two_zpow k (h22.trans hV1) hVk, ← sub_mul, abs_mul,
    abs_of_pos (two_zpow_pos k)]
  exact mul_le_mul_of_nonneg_right ey (two_zpow_pos k).le

/-! ## The rounding test -/

/-- The test on `s + l` with the width `w`: `k lb` when `lb = s + (l - w)` and `s + (l + w)` have
the same word, else NaN. -/
def zwF (m : Mode) (s l w : Binary64) (k : Binary64 → Binary64) : Binary64 :=
  let lb := ExecFloat.Binary.add s (ExecFloat.Binary.sub l w m) m
  let ub := ExecFloat.Binary.add s (ExecFloat.Binary.add l w m) m
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)
    then k lb else altNaN64

/-- **The test**: NaN, or `k` of the rounding of `V`, for every `V` within `δ` of `s + l` when `w`
covers `δ` and the roundings. -/
theorem zw_spec (m : Mode) {s l w : Binary64} {V δ : ℝ} (k : Binary64 → Binary64) (fs : Fin64 s)
    (fl : Fin64 l) (fw : Fin64 w) (hs : |val s| ≤ 2 ^ 80) (hl : |val l| ≤ 2 ^ 80)
    (hw : |val w| ≤ 2 ^ 80) (hV : |val s + val l - V| ≤ δ)
    (hδ : δ + (|val l| + val w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val w) :
    zwF m s l w k = altNaN64 ∨
      ∃ y, zwF m s l w k = k y ∧ Fin64 y ∧ val y = Model.roundAt fmt V m := by
  have big : (2 : ℝ) ^ 83 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 83 = 2 ^ (83 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hw0 : 0 ≤ val w := by
    have h1 : 0 ≤ δ := (abs_nonneg _).trans hV
    have h2 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
    have h3 := abs_nonneg (val l)
    linarith only [hδ, h1, h2, h3]
  have hwa : |val w| = val w := abs_of_nonneg hw0
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by
    have : η ≤ 1 / 2 ^ 1001 := by
      unfold η
      rw [show (1 : ℝ) / 2 ^ 1001 = 2 ^ (-1001 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 * (1 / 2 ^ 1001) by ring]
    linarith only [this]
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hsub : |val l - val w| ≤ |val l| + val w := (abs_sub _ _).trans (by rw [hwa])
  have hadd : |val l + val w| ≤ |val l| + val w := (abs_add_le _ _).trans (by rw [hwa])
  have hlw : |val l| + val w ≤ 2 ^ 81 := by
    rw [hwa] at hw
    rw [show (2 : ℝ) ^ 81 = 2 ^ 80 + 2 ^ 80 by ring]
    exact add_le_add hl hw
  have err : ∀ {d z : ℝ}, |d - z| ≤ 2 * u * |z| + 2 * η → |z| ≤ |val l| + val w →
      |d - z| ≤ val w - δ := by
    intro d z h hz
    have : 2 * u * |z| ≤ (|val l| + val w) / 2 ^ 52 := by
      rw [h2u, show (1 : ℝ) / 2 ^ 52 * |z| = |z| / 2 ^ 52 by ring]
      exact div_le_div_of_nonneg_right hz (by positivity)
    refine h.trans ((add_le_add this hη).trans ?_)
    exact le_sub_iff_add_le'.2 ((add_assoc _ _ _).symm.trans_le hδ)
  obtain ⟨g1, e1⟩ := subM_err m fl fw (hsub.trans (hlw.trans (le_trans (by norm_num) big)))
  obtain ⟨g2, e2⟩ := addM_err m fl fw (hadd.trans (hlw.trans (le_trans (by norm_num) big)))
  have c1 := err e1 hsub
  have c2 := err e2 hadd
  set d1 := ExecFloat.Binary.sub l w m
  set d2 := ExecFloat.Binary.add l w m
  have hd : ∀ {d : Binary64} {z : ℝ}, |val d - z| ≤ val w - δ → |z| ≤ |val l| + val w →
      |val s + val d| ≤ 2 ^ 83 := by
    intro d z h hz
    have h1 := abs_le_of_sub h
    have h2 : 0 ≤ δ := (abs_nonneg _).trans hV
    rw [hwa] at hw
    refine (abs_add_le _ _).trans ?_
    have e : (2 : ℝ) ^ 83 = 8 * 2 ^ 80 := by ring
    have : (0 : ℝ) ≤ 2 ^ 80 := by positivity
    linarith only [h1, hz, hlw, h2, hs, e, hw, this,
      show (2 : ℝ) ^ 81 = 2 * 2 ^ 80 by ring]
  obtain ⟨fa, va⟩ := addM_spec m fs g1 ((hd c1 hsub).trans big)
  obtain ⟨fb, vb⟩ := addM_spec m fs g2 ((hd c2 hadd).trans big)
  set lb := ExecFloat.Binary.add s d1 m with hlbd
  set ub := ExecFloat.Binary.add s d2 m with hubd
  have hF : zwF m s l w k = if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub) then k lb else altNaN64 := rfl
  rw [hF]
  split_ifs with hc
  swap
  · exact Or.inl rfl
  refine Or.inr ⟨lb, rfl, fa, ?_⟩
  have hn : ExecFloat.Binary.toNatBits lb = ExecFloat.Binary.toNatBits ub := by
    have := congrArg BitVec.toNat hc
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 lb),
      Nat.mod_eq_of_lt (toNatBits_lt64 ub)] at this
  have heq : lb = ub := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits lb, hn, ExecFloat.Binary.ofNatBits_toNatBits]
  have hVlo : val s + val d1 ≤ V := by
    have h1 := (abs_le.1 c1).2
    have h2 := (abs_le.1 hV).2
    linarith only [h1, h2]
  have hVhi : V ≤ val s + val d2 := by
    have h1 := (abs_le.1 c2).1
    have h2 := (abs_le.1 hV).1
    linarith only [h1, h2]
  rw [va]
  exact (roundAtM_squeeze m hVlo hVhi (by rw [← va, ← vb, heq])).symm

/-- A finite binary64 that is `v` rounded in `m`, `v` away from zero, is its rounding. -/
theorem isRound_fin {m : Mode} {v : ℝ} {z : Binary64} (fz : Fin64 z)
    (vz : val z = Model.roundAt fmt v m) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |v|) : IsRound m v z := by
  have hmax : |val z| ≤ maxR :=
    Model.abs_toReal_le_posMaxFinite_of_isFinite _ fz
  have g : OnGrid ((2 : ℝ) ^ (-900 : ℤ)) := by
    simpa using onGrid_of_int 1 (-900) (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) < 2 ^ (-900 : ℤ) := two_zpow_pos _
  have hne : Model.roundAt fmt v m ≠ 0 := by
    intro h
    rcases le_abs.1 h1 with h2 | h2
    · have := Model.roundAt_mono fmt h2 m
      rw [roundAtM_of_onGrid m g, h] at this
      linarith only [this, h0]
    · have := Model.roundAt_mono fmt (show v ≤ -2 ^ (-900 : ℤ) by linarith only [h2]) m
      rw [roundAtM_of_onGrid m (onGrid_neg g), h] at this
      linarith only [this, h0]
  unfold IsRound
  rw [ite_eq_left (show |Model.roundAt fmt v m| ≤ maxR by rw [← vz]; exact hmax)]
  exact ⟨fz, vz, fun h => absurd h hne⟩

/-- **The test, scaled**: NaN, or `v = V·2^k` rounded in the mode. -/
theorem zw_scaled (m : Mode) {s l w two : Binary64} {V δ v : ℝ} {k : ℤ} (fs : Fin64 s)
    (fl : Fin64 l) (fw : Fin64 w) (ft : Fin64 two) (vt : val two = 2 ^ k)
    (hk : -100 ≤ k) (hk2 : k ≤ 1021)
    (hs : |val s| ≤ 2 ^ 80) (hl : |val l| ≤ 2 ^ 80) (hw : |val w| ≤ 2 ^ 80)
    (hV : |val s + val l - V| ≤ δ) (hδ : δ + (|val l| + val w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val w)
    (hV1 : 1 / 2 ^ 12 ≤ |V|) (hV2 : |V| ≤ 3 ∨ (k ≤ 0 ∧ |V| ≤ 2 ^ 80)) (hv : v = V * 2 ^ k) :
    zwF m s l w (fun y => ExecFloat.Binary.mul y two m) = altNaN64 ∨
      IsRound m v (zwF m s l w (fun y => ExecFloat.Binary.mul y two m)) := by
  rcases zw_spec m (fun y => ExecFloat.Binary.mul y two m) fs fl fw hs hl hw hV hδ with
    h | ⟨y, e, fy, vy⟩
  · exact Or.inl h
  right
  rw [e]
  have b12 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 12 := by
    rw [show (1 : ℝ) / 2 ^ 12 = 2 ^ (-12 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g12 : OnGrid ((1 : ℝ) / 2 ^ 12) := by
    have := onGrid_of_int 1 (-12) (by norm_num) (by norm_num)
    rwa [show ((1 : ℤ) : ℝ) * 2 ^ (-12 : ℤ) = 1 / 2 ^ 12 by norm_num] at this
  have hy1 : 1 / 2 ^ 12 ≤ |val y| := by
    rw [vy]
    rcases le_abs.1 hV1 with h | h
    · have := Model.roundAt_mono fmt h m
      rw [roundAtM_of_onGrid m g12] at this
      exact le_abs.2 (Or.inl this)
    · have := Model.roundAt_mono fmt (show V ≤ -(1 / 2 ^ 12) by linarith only [h]) m
      rw [roundAtM_of_onGrid m (onGrid_neg g12)] at this
      exact le_abs.2 (Or.inr (by linarith only [this]))
  have hbound : ∀ e : ℤ, OnGrid ((2 : ℝ) ^ e) → |V| ≤ 2 ^ e → |val y| ≤ 2 ^ e := by
    intro e g h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    obtain ⟨a, b⟩ := roundAtM_between m (onGrid_neg g) g h1 h2
    rw [vy]; exact abs_le.2 ⟨a, b⟩
  have hg : ∀ e : ℤ, -1074 ≤ e → OnGrid ((2 : ℝ) ^ e) := fun e he => by
    simpa using onGrid_of_int 1 e (by norm_num) he
  have hb : |val y * 2 ^ k| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, abs_of_pos (two_zpow_pos k)]
    rcases hV2 with h3 | ⟨hk0, h80⟩
    · have h6 : |val y| ≤ 2 ^ (2 : ℤ) := hbound 2 (hg 2 (by norm_num)) (h3.trans (by norm_num))
      have := mul_le_mul h6 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk2)
        (two_zpow_pos k).le (two_zpow_pos _).le
      refine this.trans ?_
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · have h6 : |val y| ≤ 2 ^ (80 : ℤ) := hbound 80 (hg 80 (by norm_num)) (by simpa using h80)
      have := mul_le_mul h6 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk0)
        (two_zpow_pos k).le (two_zpow_pos _).le
      refine this.trans ?_
      rw [zpow_zero, mul_one]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, e'⟩ := mul_powW m fy ft vt hk
    (le_trans (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 12) hy1) hb
  have hVk : (2 : ℝ) ^ (-900 : ℤ) ≤ |V * 2 ^ k| ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |V * 2 ^ k| := by
    have h : (2 : ℝ) ^ (-900 : ℤ) ≤ |V * 2 ^ k| := by
      rw [abs_mul, abs_of_pos (two_zpow_pos k)]
      have h1 : (2 : ℝ) ^ (-100 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk
      have h2 := mul_le_mul hV1 h1 (two_zpow_pos _).le (abs_nonneg _)
      refine le_trans ?_ h2
      rw [show (1 : ℝ) / 2 ^ 12 = 2 ^ (-12 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact ⟨h, le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h⟩
  have hr := roundAtM_mul_two_zpow m k (v := V) (b12.trans hV1) hVk.2
  refine isRound_fin f ?_ (by rw [hv]; exact hVk.1)
  rw [e', vy, hv, hr]

/-! ## The programs -/

/-- `zwF` in IR on `[w, l, s, …]`, `k` on `[ub, lb, …]`. -/
def zwIR {Γ : List Ty} (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: lb and ub are s + l moved down and up by w, more than its error. If \
      they differ, return NaN (undecided).") <|
    .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) k (.ofBits64 (.word 0x7ff8000000000000#64))))

end Mathri.Expm1
