/-
The programs of `Mathri.Sin.F64.AnyMode.Fn` keep their promises for `|x| < 2^29`: `anF` is faithful in the
directed modes (`anF_core`, `anSin_spec`), and `anCR` is NaN or the function rounded in the mode, from
`2^-27` (`anCR_core`, `anCR_sin`).

The bounds are relative: `|sin|` and `|cos|` at a binary64 `x`, `1 ≤ |x| < 2^30`, are at least
`2^-84·|x|` (`Mathri.Sin.sc_lower_rel`), while the reduction errs by `2^-160·|k|`.
-/
module

public import Mathri.Sin.F64.AnyMode.Fn
public import Mathri.Sin.F64.Table
public import Mathri.Sin.F64.CR.FastTable
public import Mathri.Sin.Promise
public import Mathri.Promise.Alt64
import Mathri.Sin.F64.CR.Quick
import Mathri.Sin.F64.RelLower
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **The row and the kernel in any mode**, for `s = sin(K·π/128 + r)` and the reduced argument
`rh + rl ≈ r`: `h + l` within `336·2^-69·|s|` of `s`. -/
theorem anKer_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (f : Bool) {i : BitVec 32} {K : ℤ}
    {rh rl : Binary64} {r s : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl)
    (hs : s = Real.sin (K * Real.pi / 128 + r)) (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hρ1 : |val rh + val rl| ≤ 1 / 81) (hred : |val rh + val rl - r| ≤ 8 / 2 ^ 69 * |s|)
    (hL : |val rl| ≤ 1 / 2 ^ 15 * |s|) (hs1 : 1 / 2 ^ 70 ≤ |s|) :
    Fin64 (anKer T.ws m f i rh rl).1 ∧ Fin64 (anKer T.ws m f i rh rl).2 ∧
      |val (anKer T.ws m f i rh rl).1 + val (anKer T.ws m f i rh rl).2 - s| ≤ 336 / 2 ^ 69 * |s| ∧
      |val (anKer T.ws m f i rh rl).2| ≤ 1 / 4000 * |s| := by
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hsb : |s| ≤ 1 := by rw [hs]; exact Real.abs_sin_le_one _
  obtain ⟨sh, sl, ch, cl, ⟨w0, w1, w2, w3⟩, ⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, hsh0, -⟩,
    ⟨hCH, hCL, hch0, -⟩, tS, tC⟩ := qk_row hok hcr hi
  unfold anKer
  dsimp only
  rw [w0, w1, w2, w3]
  have hl2 : |val rl| ≤ 1 / 2 := by linarith only [hL, hsb]
  obtain ⟨fr, vr⟩ := addM_err m frh frl (by linarith only [hρ1, big])
  obtain ⟨fv, fc, c1, c2, v1, v2⟩ := anPoly_spec m f fr frl hρ1 (hl2.trans (by norm_num)) (by
    have := weakenM vr
    linarith only [this, abs_nonneg (val rh + val rl)])
  obtain ⟨g1, g2, e1, e2⟩ := anSide_spec m f f0 f1 f2 f3 frh fv fc (Real.abs_sin_le_one _)
    (Real.abs_cos_le_one _) hSH hCH hSL hCL tS tC hch0 hsh0 hh hrh0 rfl hρ1 hl2 c1 c2 v1 v2
  subst hs
  exact ⟨g1, g2, an_rel e1 e2 rfl hr hρ1 hred hL hs1⟩

/-- **`h + l` in any mode**, against `s = sin(x + off·π/128)`, for an `s` that is not small beside `x`. -/
theorem anHL_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (off : BitVec 32)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 29)
    (hs1 : 1 / 2 ^ 70 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)|)
    (hs2 : |val x| ≤ 2 ^ 84 * |Real.sin (val x + off.toNat * Real.pi / 128)|) :
    Fin64 (anHL T.ws m x off).1 ∧ Fin64 (anHL T.ws m x off).2 ∧
      |val (anHL T.ws m x off).1 + val (anHL T.ws m x off).2 -
          Real.sin (val x + off.toNat * Real.pi / 128)| ≤
        336 / 2 ^ 69 * |Real.sin (val x + off.toNat * Real.pi / 128)| ∧
      |val (anHL T.ws m x off).2| ≤ 1 / 4000 * |Real.sin (val x + off.toNat * Real.pi / 128)| := by
  -- the integer
  obtain ⟨-, -, ⟨fMK, vMK⟩, -⟩ := crRed_consts
  push_cast at vMK
  obtain ⟨fC, vC⟩ := wSh36_val
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hp : |val x * (5734161139222659 / 140737488355328)| ≤ 2 ^ 35 - 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)]
    linarith only [hhi]
  obtain ⟨fs, vs⟩ := fmaM_val m hx fMK fC (by
    rw [vMK, vC]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 103079215104)]; linarith only [hp, big])
  rw [vMK, vC] at vs
  obtain ⟨K, hidx, fk, vk, hKp, hKb⟩ := near36_spec m fs hp vs
  obtain ⟨frh, frl, hr, hh, hrh0, hρ1, hL, hred⟩ := anRR_spec m hx hhi hlo fk vk hKb hKp
  -- `|K|` and the rest beside `s`
  have hKx : |(K : ℝ)| ≤ 82 * |val x| := by
    by_cases hK0 : K = 0
    · rw [hK0, Int.cast_zero, abs_zero]; positivity
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
    have h := abs_sub_abs_le_abs_sub (K : ℝ) (val x * (5734161139222659 / 140737488355328))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h
    linarith only [h, hKp, hK1]
  have hX : Real.sin (val x + off.toNat * Real.pi / 128) =
      Real.sin (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - K * Real.pi / 128)) := by
    congr 1; push_cast; ring
  have hge := qk_sin_ge (K + off.toNat) hr
  rw [← hX] at hge
  set s := Real.sin (val x + off.toNat * Real.pi / 128)
  have hs0 := abs_nonneg s
  have hL1 : |val (anRR m (near36K m (anS m x)) x).2| ≤ 1 / 2 ^ 15 * |s| := by
    unfold anS; linarith only [hL, hge, hKx, hs1, hs2, hs0]
  have hred1 : |val (anRR m (near36K m (anS m x)) x).1 + val (anRR m (near36K m (anS m x)) x).2 -
      (val x - K * Real.pi / 128)| ≤ 8 / 2 ^ 69 * |s| := by
    unfold anS; linarith only [hred, hge, hKx, hs1, hs2, hs0]
  -- the row
  have hi : (((near36B (anS m x) >>> 16).setWidth 32 + off).toNat : ℤ) % 256 =
      (K + off.toNat) % 256 := by
    change ((near36B (anS m x) >>> 16).toNat : ℤ) % 2 ^ 32 = _ at hidx
    rw [BitVec.toNat_add, BitVec.toNat_setWidth]
    omega
  exact anKer_near hok hcr m true hi frh frl hX hr hh hrh0 hρ1 hred1 hL1 hs1

/-- **Faithful**, in the directed modes. -/
theorem anFix_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (off : BitVec 32)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 29)
    (hs1 : 1 / 2 ^ 70 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)|)
    (hs2 : |val x| ≤ 2 ^ 84 * |Real.sin (val x + off.toNat * Real.pi / 128)|) :
    Fin64 (fixDD m (anHL T.ws m x off).1 (anHL T.ws m x off).2) ∧
      |val (fixDD m (anHL T.ws m x off).1 (anHL T.ws m x off).2) -
          Real.sin (val x + off.toNat * Real.pi / 128)| ≤
        ulp (Real.sin (val x + off.toNat * Real.pi / 128)) := by
  obtain ⟨fh, fl, e1, e2⟩ := anHL_near hok hcr m off hx hlo hhi hs1 hs2
  have hb := Real.abs_sin_le_one (val x + off.toNat * Real.pi / 128)
  set s := Real.sin (val x + off.toNat * Real.pi / 128)
  have hm1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 71 := by
    rw [show (1 : ℝ) / 2 ^ 71 = 2 ^ (-71 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1000 : (2 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have a := abs_sub_abs_le_abs_sub s (val (anHL T.ws m x off).1 + val (anHL T.ws m x off).2)
  rw [abs_sub_comm] at a
  have b := abs_add_le (val (anHL T.ws m x off).1) (val (anHL T.ws m x off).2)
  have c := abs_sub (val (anHL T.ws m x off).1 + val (anHL T.ws m x off).2) (val (anHL T.ws m x off).2)
  rw [add_sub_cancel_right] at c
  have d := abs_le_of_sub e1
  have hs0 := abs_nonneg s
  have t1 : (1 : ℝ) / 2 ^ 71 ≤ |s| := le_trans (by norm_num) hs1
  refine fixDD_faithful hm fh fl (hm1000.trans ?_) ?_ ?_ (hm1000.trans t1) ?_
  · linarith only [a, b, e1, e2, hs1, hs0]
  · linarith only [c, d, e2, hb, h1000]
  · linarith only [a, b, e1, e2, hs0]
  · exact e1.trans (mul_le_mul_of_nonneg_right (by norm_num) hs0)

private theorem wAnE_val : Fin64 (ExecFloat.Binary.ofNatBits wAnE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wAnE : Binary64) = 384 / 2 ^ 69 := by
  have := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-- **Rounded in the mode, or NaN**, in every mode. -/
theorem anZiv_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (off : BitVec 32)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 29)
    (hs1 : 1 / 2 ^ 70 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)|)
    (hs2 : |val x| ≤ 2 ^ 84 * |Real.sin (val x + off.toNat * Real.pi / 128)|) :
    zivDD m (ExecFloat.Binary.ofNatBits wAnE) (anHL T.ws m x off).1 (anHL T.ws m x off).2 =
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.sin (val x + off.toNat * Real.pi / 128))
        (zivDD m (ExecFloat.Binary.ofNatBits wAnE) (anHL T.ws m x off).1 (anHL T.ws m x off).2) := by
  obtain ⟨fh, fl, e1, e2⟩ := anHL_near hok hcr m off hx hlo hhi hs1 hs2
  obtain ⟨fE, vE⟩ := wAnE_val
  refine zivDD_spec m fh fl fE vE (by norm_num) (B := 336 / 2 ^ 69) (by norm_num) (by norm_num) e1 e2 ?_ ?_
  · refine le_trans ?_ hs1
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · refine (Real.abs_sin_le_one _).trans ?_
    exact one_le_zpow₀ (by norm_num) (by norm_num)

/-! ## The conditions on the word -/

/-- The word of `2^29`. -/
def wAnHi : BitVec 64 := 0x41c0000000000000#64
/-- The word of `2^-27`. -/
def wAnLo : BitVec 64 := 0x3e40000000000000#64

theorem anHi_cond {x : Binary64} (h : alt64Cond wAnHi x) : Fin64 x ∧ |val x| < 2 ^ 29 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAnHi.toNat = 1052 * 2 ^ 52 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have := abs_lt_of_word hf (T := 1052) (by norm_num) (by omega)
  rw [show ((1052 : ℕ) : ℤ) - 1023 = 29 by norm_num] at this
  exact ⟨hf, by exact_mod_cast this⟩

theorem anLo_cond {x : Binary64} (hx : Fin64 x) : (alt64Cond wAnLo x → |val x| < 1 / 2 ^ 27) ∧
    (¬ alt64Cond wAnLo x → 1 / 2 ^ 27 ≤ |val x|) := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wAnLo.toNat = 996 * 2 ^ 52 from rfl]
  have hw := toNatBits_lt64 x
  have e : (2 : ℝ) ^ (((996 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 27 := by norm_num
  constructor
  · intro h
    have := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
    rwa [e] at this
  · intro h
    have := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rwa [e] at this

/-! ## `sin` -/

private theorem sin_low {x : ℝ} (hg : OnGrid x) (hlo : 1 / 2 ^ 27 ≤ |x|) (hhi : |x| < 2 ^ 29) :
    1 / 2 ^ 70 ≤ |Real.sin x| ∧ |x| ≤ 2 ^ 84 * |Real.sin x| := by
  rcases lt_or_ge |x| 1 with h | h
  · have h1 := Real.sin_ge_sub_cube (abs_nonneg x)
    have h2 : |x| ^ 3 ≤ |x| := by
      calc |x| ^ 3 ≤ |x| ^ 1 := pow_le_pow_of_le_one (abs_nonneg x) h.le (by norm_num)
        _ = |x| := pow_one _
    have h3 : Real.sin |x| ≤ |Real.sin x| := by
      rcases abs_choice x with e | e <;> rw [e]
      · exact le_abs_self _
      · rw [Real.sin_neg]; exact neg_le_abs _
    constructor <;> linarith only [h1, h2, h3, hlo]
  · have h1 := sc_lower_rel hg h (hhi.trans (by norm_num))
    have h2 := mul_le_of_le_one_right (abs_nonneg (Real.sin x)) (Real.abs_cos_le_one x)
    refine ⟨(by norm_num : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61).trans (d1_sin_lower hg
      (le_trans (by norm_num) h) (hhi.trans ?_)), by linarith only [h1, h2, abs_nonneg x]⟩
    rw [show (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) by norm_cast]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

private theorem anF_eq (ws : List (BitVec 64)) (cos : Bool) (m : Mode) (x : Binary64) :
    anF ws cos m x = if alt64Cond wAnLo x then
        if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else x
      else fixDD m (anHL ws m x (if cos then 64#32 else 0#32)).1
        (anHL ws m x (if cos then 64#32 else 0#32)).2 := rfl

theorem anF_lo {ws : List (BitVec 64)} {cos : Bool} {m : Mode} {x : Binary64} (h : alt64Cond wAnLo x) :
    anF ws cos m x = if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else x := by
  rw [anF_eq, ite_eq_left h]

theorem anF_hi {ws : List (BitVec 64)} {cos : Bool} {m : Mode} {x : Binary64} (h : ¬ alt64Cond wAnLo x) :
    anF ws cos m x = fixDD m (anHL ws m x (if cos then 64#32 else 0#32)).1
        (anHL ws m x (if cos then 64#32 else 0#32)).2 := by
  rw [anF_eq, ite_eq_right h]

/-- Below `2^-27`, `x` is within an ulp of `sin x`. -/
theorem sin_tiny_ulp {x : Binary64} (hb : |val x| < 1 / 2 ^ 27) :
    |val x - Real.sin (val x)| ≤ ulp (Real.sin (val x)) := by
  refine le_trans ?_ (ulp_ge _)
  have key : ∀ y : ℝ, 0 ≤ y → y < 1 / 2 ^ 27 → |y - Real.sin y| ≤ 1 / 2 ^ 54 * |Real.sin y| := by
    intro y h0 h1
    have h2 := Real.sin_ge_sub_cube h0
    have h3 := Real.sin_le h0
    have h4 : y ^ 3 ≤ 1 / 2 ^ 54 * y := by
      have : y * y ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := mul_le_mul h1.le h1.le h0 (by norm_num)
      calc y ^ 3 = y * y * y := by ring
        _ ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) * y := mul_le_mul_of_nonneg_right this h0
        _ = _ := by norm_num
    have h5 : 0 ≤ Real.sin y := by linarith only [h2, h4, h0]
    rw [abs_of_nonneg (by linarith only [h3]), abs_of_nonneg h5]
    linarith only [h2, h4, h0]
  have k : |val x - Real.sin (val x)| ≤ 1 / 2 ^ 54 * |Real.sin (val x)| := by
    rcases le_total 0 (val x) with h0 | h0
    · rw [abs_of_nonneg h0] at hb; exact key _ h0 hb
    · rw [abs_of_nonpos h0] at hb
      have := key (-val x) (by linarith only [h0]) hb
      rwa [Real.sin_neg, abs_neg, show -val x - -Real.sin (val x) = -(val x - Real.sin (val x)) by ring,
        abs_neg] at this
  refine k.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  norm_num

/-- **`sin` in the directed modes**, faithful; `x` itself at `±0`. -/
theorem anSin_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hc : alt64Cond wAnHi x) :
    Fin64 (anF T.ws false m x) ∧
      |val (anF T.ws false m x) - Real.sin (val x)| ≤ ulp (Real.sin (val x)) ∧
      (val x = 0 → anF T.ws false m x = x) := by
  obtain ⟨hx, hhi⟩ := anHi_cond hc
  by_cases h : alt64Cond wAnLo x
  · rw [anF_lo h]
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨hx, sin_tiny_ulp ((anLo_cond hx).1 h), fun _ => trivial⟩
  · have hlo := (anLo_cond hx).2 h
    obtain ⟨h1, h2⟩ := sin_low (onGrid_val hx) hlo hhi
    have e : val x + (0#32).toNat * Real.pi / 128 = val x := by simp
    have := anFix_near hok hcr hm 0#32 hx hlo hhi (by rwa [e]) (by rwa [e])
    rw [e] at this
    rw [anF_hi h]
    refine ⟨this.1, this.2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo

/-- **`sin` in any mode**, rounded in the mode or NaN, from `2^-27`. -/
theorem anSin_cr {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hl : ¬ alt64Cond wAnLo x) (hc : alt64Cond wAnHi x) :
    anCR T.ws false m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.sin (val x)) (anCR T.ws false m x) := by
  obtain ⟨hx, hhi⟩ := anHi_cond hc
  have hlo := (anLo_cond hx).2 hl
  obtain ⟨h1, h2⟩ := sin_low (onGrid_val hx) hlo hhi
  have e : val x + (0#32).toNat * Real.pi / 128 = val x := by simp
  have := anZiv_near hok hcr m 0#32 hx hlo hhi (by rwa [e]) (by rwa [e])
  rwa [e] at this

/-- A program of `sin` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `g` where `|x|`'s word is
below `b`, `g` faithful there (`Mathri.AltMode64`). -/
theorem sin_alt64_of {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : SinSpec64 f.run p) {b : BitVec 64} {m : Mode}
    (hm : m.InC) (hg : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, alt64Cond b x →
      Fin64 x ∧ Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.sin (val x)| ≤ ulp (Real.sin (val x)) ∧
        (val x = 0 → g.runM m x = x)) : SinSpec64 (f.runAlt64 g b m) p := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key : ∀ x, f.runAlt64 g b m x = f.run x ∨
      (alt64Cond b x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g b m x = g.runM m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, rfl⟩
    · exact .inl rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · obtain ⟨-, g1, g2, -⟩ := hg hd hc
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rcases key x with h | ⟨hc, hd, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd (hg hd hc).1 hx
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h3 x hx h0
    · exact (hg hd hc).2.2.2 h0

/-- A program of `sin` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `anFn` on `|x| < 2^29`
(`Mathri.AltMode64`). -/
theorem sin_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : SinSpec64 f.run p) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (name : String)
    (m : Mode) (hm : m.InC) : SinSpec64 (f.runAlt64 (anFn T.ws false name) wAnHi m) p :=
  sin_alt64_of hp hf hm fun hd x hc => by
    rw [anFn_runM]; exact ⟨(anHi_cond hc).1, anSin_spec hok hcr hd hc⟩

end Mathri.Sin
