/-
The reduction of `mathri_{sin,cos,tan}df_p0_any` in any mode: the table entry `K` and `t = (32r - 45K)/45`
with `|32r - 45K| ≤ 22.5` (`red_spec`).
-/
module

public import Mathri.Special.Deg.F32.P0.Fn
public import Mathri.Special.Deg.F32.Inst
public import Mathri.Special.Deg.Promise
public import Mathri.Pi.F32.P0.Fn
public import Mathri.Registry.Base
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.Pi.F32.Mod1.Words
import Mathri.Sin.F32.P0.AnyKer
import Mathri.Special.F32.AnyRnd

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Deg.F32.P0.Any

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Deg Mathri.Special.Deg.F32.Inst Mathri.Sin.F32.CR.Gen

/-! ## The reduction -/

theorem big {v : ℝ} (h : |v| ≤ 2 ^ 60) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_trans (by norm_num : (2 : ℝ) ^ 60 ≤ 2 ^ (60 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- An integer sum or difference, exactly. -/
private theorem add_int (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) {N j : ℤ}
    (hav : val a = N) (hbv : val b = j) (hN : |N + j| < 2 ^ 53) :
    Fin64 (add64M m a b) ∧ val (add64M m a b) = N + j := by
  have hg := int_grid (z := N + j) (by exact_mod_cast hN)
  have hr : |((N + j : ℤ) : ℝ)| < 2 ^ 53 := by exact_mod_cast hN
  push_cast at hg hr
  obtain ⟨f, v⟩ := addM_spec m ha hb (by
    rw [hav, hbv]; exact big (hr.le.trans (by norm_num)))
  exact ⟨f, by rw [v, hav, hbv]; exact roundAtM_of_onGrid m hg⟩

private theorem sub_int (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) {N j : ℤ}
    (hav : val a = N) (hbv : val b = j) (hN : |N - j| < 2 ^ 53) :
    Fin64 (sub64M m a b) ∧ val (sub64M m a b) = N - j := by
  have hg := int_grid (z := N - j) (by exact_mod_cast hN)
  have hr : |((N - j : ℤ) : ℝ)| < 2 ^ 53 := by exact_mod_cast hN
  push_cast at hg hr
  obtain ⟨f, v⟩ := subM_spec m ha hb (by
    rw [hav, hbv]; exact big (hr.le.trans (by norm_num)))
  exact ⟨f, by rw [v, hav, hbv]; exact roundAtM_of_onGrid m hg⟩

/-- The shifter in any mode: `y + C` holds an integer within 1 of `y`. -/
private theorem shiftM (m : Mode) {y C : Binary64} (hy : Fin64 y) (hCf : Fin64 C)
    (hCv : val C = 6755399441055744) (hb : |val y| ≤ 2 ^ 32) :
    ∃ K : ℤ, |val y - K| ≤ 1 ∧ |K| ≤ 2 ^ 33 ∧ Fin64 (add64M m y C) ∧
      val (add64M m y C) = 6755399441055744 + K := by
  have hb' := abs_le.1 hb
  set Y := val y
  obtain ⟨hkf, hkv⟩ := addM_spec m hy hCf (by
    rw [hCv]; refine big ?_; rw [abs_le]; constructor <;> linarith only [hb'.1, hb'.2])
  rw [hCv] at hkv
  set n0 := ⌊Y⌋
  have hf0 : (n0 : ℝ) ≤ Y := Int.floor_le _
  have hf1 : Y < n0 + 1 := Int.lt_floor_add_one _
  have l0 : -(2 ^ 32) ≤ n0 := Int.le_floor.2 (by push_cast; linarith only [hb'.1])
  have l1 : n0 ≤ 2 ^ 32 := by
    have : (n0 : ℝ) ≤ 2 ^ 32 := hf0.trans hb'.2
    exact_mod_cast this
  have g0 := int_grid (z := 6755399441055744 + n0) (by
    have : |6755399441055744 + n0| < 2 ^ 53 := by rw [abs_lt]; constructor <;> omega
    exact_mod_cast this)
  have g1 := int_grid (z := 6755399441055744 + n0 + 1) (by
    have : |6755399441055744 + n0 + 1| < 2 ^ 53 := by rw [abs_lt]; constructor <;> omega
    exact_mod_cast this)
  push_cast at g0 g1
  obtain ⟨b0, b1⟩ := roundAtM_between m g0 g1 (z := Y + 6755399441055744)
    (by linarith only [hf0]) (by linarith only [hf1])
  rw [← hkv] at b0 b1
  set kf := add64M m y C
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val kf = N := by
    have hl : (4503599627370496 : ℝ) ≤ val kf := by
      have : ((-(2 ^ 32) : ℤ) : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast l0
      push_cast at this; linarith only [this, b0]
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkf) 52 (by
      rw [abs_of_pos (by linarith only [hl])]; norm_num; linarith only [hl])
    exact ⟨n, by rw [hn]; norm_num⟩
  rw [hN] at b0 b1
  have c0 : 6755399441055744 + n0 ≤ N := by
    have : ((6755399441055744 + n0 : ℤ) : ℝ) ≤ (N : ℝ) := by push_cast; exact b0
    exact_mod_cast this
  have c1 : N ≤ 6755399441055744 + n0 + 1 := by
    have : (N : ℝ) ≤ ((6755399441055744 + n0 + 1 : ℤ) : ℝ) := by push_cast; exact b1
    exact_mod_cast this
  refine ⟨N - 6755399441055744, ?_, by rw [abs_le]; constructor <;> omega, hkf,
    by rw [hN]; push_cast; ring⟩
  rcases (show N = 6755399441055744 + n0 ∨ N = 6755399441055744 + n0 + 1 by omega) with e | e <;>
    rw [e] <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith only [hf0, hf1]

/-- `a` below `2^30`, `a - 360n` from there on. -/
private theorem rM_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39) :
    Fin64 (rM m a) ∧ |val (rM m a)| ≤ 2 ^ 30 ∧ (∃ n : ℤ, val (rM m a) = F32.val a - 360 * n) ∧
      ((|val (rM m a)| < 1 / 2) ∨ ∃ z : ℤ, val (rM m a) = z / 2 ^ 53) := by
  obtain ⟨⟨hif, hiv⟩, ⟨h3f, h3v⟩, -, -, -⟩ := consts
  obtain ⟨-, -, -, ⟨hCf, hCv⟩⟩ := crRed_consts
  push_cast at hiv h3v hCv
  obtain ⟨hadf, hadv⟩ := extM_spec m ha
  set A := F32.val a with hA
  have hgA := F32.onGrid_val ha
  obtain ⟨c1, c2, c3⟩ := F32.word_cmp32 ha (c := 0x4e800000) (by norm_num)
  have h30 : F32.wordAbs32 0x4e800000 = 2 ^ 30 := by unfold F32.wordAbs32; norm_num
  rw [Nat.mod_eq_of_lt hw, abs_of_nonneg h0, h30] at c1 c2 c3
  have hcond : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)).toNat < (0x4e800000#32).toNat ↔
      ExecFloat.Binary.toNatBits a < 0x4e800000 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  unfold rM
  by_cases hs : ExecFloat.Binary.toNatBits a < 0x4e800000
  · rw [ite_eq_left (hcond.2 hs), hadv]
    refine ⟨hadf, by rw [abs_of_nonneg h0]; exact (c1 hs).le, ⟨0, by simp⟩, ?_⟩
    by_cases hh : A < 1 / 2
    · left; rw [abs_of_nonneg h0]; exact hh
    · right
      obtain ⟨z, hz⟩ := F32.exists_int_of_le hgA (-1) (by
        rw [abs_of_nonneg h0]; norm_num; linarith only [hh])
      exact ⟨z * 2 ^ 29, by rw [hA, hz]; push_cast; norm_num; ring⟩
  · rw [ite_eq_right (fun h => hs (hcond.1 h))]
    have hA30 : 2 ^ 30 ≤ A := by
      rcases Nat.lt_or_ge 0x4e800000 (ExecFloat.Binary.toNatBits a) with h | h
      · exact (c3 h).le
      · exact (c2 (by omega)).ge
    obtain ⟨z, hz⟩ : ∃ z : ℤ, A = z := by
      obtain ⟨z, hz⟩ := F32.exists_int_of_le hgA 23 (by
        rw [abs_of_nonneg h0]; norm_num; linarith only [hA30])
      exact ⟨z, by rw [hA, hz]; norm_num⟩
    set I : Binary64 := ExecFloat.Binary.ofNatBits wI360
    set C : Binary64 := ExecFloat.Binary.ofNatBits wC
    set D : Binary64 := ExecFloat.Binary.ofNatBits w360
    have hAI : |A * (6405119470038039 / 2305843009213693952)| ≤ 2 ^ 31 := by
      rw [abs_of_nonneg (by positivity)]; linarith only [h39]
    obtain ⟨yf, ye⟩ := mulM_err m hadf hif (by
      rw [hadv, hiv]; exact big (hAI.trans (by norm_num)))
    rw [hadv, hiv] at ye
    set y := mul64M m (extM m a) I
    have hu : 2 * u ≤ 1 / 2 ^ 52 := by norm_num
    have hη : η ≤ 1 / 2 ^ 200 := η_le
    have hye : |val y - A * (6405119470038039 / 2305843009213693952)| ≤ 1 / 2 ^ 20 := by
      refine ye.trans ?_
      have := mul_le_mul hu hAI (abs_nonneg _) (by positivity)
      linarith only [this, hη]
    have hye' := abs_le.1 hye
    have hAI' := abs_le.1 hAI
    obtain ⟨n, hn1, hn2, hkf, hkv⟩ := shiftM m yf hCf hCv (by
      rw [abs_le]; constructor <;> linarith only [hye'.1, hye'.2, hAI'.1, hAI'.2])
    have hn2' := abs_le.1 hn2
    obtain ⟨nf, nv⟩ := sub_int m hkf hCf (N := 6755399441055744 + n) (j := 6755399441055744)
      (by rw [hkv]; push_cast; ring) (by rw [hCv]; norm_num) (by
        rw [abs_lt]; constructor <;> omega)
    set N := sub64M m (add64M m y C) C
    have nv' : val N = n := by rw [nv]; push_cast; ring
    have hn1' := abs_le.1 hn1
    have hr : |A - n * 360| ≤ 800 := by
      rw [abs_le]
      constructor <;> linarith only [hn1'.1, hn1'.2, hye'.1, hye'.2, h39, h0]
    have hNb : |(n : ℝ) * 360| ≤ 2 ^ 45 := by
      have : (|n| : ℝ) ≤ 2 ^ 33 := by exact_mod_cast hn2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 360)]
      linarith only [this]
    have gN := int_grid (z := n * 360) (by push_cast; linarith only [hNb])
    push_cast at gN
    obtain ⟨mf, mv⟩ := mulM_exact m nf h3f (by
      rw [nv', h3v]; exact big (hNb.trans (by norm_num))) (by rw [nv', h3v]; exact gN)
    rw [nv', h3v] at mv
    have gr := int_grid (z := z - n * 360) (by push_cast; rw [← hz]; linarith only [hr])
    push_cast at gr
    obtain ⟨rf, rv⟩ := subM_exact m hadf mf (by
      rw [hadv, mv]; exact big (hr.trans (by norm_num))) (by rw [hadv, mv, hz]; exact gr)
    rw [hadv, mv] at rv
    refine ⟨rf, by rw [rv]; linarith only [hr], ⟨n, by rw [rv]; ring⟩,
      .inr ⟨(z - n * 360) * 2 ^ 53, ?_⟩⟩
    rw [rv, hz]; push_cast; field_simp; norm_num

/-- The numerator in the mode `m`, for a finite `kf` holding `K`: within a rounding of
`32r - 45K`. -/
private theorem numM_spec (m : Mode) {r kf : Binary64} (hr : Fin64 r) (hb : |val r| ≤ 2 ^ 30)
    (hkf : Fin64 kf) {K : ℤ} (hkv : val kf = 6755399441055744 + K) (hK : |K| ≤ 2 ^ 34) :
    Fin64 (numM m r kf) ∧ val (numM m r kf) = Model.roundAt fmt (val r * 32 - K * 45) m := by
  obtain ⟨-, -, -, ⟨h32f, h32v⟩, ⟨h45f, h45v⟩⟩ := consts
  obtain ⟨-, -, -, ⟨hCf, hCv⟩⟩ := crRed_consts
  push_cast at h32v h45v hCv
  have hb' := abs_le.1 hb
  have hK' := abs_le.1 hK
  have hug : OnGrid (val r * 32) := by
    obtain ⟨n, e, hne, hn, he⟩ := onGrid_val hr
    refine ⟨n, e + 5, ?_, hn, by omega⟩
    rw [hne, zpow_add₀ (by norm_num)]; norm_num; ring
  have h32b : |val r * 32| ≤ 2 ^ 35 := by
    rw [abs_le]; constructor <;> linarith only [hb'.1, hb'.2]
  obtain ⟨uf, uv⟩ := mulM_exact m hr h32f (by
    rw [h32v]; exact big (h32b.trans (by norm_num))) (by rw [h32v]; exact hug)
  rw [h32v] at uv
  obtain ⟨kf', kv⟩ := sub_int m hkf hCf (N := 6755399441055744 + K) (j := 6755399441055744)
    (by rw [hkv]; push_cast; ring) (by rw [hCv]; norm_num) (by rw [abs_lt]; constructor <;> omega)
  have kv' : val (sub64M m kf (ExecFloat.Binary.ofNatBits wC)) = K := by rw [kv]; push_cast; ring
  have hKb : |(K : ℝ) * 45| ≤ 2 ^ 40 := by
    have : (|K| : ℝ) ≤ 2 ^ 34 := by exact_mod_cast hK
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 45)]
    linarith only [this]
  have gK := int_grid (z := K * 45) (by push_cast; linarith only [hKb])
  push_cast at gK
  obtain ⟨vf, vv⟩ := mulM_exact m kf' h45f (by
    rw [kv', h45v]; exact big (hKb.trans (by norm_num))) (by rw [kv', h45v]; exact gK)
  rw [kv', h45v] at vv
  have hsum : |val r * 32 - K * 45| ≤ 2 ^ 41 :=
    (abs_sub _ _).trans (by linarith only [h32b, hKb])
  obtain ⟨sf, sv⟩ := subM_spec m uf vf (by rw [uv, vv]; exact big (hsum.trans (by norm_num)))
  exact ⟨sf, by unfold numM; rw [sv, uv, vv]⟩

/-- **The reduction in any mode**, as `Mathri.Special.Deg.dgRed_spec`. -/
theorem red_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39) :
    ∃ K : ℤ, (pfIdx (kfpM m (rM m a))).toNat % 256 = (K % 256).toNat ∧ Fin64 (tM m (rM m a)) ∧
      |val (tM m (rM m a)) - (128 * (F32.val a / 180) - K)| ≤
        2 * u * |128 * (F32.val a / 180) - K| + 1 / 2 ^ 200 ∧
      |128 * (F32.val a / 180) - K| ≤ 1 / 2 + 1 / 2 ^ 20 ∧
      (128 * (F32.val a / 180) = K → val (tM m (rM m a)) = 0) := by
  obtain ⟨rf, rb, ⟨n, rn⟩, rg⟩ := rM_spec m ha hw h0 h39
  obtain ⟨-, -, ⟨hQf, hQv⟩, -, ⟨h45f, h45v⟩⟩ := consts
  obtain ⟨-, -, -, ⟨hCf, hCv⟩⟩ := crRed_consts
  push_cast at hQv h45v hCv
  set r := rM m a
  set R := val r with hR
  have hb' := abs_le.1 rb
  have hu : 2 * u ≤ 1 / 2 ^ 52 := by norm_num
  have hη : η ≤ 1 / 2 ^ 600 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 600 = 2 ^ (-600 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hpb : |R * (6405119470038039 / 9007199254740992)| ≤ 2 ^ 30 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6405119470038039 / 9007199254740992)]
    linarith only [rb, abs_nonneg R]
  obtain ⟨pf, pe⟩ := mulM_err m rf hQf (by rw [hQv]; exact big (hpb.trans (by norm_num)))
  rw [hQv, ← hR] at pe
  set p := mul64M m r (ExecFloat.Binary.ofNatBits wKD)
  have hpe : |val p - R * (6405119470038039 / 9007199254740992)| ≤ 1 / 2 ^ 21 := by
    refine pe.trans ?_
    have := mul_le_mul hu hpb (abs_nonneg _) (by positivity)
    linarith only [this, hη]
  have hpe' := abs_le.1 hpe
  have hpb' := abs_le.1 hpb
  obtain ⟨K1, k1, k2, kf, kv⟩ := shiftM m pf hCf hCv (by
    rw [abs_le]; constructor <;> linarith only [hpe'.1, hpe'.2, hpb'.1, hpb'.2])
  have k2' := abs_le.1 k2
  have k1' := abs_le.1 k1
  -- the first numerator
  set X := R * 32 - K1 * 45 with hX
  have hXb : |X| ≤ 46 := by
    rw [abs_le]
    constructor <;> linarith only [hX, k1'.1, k1'.2, hpe'.1, hpe'.2, hb'.1, hb'.2]
  obtain ⟨df, dv⟩ := numM_spec m rf rb (show Fin64 (kfM m r) from kf)
    (show val (kfM m r) = 6755399441055744 + K1 from kv) (by rw [abs_le]; constructor <;> omega)
  have hd : |val (numM m r (kfM m r)) - X| ≤ 1 / 2 ^ 30 := by
    rw [dv, ← hR, ← hX]
    refine (roundAtM_err m X).trans ?_
    have := mul_le_mul hu hXb (abs_nonneg _) (by positivity)
    linarith only [this, hη]
  set d := numM m r (kfM m r)
  have hd' := abs_le.1 hd
  -- the correction
  obtain ⟨hHf, hHv⟩ := Mathri.F64.of_decodes (w := wH) (q := 45 / 2) (by decide +kernel)
  obtain ⟨hMf, hMv⟩ := Mathri.F64.of_decodes (w := wMH) (q := -45 / 2) (by decide +kernel)
  obtain ⟨h1f, h1v⟩ := Mathri.F64.of_decodes (w := wOneM) (q := 1) (by decide +kernel)
  obtain ⟨h0f, h0v⟩ := Mathri.F64.of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at hHv hMv h1v h0v
  have e1 : (ExecFloat.Binary.ofNatBits wH : Binary64) < d ↔ 45 / 2 < val d := by
    rw [Mathri.F64.lt_iff hHf df, hHv]
  have e2 : d < (ExecFloat.Binary.ofNatBits wMH : Binary64) ↔ val d < -45 / 2 := by
    rw [Mathri.F64.lt_iff df hMf, hMv]
  have hs : ∀ c : Prop, [Decidable c] → Fin64 (if c then
      (ExecFloat.Binary.ofNatBits wOneM : Binary64) else ExecFloat.Binary.ofNatBits 0) ∧
      val (if c then (ExecFloat.Binary.ofNatBits wOneM : Binary64)
        else ExecFloat.Binary.ofNatBits 0) = ((if c then 1 else 0 : ℤ) : ℝ) := by
    intro c _
    split_ifs
    · exact ⟨h1f, by rw [h1v]; norm_num⟩
    · exact ⟨h0f, by rw [h0v]; norm_num⟩
  set j : ℤ := (if 45 / 2 < val d then 1 else 0) - (if val d < -45 / 2 then 1 else 0) with hj
  have hjb : |j| ≤ 1 := by rw [hj]; split_ifs <;> norm_num
  have hjb' := abs_le.1 hjb
  have hkp : Fin64 (kfpM m r) ∧ val (kfpM m r) = 6755399441055744 + ((K1 + j : ℤ) : ℝ) := by
    obtain ⟨fa, va⟩ := hs ((ExecFloat.Binary.ofNatBits wH : Binary64) < d)
    obtain ⟨fb, vb⟩ := hs (d < (ExecFloat.Binary.ofNatBits wMH : Binary64))
    have hj' : j = (if (ExecFloat.Binary.ofNatBits wH : Binary64) < d then 1 else 0 : ℤ) -
        (if d < (ExecFloat.Binary.ofNatBits wMH : Binary64) then 1 else 0 : ℤ) := by
      rw [hj]; simp only [e1, e2]
    obtain ⟨fc, vc⟩ := sub_int m fa fb va vb (by
      rw [← hj']; exact lt_of_le_of_lt hjb (by norm_num))
    rw [← Int.cast_sub, ← hj'] at vc
    obtain ⟨ff, vf⟩ := add_int m (show Fin64 (kfM m r) from kf) fc (N := 6755399441055744 + K1)
      (j := j) (by rw [show val (kfM m r) = 6755399441055744 + K1 from kv]; push_cast; ring) vc
      (by rw [abs_lt]; constructor <;> omega)
    refine ⟨ff, ?_⟩
    change val (add64M m (kfM m r) _) = _
    rw [vf]; push_cast; ring
  obtain ⟨kpf, kpv⟩ := hkp
  set K := K1 + j with hKd
  have hT : |32 * R / 45 - K| ≤ 1 / 2 + 1 / 2 ^ 20 := by
    have hX' := abs_le.1 hXb
    have e : 32 * R / 45 - K = (X - j * 45) / 45 := by rw [hX, hKd]; push_cast; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 45), div_le_iff₀ (by norm_num)]
    have hXu : X ≤ 45 + 1 / 2 ^ 14 := by
      linarith only [hX, k1'.2, hpe'.1, hb'.1, hb'.2]
    have hXl : -(45 + 1 / 2 ^ 14) ≤ X := by
      linarith only [hX, k1'.1, hpe'.2, hb'.1, hb'.2]
    rw [abs_le, hj]
    split_ifs with c1 c2 c2
    · linarith only [c1, c2]
    · push_cast; constructor <;> linarith only [c1, hd'.1, hd'.2, hXu, hXl]
    · push_cast; constructor <;> linarith only [c2, hd'.1, hd'.2, hXu, hXl]
    · push_cast; rw [not_lt] at c1 c2
      constructor <;> linarith only [c1, c2, hd'.1, hd'.2]
  have hKb : |K| ≤ 2 ^ 34 := by rw [abs_le]; constructor <;> omega
  obtain ⟨nf, nv⟩ := numM_spec m rf rb kpf kpv hKb
  obtain ⟨-, hgd⟩ := num_grid rf hT rg
  have nv' : val (numM m r (kfpM m r)) = R * 32 - K * 45 := by
    rw [nv]; exact roundAtM_of_onGrid m hgd
  -- the quotient
  have e : 32 * R / 45 - K = 128 * (F32.val a / 180) - ((K + 256 * n : ℤ) : ℝ) := by
    rw [rn]; push_cast; ring
  have ye : val (numM m r (kfpM m r)) / 45 = 32 * R / 45 - K := by rw [nv']; ring
  have hT' := abs_le.1 hT
  obtain ⟨tf, te⟩ := divM_err m nf h45f (by rw [h45v]; norm_num) (by
    rw [h45v, ye]; exact big (hT.trans (by norm_num)))
  rw [h45v, ye] at te
  refine ⟨K + 256 * n, ?_, tf, ?_, by rw [← e]; exact hT, ?_⟩
  · have hKr : |((K : ℤ) : ℝ)| ≤ 2 ^ 34 := by exact_mod_cast hKb
    obtain ⟨K', q1, -, q3, -⟩ := shift_core (z := (K : ℝ)) kpf (by
      rw [kpv, add_comm]
      have g := int_grid (z := 6755399441055744 + K) (by
        have : |6755399441055744 + K| < 2 ^ 53 := by
          have := abs_le.1 hKb
          rw [abs_lt]; constructor <;> omega
        exact_mod_cast this)
      push_cast at g
      rw [add_comm] at g
      exact (roundAt_of_onGrid g).symm) hKr (by norm_num)
    have : K' = K := by
      have h : ((|K - K'| : ℤ) : ℝ) < 1 := by
        rw [Int.cast_abs]; push_cast; exact lt_of_le_of_lt q1 (by norm_num)
      have : |K - K'| < 1 := by exact_mod_cast h
      have := abs_lt.1 this
      omega
    rw [this] at q3
    rw [q3]; congr 1; omega
  · rw [← e]
    exact te.trans (by
      have : 2 * η ≤ 1 / 2 ^ 200 := by
        refine le_trans (mul_le_mul_of_nonneg_left hη (by norm_num)) ?_
        norm_num
      exact add_le_add le_rfl this)
  · intro h
    have h' : 32 * R / 45 - K = 0 := by rw [e, h, sub_self]
    have := (divM_spec m nf h45f (by rw [h45v]; norm_num) (by
      rw [h45v, ye, h']; norm_num)).2
    rw [h45v, ye, h'] at this
    exact this.trans (roundAtM_of_onGrid m (by simpa using int_grid (z := 0) (by norm_num)))

end Mathri.Special.Deg.F32.P0.Any
