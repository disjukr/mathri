/-
The programs of `Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Fn`: of finite inputs, `a2nF` is NaN or faithful
in the directed modes (`a2nF_spec`), and `a2nCR` is NaN or `atan2pi` rounded in the mode
(`a2nCR_spec`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Fn
public import Mathri.Atanpi.F64.AnyMode.Cell
public import Mathri.Atanpi.Atan2Spec
public import Mathri.F64.ModeZiv
import Mathri.Atan2.F64.AnyMode.NoFma.Spec
import Mathri.Atan2.F64.AnyMode.NoFma.Deep
import all Mathri.Atanpi.F64.AnyMode.Atan2Spec
import Mathri.Atanpi.F64.AnyMode.Spec
import Mathri.F64.Special
import Mathri.F64.Scale
import Mathri.F64.Bits
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Atan2.F64.AnyMode Mathri.Atanpi Mathri.Atanpi.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (atan2R)
open _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem a2n_nan : ExecFloat.Binary.isNaN
    (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = true := by
  decide +kernel

private theorem a2n_mul_nan (a b : Binary64) (h : ExecFloat.Binary.isNaN a = true) (m : Mode) :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.mul a b m) = true := by
  unfold ExecFloat.Binary.isNaN at h ⊢
  rw [ExecFloat.Binary.toModel_mul]
  exact Model.isNaN_mul_of_isNaN (Or.inl h) _

/-- The factor taken is above `2^-1016`, so `K ≥ -1015`. -/
private theorem a2n_K {s : Binary64} {K : ℤ} (fs : Fin64 s) (vs : val s = 2 ^ K)
    (h : (0x0070000000000000#64).toNat < (bits64 s).toNat) : -1015 ≤ K := by
  have w : (bits64 s).toNat = ExecFloat.Binary.toNatBits s := by
    rw [sp64_bits]
  have pos : 0 < val s := vs ▸ two_zpow_pos K
  obtain ⟨-, s1, -, -⟩ := val_word_sign s fs
  have s63 : ExecFloat.Binary.toNatBits s < 2 ^ 63 := by
    by_contra c; push Not at c
    linarith only [s1 c, pos]
  have m := wordVal_lt (show 0x0070000000000000 < ExecFloat.Binary.toNatBits s by
    rwa [w, show (0x0070000000000000#64).toNat = 0x0070000000000000 by decide] at h)
  rw [← val_eq_wordVal fs s63, vs] at m
  have e : wordVal 0x0070000000000000 = (2 : ℝ) ^ (-1016 : ℤ) := by
    unfold wordVal wordAbs; norm_num
  rw [e, zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at m
  omega

/-- The double-double of `v/π`, the factor `2^K` and what the ending needs of them. -/
private theorem a2n_mid (m : Mode) {y x : Binary64} (hk : a2nOk y x = true) :
    Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
      ∃ K : ℤ, -1015 ≤ K ∧ K ≤ 0 ∧ Fin64 (nfSc y x) ∧ val (nfSc y x) = 2 ^ K ∧
        ∃ v : ℝ, atan2piR (val y) (val x) = v * 2 ^ K ∧ (K ≠ 0 → 1 / 16 ≤ |v|) ∧ |v| ≤ 2 ∧
          1 / 2 ^ 894 ≤ |v| ∧
          let p := ivMulN m (nfHL m y x).1 (nfHL m y x).2
          Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - v| ≤ 122 / 2 ^ 69 * |v| ∧
            |val p.2| ≤ |v| / 2 ^ 12 := by
  unfold a2nOk at hk
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hk
  obtain ⟨hb, hs⟩ := hk
  obtain ⟨fy, fx, y0, x0, K, -, K1, fs, vs, v, ev, v4, v4', vlo, el, H⟩ := nf_hl m hb
  have K0 := a2n_K fs vs hs
  obtain ⟨p1, p2, e, el', lo, hi⟩ := ivMulN_spec m H.fh H.fl H.hv el vlo v4'
  refine ⟨fy, fx, y0, x0, K, K0, K1, fs, vs, v / π, ?_, ?_, hi, lo, p1, p2, e, el'⟩
  · unfold atan2piR
    rw [ev]; ring
  · intro hK
    have h := v4 hK
    have p4 := pi_lt_d2
    rw [abs_div, abs_of_pos pi_pos, le_div_iff₀ pi_pos]
    linarith only [h, p4]

/-- A value in `[1/32, 8]` times `2^K`, `K ≥ -1015`, is exact. -/
theorem a2n_scale (m : Mode) {r s : Binary64} (fr : Fin64 r) (fs : Fin64 s) {K : ℤ}
    (K0 : -1015 ≤ K) (K1 : K ≤ 0) (vs : val s = 2 ^ K) (r0 : K ≠ 0 → 1 / 32 ≤ |val r|)
    (r1 : |val r| ≤ 8) :
    Fin64 (ExecFloat.Binary.mul r s m) ∧ val (ExecFloat.Binary.mul r s m) = val r * 2 ^ K := by
  have le1 : (2 : ℝ) ^ K ≤ 1 := by
    rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) K1
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have size : |val r * val s| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, vs, abs_of_pos (two_zpow_pos K)]
    exact ((mul_le_of_le_one_right (abs_nonneg _) le1).trans r1).trans big
  have grid : OnGrid (val r * val s) := by
    rw [vs]
    by_cases hK : K = 0
    · rw [hK, zpow_zero, mul_one]; exact onGrid_val fr
    obtain ⟨k, j, ea, hk, -⟩ := onGrid_val fr
    have j0 : -59 < j := by
      have h1 : (2 : ℝ) ^ (-5 : ℤ) < 2 ^ (j + 53) := by
        calc (2 : ℝ) ^ (-5 : ℤ) ≤ |(k : ℝ) * 2 ^ j| := by
              rw [← ea]; exact le_trans (by norm_num) (r0 hK)
          _ = |(k : ℝ)| * 2 ^ j := by rw [abs_mul, abs_of_pos (two_zpow_pos j)]
          _ < 2 ^ 53 * 2 ^ j := by
              apply mul_lt_mul_of_pos_right _ (two_zpow_pos j)
              exact_mod_cast hk
          _ = 2 ^ (j + 53) := by rw [zpow_add₀ (by norm_num)]; ring
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
      omega
    have := onGrid_of_int k (j + K) hk (by omega)
    rwa [zpow_add₀ (by norm_num), ← mul_assoc, ← ea] at this
  obtain ⟨f, e⟩ := mulM_exact m fr fs size grid
  exact ⟨f, by rw [e, vs]⟩

private theorem a2n_normal {v : ℝ} {K : ℤ} (K0 : -1015 ≤ K) (h : 1 / 2 ^ 894 ≤ |v|)
    (h4 : K ≠ 0 → 1 / 16 ≤ |v|) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ K| := by
  have a : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 894 := by norm_num
  refine ⟨a.trans h, ?_⟩
  rw [abs_mul, abs_of_pos (two_zpow_pos K)]
  by_cases hK : K = 0
  · rw [hK, zpow_zero, mul_one]; exact a.trans h
  have b : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 16 * 2 ^ (-1015 : ℤ) := by norm_num
  exact b.trans (mul_le_mul (h4 hK) (zpow_le_zpow_right₀ (by norm_num) K0) (two_zpow_pos _).le
    (abs_nonneg _))

/-- Where `nfTny` holds, `atan2pi` has the sign of `y` and is below half the least subnormal. -/
private theorem a2n_tny_angle {y x : Binary64} (h : nfTny y x = true) :
    (atan2piR (val y) (val x) < 0 ↔ val y < 0) ∧ atan2piR (val y) (val x) ≠ 0 ∧
      |atan2piR (val y) (val x)| < 1 / 2 ^ 1075 := by
  obtain ⟨a, b, c⟩ := nfTny_angle h
  unfold atan2piR
  refine ⟨?_, div_ne_zero b Real.pi_ne_zero, ?_⟩
  · rw [div_lt_iff₀ Real.pi_pos, zero_mul]; exact a
  · rw [abs_div, abs_of_pos Real.pi_pos]
    refine (div_le_self (abs_nonneg _) ?_).trans_lt c
    have := Real.pi_gt_three
    linarith only [this]

/-- **`a2nF` is NaN or faithful** on finite inputs. -/
theorem a2nF_spec {m : Mode} (hm : IvDir m) (y x : Binary64) :
    ExecFloat.Binary.isNaN (a2nF m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (a2nF m y x) ∧
        |val (a2nF m y x) - atan2piR (val y) (val x)| ≤ F64.ulp (atan2piR (val y) (val x))) := by
  unfold a2nF a2nG a2nMain
  by_cases ox : aoOk x = true
  swap
  · rw [ite_eq_right ox]; exact .inl a2n_nan
  by_cases oy : aoOk y = true
  swap
  · rw [ite_eq_left ox, ite_eq_right oy]; exact .inl a2n_nan
  rw [ite_eq_left ox, ite_eq_left oy]
  obtain ⟨fx, x0, -⟩ := ao_ok ox
  obtain ⟨fy, y0, -⟩ := ao_ok oy
  by_cases hf : a2FarC y x = true
  · rw [ite_eq_left hf]
    obtain ⟨r, r2⟩ := a2_far hm ox oy hf
    obtain ⟨f, er⟩ := atp_faith r r2
    exact .inr ⟨fy, fx, y0, x0, f, er⟩
  rw [ite_eq_right hf]
  by_cases ht : nfTny y x = true
  · rw [ite_eq_left ht]
    obtain ⟨a, b, c⟩ := a2n_tny_angle ht
    obtain ⟨f, er⟩ := nfTnyR_faithful m fy y0 a b c
    exact .inr ⟨fy, fx, y0, x0, f, er⟩
  rw [ite_eq_right ht]
  by_cases hk : a2nOk y x = true
  swap
  · rw [ite_eq_right hk]; exact .inl a2n_nan
  rw [ite_eq_left hk]
  obtain ⟨-, -, -, -, K, K0, K1, fs, vs, v, ev, v4, v2, vlo, p1, p2, e, el⟩ := a2n_mid m hk
  refine .inr ⟨fy, fx, y0, x0, ?_⟩
  have v900 : 1 / 2 ^ 900 ≤ |v| := le_trans (by norm_num) vlo
  obtain ⟨fr, er⟩ := iv_fix hm p1 p2 e el v900 v2
  obtain ⟨n1, n2⟩ := a2n_normal K0 vlo v4
  generalize fixDD m (ivMulN m (nfHL m y x).1 (nfHL m y x).2).1
    (ivMulN m (nfHL m y x).1 (nfHL m y x).2).2 = r at fr er ⊢
  have v0 : v ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) v900)
  have u1 : ulp v ≤ 1 / 2 ^ 50 := by
    have h := ulp_le_of_lt v0 (E := 3) (by norm_num) (v2.trans_lt (by norm_num))
    exact h.trans (by norm_num)
  have r0 : K ≠ 0 → 1 / 32 ≤ |val r| := by
    intro hK
    have h := abs_sub_abs_le_abs_sub v (val r)
    rw [abs_sub_comm] at h
    linarith only [h, er, u1, v4 hK]
  have r1 : |val r| ≤ 8 := by
    have h := abs_sub_abs_le_abs_sub (val r) v
    linarith only [h, er, u1, v2]
  obtain ⟨f, w⟩ := a2n_scale m fr fs K0 K1 vs r0 r1
  refine ⟨f, ?_⟩
  rw [w, ev, ← sub_mul, abs_mul, abs_of_pos (two_zpow_pos K), ulp_mul_two_zpow K n1 n2]
  exact mul_le_mul_of_nonneg_right er (two_zpow_pos K).le

/-- **`a2nCR` is NaN or `atan2pi` rounded in the mode.** -/
theorem a2nCR_spec {m : Mode} (hm : IvDir m) (y x : Binary64) :
    ExecFloat.Binary.isNaN (a2nCR m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ IsRound m (atan2piR (val y) (val x)) (a2nCR m y x)) := by
  unfold a2nCR a2nG a2nMain
  dsimp only
  by_cases ox : aoOk x = true
  swap
  · rw [ite_eq_right ox]; exact .inl a2n_nan
  by_cases oy : aoOk y = true
  swap
  · rw [ite_eq_left ox, ite_eq_right oy]; exact .inl a2n_nan
  rw [ite_eq_left ox, ite_eq_left oy]
  obtain ⟨fx, -⟩ := ao_ok ox
  obtain ⟨fy, -⟩ := ao_ok oy
  by_cases hf : a2FarC y x = true
  · rw [ite_eq_left hf]
    exact .inr ⟨fy, fx, (a2_far hm ox oy hf).1⟩
  rw [ite_eq_right hf]
  by_cases ht : nfTny y x = true
  · rw [ite_eq_left ht]
    obtain ⟨-, y0, -⟩ := ao_ok oy
    obtain ⟨a, b, c⟩ := a2n_tny_angle ht
    exact .inr ⟨fy, fx, nfTnyR_isRound m fy y0 a b c⟩
  rw [ite_eq_right ht]
  by_cases hk : a2nOk y x = true
  swap
  · rw [ite_eq_right hk]; exact .inl a2n_nan
  rw [ite_eq_left hk]
  obtain ⟨-, -, -, -, K, K0, K1, fs, vs, v, ev, v4, v2, vlo, p1, p2, e, el⟩ := a2n_mid m hk
  have v900 : 1 / 2 ^ 900 ≤ |v| := le_trans (by norm_num) vlo
  obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wIvE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wIvE : Binary64) = 5 / 2 ^ 64 := by
    have := of_decodes (w := wIvE) (q := 5 / 2 ^ 64) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have H : NearDD (ExecFloat.Binary.ofNatBits wIvE)
      (ivMulN m (nfHL m y x).1 (nfHL m y x).2).1 (ivMulN m (nfHL m y x).1 (nfHL m y x).2).2
      v (5 / 2 ^ 64) (122 / 2 ^ 69) :=
    ⟨p1, p2, fE, vE, by norm_num, by norm_num, by norm_num, e,
      el.trans (by linarith only [abs_nonneg v]), le_trans (by norm_num) vlo,
      v2.trans ((show (2 : ℝ) ≤ 2 ^ (1 : ℤ) by norm_num).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))⟩
  rcases zivDDN_spec m H with h | h
  · exact .inl (a2n_mul_nan _ _ (by rw [h]; exact a2n_nan) m)
  refine .inr ⟨fy, fx, ?_⟩
  obtain ⟨n1, n2⟩ := a2n_normal K0 vlo v4
  generalize zivDDN m (ExecFloat.Binary.ofNatBits wIvE)
    (ivMulN m (nfHL m y x).1 (nfHL m y x).2).1 (ivMulN m (nfHL m y x).1 (nfHL m y x).2).2 = r at h ⊢
  have big : (8 : ℝ) ≤ maxR := by
    rw [show maxR = (Model.posMaxFinite fmt).toReal from rfl, posMax_eq]
    exact le_trans (by norm_num : (8 : ℝ) ≤ 9007199254740991 * 1)
      (mul_le_mul_of_nonneg_left (one_le_zpow₀ (by norm_num) (by norm_num)) (by norm_num))
  have rv : |Model.roundAt fmt v m - v| ≤ |v| / 2 ^ 51 := by
    have h := roundAtM_relErr m n1
    rw [show 2 * u = 1 / 2 ^ 52 by rw [u_eq]; norm_num] at h
    linarith only [h, abs_nonneg v]
  have rsize : |Model.roundAt fmt v m| ≤ maxR := by
    have h := abs_sub_abs_le_abs_sub (Model.roundAt fmt v m) v
    linarith only [h, rv, v2, big]
  unfold IsRound at h
  rw [ite_eq_left rsize] at h
  obtain ⟨fr, vr, -⟩ := h
  have r0 : K ≠ 0 → 1 / 32 ≤ |val r| := by
    intro hK
    have h := abs_sub_abs_le_abs_sub v (val r)
    rw [abs_sub_comm, vr] at h
    rw [vr]
    linarith only [h, rv, v4 hK, v2]
  have r1 : |val r| ≤ 8 := by
    have h := abs_sub_abs_le_abs_sub (Model.roundAt fmt v m) v
    rw [vr]; linarith only [h, rv, v2]
  obtain ⟨f, w⟩ := a2n_scale m fr fs K0 K1 vs r0 r1
  have eR : Model.roundAt fmt (atan2piR (val y) (val x)) m = Model.roundAt fmt v m * 2 ^ K := by
    rw [ev, roundAtM_mul_two_zpow m K n1 n2]
  have ev' : val (ExecFloat.Binary.mul r (nfSc y x) m) =
      Model.roundAt fmt (atan2piR (val y) (val x)) m := by rw [w, vr, eR]
  have size : |Model.roundAt fmt (atan2piR (val y) (val x)) m| ≤ maxR := by
    rw [eR, abs_mul, abs_of_pos (two_zpow_pos K)]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans rsize
    rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) K1
  unfold IsRound
  rw [ite_eq_left size]
  refine ⟨f, ev', fun z => absurd z ?_⟩
  rw [eR]
  refine mul_ne_zero ?_ (two_zpow_pos K).ne'
  intro c
  rw [c, zero_sub, abs_neg] at rv
  have : 0 < |v| := lt_of_lt_of_le (by positivity) v900
  linarith only [rv, this]

end Mathri.Atanpi.F64.AnyMode.NoFma
