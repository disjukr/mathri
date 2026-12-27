/-
`sec`, `csc` and `sinc` of every rounding mode without FMA: the double-double `(h, l)` of `sin` or
`cos` (`Mathri.Sin.anNfHL`), renormalized (`tqN`, `tqE`), over or under `Mathri.Special.F64.qmF`
(`tqIR`, `tqF`).
-/
module

public import Mathri.Special.F64.QuotMaskM
public import Mathri.Sin.F64.AnyMode.NoFma.Fn
public import Mathri.F64.ModeEnds
import Mathri.Tan.F64.AnyMode.QuotNorm
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `h + l`, rounded. -/
noncomputable def tqN (m : Mode) (h l : Binary64) : Binary64 := ExecFloat.Binary.add h l m

/-- The error of `tqN`. -/
noncomputable def tqE (m : Mode) (h l : Binary64) : Binary64 :=
  ExecFloat.Binary.sub l (ExecFloat.Binary.sub (ExecFloat.Binary.add h l m) h m) m

/-- `body` on `[e, s, l, h, …]`, `(s, e)` the renormalized `(h, l)`. -/
def tqNormIR {Γ : List Ty} {t : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: .f64 :: Γ) t :=
  .let_ "s" (.add64 (v# 1) (v# 0))
  (.let_ "se" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) body)

/-- The renormalized double-double of a sine or cosine. -/
theorem tq_spec (m : Mode) {E h l : Binary64} {s e B : ℝ} (H : NearDD E h l s e B) (hB : B ≤ 336 / 2 ^ 69)
    (h0 : 1 / 2 ^ 61 ≤ |s|) (h1 : |s| ≤ 1) :
    Fin64 (tqN m h l) ∧ Fin64 (tqE m h l) ∧ 1 / 2 ^ 62 ≤ |val (tqN m h l)| ∧ |val (tqN m h l)| ≤ 2 ∧
      |val (tqE m h l)| ≤ |val (tqN m h l)| / 2 ^ 45 ∧
      |val (tqN m h l) + val (tqE m h l) - s| ≤ |s| / 2 ^ 59 := by
  have as : 0 < |s| := lt_of_lt_of_le (by positivity) h0
  have he : |val h + val l - s| ≤ 336 / 2 ^ 69 * |s| :=
    H.hv.trans (mul_le_mul_of_nonneg_right hB as.le)
  obtain ⟨fN, fe, eN, ee, Slo, Shi⟩ := Mathri.Tan.qt_norm m H.fh H.fl
    (le_trans (by norm_num) h0) h1 he H.hl
  unfold tqN tqE
  generalize ExecFloat.Binary.sub l (ExecFloat.Binary.sub (ExecFloat.Binary.add h l m) h m) m = se
    at fe ee ⊢
  generalize ExecFloat.Binary.add h l m = N at fN eN ee ⊢
  generalize val h + val l = S at eN ee Slo Shi he
  have aS : 0 < |S| := lt_of_lt_of_le (mul_pos (by norm_num) as) Slo
  have Nlo : (1 - 1 / 2 ^ 51) * |S| ≤ |val N| := by
    have := abs_sub_abs_le_abs_sub S (val N); rw [abs_sub_comm S] at this
    linarith only [this, eN]
  have Nhi : |val N| ≤ (1 + 1 / 2 ^ 51) * |S| := by
    have := abs_sub_abs_le_abs_sub (val N) S
    linarith only [this, eN]
  have be : |val se| ≤ |S| / 2 ^ 50 := by
    have h2 := abs_sub_abs_le_abs_sub (val se) (S - val N)
    have h3 : |S - val N| ≤ 1 / 2 ^ 51 * |S| := by rw [abs_sub_comm]; exact eN
    have h4 : (1 : ℝ) / 2 ^ 101 * |S| + 1 / 2 ^ 51 * |S| ≤ |S| / 2 ^ 50 := by
      have : (1 : ℝ) / 2 ^ 101 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
      have := mul_le_mul_of_nonneg_right this aS.le
      linarith only [this]
    linarith only [h2, h3, h4, ee]
  have sS : |s| / 2 ≤ |S| :=
    le_trans (by
      have : (1 : ℝ) / 2 ≤ 999 / 1000 := by norm_num
      have := mul_le_mul_of_nonneg_right this as.le
      linarith only [this]) Slo
  refine ⟨fN, fe, ?_, ?_, ?_, ?_⟩
  · have h2 : (1 : ℝ) / 2 * |S| ≤ (1 - 1 / 2 ^ 51) * |S| :=
      mul_le_mul_of_nonneg_right (by norm_num) aS.le
    have h3 : (1 : ℝ) / 2 ^ 62 ≤ 1 / 2 * (|s| / 2) / 1 * 2 := by
      have e : (1 : ℝ) / 2 * (|s| / 2) / 1 * 2 = |s| / 2 := by ring
      rw [e]
      refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by norm_num))
      norm_num
    have h4 : (1 : ℝ) / 2 * (|s| / 2) / 1 * 2 ≤ (1 - 1 / 2 ^ 51) * |S| := by
      have e : (1 : ℝ) / 2 * (|s| / 2) / 1 * 2 = |s| / 2 := by ring
      have h5 : |s| / 2 ≤ (1 - 1 / 2 ^ 51) * |S| := by
        have h6 : (1 - 1 / 2 ^ 51) * (999 / 1000 * |s|) ≤ (1 - 1 / 2 ^ 51) * |S| :=
          mul_le_mul_of_nonneg_left Slo (by norm_num)
        have h7 : (1 : ℝ) / 2 ≤ (1 - 1 / 2 ^ 51) * (999 / 1000) := by norm_num
        have := mul_le_mul_of_nonneg_right h7 as.le
        linarith only [this, h6]
      rw [e]; exact h5
    exact h3.trans (h4.trans Nlo)
  · have h2 : (1 + 1 / 2 ^ 51) * |S| ≤ (1 + 1 / 2 ^ 51) * (1001 / 1000 * |s|) :=
      mul_le_mul_of_nonneg_left Shi (by norm_num)
    have h3 : (1 + 1 / 2 ^ 51) * (1001 / 1000 * |s|) ≤ 2 * 1 := by
      rw [← mul_assoc]; exact mul_le_mul (by norm_num) h1 as.le (by norm_num)
    linarith only [Nhi, h2, h3]
  · refine be.trans ?_
    have h2 : (1 : ℝ) / 2 * |S| ≤ |val N| :=
      le_trans (mul_le_mul_of_nonneg_right (by norm_num) aS.le) Nlo
    have h3 : |S| / 2 ^ 50 = 1 / 2 * |S| / 2 ^ 49 := by ring
    have h4 : |val N| / 2 ^ 49 ≤ |val N| / 2 ^ 45 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
    rw [h3]; exact (div_le_div_of_nonneg_right h2 (by norm_num)).trans h4
  · have e : val N + val se - s = (val se - (S - val N)) + (S - s) := by ring
    have h2 := abs_add_le (val se - (S - val N)) (S - s)
    rw [e]
    have h3 : |S| ≤ 1001 / 1000 * |s| := Shi
    have h4 : 1 / 2 ^ 101 * |S| + 336 / 2 ^ 69 * |s| ≤ |s| / 2 ^ 59 := by
      have h5 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 101)
      have h6 : (1 : ℝ) / 2 ^ 101 * (1001 / 1000) + 336 / 2 ^ 69 ≤ 1 / 2 ^ 59 := by norm_num
      have := mul_le_mul_of_nonneg_right h6 as.le
      linarith only [this, h5]
    linarith only [h2, h4, ee, he]

/-- A grid value times a power of two, the product away from the subnormals. -/
theorem tq_grid {v : ℝ} {k : ℤ} (hg : OnGrid v) (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v * 2 ^ k|) :
    OnGrid (v * 2 ^ k) := by
  obtain ⟨n, e, hv, hn, -⟩ := hg
  have e2 : v * 2 ^ k = n * 2 ^ (e + k) := by
    rw [hv, mul_assoc, ← zpow_add₀ (by norm_num)]
  rw [e2] at h ⊢
  refine onGrid_of_int _ _ hn ?_
  by_contra c
  have h1 : (|n| : ℝ) ≤ 2 ^ (53 : ℤ) := by
    have h0 : |n| ≤ 2 ^ 53 := by omega
    exact_mod_cast h0
  have h2 : (2 : ℝ) ^ (e + k) ≤ 2 ^ (-1075 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [abs_mul, abs_of_pos (two_zpow_pos _)] at h
  have h3 := h.trans (mul_le_mul h1 h2 (two_zpow_pos _).le (two_zpow_pos _).le)
  rw [← zpow_add₀ (by norm_num), zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at h3
  omega

/-- A product by a power of two is exact when it is a grid point, up to the largest finite value. -/
theorem tq_scale (m : Mode) {y K : Binary64} {k : ℤ} (fy : Fin64 y) (fK : Fin64 K) (vK : val K = 2 ^ k)
    (hg : OnGrid (val y * 2 ^ k)) (h : |val y * 2 ^ k| < 2 ^ (1024 : ℤ)) :
    Fin64 (ExecFloat.Binary.mul y K m) ∧ val (ExecFloat.Binary.mul y K m) = val y * 2 ^ k := by
  have hmax : |val y * val K| ≤ (FloatLib.Floats.Formats.BinaryInterchange.Model.posMaxFinite fmt).toReal := by
    rw [posMax_eq, vK]
    obtain ⟨n, e, hv, hn, -⟩ := hg
    rw [hv] at h ⊢
    have pe := two_zpow_pos e
    have pT := two_zpow_pos (971 : ℤ)
    rw [abs_mul, abs_of_pos pe] at h ⊢
    have hn' : |(n : ℝ)| ≤ 9007199254740991 := by
      have : |n| ≤ 9007199254740991 := by
        have : (2 : ℤ) ^ 53 = 9007199254740992 := by norm_num
        omega
      exact_mod_cast this
    rcases le_or_gt e 971 with he | he
    · exact mul_le_mul hn' (zpow_le_zpow_right₀ (by norm_num) he) pe.le (by norm_num)
    · have e2 : (2 : ℝ) ^ (972 : ℤ) = 2 * 2 ^ (971 : ℤ) := by
        rw [← zpow_one_add₀ (by norm_num)]; norm_num
      have e3 : (2 : ℝ) ^ e = 2 ^ (e - 972) * 2 ^ (972 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; ring
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = e - 972 := ⟨(e - 972).toNat, by omega⟩
      have e4 : (2 : ℝ) ^ (e - 972) = 2 ^ d := by rw [← hd, zpow_natCast]
      have h52 : |(n : ℝ)| * 2 ^ d < 2 ^ 52 := by
        have e5 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 52 * 2 ^ (972 : ℤ) := by
          rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num)]; norm_num
        rw [e3, e4, ← mul_assoc, e5] at h
        exact lt_of_mul_lt_mul_right h (two_zpow_pos _).le
      have h53 : |n| * 2 ^ d < 2 ^ 52 := by exact_mod_cast h52
      have h54 : |n| * 2 ^ d ≤ 4503599627370495 := by
        have : (2 : ℤ) ^ 52 = 4503599627370496 := by norm_num
        omega
      have h55 : |(n : ℝ)| * 2 ^ d ≤ 4503599627370495 := by exact_mod_cast h54
      rw [e3, e4, ← mul_assoc, e2]
      refine (mul_le_mul_of_nonneg_right h55 (by positivity)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) pT.le
  have key : Fin64 (ExecFloat.Binary.mul y K m) ∧
      val (ExecFloat.Binary.mul y K m) =
        FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt (val y * val K) m := by
    unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
    rw [ExecFloat.Binary.toModel_mul]
    exact FloatLib.Floats.Formats.BinaryInterchange.Model.mul_finite_roundAt fmt_ieee fy fK hmax
  refine ⟨key.1, ?_⟩
  rw [key.2, vK]
  exact roundAtM_of_onGrid m hg

end Mathri.Special.F64
