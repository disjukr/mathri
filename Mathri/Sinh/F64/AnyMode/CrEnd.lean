/-
The endings of the kernel paths of `Mathri.Sinh.chaCR` and `Mathri.Sinh.shaCR`:

* `mid_real`, `mid_fl`: a double-double of `A + B·D` (`D` of either sign) within `1.25·2^-61` of the
  sum of the two high words;
* `cr_end`, `ker_end`: the rounding test with the width `1.5·2^-61` of that sum, scaled.
-/
module

public import Mathri.Sinh.F64.AnyMode.CrKer
import Mathri.Sinh.F64.AnyMode.CoshErr
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (E64eWords Ef64Inst acKer)
open Mathri.Expm1 (zwF zw_spec mul_powW powW powW_spec isRound_fin)

set_option exponentiation.threshold 2000

/-! ## The real bounds -/

/-- **The double-double of the two kernels**: `h = th + th2·D` rounded, `e = (th - h) + th2·D`,
`f = fl2·D + fl`, `l = f + e`, for `D` of either sign with `th2·|D| ≤ th`. -/
theorem mid_real {th fl th2 fl2 D A B h e f l : ℝ} (h1 : 1 ≤ th) (h2 : th ≤ 2)
    (h1' : 1 ≤ th2) (hfl : |fl| ≤ th / 2 ^ 12) (hfl2 : |fl2| ≤ th2 / 2 ^ 12)
    (hA : |th + fl - A| ≤ 13 * th / 2 ^ 65) (hB : |th2 + fl2 - B| ≤ 13 * th2 / 2 ^ 65)
    (hNth : th2 * |D| ≤ th)
    (hh : |h - (th + th2 * D)| ≤ 1 / 4503599627370496 * |th + th2 * D| + 1 / 2 ^ 199)
    (he : |e - ((th - h) + th2 * D)| ≤ 1 / 4503599627370496 * |(th - h) + th2 * D| + 1 / 2 ^ 199)
    (hf : |f - (fl2 * D + fl)| ≤ 1 / 4503599627370496 * |fl2 * D + fl| + 1 / 2 ^ 199)
    (hl : |l - (f + e)| ≤ 1 / 4503599627370496 * |f + e| + 1 / 2 ^ 199) :
    |h + l - (A + B * D)| ≤ 5 / 4 * (th + th2 * |D|) / 2 ^ 61 ∧
      |l| ≤ 9 / 8 * (th + th2 * |D|) / 2 ^ 12 ∧ |h| ≤ 5 ∧ |l| ≤ 1 := by
  set c := th + th2 * |D| with hc
  have hN0 : 0 ≤ th2 * |D| := mul_nonneg (by linarith only [h1']) (abs_nonneg _)
  have c1 : 1 ≤ c := by linarith only [hc, h1, hN0]
  have c4 : c ≤ 4 := by linarith only [hc, hNth, h2]
  have eD : |th2 * D| = th2 * |D| := by rw [abs_mul, abs_of_pos (by linarith only [h1'])]
  have hS : |th + th2 * D| ≤ c :=
    (abs_add_le _ _).trans (by rw [eD, abs_of_pos (by linarith only [h1])])
  have dh : |h - (th + th2 * D)| ≤ c / 2 ^ 52 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hh, this]
  have hz : |(th - h) + th2 * D| ≤ c / 2 ^ 52 + 1 / 2 ^ 199 := by
    rw [show (th - h) + th2 * D = -(h - (th + th2 * D)) by ring, abs_neg]; exact dh
  have de : |e - ((th - h) + th2 * D)| ≤ c / 2 ^ 90 := by
    have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [he, this, c1]
  have hfD : |fl2 * D| ≤ th2 * |D| / 2 ^ 12 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hfl2 (abs_nonneg D)
    linarith only [this]
  have hfs : |fl2 * D + fl| ≤ c / 2 ^ 12 :=
    (abs_add_le _ _).trans (by linarith only [hfD, hfl, hc])
  have df : |f - (fl2 * D + fl)| ≤ c / 2 ^ 64 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hfs (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hf, this]
  have hfe : |f + e| ≤ c / 2 ^ 12 + c / 2 ^ 50 := by
    have a1 := abs_le_of_sub df
    have a2 := abs_le_of_sub de
    exact (abs_add_le _ _).trans (by linarith only [a1, a2, hfs, hz, c1])
  have dl : |l - (f + e)| ≤ c / 2 ^ 64 + c / 2 ^ 90 := by
    have := mul_le_mul_of_nonneg_left hfe (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hl, this, c1]
  have hla : |l| ≤ 9 / 8 * c / 2 ^ 12 := by
    have := abs_le_of_sub dl; linarith only [this, hfe, c1]
  have hBD : |D * (th2 + fl2 - B)| ≤ 13 * (th2 * |D|) / 2 ^ 65 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hB (abs_nonneg D)
    linarith only [this]
  have e1 : h + l - (A + B * D) = (l - (f + e)) + (f - (fl2 * D + fl)) +
      (e - ((th - h) + th2 * D)) + (th + fl - A) + D * (th2 + fl2 - B) := by ring
  refine ⟨?_, hla, ?_, hla.trans (by linarith only [c4])⟩
  · rw [e1]
    have a1 := abs_add_le ((l - (f + e)) + (f - (fl2 * D + fl)) + (e - ((th - h) + th2 * D)) +
      (th + fl - A)) (D * (th2 + fl2 - B))
    have a2 := abs_add4 (l - (f + e)) (f - (fl2 * D + fl)) (e - ((th - h) + th2 * D))
      (th + fl - A)
    have a3 : |th + fl - A| + |D * (th2 + fl2 - B)| ≤ 13 * c / 2 ^ 65 := by
      linarith only [hA, hBD, hc]
    linarith only [a1, a2, a3, dl, df, de, c1]
  · have := abs_le_of_sub dh
    linarith only [this, hS, c4]

/-! ## The ending -/

private theorem wChW_spec : Fin64 (d64 wChW) ∧ val (d64 wChW) = 3 / 2 ^ 62 := by
  obtain ⟨f, v⟩ := of_decodes (w := wChW) (q := 3 / 2 ^ 62) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- The width of a kernel path, from a rounding `c'` of `c`. -/
theorem width_ker (m : Mode) {c' : Binary64} {c : ℝ} (fc : Fin64 c') (c1 : 1 ≤ c) (c4 : c ≤ 4)
    (hc : |val c' - c| ≤ c / 2 ^ 51) :
    Fin64 (ExecFloat.Binary.mul c' (d64 wChW) m) ∧
      |val (ExecFloat.Binary.mul c' (d64 wChW) m)| ≤ 1 ∧
      ∀ δ L : ℝ, δ ≤ 5 / 4 * c / 2 ^ 61 → L ≤ 9 / 8 * c / 2 ^ 12 →
        δ + (L + val (ExecFloat.Binary.mul c' (d64 wChW) m)) / 2 ^ 52 + 1 / 2 ^ 1000 ≤
          val (ExecFloat.Binary.mul c' (d64 wChW) m) := by
  obtain ⟨fw, vw⟩ := wChW_spec
  have hc' := abs_le.1 hc
  have b : |val c'| ≤ 5 := by
    rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2, c1, c4]
  have bw : |val (d64 wChW)| ≤ 1 := by rw [vw]; norm_num
  obtain ⟨g, e, bg⟩ := rm_mul m fc fw b bw (by norm_num)
  have e' := abs_le.1 (weakM e)
  have p0 : 0 ≤ val c' * val (d64 wChW) := by
    rw [vw]; exact mul_nonneg (by linarith only [hc'.1, c1]) (by norm_num)
  rw [abs_of_nonneg p0, vw] at e'
  set w := val (ExecFloat.Binary.mul c' (d64 wChW) m)
  have w1 : 149 / 100 * c / 2 ^ 61 ≤ w := by linarith only [e'.1, hc'.1, c1]
  have w2 : w ≤ 151 / 100 * c / 2 ^ 61 := by linarith only [e'.2, hc'.2, c1]
  refine ⟨g, ?_, fun δ L hδ hL => by linarith only [hδ, hL, w1, w2, c1]⟩
  rw [abs_le]; constructor <;> linarith only [w1, w2, c1, c4]

/-- **The test, scaled by `2^k`**: NaN, or `v = V·2^k` rounded in the mode. -/
theorem cr_end (m : Mode) {s l w two : Binary64} {V δ v : ℝ} {k : ℤ} (fs : Fin64 s)
    (fl : Fin64 l) (fw : Fin64 w) (ft : Fin64 two) (vt : val two = 2 ^ k)
    (hk : -100 ≤ k) (hk2 : k ≤ 1020)
    (hs : |val s| ≤ 2 ^ 80) (hl : |val l| ≤ 2 ^ 80) (hw : |val w| ≤ 2 ^ 80)
    (hV : |val s + val l - V| ≤ δ) (hδ : δ + (|val l| + val w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val w)
    (hV1 : 1 / 16 ≤ |V|) (hV2 : |V| ≤ 8) (hv : v = V * 2 ^ k) :
    zwF m s l w (fun y => ExecFloat.Binary.mul y two m) = altNaN64 ∨
      IsRound m v (zwF m s l w (fun y => ExecFloat.Binary.mul y two m)) := by
  rcases zw_spec m (fun y => ExecFloat.Binary.mul y two m) fs fl fw hs hl hw hV hδ with
    h | ⟨y, e, fy, vy⟩
  · exact Or.inl h
  right
  rw [e]
  have g16 : OnGrid ((1 : ℝ) / 16) := by
    have := onGrid_of_int 1 (-4) (by norm_num) (by norm_num)
    rwa [show ((1 : ℤ) : ℝ) * 2 ^ (-4 : ℤ) = 1 / 16 by norm_num] at this
  have g8 : OnGrid (8 : ℝ) := by
    have := onGrid_of_int 1 3 (by norm_num) (by norm_num)
    rwa [show ((1 : ℤ) : ℝ) * 2 ^ (3 : ℤ) = 8 by norm_num] at this
  have hy1 : 1 / 16 ≤ |val y| := by
    rw [vy]
    rcases le_abs.1 hV1 with h | h
    · have := Model.roundAt_mono fmt h m
      rw [roundAtM_of_onGrid m g16] at this
      exact le_abs.2 (Or.inl this)
    · have := Model.roundAt_mono fmt (show V ≤ -(1 / 16) by linarith only [h]) m
      rw [roundAtM_of_onGrid m (onGrid_neg g16)] at this
      exact le_abs.2 (Or.inr (by linarith only [this]))
  have hy2 : |val y| ≤ 8 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hV2
    obtain ⟨a, b⟩ := roundAtM_between m (onGrid_neg g8) g8 h1 h2
    rw [vy]; exact abs_le.2 ⟨a, b⟩
  have hb : |val y * 2 ^ k| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, abs_of_pos (two_zpow_pos k)]
    refine (mul_le_mul hy2 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk2)
      (two_zpow_pos k).le (by norm_num)).trans ?_
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    norm_num
  obtain ⟨f, e'⟩ := mul_powW m fy ft vt hk
    (le_trans (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1 / 16) hy1) hb
  have hVk : (2 : ℝ) ^ (-900 : ℤ) ≤ |V * 2 ^ k| ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |V * 2 ^ k| := by
    have h : (2 : ℝ) ^ (-900 : ℤ) ≤ |V * 2 ^ k| := by
      rw [abs_mul, abs_of_pos (two_zpow_pos k)]
      have h1 : (2 : ℝ) ^ (-100 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk
      have h2 := mul_le_mul hV1 h1 (two_zpow_pos _).le (abs_nonneg _)
      refine le_trans ?_ h2
      rw [show (1 : ℝ) / 16 = 2 ^ (-4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact ⟨h, le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h⟩
  have b16 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V| := le_trans (by norm_num) hV1
  have hr := roundAtM_mul_two_zpow m k (v := V) b16 hVk.2
  refine isRound_fin f ?_ (by rw [hv]; exact hVk.1)
  rw [e', vy, hv, hr]

/-- `2^(ie - 1)` from the word. -/
theorem chaTwo_spec {sb : BitVec 64} {ie : ℤ}
    (hsc : (sb >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52)) (h1 : -2 ≤ ie) (h2 : ie ≤ 1021) :
    Fin64 (chaTwo sb) ∧ val (chaTwo sb) = 2 ^ (ie - 1) := by
  have e : chaTwo sb = powW (BitVec.ofInt 64 ((ie - 1) * 2 ^ 52)) := by
    unfold chaTwo powW
    have h : wChH = Mathri.Expm1.wOneM + BitVec.ofInt 64 (-(2 ^ 52)) := by
      unfold wChH Mathri.Expm1.wOneM; decide
    rw [hsc, h, BitVec.add_assoc, ← BitVec.ofInt_add,
      show -(2 ^ 52) + ie * 2 ^ 52 = (ie - 1) * 2 ^ 52 by ring]
  rw [e]
  exact powW_spec rfl (by omega) (by omega)

/-! ## The kernel paths -/

/-- `h` and `l` of the middle path, for `D` of either sign. -/
theorem mid_fl (m : Mode) {th fl th2 fl2 D N : Binary64} {σ A B c : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (fth : Fin64 th) (ffl : Fin64 fl) (_ffl2 : Fin64 fl2) (fD : Fin64 D)
    (_fN : Fin64 N) (t1 : 1 ≤ val th) (t2 : val th ≤ 2) (u1 : 1 ≤ val th2) (u2 : val th2 ≤ 2)
    (hfl : |val fl| ≤ val th / 2 ^ 12) (hfl2 : |val fl2| ≤ val th2 / 2 ^ 12)
    (hA : |val th + val fl - A| ≤ 13 * val th / 2 ^ 65)
    (hB : |val th2 + val fl2 - B| ≤ 13 * val th2 / 2 ^ 65) (hD0 : 0 < val D) (hD2 : val D ≤ 2)
    (vN : val N = val th2 * val D) (hN : val th2 * val D ≤ val th)
    (hc : c = val th + val th2 * val D)
    {Nσ fl2σ h f l : Binary64}
    {adde : Binary64 → Binary64} (gN : Fin64 Nσ) (vNσ : val Nσ = σ * val N)
    (g2 : Fin64 fl2σ) (v2 : val fl2σ = σ * val fl2)
    (gh : Fin64 h) (eh : |val h - (val th + val Nσ)| ≤
      1 / 4503599627370496 * |val th + val Nσ| + 1 / 2 ^ 199)
    (vh : val h = Model.roundAt fmt (val th + val Nσ) m)
    (hadd : ∀ d : Binary64, Fin64 d → |val d| ≤ 3 → Fin64 (adde d) ∧ |val (adde d) -
      (val d + val Nσ)| ≤ 1 / 4503599627370496 * |val d + val Nσ| + 1 / 2 ^ 199)
    (hf : f = ExecFloat.Binary.fma fl2σ D fl m)
    (hl : l = ExecFloat.Binary.add f (adde (ExecFloat.Binary.sub th h m)) m) :
    Fin64 l ∧ |val h + val l - (A + B * (σ * val D))| ≤ 5 / 4 * c / 2 ^ 61 ∧
      |val l| ≤ 9 / 8 * c / 2 ^ 12 ∧ |val h| ≤ 5 ∧ |val l| ≤ 1 := by
  have hN0 : 0 ≤ val N := by rw [vN]; exact mul_nonneg (by linarith only [u1]) hD0.le
  have hNle : val N ≤ val th := by rw [vN]; exact hN
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have bNσ : |val Nσ| ≤ 2 := by
    rw [vNσ, abs_mul, hσ1, one_mul, abs_of_nonneg hN0]; linarith only [hNle, t2]
  have hthb : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val th| :=
    by rw [abs_of_pos (by linarith only [t1])]; exact le_trans (by norm_num) t1
  have gd : OnGrid (val th - val h) := by
    rw [vh]
    exact f2s_first_onGrid m (onGrid_val fth) (onGrid_val gN)
      (by rw [vNσ, abs_mul, hσ1, one_mul, abs_of_nonneg hN0,
        abs_of_pos (by linarith only [t1])]; exact hNle) hthb
  have bth : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [t1])]; exact t2
  have s4 : |val th + val Nσ| ≤ 4 := (abs_add_le _ _).trans (by linarith only [bth, bNσ])
  have bd : |val th - val h| ≤ 3 := by
    have a := abs_le.1 (show |val h - (val th + val Nσ)| ≤ 1 by linarith only [eh, s4])
    have b := abs_le.1 bNσ
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]
  obtain ⟨fd, vd⟩ := subM_exact m fth gh (bd.trans (by norm_num)) gd
  obtain ⟨ge, ee'⟩ := hadd _ fd (by rw [vd]; exact bd)
  rw [vd] at ee'
  set e := adde (ExecFloat.Binary.sub th h m)
  have be : |val e| ≤ 11 := by
    have a := abs_le_of_sub ee'
    have b : |val th - val h + val Nσ| ≤ 5 := (abs_add_le _ _).trans (by linarith only [bd, bNσ])
    linarith only [a, b]
  have bfl : |val fl| ≤ 1 := hfl.trans (by linarith only [t2])
  have bfl2 : |val fl2σ| ≤ 1 := by
    rw [v2, abs_mul, hσ1, one_mul]; exact hfl2.trans (by linarith only [u2])
  have bD : |val D| ≤ 2 := by rw [abs_of_pos hD0]; exact hD2
  obtain ⟨gf, ef, bf⟩ := rm_fma m g2 fD ffl bfl2 bD bfl (by norm_num)
  rw [← hf] at gf ef bf
  have ef' := weakM ef
  obtain ⟨gl, el, -⟩ := rm_add m gf ge bf be (by norm_num)
  rw [← hl] at gl el
  have el' := weakM el
  have esign : ∀ y : ℝ, σ * y * val D = y * (σ * val D) := fun y => by ring
  have eN : val Nσ = val th2 * (σ * val D) := by rw [vNσ, vN]; ring
  have absD : |σ * val D| = val D := by rw [abs_mul, hσ1, one_mul, abs_of_pos hD0]
  rw [eN] at eh ee'
  rw [v2, esign] at ef'
  obtain ⟨r1, r2, r3, r4⟩ := mid_real (D := σ * val D) t1 t2 u1 hfl hfl2 hA hB
    (by rw [absD]; exact hN) eh ee' ef' el'
  rw [absD, ← hc] at r1 r2
  exact ⟨gl, r1, r2, r3, r4⟩

/-- **The middle path, tested**: `±(h, l)` for `v = σ·V·2^(ie - 1)`. -/
theorem ker_end (m : Mode) {s l c two : Binary64} {C V v : ℝ} {ie : ℤ} (fs : Fin64 s)
    (fl : Fin64 l) (fc : Fin64 c) (ft : Fin64 two) (vt : val two = 2 ^ (ie - 1)) (h1 : -2 ≤ ie)
    (h2 : ie ≤ 1021) (C1 : 1 ≤ C) (C4 : C ≤ 4) (hc : |val c - C| ≤ C / 2 ^ 51)
    (hs : |val s| ≤ 5) (hl : |val l| ≤ 9 / 8 * C / 2 ^ 12) (hl1 : |val l| ≤ 1)
    (hV : |val s + val l - V| ≤ 5 / 4 * C / 2 ^ 61) (hV1 : 1 / 16 ≤ |V|)
    (hv : v = V * 2 ^ (ie - 1)) :
    zwF m s l (ExecFloat.Binary.mul c (d64 wChW) m)
        (fun y => ExecFloat.Binary.mul y two m) = altNaN64 ∨
      IsRound m v (zwF m s l (ExecFloat.Binary.mul c (d64 wChW) m)
        (fun y => ExecFloat.Binary.mul y two m)) := by
  obtain ⟨fw, bw, hw⟩ := width_ker m fc C1 C4 hc
  have h80 : (8 : ℝ) ≤ 2 ^ 80 := by norm_num
  have hV8 : |V| ≤ 8 := by
    have a := abs_sub_abs_le_abs_sub V (val s + val l)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val s) (val l)
    linarith only [a, b, hV, hs, hl1, C4]
  exact cr_end m fs fl fw ft vt (by omega) (by omega)
    (hs.trans (le_trans (by norm_num) h80)) (hl1.trans (le_trans (by norm_num) h80))
    (bw.trans (le_trans (by norm_num) h80)) hV (hw _ _ le_rfl hl) hV1 hV8 hv

end Mathri.Sinh
