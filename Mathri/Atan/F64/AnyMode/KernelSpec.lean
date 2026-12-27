/-
**The kernel of the arctangent family, in every rounding mode** (`amK_spec`): for a double-double
`qh + ql` with `2^-500 ≤ qh < 255` and `|ql| ≤ qh/2^48`, `h + l` is within `2^-63` of
`arctan (qh + ql)`, relatively.
-/
module

public import Mathri.Atan.F64.AnyMode.Kernel
public import Mathri.Atan.F64.AnyMode.KernelErr
import Mathri.Atan.F64.AnyMode.KernelRed
import Mathri.Atan.F64.AnyMode.KernelTab
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.XTab
import Mathri.Atan.F64.CoreW
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The operations in the mode `m`, with the errors of `Mathri.Atan.amk_red` -/

theorem am_weaken {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) :
    |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h1 : 2 * η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  have e : 2 * u * |z| = |z| / 2 ^ 52 := by rw [u_eq]; ring
  rw [e] at h
  exact h.trans (add_le_add le_rfl h1)

theorem am_mulM (m : Mode) {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hAB : A * B ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤
        |val a * val b| / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.mul a b m)| ≤ 2 * (A * B) + 1 := by
  obtain ⟨f, e, g⟩ := rm_mul m ha hb hA hB hAB
  exact ⟨f, am_weaken e, g⟩

theorem am_addM (m : Mode) {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤
        |val a + val b| / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.add a b m)| ≤ 2 * (A + B) + 1 := by
  obtain ⟨f, e, g⟩ := rm_add m ha hb hA hB hAB
  exact ⟨f, am_weaken e, g⟩

theorem am_fmaM (m : Mode) {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b)
    (hc : Fin64 c) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C)
    (hAB : A * B + C ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        |val a * val b + val c| / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.fma a b c m)| ≤ 2 * (A * B + C) + 1 := by
  obtain ⟨f, e, g⟩ := rm_fma m ha hb hc hA hB hC hAB
  exact ⟨f, am_weaken e, g⟩

/-- A positive binary64 from `2^-500` up is a normal word. -/
theorem am_word {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 500 ≤ val x) :
    2 ^ 52 ≤ (bits64 x).toNat ∧ val x = wordAbs (bits64 x).toNat := by
  have hw := toNatBits_lt64 x
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have h1 := abs_val_lt_of_word (x := x) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 500 := by norm_num
    exact absurd ((le_abs_self (val x)).trans_lt (h1.trans h2)) (not_lt.2 h0)
  have hv := val_word fx hn
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    rw [ite_eq_right hc] at hv
    have := wordAbs_pos (ExecFloat.Binary.toNatBits x % 2 ^ 63)
    have : (0 : ℝ) < 1 / 2 ^ 500 := by positivity
    linarith only [hv, this, h0, ‹0 < wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)›]
  rw [Nat.mod_eq_of_lt hs] at hv hn
  rw [sp64_bits]
  exact ⟨hn, by rw [hv, ite_eq_left hs, one_mul]⟩

private theorem am_wordTay : wordAbs wTay2 = 129 / 32768 := by
  unfold wordAbs wTay2; norm_num

/-- `1 - v` is a binary64 value for a binary64 value `1 ≤ v ≤ 2^17`. -/
private theorem am_onGrid_one_sub {v : ℝ} (hv : OnGrid v) (h1 : 1 ≤ v) (h2 : v ≤ 2 ^ 17) :
    OnGrid (1 - v) := by
  have hv0 : 0 < v := by linarith only [h1]
  obtain ⟨E, hE1, hE2⟩ := exists_binade hv0.ne'
  rw [abs_of_pos hv0] at hE1 hE2
  have hE0 : 0 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_zero] at this
    linarith only [this, hE2, h1]
  have hE17 : E ≤ 17 := by
    by_contra hc
    have : (2 : ℝ) ^ (18 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, hE1, h2]
  obtain ⟨n, hn⟩ := exists_int_of_le hv E (by rwa [abs_of_pos hv0])
  have hm : IsMul (E - 52) (1 - v) := IsMul.sub (IsMul.one (by omega)) ⟨n, hn⟩
  refine onGrid_isMul (by omega) hm (B := v - 1) (by rw [abs_sub_comm, abs_of_nonneg (by
    linarith only [h1])]) ?_
  rw [show E - 52 + 53 = E + 1 by ring]
  linarith only [hE2]

/-- The polynomial in the mode `m`. -/
theorem amP_spec (m : Mode) {S : Binary64} {z : ℝ} (fS : Fin64 S) (hz : |z| ≤ 1 / 250)
    (eS : |val S - z * z| ≤ |z * z| / 2 ^ 52 + 1 / 2 ^ 1000) :
    Fin64 (amP m S) ∧ |val (amP m S) - amPe (z * z)| ≤ 1 / 2 ^ 51 ∧
      |val (amP m S)| ≤ 35 / 100 := by
  have hI := F64.CR.FastData.inst
  obtain ⟨f3, hc3⟩ := hI.c3
  obtain ⟨f5, hc5⟩ := hI.c5
  obtain ⟨f7, hc7⟩ := hI.c7
  obtain ⟨f9, hc9⟩ := hI.c9
  have c1 : ∀ {c d : ℝ}, |c - d| ≤ 1 / 2 ^ 55 → |d| ≤ 1 / 3 → |c| ≤ 1 := fun h h' => by
    have := abs_sub_abs_le_abs_sub _ _ |>.trans h
    linarith only [this, h']
  have b3 := c1 hc3 (by norm_num); have b5 := c1 hc5 (by norm_num)
  have b7 := c1 hc7 (by norm_num); have b9 := c1 hc9 (by norm_num)
  have bS : |val S| ≤ 1 := by
    have zz : |z * z| ≤ 1 / 250 * (1 / 250) := am_mul hz hz
    have := am_size eS zz
    exact this.trans (by norm_num)
  unfold amP
  obtain ⟨fS2, eS2, bS2⟩ := am_mulM m fS fS bS bS (by norm_num)
  obtain ⟨f97, e9, b97⟩ := am_fmaM m fS f9 f7 bS b9 b7 (by norm_num)
  obtain ⟨f53, e5, b53⟩ := am_fmaM m fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fP, eP, -⟩ := am_fmaM m fS2 f97 f53 bS2 b97 b53 (by norm_num)
  obtain ⟨h1, h2, -⟩ := amk_poly hz hc3 hc5 hc7 hc9 eS eS2 e9 e5 eP
  exact ⟨fP, h1, h2⟩

/-- **The Taylor branch.** -/
private theorem amKT_spec (m : Mode) {qh ql : Binary64} (fqh : Fin64 qh) (fql : Fin64 ql)
    (h0 : 1 / 2 ^ 500 ≤ val qh) (h1 : val qh ≤ 129 / 32768) (hl : |val ql| ≤ val qh / 2 ^ 48) :
    Fin64 (amKT m qh ql).1 ∧ Fin64 (amKT m qh ql).2 ∧
      |val (amKT m qh ql).1 + val (amKT m qh ql).2 - arctan (val qh + val ql)| ≤
        arctan (val qh + val ql) / 2 ^ 63 ∧
      |val (amKT m qh ql).2| ≤ arctan (val qh + val ql) / 2 ^ 16 := by
  have hq : 0 < val qh := lt_of_lt_of_le (by positivity) h0
  have bq : |val qh| ≤ 1 := by rw [abs_of_pos hq]; linarith only [h1]
  have bl : |val ql| ≤ 1 := by linarith only [hl, h1, hq]
  have hz : |val qh| ≤ 1 / 250 := by rw [abs_of_pos hq]; linarith only [h1]
  unfold amKT
  obtain ⟨fS, eS, bS⟩ := am_mulM m fqh fqh bq bq (by norm_num)
  obtain ⟨fT, eT, bT⟩ := am_mulM m fqh fS bq bS (by norm_num)
  obtain ⟨fP, hP, hPb⟩ := amP_spec m fS hz eS
  have nS := neg_fin fS
  have bnS : |val (-ExecFloat.Binary.mul qh qh m)| ≤ 2 * (1 * 1) + 1 := by
    rw [val_neg fS, abs_neg]; exact bS
  obtain ⟨fv, ev, bv⟩ := am_fmaM m nS fql fql bnS bl bl (by norm_num)
  rw [val_neg fS] at ev
  have bP : |val (amP m (ExecFloat.Binary.mul qh qh m))| ≤ 1 := hPb.trans (by norm_num)
  obtain ⟨fL, eL, -⟩ := am_fmaM m fT fP fv bT bP bv (by norm_num)
  have h := amk_taylor h0 h1 hl eS eT hP hPb ev eL
  have A := (abs_nonneg _).trans h.2
  exact ⟨fqh, fL, h.1.trans (by linarith only [A]), h.2⟩

/-- **The table branch.** -/
private theorem amKB_spec (m : Mode) {qh ql t th tl : Binary64} (fqh : Fin64 qh) (fql : Fin64 ql)
    (ft : Fin64 t) (fth : Fin64 th) (ftl : Fin64 tl) (hq0 : 129 / 32768 ≤ val qh)
    (hq1 : val qh < 255) (hl : |val ql| ≤ val qh / 2 ^ 48) (hQt : |val qh - val t| ≤ val qh / 2 ^ 7)
    (hg : OnGrid (val qh - val t)) (ht0 : 1 / 256 < val t) (ht1 : val t ≤ 256)
    (hTab : |val th + val tl - arctan (val t)| ≤ arctan (val t) / 2 ^ 100)
    (hTl : |val tl| ≤ val th / 2 ^ 52) :
    Fin64 (amKB m qh ql t th tl).1 ∧ Fin64 (amKB m qh ql t th tl).2 ∧
      |val (amKB m qh ql t th tl).1 + val (amKB m qh ql t th tl).2 - arctan (val qh + val ql)| ≤
        arctan (val qh + val ql) / 2 ^ 63 ∧
      |val (amKB m qh ql t th tl).2| ≤ arctan (val qh + val ql) / 2 ^ 16 := by
  have hq : 0 < val qh := by linarith only [hq0]
  have htp : 0 < val t := by linarith only [ht0]
  obtain ⟨f1, v1⟩ := wOne64_spec
  have b1 : |val (d64 wOne64)| ≤ 1 := by rw [v1]; norm_num
  have bq : |val qh| ≤ 255 := by rw [abs_of_pos hq]; exact hq1.le
  have bt : |val t| ≤ 256 := by rw [abs_of_pos htp]; exact ht1
  have bql : |val ql| ≤ 1 := by linarith only [hl, hq1]
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold amKB
  dsimp only
  -- `n`, exact
  obtain ⟨fn, vn⟩ := subM_exact m fqh ft
    (((abs_sub _ _).trans (add_le_add bq bt)).trans (le_trans (by norm_num) big)) hg
  have bn : |val (ExecFloat.Binary.sub qh t m)| ≤ 2 := by
    rw [vn]; exact hQt.trans (by linarith only [hq1])
  -- `dh`
  obtain ⟨fdh, edh, -⟩ := am_fmaM m fqh ft f1 bq bt b1 (by norm_num)
  have qt0 : 0 ≤ val qh * val t := (mul_pos hq htp).le
  have qt1 : val qh * val t + 1 ≤ 2 ^ 17 := by
    have := mul_le_mul hq1.le ht1 htp.le (by norm_num)
    linarith only [this]
  have vdh := (fmaM_val m fqh ft f1 (by
    rw [v1, abs_of_nonneg (by linarith only [qt0])]
    exact qt1.trans (le_trans (by norm_num) big))).2
  have g17 : OnGrid ((2 : ℝ) ^ 17) := by
    simpa using onGrid_of_int 1 17 (by norm_num) (by norm_num)
  have dhB := roundAtM_between m onGrid_one g17 (z := val qh * val t + 1)
    (by linarith only [qt0]) qt1
  rw [v1] at vdh edh
  rw [← vdh] at dhB
  generalize ExecFloat.Binary.fma qh t (d64 wOne64) m = dh at *
  have bdh : |val dh| ≤ 2 ^ 17 := by
    rw [abs_of_nonneg (by linarith only [dhB.1])]; exact dhB.2
  -- `1 - dh`, exact
  obtain ⟨fom, vom⟩ := subM_exact m f1 fdh
    (((abs_sub _ _).trans (add_le_add b1 bdh)).trans (le_trans (by norm_num) big))
    (by rw [v1]; exact am_onGrid_one_sub (onGrid_val fdh) dhB.1 dhB.2)
  rw [v1] at vom
  have bom : |val (ExecFloat.Binary.sub (d64 wOne64) dh m)| ≤ 2 ^ 17 := by
    rw [vom, abs_le]; constructor <;> linarith only [dhB.1, dhB.2]
  generalize ExecFloat.Binary.sub (d64 wOne64) dh m = om at *
  obtain ⟨fc, ec, bc⟩ := am_fmaM m fqh ft fom bq bt bom (by norm_num)
  rw [vom] at ec
  generalize ExecFloat.Binary.fma qh t om m = c at *
  obtain ⟨fdl, edl, bdl⟩ := am_fmaM m fql ft fc bql bt bc (by norm_num)
  generalize ExecFloat.Binary.fma ql t c m = dl at *
  -- `R` and `zh`
  have dh0 : val dh ≠ 0 := by have := dhB.1; positivity
  have b1dh : |val (d64 wOne64) / val dh| ≤ 1 := by
    rw [v1, abs_of_nonneg (by have := dhB.1; positivity), div_le_one (by linarith only [dhB.1])]
    exact dhB.1
  obtain ⟨fR, eR⟩ := divM_err m f1 fdh dh0 (b1dh.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have eR' := am_weaken eR
  have bR : |val (ExecFloat.Binary.div (d64 wOne64) dh m)| ≤ 2 := by
    have := am_size eR' b1dh
    exact this.trans (by norm_num)
  rw [v1] at eR'
  generalize ExecFloat.Binary.div (d64 wOne64) dh m = R at *
  obtain ⟨fz, ez, bz⟩ := am_mulM m fn fR bn bR (by norm_num)
  rw [vn] at ez
  generalize ExecFloat.Binary.mul (ExecFloat.Binary.sub qh t m) R m = zh at *
  -- the residual
  have fnz := neg_fin fz
  have bnz : |val (-zh)| ≤ 2 * (2 * 2) + 1 := by rw [val_neg fz, abs_neg]; exact bz
  obtain ⟨fr1, e1, br1⟩ := am_fmaM m fnz fdh fn bnz bdh bn (by norm_num)
  rw [val_neg fz, vn] at e1
  generalize ExecFloat.Binary.fma (-zh) dh (ExecFloat.Binary.sub qh t m) m = r1 at *
  obtain ⟨fr1', e1', br1'⟩ := am_addM m fr1 fql br1 bql (by norm_num)
  generalize ExecFloat.Binary.add r1 ql m = r1' at *
  obtain ⟨fres, eres, bres⟩ := am_fmaM m fnz fdl fr1' bnz bdl br1' (by norm_num)
  rw [val_neg fz] at eres
  generalize ExecFloat.Binary.fma (-zh) dl r1' m = res at *
  obtain ⟨hz, hHz, hzz⟩ := amk_red hq0 hq1 hQt ht0 ht1 hl edh ec edl eR' ez e1 e1' eres
  obtain ⟨th0, -, zhth, zh127, -, -⟩ := Mathri.Atan.kx_pre hq0 hQt hTab hTl hz
  have bzh : |val zh| ≤ 1 := zh127.trans (by norm_num)
  have zh250 : |val zh| ≤ 1 / 250 := by
    have h := (Mathri.Atan.kx_Hb (by linarith only [hq0]) hQt).2
    have := abs_sub_abs_le_abs_sub (val zh) ((val qh - val t) / (1 + val qh * val t))
    refine le_trans (b := 51 / 100 / 2 ^ 7 * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 200) ?_ (by norm_num)
    linarith only [this, hz, h]
  -- `S`, `T`, `P`
  obtain ⟨fS, eS, bS⟩ := am_mulM m fz fz bzh bzh (by norm_num)
  obtain ⟨fT, eT, bT⟩ := am_mulM m fz fS bzh bS (by norm_num)
  obtain ⟨fP, hP, hPb⟩ := amP_spec m fS zh250 eS
  -- Fast2Sum
  have tha : |val th| ≤ 2 := by
    have h1 := abs_le.1 hTab
    have h2 := abs_le.1 hTl
    have At : arctan (val t) ≤ 8 / 5 := by
      have := arctan_lt_pi_div_two (val t); linarith only [this, pi_lt_d2]
    have At0 : 0 ≤ arctan (val t) := arctan_nonneg.2 htp.le
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, At, At0]
  have thp : 0 < val th := lt_of_lt_of_le (by positivity) th0
  obtain ⟨fs, es0, bs⟩ := am_addM m fth fz tha bzh (by norm_num)
  have vs := (addM_spec m fth fz (((abs_add_le _ _).trans (add_le_add tha bzh)).trans
    (le_trans (by norm_num) big))).2
  have gts : OnGrid (val th - val (ExecFloat.Binary.add th zh m)) := by
    rw [vs]
    refine f2s_first_onGrid m (onGrid_val fth) (onGrid_val fz) ?_ ?_
    · rw [abs_of_pos thp]; linarith only [zhth, thp]
    · rw [abs_of_pos thp]; exact le_trans (by norm_num) th0
  generalize ExecFloat.Binary.add th zh m = s at *
  obtain ⟨fes, ves⟩ := subM_exact m fth fs
    (((abs_sub _ _).trans (add_le_add tha bs)).trans (le_trans (by norm_num) big)) gts
  have bes : |val (ExecFloat.Binary.sub th s m)| ≤ 10 := by
    rw [ves]; exact ((abs_sub _ _).trans (add_le_add tha bs)).trans (by norm_num)
  generalize ExecFloat.Binary.sub th s m = es at *
  obtain ⟨fe, ee, be⟩ := am_addM m fes fz bes bzh (by norm_num)
  have btl : |val tl| ≤ 1 := by
    have := (abs_le.1 tha).2
    exact hTl.trans (by linarith only [this])
  have bres' : |val res| ≤ 2 ^ 30 := bres.trans (by norm_num)
  obtain ⟨fr, er, br⟩ := am_fmaM m fR fres ftl bR bres' btl (by norm_num)
  generalize ExecFloat.Binary.fma R res tl m = r at *
  have bP : |val (amP m (ExecFloat.Binary.mul zh zh m))| ≤ 1 := hPb.trans (by norm_num)
  obtain ⟨fr2, er2, br2⟩ := am_fmaM m fT fP fr bT bP br (by norm_num)
  obtain ⟨fL, eL, -⟩ := am_addM m fr2 fe br2 be (by norm_num)
  have h := amk_tail hq0 hQt ht0 hl hTab hTl hz hHz hzz eS eT hP hPb er er2 es0 ves ee eL
  exact ⟨fs, fL, h.1, h.2⟩

/-- **The kernel** `amK`: `h + l` within `2^-63` of `arctan (qh + ql)`, in every rounding mode. -/
theorem amK_spec (m : Mode) {qh ql : Binary64} (fqh : Fin64 qh) (fql : Fin64 ql)
    (h0 : 1 / 2 ^ 500 ≤ val qh) (h1 : val qh < 255) (hl : |val ql| ≤ val qh / 2 ^ 48) :
    Fin64 (amK m qh ql).1 ∧ Fin64 (amK m qh ql).2 ∧
      |val (amK m qh ql).1 + val (amK m qh ql).2 - arctan (val qh + val ql)| ≤
        arctan (val qh + val ql) / 2 ^ 63 ∧
      |val (amK m qh ql).2| ≤ arctan (val qh + val ql) / 2 ^ 16 := by
  obtain ⟨hn, hv⟩ := am_word fqh h0
  unfold amK
  by_cases hb : (bits64 qh).toNat < wTay2
  · rw [ite_eq_left hb]
    refine amKT_spec m fqh fql h0 ?_ hl
    rw [hv, ← am_wordTay]; exact (wordAbs_lt hn hb).le
  · rw [ite_eq_right hb]
    have hq0 : 129 / 32768 ≤ val qh := by
      rw [hv, ← am_wordTay]; exact sp64_le (by unfold wTay2; norm_num) (not_lt.1 hb)
    have hb1 : (bits64 qh).toNat < wX255 := by
      by_contra hc
      have := sp64_le (a := wX255) (by unfold wX255; norm_num) (not_lt.1 hc)
      rw [wordAbs_wX255, ← hv] at this
      linarith only [this, h1]
    obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, -, -⟩ :=
      a64TWX_spec fqh (le_trans (by norm_num) hq0) hb hb1
    obtain ⟨fTh, fTl, -, hTl, hTab⟩ := a64X_tab hk
    have eH : a64Tab F64.XData.Th ((a64TW qh - BitVec.ofNat 64 wT02) >>> 46) =
        d64 (F64.XData.Th.getD k 0).toNat := hidx _ a64X_lenH
    have eL : a64Tab F64.XData.Tl ((a64TW qh - BitVec.ofNat 64 wT02) >>> 46) =
        d64 (F64.XData.Tl.getD k 0).toNat := hidx _ a64X_lenL
    dsimp only
    rw [eH, eL]
    rw [← htv] at hQt hg ht0 ht1 hTab
    exact amKB_spec m fqh fql ft fTh fTl hq0 h1 hl hQt hg ht0 ht1 hTab hTl

end Mathri.Atan
