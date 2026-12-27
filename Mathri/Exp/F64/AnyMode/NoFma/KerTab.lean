/-
The table product of `Mathri.Exp.acKerNf` in any mode (`acnTT_spec`): `th + tl` within `2^-71` of the
product of the two double-doubles, `1 ≤ th ≤ 2`, `|tl| ≤ th/2^51`.
-/
module

public import Mathri.Exp.F64.AnyMode.NoFma.KerFn
public import Mathri.F64.Mode
public import Mathri.Exp2.F64.Kernel
import Mathri.Exp.F64.AnyMode.NoFma.KerErr
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The high part of `a` in `[1, 2]` times that of `b`, exact. -/
private theorem acnP_exact (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha1 : 1 ≤ val a)
    (ha2 : val a ≤ 2) (hb1 : 1 ≤ val b) (hb2 : val b ≤ 2) :
    Fin64 (hi a 27) ∧ Fin64 (hi b 26) ∧ OnGrid (val a - val (hi a 27)) ∧ OnGrid (val b - val (hi b 26)) ∧
      |val a - val (hi a 27)| ≤ 1 / 2 ^ 24 ∧ |val b - val (hi b 26)| ≤ 1 / 2 ^ 24 ∧
      |val (hi a 27)| ≤ 2 ∧ |val (hi b 26)| ≤ 2 ∧
      Fin64 (acnP m a b) ∧ val (acnP m a b) = val (hi a 27) * val (hi b 26) := by
  have haa : |val a| ≤ 2 := by rw [abs_of_pos (by linarith only [ha1])]; exact ha2
  have hba : |val b| ≤ 2 := by rw [abs_of_pos (by linarith only [hb1])]; exact hb2
  have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  obtain ⟨f0, ⟨M, e, v0, hM, -⟩, g0, d0, a0⟩ := hi_spec fa (Or.inr (by
    rw [abs_of_pos (by linarith only [ha1])]; linarith only [ha1, tiny])) 27 (by norm_num)
  obtain ⟨f1, ⟨N, e', v1, hN, -⟩, g1, d1, a1⟩ := hi_spec fb (Or.inr (by
    rw [abs_of_pos (by linarith only [hb1])]; linarith only [hb1, tiny])) 26 (by norm_num)
  have e27 : (2 : ℝ) ^ ((27 : ℕ) - 52 : ℤ) = 1 / 2 ^ 25 := by norm_num
  have e26 : (2 : ℝ) ^ ((26 : ℕ) - 52 : ℤ) = 1 / 2 ^ 26 := by norm_num
  rw [e27] at d0
  rw [e26] at d1
  have d0' : |val a - val (hi a 27)| ≤ 1 / 2 ^ 24 := by linarith only [d0, haa]
  have d1' : |val b - val (hi b 26)| ≤ 1 / 2 ^ 24 := by linarith only [d1, hba]
  -- the exponents
  have low : ∀ {y : ℝ} {K q : ℤ} {n : ℕ}, y = K * 2 ^ q → |K| < 2 ^ n → 1 / 2 ≤ y → n ≤ 27 → -30 ≤ q := by
    intro y K q n hy hK h2 hn
    by_contra hc
    have h1 : (2 : ℝ) ^ q ≤ 2 ^ (-31 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (K : ℝ) < 2 ^ 27 := by
      have h4 : |K| < 2 ^ 27 := hK.trans_le (pow_le_pow_right₀ (by norm_num) hn)
      exact_mod_cast lt_of_abs_lt h4
    have h5 : (K : ℝ) * 2 ^ q ≤ 2 ^ 27 * 2 ^ (-31 : ℤ) :=
      mul_le_mul h3.le h1 (two_zpow_pos q).le (by norm_num)
    rw [← hy] at h5
    norm_num at h5
    linarith only [h5, h2]
  have p0 : 1 / 2 ≤ val (hi a 27) := by have := (abs_le.1 d0').2; linarith only [this, ha1]
  have p1 : 1 / 2 ≤ val (hi b 26) := by have := (abs_le.1 d1').2; linarith only [this, hb1]
  have qe := low v0 hM p0 (by norm_num)
  have qe' := low v1 hN p1 (by norm_num)
  have gp : OnGrid (val (hi a 27) * val (hi b 26)) := by
    have hMN : |M * N| ≤ 2 ^ 53 := by
      rw [abs_mul]
      exact (mul_le_mul hM.le hN.le (abs_nonneg _) (by positivity)).trans (by norm_num)
    have := onGrid_of_int_le (M * N) (e + e') hMN (by omega)
    rwa [show ((M * N : ℤ) : ℝ) * 2 ^ (e + e') = val (hi a 27) * val (hi b 26) by
      rw [v0, v1, zpow_add₀ (by norm_num)]; push_cast; ring] at this
  have b0 : |val (hi a 27)| ≤ 2 := a0.trans haa
  have b1 : |val (hi b 26)| ≤ 2 := a1.trans hba
  obtain ⟨fp, vp⟩ := mulM_exact m f0 f1 ((pm b0 b1).trans (by norm_num)) gp
  exact ⟨f0, f1, g0, g1, d0', d1', b0, b1, fp, vp⟩

set_option maxHeartbeats 1000000 in
/-- The rest `u` of the product, and `p + u` against it. -/
private theorem acnU_spec (m : Mode) {a al b bl : Binary64} (fa : Fin64 a) (fal : Fin64 al) (fb : Fin64 b)
    (fbl : Fin64 bl) (ha1 : 1 ≤ val a) (ha2 : val a ≤ 2) (hb1 : 1 ≤ val b) (hb2 : val b ≤ 2)
    (hal : |val al| ≤ 1 / 2 ^ 52) (hbl : |val bl| ≤ 1 / 2 ^ 52) :
    Fin64 (acnP m a b) ∧ Fin64 (acnU m a al b bl) ∧
      |val (acnP m a b) + val (acnU m a al b bl) - (val a + val al) * (val b + val bl)| ≤ 3 / 2 ^ 73 ∧
      |val (acnU m a al b bl)| ≤ 1 / 2 ^ 20 := by
  obtain ⟨f0, f1, g0, g1, d0, d1, b0, b1, fp, vp⟩ := acnP_exact m fa fb ha1 ha2 hb1 hb2
  have haa : |val a| ≤ 2 := by rw [abs_of_pos (by linarith only [ha1])]; exact ha2
  have hba : |val b| ≤ 2 := by rw [abs_of_pos (by linarith only [hb1])]; exact hb2
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1023)
    rwa [zpow_one] at this
  obtain ⟨fsb, vsb⟩ := subM_exact m fb f1 (d1.trans (by linarith only [big])) g1
  obtain ⟨fsa, vsa⟩ := subM_exact m fa f0 (d0.trans (by linarith only [big])) g0
  have hsb : |val (ExecFloat.Binary.sub b (hi b 26) m)| ≤ 1 / 2 ^ 24 := by rw [vsb]; exact d1
  have hsa : |val (ExecFloat.Binary.sub a (hi a 27) m)| ≤ 1 / 2 ^ 24 := by rw [vsa]; exact d0
  obtain ⟨fd1, ed1, ad1⟩ := rm_mul m f0 fsb b0 hsb (by norm_num)
  obtain ⟨fd2, ed2, ad2⟩ := rm_mul m fsa fb hsa hba (by norm_num)
  obtain ⟨fpe, epe, ape⟩ := rm_add m fd1 fd2 ad1 ad2 (by norm_num)
  have halb : |val al| ≤ 1 := hal.trans (by norm_num)
  have hblb : |val bl| ≤ 1 := hbl.trans (by norm_num)
  obtain ⟨fc1, ec1, ac1⟩ := rm_mul m fa fbl haa hblb (by norm_num)
  obtain ⟨fc2, ec2, ac2⟩ := rm_mul m fal fb halb hba (by norm_num)
  obtain ⟨fc, ec, ac⟩ := rm_add m fc1 fc2 ac1 ac2 (by norm_num)
  obtain ⟨fu, eu, -⟩ := rm_add m fpe fc ape ac (by norm_num)
  have W1 := weakM ed1
  have W2 := weakM ed2
  rw [vsb] at W1
  rw [vsa] at W2
  obtain ⟨r1, r2⟩ := acnTT_real haa hba hal hbl b0 d0 d1 W1 W2 (weakM epe) (weakM ec1) (weakM ec2)
    (weakM ec) (weakM eu)
  rw [← vp] at r1
  exact ⟨fp, fu, r1, r2⟩

set_option maxHeartbeats 1000000 in
/-- **The table product in any mode.** In the first entry (`2^0·2^0`) `a` and `b` are `1`. -/
theorem acnTT_spec (m : Mode) {a al b bl : Binary64} (fa : Fin64 a) (fal : Fin64 al) (fb : Fin64 b)
    (fbl : Fin64 bl) (ha1 : 1 ≤ val a) (ha2 : val a ≤ 19785 / 10000) (hb1 : 1 ≤ val b)
    (hb2 : val b ≤ 101072 / 100000) (hal : |val al| ≤ val a / 2 ^ 53) (hbl : |val bl| ≤ val b / 2 ^ 53)
    (hT : (a = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧ val al = 0 ∧
        b = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧ val bl = 0) ∨
      1 + 1 / 2 ^ 20 ≤ (val a + val al) * (val b + val bl)) :
    Fin64 (acnTT m a al b bl).1 ∧ Fin64 (acnTT m a al b bl).2 ∧ 1 ≤ val (acnTT m a al b bl).1 ∧
      val (acnTT m a al b bl).1 ≤ 2 ∧
      |val (acnTT m a al b bl).2| ≤ val (acnTT m a al b bl).1 / 2 ^ 51 ∧
      |val (acnTT m a al b bl).1 + val (acnTT m a al b bl).2 -
        (val a + val al) * (val b + val bl)| ≤ 7 / 2 ^ 74 := by
  have ha2' : val a ≤ 2 := ha2.trans (by norm_num)
  have hb2' : val b ≤ 2 := hb2.trans (by norm_num)
  have hal' : |val al| ≤ 1 / 2 ^ 52 := hal.trans (by linarith only [ha2'])
  have hbl' : |val bl| ≤ 1 / 2 ^ 52 := hbl.trans (by linarith only [hb2'])
  obtain ⟨fp, fu, r1, r2⟩ := acnU_spec m fa fal fb fbl ha1 ha2' hb1 hb2' hal' hbl'
  have hTb : (val a + val al) * (val b + val bl) ≤ 19999 / 10000 := by
    have h1 : val a + val al ≤ 19785 / 10000 + 1 / 2 ^ 52 := by
      have := (abs_le.1 hal').2; linarith only [this, ha2]
    have h2 : val b + val bl ≤ 101072 / 100000 + 1 / 2 ^ 52 := by
      have := (abs_le.1 hbl').2; linarith only [this, hb2]
    have h0 : 0 ≤ val b + val bl := by have := (abs_le.1 hbl').1; linarith only [this, hb1]
    have := mul_le_mul h1 h2 h0 (by norm_num)
    linarith only [this]
  set p := acnP m a b with hpd
  set u := acnU m a al b bl with hud
  have hv := abs_le.1 r1
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℤ) ≤ 1023)
    refine le_trans ?_ this; norm_num
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_int 1 (by norm_num)
  have g2 : OnGrid (2 : ℝ) := by simpa using onGrid_int 2 (by norm_num)
  -- `p + u` in `[1, 2]`
  have hrange : 1 ≤ val p + val u ∧ val p + val u ≤ 2 := by
    refine ⟨?_, by linarith only [hv.2, hTb]⟩
    rcases hT with ⟨ea, eal, eb, ebl⟩ | h
    swap
    · linarith only [hv.1, h]
    -- the first entry: exactly `1`
    have one : hi (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) 27 =
        ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧
          hi (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) 26 =
            ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
      unfold hi hiWord
      rw [toNatBits_ofNatBits64 _ (by norm_num)]
      exact ⟨rfl, rfl⟩
    have vone : val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
      have := (of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)).2
      push_cast at this; exact this
    have va : val a = 1 := by rw [ea]; exact vone
    have vb : val b = 1 := by rw [eb]; exact vone
    have vp : val p = 1 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := acnP_exact m fa fb ha1 ha2' hb1 hb2'
      rw [hpd, h, ea, eb, one.1, one.2, vone, one_mul]
    have hu : val u = 0 := by
      obtain ⟨f0, f1, -, -, -, -, -, -, -, -⟩ := acnP_exact m fa fb ha1 ha2' hb1 hb2'
      have ea0 : hi a 27 = a := by rw [ea]; exact one.1
      have eb0 : hi b 26 = b := by rw [eb]; exact one.2
      have zsub : ∀ c : Binary64, Fin64 c → val c = 1 →
          Fin64 (ExecFloat.Binary.sub c c m) ∧ val (ExecFloat.Binary.sub c c m) = 0 := by
        intro c fc vc
        have := subM_exact m fc fc (by rw [sub_self, abs_zero]; linarith only [big])
          (by rw [sub_self]; exact onGrid_zero)
        rwa [sub_self] at this
      have zmul : ∀ c d : Binary64, Fin64 c → Fin64 d → |val c| ≤ 2 → |val d| ≤ 2 → val c * val d = 0 →
          Fin64 (ExecFloat.Binary.mul c d m) ∧ val (ExecFloat.Binary.mul c d m) = 0 := by
        intro c d fc fd hc hd h0
        have := mulM_exact m fc fd (by rw [h0, abs_zero]; linarith only [big])
          (by rw [h0]; exact onGrid_zero)
        rwa [h0] at this
      have zadd : ∀ c d : Binary64, Fin64 c → Fin64 d → val c = 0 → val d = 0 →
          Fin64 (ExecFloat.Binary.add c d m) ∧ val (ExecFloat.Binary.add c d m) = 0 := by
        intro c d fc fd hc hd
        have := addM_exact m fc fd (by rw [hc, hd, add_zero, abs_zero]; linarith only [big])
          (by rw [hc, hd, add_zero]; exact onGrid_zero)
        rwa [hc, hd, add_zero] at this
      obtain ⟨fsb, vsb⟩ := zsub b fb vb
      obtain ⟨fsa, vsa⟩ := zsub a fa va
      have a1 : |val a| ≤ 2 := by rw [va]; norm_num
      have b1 : |val b| ≤ 2 := by rw [vb]; norm_num
      have z0 : |(0 : ℝ)| ≤ 2 := by norm_num
      obtain ⟨fd1, vd1⟩ := zmul a _ fa fsb a1 (by rw [vsb]; exact z0) (by rw [vsb, mul_zero])
      obtain ⟨fd2, vd2⟩ := zmul _ b fsa fb (by rw [vsa]; exact z0) b1 (by rw [vsa, zero_mul])
      obtain ⟨fpe, vpe⟩ := zadd _ _ fd1 fd2 vd1 vd2
      obtain ⟨fc1, vc1⟩ := zmul a bl fa fbl a1 (by rw [ebl]; exact z0) (by rw [ebl, mul_zero])
      obtain ⟨fc2, vc2⟩ := zmul al b fal fb (by rw [eal]; exact z0) b1 (by rw [eal, zero_mul])
      obtain ⟨fc, vc⟩ := zadd _ _ fc1 fc2 vc1 vc2
      obtain ⟨-, vu⟩ := zadd _ _ fpe fc vpe vc
      rw [hud]; unfold acnU; rw [ea0, eb0]; exact vu
    linarith only [vp, hu]
  -- `th`
  have hpa : |val p + val u| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_nonneg (by linarith only [hrange.1])]; linarith only [hrange.2, big]
  obtain ⟨fth, vth⟩ := addM_spec m fp fu hpa
  have hth := roundAtM_between m g1 g2 hrange.1 hrange.2
  rw [← vth] at hth
  have eth := weakM (roundAtM_err m (val p + val u))
  rw [← vth, abs_of_nonneg (show 0 ≤ val p + val u by linarith only [hrange.1])] at eth
  set th := ExecFloat.Binary.add p u m with hthd
  -- `p - th`, exact
  have vp : 99 / 100 ≤ val p ∧ val p ≤ 2 := by
    have := abs_le.1 r2
    constructor <;> linarith only [this.1, this.2, hrange.1, hrange.2, hv.2, hTb]
  have mp : IsMul (-53) (val p) := isMul_half (onGrid_val fp) (by
    rw [abs_of_pos (by linarith only [vp.1])]; linarith only [vp.1])
  have mth : IsMul (-53) (val th) := isMul_half (onGrid_val fth) (by
    rw [abs_of_pos (by linarith only [hth.1])]; linarith only [hth.1])
  have hpt : |val p - val th| ≤ 1 / 2 ^ 19 := by
    have h1 := abs_le.1 eth
    have h2 := abs_le.1 r2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hrange.2]
  have gpt : OnGrid (val p - val th) := by
    obtain ⟨n, hn⟩ := mp.sub mth
    have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    have hn2 : |n| ≤ 2 ^ 53 := by
      have : |(n : ℝ)| ≤ 2 ^ 34 := by
        rw [hn, abs_mul, abs_of_pos (two_zpow_pos _), e53] at hpt
        rw [mul_one_div, div_le_iff₀ (by positivity)] at hpt
        exact hpt.trans (by norm_num)
      have h : |n| ≤ 2 ^ 34 := by exact_mod_cast this
      exact h.trans (by norm_num)
    rw [hn]; exact onGrid_of_int_le n (-53) hn2 (by norm_num)
  obtain ⟨fs, vs⟩ := subM_exact m fp fth (hpt.trans (by linarith only [big])) gpt
  set s := ExecFloat.Binary.sub p th m with hsd
  have hs : val s + val u = val p + val u - val th := by rw [vs]; ring
  have hsu : |val s + val u| ≤ val th / 2 ^ 51 - val th / 2 ^ 90 := by
    rw [hs, abs_sub_comm]
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [(abs_le.1 eth).1, (abs_le.1 eth).2, hrange.1, hth.1]
  have hsu' : |val s + val u| ≤ 1 / 2 ^ 40 := hsu.trans (by linarith only [hth.2, hth.1])
  obtain ⟨ftl, vtl⟩ := addM_spec m fs fu (hsu'.trans (by linarith only [big]))
  have etl := weakM (roundAtM_err m (val s + val u))
  rw [← vtl] at etl
  have htt : acnTT m a al b bl = (th, ExecFloat.Binary.add s u m) := rfl
  rw [htt]
  set tl := ExecFloat.Binary.add s u m with htld
  have htl : |val tl| ≤ val th / 2 ^ 51 := by
    have h1 := abs_le_of_sub etl
    have h2 := mul_le_mul_of_nonneg_left hsu' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [h1, h2, hsu, hth.1]
  refine ⟨fth, ftl, hth.1, hth.2, htl, ?_⟩
  have e : val th + val tl - (val a + val al) * (val b + val bl) =
      (val tl - (val s + val u)) + (val p + val u - (val a + val al) * (val b + val bl)) := by
    rw [hs]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h2 := mul_le_mul_of_nonneg_left hsu' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  linarith only [etl, h2, r1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The table product of two entries, against `2^(i0/64)·2^(i1/4096)`. -/
theorem acnTab_prod {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) (m : Mode)
    (hw : W.T0h.getD 0 0 = 0x3ff0000000000000#64 ∧ W.T1h.getD 0 0 = 0x3ff0000000000000#64 ∧
      W.T0l.getD 0 0 = 0#64 ∧ W.T1l.getD 0 0 = 0#64)
    {i0 i1 : ℕ} (hi0 : i0 < 64) (hi1 : i1 < 64) :
    let t := acnTT m (tabW W.T0h i0) (tabW W.T0l i0)
      (tabW W.T1h i1) (tabW W.T1l i1)
    Fin64 t.1 ∧ Fin64 t.2 ∧ 1 ≤ val t.1 ∧ val t.1 ≤ 2 ∧ |val t.2| ≤ val t.1 / 2 ^ 51 ∧
      |val t.1 + val t.2 - (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096)| ≤ 1 / 2 ^ 71 := by
  intro t
  obtain ⟨-, -, hT0⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨-, -, hT1⟩ := e64Tab_spec (by norm_num) hI.tab1
  obtain ⟨fa, fal, ha1, ha2, hal, hA⟩ := hT0 i0 hi0
  obtain ⟨fb, fbl, hb1, hb2, hbl, hB⟩ := hT1 i1 hi1
  push_cast at ha2 hb2 hA hB
  set P := (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) with hPd
  set a := val (tabW W.T0h i0) with had
  set al := val (tabW W.T0l i0) with hald
  set b := val (tabW W.T1h i1) with hbd
  set bl := val (tabW W.T1l i1) with hbld
  have hAp : 0 ≤ a + al := by
    have h1 := (abs_le.1 hal).1; linarith only [h1, ha1]
  have hBp : 0 ≤ b + bl := by
    have h1 := (abs_le.1 hbl).1; linarith only [h1, hb1]
  have hA2 : a + al ≤ 2 := by have := (abs_le.1 hal).2; linarith only [this, ha2]
  have hB2 : b + bl ≤ 2 := by have := (abs_le.1 hbl).2; linarith only [this, hb2]
  have hE := e64TT hAp hA2 hBp hB2 hA hB
  have hT : (tabW W.T0h i0 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧ al = 0 ∧
        tabW W.T1h i1 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧ bl = 0) ∨
      1 + 1 / 2 ^ 20 ≤ (a + al) * (b + bl) := by
    by_cases h : i0 = 0 ∧ i1 = 0
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨w0, w1, l0, l1⟩ := hw
      refine .inl ⟨?_, ?_, ?_, ?_⟩
      · unfold tabW; rw [w0]; rfl
      · rw [hald]; unfold tabW; rw [l0]; exact zero64_spec.2
      · unfold tabW; rw [w1]; rfl
      · rw [hbld]; unfold tabW; rw [l1]; exact zero64_spec.2
    refine .inr ?_
    have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
    have hP : 1 + 1 / 10000 ≤ P := by
      rw [hPd, ← Mathri.Real.two_rpow_add]
      have hi : (1 : ℝ) / 4096 ≤ (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 := by
        have h1 : 1 ≤ 64 * i0 + i1 := by omega
        have h2 : (1 : ℝ) ≤ 64 * i0 + i1 := by exact_mod_cast h1
        linarith only [h2]
      refine le_trans ?_ (Mathri.Real.two_rpow_le hi)
      rw [Mathri.Real.two_rpow_eq]
      have := Real.add_one_le_exp (1 / 4096 * Real.log 2)
      linarith only [this, hL]
    have := (abs_le.1 hE).1
    linarith only [this, hP]
  obtain ⟨f1, f2, r1, r2, r3, r4⟩ := acnTT_spec m fa fal fb fbl ha1 ha2 hb1 hb2 hal hbl hT
  refine ⟨f1, f2, r1, r2, r3, ?_⟩
  have h := abs_sub_le (val t.1 + val t.2) ((a + al) * (b + bl)) P
  linarith only [h, r4, hE]

end Mathri.Exp
