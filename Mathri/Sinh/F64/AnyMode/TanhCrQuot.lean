/-
`qtDD_wide`: the quotient `Mathri.Tan.qtDD` of two double-doubles with `|h + l| ≤ 8` and
`|l| ≤ |h|/4`, against the quotient of the sums they hold (the proof of `Mathri.Tan.qtDD_spec` with
wider bounds).
-/
module

public import Mathri.Tan.F64.AnyMode.Quot
import Mathri.Tan.F64.AnyMode.QuotReal
import Mathri.Tan.F64.AnyMode.QuotNorm
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Tan (qtDD qt_rel qt_real)

set_option exponentiation.threshold 2000

/-- The renormalisation of a double-double: `N = RM(h + l)` and `e = (h + l) - N` once rounded. -/
theorem qt_norm4 (m : Mode) {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l)
    (hs0 : 1 / 2 ^ 70 ≤ |val h + val l|) (hs1 : |val h + val l| ≤ 8)
    (hl : |val l| ≤ |val h| / 4) :
    Fin64 (ExecFloat.Binary.add h l m) ∧
      Fin64 (ExecFloat.Binary.sub l (ExecFloat.Binary.sub (ExecFloat.Binary.add h l m) h m) m) ∧
      |val (ExecFloat.Binary.add h l m) - (val h + val l)| ≤ 1 / 2 ^ 51 * |val h + val l| ∧
      |val (ExecFloat.Binary.sub l (ExecFloat.Binary.sub (ExecFloat.Binary.add h l m) h m) m) -
          (val h + val l - val (ExecFloat.Binary.add h l m))| ≤
        1 / 2 ^ 101 * |val h + val l| := by
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hVlo := hs0
  have hhlo : 3 / 4 * |val h + val l| ≤ |val h| := by
    have := abs_add_le (val h) (val l)
    linarith only [this, hl, abs_nonneg (val h)]
  have hhhi : |val h| ≤ 4 / 3 * |val h + val l| := by
    have := abs_sub (val h + val l) (val l)
    rw [add_sub_cancel_right] at this
    linarith only [this, hl]
  obtain ⟨fN, vN⟩ := addM_spec m fh fl (hs1.trans (le_trans (by norm_num) big))
  have eN := roundAtM_err m (val h + val l)
  rw [← vN] at eN
  have eN' : |val (ExecFloat.Binary.add h l m) - (val h + val l)| ≤
      1 / 2 ^ 51 * |val h + val l| := by
    have h1 : 2 * η ≤ 1 / 2 ^ 500 := by unfold η; norm_num
    have h2 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 100 * |val h + val l| := by
      have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 70) := by norm_num
      exact this.trans (by linarith only [hVlo])
    rw [u_eq] at eN
    linarith only [eN, h1, h2, abs_nonneg (val h + val l)]
  have bN := abs_le_of_sub eN'
  have g : OnGrid (val (ExecFloat.Binary.add h l m) - val h) := by
    have h1 := f2s_first_onGrid m (onGrid_val fh) (onGrid_val fl)
      (by linarith only [hl, abs_nonneg (val h)]) (le_trans (b := 3 / 4 * (1 / 2 ^ 70)) (by
        rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num]; norm_num)
        (by linarith only [hhlo, hs0]))
    have := onGrid_neg h1
    rwa [neg_sub, ← vN] at this
  obtain ⟨fd, vd⟩ := subM_exact m fN fh (by
    refine (abs_sub _ _).trans ?_
    linarith only [bN, hhhi, hs1, le_trans (by norm_num : (64 : ℝ) ≤ 2 ^ 64) big]) g
  have e3 : val l - val (ExecFloat.Binary.sub (ExecFloat.Binary.add h l m) h m) =
      val h + val l - val (ExecFloat.Binary.add h l m) := by rw [vd]; ring
  have be : |val h + val l - val (ExecFloat.Binary.add h l m)| ≤ 1 / 2 ^ 51 * |val h + val l| := by
    rw [abs_sub_comm]; exact eN'
  obtain ⟨fe, ve⟩ := subM_spec m fl fd (by
    rw [e3]; linarith only [be, hs1, le_trans (by norm_num : (64 : ℝ) ≤ 2 ^ 64) big])
  rw [e3] at ve
  have ee := roundAtM_err m (val h + val l - val (ExecFloat.Binary.add h l m))
  rw [← ve] at ee
  refine ⟨fN, fe, eN', ?_⟩
  have h1 : 2 * η ≤ 1 / 2 ^ 500 := by unfold η; norm_num
  have h2 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 110 * |val h + val l| := by
    have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 110 * (1 / 2 ^ 70) := by norm_num
    exact this.trans (by linarith only [hVlo])
  rw [u_eq] at ee
  linarith only [ee, be, h1, h2, abs_nonneg (val h + val l)]

/-- **The quotient in any mode**, wide. -/
theorem qtDD_wide (m : Mode) {h1 l1 h2 l2 : Binary64}
    (f1 : Fin64 h1) (g1 : Fin64 l1) (f2 : Fin64 h2) (g2 : Fin64 l2)
    (hs0 : 1 / 2 ^ 70 ≤ |val h1 + val l1|) (hs1 : |val h1 + val l1| ≤ 8)
    (hc0 : 1 / 2 ^ 70 ≤ |val h2 + val l2|) (hc1 : |val h2 + val l2| ≤ 8)
    (ls : |val l1| ≤ |val h1| / 4) (lc : |val l2| ≤ |val h2| / 4) :
    Fin64 (qtDD m h1 l1 h2 l2).1 ∧ Fin64 (qtDD m h1 l1 h2 l2).2 ∧
      |val (qtDD m h1 l1 h2 l2).1 + val (qtDD m h1 l1 h2 l2).2 -
          (val h1 + val l1) / (val h2 + val l2)| ≤
        1 / 2 ^ 94 * |(val h1 + val l1) / (val h2 + val l2)| ∧
      |val (qtDD m h1 l1 h2 l2).2| ≤ 1 / 2 ^ 46 * |(val h1 + val l1) / (val h2 + val l2)| := by
  have big : (2 : ℝ) ^ 80 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 80 = 2 ^ (80 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fN, fe1, eN, ee1⟩ := qt_norm4 m f1 g1 hs0 hs1 ls
  obtain ⟨fD, fe2, eD, ee2⟩ := qt_norm4 m f2 g2 hc0 hc1 lc
  unfold qtDD
  dsimp only
  generalize ExecFloat.Binary.sub l1 (ExecFloat.Binary.sub (ExecFloat.Binary.add h1 l1 m) h1 m) m =
    e1 at fe1 ee1 ⊢
  generalize ExecFloat.Binary.sub l2 (ExecFloat.Binary.sub (ExecFloat.Binary.add h2 l2 m) h2 m) m =
    e2 at fe2 ee2 ⊢
  generalize ExecFloat.Binary.add h1 l1 m = N at fN eN ee1 ⊢
  generalize ExecFloat.Binary.add h2 l2 m = D at fD eD ee2 ⊢
  generalize hS : val h1 + val l1 = S at eN ee1 hs0 hs1 ⊢
  generalize hC : val h2 + val l2 = C at eD ee2 hc0 hc1 ⊢
  have hS0 : S ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hs0)
  have hC0 : C ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hc0)
  have hSa : 1 / 2 ^ 71 ≤ |S| := le_trans (by norm_num) hs0
  have hCa : 1 / 2 ^ 71 ≤ |C| := le_trans (by norm_num) hc0
  have hSb : |S| ≤ 8 := hs1
  have hCb : |C| ≤ 8 := hc1
  -- the reciprocal
  have bD1 : (1 - 1 / 2 ^ 51) * |C| ≤ |val D| := by
    have := abs_sub_abs_le_abs_sub C (val D); rw [abs_sub_comm] at this; linarith only [this, eD]
  have bD2 : |val D| ≤ 9 := by
    have := abs_sub_abs_le_abs_sub (val D) C; linarith only [this, eD, hCb]
  have hD0 : 0 < |val D| := by linarith only [bD1, hCa]
  have hD0' : val D ≠ 0 := abs_pos.1 hD0
  obtain ⟨f1', v1'⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at v1'
  have hinv : |1 / val D| ≤ 2 ^ 72 := by
    rw [abs_div, abs_one, div_le_iff₀ hD0]; linarith only [bD1, hCa]
  have hinv0 : 1 / 9 ≤ |1 / val D| := by
    rw [abs_div, abs_one, div_le_div_iff₀ (by norm_num) hD0]; linarith only [bD2]
  obtain ⟨fri, eri⟩ := divM_relErr m f1' fD hD0' (by
    rw [v1']; refine le_trans ?_ hinv0
    rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by norm_num]; norm_num)
    (by rw [v1']; exact hinv.trans (le_trans (by norm_num) big))
  rw [v1'] at eri
  generalize ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) D m = ri
    at fri eri ⊢
  have hriD : |val ri * val D - 1| ≤ 1 / 2 ^ 52 := by
    have e : val ri * val D - 1 = (val ri - 1 / val D) * val D := by
      rw [sub_mul, div_mul_cancel₀ 1 hD0']
    rw [e, abs_mul]
    refine (mul_le_mul_of_nonneg_right eri (abs_nonneg _)).trans (le_of_eq ?_)
    rw [mul_assoc, ← abs_mul, div_mul_cancel₀ 1 hD0', abs_one, u_eq]; norm_num
  have bri : |val ri| ≤ 2 ^ 73 := by
    have h := abs_sub_abs_le_abs_sub (val ri) (1 / val D)
    have h2 : 2 * u * |1 / val D| ≤ |1 / val D| :=
      mul_le_of_le_one_left (abs_nonneg _) (by rw [u_eq]; norm_num)
    linarith only [h, h2, eri, hinv]
  have bN : |val N| ≤ 9 := by
    have := abs_sub_abs_le_abs_sub (val N) S; linarith only [this, eN, hSb]
  -- `q`
  have bNri : |val N * val ri| ≤ 2 ^ 77 := by
    rw [abs_mul]; exact (mul_le_mul bN bri (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fq, vq⟩ := mulM_spec m fN fri (bNri.trans (le_trans (by norm_num) big))
  have eq' := qt_rel (M := 1) (by rw [vq]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.mul N ri m) - val N * val ri| ≤ _) (by norm_num)
  -- the quotient is in the normal range
  have hNlo : 1 / 2 ^ 72 ≤ |val N| := by
    have := abs_sub_abs_le_abs_sub S (val N); rw [abs_sub_comm] at this
    linarith only [this, eN, hSa]
  have hrilo : 1 / 16 ≤ |val ri| := by
    have h := abs_sub_abs_le_abs_sub (1 / val D) (val ri); rw [abs_sub_comm] at h
    have h2 : 2 * u * |1 / val D| ≤ 1 / 8 * |1 / val D| :=
      mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) (abs_nonneg _)
    linarith only [h, h2, eri, hinv0]
  have hNrilo : 1 / 2 ^ 76 ≤ |val N * val ri| := by
    rw [abs_mul]
    exact le_trans (by norm_num) (mul_le_mul hNlo hrilo (by norm_num) (abs_nonneg _))
  have eqr : |val (ExecFloat.Binary.mul N ri m) - val N * val ri| ≤
      1 / 2 ^ 51 * |val N * val ri| := by
    rw [vq]
    refine (roundAtM_relErr m (le_trans ?_ hNrilo)).trans
      (mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) (abs_nonneg _))
    rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by norm_num]; norm_num
  clear eq'
  generalize ExecFloat.Binary.mul N ri m = q at fq eqr ⊢
  have bq : |val q| ≤ 2 ^ 78 := by
    have := abs_sub_abs_le_abs_sub (val q) (val N * val ri)
    linarith only [this, eqr, bNri]
  have fmq : Fin64 (-q) := neg_fin fq
  have vmq : val (-q) = -val q := val_neg fq
  have hsc : 1 / 2 ^ 300 ≤ |S| := le_trans (by norm_num) hSa
  have hSC : 1 / 2 ^ 300 ≤ |S / C| := by
    rw [abs_div, le_div_iff₀ (abs_pos.2 hC0)]
    linarith only [hSa, hCb]
  -- the remainder
  have bqD : |val q * val D| ≤ 2 ^ 82 := by
    rw [abs_mul]; exact (mul_le_mul bq bD2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have big2 : (2 : ℝ) ^ 80 * 16 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 80 * 16 = 2 ^ (84 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have eqa : val (-q) * val D + val N = val N - val q * val D := by rw [vmq]; ring
  have bra : |val N - val q * val D| ≤ 2 ^ 83 := by
    refine (abs_sub _ _).trans ?_; linarith only [bN, bqD]
  obtain ⟨fa, va⟩ := fmaM_val m fmq fD fN (by rw [eqa]; linarith only [bra, big2])
  rw [eqa] at va
  have ea := qt_rel (by rw [va]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.fma (-q) D N m) - (val N - val q * val D)| ≤ _) hsc
  generalize ExecFloat.Binary.fma (-q) D N m = a at fa ea ⊢
  have ba : |val a| ≤ 2 ^ 84 := by
    have h := abs_sub_abs_le_abs_sub (val a) (val N - val q * val D)
    linarith only [h, ea, bra, hSb]
  have be1 : |val e1| ≤ 16 := by
    have h := abs_sub_abs_le_abs_sub (val e1) (S - val N)
    have h' : |S - val N| ≤ 1 / 2 ^ 51 * |S| := by rw [abs_sub_comm]; exact eN
    linarith only [h, h', ee1, hSb]
  have be2 : |val e2| ≤ 16 := by
    have h := abs_sub_abs_le_abs_sub (val e2) (C - val D)
    have h' : |C - val D| ≤ 1 / 2 ^ 51 * |C| := by rw [abs_sub_comm]; exact eD
    linarith only [h, h', ee2, hCb]
  have bae : |val a + val e1| ≤ 2 ^ 84 + 16 := (abs_add_le _ _).trans (add_le_add ba be1)
  have big3 : (2 : ℝ) ^ 90 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 90 = 2 ^ (90 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fb, vb⟩ := addM_spec m fa fe1 (bae.trans (le_trans (by norm_num) big3))
  have eb := qt_rel (by rw [vb]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.add a e1 m) - (val a + val e1)| ≤ _) hsc
  generalize ExecFloat.Binary.add a e1 m = b at fb eb ⊢
  have bb : |val b| ≤ 2 ^ 86 := by
    have h := abs_sub_abs_le_abs_sub (val b) (val a + val e1)
    linarith only [h, eb, bae, hSb]
  have eqn : val (-q) * val e2 + val b = -val q * val e2 + val b := by rw [vmq]
  have bqb : |-val q * val e2 + val b| ≤ 2 ^ 87 := by
    refine (abs_add_le _ _).trans ?_
    rw [neg_mul, abs_neg, abs_mul]
    have := mul_le_mul bq be2 (abs_nonneg _) (by norm_num)
    linarith only [this, bb]
  obtain ⟨fn, vn⟩ := fmaM_val m fmq fe2 fb (by rw [eqn]; exact bqb.trans (le_trans (by
    norm_num) big3))
  rw [eqn] at vn
  have en := qt_rel (by rw [vn]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.fma (-q) e2 b m) - (-val q * val e2 + val b)| ≤ _) hsc
  generalize ExecFloat.Binary.fma (-q) e2 b m = num at fn en ⊢
  have bnum : |val num| ≤ 2 ^ 88 := by
    have h := abs_sub_abs_le_abs_sub (val num) (-val q * val e2 + val b)
    linarith only [h, en, bqb, hSb]
  have bnr : |val num * val ri| ≤ 2 ^ 161 := by
    rw [abs_mul]; exact (mul_le_mul bnum bri (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have big4 : (2 : ℝ) ^ 164 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 164 = 2 ^ (164 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨ft, vt⟩ := mulM_spec m fn fri (bnr.trans (le_trans (by norm_num) big4))
  have et := qt_rel (by rw [vt]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.mul num ri m) - val num * val ri| ≤ _) hSC
  generalize ExecFloat.Binary.mul num ri m = t at ft et ⊢
  have H := qt_real hS0 hC0 eN eD ee1 ee2 (hriD.trans (by norm_num)) eqr ea eb
    (en.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))) et
  exact ⟨fq, ft, H⟩

end Mathri.Sinh
