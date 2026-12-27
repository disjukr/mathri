/-
`Mathri.F64.qtNf` on the double-doubles of `tanh`, `|h + l| ≤ 8` (`qtNf_wide`): the proof of
`Mathri.F64.qtNf_spec` with wider bounds, as `Mathri.Sinh.qtDD_wide` is of `qtDD`'s.
-/
module

public import Mathri.F64.QuotNoFmaM
public import Mathri.Sinh.F64.AnyMode.TanhCrQuot
import Mathri.Tan.F64.AnyMode.QuotReal
import Mathri.Tan.F64.AnyMode.QuotNorm
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `Mathri.F64.qtNf` on wider double-doubles, against the quotient of the sums they hold. -/
theorem qtNf_wide (m : Mode) {h1 l1 h2 l2 : Binary64}
    (f1 : Fin64 h1) (g1 : Fin64 l1) (f2 : Fin64 h2) (g2 : Fin64 l2)
    (hs0 : 1 / 2 ^ 70 ≤ |val h1 + val l1|) (hs1 : |val h1 + val l1| ≤ 8)
    (hc0 : 1 / 2 ^ 70 ≤ |val h2 + val l2|) (hc1 : |val h2 + val l2| ≤ 8)
    (ls : |val l1| ≤ |val h1| / 4) (lc : |val l2| ≤ |val h2| / 4) :
    Fin64 (qtNf m h1 l1 h2 l2).1 ∧ Fin64 (qtNf m h1 l1 h2 l2).2 ∧
      |val (qtNf m h1 l1 h2 l2).1 + val (qtNf m h1 l1 h2 l2).2 -
          (val h1 + val l1) / (val h2 + val l2)| ≤
        1 / 2 ^ 94 * |(val h1 + val l1) / (val h2 + val l2)| ∧
      |val (qtNf m h1 l1 h2 l2).2| ≤ 1 / 2 ^ 46 * |(val h1 + val l1) / (val h2 + val l2)| := by
  have big : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fN, fe1, eN, ee1⟩ := Mathri.Sinh.qt_norm4 m f1 g1 hs0 hs1 ls
  obtain ⟨fD, fe2, eD, ee2⟩ := Mathri.Sinh.qt_norm4 m f2 g2 hc0 hc1 lc
  unfold qtNf
  dsimp only
  generalize ExecFloat.Binary.sub l1 (ExecFloat.Binary.sub (ExecFloat.Binary.add h1 l1 m) h1 m) m =
    e1 at fe1 ee1 ⊢
  generalize ExecFloat.Binary.sub l2 (ExecFloat.Binary.sub (ExecFloat.Binary.add h2 l2 m) h2 m) m =
    e2 at fe2 ee2 ⊢
  generalize ExecFloat.Binary.add h1 l1 m = N at fN eN ee1 ⊢
  generalize hDd : ExecFloat.Binary.add h2 l2 m = D at fD eD ee2 ⊢
  have gD : OnGrid (val D) := onGrid_val fD
  clear hDd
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
  have bD2 : |val D| ≤ 10 := by
    have := abs_sub_abs_le_abs_sub (val D) C; linarith only [this, eD, hCb]
  have hD0 : 0 < |val D| := by linarith only [bD1, hCa]
  have hD0' : val D ≠ 0 := abs_pos.1 hD0
  obtain ⟨f1', v1'⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at v1'
  have hinv : |1 / val D| ≤ 2 ^ 72 := by
    rw [abs_div, abs_one, div_le_iff₀ hD0]; linarith only [bD1, hCa]
  have hinv0 : 1 / 10 ≤ |1 / val D| := by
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
  have bN : |val N| ≤ 10 := by
    have := abs_sub_abs_le_abs_sub (val N) S; linarith only [this, eN, hSb]
  -- `q`
  have bNri : |val N * val ri| ≤ 2 ^ 77 := by
    rw [abs_mul]; exact (mul_le_mul bN bri (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fq, vq⟩ := mulM_spec m fN fri (bNri.trans (le_trans (by norm_num) big))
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
  generalize ExecFloat.Binary.mul N ri m = q at fq eqr ⊢
  have bq : |val q| ≤ 2 ^ 78 := by
    have := abs_sub_abs_le_abs_sub (val q) (val N * val ri)
    linarith only [this, eqr, bNri]
  have hsc : 1 / 2 ^ 300 ≤ |S| := le_trans (by norm_num) hSa
  have hSC : 1 / 2 ^ 300 ≤ |S / C| := by
    rw [abs_div, le_div_iff₀ (abs_pos.2 hC0)]
    linarith only [hSa, hCb]
  -- `p = qD` rounded, near `N`
  have hqlo : 1 / 2 ^ 77 ≤ |val q| := by
    have := abs_sub_abs_le_abs_sub (val N * val ri) (val q); rw [abs_sub_comm] at this
    linarith only [this, eqr, hNrilo]
  have low : ∀ {y : ℝ}, 1 / 2 ^ 100 ≤ |y| → (2 : ℝ) ^ (-484 : ℤ) ≤ |y| := fun h =>
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-484 : ℤ) ≤ -100)).trans
      (le_trans (by norm_num) h)
  have p500 : (2 : ℝ) ^ 78 ≤ 2 ^ (500 : ℤ) := by
    rw [show (2 : ℝ) ^ 78 = 2 ^ (78 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fp, fpe, vpe⟩ := peM_spec m false fq fD
    (.inr (low (le_trans (by norm_num) hqlo))) (bq.trans p500)
    (.inr (low (le_trans (by linarith only [hCa]) bD1 : 1 / 2 ^ 100 ≤ |val D|)))
    (bD2.trans (le_trans (by norm_num) p500))
  have bqD : |val q * val D| ≤ 2 ^ 82 := by
    rw [abs_mul]; exact (mul_le_mul bq bD2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨-, vp⟩ := mulM_spec m fq fD (bqD.trans (le_trans (by norm_num) big))
  -- `q·D` is `N` up to `2^-50` of it
  have hqD : |val q * val D - val N| ≤ 1 / 2 ^ 49 * |val N| := by
    have e : val q * val D - val N =
        (val q - val N * val ri) * val D + val N * (val ri * val D - 1) := by ring
    have h1 : |(val q - val N * val ri) * val D| ≤ 1 / 2 ^ 51 * (|val N| * |val ri * val D|) := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right eqr (abs_nonneg _)).trans (le_of_eq ?_)
      rw [mul_assoc, abs_mul (val N), abs_mul (val ri), mul_assoc]
    have h2 : |val ri * val D| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (val ri * val D) 1; rw [abs_one] at this
      linarith only [this, hriD]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (val N))
    have h4 : |val N * (val ri * val D - 1)| ≤ |val N| * (1 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hriD (abs_nonneg _)
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [h1, h3, h4, abs_nonneg (val N)]
  have hpN : |val (ExecFloat.Binary.mul q D m) - val N| ≤ 1 / 2 ^ 47 * |val N| := by
    have h := roundAtM_relErr m (z := val q * val D) (by
      rw [abs_mul]
      refine le_trans ?_ (mul_le_mul hqlo (le_trans (by linarith only [hCa]) bD1 :
        1 / 2 ^ 100 ≤ |val D|) (by norm_num) (abs_nonneg _))
      rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by norm_num]; norm_num)
    rw [← vp] at h
    have h1 : 2 * u * |val q * val D| ≤ 1 / 2 ^ 51 * |val q * val D| :=
      mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) (abs_nonneg _)
    have h2 := abs_sub_abs_le_abs_sub (val q * val D) (val N)
    have h3 := abs_sub_le (val (ExecFloat.Binary.mul q D m)) (val q * val D) (val N)
    generalize 2 * u * |val q * val D| = e at h h1
    generalize |val (ExecFloat.Binary.mul q D m) - val q * val D| = A at h h3
    generalize |val q * val D - val N| = B at h2 h3 hqD
    generalize |val q * val D| = Q at h1 h2
    generalize |val (ExecFloat.Binary.mul q D m) - val N| = G at h3 ⊢
    have := abs_nonneg (val N)
    generalize |val N| = n at h2 hqD this ⊢
    linarith only [h, h1, h2, h3, hqD, this]
  -- so `N - p` is exact
  have gN : OnGrid (val N) := onGrid_val fN
  have gp : OnGrid (val (ExecFloat.Binary.mul q D m)) := onGrid_val fp
  generalize ExecFloat.Binary.mul q D m = p at fp fpe vpe hpN gp ⊢
  have gNp : OnGrid (val N - val p) := by
    have h := abs_le.1 hpN
    have key : (val N ≤ 2 * val p ∧ val p ≤ 2 * val N) ∨
        (-val N ≤ 2 * -val p ∧ -val p ≤ 2 * -val N) := by
      rcases le_total 0 (val N) with h0 | h0
      · rw [abs_of_nonneg h0] at h
        exact .inl ⟨by linarith only [h.1, h0], by linarith only [h.2, h0]⟩
      · rw [abs_of_nonpos h0] at h
        exact .inr ⟨by linarith only [h.2, h0], by linarith only [h.1, h0]⟩
    rcases key with ⟨a, b⟩ | ⟨a, b⟩
    · rw [← sterbenz gN gp a b]; exact onGrid_roundAt _
    · have h' : OnGrid (-val N - -val p) := by
        rw [← sterbenz (onGrid_neg gN) (onGrid_neg gp) a b]; exact onGrid_roundAt _
      have := onGrid_neg h'
      rwa [show -(-val N - -val p) = val N - val p by ring] at this
  have bNp : |val N - val p| ≤ 1 := by
    rw [abs_sub_comm]; linarith only [hpN, bN]
  have big2 : (2 : ℝ) ^ 84 * 2 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 84 * 2 = 2 ^ (85 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fd, vd⟩ := subM_exact m fN fp (bNp.trans (le_trans (by norm_num) big)) gNp
  have eqa : val (ExecFloat.Binary.sub N p m) - val (peM m false q D p) = val N - val q * val D := by
    rw [vd, vpe]; ring
  have bra : |val N - val q * val D| ≤ 2 ^ 83 := by
    refine (abs_sub _ _).trans ?_; linarith only [bN, bqD]
  obtain ⟨fa, va⟩ := subM_spec m fd fpe (by rw [eqa]; linarith only [bra, big2])
  rw [eqa] at va
  have ea := Mathri.Tan.qt_rel (by rw [va]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.sub (ExecFloat.Binary.sub N p m) (peM m false q D p) m) -
      (val N - val q * val D)| ≤ _) hsc
  generalize ExecFloat.Binary.sub (ExecFloat.Binary.sub N p m) (peM m false q D p) m = a at fa ea ⊢
  have ba : |val a| ≤ 2 ^ 84 := by
    have h := abs_sub_abs_le_abs_sub (val a) (val N - val q * val D)
    linarith only [h, ea, bra, hSb]
  have be1 : |val e1| ≤ 1 := by
    have h := abs_sub_abs_le_abs_sub (val e1) (S - val N)
    have h' : |S - val N| ≤ 1 / 2 ^ 51 * |S| := by rw [abs_sub_comm]; exact eN
    linarith only [h, h', ee1, hSb]
  have be2 : |val e2| ≤ 10 / 2 ^ 51 := by
    have h := abs_sub_abs_le_abs_sub (val e2) (C - val D)
    have h' : |C - val D| ≤ 1 / 2 ^ 51 * |C| := by rw [abs_sub_comm]; exact eD
    linarith only [h, h', ee2, hCb]
  have bae : |val a + val e1| ≤ 2 ^ 84 + 1 := (abs_add_le _ _).trans (add_le_add ba be1)
  have big3 : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fb, vb⟩ := addM_spec m fa fe1 (bae.trans (le_trans (by norm_num) big3))
  have eb := Mathri.Tan.qt_rel (by rw [vb]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.add a e1 m) - (val a + val e1)| ≤ _) hsc
  generalize ExecFloat.Binary.add a e1 m = b at fb eb ⊢
  have bb : |val b| ≤ 2 ^ 86 := by
    have h := abs_sub_abs_le_abs_sub (val b) (val a + val e1)
    linarith only [h, eb, bae, hSb]
  -- `q·e2`, rounded, then subtracted
  have bqe : |val q * val e2| ≤ 2 ^ 78 := by
    rw [abs_mul]
    exact (mul_le_mul bq (be2.trans (by norm_num : (10 : ℝ) / 2 ^ 51 ≤ 1)) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  obtain ⟨fm, vm⟩ := mulM_spec m fq fe2 (bqe.trans (le_trans (by norm_num) big))
  have em := Mathri.Tan.qt_rel (by rw [vm]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.mul q e2 m) - val q * val e2| ≤ _) hsc
  -- `q·e2` is within `2^-99` of `S`
  have hqeS : |val q * val e2| ≤ 1001 / 1000 / 2 ^ 51 * |S| := by
    have h1 : |val e2| ≤ 10001 / 10000 / 2 ^ 51 * |val D| := by
      have h := abs_sub_abs_le_abs_sub (val e2) (C - val D)
      have h' : |C - val D| ≤ 1 / 2 ^ 51 * |C| := by rw [abs_sub_comm]; exact eD
      linarith only [h, h', ee2, bD1, abs_nonneg C]
    have h2 : |val q * val D| ≤ 10001 / 10000 * |S| := by
      have h := abs_sub_abs_le_abs_sub (val q * val D) (val N)
      have h' := abs_sub_abs_le_abs_sub (val N) S
      linarith only [h, h', hqD, eN, abs_nonneg S]
    have h3 : |val q * val e2| ≤ 10001 / 10000 / 2 ^ 51 * |val q * val D| := by
      rw [abs_mul, abs_mul]
      calc |val q| * |val e2| ≤ |val q| * (10001 / 10000 / 2 ^ 51 * |val D|) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = _ := by ring
    linarith only [h2, h3, abs_nonneg S]
  generalize ExecFloat.Binary.mul q e2 m = w at fm em ⊢
  have bw : |val w| ≤ 2 ^ 80 := by
    have h := abs_sub_abs_le_abs_sub (val w) (val q * val e2)
    linarith only [h, em, bqe, hSb]
  have bbw : |val b - val w| ≤ 2 ^ 87 := by
    refine (abs_sub _ _).trans ?_; linarith only [bb, bw]
  obtain ⟨fn, vn⟩ := subM_spec m fb fm (bbw.trans (le_trans (by norm_num) big3))
  have en0 := Mathri.Tan.qt_rel (by rw [vn]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.sub b w m) - (val b - val w)| ≤ _) hsc
  generalize ExecFloat.Binary.sub b w m = num at fn en0 ⊢
  have en : |val num - (-val q * val e2 + val b)| ≤
      1 / 2 ^ 51 * |-val q * val e2 + val b| + 1 / 2 ^ 101 * |S| := by
    have e1' : val num - (-val q * val e2 + val b) =
        (val num - (val b - val w)) - (val w - val q * val e2) := by ring
    have e2' : val b - val w = (-val q * val e2 + val b) - (val w - val q * val e2) := by ring
    have h1 := abs_sub (val num - (val b - val w)) (val w - val q * val e2)
    have h2 := abs_sub (-val q * val e2 + val b) (val w - val q * val e2)
    rw [← e1'] at h1
    rw [← e2'] at h2
    linarith only [h1, h2, en0, em, hqeS, abs_nonneg S, abs_nonneg (-val q * val e2 + val b)]
  have bnum : |val num| ≤ 2 ^ 88 := by
    have h := abs_sub_abs_le_abs_sub (val num) (val b - val w)
    linarith only [h, en0, bbw, hSb]
  have bnr : |val num * val ri| ≤ 2 ^ 161 := by
    rw [abs_mul]; exact (mul_le_mul bnum bri (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have big4 : (2 : ℝ) ^ 170 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 170 = 2 ^ (170 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨ft, vt⟩ := mulM_spec m fn fri (bnr.trans (le_trans (by norm_num) big4))
  have et := Mathri.Tan.qt_rel (by rw [vt]; exact roundAtM_err m _ :
    |val (ExecFloat.Binary.mul num ri m) - val num * val ri| ≤ _) hSC
  generalize ExecFloat.Binary.mul num ri m = t at ft et ⊢
  obtain ⟨H1, H2⟩ := Mathri.Tan.qt_real hS0 hC0 eN eD ee1 ee2 (hriD.trans (by norm_num)) eqr
    ea eb en et
  exact ⟨fq, ft, H1, H2⟩

end Mathri.Sinh
