/-
`Mathri.Atan.am_far` for the FMA-free `anfFar`, up to `2^80`.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Fn
public import Mathri.Atan.F64.AnyMode.NoFma.KernelSpec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem anf_big : (2 : ℝ) ^ 450 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 450 = 2 ^ (450 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **Above `255`**: `π/2` minus the kernel at `1/a`. -/
theorem anf_far (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 255 ≤ val a)
    (h1 : val a ≤ 2 ^ 80) :
    Fin64 (anfFar m a).1 ∧ Fin64 (anfFar m a).2 ∧
      |val (anfFar m a).1 + val (anfFar m a).2 - arctan (val a)| ≤ 1 / 2 ^ 68 ∧
      |val (anfFar m a).2| ≤ 1 / 2 ^ 20 := by
  have ha : 0 < val a := by linarith only [h0]
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fH, vH⟩ := sp64_PI2h
  obtain ⟨fL, vL⟩ := sp64_PI2l
  have ia : 1 / val a ≤ 1 / 255 := one_div_le_one_div_of_le (by norm_num) h0
  have ia80 : 1 / 2 ^ 80 ≤ 1 / val a := one_div_le_one_div_of_le ha h1
  have ia0 : 1 / 2 ^ 400 ≤ 1 / val a := le_trans (by norm_num) ia80
  have iap : 0 < 1 / val a := by positivity
  have big1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  unfold anfFar
  dsimp only
  obtain ⟨fq, eq'⟩ := divM_err m f1 fa ha.ne' (by
    rw [v1, abs_of_pos iap]; linarith only [ia, big1])
  have eq := am_weaken eq'
  rw [v1, abs_of_pos iap] at eq
  generalize ExecFloat.Binary.div (d64 wOne64) a m = q at *
  have qe := abs_le.1 eq
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / val a / 2 ^ 500 := by
    have := div_le_div_of_nonneg_right ia0 (show (0 : ℝ) ≤ 2 ^ 500 by positivity)
    refine le_trans ?_ this
    norm_num
  have q0 : 1 / val a * (1 - 1 / 2 ^ 51) ≤ val q := by linarith only [qe.1, tiny, iap]
  have q1 : val q ≤ 1 / val a * (1 + 1 / 2 ^ 51) := by linarith only [qe.2, tiny, iap]
  have qp : 0 < val q := lt_of_lt_of_le (mul_pos iap (by norm_num)) q0
  have q200 : val q ≤ 1 / 254 := by linarith only [q1, ia]
  have q500 : 1 / 2 ^ 500 ≤ val q := by linarith only [q0, ia0]
  have bq : |val q| ≤ 1 := by rw [abs_of_pos qp]; linarith only [q200]
  -- the remainder
  have hqa : |val q * val a - 1| ≤ 1 / 2 ^ 51 := by
    have e : val q * val a - 1 = (val q - 1 / val a) * val a := by
      rw [sub_mul, one_div_mul_cancel ha.ne']
    rw [e, abs_mul, abs_of_pos ha]
    have h : |val q - 1 / val a| ≤ 1 / val a / 2 ^ 51 := by
      rw [abs_le]; constructor <;> linarith only [q0, q1]
    have := mul_le_mul_of_nonneg_right h ha.le
    have e2 : 1 / val a / 2 ^ 51 * val a = 1 / 2 ^ 51 := by field_simp
    linarith only [this, e2]
  have q90 : 1 / 2 ^ 90 ≤ val q := by
    refine le_trans ?_ q0
    refine le_trans (b := 1 / 2 ^ 80 * (1 - 1 / 2 ^ 51)) (by norm_num) ?_
    exact mul_le_mul_of_nonneg_right ia80 (by norm_num)
  obtain ⟨frm, vrm⟩ := anfE_spec m (neg_fin fq) fa f1
    (.inr (by
      rw [val_neg fq, abs_neg, abs_of_pos qp]
      exact le_trans (by norm_num) q90))
    (by rw [val_neg fq, abs_neg]; exact bq.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
    (.inr (by rw [abs_of_pos ha]; exact le_trans (by norm_num) h0))
    (by rw [abs_of_pos ha]; exact h1.trans (by norm_num))
    (.inr (by rw [v1]; norm_num)) (by rw [v1]; norm_num) (by
      rw [val_neg fq, v1, show -val q * val a + 1 = -(val q * val a - 1) by ring, abs_neg, abs_one]
      exact hqa.trans (by norm_num))
  have erm := am_weaken (roundAtM_err m (-val q * val a + 1))
  rw [val_neg fq, v1] at vrm
  rw [← vrm] at erm
  generalize anfE m (-q) a (d64 wOne64) = rm at *
  obtain ⟨E, hE⟩ : ∃ E, E = -val q * val a + 1 := ⟨_, rfl⟩
  rw [← hE] at erm
  have bE : |E| ≤ 1 / 2 ^ 51 := by
    rw [show E = -(val q * val a - 1) by rw [hE]; ring, abs_neg]; exact hqa
  have dE : |val rm - E| ≤ 1 / 2 ^ 102 := by linarith only [erm, bE]
  have brm : |val rm| ≤ 1 / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub (val rm) E
    linarith only [this, dE, bE]
  have brm1 : |val rm| ≤ 1 := brm.trans (by norm_num)
  obtain ⟨fql, eql, -⟩ := am_mulM m frm fq brm1 bq (by norm_num)
  generalize ExecFloat.Binary.mul rm q m = ql at *
  have prm : |val rm * val q| ≤ val q / 2 ^ 50 := by
    rw [abs_mul, abs_of_pos qp]
    have := mul_le_mul_of_nonneg_right brm qp.le
    linarith only [this]
  have tq : (1 : ℝ) / 2 ^ 1000 ≤ val q / 2 ^ 400 := by
    have := div_le_div_of_nonneg_right q500 (show (0 : ℝ) ≤ 2 ^ 400 by positivity)
    refine le_trans ?_ this
    norm_num
  have dql : |val ql - val rm * val q| ≤ val q / 2 ^ 100 := by linarith only [eql, prm, tq, qp]
  have bql : |val ql| ≤ val q / 2 ^ 49 := by
    have := abs_sub_abs_le_abs_sub (val ql) (val rm * val q)
    linarith only [this, dql, prm, qp]
  -- `q + ql` is `1/a`
  have eia : |val q + val ql - 1 / val a| ≤ 1 / 2 ^ 90 := by
    have e : val q + val ql - 1 / val a =
        (val ql - val rm * val q) + (val rm - E) * val q - E * (1 / val a - val q) := by
      rw [hE]; field_simp; ring
    have t1 : |(val rm - E) * val q| ≤ 1 / 2 ^ 102 * 1 := am_mul dE bq
    have t2 : |1 / val a - val q| ≤ 1 / 2 ^ 51 := by
      rw [abs_le]; constructor <;> linarith only [q0, q1, ia]
    have t3 : |E * (1 / val a - val q)| ≤ 1 / 2 ^ 51 * (1 / 2 ^ 51) := am_mul bE t2
    have s1 := abs_sub ((val ql - val rm * val q) + (val rm - E) * val q)
      (E * (1 / val a - val q))
    have s2 := abs_add_le (val ql - val rm * val q) ((val rm - E) * val q)
    rw [e]
    linarith only [s1, s2, t1, t3, dql, q200]
  -- the kernel, `ql` within `q/2^50`
  have bql' : |val ql| ≤ val q / 2 ^ 50 := by
    have h : |val rm| ≤ 3 / 2 ^ 52 := by
      have := abs_sub_abs_le_abs_sub (val rm) E
      linarith only [this, dE, bE]
    have p : |val rm * val q| ≤ 3 / 2 ^ 52 * val q := am_mul h (abs_of_pos qp).le
    have := abs_sub_abs_le_abs_sub (val ql) (val rm * val q)
    linarith only [this, dql, p, qp]
  obtain ⟨fth, ftl, et, etl⟩ := anfK_spec m fq fql q500 (lt_of_le_of_lt q200 (by norm_num))
    (bql'.trans (div_le_div_of_nonneg_left qp.le (by norm_num) (by norm_num)))
  generalize anfK m q ql = t at *
  have qql := abs_le.1 bql
  have s0 : 0 < val q + val ql := by linarith only [qql.1, qp]
  have As : arctan (val q + val ql) ≤ 1 / 128 := by
    have := arctan_le_self s0.le
    linarith only [this, qql.2, q200]
  have As0 : 0 ≤ arctan (val q + val ql) := arctan_nonneg.2 s0.le
  have Ai : |arctan (val q + val ql) - arctan (1 / val a)| ≤ 1 / 2 ^ 90 := by
    have p : 0 ≤ (val q + val ql) * (1 / val a) := (mul_pos s0 iap).le
    refine (Mathri.Real.abs_arctan_sub_le (by linarith only [p])).trans ?_
    refine (div_le_self (abs_nonneg _) (by linarith only [p])).trans eia
  have dt : |val t.1 + val t.2 - arctan (1 / val a)| ≤ 1 / 2 ^ 69 := by
    have := abs_sub_le (val t.1 + val t.2) (arctan (val q + val ql)) (arctan (1 / val a))
    linarith only [this, et, As, Ai]
  have bt2 : |val t.2| ≤ 1 / 2 ^ 22 := by linarith only [etl, As]
  have bt1 : |val t.1| ≤ 1 / 64 := by
    have h1 := abs_le.1 et
    have h2 := abs_le.1 bt2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, As, As0]
  have vH2 : |val (d64 wPI2h)| ≤ 2 := by rw [vH]; norm_num [abs_of_nonneg]
  have vH1 : 3 / 2 ≤ val (d64 wPI2h) := by rw [vH]; norm_num
  have big2 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) anf_big
  -- `h = π/2 - th`
  have rsub : |val (d64 wPI2h) - val t.1| ≤ 2 ^ (1023 : ℤ) :=
    ((abs_sub _ _).trans (add_le_add vH2 bt1)).trans (le_trans (by norm_num) big2)
  obtain ⟨fh, eh'⟩ := subM_err m fH fth rsub
  have vh := (subM_spec m fH fth rsub).2
  have eh := am_weaken eh'
  have gh : OnGrid (val (d64 wPI2h) - val (ExecFloat.Binary.sub (d64 wPI2h) t.1 m)) := by
    rw [vh, sub_eq_add_neg]
    refine f2s_first_onGrid m (onGrid_val fH) (onGrid_neg (onGrid_val fth)) ?_ ?_
    · rw [abs_neg, abs_of_pos (by linarith only [vH1] : (0 : ℝ) < val (d64 wPI2h))]
      linarith only [bt1, vH1]
    · rw [abs_of_pos (by linarith only [vH1] : (0 : ℝ) < val (d64 wPI2h))]
      exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
        (by linarith only [vH1])
  generalize ExecFloat.Binary.sub (d64 wPI2h) t.1 m = h at *
  have vH4 : val (d64 wPI2h) ≤ 8 / 5 := by rw [vH]; norm_num
  have dh : |val (d64 wPI2h) - val t.1| ≤ 2 := by
    have := abs_le.1 bt1
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, vH4, vH1]
  have bh : |val h| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val h) (val (d64 wPI2h) - val t.1)
    linarith only [this, eh, dh]
  -- the rounding error of `h`
  obtain ⟨fd, vd⟩ := subM_exact m fH fh
    (((abs_sub _ _).trans (add_le_add vH2 bh)).trans (le_trans (by norm_num) anf_big)) gh
  have bd : |val (ExecFloat.Binary.sub (d64 wPI2h) h m)| ≤ 1 / 32 := by
    have h1 := abs_le.1 bt1
    have h2 := abs_le.1 eh
    rw [vd, abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, dh]
  generalize ExecFloat.Binary.sub (d64 wPI2h) h m = d at *
  have rsub2 : |val d - val t.1| ≤ 2 ^ (1023 : ℤ) :=
    ((abs_sub _ _).trans (add_le_add bd bt1)).trans (le_trans (by norm_num) big2)
  obtain ⟨fe, ee'⟩ := subM_err m fd fth rsub2
  have ee := am_weaken ee'
  generalize ExecFloat.Binary.sub d t.1 m = e at *
  have vH3 : |val (d64 wPI2l)| ≤ 1 / 2 ^ 53 := by rw [vL]; norm_num [abs_of_nonneg]
  have rsub3 : |val (d64 wPI2l) - val t.2| ≤ 2 ^ (1023 : ℤ) :=
    ((abs_sub _ _).trans (add_le_add vH3 bt2)).trans (le_trans (by norm_num) big2)
  obtain ⟨fc, ec'⟩ := subM_err m fL ftl rsub3
  have ec := am_weaken ec'
  generalize ExecFloat.Binary.sub (d64 wPI2l) t.2 m = c at *
  have s3 : |val (d64 wPI2l) - val t.2| ≤ 1 / 2 ^ 21 :=
    ((abs_sub _ _).trans (add_le_add vH3 bt2)).trans (by norm_num)
  have bc : |val c| ≤ 1 / 2 ^ 20 - 1 / 2 ^ 30 := by
    have := abs_sub_abs_le_abs_sub (val c) (val (d64 wPI2l) - val t.2)
    linarith only [this, ec, s3]
  have bde : |val d - val t.1| ≤ 1 / 2 ^ 50 := by
    have e1 : val d - val t.1 = (val (d64 wPI2h) - val t.1) - val h := by rw [vd]; ring
    have h2 := abs_sub_comm (val h) (val (d64 wPI2h) - val t.1)
    rw [e1]; linarith only [eh, dh, h2]
  have be : |val e| ≤ 1 / 2 ^ 49 := by
    have := abs_sub_abs_le_abs_sub (val e) (val d - val t.1)
    linarith only [this, ee, bde]
  obtain ⟨fl, el, -⟩ := am_addM m fc fe bc be (by norm_num)
  generalize ExecFloat.Binary.add c e m = l at *
  have sce : |val c + val e| ≤ 1 / 2 ^ 20 - 1 / 2 ^ 31 :=
    ((abs_add_le _ _).trans (add_le_add bc be)).trans (by norm_num)
  refine ⟨fh, fl, ?_, ?_⟩
  · have hp := arctan_inv_of_pos ha
    rw [inv_eq_one_div] at hp
    have pi2 := (abs_le.1 sp64_pi2.1)
    have d1 : |val e - (val d - val t.1)| ≤ 1 / 2 ^ 100 := by linarith only [ee, bde]
    have d2 : |val c - (val (d64 wPI2l) - val t.2)| ≤ 1 / 2 ^ 72 := by linarith only [ec, s3]
    have d3 : |val l - (val c + val e)| ≤ 1 / 2 ^ 71 := by linarith only [el, sce]
    have a1 := abs_le.1 d1
    have a2 := abs_le.1 d2
    have a3 := abs_le.1 d3
    have a4 := abs_le.1 dt
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, vd, hp,
      pi2.1, pi2.2]
  · have := abs_sub_abs_le_abs_sub (val l) (val c + val e)
    linarith only [this, el, sce]

end Mathri.Atan
