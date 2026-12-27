/-
The residual of the logarithm of `logit`.
-/
module

public import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogit.Main
import Mathri.Log.F64.AnyMode.NoFma.Sizes
import Mathri.Log.F64.AnyMode.NoFma.Spec
import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.Log.F64.CR.FastData
import Mathri.Log.F64.CR.NoFma.Data
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Main
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Ends
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.ModeDiv
import Mathri.F64.ModeOut
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Exprel.F64.AnyMode Mathri.Log
  Mathri.Log.LFN Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000


/-- The split of a positive normal `a`. -/
theorem split {a : Binary64} (fa : Fin64 a) (a0 : 1 / 2 ^ 500 ≤ val a) (a1 : val a ≤ 2 ^ 500)
    (m : Mode) :
    Fin64 (hi a 27) ∧ (∃ M e : ℤ, val (hi a 27) = M * 2 ^ e ∧ |M| < 2 ^ 26) ∧
      val a * (1 - 1 / 2 ^ 25) ≤ val (hi a 27) ∧ val (hi a 27) ≤ val a ∧
      Fin64 (ExecFloat.Binary.sub a (hi a 27) m) ∧
      val (ExecFloat.Binary.sub a (hi a 27) m) = val a - val (hi a 27) ∧
      |val a - val (hi a 27)| ≤ val a / 2 ^ 25 := by
  have p : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨fh, ⟨M, e, hM, hMb, -⟩, g, bl, bh⟩ := hi_spec fa (.inr (by
    rw [abs_of_pos p]
    refine le_trans ?_ a0
    rw [show (1 : ℝ) / 2 ^ 500 = 2 ^ (-500 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))) 27 (by norm_num)
  rw [abs_of_pos p] at bl bh
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num,
    show (1 : ℝ) / 2 ^ 25 * val a = val a / 2 ^ 25 by ring] at bl
  have bl' := abs_le.1 bl
  have e2 : val a * (1 - 1 / 2 ^ 25) = val a - val a / 2 ^ 25 := by ring
  have lo : val a * (1 - 1 / 2 ^ 25) ≤ val (hi a 27) := by linarith only [bl'.2, e2]
  have up : val (hi a 27) ≤ val a := (le_abs_self _).trans bh
  have small : val a / 2 ^ 25 ≤ val a := div_le_self p.le (one_le_pow₀ (by norm_num))
  obtain ⟨fl, vl⟩ := subM_exact m fa fh (by
    refine big1' (bl.trans (small.trans a1))) g
  exact ⟨fh, ⟨M, e, hM, by simpa using hMb⟩, lo, up, fl, vl, bl⟩
where
  big1' {z : ℝ} (h : z ≤ 2 ^ 500) : z ≤ 2 ^ (1023 : ℤ) :=
    h.trans ((zpow_natCast (2 : ℝ) 500).symm.le.trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- The residual `x - q*d`, from the halves of `q` and of `d`. -/
theorem resid (m : Mode) {x d q : Binary64} (fx : Fin64 x) (fd : Fin64 d) (fq : Fin64 q)
    (h0 : 1 / 2 ^ 400 ≤ val x) (h1 : val x < 1) (d54 : 1 / 2 ^ 54 ≤ val d) (dhi : val d ≤ 1)
    (qlo2 : 1 / 2 ^ 402 ≤ val q) (qhi : val q ≤ 2 ^ 55)
    (qd : |val x - val q * val d| ≤ val x / 2 ^ 52) :
    let qh := hi q 27
    let dh := hi d 27
    let ql := ExecFloat.Binary.sub q qh m
    let dl := ExecFloat.Binary.sub d dh m
    let r := ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub
      (ExecFloat.Binary.sub x (ExecFloat.Binary.mul qh dh m) m) (ExecFloat.Binary.mul qh dl m) m)
      (ExecFloat.Binary.mul ql dh m) m) (ExecFloat.Binary.mul ql dl m) m
    Fin64 r ∧ |val r - (val x - val q * val d)| ≤ val x / 2 ^ 69 := by
  intro qh0' dh0' ql0' dl0' r0'
  have gx := onGrid_val fx
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have d0 : 0 < val d := lt_of_lt_of_le (by positivity) d54
  have q0 : 0 < val q := lt_of_lt_of_le (by positivity) qlo2
  have c200 : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
  have four : (4 : ℝ) ≤ 2 ^ 200 :=
    le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- the splits
  have big500 : (2 : ℝ) ^ 55 ≤ 2 ^ 500 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have one500 : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
  obtain ⟨fdh, ⟨Md, ed', hMd, bMd⟩, dhlo, dhup, fdl, vdl, bdl⟩ :=
    split fd ((tn (by norm_num)).trans d54) (dhi.trans one500) m
  obtain ⟨fqh, ⟨Mq, eq', hMq, bMq⟩, qhlo, qhup, fql, vql, bql⟩ :=
    split fq ((tn (by norm_num)).trans qlo2) (qhi.trans big500) m
  obtain ⟨dh, hdh⟩ : ∃ v, v = hi d 27 := ⟨_, rfl⟩
  obtain ⟨qh, hqh⟩ : ∃ v, v = hi q 27 := ⟨_, rfl⟩
  rw [← hdh] at fdh hMd dhlo dhup fdl vdl bdl
  rw [← hqh] at fqh hMq qhlo qhup fql vql bql
  obtain ⟨dl, hdl⟩ : ∃ v, v = ExecFloat.Binary.sub d dh m := ⟨_, rfl⟩
  obtain ⟨ql, hql⟩ : ∃ v, v = ExecFloat.Binary.sub q qh m := ⟨_, rfl⟩
  rw [← hdl] at fdl vdl
  rw [← hql] at fql vql
  rw [← vdl] at bdl
  rw [← vql] at bql
  have half : (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 25 := by norm_num
  have dh0 : val d / 2 ≤ val dh := by
    have := mul_le_mul_of_nonneg_left half d0.le
    linarith only [this, dhlo]
  have qh0 : val q / 2 ≤ val qh := by
    have := mul_le_mul_of_nonneg_left half q0.le
    linarith only [this, qhlo]
  have dhp : 0 < val dh := by linarith only [dh0, d0]
  have qhp : 0 < val qh := by linarith only [qh0, q0]
  have g1 : OnGrid (val qh * val dh) := by
    have t : ∀ z : ℝ, 1 / 2 ^ 403 ≤ z → (2 : ℝ) ^ (-500 : ℤ) ≤ |z| := by
      intro z hz
      have z0 : 0 < z := lt_of_lt_of_le (by positivity) hz
      rw [abs_of_pos z0, show (2 : ℝ) ^ (-500 : ℤ) = 1 / 2 ^ 500 by rw [zpow_neg, one_div]; norm_cast]
      exact (tn (by norm_num)).trans hz
    have a : 1 / 2 ^ 403 ≤ val qh := by
      have e1 : (1 : ℝ) / 2 ^ 402 / 2 = 1 / 2 ^ 403 := by ring
      have := div_le_div_of_nonneg_right qlo2 (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this, e1, qh0]
    have b : 1 / 2 ^ 403 ≤ val dh := by
      have e1 : (1 : ℝ) / 2 ^ 54 / 2 = 1 / 2 ^ 55 := by ring
      have := div_le_div_of_nonneg_right d54 (by norm_num : (0 : ℝ) ≤ 2)
      exact (tn (a := 55) (b := 403) (by norm_num)).trans (by linarith only [this, e1, dh0])
    exact onGrid_mul_split hMq hMd (bMq.trans (by norm_num)) bMd (t _ a) (t _ b)
  -- the products
  have qdx : val q * val d ≤ val x * 2 := by
    have := (abs_le.1 qd).1
    have s : val x / 2 ^ 52 ≤ val x := div_le_self x0.le (one_le_pow₀ (by norm_num))
    linarith only [this, s]
  have prod : ∀ a b : Binary64, Fin64 a → Fin64 b → ∀ A B : ℝ, |val a| ≤ A → |val b| ≤ B →
      A * B ≤ val x * 4 →
      Fin64 (ExecFloat.Binary.mul a b m) ∧ |val a * val b| ≤ A * B ∧
        |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ A * B / 2 ^ 52 + 1 / 2 ^ 1000 := by
    intro a b fa fb A B ha hb hAB
    have m1 : |val a * val b| ≤ A * B := by
      rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
    obtain ⟨f, v⟩ := mulM_spec m fa fb (big1 (m1.trans (hAB.trans (by linarith only [h1, four]))))
    refine ⟨f, m1, ?_⟩
    rw [v]
    refine (qm_err m _).trans ?_
    have := mul_le_mul_of_nonneg_left m1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [this]
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ val x / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by positivity))
    rw [div_div, ← pow_add]
    exact tn (by norm_num)
  have adh : |val dh| ≤ val d := by rw [abs_of_pos dhp]; exact dhup
  have aqh : |val qh| ≤ val q := by rw [abs_of_pos qhp]; exact qhup
  have scale : ∀ i j : ℕ, val q / 2 ^ i * (val d / 2 ^ j) = val q * val d / 2 ^ (i + j) := by
    intro i j; rw [div_mul_div_comm, ← pow_add]
  have le4 : ∀ i : ℕ, val q * val d / 2 ^ i ≤ val x * 4 := by
    intro i
    have := div_le_self (mul_pos q0 d0).le (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ i)
    linarith only [this, qdx, x0]
  obtain ⟨f11, m11, e11⟩ := prod qh dh fqh fdh _ _ aqh adh (by linarith only [qdx, x0])
  obtain ⟨f12, m12, e12⟩ := prod qh dl fqh fdl _ _ aqh bdl (by
    have := scale 0 25; rw [pow_zero, div_one, Nat.zero_add] at this
    rw [this]; exact le4 _)
  obtain ⟨f21, m21, e21⟩ := prod ql dh fql fdh _ _ bql adh (by
    have := scale 25 0; rw [pow_zero, div_one, Nat.add_zero] at this
    rw [this]; exact le4 _)
  obtain ⟨f22, m22, e22⟩ := prod ql dl fql fdl _ _ bql bdl (by rw [scale 25 25]; exact le4 _)
  obtain ⟨p11, h11⟩ : ∃ v, v = ExecFloat.Binary.mul qh dh m := ⟨_, rfl⟩
  obtain ⟨p12, h12⟩ : ∃ v, v = ExecFloat.Binary.mul qh dl m := ⟨_, rfl⟩
  obtain ⟨p21, h21⟩ : ∃ v, v = ExecFloat.Binary.mul ql dh m := ⟨_, rfl⟩
  obtain ⟨p22, h22⟩ : ∃ v, v = ExecFloat.Binary.mul ql dl m := ⟨_, rfl⟩
  rw [← h11] at f11 e11
  rw [← h12] at f12 e12
  rw [← h21] at f21 e21
  rw [← h22] at f22 e22
  have v11 : val p11 = val qh * val dh := by
    rw [h11]; exact (mulM_exact m fqh fdh (big1 (m11.trans (by linarith only [qdx, h1, four]))) g1).2
  have B12 : val q * (val d / 2 ^ 25) ≤ val x / 2 ^ 24 := by
    have e1 : val q * (val d / 2 ^ 25) = val q * val d / 2 ^ 25 := by ring
    have e2 : val x * 2 / 2 ^ 25 = val x / 2 ^ 24 := by ring
    have := div_le_div_of_nonneg_right qdx (by positivity : (0 : ℝ) ≤ 2 ^ 25)
    linarith only [this, e1, e2]
  have B21 : val q / 2 ^ 25 * val d ≤ val x / 2 ^ 24 := by
    have e1 : val q / 2 ^ 25 * val d = val q * (val d / 2 ^ 25) := by ring
    linarith only [B12, e1]
  have B22 : val q / 2 ^ 25 * (val d / 2 ^ 25) ≤ val x / 2 ^ 49 := by
    have e1 : val q / 2 ^ 25 * (val d / 2 ^ 25) = val q * val d / 2 ^ 50 := by ring
    have e2 : val x * 2 / 2 ^ 50 = val x / 2 ^ 49 := by ring
    have := div_le_div_of_nonneg_right qdx (by positivity : (0 : ℝ) ≤ 2 ^ 50)
    linarith only [this, e1, e2]
  have c12 : |val p12 - val qh * val dl| ≤ val x / 2 ^ 75 := by
    refine e12.trans ?_
    have a := div_le_div_of_nonneg_right B12 (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have c : (1 : ℝ) / 2 ^ 24 / 2 ^ 52 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 75 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a, this, tiny]
  have c21 : |val p21 - val ql * val dh| ≤ val x / 2 ^ 75 := by
    refine e21.trans ?_
    have a := div_le_div_of_nonneg_right B21 (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have c : (1 : ℝ) / 2 ^ 24 / 2 ^ 52 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 75 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a, this, tiny]
  have c22 : |val p22 - val ql * val dl| ≤ val x / 2 ^ 100 := by
    refine e22.trans ?_
    have a := div_le_div_of_nonneg_right B22 (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have c : (1 : ℝ) / 2 ^ 49 / 2 ^ 52 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 100 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a, this, tiny]
  -- `r = x - q*d`
  have dsum : val d = val dh + val dl := by rw [vdl]; ring
  have qsum : val q = val qh + val ql := by rw [vql]; ring
  have N : val x - val q * val d = val x - val qh * val dh - val qh * val dl - val ql * val dh -
      val ql * val dl := by rw [dsum, qsum]; ring
  have g2 : OnGrid (val x - val p11) := by
    have lo : val x / 2 ≤ val qh * val dh := by
      have a := mul_le_mul qhlo dhlo (mul_nonneg d0.le (by norm_num)) qhp.le
      have e1 : val q * (1 - 1 / 2 ^ 25) * (val d * (1 - 1 / 2 ^ 25)) =
          val q * val d * ((1 - 1 / 2 ^ 25) * (1 - 1 / 2 ^ 25)) := by ring
      have c : (3 : ℝ) / 4 ≤ (1 - 1 / 2 ^ 25) * (1 - 1 / 2 ^ 25) := by norm_num
      have b := mul_le_mul_of_nonneg_left c (mul_pos q0 d0).le
      have qdl : val x * (3 / 4) ≤ val q * val d := by
        have := (abs_le.1 qd).2
        have s : val x / 2 ^ 52 ≤ val x / 4 :=
          div_le_div_of_nonneg_left x0.le (by norm_num) (by
            exact le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
        linarith only [this, s]
      linarith only [a, b, e1, qdl, x0]
    have hi' : val qh * val dh ≤ val x * 2 := (mul_le_mul qhup dhup dhp.le q0.le).trans qdx
    rw [v11, ← sterbenz gx g1 (by linarith only [lo]) (by linarith only [hi'])]
    exact onGrid_roundAt _
  have s1b : |val x - val p11| ≤ val x / 2 ^ 22 := by
    have e1 : val x - val p11 = (val x - val q * val d) + (val qh * val dl + val ql * val dh +
        val ql * val dl) := by rw [v11, N]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le (val qh * val dl + val ql * val dh) (val ql * val dl)
    have b := abs_add_le (val qh * val dl) (val ql * val dh)
    have c : (1 : ℝ) / 2 ^ 52 + (1 / 2 ^ 24 + 1 / 2 ^ 24 + 1 / 2 ^ 49) ≤ 1 / 2 ^ 22 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a, b, this, qd, m12.trans B12, m21.trans B21, m22.trans B22]
  have xbig : ∀ k : ℕ, val x / 2 ^ k ≤ 1 := fun k =>
    (div_le_self x0.le (one_le_pow₀ (by norm_num))).trans h1.le
  obtain ⟨g1f, v1s⟩ := subM_exact m fx f11 (big1 (s1b.trans ((xbig _).trans c200))) g2
  obtain ⟨s1, hs1⟩ : ∃ v, v = ExecFloat.Binary.sub x p11 m := ⟨_, rfl⟩
  rw [← hs1] at g1f v1s
  have step : ∀ a b : Binary64, Fin64 a → Fin64 b → ∀ k : ℕ, 20 ≤ k → k ≤ 500 →
      |val a - val b| ≤ val x / 2 ^ k →
      Fin64 (ExecFloat.Binary.sub a b m) ∧
        |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤ val x / 2 ^ (k + 51) := by
    intro a b fa fb k hk hk' h
    obtain ⟨f, v⟩ := subM_spec m fa fb (big1 (h.trans ((xbig _).trans c200)))
    refine ⟨f, ?_⟩
    rw [v]
    refine (qm_err m _).trans ?_
    have a1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have e1 : 1 / 2 ^ 52 * (val x / 2 ^ k) = val x / 2 ^ (k + 51) / 2 := by
      rw [pow_add]; ring
    have e2 : (1 : ℝ) / 2 ^ 1000 ≤ val x / 2 ^ (k + 51) / 2 := by
      have e3 : val x / 2 ^ (k + 51) / 2 = val x / 2 ^ (k + 52) := by
        rw [pow_add, pow_add]; ring
      rw [e3]
      refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by positivity))
      rw [div_div, ← pow_add]
      exact tn (by omega)
    linarith only [a1, e1, e2]
  have t12 : |val s1 - val p12| ≤ val x / 2 ^ 21 := by
    rw [v1s]
    have a := abs_sub (val x - val p11) (val p12)
    have b := abs_add_le (val qh * val dl) (val p12 - val qh * val dl)
    rw [add_sub_cancel] at b
    have c : (1 : ℝ) / 2 ^ 22 + 1 / 2 ^ 24 + 1 / 2 ^ 75 ≤ 1 / 2 ^ 21 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a, b, this, s1b, m12.trans B12, c12]
  obtain ⟨f2f, e2s⟩ := step s1 p12 g1f f12 21 (by norm_num) (by norm_num) t12
  obtain ⟨s2, hs2⟩ : ∃ v, v = ExecFloat.Binary.sub s1 p12 m := ⟨_, rfl⟩
  rw [← hs2] at f2f e2s
  have t21 : |val s2 - val p21| ≤ val x / 2 ^ 20 := by
    have a := abs_sub (val s2) (val p21)
    have b := abs_add_le (val s1 - val p12) (val s2 - (val s1 - val p12))
    rw [add_sub_cancel] at b
    have d := abs_add_le (val ql * val dh) (val p21 - val ql * val dh)
    rw [add_sub_cancel] at d
    have c : (1 : ℝ) / 2 ^ 21 + 1 / 2 ^ 72 + 1 / 2 ^ 24 + 1 / 2 ^ 75 ≤ 1 / 2 ^ 20 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a, b, d, this, t12, e2s, m21.trans B21, c21]
  obtain ⟨f3f, e3s⟩ := step s2 p21 f2f f21 20 (by norm_num) (by norm_num) t21
  obtain ⟨s3, hs3⟩ : ∃ v, v = ExecFloat.Binary.sub s2 p21 m := ⟨_, rfl⟩
  rw [← hs3] at f3f e3s
  have t22 : |val s3 - val p22| ≤ val x / 2 ^ 20 := by
    have e1 : val s3 - val p22 = (val x - val q * val d) - (val p12 - val qh * val dl) -
        (val p21 - val ql * val dh) - (val p22 - val ql * val dl) +
        (val s2 - (val s1 - val p12)) + (val s3 - (val s2 - val p21)) := by
      rw [N, v1s, v11]; ring
    rw [e1]
    have a1 := abs_add_le ((val x - val q * val d) - (val p12 - val qh * val dl) -
      (val p21 - val ql * val dh) - (val p22 - val ql * val dl) +
      (val s2 - (val s1 - val p12))) (val s3 - (val s2 - val p21))
    have a2 := abs_add_le ((val x - val q * val d) - (val p12 - val qh * val dl) -
      (val p21 - val ql * val dh) - (val p22 - val ql * val dl)) (val s2 - (val s1 - val p12))
    have a3 := abs_sub ((val x - val q * val d) - (val p12 - val qh * val dl) -
      (val p21 - val ql * val dh)) (val p22 - val ql * val dl)
    have a4 := abs_sub ((val x - val q * val d) - (val p12 - val qh * val dl))
      (val p21 - val ql * val dh)
    have a5 := abs_sub (val x - val q * val d) (val p12 - val qh * val dl)
    have c : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 75 + 1 / 2 ^ 75 + 1 / 2 ^ 100 + 1 / 2 ^ 72 + 1 / 2 ^ 71 ≤
        1 / 2 ^ 20 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a1, a2, a3, a4, a5, this, qd, c12, c21, c22, e2s, e3s]
  obtain ⟨frf, ers⟩ := step s3 p22 f3f f22 20 (by norm_num) (by norm_num) t22
  obtain ⟨r, hr⟩ : ∃ v, v = ExecFloat.Binary.sub s3 p22 m := ⟨_, rfl⟩
  rw [← hr] at frf ers
  have er : |val r - (val x - val q * val d)| ≤ val x / 2 ^ 69 := by
    have e1 : val r - (val x - val q * val d) = (val r - (val s3 - val p22)) +
        (val s3 - (val s2 - val p21)) + (val s2 - (val s1 - val p12)) -
        (val p12 - val qh * val dl) - (val p21 - val ql * val dh) - (val p22 - val ql * val dl) := by
      rw [N, v1s, v11]; ring
    rw [e1]
    have a1 := abs_sub ((val r - (val s3 - val p22)) + (val s3 - (val s2 - val p21)) +
      (val s2 - (val s1 - val p12)) - (val p12 - val qh * val dl) - (val p21 - val ql * val dh))
      (val p22 - val ql * val dl)
    have a2 := abs_sub ((val r - (val s3 - val p22)) + (val s3 - (val s2 - val p21)) +
      (val s2 - (val s1 - val p12)) - (val p12 - val qh * val dl)) (val p21 - val ql * val dh)
    have a3 := abs_sub ((val r - (val s3 - val p22)) + (val s3 - (val s2 - val p21)) +
      (val s2 - (val s1 - val p12))) (val p12 - val qh * val dl)
    have a4 := abs_add_le ((val r - (val s3 - val p22)) + (val s3 - (val s2 - val p21)))
      (val s2 - (val s1 - val p12))
    have a5 := abs_add_le (val r - (val s3 - val p22)) (val s3 - (val s2 - val p21))
    have c : (1 : ℝ) / 2 ^ 71 + 1 / 2 ^ 71 + 1 / 2 ^ 72 + 1 / 2 ^ 75 + 1 / 2 ^ 75 + 1 / 2 ^ 100 ≤
        1 / 2 ^ 69 := by norm_num
    have := mul_le_mul_of_nonneg_left c x0.le
    linarith only [a1, a2, a3, a4, a5, this, c12, c21, c22, e2s, e3s, ers]
  have eq : r0' = r := by
    rw [hr, h22, hs3, h21, hs2, h12, hs1, h11, hql, hqh, hdl, hdh]
  rw [eq]
  exact ⟨frf, er⟩

end Mathri.Special.Logistic.F64.AnyMode
