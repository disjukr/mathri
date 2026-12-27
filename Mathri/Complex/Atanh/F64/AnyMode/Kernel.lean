/-
The kernel of the directed modes' `catanh`: where its guard holds, the real part is within 16 ulp
of `reA X Y`, and the imaginary part, unless NaN, within 16 ulp of half the angle of
`((1-X)(1+X) - Y², 2Y)` (`red_spec`).
-/
module

public import Mathri.Complex.Atanh.F64.AnyMode.Fn
public import Mathri.Complex.Atanh.F64.AnyMode.Bounds
public import Mathri.Complex.Asin.F64.AnyMode.Spec
import Mathri.Atan2.F64.AnyMode.NoFma.Spec
import Mathri.Asinh.F64.AnyMode.NoFma.In
import Mathri.Complex.AnyModeArith
import Mathri.Complex.Asin.F64.Core
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Ziv
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Complex.Atanh.F64.AnyMode

set_option exponentiation.threshold 2000

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val ulp OnGrid)
open Mathri.Real (atan2R)
open Hypot (norm)
open Mathri.Complex.Asin.F64.AnyMode (ud_val ud_pos pF p_spec one half pool0 done atan2E_evalM
  call1_evalM abs64E_evalM)
open Mathri.Atan2.F64.AnyMode (nfF)

/-- `2^-52`, the unit of the bounds. -/
local notation "υ" => Mathri.Complex.Asin.F64.AnyMode.ud

/-! ## 16 ulp -/

theorem ulp_le_max (v : ℝ) : ulp v ≤ υ * |v| + 1 / 2 ^ 1074 ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ |v| → ulp v ≤ υ * |v|) := by
  refine ⟨?_, fun h => Mathri.Complex.ulp_le_rel h⟩
  have q : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  have p : 0 ≤ υ * |v| := mul_nonneg ud_pos.le (abs_nonneg _)
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|
  · exact (Mathri.Complex.ulp_le_rel h).trans (le_add_of_nonneg_right q)
  · push Not at h
    refine le_trans ?_ (le_add_of_nonneg_left p)
    by_cases hv : v = 0
    · subst hv
      have : ulp (0 : ℝ) = 1 / 2 ^ 1074 := by
        unfold F64.ulp
        rw [Formats.BinaryInterchange.Model.ulpAt_zero, F64.fmt_minSub, F64.bpow_two]
        norm_num
      exact this.le
    · have := F64.ulp_le_of_lt hv (E := -1021) (by norm_num)
        (h.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
      exact this.trans (le_of_eq (by norm_num))

/-- Within `7.05` units and `1.8` subnormal spacings of `v ≥ 0` is within 16 ulp of it. -/
theorem done2 {w : Binary64} {v : ℝ} (hf : Fin64 w)
    (h : |val w - v| ≤ 705 / 100 * (υ * v) + 9 / 5 * (1 / 2 ^ 1074)) (v0 : 0 ≤ v) :
    F64.Close64 w v 4 := by
  refine .inl ⟨hf, ?_⟩
  have uv : 0 ≤ υ * v := mul_nonneg ud_pos.le v0
  have low1 : υ * v / 2 ≤ ulp v := by
    have a := F64.ulp_ge v
    rw [abs_of_nonneg v0] at a
    have e : (2 : ℝ) ^ (-53 : ℤ) = υ / 2 := by unfold Mathri.Complex.Asin.F64.AnyMode.ud; norm_num
    rw [e] at a
    exact le_of_eq_of_le (by ring) a
  have low2 : (1 : ℝ) / 2 ^ 1074 ≤ ulp v := by
    have a := F64.ulp64_ge_min v
    have e : (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 := by
      rw [show (-1074 : ℤ) = -(1074 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
    rwa [e] at a
  have e16 : (2 : ℝ) ^ (4 : ℤ) = 16 := by norm_num
  rw [e16]
  refine h.trans ?_
  have q : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / 2 ^ 1074 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = υ * v := ⟨_, rfl⟩
  rw [← he] at low2 q ⊢
  rw [← hz] at low1 uv ⊢
  rcases le_total z (2 * e) with c | c
  · linarith only [low2, c, q]
  · linarith only [low1, c, q]

theorem eta2 : 2 * F64.η = 1 / 2 ^ 1074 := by
  unfold F64.η
  rw [show (-1075 : ℤ) = -(1075 : ℕ) by norm_num, zpow_neg, zpow_natCast,
    show (2 : ℝ) ^ 1075 = 2 * 2 ^ 1074 from pow_succ' 2 1074, mul_inv, one_div, ← mul_assoc,
    mul_inv_cancel₀ (two_ne_zero), one_mul]

theorem two_u : 2 * F64.u = υ := by unfold F64.u Mathri.Complex.Asin.F64.AnyMode.ud; norm_num

theorem ud_pow : υ = 1 / 2 ^ 52 := by
  unfold Mathri.Complex.Asin.F64.AnyMode.ud
  rw [show (-52 : ℤ) = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]

theorem pl {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

theorem ipl {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pl h)

theorem top {z : ℝ} (h : |z| ≤ 2 ^ 1010) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_trans (pl (by norm_num)) Mathri.Complex.Asin.F64.AnyMode.big_le)

/-! ## The values -/

noncomputable abbrev four : Binary64 := ExecFloat.Binary.ofNatBits 0x4010000000000000
noncomputable abbrev quarter : Binary64 := ExecFloat.Binary.ofNatBits 0x3fd0000000000000
noncomputable abbrev halfPi : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18

section
variable (m : Mode) (X Y : Binary64)

noncomputable def dF : Binary64 := ExecFloat.Binary.sub one X m
noncomputable def denF : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (dF m X) (dF m X) m) (ExecFloat.Binary.mul Y Y m) m
noncomputable def qF : Binary64 :=
  ExecFloat.Binary.div (ExecFloat.Binary.mul four X m) (denF m X Y) m
noncomputable def reF : Binary64 :=
  ExecFloat.Binary.mul (log1pFn.runM m (qF m X Y)) quarter m
noncomputable def mF : Binary64 :=
  ExecFloat.Binary.sub (ExecFloat.Binary.mul (dF m X) (ExecFloat.Binary.add one X m) m)
    (ExecFloat.Binary.mul Y Y m) m
noncomputable def imF : Binary64 :=
  ExecFloat.Binary.mul (nfF m (ExecFloat.Binary.add Y Y m) (mF m X Y)) half m

theorem midE_evalM : midE.evalM m pool0 (.cons Y (.cons X .nil)) =
    (reF m X Y, imF m X Y, ()) := by
  simp only [midE, pairE, Exp.evalM, Env.get, call1_evalM,
    atan2E_evalM]
  rfl

noncomputable def hgH : Binary64 := if X < Y then Y else X
noncomputable def hgDen : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.mul (ExecFloat.Binary.div X (hgH X Y) m)
      (ExecFloat.Binary.div X (hgH X Y) m) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.div Y (hgH X Y) m)
      (ExecFloat.Binary.div Y (hgH X Y) m) m) m
noncomputable def hgRe : Binary64 :=
  ExecFloat.Binary.div
    (ExecFloat.Binary.div (ExecFloat.Binary.div X (hgH X Y) m) (hgDen m X Y) m) (hgH X Y) m

theorem hugeE_evalM : hugeE.evalM m pool0 (.cons Y (.cons X .nil)) =
    (hgRe m X Y, halfPi, ()) := by
  simp only [hugeE, pairE, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- The parts as the kernel computes them. -/
noncomputable def redV : Binary64 × Binary64 :=
  if hgH X Y < ExecFloat.Binary.ofNatBits 0x3e30000000000000 then (X, Y)
  else if hgH X Y < ExecFloat.Binary.ofNatBits 0x5f30000000000000 then (reF m X Y, imF m X Y)
  else (hgRe m X Y, halfPi)

theorem redE_evalM :
    redE.evalM m pool0 (.cons Y (.cons X .nil)) = ((redV m X Y).1, (redV m X Y).2, ()) := by
  have e : redE.evalM m pool0 (.cons Y (.cons X .nil)) =
      if (if decide (X < Y) then Y else X) < ExecFloat.Binary.ofNatBits 0x3e30000000000000 then
        (X, Y, ())
      else if (if decide (X < Y) then Y else X) < ExecFloat.Binary.ofNatBits 0x5f30000000000000 then
        midE.evalM m pool0 (.cons Y (.cons X .nil))
      else hugeE.evalM m pool0 (.cons Y (.cons X .nil)) := by
    unfold redE
    generalize midE = M
    generalize hugeE = H
    simp only [pairE, Exp.evalM, Env.get, decide_eq_true_eq]
    rfl
  rw [e, midE_evalM, hugeE_evalM]
  unfold redV hgH
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

end

variable {m : Mode} {X Y : Binary64}

/-! ## Between `2^-28` and `2^500` -/

theorem four_spec : Fin64 four ∧ val four = 4 := by
  have := F64.of_decodes (w := 0x4010000000000000) (q := 4) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

theorem quarter_spec : Fin64 quarter ∧ val quarter = 1 / 4 := by
  have := F64.of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

theorem half_spec : Fin64 half ∧ val half = 1 / 2 := by
  have := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

theorem one_spec : Fin64 one ∧ val one = 1 := F64.wOne64_spec

/-- `D = (1-X)² + Y²` as computed. -/
theorem den_spec (hX : Fin64 X) (px : 0 ≤ val X) (bx : val X ≤ 2 ^ 500) (h1 : val X ≠ 1)
    (hY : Fin64 Y) (py : 0 ≤ val Y) (by' : val Y ≤ 2 ^ 500) :
    Fin64 (denF m X Y) ∧
      |val (denF m X Y) - ((1 - val X) ^ 2 + val Y ^ 2)| ≤
        401 / 100 * υ * ((1 - val X) ^ 2 + val Y ^ 2) ∧
      1 / 2 ^ 106 ≤ (1 - val X) ^ 2 + val Y ^ 2 ∧
      (1 - val X) ^ 2 + val Y ^ 2 ≤ 2 ^ 1005 := by
  have u0 := ud_pos
  have lo := Mathri.Complex.Asin.one_sub_ge hX h1
  have p500 : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
  have ab : |1 - val X| ≤ 2 ^ 501 := by
    rw [show (501 : ℕ) = 500 + 1 by norm_num, pow_succ, abs_le]
    generalize (2 : ℝ) ^ 500 = k at *
    constructor <;> linarith only [px, bx, p500]
  have hp := p_spec (m := m) hX px bx lo
  have o := one_spec
  obtain ⟨fd, -⟩ := F64.subM_err m o.1 hX (by
    rw [o.2]; exact top (ab.trans (pl (by norm_num))))
  replace fd : Fin64 (dF m X) := fd
  have ep : |val (dF m X)| = val (pF m X) := by
    have : pF m X = abs64F (dF m X) := rfl
    rw [this, (abs64F_spec (x := dF m X) fd).2]
  have dsq : val (dF m X) * val (dF m X) = val (pF m X) * val (pF m X) := by
    rw [← ep, abs_mul_abs_self]
  obtain ⟨A, hA⟩ : ∃ A, A = (1 - val X) ^ 2 := ⟨_, rfl⟩
  have Al : 1 / 2 ^ 106 ≤ A := by
    have := pow_le_pow_left₀ (by positivity) lo 2
    rw [sq_abs, ← hA, div_pow, one_pow, ← pow_mul] at this
    exact this
  have Ah : A ≤ 2 ^ 1002 := by
    have := pow_le_pow_left₀ (abs_nonneg _) ab 2
    rw [sq_abs, ← hA, ← pow_mul] at this
    exact this
  have Bh : val Y ^ 2 ≤ 2 ^ 1000 := by
    have := pow_le_pow_left₀ py by' 2
    rwa [← pow_mul] at this
  have B0 : 0 ≤ val Y ^ 2 := sq_nonneg _
  have A0 : 0 ≤ A := le_trans (by positivity) Al
  -- `d²`
  have dd : |val (pF m X) * val (pF m X) - A| ≤ 2003 / 1000 * (υ * A) := by
    have e := hp.err
    have aA : |1 - val X| * |1 - val X| = A := by rw [abs_mul_abs_self, hA, sq]
    obtain ⟨s, hs⟩ : ∃ s, s = |1 - val X| := ⟨_, rfl⟩
    rw [← hs] at e aA
    have s0 : 0 ≤ s := hs ▸ abs_nonneg _
    obtain ⟨p, hp'⟩ : ∃ p, p = val (pF m X) := ⟨_, rfl⟩
    rw [← hp'] at e ⊢
    have eq : p * p - A = (p - s) * ((p - s) + 2 * s) := by rw [← aA]; ring
    rw [eq, abs_mul]
    have t : |(p - s) + 2 * s| ≤ s * (2 + 1001 / 1000 * υ) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ 2 * s by linarith only [s0])]
      have : s * (2 + 1001 / 1000 * υ) = 1001 / 1000 * (υ * s) + 2 * s := by ring
      linarith only [e, this]
    refine (mul_le_mul e t (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg u0.le s0))).trans ?_
    have e2 : 1001 / 1000 * (υ * s) * (s * (2 + 1001 / 1000 * υ)) =
        (1001 / 1000 * (2 + 1001 / 1000 * υ)) * (υ * A) := by rw [← aA]; ring
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg u0.le A0)
    rw [ud_val]; norm_num
  have small : 1 / 2 ^ 1074 ≤ 1 / 10000 * (υ * A) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left Al u0.le) (by norm_num))
    rw [ud_pow]
    have : (1 : ℝ) / 10000 * (1 / 2 ^ 52 * (1 / 2 ^ 106)) = 1 / (10000 * 2 ^ 158) := by
      rw [one_div_mul_one_div, one_div_mul_one_div, ← pow_add]
    rw [this]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact le_trans (mul_le_mul_of_nonneg_right (show (10000 : ℝ) ≤ 2 ^ 14 by norm_num)
      (by positivity)) (by rw [← pow_add]; exact pl (by norm_num))
  have dsize : val (pF m X) * val (pF m X) ≤ A * (1 + 3 * υ) ∧
      0 ≤ val (pF m X) * val (pF m X) := by
    refine ⟨?_, mul_self_nonneg _⟩
    have a := (abs_le.1 dd).2
    have e : A * (1 + 3 * υ) = A + 3 * (υ * A) := by ring
    have : 0 ≤ υ * A := mul_nonneg u0.le A0
    linarith only [a, e, this]
  have u3 : 1 + 3 * υ ≤ 2 := by rw [ud_val]; norm_num
  obtain ⟨f1, e1⟩ := F64.mulM_err m fd fd (top (by
    rw [dsq, abs_of_nonneg dsize.2]
    refine dsize.1.trans ((mul_le_mul Ah u3 (by rw [ud_val]; norm_num) (by positivity)).trans ?_)
    rw [← pow_succ]; exact pl (by norm_num)))
  rw [two_u, eta2, dsq, abs_of_nonneg dsize.2] at e1
  have Y2 : |val Y * val Y| = val Y ^ 2 := by rw [abs_mul_self, sq]
  obtain ⟨f2, e2⟩ := F64.mulM_err m hY hY (top (by rw [Y2]; exact Bh.trans (pl (by norm_num))))
  rw [two_u, eta2, Y2, ← sq] at e2
  have E1 : |val (ExecFloat.Binary.mul (dF m X) (dF m X) m) - A| ≤ 30035 / 10000 * (υ * A) := by
    have t := abs_sub_le (val (ExecFloat.Binary.mul (dF m X) (dF m X) m))
      (val (pF m X) * val (pF m X)) A
    have a := mul_le_mul_of_nonneg_left dsize.1 u0.le
    have b : υ * (A * (1 + 3 * υ)) ≤ 10003 / 10000 * (υ * A) := by
      have c : 1 + 3 * υ ≤ 10003 / 10000 := by rw [ud_val]; norm_num
      have := mul_le_mul_of_nonneg_left c (mul_nonneg u0.le A0)
      exact le_of_eq_of_le (by ring) (this.trans (le_of_eq (by ring)))
    have c : (0 : ℝ) ≤ υ * A := mul_nonneg u0.le A0
    linarith only [t, e1, dd, a, b, small, c]
  have S : |val (ExecFloat.Binary.mul (dF m X) (dF m X) m) +
      val (ExecFloat.Binary.mul Y Y m) - (A + val Y ^ 2)| ≤
      30037 / 10000 * (υ * A) + υ * val Y ^ 2 := by
    have e : val (ExecFloat.Binary.mul (dF m X) (dF m X) m) +
        val (ExecFloat.Binary.mul Y Y m) - (A + val Y ^ 2) =
        (val (ExecFloat.Binary.mul (dF m X) (dF m X) m) - A) +
          (val (ExecFloat.Binary.mul Y Y m) - val Y ^ 2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have c : (0 : ℝ) ≤ υ * A := mul_nonneg u0.le A0
    linarith only [E1, e2, small, c]
  obtain ⟨D, hD⟩ : ∃ D, D = A + val Y ^ 2 := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact add_nonneg A0 B0
  have S' : |val (ExecFloat.Binary.mul (dF m X) (dF m X) m) +
      val (ExecFloat.Binary.mul Y Y m) - D| ≤ 30037 / 10000 * (υ * D) := by
    rw [hD]
    refine S.trans ?_
    have c : (0 : ℝ) ≤ υ * val Y ^ 2 := mul_nonneg u0.le B0
    have e : 30037 / 10000 * (υ * (A + val Y ^ 2)) =
        30037 / 10000 * (υ * A) + 30037 / 10000 * (υ * val Y ^ 2) := by ring
    linarith only [e, c]
  have Sz : |val (ExecFloat.Binary.mul (dF m X) (dF m X) m) +
      val (ExecFloat.Binary.mul Y Y m)| ≤ D * (1 + 4 * υ) := by
    have h := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul (dF m X) (dF m X) m) +
      val (ExecFloat.Binary.mul Y Y m)) D
    rw [abs_of_nonneg D0] at h
    have c : (0 : ℝ) ≤ υ * D := mul_nonneg u0.le D0
    have e : D * (1 + 4 * υ) = D + 4 * (υ * D) := by ring
    linarith only [h, S', c, e]
  have Dh : D ≤ 2 ^ 1003 := by
    rw [hD, show (2 : ℝ) ^ 1003 = 2 ^ 1002 + 2 ^ 1002 by
      rw [show (1003 : ℕ) = 1002 + 1 by norm_num, pow_succ, mul_two]]
    exact add_le_add Ah (Bh.trans (pl (by norm_num)))
  have u4 : 1 + 4 * υ ≤ 2 := by rw [ud_val]; norm_num
  obtain ⟨f3, e3⟩ := F64.addM_err m f1 f2 (top (Sz.trans
    ((mul_le_mul Dh u4 (by rw [ud_val]; norm_num) (by positivity)).trans (by
      rw [← pow_succ]; exact pl (by norm_num)))))
  rw [two_u, eta2] at e3
  rw [← hA, ← hD]
  refine ⟨f3, ?_, ?_, Dh.trans (pl (by norm_num))⟩
  swap
  · rw [hD]; exact Al.trans (le_add_of_nonneg_right B0)
  have hdef : denF m X Y = ExecFloat.Binary.add (ExecFloat.Binary.mul (dF m X) (dF m X) m)
      (ExecFloat.Binary.mul Y Y m) m := rfl
  rw [hdef]
  have t := abs_sub_le (val (ExecFloat.Binary.add (ExecFloat.Binary.mul (dF m X) (dF m X) m)
    (ExecFloat.Binary.mul Y Y m) m)) (val (ExecFloat.Binary.mul (dF m X) (dF m X) m) +
    val (ExecFloat.Binary.mul Y Y m)) D
  have a := mul_le_mul_of_nonneg_left Sz u0.le
  have b : υ * (D * (1 + 4 * υ)) ≤ 10001 / 10000 * (υ * D) := by
    have c : 1 + 4 * υ ≤ 10001 / 10000 := by rw [ud_val]; norm_num
    have := mul_le_mul_of_nonneg_left c (mul_nonneg u0.le D0)
    exact le_of_eq_of_le (by ring) (this.trans (le_of_eq (by ring)))
  have sm : 1 / 2 ^ 1074 ≤ 1 / 10000 * (υ * D) := by
    refine small.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ u0.le)
      (by norm_num))
    rw [hD]; exact le_add_of_nonneg_right B0
  have c : (0 : ℝ) ≤ υ * D := mul_nonneg u0.le D0
  have e : 401 / 100 * υ * D = 401 / 100 * (υ * D) := by ring
  rw [e]
  linarith only [t, e3, a, b, sm, S', c]

end Mathri.Complex.Atanh.F64.AnyMode
