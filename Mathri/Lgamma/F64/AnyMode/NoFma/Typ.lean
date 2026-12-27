/-
The typical range of `lgamma` without FMA (`typIR`): `log |s + t|` of the double-double of `Γ(x)` from
the cells of `tgamma`. Where the gate passes, the double-double and the width are those the tests need
(`typ_spec`).
-/
module

public import Mathri.Lgamma.F64.AnyMode.NoFma.LogDD
import Mathri.Lgamma.F64.AnyMode.NoFma.TypLem
public import Mathri.Tgamma.F64.AnyMode.NoFma.Spec
public import Mathri.Lgamma.Spec
import Mathri.F64.Mode
import Mathri.Log.F64.AnyMode.NoFma.In
import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Lgamma.F64.AnyMode.NoFma

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Lgamma
open Mathri.Tgamma.F64.AnyMode.NoFma (f2sM f2sM_spec kM EM domM kM_spec')
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `31·2^-59`, the gate's factor. -/
def gW : Binary64 := ExecFloat.Binary.ofNatBits 0x3c8f000000000000

/-- `0.44` (as in `tailIR`): the logarithm needs this much of the relative width `tgamma` rounds
with. -/
def wSh : ℕ := 0x3fdc28f5c28f5c29

/-- `|s|`, on which the kernel of `log` runs. -/
noncomputable def tyA (m : Mode) (x : Binary64) : Binary64 := absx (kM m x).1

/-- The double-double of `lgamma x`. -/
noncomputable def tyR (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  f2sM m (lnaH m true P N (tyA m x))
    (ExecFloat.Binary.add (lnaL m true P N (tyA m x))
      (ExecFloat.Binary.div (kM m x).2 (kM m x).1 m) m)

/-- The width of its error. -/
noncomputable def tyW (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add
    (lnaE m P (lnaV m P (tyA m x)) (lnaH m true P N (tyA m x)))
    (ExecFloat.Binary.mul (EM m x) (d64 wSh) m) m

def tyGate (m : Mode) (x : Binary64) : Prop :=
  tyW m x < ExecFloat.Binary.mul (absx (tyR m x).1) gW m ∧ bx (tyA m x) ≠ 0x3ff0000000000000#64

/-- What the tests need of the typical range. -/
structure TypOK (m : Mode) (x : Binary64) : Prop where
  fx : Fin64 x
  reg : ∀ n : ℕ, val x ≠ -(n : ℝ)
  x1 : val x ≠ 1
  x2 : val x ≠ 2
  dd : ∃ M, LNAEnd (tyR m x).1 (tyR m x).2 (tyW m x) (lgam (val x)) M
  hh : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (tyR m x).1|
  hh' : |val (tyR m x).1| ≤ 2 ^ (1000 : ℤ)
  hl : |val (tyR m x).2| ≤ |val (tyR m x).1| / 4
  hv : (2 : ℝ) ^ (-1000 : ℤ) ≤ |lgam (val x)|
  hV : |val (tyR m x).1 + val (tyR m x).2 - lgam (val x)| ≤
    (1 / 2 ^ 54 - 1 / 2 ^ 60) * |lgam (val x)|

attribute [local irreducible] ExecFloat.Binary.add ExecFloat.Binary.sub ExecFloat.Binary.mul
  ExecFloat.Binary.div ExecFloat.Binary.ofNatBits in
theorem typ_spec (m : Mode) {x : Binary64} (d : domM m x) (g : tyGate m x) : TypOK m x := by
  obtain ⟨fx, reg, ⟨e₀, B₀, -, H⟩, t49, v32, v64, E61, sharp⟩ := kM_spec' m d
  obtain ⟨gW', gA⟩ := g
  set V := Real.Gamma (val x) with hV
  set s := (kM m x).1 with hs
  set t := (kM m x).2 with ht
  have fs := H.fh
  have ft := H.fl
  have tl := H.hl
  have v0 : 0 < |V| := lt_of_lt_of_le (by norm_num) v32
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have η0 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 70 → |z| ≤ 2 ^ (1023 : ℤ) := fun h =>
    h.trans (le_trans (by norm_num : (2 : ℝ) ^ 70 ≤ 2 ^ (70 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  -- the width: `0.44` of that of `tgamma`
  have ee₀ : val (EM m x) = e₀ := H.hE
  rw [ee₀] at sharp E61
  have e₀u : e₀ ≤ 1 / 2 ^ 54 := H.he1
  have e₀0 : 0 ≤ e₀ := le_trans (by positivity) E61
  obtain ⟨fc44, vc44⟩ : Fin64 (d64 wSh) ∧ val (d64 wSh) = 7926335344172073 / 2 ^ 54 := by
    obtain ⟨f, v⟩ := of_decodes (w := wSh) (q := 7926335344172073 / 2 ^ 54) (by decide +kernel)
    exact ⟨f, by unfold d64; rw [v]; push_cast; ring⟩
  have prod : |val (EM m x) * val (d64 wSh)| = e₀ * (7926335344172073 / 2 ^ 54) := by
    rw [ee₀, vc44, abs_of_nonneg (mul_nonneg e₀0 (by positivity))]
  have pu : e₀ * (7926335344172073 / 2 ^ 54) ≤ 1 / 2 ^ 55 :=
    (mul_le_mul_of_nonneg_right e₀u (by positivity)).trans (by norm_num)
  obtain ⟨fE, eEv⟩ := mulM_err m H.fE fc44 (big (by
    rw [prod]; exact pu.trans (by norm_num)))
  rw [u0, prod, ee₀, vc44] at eEv
  set E := ExecFloat.Binary.mul (EM m x) (d64 wSh) m with hE
  set e := val E with he
  set B : ℝ := 439 / 1000 * e₀ with hB
  have hv : |val s + val t - V| ≤ B * |V| := sharp
  have B0 : 0 ≤ B := mul_nonneg (by norm_num) e₀0
  have Be : B ≤ e - 1 / 2 ^ 90 := by
    have h := (abs_le.1 eEv).1
    have m1 := mul_le_mul_of_nonneg_left E61
      (show (0 : ℝ) ≤ 7926335344172073 / 2 ^ 54 * (1 - 1 / 2 ^ 52) - 439 / 1000 by norm_num)
    have n : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 1000 ≤
        (7926335344172073 / 2 ^ 54 * (1 - 1 / 2 ^ 52) - 439 / 1000) * (99 / 10 / 2 ^ 64) := by
      norm_num
    linarith only [h, m1, n, η0, hB]
  have e54 : e ≤ 1 / 2 ^ 54 := by
    have h := (abs_le.1 eEv).2
    have m1 := mul_le_mul_of_nonneg_left pu (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 52 by norm_num)
    have n : (1 : ℝ) / 2 ^ 55 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 54 := by norm_num
    linarith only [h, m1, n, η0]
  have e0 : 0 ≤ e := by
    have : (0 : ℝ) ≤ 1 / 2 ^ 90 := by positivity
    linarith only [B0, Be, this]
  have B54 : B ≤ 1 / 2 ^ 54 := by
    have : (0 : ℝ) ≤ 1 / 2 ^ 90 := by positivity
    linarith only [Be, this, e54]
  -- `s`
  have Bv : B * |V| ≤ 1 / 2 ^ 54 * |V| := mul_le_mul_of_nonneg_right B54 v0.le
  have sl : 999 / 1000 * |V| ≤ |val s| ∧ |val s| ≤ 1001 / 1000 * |V| := by
    have a := abs_sub_abs_le_abs_sub V (val s + val t)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val s) (val t)
    have c := abs_le_of_sub hv
    have d : |val s| ≤ |val s + val t| + |val t| := by
      have := abs_sub (val s + val t) (val t); rwa [add_sub_cancel_right] at this
    exact ⟨by linarith only [a, b, hv, Bv, tl, v0], by linarith only [c, d, Bv, tl, v0]⟩
  have s0 : val s ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) sl.1)
  obtain ⟨fa, va⟩ := absx_spec fs
  have eA : tyA m x = absx s := rfl
  rw [← eA] at fa va
  set a := tyA m x with ha
  have v64' : |V| ≤ 2 ^ 64 := v64
  have alo : (1 : ℝ) / 64 ≤ val a := by rw [va]; linarith only [sl.1, v32]
  have ahi : val a ≤ 2 ^ 65 := by
    rw [va]
    have n : (1001 : ℝ) / 1000 * 2 ^ 64 ≤ 2 ^ 65 := by norm_num
    linarith only [sl.2, v64', n]
  have a0 : 0 < val a := lt_of_lt_of_le (by norm_num) alo
  have an : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a := by
    refine le_trans ?_ alo
    rw [show (1 : ℝ) / 64 = 2 ^ (-6 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have a1 : val a ≠ 1 := by
    intro c
    apply gA
    have one : Fin64 one64 ∧ val one64 = 1 := by
      obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      exact ⟨f, by unfold one64; rw [v]; norm_num⟩
    have : a = one64 := Mathri.Log.lna_eq_of_val (by rw [c, one.2]) (by rw [one.2]; norm_num)
    rw [this]
    decide +kernel
  obtain ⟨⟨M', E1⟩, bl, we, hh7⟩ := lna_gen m fa an a1
  set h := lnaH m true P N a with hh
  set l := lnaL m true P N a with hl
  set w := lnaE m P (lnaV m P a) h with hw
  -- the sizes of the logarithm
  have La : |Real.log (val a)| ≤ 46 := by
    have l2 := Real.log_two_lt_d9
    have l2' := Real.log_two_gt_d9
    have lo := Real.log_le_log (two_zpow_pos (-6)) (le_trans (le_of_eq (by norm_num)) alo)
    have up := Real.log_le_log a0 (ahi.trans (le_of_eq (by norm_num : (2 : ℝ) ^ 65 = 2 ^ (65 : ℤ))))
    rw [Real.log_zpow] at lo up
    push_cast at lo up
    rw [abs_le]
    exact ⟨by linarith only [lo, l2, l2'], by linarith only [up, l2, l2']⟩
  have hb : |val h| ≤ 47 := by
    have c := abs_le_of_sub hh7
    have n : (1 : ℝ) / 2 ^ 7 ≤ 1 := by norm_num
    linarith only [c, La, n]
  have fh := E1.fh
  have fl := E1.fl
  have fw := E1.fe
  have w0 := E1.e0
  have hm := E1.hm
  have wb : val w ≤ 1 / 2 ^ 60 := by
    refine we.trans ?_
    have n : (1 : ℝ) / 2 ^ 63 + 47 / 2 ^ 66 ≤ 1 / 2 ^ 60 := by norm_num
    have := div_le_div_of_nonneg_right hb (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
    linarith only [this, n]
  -- `t / s`
  have ts : |val t / val s| ≤ 1 / 2 ^ 48 := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 s0)]
    have := mul_le_mul_of_nonneg_left sl.1 (show (0 : ℝ) ≤ 1 / 2 ^ 48 by positivity)
    have m1 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 49 ≤ 1 / 2 ^ 48 * (999 / 1000) by norm_num) v0.le
    linarith only [t49, this, m1]
  obtain ⟨fc, ec⟩ := divM_err m ft fs s0 (big (ts.trans (by norm_num)))
  rw [u0] at ec
  set c := ExecFloat.Binary.div t s m with hc
  have ec' : |val c - val t / val s| ≤ 1 / 2 ^ 99 := by
    have := mul_le_mul_of_nonneg_left ts (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 48) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 99 := by norm_num
    linarith only [ec, this, n, η0]
  have cb : |val c| ≤ 1 / 2 ^ 47 := by
    have := abs_le_of_sub ec'
    have n : (1 : ℝ) / 2 ^ 48 + 1 / 2 ^ 99 ≤ 1 / 2 ^ 47 := by norm_num
    linarith only [this, ts, n]
  have lc : |val l + val c| ≤ 1 / 2 ^ 9 := by
    refine (abs_add_le _ _).trans ?_
    have n : (3 : ℝ) / 2 ^ 11 + 1 / 2 ^ 47 ≤ 1 / 2 ^ 9 := by norm_num
    linarith only [bl, cb, n]
  obtain ⟨fa2, ea2⟩ := addM_err m fl fc (big (lc.trans (by norm_num)))
  rw [u0] at ea2
  set a2 := ExecFloat.Binary.add l c m with ha2
  have a2b : |val a2| ≤ 1 / 2 ^ 8 := by
    have := abs_le_of_sub ea2
    have m1 := mul_le_mul_of_nonneg_left lc (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 9 + 1 / 2 ^ 52 * (1 / 2 ^ 9) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 8 := by norm_num
    linarith only [this, m1, lc, n, η0]
  -- the width
  have ee : val E = e := rfl
  have eb : e ≤ 1 / 2 ^ 54 := e54
  have sumw : |val w + val E| ≤ 1 / 2 ^ 53 := by
    rw [ee, abs_of_nonneg (add_nonneg w0 e0)]
    have n : (1 : ℝ) / 2 ^ 60 + 1 / 2 ^ 54 ≤ 1 / 2 ^ 53 := by norm_num
    linarith only [wb, eb, n]
  obtain ⟨fW, eW⟩ := addM_err m fw fE (big (sumw.trans (by norm_num)))
  rw [u0] at eW
  have eWx : tyW m x = ExecFloat.Binary.add w E m := by unfold tyW; rfl
  rw [← eWx] at fW eW
  set W := tyW m x with hWd
  have eW' : |val W - (val w + e)| ≤ 1 / 2 ^ 104 := by
    rw [ee] at eW sumw
    have m1 := mul_le_mul_of_nonneg_left sumw (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 53) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 104 := by norm_num
    linarith only [eW, m1, n, η0]
  have e62 : 1 / 2 ^ 62 + 1 / 2 ^ 104 ≤ e := by
    have : (1 : ℝ) / 2 ^ 62 + 1 / 2 ^ 104 ≤ 439 / 1000 * (99 / 10 / 2 ^ 64) := by norm_num
    have m1 := mul_le_mul_of_nonneg_left E61 (show (0 : ℝ) ≤ 439 / 1000 by norm_num)
    have : (0 : ℝ) ≤ 1 / 2 ^ 90 := by positivity
    linarith only [m1, Be, hB, this, ‹(1 : ℝ) / 2 ^ 62 + 1 / 2 ^ 104 ≤ _›]
  have Wl : 1 / 2 ^ 62 ≤ val W := by
    have := (abs_le.1 eW').1
    linarith only [this, e62, w0]
  have Wu : val W ≤ 1 / 2 ^ 52 := by
    have := (abs_le.1 eW').2
    have n : (1 : ℝ) / 2 ^ 60 + 1 / 2 ^ 54 + 1 / 2 ^ 104 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [this, wb, eb, n]
  have W0 : 0 ≤ val W := le_trans (by positivity) Wl
  -- the sum `h + a2` rounded, `H`
  have sa : |val h + val a2| ≤ 48 := by
    refine (abs_add_le _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 8 ≤ 1 := by norm_num
    linarith only [hb, a2b, n]
  obtain ⟨fH, eH⟩ := addM_err m fh fa2 (big (sa.trans (by norm_num)))
  rw [u0] at eH
  have eH1 : (tyR m x).1 = ExecFloat.Binary.add h a2 m := rfl
  rw [← eH1] at fH eH
  set H1 := (tyR m x).1 with hH1
  have H1b : |val H1| ≤ 49 := by
    have := abs_le_of_sub eH
    have m1 := mul_le_mul_of_nonneg_left sa (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * 48 + 1 / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [this, m1, sa, n, η0]
  -- the gate
  have gv : Fin64 gW ∧ val gW = 31 / 2 ^ 59 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3c8f000000000000) (q := 31 / 2 ^ 59) (by decide +kernel)
    exact ⟨f, by unfold gW; rw [v]; push_cast; ring⟩
  obtain ⟨fA, vA⟩ := absx_spec fH
  have ag : |val (absx H1) * val gW| = |val H1| * (31 / 2 ^ 59) := by
    rw [vA, gv.2, abs_mul, abs_abs, abs_of_pos (show (0 : ℝ) < 31 / 2 ^ 59 by positivity)]
  have ag1 : |val H1| * (31 / 2 ^ 59) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right H1b (by positivity)).trans (by norm_num)
  obtain ⟨fG, eG⟩ := mulM_err m fA gv.1 (big (by rw [ag]; exact ag1.trans (by norm_num)))
  rw [u0, ag, vA, gv.2] at eG
  have lt := (lt_iff fW fG).1 gW'
  have WH : val W ≤ |val H1| * (31 / 2 ^ 59) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000 := by
    have := (abs_le.1 eG).2
    linarith only [this, lt, η0]
  have H1l : 1 / 2 ^ 8 ≤ |val H1| := by
    by_contra hcon
    have m1 := mul_le_mul_of_nonneg_right (not_le.1 hcon).le
      (show (0 : ℝ) ≤ 31 / 2 ^ 59 * (1 + 1 / 2 ^ 52) by positivity)
    have n : (1 : ℝ) / 2 ^ 8 * (31 / 2 ^ 59 * (1 + 1 / 2 ^ 52)) + 1 / 2 ^ 1000 < 1 / 2 ^ 62 := by
      norm_num
    linarith only [Wl, WH, m1, n]
  -- so the Fast2Sum is exact enough
  have a2s : |val a2| ≤ 3 / 2 ^ 11 + 1 / 2 ^ 46 := by
    have c1 := abs_le_of_sub ea2
    have m1 := mul_le_mul_of_nonneg_left lc (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have c2 := abs_add_le (val l) (val c)
    have n : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 52 * (1 / 2 ^ 9) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 46 := by
      norm_num
    linarith only [c1, m1, c2, bl, cb, n, η0]
  have hl9 : |val a2| ≤ |val h| ∧ 1 / 2 ^ 10 ≤ |val h| := by
    have c1 := abs_le_of_sub eH
    have m1 := mul_le_mul_of_nonneg_left sa (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have d := abs_add_le (val h) (val a2)
    have n : (1 : ℝ) / 2 ^ 52 * 48 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 40 := by norm_num
    have n2 : (3 : ℝ) / 2 ^ 11 + 1 / 2 ^ 46 + (3 / 2 ^ 11 + 1 / 2 ^ 46) + 1 / 2 ^ 40 ≤
        1 / 2 ^ 8 := by norm_num
    have n3 : (1 : ℝ) / 2 ^ 10 ≤ 3 / 2 ^ 11 + 1 / 2 ^ 46 := by norm_num
    have k : 3 / 2 ^ 11 + 1 / 2 ^ 46 ≤ |val h| := by
      linarith only [c1, m1, d, a2s, H1l, n, n2, η0]
    exact ⟨a2s.trans k, n3.trans k⟩
  obtain ⟨fr1, fr2, b1, b2, b3⟩ := f2sM_spec m fh fa2
    (hb.trans (by norm_num)) hl9.1 (le_trans (by norm_num) hl9.2)
  have eR : tyR m x = f2sM m h a2 := rfl
  have eH2 : f2sM m h a2 = (H1, (tyR m x).2) := by rw [← eR]
  rw [← eR] at fr1 fr2 b1 b2 b3
  set L1 := (tyR m x).2 with hL1
  rw [← hH1] at fr1 b1 b3
  have L1b : |val L1| ≤ 1 / 2 ^ 45 := by
    refine b2.trans ?_
    have m1 := mul_le_mul_of_nonneg_left sa (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have n : (1 : ℝ) / 2 ^ 51 * 48 + 1 / 2 ^ 998 ≤ 1 / 2 ^ 45 := by norm_num
    linarith only [m1, n]
  have Lr : |val L1| ≤ |val H1| * (1 / 2 ^ 49) := by
    have two : |val h + val a2| ≤ 2 * |val H1| := by
      have c1 : |val h + val a2| ≤ |val H1| + |val H1 - (val h + val a2)| := by
        have := abs_sub (val H1) (val H1 - (val h + val a2)); rwa [sub_sub_cancel] at this
      have m1 := mul_le_mul_of_nonneg_left sa (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
      have n : (1 : ℝ) / 2 ^ 52 * 48 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 8 := by norm_num
      linarith only [c1, eH, m1, n, η0, H1l]
    refine b2.trans ?_
    have m1 := mul_le_mul_of_nonneg_left two (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have m2 := mul_le_mul_of_nonneg_right H1l (show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity)
    have n : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 8 * (1 / 2 ^ 50) := by norm_num
    linarith only [m1, m2, n]
  have sum : |val H1 + val L1 - (val h + val a2)| ≤ 1 / 2 ^ 96 := by
    refine b3.trans ?_
    have m1 := mul_le_mul_of_nonneg_left sa (show (0 : ℝ) ≤ 1 / 2 ^ 103 by positivity)
    have n : (1 : ℝ) / 2 ^ 103 * 48 + 1 / 2 ^ 999 ≤ 1 / 2 ^ 96 := by norm_num
    linarith only [m1, n]
  -- `lgamma x`
  set Y := lgam (val x) with hY
  have eY : Y = Real.log |V| := rfl
  have st0 : val s + val t ≠ 0 := by
    intro c0
    rw [c0, zero_sub, abs_neg] at hv
    have m1 := mul_le_mul_of_nonneg_right (B54.trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2)) v0.le
    linarith only [hv, m1, v0]
  have split : Real.log |val s + val t| = Real.log (val a) + Real.log (1 + val t / val s) := by
    have e1 : val s + val t = val s * (1 + val t / val s) := by field_simp
    have p : 0 < 1 + val t / val s := by
      have := (abs_le.1 ts).1
      have n : (1 : ℝ) / 2 ^ 48 ≤ 1 / 2 := by norm_num
      linarith only [this, n]
    rw [e1, abs_mul, abs_of_pos p, va, Real.log_mul (abs_pos.2 s0).ne' p.ne']
  have dG : |Real.log |val s + val t| - Y| ≤ B + 1 / 2 ^ 105 := by
    rw [eY]; exact log_near v0 B54 hv
  have main : |val h + val a2 - Y| ≤
      val w - (|val l| + val w) / 2 ^ 52 + 1 / 2 ^ 52 * |val l + val c| + B + 1 / 2 ^ 94 := by
    have lg := log1p_near ts
    have i1 : |val h + val l - Real.log (val a)| ≤
        val w - (|val l| + val w) / 2 ^ 52 := by
      have : (0 : ℝ) ≤ 1 / 2 ^ 199 := by positivity
      linarith only [hm, this]
    have i2 : |val a2 - (val l + val c)| ≤ 1 / 2 ^ 52 * |val l + val c| + 1 / 2 ^ 1000 := by
      linarith only [ea2, η0]
    have e1 : val h + val a2 - Y =
        (val h + val l - Real.log (val a)) + (val a2 - (val l + val c)) +
        (val c - val t / val s) - (Real.log (1 + val t / val s) - val t / val s) +
        (Real.log |val s + val t| - Y) := by rw [split]; ring
    rw [e1]
    have t1 := abs_add_le (val h + val l - Real.log (val a) + (val a2 - (val l + val c)) +
      (val c - val t / val s) - (Real.log (1 + val t / val s) - val t / val s))
      (Real.log |val s + val t| - Y)
    have t2 := abs_sub (val h + val l - Real.log (val a) + (val a2 - (val l + val c)) +
      (val c - val t / val s)) (Real.log (1 + val t / val s) - val t / val s)
    have t3 := abs_add_le (val h + val l - Real.log (val a) + (val a2 - (val l + val c)))
      (val c - val t / val s)
    have t4 := abs_add_le (val h + val l - Real.log (val a)) (val a2 - (val l + val c))
    have n : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 99 + 1 / 2 ^ 95 + 1 / 2 ^ 105 ≤ 1 / 2 ^ 94 := by
      norm_num
    linarith only [t1, t2, t3, t4, i1, i2, ec', lg, dG, n]
  have key : |val H1 + val L1 - Y| + (|val L1| + val W) / 2 ^ 52 + 1 / 2 ^ 199 ≤ val W :=
    err_sum (abs_add_le _ _) cb sum main (abs_le.1 eW').1 Be w0 L1b Wu
  obtain ⟨E, H10, H1u, HL, Yh, hV'⟩ :=
    typ_end fr1 fr2 fW W0 Wu H1l H1b L1b Lr WH key
  have Y0 : Y ≠ 0 := abs_pos.1 (lt_of_lt_of_le (two_zpow_pos _) Yh)
  have g1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have g2 : Real.Gamma 2 = 1 := Real.Gamma_two
  refine ⟨fx, reg, fun c => Y0 ?_, fun c => Y0 ?_, E, H10, H1u, HL, Yh, hV'⟩
  · rw [hY, lgam, c, g1, abs_one, Real.log_one]
  · rw [hY, lgam, c, g2, abs_one, Real.log_one]

end Mathri.Lgamma.F64.AnyMode.NoFma
