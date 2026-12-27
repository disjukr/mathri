/-
The fronts of the two arms of `Mathri.Log1p.F64.AnyMode.NoFma.Fn` in any rounding mode: below `2^-8`
the kernel's end on `x` itself (`sm_front`), else the logarithm's front (`Mathri.Log.lna_front`) on
`u`, `u + c = 1 + x`, with `c/u` added to `a` (`big_front`).
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.Eval
public import Mathri.Log.F64.AnyMode.NoFma.Sizes
public import Mathri.Log1p.F64.AnyMode.Spec
import Mathri.F64.EndsW
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.ModeOut
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.Ovf
import Mathri.Log.F64.CR.FastLn
import Mathri.Log.F64.CR.FastPoly

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log.LFN Mathri.NoFma
  Mathri.Log1p.AnyMode FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem big {y : ℝ} (h : |y| ≤ 2 ^ 1023) : |y| ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast _ _]; exact h

private theorem big' {y : ℝ} (h : |y| ≤ 2 ^ 1010) : |y| ≤ 2 ^ (1023 : ℤ) :=
  big (h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))

/-! ## `|x| < 2^-8`: the kernel on `x` -/

theorem sm_front (m : Mode) {A : LPN} {L : ℝ} (hP : LFAllN A.P A.N L) (he : A.e = true → L = 1)
    {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 56 ≤ |val x|) (h2 : |val x| ≤ 1 / 2 ^ 8) :
    LNAFront x (d64 0) (smT A m x) (smA A m x) (Real.log (1 + val x) / L) L := by
  obtain ⟨f0, v0⟩ := val_w0
  have hv : |val x| ≤ 23 / 4000 := h2.trans (by norm_num)
  have ax := abs_nonneg (val x)
  have hsq : val x * val x ≤ |val x| * (1 / 2 ^ 8) := by
    rw [← abs_mul_abs_self (val x)]; exact mul_le_mul_of_nonneg_left h2 ax
  have hsg : ∃ n : ℤ, val (d64 0) = n * 2 ^ (-42 : ℤ) := ⟨0, by rw [v0]; simp⟩
  have hsb : |val (d64 0)| ≤ 1100 := by rw [v0]; norm_num
  cases heq : A.e
  swap
  · have hL := he heq
    subst hL
    have eT : smT A m x = x := by simp only [smT, heq, ↓reduceIte]
    have eA : smA A m x = d64 0 := by simp only [smA, heq, ↓reduceIte]
    rw [eT, eA, div_one]
    have e : val (d64 0) + val x + val (d64 0) + lfG 1 (val x) - Real.log (1 + val x) = 0 := by
      rw [v0, lfG]; ring
    have h60 : (1 : ℝ) / 2 ^ 60 ≤ |val x| := le_trans (by norm_num) h1
    refine ⟨hx, f0, hx, f0, hv, hsg, hsb, h2.trans (by norm_num), .inl v0, ?_, ?_, ?_, ?_⟩
    · rw [v0, zero_add]; exact h60
    · rw [v0, zero_add]; linarith only [hsq, ax]
    · rw [v0, zero_add, abs_zero]; positivity
    · rw [e, abs_zero]; positivity
  · have eT : smT A m x = ExecFloat.Binary.mul (hi x 27) (d64 A.N.c0h) m := by
      simp only [smT, heq, Bool.false_eq_true, ↓reduceIte]
    have eA : smA A m x = ExecFloat.Binary.add
        (ExecFloat.Binary.mul (ExecFloat.Binary.sub x (hi x 27) m) (d64 A.N.c0h) m)
        (ExecFloat.Binary.mul x (d64 A.N.c0l) m) m := by
      simp only [smA, heq, Bool.false_eq_true, ↓reduceIte]
    rw [eT, eA]
    obtain ⟨Llo, Lhi, c0h, c0l, g, hN, hlo, hhi⟩ := hP.c0
    unfold lfC0OK at hN
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hN
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨d3, d4⟩, hg1⟩, hg2⟩, hg3⟩, hnear⟩, hcl⟩, hc0⟩, hc1⟩ := hN
    obtain ⟨fc, vc⟩ := of_decodes d3
    obtain ⟨fcl, vcl⟩ := of_decodes d4
    have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
    replace hcl := cast hcl; replace hc0 := cast hc0; replace hc1 := cast hc1; replace hg3 := cast hg3
    push_cast at hcl hc0 hc1 hg3
    have hc00 : (0 : ℝ) ≤ c0h := by linarith only [hc0]
    obtain ⟨⟨_, _, _, _, _, _, hI⟩, -⟩ := hP.all
    obtain ⟨hL1, hL2, -⟩ := lfBase_spec hI.base hI.hL
    have hL0 : 0 < L := by linarith only [hL1]
    have hcc : |((c0h : ℝ) + c0l) * L - 1| ≤ 1 / 2 ^ 78 := by
      have := lfNear_spec hnear (L := L) ⟨hlo, hhi⟩ (a := -1) (by push_cast; exact ⟨le_rfl, le_rfl⟩)
      push_cast at this
      rwa [← sub_eq_add_neg] at this
    have bc : |val (d64 A.N.c0h)| ≤ 3 / 2 := by rw [vc, abs_of_nonneg hc00]; exact hc1
    have bcl : |val (d64 A.N.c0l)| ≤ 1 / 2 ^ 26 := by rw [vcl]; exact hcl
    have w0 : val x = 0 ∨ 1 / 2 ^ 60 ≤ |val x| := .inr (le_trans (by norm_num) h1)
    obtain ⟨fh, hlg, hl, hh, hgr⟩ := lna_hi hx w0 vc hg1 hg2 hg3 hc00
    set xh := hi x 27
    have q0 : |val xh * val (d64 A.N.c0h)| ≤ |val x| * (3 / 2) := by
      rw [abs_mul]; exact mul_le_mul hh bc (abs_nonneg _) ax
    obtain ⟨ft, vt⟩ := mulM_spec m fh fc (q0.trans ((by linarith only [h2] :
      |val x| * (3 / 2) ≤ 2 ^ 13).trans (by norm_num)))
    rw [roundAtM_of_onGrid m hgr] at vt
    set t := ExecFloat.Binary.mul xh (d64 A.N.c0h) m
    have hd : |val x - val xh| ≤ 1 := hl.trans (by linarith only [h2, ax])
    obtain ⟨fd, vd⟩ := subM_exact m hx fh (lna_big (hd.trans (by norm_num))) hlg
    set d := ExecFloat.Binary.sub x xh m
    have q1 : |val d * val (d64 A.N.c0h)| ≤ |val x| / 2 ^ 24 := by
      rw [abs_mul, vd]
      have := mul_le_mul hl bc (abs_nonneg _) (by positivity)
      linarith only [this, ax]
    have q2 : |val x * val (d64 A.N.c0l)| ≤ |val x| / 2 ^ 26 := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left bcl ax
      linarith only [this]
    obtain ⟨f1, r1⟩ := lcr_mul m fd fc (q1.trans (by linarith only [h2]))
    obtain ⟨f2, r2⟩ := lcr_mul m hx fcl (q2.trans (by linarith only [h2]))
    have e1 := r1.abs_le q1
    have e2 := r2.abs_le q2
    set p1 := ExecFloat.Binary.mul d (d64 A.N.c0h) m
    set p2 := ExecFloat.Binary.mul x (d64 A.N.c0l) m
    have q3 : |val p1 + val p2| ≤ |val x| / 2 ^ 23 := by
      have := abs_add_le (val p1) (val p2)
      linarith only [this, e1.2, e2.2, h1, ax]
    obtain ⟨fa, ra⟩ := lcr_add m f1 f2 (q3.trans (by linarith only [h2]))
    have e3 := ra.abs_le q3
    set a := ExecFloat.Binary.add p1 p2 m
    have ba : |val a| ≤ |val x| / 2 ^ 22 := by linarith only [e3.2, h1, ax]
    have htlo : |val x| * (399 / 1000) ≤ |val t| := by
      rw [vt, abs_mul]
      have x1 : |val x| * (999 / 1000) ≤ |val xh| := by
        have := abs_sub_abs_le_abs_sub (val x) (val xh)
        linarith only [this, hl, ax]
      have x2 : 4 / 10 ≤ |val (d64 A.N.c0h)| := by rw [vc, abs_of_nonneg hc00]; exact hc0
      have := mul_le_mul x1 x2 (by norm_num) (abs_nonneg _)
      linarith only [this, ax]
    have htb : |val t| ≤ 1 := by rw [vt]; exact q0.trans (by linarith only [h2])
    have h60 : 1 / 2 ^ 60 ≤ |val t| := by linarith only [htlo, h1]
    have ez : val (d64 0) + val t = val t := by rw [v0, zero_add]
    refine ⟨hx, f0, ft, fa, hv, hsg, hsb, htb, .inl v0, by rw [ez]; exact h60, ?_, ?_, ?_⟩
    · rw [ez]; linarith only [hsq, htlo, ax]
    · rw [ez]; linarith only [ba, htlo, ax]
    rw [ez]
    have e : val t + val a + lfG L (val x) - Real.log (1 + val x) / L =
        (val a - (val p1 + val p2)) + (val p1 - val d * val (d64 A.N.c0h)) +
          (val p2 - val x * val (d64 A.N.c0l)) + val x * ((((c0h : ℝ) + c0l) * L - 1) / L) := by
      rw [vt, vd, vc, vcl, lfG]; field_simp; ring
    have d3 : |val x * ((((c0h : ℝ) + c0l) * L - 1) / L)| ≤ |val x| / 2 ^ 77 := by
      rw [abs_mul, abs_div, abs_of_pos hL0]
      have : |((c0h : ℝ) + c0l) * L - 1| / L ≤ 1 / 2 ^ 77 := by
        rw [div_le_iff₀ hL0]; linarith only [hcc, hL1]
      have := mul_le_mul_of_nonneg_left this ax
      linarith only [this]
    rw [e]
    have a1 := abs_add_le ((val a - (val p1 + val p2)) + (val p1 - val d * val (d64 A.N.c0h)) +
      (val p2 - val x * val (d64 A.N.c0l))) (val x * ((((c0h : ℝ) + c0l) * L - 1) / L))
    have a2 := abs_add_le ((val a - (val p1 + val p2)) + (val p1 - val d * val (d64 A.N.c0h)))
      (val p2 - val x * val (d64 A.N.c0l))
    have a3 := abs_add_le (val a - (val p1 + val p2)) (val p1 - val d * val (d64 A.N.c0h))
    linarith only [a1, a2, a3, e1.1, e2.1, e3.1, d3, htlo, h1, ax]

/-! ## `u = 1 + x` -/

private theorem onGrid_sterbenz {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h1 : u ≤ 2 * v)
    (h2 : v ≤ 2 * u) : OnGrid (u - v) := by
  rw [← sterbenz hu hv h1 h2]; exact onGrid_roundAt _

/-- What `u` and `c` are. -/
private theorem lp_uc (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (h2 : 1 / 2 ^ 8 ≤ |val x|) (h3 : |val x| ≤ 2 ^ 1000) :
    Fin64 (lpU m x) ∧ 1 / 2 ^ 53 ≤ val (lpU m x) ∧ val (lpU m x) ≤ 2 ^ 1001 ∧ val (lpU m x) ≠ 1 ∧
      |1 + val x - val (lpU m x)| ≤ (1 + val x) / 2 ^ 52 ∧
      Fin64 (lpC m x) ∧ |val (lpC m x) - (1 + val x - val (lpU m x))| ≤
        |1 + val x - val (lpU m x)| / 2 ^ 52 + 1 / 2 ^ 199 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have h3' := abs_le.1 h3
  have h1000 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have e1001 : (2 : ℝ) ^ 1001 = 2 * 2 ^ 1000 := by rw [pow_succ]; ring
  have hge : 1 / 2 ^ 53 ≤ 1 + val x := by
    rcases le_or_gt (val x) (-(1 / 2)) with h | h
    · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-1) (by
        rw [abs_of_nonpos (by linarith only [h]), show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
        linarith only [h])
      rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hn
      have : -(2 ^ 53 : ℤ) < n := by
        have h' : -(2 ^ 53 : ℝ) < n := by
          rw [hn] at h1
          linarith only [h1]
        exact_mod_cast h'
      have h' : -(2 ^ 53 : ℝ) + 1 ≤ n := by exact_mod_cast this
      rw [hn]; linarith only [h']
    · linarith only [h]
  have hle : 1 + val x ≤ 2 ^ 1001 := by linarith only [h3'.2, h1000, e1001]
  have hsum : |val x + val (d64 wOne64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1]
    refine big' ?_
    rw [abs_of_nonneg (by linarith only [hge])]
    refine le_trans (by linarith only [hle]) (pow_le_pow_right₀ (by norm_num) (by norm_num :
      1001 ≤ 1010))
  obtain ⟨fu, vu⟩ := addM_spec m hx f1 hsum
  rw [v1, add_comm (val x)] at vu
  change Fin64 (lpU m x) at fu
  change val (lpU m x) = _ at vu
  have g53 : OnGrid ((1 : ℝ) / 2 ^ 53) := by
    have := onGrid_of_int 1 (-53) (by norm_num) (by norm_num)
    rwa [show ((1 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have g1001 : OnGrid ((2 : ℝ) ^ 1001) := by
    have := onGrid_of_int 1 1001 (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul, show (2 : ℝ) ^ (1001 : ℤ) = 2 ^ 1001 from zpow_natCast _ _] at this
  have mono : ∀ {a b : ℝ}, a ≤ b → Model.roundAt fmt a m ≤ Model.roundAt fmt b m :=
    fun h => Model.roundAt_mono fmt h m
  have ulo : 1 / 2 ^ 53 ≤ val (lpU m x) := by
    rw [vu, ← roundAtM_of_onGrid m g53]; exact mono hge
  have uhi : val (lpU m x) ≤ 2 ^ 1001 := by
    rw [vu, ← roundAtM_of_onGrid m g1001]; exact mono hle
  have une : val (lpU m x) ≠ 1 := by
    have g : ∀ n : ℤ, |n| < 2 ^ 53 → OnGrid ((n : ℝ) * 2 ^ (-8 : ℤ)) := fun n hn =>
      onGrid_of_int n (-8) hn (by norm_num)
    rcases le_abs.1 h2 with h | h
    · have gp : OnGrid (1 + 1 / 2 ^ 8 : ℝ) := by
        have := g 257 (by norm_num)
        rwa [show ((257 : ℤ) : ℝ) * 2 ^ (-8 : ℤ) = 1 + 1 / 2 ^ 8 by norm_num] at this
      have : 1 + 1 / 2 ^ 8 ≤ val (lpU m x) := by
        rw [vu, ← roundAtM_of_onGrid m gp]; exact mono (by linarith only [h])
      intro hc; rw [hc] at this; norm_num at this
    · have gp : OnGrid (1 - 1 / 2 ^ 8 : ℝ) := by
        have := g 255 (by norm_num)
        rwa [show ((255 : ℤ) : ℝ) * 2 ^ (-8 : ℤ) = 1 - 1 / 2 ^ 8 by norm_num] at this
      have : val (lpU m x) ≤ 1 - 1 / 2 ^ 8 := by
        rw [vu, ← roundAtM_of_onGrid m gp]; exact mono (by linarith only [h])
      intro hc; rw [hc] at this; norm_num at this
  have herr : |1 + val x - val (lpU m x)| ≤ (1 + val x) / 2 ^ 52 := by
    have hpos : 0 ≤ 1 + val x := le_trans (by positivity) hge
    have := roundAtM_relErr m (z := 1 + val x) (by
      rw [abs_of_nonneg hpos]
      refine le_trans ?_ hge
      rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [← vu, abs_sub_comm, abs_of_nonneg hpos,
      show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num] at this
    linarith only [this]
  -- `c`
  have hD : |1 + val x - val (lpU m x)| ≤ 2 ^ 1000 := by
    refine herr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ 2 ^ 52 by norm_num)
      (show (0 : ℝ) ≤ 2 ^ 1000 by positivity)
    linarith only [this, h3'.2, h1000]
  have big1000 : ∀ {y : ℝ}, |y| ≤ 2 ^ 1000 → |y| ≤ 2 ^ (1023 : ℤ) := fun h =>
    big' (h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have key : Fin64 (lpC m x) ∧ val (lpC m x) =
      Model.roundAt fmt (1 + val x - val (lpU m x)) m := by
    have gx := onGrid_val hx
    have g1 : OnGrid (1 : ℝ) := by
      have := onGrid_int 1 (by norm_num); rwa [Int.cast_one] at this
    have gu := onGrid_val fu
    unfold lpC
    split
    · rename_i hlt
      rw [ax_toNat] at hlt
      have hx1 : |val x| < 1 := by
        have := abs_lt_of_ax hx (T := 1023) (by norm_num)
          (lt_of_lt_of_le hlt (by decide +kernel))
        simpa using this
      have hx1' := abs_lt.1 hx1
      have gu1 : OnGrid (val (lpU m x) - 1) := by
        rcases le_or_gt (-(1 / 2)) (val x) with h | h
        · have gh : OnGrid (1 / 2 : ℝ) := by
            have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
            rwa [show ((1 : ℤ) : ℝ) * 2 ^ (-1 : ℤ) = 1 / 2 by norm_num] at this
          have g2 : OnGrid (2 : ℝ) := by
            have := onGrid_int 2 (by norm_num); rwa [Int.cast_ofNat] at this
          have l : 1 / 2 ≤ val (lpU m x) := by
            rw [vu, ← roundAtM_of_onGrid m gh]; exact mono (by linarith only [h])
          have r : val (lpU m x) ≤ 2 := by
            rw [vu, ← roundAtM_of_onGrid m g2]; exact mono (by linarith only [hx1'.2])
          exact onGrid_sterbenz gu g1 (by linarith only [r]) (by linarith only [l])
        · have g1x : OnGrid (1 + val x) := by
            have := onGrid_sterbenz g1 (onGrid_neg gx) (by linarith only [h])
              (by linarith only [hx1'.1])
            rwa [sub_neg_eq_add] at this
          rw [vu, roundAtM_of_onGrid m g1x, add_sub_cancel_left]; exact gx
      obtain ⟨fa, va⟩ := subM_exact m fu f1 (by
        rw [v1]
        refine big1000 ?_
        have l := ulo
        have r : val (lpU m x) ≤ 2 := by
          have g2 : OnGrid (2 : ℝ) := by
            have := onGrid_int 2 (by norm_num); rwa [Int.cast_ofNat] at this
          rw [vu, ← roundAtM_of_onGrid m g2]; exact mono (by linarith only [hx1'.2])
        have : (0 : ℝ) ≤ 1 / 2 ^ 53 := by positivity
        rw [abs_le]
        exact ⟨by linarith only [l, this, h1000], by linarith only [r, h1000]⟩)
        (by rw [v1]; exact gu1)
      rw [v1] at va
      have e : val x - (val (lpU m x) - 1) = 1 + val x - val (lpU m x) := by ring
      obtain ⟨fc, vc⟩ := subM_spec m hx fa (by rw [va, e]; exact big1000 hD)
      rw [va, e] at vc
      exact ⟨fc, vc⟩
    · rename_i hlt
      rw [ax_toNat] at hlt
      have hx1 : 1 ≤ val x := by
        have := le_abs_of_ax hx (T := 1023) (by norm_num) (by norm_num)
          (le_trans (by decide +kernel) (not_lt.1 hlt))
        simp only [Nat.cast_ofNat, sub_self, zpow_zero] at this
        rcases le_abs.1 this with h | h
        · exact h
        · linarith only [h, h1]
      have g2x : OnGrid (2 * val x) := by
        obtain ⟨n, e, h, hn, he⟩ := gx
        exact ⟨n, e + 1, by rw [h, zpow_add_one₀ (by norm_num)]; ring, hn, by omega⟩
      have l : val x ≤ val (lpU m x) := by
        rw [vu]
        conv_lhs => rw [← roundAtM_of_onGrid m gx]
        exact mono (by linarith only [])
      have r : val (lpU m x) ≤ 2 * val x := by
        rw [vu, ← roundAtM_of_onGrid m g2x]; exact mono (by linarith only [hx1])
      have gux : OnGrid (val (lpU m x) - val x) :=
        onGrid_sterbenz gu gx r (by linarith only [l, hx1])
      obtain ⟨fa, va⟩ := subM_exact m fu hx (big1000 (by
        rw [abs_of_nonneg (by linarith only [l])]
        linarith only [r, l, h3'.2])) gux
      have e : 1 - (val (lpU m x) - val x) = 1 + val x - val (lpU m x) := by ring
      obtain ⟨fc, vc⟩ := subM_spec m f1 fa (by rw [va, v1, e]; exact big1000 hD)
      rw [va, v1, e] at vc
      exact ⟨fc, vc⟩
  refine ⟨fu, ulo, uhi, une, herr, key.1, ?_⟩
  rw [key.2]
  have := roundAtM_err m (1 + val x - val (lpU m x))
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by
    rw [η, show (1 : ℝ) / 2 ^ 199 = 2 ^ (-199 : ℤ) by norm_num,
      show (2 : ℝ) * 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by
        rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num] at this
  linarith only [this, hη]

/-- `u` and `c` below `2^900`, and from there on. -/
theorem big_uc (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (h2 : 1 / 2 ^ 8 ≤ |val x|) :
    Fin64 (bigU m x) ∧ 1 / 2 ^ 53 ≤ val (bigU m x) ∧ val (bigU m x) ≠ 1 ∧ Fin64 (bigC m x) ∧
      |(1 + val x - val (bigU m x)) / val (bigU m x)| ≤ 1 / 2 ^ 51 ∧
      |val (bigC m x) / val (bigU m x) - (1 + val x - val (bigU m x)) / val (bigU m x)| ≤
        |(1 + val x - val (bigU m x)) / val (bigU m x)| / 2 ^ 52 + 1 / 2 ^ 146 := by
  by_cases hH : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wHuge.toNat
  · have eO : bigOne x = d64 wOne64 := by simp only [bigOne, hH, ↓reduceIte]
    have eU : bigU m x = lpU m x := by rw [bigU, eO, lpU]
    have eC : bigC m x = lpC m x := by rw [bigC, eU, eO, lpC]
    have h3 : |val x| ≤ 2 ^ 1000 := by
      rw [ax_toNat] at hH
      have := abs_lt_of_ax hx (T := 1923) (by norm_num) (lt_of_lt_of_le hH (by decide +kernel))
      refine this.le.trans ?_
      rw [← zpow_natCast (2 : ℝ) 1000]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨fu, ulo, -, une, herr, fc, hc⟩ := lp_uc m hx h1 h2 h3
    rw [eU, eC]
    have u0 : 0 < val (lpU m x) := lt_of_lt_of_le (by positivity) ulo
    refine ⟨fu, ulo, une, fc, ?_, ?_⟩
    · rw [abs_div, abs_of_pos u0, div_le_iff₀ u0]
      have := (le_abs_self _).trans herr
      have := abs_le.1 herr
      linarith only [herr, this.2, u0]
    · rw [div_sub_div_same, abs_div, abs_div, abs_of_pos u0, div_le_iff₀ u0]
      refine hc.trans ?_
      have e : (|1 + val x - val (lpU m x)| / val (lpU m x) / 2 ^ 52 + 1 / 2 ^ 146) * val (lpU m x) =
          |1 + val x - val (lpU m x)| / 2 ^ 52 + val (lpU m x) / 2 ^ 146 := by field_simp
      rw [e]
      linarith only [ulo]
  · obtain ⟨f0, v0⟩ := val_w0
    have eO : bigOne x = d64 0 := by simp only [bigOne, hH, ↓reduceIte]
    have hX : 2 ^ 900 ≤ val x := by
      rw [ax_toNat, not_lt] at hH
      have := le_abs_of_ax hx (T := 1923) (by norm_num) (by norm_num)
        (le_trans (by decide +kernel) hH)
      rw [show (((1923 : ℕ) : ℤ) - 1023) = ((900 : ℕ) : ℤ) by norm_num, zpow_natCast] at this
      rcases le_abs.1 this with h | h
      · exact h
      · have : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
        linarith only [h, h1, this]
    have x1 : (1 : ℝ) ≤ val x := le_trans (one_le_pow₀ (by norm_num)) hX
    have x0 : (0 : ℝ) < val x := lt_of_lt_of_le one_pos x1
    have add0 : Fin64 (ExecFloat.Binary.add x (d64 0) m) ∧
        val (ExecFloat.Binary.add x (d64 0) m) = Model.roundAt fmt (val x + val (d64 0)) m := by
      have bx : |val x + val (d64 0)| ≤ (Model.posMaxFinite fmt).toReal := by
        rw [v0, add_zero]; exact abs_val_le_max hx
      unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
      rw [ExecFloat.Binary.toModel_add]
      exact Model.add_finite_roundAt fmt_ieee hx f0 bx
    obtain ⟨fu, vu⟩ := add0
    rw [v0, add_zero, roundAtM_of_onGrid m (onGrid_val hx)] at vu
    have eU : bigU m x = ExecFloat.Binary.add x (d64 0) m := by rw [bigU, eO]
    have hl : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3ff0000000000000#64).toNat := by
      intro h
      exact hH (lt_of_lt_of_le h (by decide +kernel))
    have eC : bigC m x = ExecFloat.Binary.sub (d64 0)
        (ExecFloat.Binary.sub (ExecFloat.Binary.add x (d64 0) m) x m) m := by
      simp only [bigC, hl, ↓reduceIte, eU, eO]
    set u := ExecFloat.Binary.add x (d64 0) m
    have z : val u - val x = 0 := by rw [vu, sub_self]
    obtain ⟨fa, va⟩ := subM_exact m fu hx (by rw [z, abs_zero]; positivity)
      (by rw [z]; exact onGrid_zero)
    rw [z] at va
    have z2 : val (d64 0) - val (ExecFloat.Binary.sub u x m) = 0 := by rw [v0, va, sub_self]
    obtain ⟨fc, vc⟩ := subM_exact m f0 fa (by rw [z2, abs_zero]; positivity)
      (by rw [z2]; exact onGrid_zero)
    rw [z2] at vc
    rw [eU, eC]
    have δ : |(1 + val x - val u) / val u| ≤ 1 / 2 ^ 900 := by
      rw [vu, add_sub_cancel_right, abs_div, abs_one, abs_of_pos x0]
      exact one_div_le_one_div_of_le (by positivity) hX
    have s900 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 146 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine ⟨fu, by rw [vu]; exact le_trans (by norm_num) x1, ?_, fc,
      δ.trans (s900.trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num)))), ?_⟩
    · rw [vu]; intro h
      have : (2 : ℝ) ≤ 2 ^ 900 := le_self_pow₀ (by norm_num) (by norm_num)
      linarith only [h, hX, this]
    · rw [vc, zero_div, zero_sub, abs_neg]
      have := abs_nonneg ((1 + val x - val u) / val u)
      linarith only [δ, s900, this]

/-! ## The kernel on `u` -/

private theorem log_near {y : ℝ} (hy : |y| ≤ 1 / 2 ^ 6) :
    |Real.log (1 + y) - y| ≤ 102 / 100 * (y * y) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by
    rw [abs_neg]; exact lt_of_le_of_lt hy (by norm_num)) 1
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, pow_one,
    div_one, sub_neg_eq_add, abs_neg, Nat.reduceAdd, sq_abs] at h
  rw [show -y + Real.log (1 + y) = Real.log (1 + y) - y by ring] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith only [hy])]
  have := mul_le_mul_of_nonneg_left hy (mul_self_nonneg y)
  linarith only [this, mul_self_nonneg y]

/-- `|log(1 + x)| ≥ 1/257` away from zero. -/
private theorem log1p_big {x : ℝ} (h1 : -1 < x) (h2 : 1 / 2 ^ 8 ≤ |x|) :
    1 / 257 ≤ |Real.log (1 + x)| := by
  rcases le_abs.1 h2 with h | h
  · have a : (1 : ℝ) / 257 ≤ Real.log (1 + 1 / 2 ^ 8) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by norm_num))
      norm_num
    have b := Real.log_le_log (by norm_num) (show (1 : ℝ) + 1 / 2 ^ 8 ≤ 1 + x by
      linarith only [h])
    exact (a.trans b).trans (le_abs_self _)
  · have a := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith only [h1])
    have b : 1 / 257 ≤ (1 : ℝ) / 2 ^ 8 := by norm_num
    exact le_trans (by linarith only [a, b, h]) (neg_le_abs _)

theorem big_front (m : Mode) {A : LPN} {L : ℝ} (hP : LFAllN A.P A.N L) (he : A.e = true → L = 1)
    {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (h2 : 1 / 2 ^ 8 ≤ |val x|) :
    LNAFront (lnaV m A.P (bigU m x)) (lnaS m A.P (bigU m x))
      (lnaT m A.e A.P A.N (bigU m x)) (bigA A m x) (Real.log (1 + val x) / L) L := by
  obtain ⟨fu, ulo, une, fc, hδb, hcu⟩ := big_uc m hx h1 h2
  obtain ⟨c0h, c0l, fch, vch, -, -, hL1, hL2, hc0, hc1, hcl, hcc⟩ := lp_consts hP.all
  have hL0 : 0 < L := by linarith only [hL1]
  have un : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (bigU m x) := by
    refine le_trans ?_ ulo
    rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have u0 : 0 < val (bigU m x) := lt_of_lt_of_le (by positivity) ulo
  obtain ⟨F, hY0, ha0b⟩ := lna_front m hP he fu un une
  have eA : bigA A m x = ExecFloat.Binary.add (lnaA m A.e A.P A.N (bigU m x))
      (if A.e then ExecFloat.Binary.div (bigC m x) (bigU m x) m
        else ExecFloat.Binary.mul (ExecFloat.Binary.div (bigC m x) (bigU m x) m) (d64 A.P.c0h) m)
      m := rfl
  rw [eA]
  set u := bigU m x
  set v := lnaV m A.P u
  set s := lnaS m A.P u
  set t := lnaT m A.e A.P A.N u
  set a0 := lnaA m A.e A.P A.N u
  set st := val s + val t with hst
  set δ := (1 + val x - val u) / val u with hδ
  have hcub : |val (bigC m x) / val u| ≤ 1 / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub (val (bigC m x) / val u) δ
    linarith only [this, hcu, hδb]
  obtain ⟨fd, rd⟩ := divM_err m fc fu u0.ne' (le_trans hcub (le_trans (by norm_num)
    (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023))))
  set d := ExecFloat.Binary.div (bigC m x) u m with hdd
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by
    rw [η, show (1 : ℝ) / 2 ^ 199 = 2 ^ (-199 : ℤ) by norm_num,
      show (2 : ℝ) * 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by
        rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num] at rd
  have hdδ : |val d - δ| ≤ 1 / 2 ^ 101 := by
    have := abs_sub_le (val d) (val (bigC m x) / val u) δ
    linarith only [this, rd, hcu, hcub, hδb, hη]
  have hdb : |val d| ≤ 1 / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub (val d) δ
    linarith only [this, hdδ, hδb]
  -- `D`
  obtain ⟨D, hD, fD, hDδ, hDb⟩ : ∃ D, D = (if A.e then d else
        ExecFloat.Binary.mul d (d64 A.P.c0h) m) ∧ Fin64 D ∧ |val D - δ / L| ≤ 1 / 2 ^ 99 ∧
      |val D| ≤ 1 / 2 ^ 49 := by
    refine ⟨_, rfl, ?_⟩
    cases heq : A.e
    swap
    · have hL := he heq
      subst hL
      simp only [↓reduceIte, div_one]
      exact ⟨fd, hdδ.trans (by norm_num), hdb.trans (by norm_num)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcv : |val (d64 A.P.c0h)| ≤ 3 / 2 := by
        rw [vch, abs_of_nonneg (by linarith only [hc0])]; exact hc1
      have b1 : |val d * val (d64 A.P.c0h)| ≤ |val d| * (3 / 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcv (abs_nonneg _)
      obtain ⟨ft, rt⟩ := lcr_mul m fd fch (b1.trans (by linarith only [hdb]))
      have et := rt.abs_le b1
      rw [vch] at et
      have hch : |(c0h : ℝ) - 1 / L| ≤ 1 / 2 ^ 52 := by
        have := abs_sub_le (c0h : ℝ) (c0h + c0l) (1 / L)
        rw [show (c0h : ℝ) - (c0h + c0l) = -c0l by ring, abs_neg] at this
        linarith only [this, hcl, hcc]
      have hiL : |1 / L| ≤ 3 / 2 := by
        rw [abs_of_pos (by positivity), div_le_iff₀ hL0]; linarith only [hL1]
      have e2 : val d * (c0h : ℝ) - δ / L =
          val d * ((c0h : ℝ) - 1 / L) + (val d - δ) * (1 / L) := by ring
      have b2 : |val d * (c0h : ℝ) - δ / L| ≤ 1 / 2 ^ 100 := by
        rw [e2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have x1 := mul_le_mul hdb hch (abs_nonneg _) (by norm_num)
        have x2 := mul_le_mul hdδ hiL (abs_nonneg _) (by norm_num)
        linarith only [x1, x2]
      refine ⟨ft, ?_, ?_⟩
      · have := abs_sub_le (val (ExecFloat.Binary.mul d (d64 A.P.c0h) m)) (val d * c0h) (δ / L)
        linarith only [this, et.1, b2, hdb]
      · linarith only [et.2, hdb]
  -- `a`
  have hst0 := abs_nonneg st
  have hstb : |st| ≤ 1101 := by
    have := abs_add_le (val s) (val t)
    linarith only [this, F.hsb, F.htb]
  have haD : |val a0 + val D| ≤ |st| / 2 ^ 21 + 1 / 2 ^ 49 := by
    have := abs_add_le (val a0) (val D)
    linarith only [this, ha0b, hDb]
  obtain ⟨fa, ra⟩ := lcr_add m F.fa fD (haD.trans (by linarith only [hstb]))
  have ea := ra.abs_le haD
  rw [← hD]
  -- `Y`
  have hlog : Real.log (1 + val x) = Real.log (val u) + Real.log (1 + δ) := by
    have h0 : 0 < 1 + δ := by
      have := abs_le.1 hδb
      linarith only [this.1, show (1 : ℝ) / 2 ^ 51 < 1 by norm_num]
    rw [← Real.log_mul u0.ne' h0.ne']
    congr 1
    rw [hδ]; field_simp; ring
  have hlδ : |(Real.log (1 + δ) - δ) / L| ≤ 1 / 2 ^ 100 := by
    have h := log_near (hδb.trans (by norm_num))
    have h2' : δ * δ ≤ 1 / 2 ^ 51 * (1 / 2 ^ 51) := by
      rw [← abs_mul_abs_self δ]; exact mul_le_mul hδb hδb (abs_nonneg _) (by norm_num)
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    linarith only [h, h2', hL1]
  have hGv : |lfG L (val v)| ≤ |st| / 14 := by
    have hv' := F.hv
    have h := log_near (show |val v| ≤ 1 / 2 ^ 6 from hv'.trans (by norm_num))
    have hvM := F.hvM
    rw [← hst] at hvM
    rw [lfG, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL1 hst0
    linarith only [h, hvM, this, hst0]
  have hY9 : 1 / 2 ^ 10 ≤ |st| := by
    have h9 := log1p_big h1 h2
    have hYL : 1 / 2 ^ 10 * (7 / 6) ≤ |Real.log (1 + val x) / L| := by
      rw [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
      linarith only [h9, hL2]
    have e : Real.log (1 + val x) / L =
        Real.log (val u) / L + (δ / L + (Real.log (1 + δ) - δ) / L) := by
      rw [hlog]; ring
    have hδL : |δ / L| ≤ 1 / 2 ^ 50 := by
      rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
      linarith only [hδb, hL1]
    have hu : |Real.log (val u) / L| ≤ |st| * (11 / 10) := by
      have e2 : Real.log (val u) / L =
          -(st + val a0 + lfG L (val v) - Real.log (val u) / L) +
            (st + val a0 + lfG L (val v)) := by
        ring
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have t1 := abs_add_le (st + val a0) (lfG L (val v))
      have t2 := abs_add_le st (val a0)
      linarith only [t1, t2, hY0, ha0b, hGv, hst0]
    rw [e] at hYL
    have t1 := abs_add_le (Real.log (val u) / L) (δ / L + (Real.log (1 + δ) - δ) / L)
    have t2 := abs_add_le (δ / L) ((Real.log (1 + δ) - δ) / L)
    linarith only [hYL, t1, t2, hu, hδL, hlδ]
  set a := ExecFloat.Binary.add a0 D m with had
  have baa : |val a| ≤ |st| / 2 ^ 20 := by linarith only [ea.2, hY9, hst0]
  have hY : |st + val a + lfG L (val v) - Real.log (1 + val x) / L| ≤ 6 * |st| / 2 ^ 70 := by
    have e : st + val a + lfG L (val v) - Real.log (1 + val x) / L =
        (st + val a0 + lfG L (val v) - Real.log (val u) / L) + (val a - (val a0 + val D)) +
          (val D - δ / L) - (Real.log (1 + δ) - δ) / L := by
      rw [hlog]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have t1 := abs_add_le ((st + val a0 + lfG L (val v) - Real.log (val u) / L) +
      (val a - (val a0 + val D))) (val D - δ / L)
    have t2 := abs_add_le (st + val a0 + lfG L (val v) - Real.log (val u) / L)
      (val a - (val a0 + val D))
    linarith only [t1, t2, hY0, ea.1, hDδ, hlδ, hY9, hst0]
  exact ⟨F.fv, F.fs, F.ft, fa, F.hv, F.hsg, F.hsb, F.htb, F.hts, F.hM0, F.hvM, baa, hY⟩

end Mathri.Log1p.AnyMode.NoFma
