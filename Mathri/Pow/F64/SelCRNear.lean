/-
The near range (`|th| < lim`, `|tl| < 2^-6`) of the correctly rounded kernels of `Mathri.Pow.F64.SelCRKer`, on
every normal `ax > 0` and finite `y`: where the rounding test passes, the value is `RN(2^(y·log2 ax))`, and the
two ends of the test are finite and not `0`.

At `ax = 1` and at `|y| ≤ 2^-70` (`y = 0` among them), where `Mathri.Pow.F64.CR.FastKer` says nothing, `T` is
`1` and `q ± e` so small that both ends and the value are `1`.
-/
module

public import Mathri.Pow.F64.CR.FastFns
public import Mathri.Pow.F64.SelP0Ker
import Mathri.Pow.F64.SelP0Spec
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.FastStage
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.CR.DdStage
import Mathri.Pow.F64.Far
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44 p0TabOK)
open Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK ddIn rOf)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- The ends of the test are finite and not `0`. -/
theorem ends_ne (nf : Bool) {X κ : ℝ} {T q s : Binary64} (K : Ker X κ T q) (hκ : κ ≤ 1 / 8)
    (hX : -1013 ≤ X) (hXn : nf = true → -1001 ≤ X) (fs : Fin64 s) (hs : |val s| ≤ 16 / 10000) :
    Fin64 (ma nf T s T) ∧ val (ma nf T s T) ≠ 0 := by
  have lo : (2 : ℝ) ^ (-1015 : ℤ) ≤ val T := by
    have p1 := Mathri.Real.two_rpow_le hX
    rw [show (-1013 : ℝ) = ((-1013 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int] at p1
    have t0 := K.t0
    have h2 := (abs_le.1 (K.hV.trans (mul_le_mul_of_nonneg_left hκ t0.le))).2
    have hq := mul_le_mul_of_nonneg_left K.q1 t0.le
    rw [← abs_of_pos t0, ← abs_mul, abs_of_pos t0] at hq
    have q2 := (abs_le.1 hq).2
    have e1 : (2 : ℝ) ^ (-1013 : ℤ) = 4 * 2 ^ (-1015 : ℤ) := by
      rw [show (-1013 : ℤ) = 2 + -1015 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have c := two_zpow_pos (-1015)
    linarith only [p1, h2, q2, e1, t0, c]
  obtain ⟨f, v, d⟩ := ma_tq nf K.fT fs K.t0 K.t1 hs fun g => K.low hκ (hXn g)
  refine ⟨f, fun c => ?_⟩
  rw [v] at c
  have t0 := K.t0
  have ts : |val T * val s| ≤ val T * (16 / 10000) := by
    rw [abs_mul, abs_of_pos t0]; exact mul_le_mul_of_nonneg_left hs t0.le
  have x1 : xE nf ≤ 1 / 100 := by unfold xE; split_ifs <;> norm_num
  have d' := d.trans (mul_le_mul_of_nonneg_left x1 t0.le)
  generalize pTs nf (val T * val s) = P at *
  obtain ⟨a1, -⟩ := abs_le.1 ts
  obtain ⟨b1, -⟩ := abs_le.1 d'
  have big_ : val T / 2 ≤ P + val T := by linarith only [a1, b1, t0]
  have r := roundAt_err (P + val T)
  have pos : 0 ≤ P + val T := le_trans (by positivity) big_
  rw [c, zero_sub, abs_neg, abs_of_nonneg pos] at r
  have e2 : (2 : ℝ) ^ (-1015 : ℤ) = 2 ^ 60 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1015 : ℤ) = 60 + -1075 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have c2 := two_zpow_pos (-1075)
  have e3 : u = 1 / 2 ^ 53 := by unfold u; norm_num
  unfold η at r
  rw [e3] at r
  generalize (2 : ℝ) ^ (-1015 : ℤ) = d0 at *
  generalize (2 : ℝ) ^ (-1075 : ℤ) = c0 at *
  linarith only [r, big_, lo, e2, c2, pos]

/-! ## Next to `1` -/

/-- `1 + s` rounds to `1` for `|s| ≤ 2^-54`. -/
theorem round_one_add {s : ℝ} (h : |s| ≤ 1 / 2 ^ 54) : Model.roundAt fmt (1 + s) = 1 := by
  have one := one_val64
  have c : ∀ (w : Nat) (q : ℚ), (Fin64 (d64 w) ∧ val (d64 w) = q) →
      d64 0x3ff0000000000000 + d64 w = d64 0x3ff0000000000000 → Fin64 (d64 0x3ff0000000000000 + d64 w) →
      Model.roundAt fmt (1 + q) = 1 := fun w q hw e f => by
    have := add_val f
    rw [e, one.2, hw.2] at this
    exact this.symm
  have hi := of_decodes (w := 0x3c90000000000000) (q := 1 / 2 ^ 54) (by decide +kernel)
  have lo := of_decodes (w := 0xbc90000000000000) (q := -(1 / 2 ^ 54)) (by decide +kernel)
  have e1 : d64 0x3ff0000000000000 + d64 0x3c90000000000000 = d64 0x3ff0000000000000 := by decide +kernel
  have e2 : d64 0x3ff0000000000000 + d64 0xbc90000000000000 = d64 0x3ff0000000000000 := by decide +kernel
  have a := c _ _ hi e1 (by rw [e1]; exact one.1)
  have b := c _ _ lo e2 (by rw [e2]; exact one.1)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have m1 := Model.roundAt_mono fmt (show (1 : ℝ) + ((-(1 / 2 ^ 54) : ℚ) : ℝ) ≤ 1 + s by
    push_cast; linarith only [h1])
  have m2 := Model.roundAt_mono fmt (show (1 : ℝ) + s ≤ 1 + ((1 / 2 ^ 54 : ℚ) : ℝ) by
    push_cast; linarith only [h2])
  rw [b] at m1
  rw [a] at m2
  exact le_antisymm m2 m1

/-- `1 + 1·s` is `1` for a float `|s| ≤ 2^-54`. -/
theorem ma_one (nf : Bool) {s : Binary64} (fs : Fin64 s) (h : |val s| ≤ 1 / 2 ^ 54) :
    Fin64 (ma nf (d64 0x3ff0000000000000) s (d64 0x3ff0000000000000)) ∧
      val (ma nf (d64 0x3ff0000000000000) s (d64 0x3ff0000000000000)) = 1 := by
  obtain ⟨f1, v1⟩ := one_val64
  have s1 : |val s| ≤ 1 := h.trans (by norm_num)
  cases nf
  · have f : Fin64 (ExecFloat.Binary.fma (d64 0x3ff0000000000000) s (d64 0x3ff0000000000000)) :=
      fma_fin f1 fs f1 (by
        rw [v1, one_mul]
        exact (abs_add_le _ _).trans ((add_le_add s1 (le_of_eq abs_one)).trans (by norm_num)))
    refine ⟨f, ?_⟩
    change val (ExecFloat.Binary.fma (d64 0x3ff0000000000000) s (d64 0x3ff0000000000000)) = 1
    rw [fma_val f, v1, one_mul, add_comm]
    exact round_one_add h
  · have fm : Fin64 (d64 0x3ff0000000000000 * s) := mul_fin f1 fs (by
      rw [v1, one_mul]; exact s1.trans (by norm_num))
    have vm : val (d64 0x3ff0000000000000 * s) = val s := by
      rw [mul_val fm, v1, one_mul]; exact roundAt_of_onGrid (onGrid_val fs)
    have f : Fin64 (d64 0x3ff0000000000000 * s + d64 0x3ff0000000000000) := add_fin fm f1 (by
      rw [vm, v1]
      exact (abs_add_le _ _).trans ((add_le_add s1 (le_of_eq abs_one)).trans (by norm_num)))
    refine ⟨f, ?_⟩
    change val (d64 0x3ff0000000000000 * s + d64 0x3ff0000000000000) = 1
    rw [add_val f, vm, v1, add_comm]
    exact round_one_add h

/-- `|q| ≤ 2^-56` for a tiny `rr` and `tl`, with `Tt = 0`. -/
private theorem q_tiny (nf : Bool) {a t : Binary64} (fa : Fin64 a) (ft : Fin64 t) (va : |val a| ≤ 1 / 2 ^ 58)
    (vt : |val t| ≤ 1 / 2 ^ 64) : Fin64 (fsq nf a t (d64 0)) ∧ |val (fsq nf a t (d64 0))| ≤ 1 / 2 ^ 56 := by
  have zz : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have vre0 : |val a + val t| ≤ 1 / 2 ^ 57 :=
    (abs_add_le _ _).trans ((add_le_add va vt).trans (by norm_num))
  have fre : Fin64 (a + t) := add_fin fa ft (vre0.trans (by norm_num))
  have vre : |val (a + t)| ≤ 1 / 2 ^ 56 := by
    rw [add_val fre]; exact (rnd_le vre0).trans (by norm_num)
  obtain ⟨fr2, vr2⟩ := mul_le fre fre vre vre (by norm_num)
  have vr2' : |val ((a + t) * (a + t))| ≤ 1 / 2 ^ 100 := vr2.trans (by norm_num)
  have ln : Fin64 (d64 wLN) ∧ |val (d64 wLN)| ≤ 2 := const_le (w := BitVec.ofNat 64 wLN) (by decide +kernel)
  have w1c : Fin64 (d64 w1) ∧ |val (d64 w1)| ≤ 2 := const_le (w := BitVec.ofNat 64 w1) (by decide +kernel)
  have e2c : Fin64 (d64 wE2) ∧ |val (d64 wE2)| ≤ 2 := const_le (w := BitVec.ofNat 64 wE2) (by decide +kernel)
  have e3 : Fin64 (d64 wE3) ∧ |val (d64 wE3)| ≤ 2 := const_le (w := BitVec.ofNat 64 wE3) (by decide +kernel)
  have e4 : Fin64 (d64 wE4) ∧ |val (d64 wE4)| ≤ 2 := const_le (w := BitVec.ofNat 64 wE4) (by decide +kernel)
  have e5 : Fin64 (d64 wE5) ∧ |val (d64 wE5)| ≤ 2 := const_le (w := BitVec.ofNat 64 wE5) (by decide +kernel)
  unfold fsq fsX fsQe
  have tln : Fin64 (t * d64 wLN) ∧ |val (t * d64 wLN)| ≤ 1 / 2 ^ 62 := by
    have := mul_le ft ln.1 vt ln.2 (by norm_num)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  obtain ⟨f0, x0⟩ := ma_le nf (D := 3) fa ln.1 w1c.1 va ln.2 w1c.2 (by norm_num) (by norm_num)
  obtain ⟨f1, x1⟩ := ma_le nf (D := 1 / 2 ^ 61) zz.1 f0 tln.1 (by rw [zz.2, abs_zero] : |val (d64 0)| ≤ 0)
    x0 tln.2
    (by norm_num) (by norm_num)
  obtain ⟨f2, x2⟩ := ma_le nf (D := 3) fre e5.1 e4.1 vre e5.2 e4.2 (by norm_num) (by norm_num)
  obtain ⟨f3, x3⟩ := ma_le nf (D := 3) fre e3.1 e2c.1 vre e3.2 e2c.2 (by norm_num) (by norm_num)
  obtain ⟨f4, x4⟩ := ma_le nf (D := 4) fr2 f2 f3 vr2' x2 x3 (by norm_num) (by norm_num)
  obtain ⟨f5, x5⟩ := ma_le nf (D := 1 / 2 ^ 60) fr2 f4 f1 vr2' x4 x1 (by norm_num) (by norm_num)
  exact ma_le nf fa ln.1 f5 va ln.2 x5 (by norm_num) (by norm_num)

/-! ## The near range -/

/-- `T`, `q` and the width of the kernel. -/
def nT (nf : Bool) (E : List (BitVec 64)) (y r s0 : Binary64) : Binary64 :=
  fsT (fsExp E) (fsV nf y (fsM nf r s0))

def nQ (nf : Bool) (E : List (BitVec 64)) (y r s0 ll : Binary64) : Binary64 :=
  fsq nf (y * fsSh r s0 - (fsV nf y (fsM nf r s0) - d64 wSH44)) (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))
    (fsTt (fsExp E) (fsV nf y (fsM nf r s0)))

def nE (nf : Bool) (y r s0 ll : Binary64) : Binary64 := fse nf (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))

/-- What the near range promises: the ends of the test are finite and not `0`, and where the test passes, the
value rounds `2^X`. -/
def NearOK (nf : Bool) (X : ℝ) (T q e : Binary64) : Prop :=
  (∀ s : Binary64, s = q - e ∨ s = q + e ∨ s = q → Fin64 (ma nf T s T) ∧ val (ma nf T s T) ≠ 0) ∧
    ((fsEnd nf T q e).2 = 0#64 → RN64 (fsEnd nf T q e).1 ((2 : ℝ) ^ X))

/-- Both ends and the value are `1`. -/
private theorem near_one (nf : Bool) {X : ℝ} (hX : |X| ≤ 1 / 2 ^ 57) {q e : Binary64} (fq : Fin64 q) (fe : Fin64 e)
    (hq : |val q| ≤ 1 / 2 ^ 56) (e0 : 0 ≤ val e) (he : val e ≤ 1 / 2 ^ 55) :
    NearOK nf X (d64 0x3ff0000000000000) q e := by
  have eb : |val q| + val e ≤ 1 / 2 ^ 54 := by
    linarith only [hq, he, show (1 : ℝ) / 2 ^ 56 + 1 / 2 ^ 55 ≤ 1 / 2 ^ 54 by norm_num]
  have g54 : OnGrid (1 / 2 ^ 54 : ℝ) := by
    have := of_decodes (w := 0x3c90000000000000) (q := 1 / 2 ^ 54) (by decide +kernel)
    have g := onGrid_val this.1
    rw [this.2] at g
    push_cast at g
    exact g
  have rnd : ∀ z : ℝ, |z| ≤ 1 / 2 ^ 54 → |Model.roundAt fmt z| ≤ 1 / 2 ^ 54 := fun z hz => by
    obtain ⟨a, b⟩ := abs_le.1 hz
    have m1 := Model.roundAt_mono fmt a
    have m2 := Model.roundAt_mono fmt b
    rw [Model.roundAt_neg_nearest, roundAt_of_onGrid g54] at m1
    rw [roundAt_of_onGrid g54] at m2
    exact abs_le.2 ⟨m1, m2⟩
  have both : ∀ s : Binary64, s = q - e ∨ s = q + e ∨ s = q → Fin64 s ∧ |val s| ≤ 1 / 2 ^ 54 := by
    intro s g
    rcases g with g | g | g <;> subst g
    · have w : |val q - val e| ≤ 1 / 2 ^ 54 := (abs_sub _ _).trans (by rwa [abs_of_nonneg e0])
      have f : Fin64 (q - e) := sub_fin fq fe (w.trans (by norm_num))
      exact ⟨f, by rw [sub_val f]; exact rnd _ w⟩
    · have w : |val q + val e| ≤ 1 / 2 ^ 54 := (abs_add_le _ _).trans (by rwa [abs_of_nonneg e0])
      have f : Fin64 (q + e) := add_fin fq fe (w.trans (by norm_num))
      exact ⟨f, by rw [add_val f]; exact rnd _ w⟩
    · exact ⟨fq, hq.trans (by norm_num)⟩
  have m : ∀ s : Binary64, s = q - e ∨ s = q + e ∨ s = q →
      Fin64 (ma nf (d64 0x3ff0000000000000) s (d64 0x3ff0000000000000)) ∧
        val (ma nf (d64 0x3ff0000000000000) s (d64 0x3ff0000000000000)) = 1 := fun s g =>
    ma_one nf (both s g).1 (both s g).2
  refine ⟨fun s g => ⟨(m s g).1, by rw [(m s g).2]; norm_num⟩, fun _ => ?_⟩
  have v := m (if nf then q + e else q) (by split_ifs; exacts [.inr (.inl rfl), .inr (.inr rfl)])
  have r : Model.roundAt fmt ((2 : ℝ) ^ X) = 1 := one_rn (hX.trans_lt (by norm_num))
  refine ⟨fun _ => ⟨v.1, v.2.trans r.symm⟩, fun g => absurd g (not_le.2 (Dd.rpow_lt_ovf ?_))⟩
  exact hX.trans (by norm_num)

theorem near (nf : Bool) {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true)
    (hE' : ddExpOK E = true) (h1 : TabZ E) {y ax : Binary64} (fy : Fin64 y) (fx : Fin64 ax)
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ax)
    (hth : (absW (y * fsSh (rOf nf T ax) (ddIn T ax).2.1)).toNat < (Red.bCr nf).toNat)
    (htl : (absW (fsTl nf y (fsSh (rOf nf T ax) (ddIn T ax).2.1)
      (fsLo nf (rOf nf T ax) (ddIn T ax).2.1 (ddIn T ax).2.2))).toNat < wTl.toNat) :
    NearOK nf (val y * Real.logb 2 (val ax)) (nT nf E y (rOf nf T ax) (ddIn T ax).2.1)
      (nQ nf E y (rOf nf T ax) (ddIn T ax).2.1 (ddIn T ax).2.2)
      (nE nf y (rOf nf T ax) (ddIn T ax).2.1 (ddIn T ax).2.2) := by
  have I := Dd.ddIn_specR nf hT fx hlo
  unfold nT nQ nE
  generalize rOf nf T ax = r, (ddIn T ax).2.1 = s0, (ddIn T ax).2.2 = ll at *
  have x0 : 0 < val ax := lt_of_lt_of_le (two_zpow_pos _) hlo
  obtain ⟨fth, th1⟩ := Fs.fs_lt (by cases nf <;> decide) (by cases nf <;> decide) hth
  have wB : wordAbs (Red.bCr nf).toNat = if nf then 896 else 1012 := by
    cases nf
    · change wordAbs 0x408fa00000000000 = 1012; unfold wordAbs; norm_num
    · change wordAbs 0x408c000000000000 = 896; unfold wordAbs; norm_num
  rw [wB] at th1
  obtain ⟨ftl, tl1⟩ := Fs.fs_lt (by decide) (by decide) htl
  rw [show wordAbs wTl.toNat = 1 / 64 by change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num] at tl1
  obtain ⟨fe, e2, e3⟩ := fse_spec nf ftl tl1
  have e0 : 0 ≤ val (fse nf (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))) := by
    refine le_trans ?_ e2
    have : 0 ≤ kE nf |val (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))| := by unfold kE; split_ifs <;> positivity
    have : 0 ≤ xE nf := by unfold xE; split_ifs <;> positivity
    positivity
  -- the logarithm at `ax = 1`, and elsewhere
  have zl : val ax = 1 → Z (fsSh r s0) ∧ Z (fsLo nf r s0 ll) ∧ Z (fsM nf r s0) := fun hx => by
    rcases I.cs with ⟨s00, l00, eL⟩ | ⟨-, -, -, -, -, b⟩
    · rw [hx, Real.logb_one] at eL
      obtain ⟨a, -⟩ := abs_le.1 I.hr
      have pos : 0 < 1 + val r := by linarith only [a]
      have r0 : val r = 0 := by
        have e := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) pos
        rw [← eL, Real.rpow_zero] at e
        linarith only [e]
      exact z_log nf ⟨I.fr, r0⟩ ⟨I.fs, s00⟩ ⟨I.ft, l00⟩
    · rw [hx, Real.logb_one, abs_zero] at b
      norm_num at b
  have zz : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have sh44 : Fin64 (d64 wSH44) := (of_decodes (w := wSH44) (q := 3 * 2 ^ 43) (by decide +kernel)).1
  -- the end of both tiny cases
  have fin : fsV nf y (fsM nf r s0) = d64 wSH44 → |val (y * fsSh r s0)| ≤ 1 / 2 ^ 58 →
      |val (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))| ≤ 1 / 2 ^ 64 →
      |val y * Real.logb 2 (val ax)| ≤ 1 / 2 ^ 57 →
      NearOK nf (val y * Real.logb 2 (val ax)) (fsT (fsExp E) (fsV nf y (fsM nf r s0)))
        (fsq nf (y * fsSh r s0 - (fsV nf y (fsM nf r s0) - d64 wSH44)) (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))
          (fsTt (fsExp E) (fsV nf y (fsM nf r s0)))) (fse nf (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))) := by
    intro ev vth vt hX
    rw [ev, h1.1, h1.2]
    generalize fse nf (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)) = e at *
    generalize fsTl nf y (fsSh r s0) (fsLo nf r s0 ll) = t at *
    generalize y * fsSh r s0 = w at *
    have d0 : Fin64 (d64 wSH44 - d64 wSH44) ∧ val (d64 wSH44 - d64 wSH44) = 0 := by
      have f : Fin64 (d64 wSH44 - d64 wSH44) := sub_fin sh44 sh44 (by rw [sub_self, abs_zero]; positivity)
      exact ⟨f, by rw [sub_val f, sub_self]; exact roundAt_of_onGrid onGrid_zero⟩
    have rr : Fin64 (w - (d64 wSH44 - d64 wSH44)) ∧ val (w - (d64 wSH44 - d64 wSH44)) = val w := by
      have f : Fin64 (w - (d64 wSH44 - d64 wSH44)) := sub_fin fth d0.1 (by
        rw [d0.2, sub_zero]; exact vth.trans (by norm_num))
      exact ⟨f, by rw [sub_val f, d0.2, sub_zero]; exact roundAt_of_onGrid (onGrid_val fth)⟩
    obtain ⟨fq, vq⟩ := q_tiny nf rr.1 ftl (rr.2.symm ▸ vth) vt
    exact near_one nf hX fq fe vq e0 e3
  by_cases hx1 : val ax = 1
  · obtain ⟨zs, zlo, zm⟩ := zl hx1
    have vm : val y * val (fsM nf r s0) = 0 := by rw [zm.2, mul_zero]
    have th := z_mul fy zs.1 (.inr zs.2)
    have tl := z_tl nf fy zs.1 zlo.1 (.inr ⟨zs.2, zlo.2⟩) ftl
    refine fin (v_shift nf fy zm.1 (by rw [vm, abs_zero]; positivity)) (by rw [th.2, abs_zero]; positivity)
      (by rw [tl.2, abs_zero]; positivity) (by rw [hx1, Real.logb_one, mul_zero, abs_zero]; positivity)
  have L0 : Real.logb 2 (val ax) ≠ 0 := Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) x0 hx1
  have H := inL_of_in L0 I
  obtain ⟨fs, fl, fm, s1, s2, l1, -, -, m1⟩ := fsLog_spec nf H
  have nr := sh_near L0 I fs
  have Lmin := log_ne_one fx x0 hx1
  generalize Real.logb 2 (val ax) = L at *
  have shL : |L| * (399 / 400) ≤ |val (fsSh r s0)| := by
    have a := abs_sub_abs_le_abs_sub L (val (fsSh r s0))
    rw [abs_sub_comm] at a
    linarith only [a, nr]
  by_cases y1 : |val y| ≤ 1 / 2 ^ 70
  · have lo9 : |val (fsLo nf r s0 ll)| ≤ 9 := l1.trans (by
      have := div_le_div_of_nonneg_right s2 (by positivity : (0 : ℝ) ≤ 2 ^ 7)
      exact this.trans (by norm_num))
    have m2 : |val (fsM nf r s0)| ≤ 1200 := by
      have a := abs_sub_abs_le_abs_sub (val (fsM nf r s0)) (val (fsSh r s0) + val (fsLo nf r s0 ll))
      have b := abs_add_le (val (fsSh r s0)) (val (fsLo nf r s0 ll))
      linarith only [a, b, m1, lo9, s2, abs_nonneg (val (fsSh r s0)),
        div_le_div_of_nonneg_right s2 (by positivity : (0 : ℝ) ≤ 2 ^ 28),
        show (1101 : ℝ) / 2 ^ 28 ≤ 1 by norm_num]
    have ys : |val y * val (fsSh r s0)| ≤ 1 / 2 ^ 59 := by
      rw [abs_mul]
      exact (mul_le_mul y1 s2 (abs_nonneg _) (by positivity)).trans (by norm_num)
    have ev : fsV nf y (fsM nf r s0) = d64 wSH44 := v_shift nf fy fm (by
      rw [abs_mul]
      exact (mul_le_mul y1 m2 (abs_nonneg _) (by positivity)).trans (by norm_num))
    have vth : |val (y * fsSh r s0)| ≤ 1 / 2 ^ 58 := by
      rw [mul_val fth]
      exact (rnd_le ys).trans (by norm_num)
    have vt : |val (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))| ≤ 1 / 2 ^ 64 := by
      have a2 : |val y| ≤ 2 ^ 64 := y1.trans (by norm_num)
      have b2 : |val (fsSh r s0)| ≤ 2 ^ 64 := s2.trans (by norm_num)
      obtain ⟨-, fP, eP⟩ := pdTP_spec nf fy fs a2 b2 (ys.trans (by norm_num))
      have er := weaken_η (roundAt_err (val y * val (fsSh r s0)))
      rw [← mul_val fth] at er
      have P : |val (pdTP nf y (fsSh r s0) (y * fsSh r s0))| ≤ 1 / 2 ^ 93 := by
        have t := abs_sub_abs_le_abs_sub (val (pdTP nf y (fsSh r s0) (y * fsSh r s0)))
          (val y * val (fsSh r s0) - val (y * fsSh r s0))
        rw [abs_sub_comm] at er
        have c : (1 : ℝ) / 9007199254740992 * (1 / 2 ^ 59) + 1 / 2 ^ 200 + 1 / 2 ^ 94 ≤ 1 / 2 ^ 93 := by
          norm_num
        linarith only [t, eP, er, ys, c]
      unfold fsTl
      exact (ma_le nf fy fl fP y1 lo9 P (D := 1 / 2 ^ 65) (by norm_num) (by norm_num)).2.trans (by norm_num)
    have hX : |val y * L| ≤ 1 / 2 ^ 57 := by
      have b : |L| ≤ 2202 := by linarith only [shL, s2, abs_nonneg L]
      rw [abs_mul]
      exact (mul_le_mul y1 b (abs_nonneg _) (by positivity)).trans (by norm_num)
    exact fin ev vth vt hX
  -- `|y| > 2^-70`
  have y1' : 1 / 2 ^ 70 ≤ |val y| := (not_le.1 y1).le
  have at0 : (absW (y * fsSh r s0)).toNat < w1080.toNat := lt_of_lt_of_le hth (by cases nf <;> decide)
  have y2 : |val y| ≤ 2 ^ 64 := by
    by_contra c
    have c := not_le.1 c
    have a := (big fy fs).1 at0
    rw [abs_mul] at a
    have b : (2 : ℝ) ^ 64 * (1 / 2 ^ 53 * (399 / 400)) ≤ |val y| * |val (fsSh r s0)| :=
      mul_le_mul c.le ((mul_le_mul_of_nonneg_right Lmin (by norm_num)).trans shL) (by positivity) (abs_nonneg _)
    have d : (1100 : ℝ) < 2 ^ 64 * (1 / 2 ^ 53 * (399 / 400)) := by norm_num
    linarith only [a, b, d]
  have th2 : |val (y * fsSh r s0)| < 1020 := th1.trans_le (by split_ifs <;> norm_num)
  have hX : |val y * L - val y * L| ≤ 1 / 2 ^ 90 := by rw [sub_self, abs_zero]; positivity
  have K := fk_spec nf hE hE' H fy y1' y2 hX fth th2 tl1
  have xb := fk_X nf H fy y1' y2 hX th2 tl1
  have kk : kE nf |val (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))| + 1 / 2 ^ 88 ≤ 1 / 8 := by
    unfold kE; split_ifs <;> linarith only [tl1]
  have X1 : |val y * L| ≤ (if nf then 896 else 1012) + 1 / 32 := xb.trans (add_le_add th1.le le_rfl)
  have lo : nf = true → -1001 ≤ val y * L := fun c => by
    rw [ite_eq_left c] at X1
    linarith only [(abs_le.1 X1).1]
  have X2 : |val y * L| ≤ 1012 + 1 / 32 := X1.trans (by split_ifs <;> norm_num)
  generalize val y * L = X at *
  generalize fsT (fsExp E) (fsV nf y (fsM nf r s0)) = Tb at *
  generalize fsq nf _ _ (fsTt (fsExp E) (fsV nf y (fsM nf r s0))) = q at *
  generalize fsTl nf y (fsSh r s0) (fsLo nf r s0 ll) = tl at *
  refine ⟨?_, fun h => ?_⟩
  swap
  · obtain ⟨f, v⟩ := fsEnd_spec nf ftl tl1 K (fun c => K.low kk (lo c)) h
    exact ⟨fun _ => ⟨f, v⟩, fun g => absurd g (not_le.2 (Dd.rpow_lt_ovf (X2.trans (by norm_num))))⟩
  have q1 := K.q1
  have nr' : ∀ w : ℝ, |w| ≤ 151 / 100000 → |Model.roundAt fmt w| ≤ 16 / 10000 := fun w hw => by
    have a := weaken_η (roundAt_err w)
    have b := abs_sub_abs_le_abs_sub (Model.roundAt fmt w) w
    linarith only [a, b, hw, abs_nonneg w, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 1000000000 by norm_num]
  have eb : |val q| + val (fse nf tl) ≤ 151 / 100000 := by
    linarith only [q1, e3, show (1 : ℝ) / 2 ^ 55 ≤ 1 / 100000 by norm_num]
  have both : ∀ s : Binary64, s = q - fse nf tl ∨ s = q + fse nf tl ∨ s = q →
      Fin64 s ∧ |val s| ≤ 16 / 10000 := by
    intro s g
    rcases g with g | g | g <;> subst g
    · have w : |val q - val (fse nf tl)| ≤ 151 / 100000 := (abs_sub _ _).trans (by rwa [abs_of_nonneg e0])
      have f : Fin64 (q - fse nf tl) := sub_fin K.fq fe (w.trans (by norm_num))
      exact ⟨f, by rw [sub_val f]; exact nr' _ w⟩
    · have w : |val q + val (fse nf tl)| ≤ 151 / 100000 := (abs_add_le _ _).trans (by rwa [abs_of_nonneg e0])
      have f : Fin64 (q + fse nf tl) := add_fin K.fq fe (w.trans (by norm_num))
      exact ⟨f, by rw [add_val f]; exact nr' _ w⟩
    · exact ⟨K.fq, q1.trans (by norm_num)⟩
  intro s g
  obtain ⟨f, h⟩ := both s g
  obtain ⟨x1, -⟩ := abs_le.1 X2
  exact ends_ne nf K kk (by linarith only [x1]) lo f h

end Mathri.Pow.F64.Sel
