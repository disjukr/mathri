/-
The ends of a program of every rounding mode without FMA, from a double-double `h + l` close to its value
`v`, `e` the relative width of the test:

* `zivDDN`: `lb = h + (l - e·h)` and `ub = h + (l + e·h)`; `v` rounded in the mode if they are equal, else NaN
  (`zivDDN_spec`), as `Mathri.F64.zivDD` with FMA;
* `endsDD`: if moreover `d = (h - lb) + l`, which is `h + l - lb` rounded once, is larger than `e·h`, its sign
  tells on which side of `lb` the value lies: the two ends of the interval version, in every mode the same
  ones (`endsDD_enclX`). Else the slow path decides.

`Mathri.F64.fixDD` of the same `h + l` is faithful (`NearDD.faithful`).
-/
module

public import Mathri.F64.Directed
public import Mathri.F64.EndsSIR
public import Mathri.F64.EndsZ
public import Mathri.F64.Mode
public import Mathri.F64.ModeDD
public import Mathri.F64.ModeOut
public import Mathri.IR.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.MagExact
import Mathri.F64.ModeZiv
import Mathri.F64.Word
import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR

set_option exponentiation.threshold 2000

/-- `h + (l - w)` in the mode `m`. -/
def lbDD (m : Mode) (w h l : Binary64) : Binary64 :=
  ExecFloat.Binary.add h (ExecFloat.Binary.sub l w m) m

/-- `h + (l + w)` in the mode `m`. -/
def ubDD (m : Mode) (w h l : Binary64) : Binary64 :=
  ExecFloat.Binary.add h (ExecFloat.Binary.add l w m) m

/-- What `y` lacks of `h + l`, in the mode `m`. -/
def errDD (m : Mode) (y h l : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.sub h y m) l m

/-- `lb` and `ub` have the same word. -/
def zivEq (m : Mode) (w h l : Binary64) : Prop :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lbDD m w h l)) =
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ubDD m w h l))

instance (m : Mode) (w h l : Binary64) : Decidable (zivEq m w h l) := by unfold zivEq; infer_instance

/-- `v` rounded in the mode `m` from `h + l`, `E` the relative width of the test; or NaN. -/
def zivDDN (m : Mode) (E h l : Binary64) : Binary64 :=
  if zivEq m (ExecFloat.Binary.mul h E m) h l then lbDD m (ExecFloat.Binary.mul h E m) h l
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The test of `endsDD`: `lb = ub`, and `d` larger than `w` in magnitude. -/
def endsOKDD (m : Mode) (w h l : Binary64) : Prop :=
  zivEq m w h l ∧
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits w) &&& 0x7fffffffffffffff#64).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (errDD m (lbDD m w h l) h l)) &&&
        0x7fffffffffffffff#64).toNat

instance (m : Mode) (w h l : Binary64) : Decidable (endsOKDD m w h l) := by
  unfold endsOKDD; infer_instance

/-- The two ends around the value close to `h + l`, or those of the slow path. -/
def endsDD (m : Mode) (E h l : Binary64) (slow : Binary64 × Binary64) : Binary64 × Binary64 :=
  let w := ExecFloat.Binary.mul h E m
  if endsOKDD m w h l then
    endsSF (lbDD m w h l) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (errDD m (lbDD m w h l) h l)))
  else slow

/-! ## The analysis -/

/-- What the test needs: `h + l` within `B·|v|` of `v`, and `B` with the roundings of the test below `e`. -/
structure NearDD (E h l : Binary64) (v e B : ℝ) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  fE : Fin64 E
  hE : val E = e
  he1 : e ≤ 1 / 2 ^ 54
  hB0 : 0 ≤ B
  hBe : B + 36 / 2 ^ 69 ≤ 998 / 1000 * e
  hv : |val h + val l - v| ≤ B * |v|
  hl : |val l| ≤ 1 / 4000 * |v|
  h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |v|
  h2 : |v| ≤ 2 ^ (900 : ℤ)

variable {m : Mode} {E h l : Binary64} {v e B : ℝ}

private theorem big900 : 8 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem NearDD.bounds (H : NearDD E h l v e B) : 0 < |v| ∧ 0 ≤ e ∧ 36 / 2 ^ 69 ≤ e ∧
    B * |v| ≤ 1 / 2 ^ 54 * |v| ∧ 2 * η ≤ 1 / 2 ^ 80 * |v| ∧ 9997 / 10000 * |v| ≤ |val h| ∧
    |val h| ≤ 10003 / 10000 * |v| := by
  have he0 : 0 ≤ e := by linarith only [H.hB0, H.hBe]
  have hy0 : 0 < |v| := (two_zpow_pos _).trans_le H.h1
  have hBy : B * |v| ≤ 1 / 2 ^ 54 * |v| :=
    mul_le_mul_of_nonneg_right (by linarith only [H.hB0, H.hBe, H.he1, he0]) hy0.le
  have hη : 2 * η ≤ 1 / 2 ^ 80 * |v| := by
    have : 2 * η ≤ 1 / 2 ^ 80 * 2 ^ (-900 : ℤ) := by unfold η; norm_num
    exact this.trans (mul_le_mul_of_nonneg_left H.h1 (by norm_num))
  refine ⟨hy0, he0, by linarith only [H.hB0, H.hBe, he0], hBy, hη, ?_, ?_⟩
  · have a := abs_sub_abs_le_abs_sub v (val h + val l)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val h) (val l)
    linarith only [a, b, H.hv, hBy, H.hl, hy0]
  · have a := abs_le_of_sub H.hv
    have b : |val h| ≤ |val h + val l| + |val l| := by
      have := abs_sub (val h + val l) (val l); rwa [add_sub_cancel_right] at this
    linarith only [a, b, hBy, H.hl, hy0]

/-- The width `w = RM(h·e)`. -/
private theorem NearDD.width (m : Mode) (H : NearDD E h l v e B) :
    Fin64 (ExecFloat.Binary.mul h E m) ∧
      |val (ExecFloat.Binary.mul h E m) - val h * e| ≤ 1 / 2 ^ 79 * |v| ∧
        |val h * e| ≤ 1 / 2 ^ 53 * |v| := by
  obtain ⟨hy0, he0, -, -, hη, -, hHhi⟩ := H.bounds
  have hHe : |val h * e| ≤ 1 / 2 ^ 53 * |v| := by
    rw [abs_mul, abs_of_nonneg he0]
    have := mul_le_mul hHhi H.he1 he0 (by positivity : (0 : ℝ) ≤ 10003 / 10000 * |v|)
    linarith only [this, hy0]
  have h2 := H.h2
  have big := big900
  generalize (2 : ℝ) ^ (900 : ℤ) = T at h2 big
  obtain ⟨f, w⟩ := mulM_spec m H.fh H.fE (by rw [H.hE]; linarith only [hHe, h2, big, hy0])
  have ev := roundAtM_err m (val h * val E)
  rw [← w, H.hE, u_eq] at ev
  exact ⟨f, by linarith only [ev, hHe, hη, hy0], hHe⟩

/-- One end of the test: `h + d` rounded, `d` close to `l + f`. -/
private theorem NearDD.shift (m : Mode) (H : NearDD E h l v e B) {a : Binary64} {f : ℝ} (fa : Fin64 a)
    (va : val a = Model.roundAt fmt (val l + f) m) (hf : |f| ≤ 1 / 2 ^ 52 * |v|) :
    Fin64 (ExecFloat.Binary.add h a m) ∧
      val (ExecFloat.Binary.add h a m) = Model.roundAt fmt (val h + val a) m ∧
        |val a - (val l + f)| ≤ 33 / 2 ^ 69 * |v| := by
  obtain ⟨hy0, -, -, -, hη, -, hHhi⟩ := H.bounds
  have m1 : |val l + f| ≤ 1 / 3999 * |v| :=
    (abs_add_le _ _).trans (by linarith only [hf, H.hl, hy0])
  have ev := roundAtM_err m (val l + f)
  rw [← va, u_eq] at ev
  have ev' : |val a - (val l + f)| ≤ 33 / 2 ^ 69 * |v| := by linarith only [ev, m1, hη, hy0]
  have b := abs_le_of_sub ev'
  have h2 := H.h2
  have big := big900
  generalize (2 : ℝ) ^ (900 : ℤ) = T at h2 big
  obtain ⟨g2, v2⟩ := addM_spec m H.fh fa (by
    refine (abs_add_le _ _).trans ?_; linarith only [b, m1, hHhi, h2, big, hy0])
  exact ⟨g2, v2, ev'⟩

/-- **Where the test passes**, `lb` is `v` rounded in `m`, and `h - lb` is exact. -/
private theorem NearDD.passed (H : NearDD E h l v e B)
    (hc : zivEq m (ExecFloat.Binary.mul h E m) h l) :
    Fin64 (lbDD m (ExecFloat.Binary.mul h E m) h l) ∧
      val (lbDD m (ExecFloat.Binary.mul h E m) h l) = Model.roundAt fmt v m ∧
        OnGrid (val h - val (lbDD m (ExecFloat.Binary.mul h E m) h l)) ∧
          |val (lbDD m (ExecFloat.Binary.mul h E m) h l) - val h| ≤ 1 / 1000 * |v| := by
  obtain ⟨hy0, he0, -, hBy, hη, hHlo, hHhi⟩ := H.bounds
  obtain ⟨fw, ew, hHe⟩ := H.width m
  unfold zivEq at hc
  unfold lbDD ubDD at hc
  unfold lbDD
  set w := ExecFloat.Binary.mul h E m
  have bw : |val w| ≤ 1 / 2 ^ 52 * |v| := by
    have := abs_le_of_sub ew; linarith only [this, hHe, hy0]
  have big := big900
  have h2 := H.h2
  have small : |val l| + |val w| ≤ 2 ^ (1023 : ℤ) := by
    generalize (2 : ℝ) ^ (900 : ℤ) = T at h2 big
    linarith only [H.hl, bw, h2, big, hy0]
  obtain ⟨fa, va⟩ := subM_spec m H.fl fw ((abs_sub _ _).trans small)
  obtain ⟨fb, vb⟩ := addM_spec m H.fl fw ((abs_add_le _ _).trans small)
  rw [sub_eq_add_neg] at va
  obtain ⟨f1, v1, r1⟩ := H.shift m fa va (by rw [abs_neg]; exact bw)
  obtain ⟨f2, v2, r2⟩ := H.shift m fb vb bw
  set a := ExecFloat.Binary.sub l w m
  set b := ExecFloat.Binary.add l w m
  have heq : val (ExecFloat.Binary.add h a m) = val (ExecFloat.Binary.add h b m) := by
    have h1 := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.add h a m), h1,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have ba : |val a| ≤ 1 / 3000 * |v| := by
    have h3 := abs_le_of_sub r1
    have h4 := abs_add_le (val l) (-val w)
    rw [abs_neg] at h4
    linarith only [h3, h4, H.hl, bw, hy0]
  refine ⟨f1, ?_, ?_, ?_⟩
  · have hv := H.hv
    rw [v1, v2] at heq
    rw [v1]
    rw [abs_le] at r1 r2 ew hv
    have hBy2 : (B + 36 / 2 ^ 69) * |v| ≤ 998 / 1000 * e * |v| :=
      mul_le_mul_of_nonneg_right H.hBe hy0.le
    have heH : 998 / 1000 * e * |v| ≤ e * |val h| := by
      have := mul_le_mul_of_nonneg_left hHlo he0
      linarith only [this, mul_nonneg he0 hy0.le]
    rcases lt_trichotomy (val h) 0 with hn | h0 | hp
    · rw [abs_of_neg hn] at heH
      rw [heq]
      exact (roundAtM_squeeze m (by linarith only [r2, ew, heH, hBy2, hv, hy0])
        (by linarith only [r1, ew, heH, hBy2, hv, hy0]) heq.symm).symm
    · rw [h0, abs_zero] at hHlo; linarith only [hHlo, hy0]
    · rw [abs_of_pos hp] at heH
      exact (roundAtM_squeeze m (by linarith only [r1, ew, heH, hBy2, hv, hy0])
        (by linarith only [r2, ew, heH, hBy2, hv, hy0]) heq).symm
  · rw [v1]
    refine f2s_first_onGrid m (onGrid_val H.fh) (onGrid_val fa) ?_ ?_
    · linarith only [ba, hHlo, hy0]
    · have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 * 2 ^ (-900 : ℤ) := by norm_num
      refine this.trans ((mul_le_mul_of_nonneg_left H.h1 (by norm_num)).trans ?_)
      linarith only [hHlo, hy0]
  · have er := roundAtM_err m (val h + val a)
    rw [← v1, u_eq] at er
    have h3 := abs_add_le (val h) (val a)
    have h4 := abs_sub_le (val (ExecFloat.Binary.add h a m)) (val h + val a) (val h)
    rw [add_sub_cancel_left] at h4
    linarith only [er, h3, h4, ba, hHhi, hη, hy0]

/-- **The rounding test in any mode, without FMA**: NaN, or `v` rounded in the mode `m`. -/
theorem zivDDN_spec (m : Mode) (H : NearDD E h l v e B) :
    zivDDN m E h l = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m v (zivDDN m E h l) := by
  unfold zivDDN
  split_ifs with hc
  · obtain ⟨f, w, -⟩ := H.passed hc
    exact .inr (isRound_mid f w H.h1 H.h2)
  · exact .inl rfl

set_option maxRecDepth 8000 in
/-- **The two ends in any mode**: where the test passes, those of the interval version. -/
theorem endsDD_ok (H : NearDD E h l v e B) (hc : endsOKDD m (ExecFloat.Binary.mul h E m) h l) :
    EndsOK (lbDD m (ExecFloat.Binary.mul h E m) h l) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (errDD m (lbDD m (ExecFloat.Binary.mul h E m) h l) h l))) v := by
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hy0, he0, he2, hBy, hη, hHlo, hHhi⟩ := H.bounds
  obtain ⟨fw, ew, -⟩ := H.width m
  obtain ⟨fy, vy, gy, by1⟩ := H.passed hc1
  set w := ExecFloat.Binary.mul h E m
  set y := lbDD m w h l
  have big := big900
  have h2 := H.h2
  have big2 : |v| * 4 ≤ 2 ^ (1023 : ℤ) := by
    generalize (2 : ℝ) ^ (900 : ℤ) = T at h2 big
    linarith only [h2, big, hy0]
  obtain ⟨fs, vs⟩ := subM_exact m H.fh fy (by
    rw [abs_sub_comm]; linarith only [by1, big2, hy0]) gy
  have hV : |val h - val y + val l| ≤ 1 / 500 * |v| := by
    have := abs_add_le (val h - val y) (val l)
    rw [abs_sub_comm (val h)] at this
    linarith only [this, by1, H.hl, hy0]
  obtain ⟨fd, vd⟩ := addM_spec m fs H.fl (by rw [vs]; linarith only [hV, big2, hy0])
  rw [vs] at vd
  change Fin64 (errDD m y h l) at fd
  change val (errDD m y h l) = _ at vd
  set d := errDD m y h l
  rw [word64_abs_toNat, word64_abs_toNat] at hc2
  have hwd : |val w| < |val d| := abs_lt_of_mag fw fd hc2
  set D := val h - val y + val l with hD
  -- `D` exceeds the error of `h + l`
  have hDv : B * |v| < |D| := by
    have ed := roundAtM_err m D
    rw [← vd, u_eq] at ed
    have a1 := abs_le_of_sub ed
    have a2 := abs_sub_abs_le_abs_sub (val h * e) (val w)
    rw [abs_sub_comm, abs_mul, abs_of_nonneg he0] at a2
    have a3 := mul_le_mul_of_nonneg_left hHlo he0
    have a4 := mul_le_mul_of_nonneg_right H.hBe hy0.le
    have a5 := mul_nonneg he0 hy0.le
    by_contra hn
    rw [not_lt] at hn
    linarith only [hwd, a1, a2, a3, a4, a5, ew, hη, hn, hBy, hy0]
  have hd0 : val d ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hwd; exact absurd hwd (not_lt.2 (abs_nonneg _))
  have hvD : |v - val y - D| < |D| := by
    refine lt_of_le_of_lt ?_ hDv
    rw [show v - val y - D = -(val h + val l - v) by rw [hD]; ring, abs_neg]; exact H.hv
  have hpos : 0 < val d → 0 < v - val y := fun hp => by
    have hDp : 0 < D := by
      by_contra hn
      have := Model.roundAt_mono fmt (not_lt.1 hn) m
      rw [roundAtM_of_onGrid m onGrid_zero, ← vd] at this
      linarith only [this, hp]
    rw [abs_of_pos hDp] at hvD
    linarith only [(abs_lt.1 hvD).1]
  have hneg : val d < 0 → v - val y < 0 := fun hp => by
    have hDn : D < 0 := by
      by_contra hn
      have := Model.roundAt_mono fmt (not_lt.1 hn) m
      rw [roundAtM_of_onGrid m onGrid_zero, ← vd] at this
      linarith only [this, hp]
    rw [abs_of_neg hDn] at hvD
    linarith only [(abs_lt.1 hvD).2]
  have hne : v ≠ val y := fun h0 => by
    rcases lt_or_gt_of_ne hd0 with h | h
    · have := hneg h; linarith only [this, h0]
    · have := hpos h; linarith only [this, h0]
  refine ⟨fy, fun h0 => ?_, fun z fz => ⟨fun hz => ?_, fun hz => ?_⟩, signW_of_val fd hd0 hpos hneg,
    fun z fz hz => hne ?_⟩
  · rw [h0, zero_sub, abs_neg] at by1; linarith only [by1, hHlo, hy0]
  · by_contra hn
    have := Model.roundAt_mono fmt (not_le.1 hn).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vy] at this
    linarith only [this, hz]
  · by_contra hn
    have := Model.roundAt_mono fmt (not_le.1 hn).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vy] at this
    linarith only [this, hz]
  · rw [vy, ← hz, roundAtM_of_onGrid m (onGrid_val fz)]

/-- **The interval version from `h + l` in any mode**, for a slow path that encloses strictly. -/
theorem endsDD_enclX (m : Mode) (H : NearDD E h l v e B) {slow : Binary64 × Binary64}
    (hs : EnclX slow.1 slow.2 v) : EnclX (endsDD m E h l slow).1 (endsDD m E h l slow).2 v := by
  unfold endsDD
  dsimp only
  split_ifs with hc
  · exact enclX_ends (endsDD_ok H hc)
  · exact hs

/-- **Faithful from `h + l`**, in the directed modes. -/
theorem NearDD.faithful (H : NearDD E h l v e B) (hB : B ≤ 1 / 2 ^ 55)
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - v| ≤ ulp v := by
  obtain ⟨hy0, -, -, -, -, hHlo, hHhi⟩ := H.bounds
  have h1 := H.h1
  have h2 := H.h2
  have t1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 * 2 ^ (-900 : ℤ) := by norm_num
  have t2 : 2 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1000 : ℤ) := by norm_num
  have t3 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v| := by
    generalize (2 : ℝ) ^ (-1000 : ℤ) = a at t1 ⊢
    generalize (2 : ℝ) ^ (-900 : ℤ) = b at t1 h1
    linarith only [h1, t1, hy0]
  refine fixDD_faithful hm H.fh H.fl ?_ ?_ ?_ t3 (H.hv.trans (mul_le_mul_of_nonneg_right
    (hB.trans (by norm_num)) hy0.le))
  · generalize (2 : ℝ) ^ (-1000 : ℤ) = a at t1 ⊢
    generalize (2 : ℝ) ^ (-900 : ℤ) = b at t1 h1
    linarith only [hHlo, h1, t1, hy0]
  · generalize (2 : ℝ) ^ (1000 : ℤ) = a at t2 ⊢
    generalize (2 : ℝ) ^ (900 : ℤ) = b at t2 h2
    linarith only [hHhi, h2, t2, hy0]
  · linarith only [H.hl, hHlo, hy0]

/-! ## The programs, in the context `[l, h, …]` -/

variable {Γ : List Ty}

/-- `zivDDN`, `wE` the word of `E`. -/
def zivDDNIR (wE : Nat) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: lb and ub are h + l moved down and up by more than its error. If they \
      differ, return NaN (undecided).") <|
    .let_ "w" (.mul64 (v# 1) (.f64 wE))
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
      (.ofBits64 (.word 0x7ff8000000000000#64)))))

theorem zivDDNIR_evalM (m : Mode) (pool : Nat → Binary32) (wE : Nat) (h l : Binary64) (ρ : Env Γ) :
    (zivDDNIR wE).evalM m pool (.cons l (.cons h ρ)) =
      zivDDN m (ExecFloat.Binary.ofNatBits wE) h l := by
  simp only [zivDDNIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold zivDDN
  by_cases hc : zivEq m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m) h l
  · rw [ite_eq_left hc]; exact ite_eq_left hc
  · rw [ite_eq_right hc]; exact ite_eq_right hc

/-- `endsDD`, `wE` the word of `E`; `slow` in the context `[d, ub, lb, w, l, h, …]`. -/
def endsDDIR (wE : Nat) (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ)
    (.tup [.f64, .f64])) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Rounding test: lb and ub are h + l moved down and up by w, more than its error. If they \
      are equal, no double lies strictly between lb and the result, whatever the rounding mode.") <|
    .let_ "w" (.mul64 (v# 1) (.f64 wE))
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.note (.rem "If d, what lb lacks of h + l, exceeds w too, its sign tells on which side of lb the \
      result lies. Else the accurate path decides.") <|
    .let_ "d" (.add64 (.sub64 (v# 4) (v# 1)) (v# 3))
    (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
        (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
          (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64)))
      (.let_ "c" (v# 2) (.let_ "e" (.bits64 (v# 1)) endsSIR)) slow))))

private theorem endsSIR_free : (endsSIR (Γ := Γ)).noRnd = true := rfl

theorem endsDDIR_evalM (m : Mode) (wE : Nat) (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ)
      (.tup [.f64, .f64])) (h l : Binary64) (ρ : Env Γ) (s : Binary64 × Binary64)
    (hs : ∀ d ub lb w : Binary64, slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons d (.cons ub (.cons lb (.cons w (.cons l (.cons h ρ)))))) = (s.1, s.2, ())) :
    (endsDDIR wE slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h ρ)) =
      ((endsDD m (ExecFloat.Binary.ofNatBits wE) h l s).1,
        (endsDD m (ExecFloat.Binary.ofNatBits wE) h l s).2, ()) := by
  simp only [endsDDIR, Exp.evalM, Env.get, hs, decide_eq_true_eq, Exp.evalM_of_noRnd m _ _ endsSIR_free,
    endsSIR_eval]
  unfold endsDD endsOKDD zivEq lbDD ubDD errDD
  dsimp only
  by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add h (ExecFloat.Binary.sub l
      (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m) m) m)) = BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add h (ExecFloat.Binary.add l
          (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m) m) m))
  · simp only [h1, true_and, ite_true]
    split_ifs <;> rfl
  · simp only [h1, false_and, ite_false, show (0#64).toNat = 0 from rfl, Nat.not_lt_zero]

end Mathri.F64
