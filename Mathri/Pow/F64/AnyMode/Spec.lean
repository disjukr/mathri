/-
The binary64 `pow` in any rounding mode: within an ulp of `x^y`, or `x^y` rounded in the mode,
or NaN,
where its guard `powDom` holds (`powFix_near`, `powCr_near`), with FMA (`f`) and without.
-/
module

public import Mathri.Pow.F64.AnyMode.Exp
public import Mathri.Pow.F64.CR.FastPow
public import Mathri.Pow.F64.CR.FastFns
public import Mathri.Pow.Spec
public import Mathri.F64.ModeOut
public import Mathri.F64.ModeEnds
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.CR.FastLog
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Pow.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (InL)

set_option exponentiation.threshold 2000

variable (f : Bool)

/-- The table of the logarithm. -/
abbrev T0 : List (BitVec 64) := Mathri.Pow.F64.CR.DdData.T

/-- The reduction of `ddIn` in the mode `m` stands for `log2 x` as in round-to-nearest. -/
theorem inL_m (md : Mode) {x : Binary64} (fx : Fin64 x) (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x)
    (hX : Real.logb 2 (val x) ≠ 0) :
    InL (Real.logb 2 (val x)) (rM md f T0 x) (s0M md T0 x) (llM T0 x) := by
  have hT : Mathri.Pow.F64.Dd.ddTabOK T0 = true := Mathri.Pow.F64.CR.DdData.ok
  have H := Mathri.Pow.F64.Fs.inL_of_in hX (Mathri.Pow.F64.Dd.ddIn_specR false hT fx hlo)
  obtain ⟨fr, vr, fs, vs, vl⟩ := red_m md f hT fx hlo
  have er : val (rM md f T0 x) = val (Mathri.Pow.F64.Dd.rOf false T0 x) :=
    vr.trans (Mathri.Pow.F64.Dd.rOf_val false hT fx hlo).2.symm
  refine ⟨fr, fs, vl ▸ H.ft, er ▸ H.hr, er ▸ H.gr, er ▸ H.r0, ?_⟩
  rw [er, vs, vl]
  exact H.cs

/-- What the guard of `pow` gives, and the reduction in the mode `m`. -/
theorem pow_red (md : Mode) {x y : Binary64} (h : powDom x y = true) :
    InL (Real.logb 2 (val x)) (rM md f T0 x) (s0M md T0 x) (llM T0 x) ∧ Fin64 x ∧ 0 < val x ∧
        Fin64 y ∧
      val y ≠ 0 ∧ 1 / 2 ^ 70 ≤ |val y| ∧ |val y| ≤ 2 ^ 64 := by
  have hg : Mathri.Pow.F64.Fs.powG'.evalP Mathri.Pow.F64.Fs.P0 (.cons y (.cons x .nil)) = true := h
  have hT : Mathri.Pow.F64.Dd.ddTabOK T0 = true := Mathri.Pow.F64.CR.DdData.ok
  obtain ⟨fx, hlo, hX⟩ := Mathri.Pow.F64.Fs.powG'_norm hg
  obtain ⟨-, x0, -, fy, y0⟩ := Mathri.Pow.F64.Fs.powG'_dom hg
  obtain ⟨-, -, -, y1, y2, -⟩ := Mathri.Pow.F64.Fs.powRed_ok hT false x y hg
  exact ⟨inL_m f md fx hlo hX, fx, x0, fy, y0, y1, y2⟩

theorem rpow_eq {x y : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (y * Real.logb 2 x) = powR x y := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]; rfl

/-- The kernel of `pow`. -/
theorem pow_ker (md : Mode) {x y : Binary64} (h : powDom x y = true)
    (hr : kRange (kTh md y (rM md f T0 x) (s0M md T0 x)) (kTl md f y (rM md f T0 x) (s0M md T0 x) (llM T0
        x))) :
    ∃ X : ℝ, (2 : ℝ) ^ X = powR (val x) (val y) ∧
      KerOK f X (kH E256 md f y (rM md f T0 x) (s0M md T0 x) (llM T0 x))
        (kL E256 md f y (rM md f T0 x) (s0M md T0 x) (llM T0 x))
        (kTl md f y (rM md f T0 x) (s0M md T0 x) (llM T0 x)) := by
  obtain ⟨H, -, x0, fy, -, y1, y2⟩ := pow_red f md h
  refine ⟨_, rpow_eq x0, ker_spec md f H.toM fy y1 y2 ?_ hr⟩
  rw [sub_self, abs_zero]; positivity

/-- The magnitudes that both endings need. -/
theorem sizes {f : Bool} {X : ℝ} {h l tl : Binary64} (K : KerOK f X h l tl) :
    (2 : ℝ) ^ (-900 : ℤ) ≤ (2 : ℝ) ^ X ∧ (2 : ℝ) ^ X ≤ 2 ^ (900 : ℤ) ∧
      (99 / 100) * (2 : ℝ) ^ X ≤ |val h| ∧ |val h| ≤ (101 / 100) * (2 : ℝ) ^ X := by
  have X1 := abs_le.1 K.X_le
  have V0 := Mathri.Real.two_rpow_pos X
  have lo : (2 : ℝ) ^ (-900 : ℤ) ≤ (2 : ℝ) ^ X := by
    rw [← Mathri.Real.two_rpow_int]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith only [X1.1])
  have hi : (2 : ℝ) ^ X ≤ (2 : ℝ) ^ (900 : ℤ) := by
    rw [← Mathri.Real.two_rpow_int]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith only [X1.2])
  have e := K.err
  have κ : ((if f then 151 / 10 else 22) / 2 ^ 53 * |val tl| +
      (if f then 92 / 100 else 19 / 10) / 2 ^ 60 : ℝ) ≤ 1 / 2 ^ 54 := by
    have := K.tl_le
    split <;> linarith only [this]
  have m := mul_le_mul_of_nonneg_right κ V0.le
  have a := abs_le.1 (e.trans m)
  have b := abs_le.1 K.l_le
  have p : |val h| = val h := abs_of_nonneg (by linarith only [a.1, b.2, V0])
  rw [p]
  exact ⟨lo, hi, by linarith only [a.1, b.2, V0], by linarith only [a.2, b.1, V0]⟩

/-- What the endings ask of the kernel's `h + l` for a value `V` of either sign. -/
structure SgOK (f : Bool) (V : ℝ) (h l tl : Binary64) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  ft : Fin64 tl
  tl_le : |val tl| ≤ 1 / 64
  lo : (2 : ℝ) ^ (-900 : ℤ) ≤ |V|
  hi : |V| ≤ 2 ^ (900 : ℤ)
  h1 : (99 / 100) * |V| ≤ |val h|
  h2 : |val h| ≤ (101 / 100) * |V|
  err : |val h + val l - V| ≤
    ((if f then 151 / 10 else 22) / 2 ^ 53 * |val tl| + (if f then 92 / 100 else 19 / 10) / 2 ^ 60) * |V|
  l_le : |val l| ≤ |V| / 2 ^ 49

theorem KerOK.toSg {f : Bool} {X V : ℝ} {h l tl : Binary64} (K : KerOK f X h l tl) (eX : (2 : ℝ) ^ X = V) :
    SgOK f V h l tl := by
  obtain ⟨lo, hi, h1, h2⟩ := sizes K
  have aV : |V| = (2 : ℝ) ^ X := by rw [← eX, abs_of_pos (Mathri.Real.two_rpow_pos X)]
  refine ⟨K.fh, K.fl, K.ft, K.tl_le, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [aV]
  exacts [lo, hi, h1, h2, eX ▸ K.err, K.l_le]

/-- **Faithful**, in the directed modes, from what the kernel gives. -/
theorem fix_of_sg {f : Bool} {md : Mode} (hm : md = .down ∨ md = .up ∨ md = .towardZero) {V : ℝ}
    {h l tl : Binary64} (K : SgOK f V h l tl) :
    let z := fixDD md h l
    Fin64 z ∧ |val z - V| ≤ ulp V := by
  intro z
  have lo := K.lo
  have hi := K.hi
  have h1 := K.h1
  have h2 := K.h2
  have V0 : 0 < |V| := lt_of_lt_of_le (zpow_pos (by norm_num) _) lo
  have g1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-900 : ℤ) / 2 := by
    rw [le_div_iff₀ (by norm_num), show (-900 : ℤ) = -1000 + 100 by norm_num,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (zpow_nonneg (by norm_num) _)
  have G1000 : (2 : ℝ) ^ (900 : ℤ) * 2 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (1000 : ℤ) = 900 + 100 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (zpow_nonneg (by norm_num) _)
  have g0 : (0 : ℝ) < 2 ^ (-900 : ℤ) := zpow_pos (by norm_num) _
  generalize (2 : ℝ) ^ (-900 : ℤ) = g at lo g1000 g0
  generalize (2 : ℝ) ^ (900 : ℤ) = G at hi G1000
  refine fixDD_faithful hm K.fh K.fl ?_ ?_ ?_ ?_ ?_
  · exact g1000.trans (by linarith only [lo, h1, V0, g0])
  · exact le_trans (by linarith only [hi, h2, V0]) G1000
  · linarith only [K.l_le, h1, V0]
  · exact g1000.trans (by linarith only [lo, g0])
  · refine K.err.trans (mul_le_mul_of_nonneg_right ?_ V0.le)
    have := K.tl_le
    split <;> linarith only [this]

/-- **Faithful**, for a positive `V`. -/
theorem fix_of_ker (f : Bool) {md : Mode} (hm : md = .down ∨ md = .up ∨ md = .towardZero) {X V : ℝ}
    {h l tl : Binary64} (K : KerOK f X h l tl) (eX : (2 : ℝ) ^ X = V) :
    let z := fixDD md h l
    Fin64 z ∧ |val z - V| ≤ ulp V :=
  fix_of_sg hm (K.toSg eX)

/-- What the rounding tests without FMA ask of the kernel's `h + l`, with the width `zivE`. -/
theorem nearDD_of_sg (md : Mode) {V : ℝ} {h l tl : Binary64} (K : SgOK false V h l tl) :
    Mathri.F64.NearDD (zivE md tl) h l V (val (zivE md tl))
      (22 / 2 ^ 53 * |val tl| + 19 / 10 / 2 ^ 60) := by
  have lo := K.lo
  have hi := K.hi
  have V0 : 0 < |V| := lt_of_lt_of_le (zpow_pos (by norm_num) _) lo
  have fa : Fin64 (ExecFloat.Binary.abs tl) := Mathri.F64.abs_fin K.ft
  have va : val (ExecFloat.Binary.abs tl) = |val tl| := Mathri.F64.val_abs K.ft
  have e2 : 2 * η ≤ 1 / 2 ^ 1000 := by
    rw [η]
    norm_num
  have s1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fA, vA⟩ : Fin64 (d64 0x3ce8000000000000) ∧ val (d64 0x3ce8000000000000) = 3 / 2 ^ 50 := by
    have := of_decodes (w := 0x3ce8000000000000) (q := 3 / 2 ^ 50) (by decide +kernel)
    exact ⟨this.1, by rw [d64, this.2]; norm_num⟩
  obtain ⟨fB, vB⟩ : Fin64 (d64 0x3c40000000000000) ∧ val (d64 0x3c40000000000000) = 1 / 2 ^ 59 := by
    have := of_decodes (w := 0x3c40000000000000) (q := 1 / 2 ^ 59) (by decide +kernel)
    exact ⟨this.1, by rw [d64, this.2]; norm_num⟩
  have t0 := abs_nonneg (val tl)
  have t1 := K.tl_le
  have one : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have b1 : |val (ExecFloat.Binary.abs tl) * val (d64 0x3ce8000000000000)| ≤ 2 ^ (1023 : ℤ) := by
    rw [va, vA, abs_of_nonneg (by positivity)]
    exact le_trans (by linarith only [t1, t0]) one
  obtain ⟨fm, em⟩ := mulM_err md fa fA b1
  rw [va, vA] at em
  rw [abs_of_nonneg (show (0 : ℝ) ≤ |val tl| * (3 / 2 ^ 50) by positivity), u] at em
  have em' := abs_le.1 em
  set m1 := ExecFloat.Binary.mul (ExecFloat.Binary.abs tl) (d64 0x3ce8000000000000) md with hm1
  have m10 : 0 ≤ val m1 + 1 / 2 ^ 59 := by linarith only [em'.1, t0, e2, s1000]
  have b2 : |val m1 + val (d64 0x3c40000000000000)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vB, abs_of_nonneg m10]
    exact le_trans (by linarith only [em'.2, t0, t1, e2, s1000]) one
  obtain ⟨fE, eE⟩ := addM_err md fm fB b2
  rw [vB, u, abs_of_nonneg m10] at eE
  have eE' := abs_le.1 eE
  have ez : zivE md tl = ExecFloat.Binary.add m1 (d64 0x3c40000000000000) md := rfl
  rw [← ez] at fE eE'
  have elo : (|val tl| * (3 / 2 ^ 50) + 1 / 2 ^ 59) * (1 - 1 / 2 ^ 50) ≤ val (zivE md tl) := by
    linarith only [eE'.1, em'.1, e2, s1000, t0]
  have ehi : val (zivE md tl) ≤ 1 / 2 ^ 54 := by
    linarith only [eE'.2, em'.2, e2, s1000, t0, t1]
  have er := K.err
  have lr := K.l_le
  simp only [Bool.false_eq_true, ite_false] at er
  refine ⟨K.fh, K.fl, fE, rfl, ehi, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [elo, t0]
  · exact er
  · refine lr.trans ?_; linarith only [V0]
  · exact lo
  · exact hi

/-- **Rounded in the mode, or NaN**, in every mode, from what the kernel gives. -/
theorem cr_of_sg {f : Bool} (md : Mode) {V : ℝ} {h l tl : Binary64} (K : SgOK f V h l tl) :
    let z := zivV md f h l tl
    z = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨ IsRound md V z := by
  intro z
  have lo := K.lo
  have hi := K.hi
  have h1 := K.h1
  have h2 := K.h2
  have V0 : 0 < |V| := lt_of_lt_of_le (zpow_pos (by norm_num) _) lo
  have fa : Fin64 (ExecFloat.Binary.abs tl) := Mathri.F64.abs_fin K.ft
  have va : val (ExecFloat.Binary.abs tl) = |val tl| := Mathri.F64.val_abs K.ft
  have e2 : 2 * η ≤ 1 / 2 ^ 1000 := by
    rw [η]
    norm_num
  have s1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  cases f with
  | false => exact zivDDN_spec md (nearDD_of_sg md K)
  | true =>
  have er := K.err
  simp only [ite_true] at er
  change zivDD md (ExecFloat.Binary.fma (ExecFloat.Binary.abs tl) (d64 wZa) (d64 wZb) md) h l = _ ∨
    IsRound md V (zivDD md (ExecFloat.Binary.fma (ExecFloat.Binary.abs tl) (d64 wZa) (d64 wZb) md) h l)
  obtain ⟨fZa, vZa⟩ : Fin64 (d64 wZa) ∧ val (d64 wZa) = 1 / 2 ^ 49 := by
    have := of_decodes (w := wZa) (q := 1 / 2 ^ 49) (by decide +kernel)
    exact ⟨this.1, by rw [d64, this.2]; norm_num⟩
  obtain ⟨fZb, vZb⟩ : Fin64 (d64 wZb) ∧ val (d64 wZb) = 1 / 2 ^ 60 := by
    have := of_decodes (w := wZb) (q := 1 / 2 ^ 60) (by decide +kernel)
    exact ⟨this.1, by rw [d64, this.2]; norm_num⟩
  have t0 := abs_nonneg (val tl)
  have t1 := K.tl_le
  have big : |val (ExecFloat.Binary.abs tl) * val (d64 wZa) + val (d64 wZb)| ≤ 2 ^ (1023 : ℤ) := by
    rw [va, vZa, vZb, abs_of_nonneg (by positivity)]
    refine le_trans (show |val tl| * (1 / 2 ^ 49) + 1 / 2 ^ 60 ≤ 1 by linarith only [t1, t0]) ?_
    exact one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨fE, vE⟩ := fmaM_val md fa fZa fZb big
  rw [va, vZa, vZb] at vE
  have eE := roundAtM_err md (|val tl| * (1 / 2 ^ 49) + 1 / 2 ^ 60)
  rw [abs_of_nonneg (show (0 : ℝ) ≤ |val tl| * (1 / 2 ^ 49) + 1 / 2 ^ 60 by positivity), ← vE] at eE
  have e3 := abs_le.1 eE
  rw [u] at e3
  set e := val (ExecFloat.Binary.fma (ExecFloat.Binary.abs tl) (d64 wZa) (d64 wZb) md) with he
  have elo : (|val tl| * (1 / 2 ^ 49) + 1 / 2 ^ 60) * (1 - 1 / 2 ^ 50) ≤ e := by
    have := e3.1
    linarith only [this, e2, s1000, t0]
  have ehi : e ≤ 1 / 2 ^ 54 := by
    have := e3.2
    linarith only [this, e2, s1000, t0, t1]
  refine zivDD_spec md K.fh K.fl fE he.symm ehi (B := 151 / 10 / 2 ^ 53 * |val tl| +
      92 / 100 / 2 ^ 60)
    (by positivity) ?_ ?_ ?_ ?_ ?_
  · linarith only [elo, t0]
  · exact er
  · refine K.l_le.trans ?_; linarith only [V0]
  · exact lo
  · exact hi

/-- The same for a positive `V`. -/
theorem cr_of_ker (f : Bool) (md : Mode) {X V : ℝ} {h l tl : Binary64} (K : KerOK f X h l tl)
    (eX : (2 : ℝ) ^ X = V) :
    let z := zivV md f h l tl
    z = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨ IsRound md V z :=
  cr_of_sg md (K.toSg eX)

/-! ## `pow` and `powr` -/

/-- **Faithful**, in the directed modes. -/
theorem powFix_near {md : Mode} (hm : md = .down ∨ md = .up ∨ md = .towardZero) {x y : Binary64}
    (h : powDom x y = true)
    (hr : kRange (kTh md y (rM md f T0 x) (s0M md T0 x)) (kTl md f y (rM md f T0 x) (s0M md T0 x) (llM T0
        x))) :
    let z := fixDD md (kH E256 md f y (rM md f T0 x) (s0M md T0 x) (llM T0 x))
      (kL E256 md f y (rM md f T0 x) (s0M md T0 x) (llM T0 x))
    Fin64 z ∧ |val z - powR (val x) (val y)| ≤ ulp (powR (val x) (val y)) := by
  obtain ⟨X, eX, K⟩ := pow_ker f md h hr
  exact fix_of_ker f hm K eX

/-- **Rounded in the mode, or NaN**, in every mode. -/
theorem powCr_near (md : Mode) {x y : Binary64} (h : powDom x y = true)
    (hr : kRange (kTh md y (rM md f T0 x) (s0M md T0 x)) (kTl md f y (rM md f T0 x) (s0M md T0 x) (llM T0
        x))) :
    let z := zivV md f (kH E256 md f y (rM md f T0 x) (s0M md T0 x) (llM T0 x))
      (kL E256 md f y (rM md f T0 x) (s0M md T0 x) (llM T0 x))
      (kTl md f y (rM md f T0 x) (s0M md T0 x) (llM T0 x))
    z = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨ IsRound md (powR (val x) (val y))
        z := by
  obtain ⟨X, eX, K⟩ := pow_ker f md h hr
  exact cr_of_ker f md K eX

/-! ## `pown` -/

/-- A nonzero integer up to `2^53` converts exactly in every mode. -/
theorem cvt_exact (md : Mode) {n : BitVec 64} (h : |val (Mathri.F64.cvt64F n)| ≤ 2 ^ 53)
    (e : val (Mathri.F64.cvt64F n) = n.toInt) :
    Fin64 (cvt64M md n) ∧ val (cvt64M md n) = n.toInt := by
  have hn : |n.toInt| ≤ 2 ^ 53 := by
    rw [e, ← Int.cast_abs] at h; exact_mod_cast h
  have g : OnGrid (n.toInt : ℝ) := by
    rcases lt_or_eq_of_le hn with h | h
    · exact onGrid_int _ h
    · rcases (abs_eq (by positivity)).1 h with h | h
      · exact ⟨1, 53, by rw [h]; norm_num, by norm_num, by norm_num⟩
      · exact ⟨-1, 53, by rw [h]; norm_num, by norm_num, by norm_num⟩
  obtain ⟨f, v⟩ := cvt64M_spec md n
  exact ⟨f, v.trans (roundAtM_of_onGrid md g)⟩

/-- The kernel of `pown`. -/
theorem pown_ker (md : Mode) {x : Binary64} {n : BitVec 64} (h : pownDom x n = true)
    (hr : kRange (kTh md (cvt64M md n) (rM md f T0 x) (s0M md T0 x))
      (kTl md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x))) :
    ∃ X : ℝ, (2 : ℝ) ^ X = val x ^ n.toInt ∧
      KerOK f X (kH E256 md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x))
        (kL E256 md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x))
        (kTl md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x)) := by
  have hg : Mathri.Pow.F64.Fs.pownG'.evalP Mathri.Pow.F64.Fs.P0 (.cons n (.cons x .nil)) = true := h
  have hT : Mathri.Pow.F64.Dd.ddTabOK T0 = true := Mathri.Pow.F64.CR.DdData.ok
  obtain ⟨fx, hlo⟩ := Mathri.Pow.F64.Fs.pownG'_norm hg
  obtain ⟨-, x0, -⟩ := Mathri.Pow.F64.Fs.pownG'_dom hg
  obtain ⟨-, hX, -, n1, n2, vn⟩ := Mathri.Pow.F64.Fs.pownG'_red hT hg
  obtain ⟨fy, vy⟩ := cvt_exact md n2 vn
  have e : val (cvt64M md n) = val (Mathri.F64.cvt64F n) := vy.trans vn.symm
  have y1 : 1 / 2 ^ 70 ≤ |val (cvt64M md n)| := by
    rw [e]; exact le_trans (by norm_num) n1
  have y2 : |val (cvt64M md n)| ≤ 2 ^ 64 := by rw [e]; exact n2.trans (by norm_num)
  have eX : (2 : ℝ) ^ (val (cvt64M md n) * Real.logb 2 (val x)) = val x ^ n.toInt := by
    rw [vy, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) x0,
      Real.rpow_intCast]
  refine ⟨_, eX, ker_spec md f (inL_m f md fx hlo hX).toM fy y1 y2 ?_ hr⟩
  rw [sub_self, abs_zero]; positivity

/-- **Faithful**, in the directed modes. -/
theorem pownFix_near {md : Mode} (hm : md = .down ∨ md = .up ∨ md = .towardZero) {x : Binary64}
    {n : BitVec 64} (h : pownDom x n = true)
    (hr : kRange (kTh md (cvt64M md n) (rM md f T0 x) (s0M md T0 x))
      (kTl md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x))) :
    let z := fixDD md (kH E256 md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x))
      (kL E256 md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x))
    Fin64 z ∧ |val z - val x ^ n.toInt| ≤ ulp (val x ^ n.toInt) := by
  obtain ⟨X, eX, K⟩ := pown_ker f md h hr
  exact fix_of_ker f hm K eX

/-- **Rounded in the mode, or NaN**, in every mode. -/
theorem pownCr_near (md : Mode) {x : Binary64} {n : BitVec 64} (h : pownDom x n = true)
    (hr : kRange (kTh md (cvt64M md n) (rM md f T0 x) (s0M md T0 x))
      (kTl md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x))) :
    let z := zivV md f (kH E256 md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x))
      (kL E256 md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x))
      (kTl md f (cvt64M md n) (rM md f T0 x) (s0M md T0 x) (llM T0 x))
    z = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨ IsRound md (val x ^ n.toInt) z :=
        by
  obtain ⟨X, eX, K⟩ := pown_ker f md h hr
  exact cr_of_ker f md K eX

end Mathri.Pow.F64.AnyMode
