/-
The logarithm of the binary64 powers in any rounding mode: the reduction of `Mathri.Pow.F64.Dd.ddIn`
is
exact in every mode (`red_m`), and `sh + lo` is within `7·2^-53·r² + 2^-79·|sh|` of `L`
(`log_spec`), for any `L` that `s0 + ll + log2(1 + r)` stands for (`Mathri.Pow.F64.Fs.InL`). The
straight-line part is that of the fast path of `pow_cr` (`Mathri.Pow.F64.Fs.LogOps.fsOps`), with the
bounds of every mode (`Mathri.IR.SL.absRunM`).
-/
module

public import Mathri.Pow.F64.AnyMode.Fn
import Mathri.Pow.F64.AnyMode.NoFma.Red
public import Mathri.Pow.F64.CR.FastLog
public import Mathri.IR.SL.Mode
import Mathri.Pow.F64.CR.FastPoly
import Mathri.Pow.F64.CR.FastOps
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (InL fQ fQ_near fQ_spec C1_spec)
open Mathri.Pow.F64.Fs Mathri.Pow.F64.Fs.LogOps
open Mathri.Exp2 (tabW)
open Mathri.Pow.F64.Dd (tabAt_ofNat ddTab_spec ddIn ddTabOK ddIn_row ddIn_z kOf zOf rowOf wK wM1
    tabAt)

set_option exponentiation.threshold 2000

/-! ## The reduction -/

/-- **The reduction is exact in every mode.** -/
theorem red_m (m : Mode) (f : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {x : Binary64} (hx : Fin64
    x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (rM m f T x) ∧ val (rM m f T x) = val (ddIn T x).1 ∧ Fin64 (s0M m T x) ∧
      val (s0M m T x) = val (ddIn T x).2.1 ∧ llM T x = (ddIn T x).2.2 := by
  obtain ⟨fz, fR, z1, z2, hw, hg, N, vR, hN⟩ := ddIn_z hT hx h
  obtain ⟨q, -, hq, -, hqn, -, -, -, -, -, -, -, -, fr, -, -, -, fs, -, -, -, fk, -⟩ :=
      ddIn_row hT hx h
  have fM : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  -- `r`
  have er : val (zOf x) * val (rowOf T x) + val (d64 wM1) = val (zOf x) * val (rowOf T x) - 1 := by
    rw [fM.2]; ring
  have big : |val (zOf x) * val (rowOf T x) - 1| ≤ 2 ^ (1023 : ℤ) := hw.trans (by norm_num)
  obtain ⟨frm, vrm⟩ : Fin64 (rM m f T x) ∧ val (rM m f T x) = val (zOf x) * val (rowOf T x) - 1 := by
    change Fin64 (spM m f (zOf x) (rowOf T x) (d64 wM1)) ∧ val (spM m f (zOf x) (rowOf T x) (d64 wM1)) = _
    cases f
    · obtain ⟨g1, v1⟩ := spM_val m fz fR fM.1 (le_trans (by norm_num) z1) (z2.trans (by norm_num)) vR hN fM.2
        (by rw [er]; exact hg)
      exact ⟨g1, v1.trans er⟩
    · obtain ⟨g1, v1⟩ := fmaM_val m fz fR fM.1 (by rw [er]; exact big)
      rw [er, roundAtM_of_onGrid m hg] at v1
      exact ⟨g1, v1⟩
  have vrn : val (ddIn T x).1 = val (zOf x) * val (rowOf T x) - 1 := by
    have e : (ddIn T x).1 = ExecFloat.Binary.fma (zOf x) (rowOf T x) (d64 wM1) := rfl
    have f := fr
    rw [e] at f ⊢
    exact (fma_exact f (by rw [er]; exact hg)).trans er
  -- `s0`
  have hu : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + Mathri.Log2.wAdd) >>> 52).toNat ≤
      2048 :=
    le_of_eq_of_le hqn hq
  set n := ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + Mathri.Log2.wAdd) >>> 52).toNat with
      hn
  have hkw : (0x4338000000000000#64 +
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + Mathri.Log2.wAdd) >>> 52)).toNat =
      (if false = true then 2 ^ 63 else 0) + 1075 * 2 ^ 52 + (2 ^ 51 + n) := by
    rw [BitVec.toNat_add, ← hn, show (0x4338000000000000#64).toNat = 4843621399236968448 from rfl,
      ite_eq_right (by simp)]
    omega
  obtain ⟨fc, vc⟩ := val_ofNatBits_normal false 1075 (2 ^ 51 + n) (by norm_num) (by norm_num)
    (by omega)
  rw [← hkw] at fc vc
  obtain ⟨fa, va⟩ := of_decodes (w := wK) (q := 6755399441056768) (by decide +kernel)
  have ek : val (ExecFloat.Binary.ofNatBits (0x4338000000000000#64 +
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + Mathri.Log2.wAdd) >>> 52)).toNat :
          Binary64) -
      val (d64 wK) = (((n : ℤ) - 1024 : ℤ) : ℝ) := by
    change _ - val (ExecFloat.Binary.ofNatBits wK) = _
    rw [vc, va, show ((1075 : ℕ) : ℤ) - 1075 = 0 by norm_num]
    simp only [Bool.false_eq_true, ite_false, zpow_zero]
    push_cast; ring
  have hk : |((((n : ℤ) - 1024 : ℤ)) : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |(n : ℤ) - 1024| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have gk : OnGrid ((((n : ℤ) - 1024 : ℤ)) : ℝ) :=
    onGrid_int _ (by rw [abs_lt]; constructor <;> omega)
  obtain ⟨fk', vk'⟩ := subM_exact m fc fa (by rw [ek]; exact hk.trans (by norm_num)) (by
      rw [ek]; exact gk)
  rw [ek] at vk'
  have vkk : val (kOf x) = (((n : ℤ) - 1024 : ℤ) : ℝ) := by
    have e : kOf x = ExecFloat.Binary.ofNatBits (0x4338000000000000#64 +
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + Mathri.Log2.wAdd) >>> 52)).toNat - d64 wK
            := rfl
    have f := fk
    rw [e] at f ⊢
    exact (sub_exact f (by rw [ek]; exact gk)).trans ek
  -- the table entry
  set i := (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + Mathri.Log2.wAdd) >>> 44) &&& 255#64)
    with hi
  have hi256 : i.toNat < 256 := by
    rw [hi, BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by norm_num)
  have hidx : (i <<< 2) + 1#64 = BitVec.ofNat 64 (4 * i.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat]
    omega
  obtain ⟨hlen, hrow⟩ := ddTab_spec hT
  have H := hrow i.toNat hi256
  have eL : tabAt T ((i <<< 2) + 1#64) = tabW T (4 * i.toNat + 1) := by
    rw [hidx, tabAt_ofNat hlen (by omega) (by norm_num)]
  set Lh := tabW T (4 * i.toNat + 1) with hLh
  have small : |val Lh| ≤ 1 ∧ ∃ n : ℤ, val Lh = n / 2 ^ 42 := by
    rcases H.row with h | h
    · exact ⟨by rw [h.2.1]; simp, 0, by rw [h.2.1]; simp⟩
    · exact ⟨h.2.2.1.trans (by norm_num), h.1⟩
  have big : |(((n : ℤ) - 1024 : ℤ) : ℝ) + val Lh| ≤ 1025 :=
    (abs_add_le _ _).trans ((add_le_add hk small.1).trans (by norm_num))
  have g : OnGrid ((((n : ℤ) - 1024 : ℤ) : ℝ) + val Lh) := by
    obtain ⟨a, ha⟩ := small.2
    have e : ((((n : ℤ) - 1024 : ℤ)) : ℝ) + val Lh = ((((n : ℤ) - 1024) * 2 ^ 42 +
        a : ℤ) : ℝ) / 2 ^ 42 := by
      rw [ha]; push_cast; ring
    refine e ▸ ⟨((n : ℤ) - 1024) * 2 ^ 42 + a, -42, by
      rw [zpow_neg, ← div_eq_mul_inv]; norm_num, ?_, by norm_num⟩
    have : |(((((n : ℤ) - 1024) * 2 ^ 42 + a : ℤ)) : ℝ)| ≤ 1025 * 2 ^ 42 := by
      have := big
      rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 42 by positivity), div_le_iff₀ (by
          positivity)] at this
      exact this
    have : |((n : ℤ) - 1024) * 2 ^ 42 + a| ≤ 1025 * 2 ^ 42 := by exact_mod_cast this
    exact lt_of_le_of_lt this (by norm_num)
  have s0rn : (ddIn T x).2.1 = kOf x + Lh := by rw [← eL]; rfl
  have vrn2 : val (ddIn T x).2.1 = (((n : ℤ) - 1024 : ℤ) : ℝ) + val Lh := by
    rw [s0rn] at fs ⊢
    exact (add_exact fs (by rw [vkk]; exact g)).trans (by rw [vkk])
  have es : s0M m T x = ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits
      (0x4338000000000000#64 +
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + Mathri.Log2.wAdd) >>> 52)).toNat)
      (d64 wK) m) Lh m := by rw [← eL]; rfl
  obtain ⟨f, v⟩ := addM_exact m fk' H.fh (by rw [vk']; exact big.trans (by norm_num)) (by
      rw [vk']; exact g)
  rw [← es] at f v
  exact ⟨frm, vrm.trans vrn.symm, f, by rw [v, vk', vrn2], rfl⟩

/-! ## The straight-line part -/

/-- The bounds of the value `i` after `os` in every mode: a power `p` of `ρ`, and `m`, `l`,
`e` in units
of `2^-256`. -/
private def chkM (c : SL.Cfg) (os : List SL.Op) (as : List SL.AV) (i p m l e : Nat) : Bool :=
  match SL.absRunM c os as with
  | none => false
  | some rs => match rs[i]? with
    | none => false
    | some a => a.p == p && decide (a.m ≤ m) && decide (l ≤ a.l) && decide (a.e ≤ e)

private theorem chkM_spec (md : Mode) {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {os : List SL.Op}
    {as : List SL.AV} {xs : List Binary64} {Xs : List ℝ} (h : SL.Goods ρ as xs Xs) {i p m l e : Nat}
    (hc : chkM c os as i p m l e = true) :
    Fin64 ((SL.runM md os xs).getD i (SL.word 0)) ∧
      |(SL.irunM md os xs Xs).getD i 0| ≤ m / 2 ^ 256 * ρ ^ p ∧
      l / 2 ^ 256 * ρ ^ p ≤ |(SL.irunM md os xs Xs).getD i 0| ∧
      |val ((SL.runM md os xs).getD i (SL.word 0)) - (SL.irunM md os xs Xs).getD i 0| ≤
        e / 2 ^ 256 * ρ ^ p := by
  unfold chkM at hc
  split at hc
  · exact absurd hc (by simp)
  · rename_i rs hr
    split at hc
    · exact absurd hc (by simp)
    · rename_i a ha
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hp, hm⟩, hl⟩, he⟩ := hc
      obtain ⟨f, H⟩ := SL.goods_nth (SL.absRunM_good md ok os h hr) ha
      subst hp
      have hS := SL.S_pos
      have hr := pow_nonneg ok.nonneg a.p
      have m' : (a.m : ℝ) * ρ ^ a.p ≤ m * ρ ^ a.p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hr
      have l' : (l : ℝ) * ρ ^ a.p ≤ a.l * ρ ^ a.p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hr
      have e' : (a.e : ℝ) * ρ ^ a.p ≤ e * ρ ^ a.p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast he) hr
      have q : ∀ n : Nat, (n : ℝ) / 2 ^ 256 * ρ ^ a.p = n * ρ ^ a.p / SL.S := fun n => by
        rw [SL.S_eq]; ring
      refine ⟨f, ?_, ?_, ?_⟩
      · rw [q, le_div_iff₀ hS]; exact H.m.trans m'
      · rw [q, div_le_iff₀ hS]; exact l'.trans H.l
      · rw [q, le_div_iff₀ hS]; exact H.e.trans e'

/-- `ll` around `1`, as `InLm` allows it. -/
private def aWm : SL.AV := ⟨2 ^ 206, 0, 0, 1, 1074⟩

/-- Without FMA: `fsOps` with Dekker's product and a product and a sum for each `fma`. -/
private def fsOpsNM : List SL.Op := sl% [r, s0, ll] {
  (ph, pe) := dk(r, 0x3ff71547652b82fe);
  g := r * 0x3c7777d0ffda0d24;
  f := g + ll;
  (sh, b) := s0 + ph;
  a := pe + f;
  w := a + b;
  r2 := r * r;
  p1 := r * 0x3fca61877a79616a;
  q1 := p1 + 0xbfcec71d56381d83;
  p2 := r * 0x3fd2776c50edc88e;
  q2 := p2 + 0xbfd7154765297520;
  p3 := r * 0x3fdec709dc3a03fe;
  q3 := p3 + 0xbfe71547652b82fe;
  p4 := r2 * q1;
  q4 := p4 + q2;
  p5 := r2 * q4;
  q := p5 + q3;
}

private def opsM (f : Bool) : List SL.Op := if f then fsOps else fsOpsNM
/-- The places of `r²`, `w` and `sh`. -/
private def i5 (f : Bool) : ℕ := if f then 5 else 10
private def i6 (f : Bool) : ℕ := if f then 6 else 11
private def i9 (f : Bool) : ℕ := if f then 9 else 14

/-- The certificates: around `1`, where `s0 = 0`, then elsewhere. -/
private structure CertM (f : Bool) : Prop where
  c0 : chkM cfg (opsM f) [aWm, aZ, aR] 0 0 (3 * 2 ^ 254) 0 (2 ^ 204 + 2 ^ 198) = true
  c5 : chkM cfg (opsM f) [aWm, aZ, aR] (i5 f) 2 (2 ^ 256 + 2 ^ 204) 0 (2 ^ 204 + 2 ^ 198) = true
  c6 : chkM cfg (opsM f) [aWm, aZ, aR] (i6 f) 1 (2 ^ 208) 0 (2 ^ 158) = true
  c9 : chkM cfg (opsM f) [aWm, aZ, aR] (i9 f) 1 (145 * 2 ^ 256 / 100) (144 * 2 ^ 256 / 100) 0 = true
  n0 : chkM cfg (opsM f) [aT, aS, aR] 0 0 (3 * 2 ^ 254) 0 (2 ^ 204 + 2 ^ 198) = true
  n5 : chkM cfg (opsM f) [aT, aS, aR] (i5 f) 2 (2 ^ 256 + 2 ^ 204) 0 (2 ^ 204 + 2 ^ 198) = true
  n6 : chkM cfg (opsM f) [aT, aS, aR] (i6 f) 0 (2 ^ 216) 0 (2 ^ 165) = true
  n9 : chkM cfg (opsM f) [aT, aS, aR] (i9 f) 0 (1101 * 2 ^ 256) (2 ^ 246) 0 = true

private theorem certM (f : Bool) : CertM f := by cases f <;> constructor <;> decide +kernel

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q :=
    (of_decodes h).2

attribute [local irreducible] SL.runM in
/-- The ideals: `sh + w` is the sum without the quadratic part. -/
private theorem idealM (md : Mode) (f : Bool) (xs : List Binary64) (ll s0 r : ℝ) :
    (SL.irunM md (opsM f) xs [ll, s0, r]).getD 0 0 = fQ r ∧
      (SL.irunM md (opsM f) xs [ll, s0, r]).getD (i5 f) 0 = r * r ∧
      (SL.irunM md (opsM f) xs [ll, s0, r]).getD (i9 f) 0 +
          (SL.irunM md (opsM f) xs [ll, s0, r]).getD (i6 f) 0 =
        s0 + ll + r * (3248660424278399 / 2251799813685248 +
          1651415998432073 / 81129638414606681695789005144064) := by
  cases f <;>
  simp only [opsM, i5, i6, i9, Bool.false_eq_true, ite_true, ite_false, fsOpsNM, fsOps, SL.irunM, SL.Op.idealM, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals simp only [cw 0x3ff71547652b82fe (3248660424278399 / 2251799813685248) (by decide +kernel),
    cw 0x3c7777d0ffda0d24 (1651415998432073 / 81129638414606681695789005144064) (by decide +kernel),
    cw 0xbfe71547652b82fe (-3248660424278399 / 4503599627370496) (by decide +kernel),
    cw 0x3fdec709dc3a03fe (4331547232371199 / 9007199254740992) (by decide +kernel),
    cw 0xbfd7154765297520 (-203041276513193 / 562949953421312) (by decide +kernel),
    cw 0x3fd2776c50edc88e (2598928339362887 / 9007199254740992) (by decide +kernel),
    cw 0xbfcec71d56381d83 (-8663178115816835 / 36028797018963968) (by decide +kernel),
    cw 0x3fca61877a79616a (3712791948865717 / 18014398509481984) (by decide +kernel)]
  all_goals
    unfold fQ
    push_cast
    exact ⟨by ring, trivial, by ring⟩

/-- What the logarithm gives: `sh + lo` for `L`, and `m2` for `sh + lo`. -/
structure LogOK (f : Bool) (L r : ℝ) (sh lo m2 : Binary64) : Prop where
  fsh : Fin64 sh
  flo : Fin64 lo
  fm : Fin64 m2
  s1 : 1 / 2 ^ 62 ≤ |val sh|
  s2 : |val sh| ≤ 1101
  lo_le : |val lo| ≤ |val sh| / 2 ^ 7
  err : |val sh + val lo - L| ≤ (if f then 6 else 76 / 10) / 2 ^ 53 * r ^ 2 + |val sh| / 2 ^ 79
  sq_le : r ^ 2 ≤ 10 / 7 * |val lo| + |val sh| / 2 ^ 28
  m2_near : |val m2 - (val sh + val lo)| ≤ 22 / 10000 * |val lo| + |val sh| / 2 ^ 28

/-- `lo` against `r²·fQ r + W`, and `r²` against `lo`; `Z` is what `lo` rounds more without FMA. -/
private theorem base {r sh W r2 q w lo Z : ℝ} (hr : |r| ≤ 3 / 1024) (h0 : 1 / 2 ^ 62 ≤ |sh|)
    (hrr : r ^ 2 ≤ |sh| / 100) (hW : |W| ≤ |sh| / 2 ^ 30) (hw : |w - W| ≤ |sh| / 2 ^ 81)
    (h2 : |r2 - r ^ 2| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 58) * r ^ 2) (hq : |q - fQ r| ≤ 1 / 2 ^ 52 +
        1 / 2 ^ 58)
    (hlo : |lo - (r2 * q + w)| ≤ 1 / 4503599627370496 * |r2 * q + w| +
      Z / 4503599627370496 * |r2 * q| + 1 / 2 ^ 200) (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1001 / 1000) :
    |lo - (r ^ 2 * fQ r + W)| ≤ (5 + 3 / 2 * Z) / 2 ^ 53 * r ^ 2 + |sh| / 2 ^ 80 ∧ |lo| ≤ |sh| / 2 ^ 7 ∧
      r ^ 2 ≤ 10 / 7 * |lo| + |sh| / 2 ^ 28 := by
  have hs := abs_nonneg sh
  have sq0 := sq_nonneg r
  have hF := fQ_near hr
  set c : ℝ := -3248660424278399 / 4503599627370496 with hc
  have c1 : |c| ≤ 7214 / 10000 := by rw [hc, abs_le]; constructor <;> norm_num
  have c2 : c ≤ -7213 / 10000 := by rw [hc]; norm_num
  clear_value c
  have F1 : |fQ r| ≤ 723 / 1000 := by have := abs_le_of_sub hF; linarith only [this, c1]
  have F2 : fQ r ≤ -719 / 1000 := by have := (abs_le.1 hF).2; linarith only [this, c2]
  have q1 : |q| ≤ 724 / 1000 := by have := abs_le_of_sub hq; linarith only [this, F1]
  -- `r2·q` against `r²·fQ r`
  have M := err_mul h2 hq (le_of_eq (abs_of_nonneg sq0)) q1
  have N := pm (le_of_eq (abs_of_nonneg sq0) : |r ^ 2| ≤ r ^ 2) F1
  have T := abs_add_le (r2 * q) w
  have T1 := abs_le_of_sub M
  have T2 := abs_le_of_sub hw
  have Zq : Z / 4503599627370496 * |r2 * q| ≤ 3 / 2 * Z / 2 ^ 53 * r ^ 2 := by
    have h2' := abs_le_of_sub h2
    rw [abs_of_nonneg sq0] at h2'
    have rq : |r2 * q| ≤ 726 / 1000 * r ^ 2 := by
      refine (pm (h2'.trans (show r ^ 2 + (1 / 2 ^ 52 + 1 / 2 ^ 58) * r ^ 2 ≤ 1001 / 1000 * r ^ 2 by
        linarith only [sq0])) q1).trans (by linarith only [sq0])
    have := mul_le_mul_of_nonneg_left rq (show 0 ≤ Z / 4503599627370496 by positivity)
    have e : Z / 4503599627370496 * (726 / 1000 * r ^ 2) = 1452 / 1000 * (Z / 2 ^ 53 * r ^ 2) := by
      norm_num; ring
    have zr : 0 ≤ Z / 2 ^ 53 * r ^ 2 := by positivity
    have e2 : 3 / 2 * Z / 2 ^ 53 * r ^ 2 = 3 / 2 * (Z / 2 ^ 53 * r ^ 2) := by ring
    linarith only [this, e, zr, e2]
  have E : |lo - (r ^ 2 * fQ r + W)| ≤ (5 + 3 / 2 * Z) / 2 ^ 53 * r ^ 2 + |sh| / 2 ^ 80 := by
    have a := abs_add_le (lo - (r2 * q + w)) ((r2 * q - r ^ 2 * fQ r) + (w - W))
    rw [show lo - (r2 * q + w) + ((r2 * q - r ^ 2 * fQ r) + (w - W)) = lo - (r ^ 2 * fQ r + W) by
        ring] at a
    have b := abs_add_le (r2 * q - r ^ 2 * fQ r) (w - W)
    have e : (5 + 3 / 2 * Z) / 2 ^ 53 * r ^ 2 = 5 / 2 ^ 53 * r ^ 2 + 3 / 2 * Z / 2 ^ 53 * r ^ 2 := by ring
    linarith only [a, b, hlo, hw, hW, M, N, T, T1, T2, h0, sq0, hs, Zq, e]
  -- `lo` is about `-0.72·r²`
  have G := abs_le_of_sub E
  have G1 := abs_add_le (r ^ 2 * fQ r) W
  have G2 : 719 / 1000 * r ^ 2 ≤ |r ^ 2 * fQ r| := by
    rw [abs_mul, abs_of_nonneg sq0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by rw [abs_of_neg (by linarith only [F2])]; linarith only [F2])
        sq0
  have G3 := abs_sub (lo - W) (lo - (r ^ 2 * fQ r + W))
  rw [show lo - W - (lo - (r ^ 2 * fQ r + W)) = r ^ 2 * fQ r by ring] at G3
  have G4 := abs_sub lo W
  have E' : (5 + 3 / 2 * Z) / 2 ^ 53 * r ^ 2 ≤ 7 / 2 ^ 53 * r ^ 2 :=
    mul_le_mul_of_nonneg_right (by
      rw [div_le_div_iff_of_pos_right (by positivity)]; linarith only [hZ1]) sq0
  have R : r ^ 2 ≤ 10 / 7 * |lo| + |sh| / 2 ^ 28 := by linarith only [G2, G3, G4, E, E', hW, sq0, hs]
  exact ⟨E, by linarith only [G, G1, N, E', hW, hrr, hs, sq0], R⟩

/-- The real-number part, for both kinds of cells. -/
private theorem real {L r s sh W r2 q w lo m Z : ℝ} (hr : |r| ≤ 3 / 1024) (h0 : 1 / 2 ^ 62 ≤ |sh|)
    (hrs : |r| ≤ 4 * |sh|) (hrr : r ^ 2 ≤ |sh| / 100)
    (I : sh + W = s + r * (3248660424278399 / 2251799813685248 +
      1651415998432073 / 81129638414606681695789005144064))
    (hL : |s + Real.logb 2 (1 + r) - L| ≤ |sh| / 2 ^ 81 + 75 / 100 / 2 ^ 53 * r ^ 2) (hW : |W| ≤
        |sh| / 2 ^ 30)
    (hw : |w - W| ≤ |sh| / 2 ^ 81) (h2 : |r2 - r ^ 2| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 58) * r ^ 2)
    (hq : |q - fQ r| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 58)
    (hlo : |lo - (r2 * q + w)| ≤ 1 / 4503599627370496 * |r2 * q + w| +
      Z / 4503599627370496 * |r2 * q| + 1 / 2 ^ 200) (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1001 / 1000)
    (hm : |m - (r2 * (-3248660424278399 / 4503599627370496) + sh)| ≤
      1 / 4503599627370496 * |r2 * (-3248660424278399 / 4503599627370496) + sh| +
      1001 / 1000 / 4503599627370496 * |r2 * (-3248660424278399 / 4503599627370496)| + 1 / 2 ^ 200) :
    |lo| ≤ |sh| / 2 ^ 7 ∧ |sh + lo - L| ≤ (6 + 3 / 2 * Z) / 2 ^ 53 * r ^ 2 + |sh| / 2 ^ 79 ∧
      r ^ 2 ≤ 10 / 7 * |lo| + |sh| / 2 ^ 28 ∧ |m - (sh + lo)| ≤ 22 / 10000 * |lo| + |sh| / 2 ^ 28 :=
          by
  have hs := abs_nonneg sh
  have sq0 := sq_nonneg r
  have hF := fQ_near hr
  have hP := fQ_spec hr
  obtain ⟨E, lo1, R⟩ := base hr h0 hrr hW hw h2 hq hlo hZ hZ1
  have E' : (5 + 3 / 2 * Z) / 2 ^ 53 * r ^ 2 ≤ 7 / 2 ^ 53 * r ^ 2 :=
    mul_le_mul_of_nonneg_right (by
      rw [div_le_div_iff_of_pos_right (by positivity)]; linarith only [hZ1]) sq0
  set c : ℝ := -3248660424278399 / 4503599627370496 with hc
  have c1 : |c| ≤ 7214 / 10000 := by rw [hc, abs_le]; constructor <;> norm_num
  clear_value c
  refine ⟨lo1, ?_, R, ?_⟩
  · have hC := pm (le_refl |r|) C1_spec
    have a := abs_add_le (lo - (r ^ 2 * fQ r + W)) ((r / Real.log 2 + r ^ 2 * fQ r - Real.logb 2 (1
        + r)) +
      ((s + Real.logb 2 (1 + r) - L) + r * (3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064 - 1 / Real.log 2)))
    rw [show lo - (r ^ 2 * fQ r + W) + ((r / Real.log 2 + r ^ 2 * fQ r - Real.logb 2 (1 + r)) +
      ((s + Real.logb 2 (1 + r) - L) + r * (3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064 - 1 / Real.log 2))) = sh + lo - L by
      linear_combination (-1 : ℝ) * I] at a
    have b := abs_add_le (r / Real.log 2 + r ^ 2 * fQ r - Real.logb 2 (1 + r))
      ((s + Real.logb 2 (1 + r) - L) + r * (3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064 - 1 / Real.log 2))
    have d := abs_add_le (s + Real.logb 2 (1 + r) - L) (r * (3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064 - 1 / Real.log 2))
    have e : (6 + 3 / 2 * Z) / 2 ^ 53 * r ^ 2 = (5 + 3 / 2 * Z) / 2 ^ 53 * r ^ 2 + 1 / 2 ^ 53 * r ^ 2 := by ring
    linarith only [a, b, d, E, hP, hL, hC, hrs, hs, sq0, e]
  · have p1 := pm h2 c1
    have p2 := pm (le_of_eq (abs_of_nonneg sq0) : |r ^ 2| ≤ r ^ 2) (by rw [abs_sub_comm]; exact hF :
        |c - fQ r| ≤ 142 / 100000)
    have p3 := pm (le_of_eq (abs_of_nonneg sq0) : |r ^ 2| ≤ r ^ 2) c1
    have a := abs_add_le (m - (r2 * c + sh)) (((r2 - r ^ 2) * c + r ^ 2 * (c - fQ r)) -
      ((lo - (r ^ 2 * fQ r + W)) + W))
    rw [show m - (r2 * c + sh) + (((r2 - r ^ 2) * c + r ^ 2 * (c - fQ r)) -
      ((lo - (r ^ 2 * fQ r + W)) + W)) = m - (sh + lo) by ring] at a
    have b := abs_sub ((r2 - r ^ 2) * c + r ^ 2 * (c - fQ r)) ((lo - (r ^ 2 * fQ r + W)) + W)
    have d := abs_add_le ((r2 - r ^ 2) * c) (r ^ 2 * (c - fQ r))
    have e := abs_add_le (lo - (r ^ 2 * fQ r + W)) W
    have f := abs_add_le ((r2 - r ^ 2) * c + r ^ 2 * c) sh
    rw [show (r2 - r ^ 2) * c + r ^ 2 * c + sh = r2 * c + sh by ring] at f
    have g := abs_add_le ((r2 - r ^ 2) * c) (r ^ 2 * c)
    have t1 : |r2 * c + sh| ≤ 2 * |sh| := by linarith only [f, g, p1, p3, hrr, hs, sq0]
    have tx : |r2 * c| ≤ |sh| := by
      have g' := g
      rw [show (r2 - r ^ 2) * c + r ^ 2 * c = r2 * c by ring] at g'
      linarith only [p1, p3, g', hrr, hs, sq0]
    have t2 : |m - (r2 * c + sh)| ≤ |sh| / 2 ^ 50 := by linarith only [hm, t1, tx, h0, hrr]
    have t3 : |(r2 - r ^ 2) * c + r ^ 2 * (c - fQ r)| ≤ 1421 / 1000000 * r ^ 2 := by
      linarith only [d, p1, p2, sq0]
    have t4 : |lo - (r ^ 2 * fQ r + W) + W| ≤ 1 / 1000000 * r ^ 2 + |sh| / 2 ^ 29 := by
      linarith only [e, E, E', hW, sq0, hs]
    linarith only [a, b, t2, t3, t4, R, hs, abs_nonneg lo]

/-- What both cases share, from the bounds of `q`, `r²`, `w` and `sh`. -/
private theorem log_fin (md : Mode) (f : Bool) {L s : ℝ} {r s0 ll : Binary64} {W : ℝ} (hr : |val r| ≤ 3 / 1024)
    (fq : Fin64 (lQ md f r)) (f2 : Fin64 (lR2 md r)) (fw : Fin64 (lW md f r s0 ll))
    (fsh : Fin64 (lSh md r s0))
    (eq : |val (lQ md f r) - fQ (val r)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 58) (bq : |fQ (val r)| ≤ 3 / 4)
    (e2 : |val (lR2 md r) - val r ^ 2| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 58) * val r ^ 2)
    (ew : |val (lW md f r s0 ll) - W| ≤ |val (lSh md r s0)| / 2 ^ 81)
    (bW : |W| ≤ |val (lSh md r s0)| / 2 ^ 30) (s1 : 1 / 2 ^ 62 ≤ |val (lSh md r s0)|)
    (s2 : |val (lSh md r s0)| ≤ 1101) (hrs : |val r| ≤ 4 * |val (lSh md r s0)|)
    (hrr : val r ^ 2 ≤ |val (lSh md r s0)| / 100)
    (I : val (lSh md r s0) + W = s + val r * (3248660424278399 / 2251799813685248 +
      1651415998432073 / 81129638414606681695789005144064))
    (hL : |s + Real.logb 2 (1 + val r) - L| ≤
      |val (lSh md r s0)| / 2 ^ 81 + 75 / 100 / 2 ^ 53 * val r ^ 2) :
    LogOK f L (val r) (lSh md r s0) (lLo md f r s0 ll) (kM md f r s0) := by
  have hr0 := abs_nonneg (val r)
  have hsq : |val r| ^ 2 = val r ^ 2 := sq_abs _
  have sq1 : val r ^ 2 ≤ 3 / 1024 * |val r| := by
    rw [← hsq, sq]; exact mul_le_mul_of_nonneg_right hr hr0
  have fc : Fin64 (d64 wC2) ∧ val (d64 wC2) = -3248660424278399 / 4503599627370496 := by
    have := of_decodes (w := wC2) (q := -3248660424278399 / 4503599627370496) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have b2 : |val (lR2 md r)| ≤ 1 := by
    have := abs_le_of_sub e2
    rw [abs_of_nonneg (sq_nonneg (val r))] at this
    linarith only [this, sq1, hr]
  have bq' : |val (lQ md f r)| ≤ 1 := by have := abs_le_of_sub eq; linarith only [this, bq]
  have bw : |val (lW md f r s0 ll)| ≤ 1 := by
    have := abs_le_of_sub ew; linarith only [this, bW, s2]
  have c1 : |val (d64 wC2)| ≤ 1 := by rw [fc.2, abs_of_neg (by norm_num)]; norm_num
  have big : ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1101 → |a * b + c| ≤ 2 ^ (1023 : ℤ) := by
    intro a b c ha hb hc
    have h1 : |a * b| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (mul_one _).le
    exact (abs_add_le _ _).trans ((add_le_add h1 hc).trans (by norm_num))
  have err : ∀ z : ℝ, |Model.roundAt fmt z md - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200 := by
    intro z
    refine (roundAtM_err md z).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [u]; norm_num
    · rw [η]; norm_num
  obtain ⟨fm, em, -⟩ := maM_err md f f2 fc.1 fsh b2 c1 s2 (by norm_num)
  have em' : |val (kM md f r s0) - (val (lR2 md r) * (-3248660424278399 / 4503599627370496) +
      val (lSh md r s0))| ≤ 1 / 4503599627370496 * |val (lR2 md r) * (-3248660424278399 / 4503599627370496) +
        val (lSh md r s0)| + 1001 / 1000 / 4503599627370496 *
        |val (lR2 md r) * (-3248660424278399 / 4503599627370496)| + 1 / 2 ^ 200 := by
    rw [fc.2] at em
    refine em.trans (add_le_add (le_of_eq (by norm_num)) ?_)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fl, el⟩ : Fin64 (lLo md f r s0 ll) ∧ |val (lLo md f r s0 ll) -
      (val (lR2 md r) * val (lQ md f r) + val (lW md f r s0 ll))| ≤
      1 / 4503599627370496 * |val (lR2 md r) * val (lQ md f r) + val (lW md f r s0 ll)| +
      (if f then 0 else 1001 / 1000) / 4503599627370496 * |val (lR2 md r) * val (lQ md f r)| +
      1 / 2 ^ 200 := by
    have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    cases f with
    | true =>
      obtain ⟨g, v⟩ := fmaM_val md f2 fq fw (big _ _ _ b2 bq' (bw.trans (by norm_num)))
      refine ⟨g, ?_⟩
      have e := err (val (lR2 md r) * val (lQ md true r) + val (lW md true r s0 ll))
      rw [← v] at e
      rw [ite_eq_left rfl, zero_div, zero_mul, add_zero]; exact e
    | false =>
      obtain ⟨g, e, -⟩ := maM_err md false f2 fq fw b2 bq' bw (by norm_num)
      refine ⟨g, ?_⟩
      rw [ite_eq_right Bool.false_ne_true]
      refine e.trans (add_le_add (add_le_add (le_of_eq (by norm_num)) (le_of_eq (by norm_num))) small)
  obtain ⟨a, b, c, d⟩ := real hr s1 hrs hrr I hL bW ew e2 eq el (by split <;> norm_num)
    (by split <;> norm_num) em'
  refine ⟨fsh, fl, fm, s1, s2, a, b.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) _), c, d⟩
  cases f <;> norm_num

/-- `Mathri.Pow.F64.Fs.InL` with room for a low part computed in another mode, as the reduction of
`rootn` does. -/
structure InLm (L : ℝ) (r s0 ll : Binary64) : Prop where
  fr : Fin64 r
  fs : Fin64 s0
  ft : Fin64 ll
  hr : |val r| ≤ 3 / 1024
  gr : ∃ n : ℤ, val r = n / 2 ^ 120
  r0 : val r = 0 ∨ 1 / 2 ^ 61 ≤ |val r|
  cs : (val s0 = 0 ∧ val r ≠ 0 ∧ |val ll| ≤ |val r| / 2 ^ 50 ∧
      |val ll + Real.logb 2 (1 + val r) - L| ≤ |val r| / 2 ^ 85 + 75 / 100 / 2 ^ 53 * val r ^ 2) ∨
    ((∃ n : ℤ, val s0 = n / 2 ^ 42) ∧ 1439 / 256000 ≤ |val s0| ∧ |val s0| ≤ 1100 ∧
      |val ll| ≤ 1 / 2 ^ 41 ∧
      |val s0 + val ll + Real.logb 2 (1 + val r) - L| ≤ 1 / 2 ^ 91 + 75 / 100 / 2 ^ 53 * val r ^ 2)

theorem _root_.Mathri.Pow.F64.Fs.InL.toM {L : ℝ} {r s0 ll : Binary64} (H : InL L r s0 ll) :
    InLm L r s0 ll := by
  obtain ⟨fr, fs, ft, hr, gr, r0, cs⟩ := H
  have a := abs_nonneg (val r)
  have b := sq_nonneg (val r)
  refine ⟨fr, fs, ft, hr, gr, r0, ?_⟩
  rcases cs with ⟨z1, rne, z2, e⟩ | ⟨g, b1, b2, b3, b4⟩
  · exact .inl ⟨z1, rne, z2.trans (by linarith only [a]), e.trans (by linarith only [b])⟩
  · exact .inr ⟨g, b1, b2, b3, b4.trans (by linarith only [b])⟩

/-- **The logarithm, in every mode.** -/
theorem log_spec (md : Mode) (f : Bool) {L : ℝ} {r s0 ll : Binary64} (H : InLm L r s0 ll) :
    LogOK f L (val r) (lSh md r s0) (lLo md f r s0 ll) (kM md f r s0) := by
  obtain ⟨fr, fs, ftl, hr, ⟨n, hn⟩, rge, cs⟩ := H
  have hr0 := abs_nonneg (val r)
  have ok : cfg.Ok |val r| := by
    refine ⟨hr0, hr.trans (by norm_num), ?_, ?_⟩
    · rw [SL.S_eq]; unfold cfg; push_cast
      calc |val r| * 2 ^ 256 ≤ 3 / 1024 * 2 ^ 256 := mul_le_mul_of_nonneg_right hr (by positivity)
        _ ≤ _ := le_of_eq (by norm_num)
    · rcases rge with h | h
      · left; rw [h, abs_zero]
      · right; unfold cfg
        rw [div_le_iff₀ (by positivity)] at h; exact h
  have gr : SL.AV.Good |val r| aR r (val r) := SL.good_exact fr (by push_cast; norm_num)
    (by push_cast; norm_num) hr0 (fun _ => ⟨n, by rw [hn]; field_simp⟩)
  obtain ⟨i0, i5', i9'⟩ := idealM md f [ll, s0, r] (val ll) (val s0) (val r)
  have hsq : |val r| ^ 2 = val r ^ 2 := sq_abs _
  have sq1 : val r ^ 2 ≤ 3 / 1024 * |val r| := by
    rw [← hsq, sq]; exact mul_le_mul_of_nonneg_right hr hr0
  have e0 : (SL.runM md (opsM f) [ll, s0, r]).getD 0 (SL.word 0) = lQ md f r := by cases f <;> rfl
  have e5 : (SL.runM md (opsM f) [ll, s0, r]).getD (i5 f) (SL.word 0) = lR2 md r := by cases f <;> rfl
  have e6 : (SL.runM md (opsM f) [ll, s0, r]).getD (i6 f) (SL.word 0) = lW md f r s0 ll := by cases f <;> rfl
  have e9 : (SL.runM md (opsM f) [ll, s0, r]).getD (i9 f) (SL.word 0) = lSh md r s0 := by cases f <;> rfl
  rcases cs with ⟨z1, rne, z2, e⟩ | ⟨⟨k, hk⟩, b1, b2, b3, b4⟩
  · have gz : ∀ {v : Binary64}, Fin64 v → val v = 0 → SL.AV.Good |val r| aZ v (val v) :=
      fun f h => SL.good_exact f (by rw [h]; simp) (by rw [h]; simp) hr0
        (fun _ => ⟨0, by rw [h]; simp⟩)
    have G : SL.Goods |val r| [aWm, aZ, aR] [ll, s0, r] [val ll, val s0, val r] :=
      ⟨SL.good_exact ftl (by push_cast; rw [pow_one]; exact z2.trans (le_of_eq (by ring))) (by
          simp) hr0
        (by norm_num), gz fs z1, gr, trivial⟩
    obtain ⟨f0, a1, -, a2⟩ := chkM_spec md ok G (certM f).c0
    obtain ⟨f5, -, -, a5⟩ := chkM_spec md ok G (certM f).c5
    obtain ⟨f6, a6, -, a7⟩ := chkM_spec md ok G (certM f).c6
    obtain ⟨f9, a8, a9, a10⟩ := chkM_spec md ok G (certM f).c9
    rw [i0] at a1 a2
    rw [i5'] at a5
    rw [e0] at f0 a2; rw [e5] at f5 a5; rw [e6] at f6 a7; rw [e9] at f9 a10
    generalize (SL.irunM md (opsM f) [ll, s0, r] [val ll, val s0, val r]).getD (i6 f) 0 = W at *
    generalize (SL.irunM md (opsM f) [ll, s0, r] [val ll, val s0, val r]).getD (i9 f) 0 = Sh at *
    simp only [pow_one, pow_zero, mul_one, Nat.cast_zero, zero_div, zero_mul]
      at a1 a2 a6 a7 a8 a9 a10
    have eS : val (lSh md r s0) = Sh := by have := abs_nonpos_iff.1 a10; linarith only [this]
    have rg := rge.resolve_left rne
    rw [← eS] at a8 a9 i9'
    have a8' : |val (lSh md r s0)| ≤ 145 / 100 * |val r| :=
      a8.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    have a9' : 143 / 100 * |val r| ≤ |val (lSh md r s0)| :=
      le_trans (mul_le_mul_of_nonneg_right (by norm_num) hr0) a9
    have a6' : |W| ≤ 1 / 2 ^ 48 * |val r| := a6.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    have a7' : |val (lW md f r s0 ll) - W| ≤ 1 / 2 ^ 98 * |val r| :=
      a7.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    refine log_fin md f hr f0 f5 f6 f9 (a2.trans (by norm_num)) (a1.trans (by norm_num)) ?_ (W := W)
      (by linarith only [a7', a9', hr0]) (by linarith only [a6', a9', hr0])
      (by linarith only [a9', rg]) (by linarith only [a8', hr]) (by linarith only [a9', hr0])
      (by linarith only [sq1, a9', hr0]) i9' ?_
    · rw [show val r ^ 2 = val r * val r by ring] at hsq ⊢
      rw [hsq] at a5
      exact a5.trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_self_nonneg _))
    · rw [z1, zero_add]; linarith only [e, a9', hr0]
  · have G : SL.Goods |val r| [aT, aS, aR] [ll, s0, r] [val ll, val s0, val r] := by
      refine ⟨SL.good_exact ftl (by push_cast; rw [pow_zero]; exact b3.trans (by norm_num)) (by
          simp)
        hr0 (by norm_num), SL.good_exact fs (by push_cast; rw [pow_zero]; exact b2.trans (by
            norm_num))
        ?_ hr0 (fun _ => ⟨k, by rw [hk]; field_simp⟩), gr, trivial⟩
      rw [pow_zero, mul_one]
      refine le_trans ?_ b1
      norm_num
    obtain ⟨f0, a1, -, a2⟩ := chkM_spec md ok G (certM f).n0
    obtain ⟨f5, -, -, a5⟩ := chkM_spec md ok G (certM f).n5
    obtain ⟨f6, a6, -, a7⟩ := chkM_spec md ok G (certM f).n6
    obtain ⟨f9, a8, a9, a10⟩ := chkM_spec md ok G (certM f).n9
    rw [i0] at a1 a2
    rw [i5'] at a5
    rw [e0] at f0 a2; rw [e5] at f5 a5; rw [e6] at f6 a7; rw [e9] at f9 a10
    generalize (SL.irunM md (opsM f) [ll, s0, r] [val ll, val s0, val r]).getD (i6 f) 0 = W at *
    generalize (SL.irunM md (opsM f) [ll, s0, r] [val ll, val s0, val r]).getD (i9 f) 0 = Sh at *
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_div] at a1 a2 a6 a7 a8 a9 a10
    have eS : val (lSh md r s0) = Sh := by have := abs_nonpos_iff.1 a10; linarith only [this]
    rw [← eS] at a8 a9 i9'
    have a9' : 1 / 2 ^ 10 ≤ |val (lSh md r s0)| := le_trans (by norm_num) a9
    have a6' : |W| ≤ 1 / 2 ^ 40 := a6.trans (by norm_num)
    have a7' : |val (lW md f r s0 ll) - W| ≤ 1 / 2 ^ 91 := a7.trans (by norm_num)
    refine log_fin md f hr f0 f5 f6 f9 (a2.trans (by norm_num)) (a1.trans (by norm_num)) ?_ (W := W)
      (by linarith only [a7', a9']) (by linarith only [a6', a9'])
      (by linarith only [a9']) (a8.trans (by norm_num)) (by linarith only [a9', hr])
      (by linarith only [sq1, a9', hr]) i9'
      (by linarith only [b4, a9'])
    rw [show val r ^ 2 = val r * val r by ring] at hsq ⊢
    rw [hsq] at a5
    exact a5.trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_self_nonneg _))

end Mathri.Pow.F64.AnyMode
