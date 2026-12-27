/-
The end of the correctly rounding FMA-free `cosh` and `sinh` programs (`Mathri.Sinh.nfZEnd_spec`): a
double-double within `B` of `v`, renormalised and tested in the mode, gives NaN or `v·2^(ie-1)` rounded; and
the error of the middle paths' double-double on real numbers (`mid_err'`).
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.CrFn
public import Mathri.F64.Directed
import Mathri.Sinh.F64.AnyMode.NoFma.SinhSpec
import Mathri.Sinh.F64.AnyMode.SinhPath
import Mathri.Sinh.F64.AnyMode.CoshSpec
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.Sinh.F64.AnyMode.CoshErr
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Real.Exp
import Mathri.Real.Sinh
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.ModeOut
import Mathri.F64.ModeZiv
import Mathri.F64.Sign
import Mathri.F64.TinyStep
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (acKerNf acKerNf_spec)
open Mathri.Expm1 (powW armK wNfStep isRound_fin powW_spec)

set_option exponentiation.threshold 2000

/-! ## The end of every path -/

/-- A rounded value scaled by `2^(ie-1)` is the rounding of the scaled real. -/
theorem isRound_scale (m : Mode) {z two : Binary64} {v : ℝ} {ie : ℤ} (fz : Fin64 z)
    (vz : val z = Model.roundAt fmt v m) (h0 : 1 / 2 ^ 30 ≤ |v|) (h1 : |v| ≤ 8)
    (ft : Fin64 two) (vt : val two = 2 ^ ie) (i0 : -2 ≤ ie) (i1 : ie ≤ 1012) :
    IsRound m (v * 2 ^ (ie - 1))
      (ExecFloat.Binary.mul (ExecFloat.Binary.mul z two m) (d64 wHalfC) m) := by
  have g8 : OnGrid (8 : ℝ) := by simpa using onGrid_int 8 (by norm_num)
  have rb : |val z| ≤ 8 := by
    obtain ⟨a, b⟩ := abs_le.1 h1
    have hi := Model.roundAt_mono fmt b m
    have lo := Model.roundAt_mono fmt a m
    rw [roundAtM_of_onGrid m g8] at hi
    rw [roundAtM_of_onGrid m (onGrid_neg g8)] at lo
    rw [vz]; exact abs_le.2 ⟨lo, hi⟩
  have v1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := by
    refine le_trans ?_ h0
    rw [show (1 : ℝ) / 2 ^ 30 = 2 ^ (-30 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have scl : ∀ k : ℤ, -3 ≤ k → (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k| := by
    intro k hk
    rw [abs_mul, abs_of_pos (two_zpow_pos k)]
    have a : (2 : ℝ) ^ (-33 : ℤ) ≤ |v| * 2 ^ k := by
      rw [show (-33 : ℤ) = -30 + -3 by norm_num, zpow_add₀ (by norm_num)]
      refine mul_le_mul ?_ (zpow_le_zpow_right₀ (by norm_num) hk) (two_zpow_pos _).le
        (abs_nonneg _)
      rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]; exact h0
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) a
  have r1 := roundAtM_mul_two_zpow m ie v1 (scl ie (by omega))
  have r2 := roundAtM_mul_two_zpow m (ie - 1) v1 (scl (ie - 1) (by omega))
  have big : (8 : ℝ) * 2 ^ ie ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have p1 : |val z * val two| ≤ 2 ^ (1023 : ℤ) := by
    rw [vt, abs_mul, abs_of_pos (two_zpow_pos _)]
    exact (mul_le_mul_of_nonneg_right rb (two_zpow_pos _).le).trans big
  obtain ⟨f1, e1⟩ := mulM_exact m fz ft p1 (by
    rw [vt, vz, ← r1]; exact onGrid_roundAtM m _)
  have fh : Fin64 (d64 wHalfC) := by decide +kernel
  have vh : val (d64 wHalfC) = 2 ^ (-1 : ℤ) := by
    have h : val (d64 0x3fe0000000000000) = 1 / 2 := by
      rw [show (d64 0x3fe0000000000000) = d64 wHalfC from rfl]
      have := val_word (x := d64 wHalfC) fh (by decide +kernel)
      rw [this, show ExecFloat.Binary.toNatBits (d64 wHalfC) = 0x3fe0000000000000 by
        decide +kernel]
      unfold wordAbs; norm_num
    rw [show (d64 wHalfC) = d64 0x3fe0000000000000 from rfl, h]; norm_num
  have e3 : val z * 2 ^ ie * 2 ^ (-1 : ℤ) = Model.roundAt fmt (v * 2 ^ (ie - 1)) m := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), show ie + -1 = ie - 1 by ring, vz, r2]
  obtain ⟨f2, e2⟩ := mulM_exact m f1 fh (by
    rw [e1, vt, vh, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), abs_of_pos (two_zpow_pos _)]
    have a : |val z| * 2 ^ ie * 2 ^ (-1 : ℤ) ≤ 8 * 2 ^ ie * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right rb (two_zpow_pos _).le) (by norm_num)
        (two_zpow_pos _).le (mul_nonneg (by norm_num) (two_zpow_pos _).le)
    exact a.trans (by rw [mul_one]; exact big)) (by
    rw [e1, vt, vh, e3]; exact onGrid_roundAtM m _)
  rw [e1, vt, vh, e3] at e2
  refine isRound_fin f2 e2 ?_
  rw [abs_mul, abs_of_pos (two_zpow_pos _)]
  have a : (2 : ℝ) ^ (-33 : ℤ) ≤ |v| * 2 ^ (ie - 1) := by
    have := scl (ie - 1) (by omega)
    rw [show (-33 : ℤ) = -30 + -3 by norm_num, zpow_add₀ (by norm_num)]
    refine mul_le_mul ?_ (zpow_le_zpow_right₀ (by norm_num) (by omega)) (two_zpow_pos _).le
      (abs_nonneg _)
    rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]; exact h0
  exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) a

/-- `h + l` renormalised: `s + t` is within `B·|v|` of `v`, and `t` is small. -/
theorem nfRenorm (m : Mode) {h l : Binary64} {v B : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hB54 : B ≤ 1 / 2 ^ 54) (hh : |val h| ≤ 16) (hl : |val l| ≤ |val h| / 2 ^ 6)
    (err : |val h + val l - v| + |val l| * (1 / 2 ^ 52 + 1 / 2 ^ 60) + |val h| / 2 ^ 100 +
      1 / 2 ^ 197 ≤ B * |v|) (h0 : 1 / 2 ^ 30 ≤ |v|) :
    let s := ExecFloat.Binary.add h l m
    let t := ExecFloat.Binary.sub l (ExecFloat.Binary.sub s h m) m
    Fin64 s ∧ Fin64 t ∧ |val s + val t - v| ≤ B * |v| ∧ |val t| ≤ 1 / 4000 * |v| := by
  intro s' t'
  have hη : 4 * η ≤ 1 / 2 ^ 198 := by unfold η; norm_num
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hbl : |val l| ≤ 1 := hl.trans (by
    rw [div_le_iff₀ (by positivity)]; exact hh.trans (by norm_num))
  have big : (2 : ℝ) ^ 8 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have b8 : ∀ t : ℝ, |t| ≤ 2 ^ 8 → |t| ≤ 2 ^ (1023 : ℤ) := fun t ht => ht.trans big
  have s0 : |val h + val l| ≤ 17 := (abs_add_le _ _).trans (by linarith only [hh, hbl])
  obtain ⟨fs, es⟩ := addM_err m fh fl (b8 _ (s0.trans (by norm_num)))
  set s := ExecFloat.Binary.add h l m
  rw [hu] at es
  have hz := abs_nonneg (val h + val l)
  have hη2 : 2 * η ≤ 1 / 2 ^ 199 := by linarith only [hη]
  have es' : |val s - (val h + val l)| ≤ |val h + val l| / 2 ^ 52 + 1 / 2 ^ 199 := by
    linarith only [es, hη2]
  have hsh : |val s - val h| ≤ |val l| + |val h + val l| / 2 ^ 52 + 1 / 2 ^ 199 := by
    have := abs_add_le (val s - (val h + val l)) (val l)
    rw [show val s - (val h + val l) + val l = val s - val h by ring] at this
    linarith only [this, es']
  have t199 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 100 := by norm_num
  have sh2 : |val s - val h| ≤ 2 := by linarith only [hsh, hbl, s0, t199]
  obtain ⟨fd, ed⟩ := subM_err m fs fh (b8 _ (sh2.trans (by norm_num)))
  set d := ExecFloat.Binary.sub s h m
  rw [hu] at ed
  have ed' : |val d - (val s - val h)| ≤ |val s - val h| / 2 ^ 52 + 1 / 2 ^ 199 := by
    linarith only [ed, hη2]
  have hld : |val l - val d| ≤ |val h + val l| / 2 ^ 52 + 1 / 2 ^ 199 +
      (|val s - val h| / 2 ^ 52 + 1 / 2 ^ 199) := by
    have := abs_add_le (-(val s - (val h + val l))) (-(val d - (val s - val h)))
    rw [abs_neg, abs_neg, show -(val s - (val h + val l)) + -(val d - (val s - val h)) =
      val l - val d by ring] at this
    linarith only [this, es', ed']
  have ld2 : |val l - val d| ≤ 2 := by linarith only [hld, s0, sh2, t199]
  obtain ⟨ft', et⟩ := subM_err m fl fd (b8 _ (ld2.trans (by norm_num)))
  set t := ExecFloat.Binary.sub l d m
  rw [hu] at et
  have et' : |val t - (val l - val d)| ≤ |val l - val d| / 2 ^ 52 + 1 / 2 ^ 199 := by
    linarith only [et, hη2]
  have zl := abs_nonneg (val l)
  have zh := abs_nonneg (val h)
  have hsum : |val h + val l| ≤ |val h| + |val l| := abs_add_le _ _
  have key : |val s + val t - (val h + val l)| ≤
      |val l| * (1 / 2 ^ 52 + 1 / 2 ^ 60) + |val h| / 2 ^ 100 + 1 / 2 ^ 197 := by
    have := abs_add_le (val t - (val l - val d)) (-(val d - (val s - val h)))
    rw [abs_neg, show val t - (val l - val d) + -(val d - (val s - val h)) =
      val s + val t - (val h + val l) by ring] at this
    linarith only [this, et', ed', hld, hsh, hsum, zl, zh]
  have tb : |val t| ≤ |val h| / 2 ^ 50 + 1 / 2 ^ 190 := by
    have := abs_le_of_sub et'
    linarith only [this, hld, hsh, hsum, zl, zh, hl]
  have verr : |val s + val t - v| ≤ B * |v| := by
    have := abs_add_le (val s + val t - (val h + val l)) (val h + val l - v)
    rw [show val s + val t - (val h + val l) + (val h + val l - v) = val s + val t - v by
      ring] at this
    linarith only [this, key, err]
  have tv : |val t| ≤ 1 / 4000 * |v| := by
    have hv : |val h + val l - v| ≤ 1 / 2 ^ 54 * |v| := by
      have a := mul_le_mul_of_nonneg_right hB54 (abs_nonneg v)
      have b : (0 : ℝ) ≤ 1 / 2 ^ 197 := by positivity
      have c : (0 : ℝ) ≤ |val l| * (1 / 2 ^ 52 + 1 / 2 ^ 60) := mul_nonneg zl (by positivity)
      linarith only [err, a, b, c, zh]
    have hh2 : |val h| ≤ 2 * |v| := by
      have a := abs_add_le (val h + val l - v) (v - val l)
      rw [show val h + val l - v + (v - val l) = val h by ring] at a
      have b := abs_sub v (val l)
      have c := abs_nonneg v
      linarith only [a, b, hv, hl, c, zh]
    have tiny : (1 : ℝ) / 2 ^ 190 ≤ |v| / 2 ^ 100 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by positivity))
      norm_num
    linarith only [tb, hh2, tiny, abs_nonneg v]
  exact ⟨fs, ft', verr, tv⟩

/-- **`nfZEnd`**: NaN, or `v·2^(ie-1)` rounded in the mode. -/
theorem nfZEnd_spec (m : Mode) {E h l two : Binary64} {v e B : ℝ} {ie : ℤ}
    (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E) (hE : val E = e) (he1 : e ≤ 1 / 2 ^ 54)
    (hB0 : 0 ≤ B) (hBe : B + 36 / 2 ^ 69 ≤ 998 / 1000 * e) (hh : |val h| ≤ 16)
    (hl : |val l| ≤ |val h| / 2 ^ 6)
    (err : |val h + val l - v| + |val l| * (1 / 2 ^ 52 + 1 / 2 ^ 60) + |val h| / 2 ^ 100 +
      1 / 2 ^ 197 ≤ B * |v|)
    (h0 : 1 / 2 ^ 30 ≤ |v|) (h8 : |v| ≤ 8) (ft : Fin64 two) (vt : val two = 2 ^ ie)
    (i0 : -2 ≤ ie) (i1 : ie ≤ 1012) :
    nfZEnd m E h l two = altNaN64 ∨ IsRound m (v * 2 ^ (ie - 1)) (nfZEnd m E h l two) := by
  have hB54 : B ≤ 1 / 2 ^ 54 := by
    have : (0 : ℝ) ≤ 36 / 2 ^ 69 := by positivity
    linarith only [hBe, he1, this]
  obtain ⟨fs, ft', verr, tv⟩ := nfRenorm m fh fl hB54 hh hl err h0
  set s := ExecFloat.Binary.add h l m
  set t := ExecFloat.Binary.sub l (ExecFloat.Binary.sub s h m) m
  have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |v| := by
    refine le_trans ?_ h0
    rw [show (1 : ℝ) / 2 ^ 30 = 2 ^ (-30 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h900' : |v| ≤ 2 ^ (900 : ℤ) := h8.trans (by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have H : NearDD E s t v e B := ⟨fs, ft', fE, hE, he1, hB0, hBe, verr, tv, h900, h900'⟩
  have hnan : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits altNaN64) = wNfZNaN := by decide +kernel
  have nanfin : ¬ Fin64 altNaN64 := by decide +kernel
  have def_ : nfZEnd m E h l two =
      if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (zivDDN m E s t)) = wNfZNaN
      then zivDDN m E s t
      else ExecFloat.Binary.mul (ExecFloat.Binary.mul (zivDDN m E s t) two m) (d64 wHalfC) m := rfl
  rw [def_]
  rcases zivDDN_spec m H with hz | hz
  · left
    have hz' : zivDDN m E s t = altNaN64 := hz
    rw [hz', ite_eq_left hnan]
  right
  have g8 : OnGrid (8 : ℝ) := by simpa using onGrid_int 8 (by norm_num)
  have rb : |Model.roundAt fmt v m| ≤ 8 := by
    obtain ⟨a, b⟩ := abs_le.1 h8
    have hi := Model.roundAt_mono fmt b m
    have lo := Model.roundAt_mono fmt a m
    rw [roundAtM_of_onGrid m g8] at hi
    rw [roundAtM_of_onGrid m (onGrid_neg g8)] at lo
    exact abs_le.2 ⟨lo, hi⟩
  have rm : |Model.roundAt fmt v m| ≤ maxR := by
    refine rb.trans ?_
    rw [maxR, posMax_eq]; norm_num
  unfold IsRound at hz
  rw [ite_eq_left rm] at hz
  obtain ⟨fz, vz, -⟩ := hz
  have nn : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (zivDDN m E s t)) ≠ wNfZNaN := by
    intro c
    rw [← hnan] at c
    have := congrArg BitVec.toNat c
    rw [word64_toNat, word64_toNat] at this
    have e : zivDDN m E s t = altNaN64 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (zivDDN m E s t), this,
        ExecFloat.Binary.ofNatBits_toNatBits]
    exact nanfin (e ▸ fz)
  rw [ite_eq_right nn]
  exact isRound_scale m fz vz h0 h8 ft vt i0 i1

/-! ## The middle paths on real numbers -/

/-- `(th + fl) + s(th2 + fl2)·D` from the roundings of the program, `s = ±1`. -/
theorem mid_err' {th fl th2 fl2 D A B h e f l q s : ℝ} (hs : |s| = 1) (h1 : 1 ≤ th)
    (h2 : th ≤ 2) (h1' : 1 ≤ th2) (hfl : |fl| ≤ th / 2 ^ 12) (_hfl2 : |fl2| ≤ th2 / 2 ^ 12)
    (hA : |th + fl - A| ≤ 13 * th / 2 ^ 65) (hB : |th2 + fl2 - B| ≤ 13 * th2 / 2 ^ 65)
    (hD0 : 0 < D) (hNth : th2 * D ≤ th)
    (hh : |h - (th + s * (th2 * D))| ≤ 1 / 2 ^ 52 * |th + s * (th2 * D)| + 1 / 2 ^ 199)
    (he : |e - (s * (th2 * D) - (h - th))| ≤
      1 / 2 ^ 52 * |s * (th2 * D) - (h - th)| + 1 / 2 ^ 199)
    (hf : |f - (s * fl2 * D + fl)| ≤ 1 / 2 ^ 52 * |q + fl| + 1 / 2 ^ 199 +
      (1 / 2 ^ 52 * |s * fl2 * D| + 1 / 2 ^ 199))
    (xq : |s * fl2 * D| ≤ th2 * D * (1 / 2 ^ 12))
    (ep : |q - s * fl2 * D| ≤ 1 / 2 ^ 52 * |s * fl2 * D| + 1 / 2 ^ 199)
    (hl : |l - (f + e)| ≤ 1 / 2 ^ 52 * |f + e| + 1 / 2 ^ 199) :
    |h + l - (A + s * (B * D))| ≤ 19 * (th + th2 * D) / 2 ^ 65 + 1 / 2 ^ 197 ∧
      |l| ≤ (th + th2 * D) * (1 + 1 / 2 ^ 10) / 2 ^ 12 := by
  have hN0 : 0 < th2 * D := mul_pos (by linarith only [h1']) hD0
  set N := th2 * D with hN
  have sN : |s * N| = N := by rw [abs_mul, hs, one_mul, abs_of_pos hN0]
  have t199 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 100 / 2 ^ 90 := by norm_num
  have hsum : |th + s * N| ≤ 4 := (abs_add_le _ _).trans (by
    rw [sN, abs_of_pos (by linarith only [h1])]; linarith only [hNth, h2])
  have x1 : |s * N - (h - th)| ≤ 1 / 2 ^ 49 := by
    rw [show s * N - (h - th) = -(h - (th + s * N)) by ring, abs_neg]
    have := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have t : (1 : ℝ) / 2 ^ 52 * 4 + 1 / 2 ^ 199 ≤ 1 / 2 ^ 49 := by norm_num
    linarith only [hh, this, t]
  have de : |e - (s * N - (h - th))| ≤ 1 / 2 ^ 100 := by
    have := mul_le_mul_of_nonneg_left x1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have t : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 49) + 1 / 2 ^ 199 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [he, this, t]
  have be : |e| ≤ 1 / 2 ^ 48 := by
    have := abs_le_of_sub de
    have t : (1 : ℝ) / 2 ^ 49 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 48 := by norm_num
    linarith only [this, x1, t]
  have S0 : 0 ≤ th + N := by linarith only [h1, hN0]
  have xf : |s * fl2 * D + fl| ≤ (th + N) / 2 ^ 12 :=
    (abs_add_le _ _).trans (by linarith only [xq, hfl])
  have t199' : (1 : ℝ) / 2 ^ 199 ≤ (th + N) / 2 ^ 199 :=
    div_le_div_of_nonneg_right (by linarith only [h1, hN0]) (by positivity)
  have bq : |q + fl| ≤ (th + N) * (1 + 1 / 2 ^ 20) / 2 ^ 12 := by
    have a := abs_le_of_sub ep
    have b := mul_le_mul_of_nonneg_left xq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    refine (abs_add_le _ _).trans ?_
    linarith only [a, b, xq, hfl, t199', S0, hN0, h1]
  have df : |f - (s * fl2 * D + fl)| ≤ (th + N) * 3 / 2 ^ 65 * (1 + 1 / 2 ^ 10) + 1 / 2 ^ 198 := by
    have a := mul_le_mul_of_nonneg_left bq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have b := mul_le_mul_of_nonneg_left xq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hf, a, b, hN0, h1, hNth]
  have bf : |f| ≤ (th + N) / 2 ^ 12 + (th + N) / 2 ^ 62 + 1 / 2 ^ 198 := by
    have := abs_le_of_sub df
    linarith only [this, xf, S0]
  have bfe : |f + e| ≤ (th + N) * (1 + 1 / 2 ^ 20) / 2 ^ 12 := by
    have := abs_add_le f e
    have t : (1 : ℝ) / 2 ^ 48 + 1 / 2 ^ 198 ≤ 1 / 2 ^ 40 := by norm_num
    have t' : (1 : ℝ) / 2 ^ 40 ≤ (th + N) / 2 ^ 40 :=
      div_le_div_of_nonneg_right (by linarith only [h1, hN0]) (by positivity)
    linarith only [this, bf, be, t, t', S0]
  have dl : |l - (f + e)| ≤ (th + N) * (1 + 1 / 2 ^ 20) / 2 ^ 64 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left bfe (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hl, this]
  constructor
  · have ker : |(th + fl - A) + s * D * (th2 + fl2 - B)| ≤ 13 * (th + N) / 2 ^ 65 := by
      have a : |s * D * (th2 + fl2 - B)| ≤ 13 * N / 2 ^ 65 := by
        rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hD0, hN]
        have := mul_le_mul_of_nonneg_left hB hD0.le
        linarith only [this]
      exact (abs_add_le _ _).trans (by linarith only [a, hA])
    have e1 : h + l - (A + s * (B * D)) = (l - (f + e)) + (e - (s * N - (h - th))) +
        (f - (s * fl2 * D + fl)) + ((th + fl - A) + s * D * (th2 + fl2 - B)) := by
      rw [hN]; ring
    rw [e1]
    have := abs_add4 (l - (f + e)) (e - (s * N - (h - th))) (f - (s * fl2 * D + fl))
      ((th + fl - A) + s * D * (th2 + fl2 - B))
    have t : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 198 + 1 / 2 ^ 199 ≤ 1 / 2 ^ 99 := by norm_num
    have t' : (1 : ℝ) / 2 ^ 99 ≤ (th + N) / 2 ^ 99 :=
      div_le_div_of_nonneg_right (by linarith only [h1, hN0]) (by positivity)
    have z : (0 : ℝ) ≤ 1 / 2 ^ 197 := by positivity
    linarith only [this, dl, de, df, ker, t, t', z, S0, h1, hNth, hN0]
  · have := abs_le_of_sub dl
    have t : (1 : ℝ) / 2 ^ 199 ≤ (th + N) / 2 ^ 199 :=
      div_le_div_of_nonneg_right (by linarith only [h1, hN0]) (by positivity)
    linarith only [this, bfe, t, S0]

end Mathri.Sinh
