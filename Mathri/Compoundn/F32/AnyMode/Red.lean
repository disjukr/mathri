/-
The values of the reduction of `compoundn` in any rounding mode `m`
(`Mathri.Compoundn.F32.AnyMode.Log`), `X = 1 + x` (`xM_spec`), and `w = z·R - 1` (`wzM_spec`):
with an FMA, or without one `z` split at 29 bits, `w = (zh·R - 1) + zl·R`, clamped to `±1/256`.
-/
module

public import Mathri.Pow.F32.AnyMode.Poly
public import Mathri.Compoundn.F32.FastRed
public import Mathri.F64.Mode
public import Mathri.F64.ModeRound
import Mathri.F32.Class
import Mathri.F32.Directed
import Mathri.F32.Bits
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Cvt
import Mathri.Real.Log2
import Mathri.Log2.Table
import Mathri.Log2.Red
import Mathri.Pow.F32.CR.Fma.FastRed

@[expose] public section

namespace Mathri.Compoundn.F32.Any

open Mathri.IR Mathri.F64 Mathri.Pow.F32.Any Mathri.Pow.F32.Fast Mathri.Compoundn.F32
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (wAdd wOff l64TabOK l2TabP_spec l2EntryG_spec l2_red_word f64_word zLo zHi)

set_option exponentiation.threshold 2000

/-! ## The values -/

/-- `1 + x` in the mode `m`. -/
def xM (m : Mode) (x : Binary32) : Binary64 := add64M m (d64 0x3ff0000000000000) (extM m x)

def ixX (X : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)

def uX (X : Binary64) : BitVec 64 := ixX X + wAdd

def jX (X : Binary64) : BitVec 32 := ((uX X >>> 45).setWidth 32 &&& 127#32) <<< 1

/-- `z = 2^-k·X`. -/
def zX (X : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits
  (ixX X - (uX X >>> 52) <<< 52 + 0x4000000000000000#64).toNat

/-- `z` with its last 29 bits cleared. -/
def zhX (z : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) &&& 0xffffffffe0000000#64).toNat

/-- `1/256` and `-1/256`. -/
def wHi : ℕ := 0x3f70000000000000
def wLo : ℕ := 0xbf70000000000000

def clampW (w : Binary64) : Binary64 :=
  if f64w wHi < w then f64w wHi else if w < f64w wLo then f64w wLo else w

/-- `z·R - 1`: an FMA, or for `nf` the split sum, clamped. -/
def wzM (nf : Bool) (m : Mode) (z R : Binary64) : Binary64 := match nf with
  | false => fma64M m z R (d64 wM1)
  | true => clampW (add64M m (add64M m (mul64M m (zhX z) R) (d64 wM1))
      (mul64M m (sub64M m z (zhX z)) R))

/-- `w`. -/
def wC (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  if decide (ExecFloat.Binary.abs x < P0 0x35800000) then extM m x
  else wzM nf m (zX (xM m x)) (tab32 T (jX (xM m x)))

/-- `kt`. -/
def ktC (m : Mode) (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  add64M m (sub64M m (ExecFloat.Binary.ofNatBits
      (0x4338000000000000#64 + uX (xM m x) >>> 52).toNat) (d64 wK2))
    (tab32 T (jX (xM m x) + 1#32))

/-! ## `X = 1 + x` -/

theorem xM_spec (m : Mode) {x : Binary32} (fx : F32.Fin32 x) (h : -1 < F32.val x) :
    Fin64 (xM m x) ∧ (2 : ℝ) ^ (-30 : ℤ) ≤ val (xM m x) ∧ val (xM m x) ≤ 2 ^ (128 : ℤ) ∧
      (|F32.val x| ≤ 1 / 2 ^ 20 → |val (xM m x) - 1| ≤ 1 / 2 ^ 19) ∧
      (1 / 2 ^ 20 ≤ |F32.val x| → 1 / 2 ^ 30 ≤ |val (xM m x) - 1| ∧
        |Real.logb 2 (val (xM m x)) - Real.logb 2 (1 + F32.val x)| ≤
          1 / 2 ^ 53 * |Real.logb 2 (1 + F32.val x)|) := by
  obtain ⟨fe, ve⟩ := extM_spec m fx
  obtain ⟨fn, -, -, vR, vX⟩ := add_one fx h
  have ab := above fx h
  have one : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have e : val (d64 0x3ff0000000000000) + val (extM m x) = 1 + F32.val x := by rw [one.2, ve]
  have p : 0 < 1 + F32.val x := by linarith only [h]
  have xl : F32.val x ≤ 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ) := by
    have m : F32.maxR = 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ) := by
      have := F32.posMax_eq
      unfold F32.maxR
      rw [this]; norm_num
    exact m ▸ (le_abs_self _).trans (F32.abs_val_le_max fx)
  have r : |val (d64 0x3ff0000000000000) + val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [e, abs_of_pos p]
    exact (show 1 + F32.val x ≤ 2 ^ (129 : ℤ) by
      have : (1 : ℝ) + 2 ^ (128 : ℤ) ≤ 2 ^ (129 : ℤ) := by norm_num
      have p104 : (0 : ℝ) ≤ 2 ^ (104 : ℤ) := by positivity
      linarith only [xl, p104, this]).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f, er⟩ := addM_err m one.1 fe r
  have v := (addM_spec m one.1 fe r).2
  change Fin64 (xM m x) at f
  change |val (xM m x) - (val (d64 0x3ff0000000000000) + val (extM m x))| ≤ _ at er
  change val (xM m x) = Model.roundAt fmt (val (d64 0x3ff0000000000000) + val (extM m x)) m at v
  rw [e] at er v
  rw [abs_of_pos p] at er
  -- the range
  have g30 : OnGrid ((2 : ℝ) ^ (-30 : ℤ)) := by
    have := onGrid_of_int 1 (-30) (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul] at this
  have g128 : OnGrid ((2 : ℝ) ^ (128 : ℤ)) := by
    have := onGrid_of_int 1 128 (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul] at this
  have top : 1 + F32.val x ≤ 2 ^ (128 : ℤ) := by
    have : (1 : ℝ) ≤ 2 ^ (104 : ℤ) := by norm_num
    linarith only [xl, this]
  obtain ⟨l1, l2⟩ := roundAtM_between m g30 g128 ab top
  rw [← v] at l1 l2
  have small : |F32.val x| ≤ 1 / 2 ^ 20 → |val (xM m x) - 1| ≤ 1 / 2 ^ 19 := fun s => by
    have s' := abs_le.1 s
    have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
    have hη : (η : ℝ) ≤ 1 / 2 ^ 80 := by
      refine eta_small.trans ?_
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    rw [hu] at er
    have a := abs_le.1 er
    exact abs_le.2 ⟨by linarith only [a.1, s'.1, s'.2, hη], by linarith only [a.2, s'.2, hη]⟩
  refine ⟨f, l1, l2, small, fun big => ?_⟩
  -- exact up to `2^29`
  rcases le_or_gt |F32.val x| (2 ^ 29) with c | c
  · have b20 : (2 : ℝ) ^ (-20 : ℤ) ≤ |F32.val x| := by
      rw [show (2 : ℝ) ^ (-20 : ℤ) = 1 / 2 ^ 20 by norm_num]; exact big
    have ex := vX b20 c
    have g : OnGrid (1 + F32.val x) := ex ▸ onGrid_val fn
    have vx : val (xM m x) = 1 + F32.val x := v.trans (roundAtM_of_onGrid m g)
    refine ⟨?_, ?_⟩
    · rw [vx, add_sub_cancel_left]
      exact (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans big
    · rw [vx, sub_self, abs_zero]; positivity
  · have s : 2 ^ 29 < F32.val x := by
      rcases abs_cases (F32.val x) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at c
      · exact c
      · linarith only [c, h]
    have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
    have hη : 2 * (η : ℝ) ≤ 1 / 2 ^ 80 := by
      have : (η : ℝ) ≤ 1 / 2 ^ 81 := eta_small.trans
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      norm_num at this ⊢
    rw [hu] at er
    have er' : |val (xM m x) - (1 + F32.val x)| ≤ 3 / 2 ^ 53 * (1 + F32.val x) := by
      refine er.trans ?_
      norm_num at hη ⊢
      linarith only [hη, s]
    have a := abs_le.1 er'
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (by linarith only [a.1, s])]
      norm_num at a s ⊢
      linarith only [a.1, s]
    have vp : 0 < val (xM m x) := lt_of_lt_of_le (by positivity) l1
    obtain ⟨d, hd⟩ : ∃ d, d = (val (xM m x) - (1 + F32.val x)) / (1 + F32.val x) := ⟨_, rfl⟩
    have db : |d| ≤ 3 / 2 ^ 53 := by
      rw [hd, abs_div, abs_of_pos p, div_le_iff₀ p]; exact er'
    have d1 : 0 < 1 + d := by
      have := (abs_le.1 db).1
      norm_num at this ⊢
      linarith only [this]
    have split : Real.logb 2 (val (xM m x)) =
        Real.logb 2 (1 + F32.val x) + Real.logb 2 (1 + d) := by
      rw [← Real.logb_mul p.ne' d1.ne', hd]
      congr 1; field_simp; ring
    have l := Mathri.Real.abs_logb2_one_add_le (db.trans (by norm_num))
    have L29 : 29 ≤ Real.logb 2 (1 + F32.val x) :=
      (Real.le_logb_iff_rpow_le (by norm_num) p).2 (by
        rw [show (29 : ℝ) = ((29 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith only [s])
    rw [split, add_sub_cancel_left, abs_of_nonneg (le_trans (by norm_num) L29)]
    norm_num at db ⊢
    linarith only [l, db, L29]

/-! ## `z·R - 1` -/

private theorem grid53 {n : ℤ} {s : ℕ} (hn : |n| < 2 ^ 53) (hs : s ≤ 100) :
    OnGrid ((n : ℝ) / 2 ^ s) := by
  have := onGrid_of_int n (-(s : ℤ)) hn (by omega)
  rwa [zpow_neg, zpow_natCast, ← div_eq_mul_inv] at this

/-- A binary64 in `[1/2, 2)`, split at 29 bits. -/
private theorem split_z {zw : ℕ} (h1 : 1022 * 2 ^ 52 ≤ zw) (h2 : zw < 1024 * 2 ^ 52) :
    ∃ (s : ℕ) (Mh Ml : ℕ), (s = 52 ∨ s = 53) ∧ Mh < 2 ^ 24 ∧ Ml < 2 ^ 29 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (zw - zw % 2 ^ 29) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (zw - zw % 2 ^ 29) : Binary64) = Mh * 2 ^ 29 / 2 ^ s ∧
      val (ExecFloat.Binary.ofNatBits zw : Binary64) = Mh * 2 ^ 29 / 2 ^ s + Ml / 2 ^ s := by
  obtain ⟨F, hF, e⟩ : ∃ F, F < 2 ^ 52 ∧ zw = zw / 2 ^ 52 * 2 ^ 52 + F :=
    ⟨zw % 2 ^ 52, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨E, hE⟩ : ∃ E, E = zw / 2 ^ 52 := ⟨_, rfl⟩
  rw [← hE] at e
  have hE' : E = 1022 ∨ E = 1023 := by omega
  obtain ⟨-, v1⟩ := val_ofNatBits_normal false E F (by omega) (by omega) hF
  obtain ⟨f2, v2⟩ := val_ofNatBits_normal false E (F - F % 2 ^ 29) (by omega) (by omega) (by omega)
  simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at v1 f2 v2
  have e2 : zw - zw % 2 ^ 29 = E * 2 ^ 52 + (F - F % 2 ^ 29) := by omega
  refine ⟨1075 - E, (2 ^ 52 + F) / 2 ^ 29, F % 2 ^ 29, by omega, by omega, by omega,
    by rw [e2]; exact f2, ?_, ?_⟩
  · rw [e2, v2]
    have n : 2 ^ 52 + (F - F % 2 ^ 29) = (2 ^ 52 + F) / 2 ^ 29 * 2 ^ 29 := by omega
    rw [n]; push_cast
    rcases hE' with h | h <;> rw [h] <;> norm_num <;> ring
  · rw [e, v1]
    have n : 2 ^ 52 + F = (2 ^ 52 + F) / 2 ^ 29 * 2 ^ 29 + F % 2 ^ 29 := by omega
    rw [show ((2 ^ 52 + F : ℕ) : ℝ) = (((2 ^ 52 + F) / 2 ^ 29 * 2 ^ 29 + F % 2 ^ 29 : ℕ) : ℝ) from
      congrArg _ n]
    push_cast
    rcases hE' with h | h <;> rw [h] <;> norm_num <;> ring

private theorem le_hi {w : Binary64} (fw : Fin64 w) {w0 : ℝ} (h : |w0| ≤ 1 / 256) :
    Fin64 (clampW w) ∧ |val (clampW w)| ≤ 1 / 256 ∧ |val (clampW w) - w0| ≤ |val w - w0| := by
  have hi : Fin64 (f64w wHi) ∧ val (f64w wHi) = 1 / 256 := by
    have := of_decodes (w := wHi) (q := 1 / 256) (by decide +kernel)
    exact ⟨this.1, by rw [show val (f64w wHi) = _ from this.2]; norm_num⟩
  have lo : Fin64 (f64w wLo) ∧ val (f64w wLo) = -(1 / 256) := by
    have := of_decodes (w := wLo) (q := -(1 / 256)) (by decide +kernel)
    exact ⟨this.1, by rw [show val (f64w wLo) = _ from this.2]; norm_num⟩
  obtain ⟨a, b⟩ := abs_le.1 h
  unfold clampW
  split_ifs with c1 c2
  · rw [lt_iff hi.1 fw, hi.2] at c1
    refine ⟨hi.1, by rw [hi.2, abs_of_pos (by norm_num)], ?_⟩
    rw [hi.2, abs_of_nonneg (by linarith only [b]), abs_of_nonneg (by linarith only [b, c1])]
    linarith only [c1]
  · rw [lt_iff fw lo.1, lo.2] at c2
    refine ⟨lo.1, by rw [lo.2, abs_neg, abs_of_pos (by norm_num)], ?_⟩
    rw [lo.2, abs_of_nonpos (by linarith only [a]), abs_of_nonpos (by linarith only [a, c2])]
    linarith only [c2]
  · rw [lt_iff hi.1 fw, hi.2, not_lt] at c1
    rw [lt_iff fw lo.1, lo.2, not_lt] at c2
    exact ⟨fw, abs_le.2 ⟨c2, c1⟩, le_rfl⟩

/-- `z·R - 1` in the mode `m`, for a row of the table. -/
theorem wzM_spec (nf : Bool) (m : Mode) {zw : ℕ} {R : Binary64} {nr : ℤ}
    (h1 : 1022 * 2 ^ 52 ≤ zw) (h2 : zw < 1024 * 2 ^ 52) (fR : Fin64 R)
    (gr : val R = nr / 2 ^ 28) (r0 : 0 < val R) (r1 : val R ≤ 3 / 2)
    (hw : |val (ExecFloat.Binary.ofNatBits zw : Binary64) * val R - 1| ≤ 1 / 256) :
    let z : Binary64 := ExecFloat.Binary.ofNatBits zw
    Fin64 (wzM nf m z R) ∧ |val (wzM nf m z R)| ≤ 1 / 256 ∧
      |val (wzM nf m z R) - (val z * val R - 1)| ≤
        3 / 2 ^ 53 * |val z * val R - 1| + 1 / 2 ^ 72 := by
  intro z
  obtain ⟨fz, -⟩ := f64_word (a := zw) (by omega) (by omega)
  change Fin64 z at fz
  change |val z * val R - 1| ≤ 1 / 256 at hw
  have fM : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have hη : (η : ℝ) ≤ 1 / 2 ^ 100 := eta_small.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have a0 := abs_nonneg (val z * val R - 1)
  cases nf
  · change Fin64 (fma64M m z R (d64 wM1)) ∧ |val (fma64M m z R (d64 wM1))| ≤ 1 / 256 ∧
      |val (fma64M m z R (d64 wM1)) - (val z * val R - 1)| ≤
        3 / 2 ^ 53 * |val z * val R - 1| + 1 / 2 ^ 72
    have er : val z * val R + val (d64 wM1) = val z * val R - 1 := by rw [fM.2]; ring
    have big : |val z * val R + val (d64 wM1)| ≤ 2 ^ (1023 : ℤ) := by
      rw [er]; exact hw.trans (by norm_num)
    have F : Fin64 (fma64M m z R (d64 wM1)) ∧
        val (fma64M m z R (d64 wM1)) = Model.roundAt fmt (val z * val R - 1) m := by
      rw [← er]
      unfold Fin64 val fma64M ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
      rw [ExecFloat.Binary.toModel_fma]
      exact Model.fma_finite_roundAt fmt_ieee fz fR fM.1 (big.trans big_le_posMax)
    obtain ⟨f, v⟩ := F
    have g1 := onGrid_of_int 1 (-8) (by norm_num) (by norm_num)
    have g2 := onGrid_of_int (-1) (-8) (by norm_num) (by norm_num)
    rw [show ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num] at g1
    rw [show ((-1 : ℤ) : ℝ) * (2 : ℝ) ^ (-8 : ℤ) = -(1 / 256) by norm_num] at g2
    obtain ⟨p1, p2⟩ := abs_le.1 hw
    obtain ⟨b1, b2⟩ := roundAtM_between m g2 g1 p1 p2
    refine ⟨f, by rw [v]; exact abs_le.2 ⟨b1, b2⟩, ?_⟩
    have e := roundAtM_err m (val z * val R - 1)
    rw [← v, hu] at e
    norm_num at e hη ⊢
    linarith only [e, hη, a0]
  obtain ⟨s, Mh, Ml, hs, m1, m2, fh, vh, vs⟩ := split_z h1 h2
  have hzb : ExecFloat.Binary.toNatBits z = zw := bits_lt64 _ (by omega)
  have hm : (BitVec.ofNat 64 zw &&& 0xffffffffe0000000#64).toNat = zw - zw % 2 ^ 29 := by
    have e : BitVec.ofNat 64 zw &&& 0xffffffffe0000000#64 =
        (BitVec.ofNat 64 zw >>> 29) <<< 29 := Mathri.Pow.F64.and_mask (by decide) _
    rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  have ezh : zhX z = ExecFloat.Binary.ofNatBits (zw - zw % 2 ^ 29) := by
    unfold zhX; rw [hzb, hm]
  change Fin64 (clampW (add64M m (add64M m (mul64M m (zhX z) R) (d64 wM1))
    (mul64M m (sub64M m z (zhX z)) R))) ∧
    |val (clampW (add64M m (add64M m (mul64M m (zhX z) R) (d64 wM1))
      (mul64M m (sub64M m z (zhX z)) R)))| ≤ 1 / 256 ∧
    |val (clampW (add64M m (add64M m (mul64M m (zhX z) R) (d64 wM1))
      (mul64M m (sub64M m z (zhX z)) R))) - (val z * val R - 1)| ≤
        3 / 2 ^ 53 * |val z * val R - 1| + 1 / 2 ^ 72
  rw [ezh]
  set zh : Binary64 := ExecFloat.Binary.ofNatBits (zw - zw % 2 ^ 29)
  change val z = _ at vs
  have n0 : 0 < nr := by
    have : (0 : ℝ) < nr := by rw [gr] at r0; linarith only [r0]
    exact_mod_cast this
  have n1 : nr < 2 ^ 29 := by
    have : (nr : ℝ) < 2 ^ 29 := by rw [gr] at r1; linarith only [r1]
    exact_mod_cast this
  have Mh' : (Mh : ℤ) < 2 ^ 24 := by exact_mod_cast m1
  have s1 : 1 ≤ s := by omega
  have ph : |(Mh : ℤ) * nr| < 2 ^ 53 := by
    rw [abs_of_nonneg (by positivity)]
    calc (Mh : ℤ) * nr < 2 ^ 24 * 2 ^ 29 := by
          exact mul_lt_mul'' Mh' n1 (by positivity) n0.le
      _ = 2 ^ 53 := by norm_num
  have dl : val z - val zh = Ml / 2 ^ s := by rw [vs, vh]; ring
  have l24 : (Ml : ℝ) / 2 ^ s ≤ 1 / 2 ^ 23 := by
    have a : (Ml : ℝ) ≤ 2 ^ 29 := by exact_mod_cast m2.le
    rcases hs with h | h <;> rw [h] <;> linarith only [a]
  have l0 : (0 : ℝ) ≤ (Ml : ℝ) / 2 ^ s := by positivity
  -- `z - zh`
  obtain ⟨fl, vl⟩ := subM_exact m fz fh
    (by rw [dl, abs_of_nonneg l0]; exact l24.trans (by norm_num))
    (by
      rw [dl]
      have := grid53 (n := (Ml : ℤ)) (s := s) (by rw [abs_of_nonneg (by positivity)]; omega)
        (by omega)
      rwa [Int.cast_natCast] at this)
  rw [dl] at vl
  change Fin64 (sub64M m z zh) at fl
  change val (sub64M m z zh) = _ at vl
  -- `zh·R`
  have gh : val zh * val R = (((Mh : ℤ) * nr : ℤ) : ℝ) / 2 ^ (s - 1) := by
    rw [vh, gr]; push_cast
    rcases hs with h | h <;> rw [h] <;> norm_num <;> ring
  have zh2 : |val zh * val R| ≤ 4 := by
    have a : (Mh : ℝ) ≤ 2 ^ 24 := by exact_mod_cast m1.le
    have b0 : 0 ≤ val zh := by rw [vh]; positivity
    have b : val zh ≤ 2 := by rw [vh]; rcases hs with h | h <;> rw [h] <;> linarith only [a]
    rw [abs_of_nonneg (mul_nonneg b0 r0.le)]
    exact (mul_le_mul b r1 r0.le (by norm_num)).trans (by norm_num)
  obtain ⟨f1, v1⟩ := mulM_exact m fh fR (zh2.trans (by norm_num))
    (by rw [gh]; exact grid53 ph (by omega))
  change Fin64 (mul64M m zh R) at f1
  change val (mul64M m zh R) = _ at v1
  -- `zh·R - 1`
  have g : val (mul64M m zh R) + val (d64 wM1) =
      (((Mh : ℤ) * nr - 2 ^ (s - 1) : ℤ) : ℝ) / 2 ^ (s - 1) := by
    rw [v1, gh, fM.2, eq_div_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    push_cast; ring
  have bl : |val (sub64M m z zh) * val R| ≤ 1 / 2 ^ 22 := by
    rw [vl, abs_of_nonneg (mul_nonneg l0 r0.le)]
    exact (mul_le_mul l24 r1 r0.le (by norm_num)).trans (by norm_num)
  have sum : val (mul64M m zh R) + val (d64 wM1) + val (sub64M m z zh) * val R =
      val z * val R - 1 := by
    rw [v1, fM.2, vl, show val z = val zh + Ml / 2 ^ s by rw [← dl]; ring]; ring
  have ba : |val (mul64M m zh R) + val (d64 wM1)| ≤ 1 / 128 := by
    have := abs_sub (val (mul64M m zh R) + val (d64 wM1) + val (sub64M m z zh) * val R)
      (val (sub64M m z zh) * val R)
    rw [add_sub_cancel_right, sum] at this
    linarith only [this, hw, bl]
  obtain ⟨f3, v3⟩ := addM_exact m f1 fM.1 (ba.trans (by norm_num)) (by
    rw [g]
    refine grid53 ?_ (by omega)
    have h : |(((Mh : ℤ) * nr - 2 ^ (s - 1) : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [g, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (s - 1)),
        div_le_iff₀ (by positivity)] at ba
      refine ba.trans_lt ?_
      rcases hs with h | h <;> rw [h] <;> norm_num
    rw [← Int.cast_abs] at h; exact_mod_cast h)
  change Fin64 (add64M m (mul64M m zh R) (d64 wM1)) at f3
  change val (add64M m (mul64M m zh R) (d64 wM1)) = _ at v3
  -- `zl·R` and the sum
  obtain ⟨fc, ec, -⟩ := rm_mul m (A := 1 / 2 ^ 23) (B := 3 / 2) fl fR
    (by rw [vl, abs_of_nonneg l0]; exact l24) (by rw [abs_of_pos r0]; exact r1) (by norm_num)
  change Fin64 (mul64M m (sub64M m z zh) R) at fc
  change |val (mul64M m (sub64M m z zh) R) - val (sub64M m z zh) * val R| ≤ _ at ec
  rw [hu] at ec
  have ec' : |val (mul64M m (sub64M m z zh) R) - val (sub64M m z zh) * val R| ≤ 1 / 2 ^ 73 := by
    norm_num at ec bl hη ⊢
    linarith only [ec, bl, hη]
  have s2 : |val (add64M m (mul64M m zh R) (d64 wM1)) + val (mul64M m (sub64M m z zh) R) -
      (val z * val R - 1)| ≤ 1 / 2 ^ 73 := by
    rw [v3, ← sum]
    refine le_of_eq_of_le (congrArg abs ?_) ec'
    ring
  have s3 : |val (add64M m (mul64M m zh R) (d64 wM1)) + val (mul64M m (sub64M m z zh) R)| ≤
      |val z * val R - 1| + 1 / 2 ^ 73 := by
    have := abs_le_of_sub s2
    linarith only [this]
  obtain ⟨fs, es⟩ := addM_err m f3 fc (s3.trans (le_trans (add_le_add hw le_rfl) (by norm_num)))
  change Fin64 (add64M m (add64M m (mul64M m zh R) (d64 wM1)) (mul64M m (sub64M m z zh) R)) at fs
  change |val (add64M m (add64M m (mul64M m zh R) (d64 wM1)) (mul64M m (sub64M m z zh) R)) -
    _| ≤ _ at es
  rw [hu] at es
  obtain ⟨c1, c2, c3⟩ := le_hi fs hw
  refine ⟨c1, c2, c3.trans ?_⟩
  have t := abs_sub_le (val (add64M m (add64M m (mul64M m zh R) (d64 wM1))
      (mul64M m (sub64M m z zh) R)))
    (val (add64M m (mul64M m zh R) (d64 wM1)) + val (mul64M m (sub64M m z zh) R))
    (val z * val R - 1)
  norm_num at es s2 s3 t hη ⊢
  linarith only [es, s2, s3, t, hη, a0]

end Mathri.Compoundn.F32.Any
