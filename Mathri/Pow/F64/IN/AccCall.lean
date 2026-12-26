/-
The interval accurate path as the core calls it (`pcAcInW` around the word program `paAccInIR` and
the exact check `pxvIR`) encloses `x^y` strictly on its domain where it does not fail, with no
axiom (`pcAcIn_in`), and does not fail for `y` an integer from `-180` to `13113` or `|y| > 2^53`
(`pcAcIn_nf`, on the axioms `Mathri.TMD.pow_in_tmd` and `Mathri.TMD.pown_in_tmd`).

* `pcAccF_eqIn`: the program's word is `paAccIn`'s (`PPre` as for `pow_cr`, `Mathri.Pow.pcAccF_eq`);
* `pcAcIn_word`: `paOutIn_spec` and `paOutIn_near` on `paAcc_nearW`'s bound;
* `pcAcIn_in`: a word with the top bit set passes the exact check only where `x^y` is its binary64
  (`pxv_sound`);
* `pcAcIn_nf`: there the binary64 is `x^y` (`pow_in_mid`), which passes the check (`pxv_complete`);
* `PaInRef`, `pcAcIn_in_ref`, `pcAcIn_nf_ref`: the same for a word program that runs `paAccInIR`
  unless it encloses `x^y` itself (the double-double mid path, `Mathri.Pow.paMidAccIR`).
-/
module

public import Mathri.Pow.F64.IN.Fn
public import Mathri.Pow.F64.CR.AccCall
public import Mathri.Pow.F64.IN.AccOut
import Mathri.Pow.F64.IN.TMD
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.IN.ExactSound
import Mathri.Pow.F64.IN.ExactMid
import Mathri.Pow.F64.CR.ExactSpec
import Mathri.Pow.F64.ZpowFar
import Mathri.Pow.F64.BigN
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats
open Mathri.IR.Lin (ow ow_toNat)

set_option maxRecDepth 100000 in
/-- **The interval accurate path's word program** computes `paAccIn` on the domain of the accurate
path. -/
theorem pcAccF_eqIn (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    pcAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) (word64 y) =
      ow (paAccIn D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y)) := by
  have hW : (pcWW ax).toNat = l64AccW (ofW64 ax) := pcWW_toNat ax
  have hb : (word64 y).toNat = ExecFloat.Binary.toNatBits y := ux_toNatD y
  have hYw : ((word64 y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat =
      paYw (ExecFloat.Binary.toNatBits y) := by
    rw [BitVec.toNat_or, BitVec.toNat_and, hb, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl, paYw]
    have hm : ExecFloat.Binary.toNatBits y % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    generalize ExecFloat.Binary.toNatBits y % 2 ^ 52 = m at hm ⊢
    rw [Nat.or_comm, show 2 ^ 52 + m = 2 ^ 52 * 1 + m by ring, Nat.two_pow_add_eq_or_of_lt hm 1,
      Nat.mul_one]
  have hEw : (word64 y >>> 52).toNat = paEw (ExecFloat.Binary.toNatBits y) := by
    rw [BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow]; rfl
  have hP : PPre D (pcWW ax).toNat ((word64 y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat
      (word64 y >>> 52).toNat := by
    obtain ⟨h1, h2, h3⟩ := paYE_of_word fy hbe1 hbe2
    rw [hW, hYw, hEw]
    refine ⟨by rw [hRn]; exact (l64AccLin_pre hI hDL hx hpos).1,
      by unfold paEw; have := toNatBits_lt64 y; omega, by unfold paEw; exact hbe1, h1, ?_⟩
    exact (paToff_err h1 h2 h3 hyL (paLog_err hI hDL hD hRn hx hpos)).2
  have h := paAccInIR_eval pool hLin (Γ := [.u64, .u64, .u64])
    (.cons (pcWW ax) (.cons ((word64 y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
      (.cons (word64 y >>> 52) .nil)))
    (Lin.word_cons_zero _ _) (by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero]) hP
  unfold pcAccF
  rw [h, hW, hYw, hEw]
  rfl

/-- What the interval core needs of the accurate path: on `953 ≤ be(y) ≤ 1086` and
`|y·log2 x| ≤ 1100`, its word encloses `x^y` where it does not fail. -/
def PcAcInOK (acW : BitVec 64 → Binary64 → BitVec 64)
    (acF : BitVec 64 → Binary64 → Bool) : Prop :=
  ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
    953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 →
    ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086 →
    |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100 → acF ax y = false →
    InN64 (acW ax y).toNat (val (ofW64 ax) ^ val y)

/-- `z`'s word: `aw` without its top bit. -/
private theorem pxvL_toNat {aw : BitVec 64} (h : 2 ^ 63 ≤ aw.toNat) :
    (pxvL aw).toNat = aw.toNat - 2 ^ 63 := by
  unfold pxvL
  rw [and_lo64]
  have := aw.isLt
  omega

set_option maxRecDepth 100000 in
/-- **What the accurate path's word says**, with no axiom: below `2^63` an enclosure of `x^y`,
else the word of a finite binary64 `z` (`pxvL`) within `2^-248·x^y` of `x^y`. -/
theorem pcAcIn_word (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    let aw := pcAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) (word64 y)
    (aw.toNat < 2 ^ 63 → InN64 aw.toNat (val (ofW64 ax) ^ val y)) ∧
      (2 ^ 63 ≤ aw.toNat → (pxvL aw).toNat < 0x7ff0000000000000 ∧
          aw.toNat = (pxvL aw).toNat + 2 ^ 63 ∧
        |val (ofW64 ax) ^ val y - val (ofW64 (pxvL aw))| < val (ofW64 ax) ^ val y / 2 ^ 248) := by
  intro aw
  have hA : aw = ow (paAccIn D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y)) :=
    pcAccF_eqIn pool hI hDL hD hRn hLin hx hpos fy hbe1 hbe2 hyL
  obtain ⟨hR, hs⟩ := paAcc_nearW hI hDL hD hRn hx hpos fy hbe1 hbe2 hyL
  have hlt : paAccIn D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y) < 2 ^ 64 := by
    unfold paAccIn paAccInYE
    simp only
    by_cases hc : 3072 ≤ paT D (l64AccW (ofW64 ax)) (paYw (ExecFloat.Binary.toNatBits y))
        (paEw (ExecFloat.Binary.toNatBits y)) / 2 ^ 256
    · unfold paOutIn; rw [ite_eq_left hc]; norm_num
    · exact paOutIn_lt64 (by omega) (by omega)
  have hw : aw.toNat = paAccIn D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y) := by
    rw [hA, ow_toNat hlt]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hw] at h ⊢
    exact (paOutIn_spec hR hs).1 h
  · have hL := pxvL_toNat h
    rw [hw] at h hL
    obtain ⟨n1, n2⟩ := paOutIn_near hR hs h
    refine ⟨by rw [hL]; exact n1, by rw [hw, hL]; omega, ?_⟩
    rw [show ofW64 (pxvL aw) = ExecFloat.Binary.ofNatBits (pxvL aw).toNat from rfl, hL]
    exact n2

/-- **The interval accurate path encloses `x^y`** where it does not fail, with no axiom: a word
with the top bit set passes the exact check only where `x^y` is that binary64 (`pxv_sound`). -/
theorem pcAcIn_in (pool : ℕ → Binary32) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) :
    PcAcInOK (pcAcInW pool (paAccInIR D [.u64, .u64, .u64]))
      (pcAcInFails pool (paAccInIR D [.u64, .u64, .u64])) := by
  intro ax y hx hpos fy hbe1 hbe2 hyL hf
  obtain ⟨w1, w2⟩ := pcAcIn_word pool hI hDL hD hRn hLin hx hpos fy hbe1 hbe2 hyL
  unfold pcAcInFails pcAcInMF at hf
  unfold pcAcInW pcAcInM
  generalize pcAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) (word64 y) = aw at w1 w2 hf ⊢
  have e63 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  by_cases h : 2 ^ 63 ≤ aw.toNat
  · have ht : decide ((0x7fffffffffffffff#64).toNat < aw.toNat) = true := by
      rw [e63]; exact decide_eq_true (by omega)
    rw [ht, Bool.true_and, Bool.not_eq_false'] at hf
    rw [ht, ite_eq_left rfl, hf, ite_eq_left rfl]
    obtain ⟨l1, l2, -⟩ := w2 h
    rw [l2]
    exact inN_exact l1 (pxv_sound hx hpos fy (fin_of_word l1) hf).symm
  · have ht : decide ((0x7fffffffffffffff#64).toNat < aw.toNat) = false := by
      rw [e63]; exact decide_eq_false (by omega)
    rw [ht]
    exact w1 (by omega)

/-- **No finite binary64 lies within `2^-248·x^n` of `x^n`** for a 64-bit `n` with `|n| > 2^53` and
`x ≠ 1`: by the axiom `Mathri.TMD.pown_in_tmd` where `x^n` is in its range, which holds near a positive
binary64. -/
theorem pow_big_val {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) (h1 : val x ≠ 1)
    {n : ℤ} (hn : 2 ^ 53 < |n|) (hn1 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63) {z : Binary64} (hz : Fin64 z) :
    ¬ |val x ^ n - val z| < val x ^ n / 2 ^ 248 := by
  intro h
  have hs : 0 < val x ^ n := zpow_pos hpos _
  have hz0 : 0 < val z := by
    have q : val x ^ n / 2 ^ 248 ≤ val x ^ n := div_le_self hs.le (by norm_num)
    linarith only [(abs_lt.1 h).2, q]
  obtain ⟨hzv, -⟩ := px_word z hz
  rw [abs_of_pos hz0] at hzv
  have hw := word_fin hz
  have hr : (2 : ℝ) ^ (-1075 : ℤ) ≤ val z ∧ val z ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    have hM : pxMn (ExecFloat.Binary.toNatBits z) < 2 ^ 53 := by unfold pxMn; split_ifs <;> omega
    have hE : pxEn (ExecFloat.Binary.toNatBits z) ≤ 2046 := by unfold pxEn; split_ifs <;> omega
    have hM0 : pxMn (ExecFloat.Binary.toNatBits z) ≠ 0 := fun h0 => by
      rw [h0, Nat.cast_zero, zero_mul] at hzv; exact hz0.ne' hzv
    rw [hzv]
    generalize pxMn (ExecFloat.Binary.toNatBits z) = M at hM hM0
    generalize pxEn (ExecFloat.Binary.toNatBits z) = e at hE
    constructor
    · calc (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ ((e : ℤ) - 1075) := zpow_le_zpow_right₀ one_le_two (by omega)
        _ ≤ M * (2 : ℝ) ^ ((e : ℤ) - 1075) := le_mul_of_one_le_left (zpow_pos two_pos _).le
            (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM0)
    · calc M * (2 : ℝ) ^ ((e : ℤ) - 1075) ≤ 2 ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) :=
            mul_le_mul (by exact_mod_cast hM.le) (zpow_le_zpow_right₀ one_le_two (by omega))
              (zpow_pos two_pos _).le (zpow_pos two_pos _).le
        _ = 2 ^ (1024 : ℤ) := (zpow_add₀ two_ne_zero 53 971).symm
  obtain ⟨r1, r2⟩ := pow_near_range hpos hr.1 hr.2 h
  exact absurd h (not_lt.2 (Mathri.TMD.pown_in_tmd x hx hpos h1 _ hn hn1 hn2 r1 r2 z hz))

/-- A binary64 within `2^-248·x^y` of `x^y` is `x^y`, for `y` in `PowNFy`: by `zpow_far54` for
`-3 ≤ y ≤ 4`, by the axioms otherwise. -/
theorem pow_in_mid {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {y : ℝ} (hy : OnGrid y)
    (hyN : PowNFy y)
    (hyL : |y * Real.logb 2 (val x)| ≤ 1100) {z : Binary64} (hz : Fin64 z)
    (hnear : |val x ^ y - val z| < val x ^ y / 2 ^ 248) : val x ^ y = val z := by
  wlog hs1 : val x ≠ 1 ∨ y = 1 generalizing y
  · -- `1^y = 1^1`
    have e : val x = 1 := not_not.1 (not_or.1 hs1).1
    have := @this 1 ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
      (.inl ⟨1, by norm_num, by norm_num, by norm_num⟩) (by rw [e]; norm_num)
      (by rw [e, Real.one_rpow] at hnear ⊢; exact hnear) (.inr rfl)
    rw [e, Real.one_rpow] at this ⊢; exact this
  rcases hyN with ⟨n, rfl, h1, h2⟩ | hbig
  swap
  · have h1 : val x ≠ 1 := hs1.resolve_right fun h => by rw [h] at hbig; norm_num at hbig
    obtain ⟨n, rfl⟩ := big_int hy hbig
    rw [Real.rpow_intCast] at hnear
    have hb := big_lt (onGrid_val hx) hpos h1 hyL
    rw [← Int.cast_abs] at hb hbig
    have hb' : |n| < 2 ^ 63 := by exact_mod_cast hb
    obtain ⟨b1, b2⟩ := abs_lt.1 hb'
    exact absurd hnear (pow_big_val hx hpos h1 (by exact_mod_cast hbig) b1.le b2 hz)
  clear hs1
  rw [Real.rpow_intCast] at hnear ⊢
  by_cases hs : -3 ≤ n ∧ n ≤ 4
  · obtain ⟨hzv, -⟩ := px_word z hz
    have hM : pxMn (ExecFloat.Binary.toNatBits z) < 2 ^ 53 := by unfold pxMn; split_ifs <;> omega
    have hQ : |((pxMn (ExecFloat.Binary.toNatBits z) : ℕ) : ℤ)| < 2 ^ 54 := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show _ < 2 ^ 54 by omega)
    have hQ' : |(-((pxMn (ExecFloat.Binary.toNatBits z) : ℕ) : ℤ))| < 2 ^ 54 := by
      rwa [abs_neg]
    rcases (abs_eq (by positivity)).1 hzv with e | e
    · rw [e] at hnear ⊢
      have := zpow_far54 (onGrid_val hx) hpos hs.1 hs.2 hQ
        (f := (pxEn (ExecFloat.Binary.toNatBits z) : ℤ) - 1075) (by push_cast; exact hnear)
      rw [this]; push_cast; rfl
    · rw [e] at hnear ⊢
      have := zpow_far54 (onGrid_val hx) hpos hs.1 hs.2 hQ'
        (f := (pxEn (ExecFloat.Binary.toNatBits z) : ℤ) - 1075) (by push_cast; rwa [neg_mul])
      rw [this]; push_cast; ring
  · exact Mathri.TMD.pow_in_tmd x hx hpos n (by omega) hyL z hz hnear

/-- **The interval accurate path does not fail** on its domain for `y` in `PowNFy`: the binary64
it names is then `x^y` (`pow_in_mid`), which the exact check takes (`pxv_complete`). -/
theorem pcAcIn_nf (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hyN : PowNFy (val y))
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    pcAcInFails pool (paAccInIR D [.u64, .u64, .u64]) ax y = false := by
  obtain ⟨-, w2⟩ := pcAcIn_word pool hI hDL hD hRn hLin hx hpos fy hbe1 hbe2 hyL
  unfold pcAcInFails pcAcInMF
  generalize pcAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) (word64 y) = aw at w2 ⊢
  have e63 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  by_cases h : 2 ^ 63 ≤ aw.toNat
  · obtain ⟨l1, -, l3⟩ := w2 h
    have hz := fin_of_word l1
    have heq := pow_in_mid hx hpos (onGrid_val fy) hyN hyL hz l3
    have hy0 : val y ≠ 0 := fun h0 => by
      have := word_zero fy h0
      have := toNatBits_lt64 y
      omega
    rw [pxv_complete hx hpos fy hy0 hz heq]
    simp
  · rw [e63]
    simp only [Bool.and_eq_false_iff]
    exact .inl (decide_eq_false (by omega))

/-- `acc` is the interval accurate path `paAccInIR D` unless it encloses `x^y` itself, below
`2^63`. -/
def PaInRef (pool : ℕ → Binary32) (D : PAccData) (acc : Exp [.u64, .u64, .u64] .u64) : Prop :=
  ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
    pcAccF pool acc (pcWW ax) (word64 y) =
        pcAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) (word64 y) ∨
      ((pcAccF pool acc (pcWW ax) (word64 y)).toNat < 2 ^ 63 ∧
        InN64 (pcAccF pool acc (pcWW ax) (word64 y)).toNat (val (ofW64 ax) ^ val y))

/-- A word below `2^63` passes `pcAcInM` as it is. -/
private theorem pcAcInM_low {aw ax : BitVec 64} {y : Binary64} (h : aw.toNat < 2 ^ 63) :
    pcAcInM aw ax y = aw ∧ pcAcInMF aw ax y = false := by
  have ht : decide ((0x7fffffffffffffff#64).toNat < aw.toNat) = false := by
    rw [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
    exact decide_eq_false (by omega)
  unfold pcAcInM pcAcInMF
  simp only [ht, Bool.false_eq_true, ite_false, Bool.false_and, and_self]

/-- `pcAcIn_in` for any accurate path of `PaInRef`. -/
theorem pcAcIn_in_ref (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {acc : Exp [.u64, .u64, .u64] .u64} (href : PaInRef pool D acc) :
    PcAcInOK (pcAcInW pool acc) (pcAcInFails pool acc) := by
  intro ax y hx hpos fy hbe1 hbe2 hyL hf
  rcases href ax y hx hpos fy with h | ⟨hlt, hin⟩
  · have e1 : pcAcInW pool acc ax y = pcAcInW pool (paAccInIR D [.u64, .u64, .u64]) ax y := by
      unfold pcAcInW; rw [h]
    have e2 : pcAcInFails pool acc ax y =
        pcAcInFails pool (paAccInIR D [.u64, .u64, .u64]) ax y := by
      unfold pcAcInFails; rw [h]
    rw [e1]; rw [e2] at hf
    exact pcAcIn_in pool hI hDL hD hRn hLin ax y hx hpos fy hbe1 hbe2 hyL hf
  · have e : pcAcInW pool acc ax y = pcAccF pool acc (pcWW ax) (word64 y) := by
      unfold pcAcInW; exact (pcAcInM_low hlt).1
    rw [e]; exact hin

/-- `pcAcIn_nf` for any accurate path of `PaInRef`. -/
theorem pcAcIn_nf_ref (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {acc : Exp [.u64, .u64, .u64] .u64} (href : PaInRef pool D acc)
    {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (fy : Fin64 y) (hyN : PowNFy (val y))
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    pcAcInFails pool acc ax y = false := by
  rcases href ax y hx hpos fy with h | ⟨hlt, -⟩
  · have e : pcAcInFails pool acc ax y =
        pcAcInFails pool (paAccInIR D [.u64, .u64, .u64]) ax y := by
      unfold pcAcInFails; rw [h]
    rw [e]
    exact pcAcIn_nf pool hI hDL hD hRn hLin hx hpos fy hyN hbe1 hbe2 hyL
  · exact (pcAcInM_low hlt).2

end Mathri.Pow
