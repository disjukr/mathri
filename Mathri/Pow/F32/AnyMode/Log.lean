/-
`log2 x` in any rounding mode `m`, for the powers that run in the caller's mode: the reduction and
the table of `Mathri.Pow.F32.CR.Fma.FastRed` (`z`, the table entry and `k` come from the words; `w =
z·R - 1` is exact), and its polynomial (`Poly`),

    g = fma(w², Q(w), fma(w, C1, kt)),  |g - log2 x| ≤ 200·2^-53·|log2 x|   (`logM_spec`)

or, for `nf`, a product and a sum for each `fma`.
-/
module

public import Mathri.Pow.F32.FastRed
public import Mathri.F64.Mode
public import Mathri.IR.Mode
public import Mathri.Pow.F32.AnyMode.Poly
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.F64 Mathri.Pow.F32.Fast FloatLib.Floats
    FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Log2 (wAdd wOff l64TabOK l2TabP_spec l2EntryG_spec f64_word)

set_option exponentiation.threshold 2000

/-! ## The words of the reduction -/

/-- `x` as a binary64 word. -/
def ixF (x : Binary32) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x))

/-- `z = 2^-k·x`. -/
def zF (x : Binary32) : Binary64 := ExecFloat.Binary.ofNatBits
  (ixF x - ((ixF x + wAdd) &&& 0xfff0000000000000#64) + 0x4000000000000000#64).toNat

/-- The place of the table's row. -/
def jF (x : Binary32) : BitVec 32 := (((wordOf x + 0x00ccaaaa#32) >>> 16) &&& 127#32) <<< 1

/-- `1.5·2^52 + k`, with the offset of `wK`. -/
def kF (x : Binary32) : Binary64 := ExecFloat.Binary.ofNatBits
  (0x4338000000000000#64 + ((wordOf x + 0x00ccaaaa#32) >>> 23).setWidth 64).toNat

/-- `w` in the mode `m`. -/
def wM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  maM nf m (zF x) (tab32 T (jF x)) (d64 wM1)

/-- `kt` in the mode `m`. -/
def ktM (m : Mode) (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  add64M m (sub64M m (kF x) (d64 wK)) (tab32 T (jF x + 1#32))

/-! ## The reduction -/

private theorem k_word {n : ℕ} (h : n < 512) :
    Fin64 (ExecFloat.Binary.ofNatBits (4843621399236968448 + n) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (4843621399236968448 + n) : Binary64) =
        6755399441055744 + n := by
  have := val_ofNatBits_normal false 1075 (2251799813685248 + n) (by norm_num) (by norm_num)
    (by omega)
  simp only [Bool.false_eq_true, ite_false, zero_add] at this
  rw [show 1075 * 2 ^ 52 + (2251799813685248 + n) = 4843621399236968448 + n by ring] at this
  refine ⟨this.1, this.2.trans ?_⟩
  norm_num; ring

private theorem fmaM_spec' (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (hc : Fin64 c) (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (fma64M m a b c) ∧ val (fma64M m a b c) = Model.roundAt fmt (val a * val b + val c) m :=
      by
  unfold Fin64 val fma64M ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

variable {R Lh Ll : List (BitVec 64)}

set_option maxRecDepth 8000 in
/-- **The reduction in any mode.** -/
theorem redM_spec (nf : Bool) (m : Mode) (hT : l64TabOK R Lh Ll = true) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23)
    (hx1 : F32.val x ≠ 1) :
    InM (Real.logb 2 (F32.val x)) (wM nf m (fkTab R Lh Ll) x) (ktM m (fkTab R Lh Ll) x) := by
  have I := fkIn_spec hT h1 h2 hx1
  obtain ⟨-, -, -, hrow⟩ := l2TabP_spec hT
  obtain ⟨q, j, zw, q1, q2, hj, z1, z2, z3, hk, hi, hzw, -⟩ := red_word h1 h2
  obtain ⟨r, lh, ll, fR, vR, -, -, -, -, H⟩ := hrow j hj
  obtain ⟨-, -, -, -, ⟨nr, gr⟩, -, -, -, w1, -, -, -⟩ := l2EntryG_spec H
  have hoff : wOff = 4604484950273206955 := rfl
  obtain ⟨fz, vz⟩ := f64_word (a := zw) (by omega) (by omega)
  obtain ⟨nz, gz⟩ := z_grid (zw := zw) (by omega) z3
  obtain ⟨hlen, tR, -⟩ := fkTab_get (R := R) (Lh := Lh) (Ll := Ll) hj
  obtain ⟨fk, vk⟩ := k_word (n := q - 896) (by omega)
  have i1 : (BitVec.ofNat 32 j <<< 1).toNat = 2 * j := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have i2 : (BitVec.ofNat 32 j <<< 1 + 1#32).toNat = 2 * j + 1 := by
    rw [BitVec.toNat_add, i1, show (1#32).toNat = 1 from rfl]; omega
  have ez : zF x = ExecFloat.Binary.ofNatBits zw := by
    unfold zF ixF; simp only [ext_word h1 h2, hzw]
  have ej : jF x = BitVec.ofNat 32 j <<< 1 := by unfold jF; rw [hi]
  have ek : kF x = ExecFloat.Binary.ofNatBits (4843621399236968448 + (q - 896)) := by
    unfold kF; rw [hk]
  have eR : tab32 (fkTab R Lh Ll) (jF x) = wd R j := by
    rw [ej, tab32_get hlen i1 (by omega)]; unfold wd; rw [tR]
  have eT : tab32 (fkTab R Lh Ll) (jF x + 1#32) = wd Lh j + wd Ll j := by
    rw [ej, tab32_get hlen i2 (by omega), wd_sum hj]
  -- the program in round-to-nearest
  have n1 : (fkIn (fkTab R Lh Ll) x).1 = ExecFloat.Binary.fma (zF x)
      (tab32 (fkTab R Lh Ll) (jF x)) (d64 wM1) := rfl
  have n2 : (fkIn (fkTab R Lh Ll) x).2 = (kF x - d64 wK) + tab32 (fkTab R Lh Ll) (jF x + 1#32) :=
    rfl
  rw [eR, ez] at n1
  rw [eT, ek] at n2
  unfold wM ktM
  rw [eR, eT, ez, ek]
  set z : Binary64 := ExecFloat.Binary.ofNatBits zw with hzd
  set K : Binary64 := ExecFloat.Binary.ofNatBits (4843621399236968448 + (q - 896))
  have fR' : Fin64 (wd R j) := fR
  have vR' : val (wd R j) = r := vR
  clear fR vR hrow
  have d1 : (Mathri.Log2.zLo j : ℝ) ≤ val z := by
    rw [vz, Mathri.Log2.zLo, ← Mathri.Log2.wordAbs_eq]
    rcases Nat.lt_or_eq_of_le z1 with g | g
    · exact (F64.wordAbs_lt (by omega) g).le
    · rw [g]
  have d2 : val z ≤ (Mathri.Log2.zHi j : ℝ) := by
    rw [vz, Mathri.Log2.zHi, ← Mathri.Log2.wordAbs_eq]
    exact (F64.wordAbs_lt (by omega) z2).le
  have hw := w1 _ d1 d2
  obtain ⟨fM, vM⟩ := dec (w := wM1) (q := -1) (by decide +kernel)
  push_cast at vM
  -- `w` is exact
  have er : val z * val (wd R j) + val (d64 wM1) = val z * r - 1 := by rw [vM, vR']; ring
  have gw : val z * r - 1 = ((nz * nr - 2 ^ 52 : ℤ) : ℝ) / 2 ^ 52 := by
    rw [vz, gz, gr]; push_cast; ring
  have gz2 : OnGrid (val z * r - 1) := by
    have hb : |nz * nr - 2 ^ 52| < 2 ^ 53 := by
      have hw' := hw
      rw [gw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52),
        div_le_iff₀ (by positivity)] at hw'
      have : |((nz * nr - 2 ^ 52 : ℤ) : ℝ)| < 2 ^ 53 := hw'.trans_lt (by norm_num)
      rw [← Int.cast_abs] at this; exact_mod_cast this
    have := onGrid_of_int _ (-52) hb (by norm_num)
    rw [gw]
    rwa [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num, ← mul_div_assoc, mul_one] at this
  have hwb : |val z * r - 1| ≤ 2 ^ (1023 : ℤ) := hw.trans (by norm_num)
  have W : Fin64 (maM nf m z (wd R j) (d64 wM1)) ∧
      val (maM nf m z (wd R j) (d64 wM1)) = val z * r - 1 := by
    cases nf
    · obtain ⟨f, v⟩ := fmaM_spec' m fz fR' fM (by rw [er]; exact hwb)
      refine ⟨f, v.trans ?_⟩
      rw [er, roundAtM_of_onGrid m gz2]
    · have gp : OnGrid (val z * val (wd R j)) := by
        have hb : |nz * nr| < 2 ^ 53 := by
          have e : val z * r = ((nz * nr : ℤ) : ℝ) / 2 ^ 52 := by rw [vz, gz, gr]; push_cast; ring
          have a := abs_le_of_sub (y := (1 : ℝ)) hw
          rw [abs_one, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52),
            div_le_iff₀ (by positivity)] at a
          have : |((nz * nr : ℤ) : ℝ)| < 2 ^ 53 := a.trans_lt (by norm_num)
          rw [← Int.cast_abs] at this; exact_mod_cast this
        have := onGrid_of_int _ (-52) hb (by norm_num)
        have e : val z * val (wd R j) = ((nz * nr : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
          rw [vR', vz, gz, gr, show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]; push_cast; ring
        rwa [e]
      have pb : |val z * val (wd R j)| ≤ 2 ^ (1023 : ℤ) := by
        rw [vR']
        have a := abs_le_of_sub (y := (1 : ℝ)) hw
        rw [abs_one] at a
        exact a.trans (by norm_num)
      obtain ⟨fp, vp⟩ := mulM_exact m fz fR' pb gp
      obtain ⟨f, v⟩ := addM_exact m fp fM (by rw [vp, er]; exact hwb) (by rw [vp, er]; exact gz2)
      exact ⟨f, v.trans (by rw [vp, er])⟩
  -- `w` of the round-to-nearest program is the same
  have vn : val (fkIn (fkTab R Lh Ll) x).1 = val z * r - 1 := by
    have fn := I.fw
    rw [n1] at fn ⊢
    rw [fma_exact fn (by rw [er]; exact gz2), er]
  obtain ⟨fW, vW⟩ := W
  have vW' : val (maM nf m z (wd R j) (d64 wM1)) = val (fkIn (fkTab R Lh Ll) x).1 :=
    vW.trans vn.symm
  -- `k`
  obtain ⟨k, hkd⟩ : ∃ k : ℤ, k = (q : ℤ) - 1024 := ⟨_, rfl⟩
  have hk128 : |k| ≤ 128 := by rw [abs_le]; constructor <;> omega
  obtain ⟨fC, vC⟩ := dec (w := wK) (q := 6755399441055872) (by decide +kernel)
  push_cast at vC
  have eK : val K - val (d64 wK) = k := by rw [vk, vC, hkd, Nat.cast_sub q1]; push_cast; ring
  have gk : OnGrid (k : ℝ) := by
    have := onGrid_of_int k 0 (hk128.trans_lt (by norm_num)) (by norm_num)
    rwa [zpow_zero, mul_one] at this
  have hkr : |(k : ℝ)| ≤ 128 := by rw [← Int.cast_abs]; exact_mod_cast hk128
  obtain ⟨fA, vA⟩ := subM_exact m fk fC (by rw [eK]; exact hkr.trans (by norm_num))
    (by rw [eK]; exact gk)
  rw [eK] at vA
  have fAn := sub_fin fk fC (by rw [eK]; exact hkr.trans (by norm_num))
  have vAn : val (K - d64 wK) = k := by rw [sub_exact fAn (by rw [eK]; exact gk), eK]
  -- `kt`
  set T : Binary64 := wd Lh j + wd Ll j
  set Am := sub64M m K (d64 wK)
  set An := K - d64 wK
  have ktn := I.fk
  have fT : Fin64 T ∧ |val T| ≤ 1 := by
    obtain ⟨-, -, -, hrow⟩ := l2TabP_spec hT
    obtain ⟨r', lh', ll', -, -, fh, vh, fl, vl, H'⟩ := hrow j hj
    obtain ⟨-, -, -, -, -, -, l1, l2, -, -, -, -⟩ := l2EntryG_spec H'
    push_cast at l2
    have fh' : Fin64 (wd Lh j) := fh
    have vh' : val (wd Lh j) = lh' := vh
    have fl' : Fin64 (wd Ll j) := fl
    have vl' : val (wd Ll j) = ll' := vl
    obtain ⟨f, e, -⟩ := rn_add (A := 52 / 100) (B := 1 / 2 ^ 43) fh' fl' (by rw [vh']; exact l1)
      (by rw [vl']; exact l2) (by norm_num)
    have e := weaken_η e
    rw [vh', vl'] at e
    refine ⟨f, ?_⟩
    have a := abs_le_of_sub e
    have s : |(lh' : ℝ) + ll'| ≤ 53 / 100 := (abs_add_le _ _).trans (by linarith only [l1, l2])
    linarith only [a, s]
  obtain ⟨fT, bT⟩ := fT
  have hs : |(k : ℝ) + val T| ≤ 129 := (abs_add_le _ _).trans (by linarith only [hkr, bT])
  obtain ⟨fm, em⟩ := addM_err m fA fT (by rw [vA]; exact hs.trans (by norm_num))
  rw [vA] at em
  rw [n2] at ktn
  have en : |val (An + T) - ((k : ℝ) + val T)| ≤ u * |(k : ℝ) + val T| + η := by
    obtain ⟨-, e, -⟩ := rn_add (A := 128) (B := 1) fAn fT (by rw [vAn]; exact hkr) bT (by norm_num)
    rwa [vAn] at e
  have en' : |val (add64M m Am T) - val (An + T)| ≤ 3 * u * |(k : ℝ) + val T| + 3 * η := by
    by_cases h0 : k = 0
    · have e : val Am + val T = val T := by rw [vA, h0, Int.cast_zero, zero_add]
      have e' : val An + val T = val T := by rw [vAn, h0, Int.cast_zero, zero_add]
      have g : OnGrid (val T) := onGrid_val fT
      rw [(addM_exact m fA fT (by rw [e]; exact bT.trans (by norm_num)) (by rw [e]; exact g)).2,
        add_exact ktn (by rw [e']; exact g), e, e', sub_self, abs_zero]
      have : (0 : ℝ) ≤ u := by unfold u; positivity
      have : (0 : ℝ) ≤ η := by unfold η; positivity
      positivity
    · have t := abs_sub_le (val (add64M m Am T)) ((k : ℝ) + val T) (val (An + T))
      rw [abs_sub_comm ((k : ℝ) + val T)] at t
      linarith only [t, em, en]
  have wn : val (fkIn (fkTab R Lh Ll) x).1 = val (maM nf m z (wd R j) (d64 wM1)) := vW'.symm
  have kn : (fkIn (fkTab R Lh Ll) x).2 = An + T := n2
  have E := I.err
  have kL := I.kL
  have wL := I.wL
  have hw256 := I.hw
  rw [wn] at E wL hw256
  rw [kn] at E kL
  have L128 := log_le128 h1 h2
  have L0 := I.L0
  refine ⟨fW, fm, hw256, wL, L0, L128, ?_⟩
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have e0 : η ≤ 1 / 2 ^ 80 * |Real.logb 2 (F32.val x)| := by
    have e9 := eta_small
    have l9 := mul_le_mul_of_nonneg_left L0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 80)
    norm_num at l9 ⊢
    linarith only [e9, l9]
  have l0 := abs_nonneg (Real.logb 2 (F32.val x))
  have ks : |(k : ℝ) + val T| ≤ 301 / 100 * |Real.logb 2 (F32.val x)| := by
    have a := abs_add_le (val (An + T)) (((k : ℝ) + val T) - val (An + T))
    rw [add_sub_cancel, abs_sub_comm] at a
    rw [hu] at en
    have := abs_nonneg ((k : ℝ) + val T)
    linarith only [a, en, kL, l0, this, e0]
  have t := abs_add_le (val (add64M m Am T) - val (An + T))
    (val (An + T) + Real.logb 2 (1 + val (maM nf m z (wd R j) (d64 wM1))) -
      Real.logb 2 (F32.val x))
  rw [show val (add64M m Am T) - val (An + T) + (val (An + T) +
    Real.logb 2 (1 + val (maM nf m z (wd R j) (d64 wM1))) - Real.logb 2 (F32.val x)) =
    val (add64M m Am T) + Real.logb 2 (1 + val (maM nf m z (wd R j) (d64 wM1))) -
      Real.logb 2 (F32.val x) by ring] at t
  rw [hu] at en'
  linarith only [t, en', ks, E, e0, l0]

/-- `log2 x` in the mode `m`. -/
def logM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  gM nf m (wM nf m T x) (ktM m T x)

theorem logM_spec (nf : Bool) (m : Mode) (hT : l64TabOK R Lh Ll = true) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23)
    (hx1 : F32.val x ≠ 1) :
    Fin64 (logM nf m (fkTab R Lh Ll) x) ∧
      |val (logM nf m (fkTab R Lh Ll) x) - Real.logb 2 (F32.val x)| ≤
        200 / 2 ^ 53 * |Real.logb 2 (F32.val x)| ∧
      1 / 2 ^ 24 ≤ |Real.logb 2 (F32.val x)| ∧ |Real.logb 2 (F32.val x)| ≤ 128 := by
  have H := redM_spec nf m hT h1 h2 hx1
  obtain ⟨f, e⟩ := gM_spec nf m H
  exact ⟨f, e, H.L0, H.hL⟩

end Mathri.Pow.F32.Any
