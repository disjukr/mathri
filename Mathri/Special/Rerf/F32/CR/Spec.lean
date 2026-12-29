/-
`mathri_rerff_cr` and `mathri_rerff_in` keep their promises (`crFn_spec`, `inFn_spec`), from the axiom
`Mathri.TMD.rerff_cell`, the certificate of the cells of `erff` (`Mathri.Erf.EstErfOK`) and a check of the
inputs the axiom lists (`nearOK`): the binary64 core lies in the cell of `1/erf x` on the 25-bit grid

* on the cells of `erff`, as its polynomial is within `2^-50·|erf x|` of `erf x` and the quotient within
  `2^-49/|erf x|` of `1/erf x`; the listed inputs are checked one by one;
* from `31/8` on, where `±(1 + 2^-30)` and `1/erf x` lie in the first cell above `1`;

and near `0`, where `1/erf x` is past `2^128`, it is `±2^200`.
-/
module

public import Mathri.Special.Rerf.F32.CR.Fn
public import Mathri.Special.Rerf.F32.CR.TMD
public import Mathri.Special.Rerf.Spec
public import Mathri.Erf.F32.CR.Estrin.Spec
public import Mathri.F32.CellSign
import Mathri.Special.Rerf.Real
public import Mathri.Tgamma.F32.Cell
import Mathri.Tgamma.F32.Ovf
import Mathri.Tgamma.F32.IN.Tail
import Mathri.F32.EndsEx
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F32.InMin
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F64.TwoSum
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Special.Rerf.F32

open Mathri.F64 Mathri.Erf Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_pos)
open Mathri.Tgamma (CellOK wHuge wNHuge)
open Mathri.F32 (EnclX tail2FM)

set_option exponentiation.threshold 2000

/-- The check of the listed inputs, of both signs. -/
def nearOK (f : Bool) (T : List (BitVec 64)) (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (p.1 < 2 ^ 31) &&
    cpInCellS false p.2 (quotF f T (ExecFloat.Binary.ofNatBits p.1) (BitVec.ofNat 32 p.1)) &&
    cpInCellS true p.2 (quotF f T (ExecFloat.Binary.ofNatBits (p.1 + 2 ^ 31)) (BitVec.ofNat 32 p.1))

/-! ## The reduction -/

private theorem magM_ok : F32.Fin32 (magM 4) ∧ F32.val (magM 4) = 786432 := by
  have := F32.of_decodes (w := magW 4) (q := 786432) (by decide +kernel)
  exact ⟨this.1, by unfold magM; rw [this.2]; norm_num⟩

/-- **Up to `31/8`** the index is one of the cells. -/
theorem magI_lt {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| ≤ 31 / 8) :
    (magI 4 62 x).toNat < 125 := by
  obtain ⟨fM, vM⟩ := magM_ok
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have fs : F32.Fin32 (magS 4 x) := F32.add_fin hx fM (by
    rw [vM, abs_le]
    have : (1000000 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    constructor <;> linarith only [h1, h2, this])
  have vs : F32.val (magS 4 x) = Model.roundAt F32.fmt (F32.val x + 786432) := by
    rw [← vM]; exact F32.add_val fs
  have e3 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
  have g1 : F32.OnGrid ((786432 : ℝ) + 31 / 8) := by
    have := F32.onGrid_of_int 6291487 (-3) (by norm_num) (by norm_num)
    rw [e3] at this; push_cast at this
    rwa [show (6291487 : ℝ) * (1 / 8) = 786432 + 31 / 8 by norm_num] at this
  have g0 : F32.OnGrid ((786432 : ℝ) - 31 / 8) := by
    have := F32.onGrid_of_int 6291425 (-3) (by norm_num) (by norm_num)
    rw [e3] at this; push_cast at this
    rwa [show (6291425 : ℝ) * (1 / 8) = 786432 - 31 / 8 by norm_num] at this
  have hi := Model.roundAt_mono F32.fmt (show F32.val x + 786432 ≤ 786432 + 31 / 8 by linarith only [h2])
  have lo := Model.roundAt_mono F32.fmt (show 786432 - 31 / 8 ≤ F32.val x + 786432 by linarith only [h1])
  rw [F32.roundAt_of_onGrid g1, ← vs] at hi
  rw [F32.roundAt_of_onGrid g0, ← vs] at lo
  have pos : 0 < F32.val (magS 4 x) := lt_of_lt_of_le (by norm_num) lo
  have hw := F32.bits32_lt (magS 4 x)
  have hs : ExecFloat.Binary.toNatBits (magS 4 x) < 2 ^ 31 := by
    by_contra hc
    exact absurd ((F32.val_word_sign _ fs).2.1 (not_lt.1 hc)) (not_le.2 pos)
  have w1 : F32.wordAbs32 (magW 4 + 62) = 786432 + 31 / 8 := by unfold F32.wordAbs32 magW; norm_num
  have w0 : F32.wordAbs32 (magW 4 - 62) = 786432 - 31 / 8 := by unfold F32.wordAbs32 magW; norm_num
  have c1 := (F32.word_cmp32 fs (c := magW 4 + 62) (by unfold magW; norm_num)).2.2
  have c0 := (F32.word_cmp32 fs (c := magW 4 - 62) (by unfold magW; norm_num)).1
  rw [abs_of_pos pos, Nat.mod_eq_of_lt hs] at c0 c1
  rw [w1] at c1
  rw [w0] at c0
  have b1 : ExecFloat.Binary.toNatBits (magS 4 x) ≤ magW 4 + 62 := by
    by_contra hc; exact absurd (c1 (not_le.1 hc)) (not_lt.2 hi)
  have b0 : magW 4 - 62 ≤ ExecFloat.Binary.toNatBits (magS 4 x) := by
    by_contra hc; exact absurd (c0 (not_le.1 hc)) (not_lt.2 lo)
  rw [magI, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold magW at *
  omega

/-! ## The words of the ranges -/

private theorem ax_nat (x : Binary32) : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  F32.word_abs_toNat _ (F32.bits32_lt x)

private theorem main_iff (ax : BitVec 32) (h : ax.toNat < 2 ^ 31) :
    Main ax ↔ wF ≤ ax.toNat ∧ ax.toNat < wHi := by
  unfold Main
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  unfold wF wHi
  omega

private theorem low {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wF) :
    |F32.val x| ≤ 1858552 / 2 ^ 149 := by
  rw [F32.abs_val_sub (by unfold wF at h; omega)]
  have h1 : ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) ≤ 1858552 := by
    exact_mod_cast (by unfold wF at h; omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 1858552)
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num, mul_one_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

private theorem low' {x : Binary32} (hx : F32.Fin32 x) (h : wF ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    1858553 / 2 ^ 149 ≤ |F32.val x| := by
  by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23
  · rw [F32.abs_val_sub h0]
    have h1 : (1858553 : ℝ) ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) := by
      exact_mod_cast (by unfold wF at h; omega : 1858553 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num, mul_one_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  · have hc := F32.word_cmp32 hx (c := 2 ^ 23) le_rfl
    have hv : F32.wordAbs32 (2 ^ 23) = 1 / 2 ^ 126 := by unfold F32.wordAbs32; norm_num
    rw [hv] at hc
    refine le_trans (by norm_num) (show (1 : ℝ) / 2 ^ 126 ≤ |F32.val x| from ?_)
    rcases (not_lt.1 h0).eq_or_lt with e | e
    · exact (hc.2.1 e.symm).ge
    · exact (hc.2.2 e).le

private theorem vHi : F32.wordAbs32 wHi = 31 / 8 := by unfold F32.wordAbs32 wHi; norm_num

private theorem high {x : Binary32} (hx : F32.Fin32 x) (h : wHi ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    31 / 8 ≤ |F32.val x| := by
  have hc := F32.word_cmp32 hx (c := wHi) (by unfold wHi; norm_num)
  rw [vHi] at hc
  rcases h.eq_or_lt with e | e
  · exact (hc.2.1 e.symm).ge
  · exact (hc.2.2 e).le

private theorem high' {x : Binary32} (hx : F32.Fin32 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wHi) :
    |F32.val x| < 31 / 8 := vHi ▸ (F32.word_cmp32 hx (c := wHi) (by unfold wHi; norm_num)).1 h

/-! ## The core -/

private theorem maxR_eq : F32.maxR = 2 ^ 128 - 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num

/-- Cells of values of one sign from those of the magnitudes. -/
private theorem cell_of {n : ℕ} {a : Binary64} {v b : ℝ} (fa : Fin64 a) (hv : v ≠ 0)
    (h : |val a - v| ≤ b * |v|) (hb : b ≤ 1 / 2) (h1 : F32.g25 n < |v| - b * |v|)
    (h2 : |v| + b * |v| < F32.g25 (n + 1)) (hm : |v| + b * |v| ≤ F32.maxR) : CellOK n a v := by
  have hp := abs_pos.2 hv
  have hbv := mul_le_mul_of_nonneg_right hb hp.le
  have h0 := (abs_nonneg _).trans h
  have a1 := abs_sub_abs_le_abs_sub (val a) v
  have a2 := abs_sub_abs_le_abs_sub v (val a)
  rw [abs_sub_comm v] at a2
  obtain ⟨d1, d2⟩ := abs_le.1 h
  refine ⟨fa, fun e => ?_, ⟨fun hn => ?_, fun hn => ?_⟩, by linarith only [a1, h, hm],
    by linarith only [a2, h, h1], by linarith only [a1, h, h2], by linarith only [h0, h1],
    by linarith only [h0, h2]⟩
  · rw [e, zero_sub, abs_neg] at h; linarith only [h, hbv, hp]
  · by_contra hc
    rw [abs_of_nonneg (not_lt.1 hc)] at d1 hbv hp
    linarith only [d1, hbv, hp, hn]
  · rw [abs_of_neg hn] at d2 hbv hp
    linarith only [d2, hbv, hp]

/-- The numerator. -/
private theorem num_ok (ax : BitVec 32) : Fin64 (if ax = exW then f64w wN1 else f64w w1) ∧
    |val (if ax = exW then f64w wN1 else f64w w1) - 1| ≤ 1 / 2 ^ 52 := by
  split_ifs
  · obtain ⟨f, v⟩ := of_decodes (w := wN1) (q := 1 + 1 / 2 ^ 52) (by decide +kernel)
    exact ⟨f, by rw [v]; push_cast; rw [abs_le]; constructor <;> norm_num⟩
  · obtain ⟨f, v⟩ := of_decodes (w := w1) (q := 1) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩

/-- **The quotient** is within `2^-49` of `1/erf x`, relatively. -/
theorem quot_ok {f : Bool} {T : List (BitVec 64)} {en : List (ℕ × ℕ)} {g : Mathri.IR.Fn1}
    (hT : EstErfOK f T en g) {x : Binary32} (hx : F32.Fin32 x) (h1 : 1858553 / 2 ^ 149 ≤ |F32.val x|)
    (h2 : |F32.val x| ≤ 31 / 8) (ax : BitVec 32) :
    Fin64 (quotF f T x ax) ∧ |val (quotF f T x ax) - rerf (F32.val x)| ≤ 1 / 2 ^ 49 * |rerf (F32.val x)| := by
  have hp : 0 < |F32.val x| := lt_of_lt_of_le (by positivity) h1
  have h0 : F32.val x ≠ 0 := abs_pos.1 hp
  obtain ⟨-, -, fK, eK⟩ := estKer_spec hT (magI_lt hx h2) h0
  obtain ⟨fN, eN⟩ := num_ok ax
  have he : erf (F32.val x) ≠ 0 := by
    have h3 := erf_pos hp
    rcases abs_cases (F32.val x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h3
    · exact h3.ne'
    · rw [FloatLib.Numerics.erf_neg] at h3; exact (neg_pos.1 h3).ne
  have hb : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring
  rw [hb] at eK
  obtain ⟨K0, hq, -⟩ := quot_near he eK eN
  have hR : |rerf (F32.val x)| ≤ 2 ^ 128 := by
    rw [abs_rerf]
    have := rerf_top h1
    have h4 := rerf_pos hp
    linarith only [this, h4, show (0 : ℝ) < 2 ^ 104 by positivity]
  have hR1 : 1 ≤ |rerf (F32.val x)| := by rw [abs_rerf]; exact (one_lt_rerf hp).le
  change |_ - rerf (F32.val x)| ≤ _ * |rerf (F32.val x)| at hq
  unfold quotF
  set N := if ax = exW then f64w wN1 else f64w w1
  set K := estKer (W f T) x
  have hb1 := abs_sub_abs_le_abs_sub (val N / val K) (rerf (F32.val x))
  have hq2 : |val N / val K| ≤ 2 * |rerf (F32.val x)| := by
    linarith only [hb1, hq, hR1]
  have hbig : |val N / val K| ≤ 2 ^ 1000 :=
    (hq2.trans (mul_le_mul_of_nonneg_left hR (by norm_num))).trans (by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have fq := div_fin fN fK K0 (hbig.trans big900)
  refine ⟨fq, ?_⟩
  have h5 := rerr (val N / val K)
  rw [← div_val fK fq] at h5
  have h6 := abs_sub_le (val (N / K)) (val N / val K) (rerf (F32.val x))
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by
    rw [one_div, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  linarith only [h5, h6, hq, hq2, hR1, t0]

private theorem lookup_mem {l : List (ℕ × ℕ)} {a b : ℕ} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons q r ih =>
    obtain ⟨c, d⟩ := q
    rw [List.lookup_cons] at h
    by_cases e : a = c
    · subst e; simp only [beq_self_eq_true, Option.some_inj] at h; subst h; exact List.mem_cons_self ..
    · simp only [beq_eq_false_iff_ne.2 e] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem rerf_sign {v : ℝ} (hv : v ≠ 0) : rerf v < 0 ↔ v < 0 := by
  rcases lt_or_gt_of_ne hv with h | h
  · refine iff_of_true ?_ h
    have := rerf_pos (neg_pos.2 h); rw [rerf_neg] at this; linarith only [this]
  · exact iff_of_false (not_lt.2 (rerf_pos h).le) (not_lt.2 h.le)

/-- **On the cells of `erff`** the quotient lies in the cell of `1/erf x`. -/
theorem quot_cell {f : Bool} {T : List (BitVec 64)} {en : List (ℕ × ℕ)} {g : Mathri.IR.Fn1}
    (hT : EstErfOK f T en g) {near : List (ℕ × ℕ)} (hA : Mathri.TMD.RerffCell near)
    (hn : nearOK f T near = true) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : wF ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wHi) :
    ∃ n, CellOK n (quotF f T x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32))
      (rerf (F32.val x)) := by
  have l1 := low' hx h1
  have l2 := high' hx h2
  have hp : 0 < |F32.val x| := lt_of_lt_of_le (by positivity) l1
  have h0 : F32.val x ≠ 0 := abs_pos.1 hp
  have hw := F32.bits32_lt x
  have hc := hA (ExecFloat.Binary.abs x) (F32.abs_fin hx) (by rw [F32.val_abs hx]; exact l1)
    (by rw [F32.val_abs hx]; exact l2)
  rw [F32.val_abs hx, F32.toNatBits_abs32, ← abs_rerf] at hc
  have hr0 : rerf (F32.val x) ≠ 0 := by
    have := rerf_pos hp; rw [← abs_rerf] at this; exact abs_pos.1 this
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
  | none =>
    rw [hl] at hc
    obtain ⟨n, c1, c2⟩ := hc
    obtain ⟨fq, eq⟩ := quot_ok hT hx l1 l2.le (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
    refine ⟨n, cell_of fq hr0 eq (by norm_num) c1 c2 ?_⟩
    have ht := rerf_top l1
    rw [← abs_rerf] at ht
    rw [maxR_eq]
    linarith only [ht, abs_nonneg (rerf (F32.val x))]
  | some n =>
    rw [hl] at hc
    obtain ⟨c1, c2⟩ := hc
    have hs := List.all_eq_true.1 hn _ (lookup_mem hl)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨-, s1⟩, s2⟩ := hs
    have eax : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [ax_nat, BitVec.toNat_ofNat]; omega
    obtain ⟨sp, sm, -, -⟩ := F32.val_word_sign x hx
    have g0 : 0 ≤ F32.g25 n := by unfold F32.g25; split_ifs <;> positivity
    refine ⟨n, ?_⟩
    rw [eax] at s1 s2
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h' | h'
    · rw [Nat.mod_eq_of_lt h', ExecFloat.Binary.ofNatBits_toNatBits] at s1
      obtain ⟨z0, z1, z2, z3, z4⟩ := cpInCellS_spec s1
      refine ⟨z0, fun e => ?_, ?_, z4, z2, z3, c1, c2⟩
      · rw [e, abs_zero] at z2; linarith only [z2, g0]
      · rw [z1, rerf_sign h0]; simpa using sp h'
    · rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 = ExecFloat.Binary.toNatBits x by omega,
        ExecFloat.Binary.ofNatBits_toNatBits] at s2
      obtain ⟨z0, z1, z2, z3, z4⟩ := cpInCellS_spec s2
      refine ⟨z0, fun e => ?_, ?_, z4, z2, z3, c1, c2⟩
      · rw [e, abs_zero] at z2; linarith only [z2, g0]
      · rw [z1, rerf_sign h0]; simpa using lt_of_le_of_ne (sm h') h0

/-! ## Off the cells -/

private theorem neg_huge : -(f64w wHuge) = f64w wNHuge := by decide +kernel

/-- **Off the cells**: `±2^200` for an overflow, else a value in the cell. -/
theorem far_out {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wF ∨ wHi ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    let a := farF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
    (∃ n, CellOK n a (rerf (F32.val x))) ∨ (a = f64w wHuge ∧ 2 ^ 128 < rerf (F32.val x)) ∨
      (a = f64w wNHuge ∧ rerf (F32.val x) < -2 ^ 128) := by
  intro a
  have hp := abs_pos.2 h0
  have hw := F32.bits32_lt x
  obtain ⟨sp, sm, -, -⟩ := F32.val_word_sign x hx
  have eu : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have ha : a = if ExecFloat.Binary.toNatBits x < 2 ^ 31 then
      (if ExecFloat.Binary.toNatBits x % 2 ^ 31 < wF then f64w wHuge else f64w wFar)
      else -(if ExecFloat.Binary.toNatBits x % 2 ^ 31 < wF then f64w wHuge else f64w wFar) := by
    show farF _ _ = _
    unfold farF; dsimp only; rw [ax_nat, eu]
  rcases h with h | h
  · right
    have hb := rerf_big hp (low h)
    rw [ite_eq_left h] at ha
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left hs] at ha
      rw [abs_of_nonneg (sp hs)] at hb
      exact Or.inl ⟨ha, hb⟩
    · rw [ite_eq_right hs, neg_huge] at ha
      rw [abs_of_nonpos (sm (not_lt.1 hs)), rerf_neg] at hb
      exact Or.inr ⟨ha, by linarith only [hb]⟩
  · left
    obtain ⟨b1, b2⟩ := rerf_far (high hx h)
    rw [ite_eq_right (not_lt.2 ((by decide : wF ≤ wHi).trans h))] at ha
    obtain ⟨f1, v1⟩ := of_decodes (w := wFar) (q := 1 + 1 / 2 ^ 30) (by decide +kernel)
    have v1' : val (f64w wFar) = 1 + 1 / 2 ^ 30 := by rw [v1]; push_cast; rfl
    have gn : F32.g25 2130706432 = 1 := by unfold F32.g25; norm_num
    have gn1 : F32.g25 (2130706432 + 1) = 1 + 1 / 2 ^ 24 := by unfold F32.g25; norm_num
    have m1 : (2 : ℝ) ≤ F32.maxR := by rw [maxR_eq]; norm_num
    rw [← abs_rerf] at b1 b2
    have av : |val a| = 1 + 1 / 2 ^ 30 := by
      rw [ha]; split_ifs
      · rw [v1', abs_of_pos (by positivity)]
      · rw [val_neg f1, abs_neg, v1', abs_of_pos (by positivity)]
    refine ⟨2130706432, ?_, fun e => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha]; split_ifs
      · exact f1
      · exact neg_fin f1
    · rw [e, abs_zero] at av; norm_num at av
    · rw [rerf_sign h0, ha]
      split_ifs with hs
      · rw [v1']; exact iff_of_false (by norm_num) (not_lt.2 (sp hs))
      · rw [val_neg f1, v1']; exact iff_of_true (by norm_num) (lt_of_le_of_ne (sm (not_lt.1 hs)) h0)
    · rw [av]; refine le_trans (by norm_num) m1
    · rw [av, gn]; norm_num
    · rw [av, gn1]; norm_num
    · rw [gn]; exact b1
    · rw [gn1]; exact b2

/-! ## The functions -/

private theorem fin_lt {x : Binary32} (hx : F32.Fin32 x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  have := (F32.fin_iff_word x).1 hx
  have := F32.bits32_lt x
  omega

private theorem nan_gt {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have h := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
  omega

private theorem nan_add {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (x + x) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isNaN_add_of_isNaN (Or.inl hx) _

private theorem not_main_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ¬ Main (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) := by
  have h := nan_gt hx
  rw [main_iff _ (by rw [ax_nat]; exact Nat.mod_lt _ (by norm_num)), ax_nat]
  unfold wHi; omega

/-- **`mathri_rerff_cr` is correctly rounded.** -/
theorem crFn_spec {f : Bool} {T : List (BitVec 64)} {en : List (ℕ × ℕ)} {g : Mathri.IR.Fn1}
    (hT : EstErfOK f T en g) {near : List (ℕ × ℕ)} (hA : Mathri.TMD.RerffCell near)
    (hn : nearOK f T near = true) (name : String) : Spec32CR (crFn f T name).run := by
  rw [crFn_run]
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have hm := main_iff (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
      (by rw [ax_nat]; exact Nat.mod_lt _ (by norm_num))
    rw [ax_nat] at hm
    unfold crF
    dsimp only
    by_cases h : Main (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
    · rw [ite_eq_left h]
      obtain ⟨n, hc⟩ := quot_cell hT hA hn hx (hm.1 h).1 (hm.1 h).2
      exact Mathri.Tgamma.isRound_of_cellOK .nearest hc
    · rw [ite_eq_right h, ite_eq_right (by rw [ax_nat]; have := fin_lt hx; omega)]
      rcases far_out hx h0 (by by_contra hc; push Not at hc; exact h (hm.2 hc)) with ⟨n, hc⟩ | ⟨e, hc⟩ | ⟨e, hc⟩
      · exact Mathri.Tgamma.isRound_of_cellOK .nearest hc
      · rw [e]; exact Mathri.Tgamma.huge_isRound .nearest (by linarith only [hc, show (0 : ℝ) < 2 ^ 103 by positivity])
      · rw [e]; exact Mathri.Tgamma.nhuge_isRound .nearest hc.le
  · unfold crF
    dsimp only
    rw [ite_eq_right (not_main_nan hx), ite_eq_left (by rw [ax_nat]; exact nan_gt hx)]
    exact nan_add hx
  all_goals (unfold crF; dsimp only; rw [ite_eq_right (by decide +kernel)]; decide +kernel)

/-- **`mathri_rerff_in` encloses strictly.** -/
theorem inFn_spec {f : Bool} {T : List (BitVec 64)} {en : List (ℕ × ℕ)} {g : Mathri.IR.Fn1}
    (hT : EstErfOK f T en g) {near : List (ℕ × ℕ)} (hA : Mathri.TMD.RerffCell near)
    (hn : nearOK f T near = true) (name : String) : Spec32In (inFn f T name).run := by
  rw [inFn_run]
  have hmax : F32.maxR < 2 ^ 128 := by rw [maxR_eq]; norm_num
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have hm := main_iff (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
      (by rw [ax_nat]; exact Nat.mod_lt _ (by norm_num))
    rw [ax_nat] at hm
    unfold inF
    dsimp only
    by_cases h : Main (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
    · rw [ite_eq_left h]
      obtain ⟨n, hc⟩ := quot_cell hT hA hn hx (hm.1 h).1 (hm.1 h).2
      exact Mathri.Tgamma.tail2_enclX_cellOK .nearest hc
    · have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun e => h0 ((F32.val_word_sign x hx).2.2.2 e)
      rw [ite_eq_right h, ite_eq_left (by
        rw [BitVec.toNat_sub, ax_nat, show (1#32).toNat = 1 from rfl]; have := fin_lt hx; omega)]
      rcases far_out hx h0 (by by_contra hc; push Not at hc; exact h (hm.2 hc)) with ⟨n, hc⟩ | ⟨e, hc⟩ | ⟨e, hc⟩
      · exact Mathri.Tgamma.tail2_enclX_cellOK .nearest hc
      · rw [e, Mathri.Tgamma.tail2_huge]; exact Mathri.Tgamma.enclX_big (hmax.trans hc)
      · rw [e, Mathri.Tgamma.tail2_nhuge]
        exact Mathri.Tgamma.enclX_nbig (by linarith only [hmax, hc])
  · have hg := nan_gt hx
    have hw := F32.bits32_lt x
    have e0 : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := fun e => by
      have := congrArg BitVec.toNat e; rw [ax_nat] at this; simp at this; omega
    have e1 : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0x7f800000#32 := fun e => by
      have := congrArg BitVec.toNat e; rw [ax_nat] at this; simp at this; omega
    unfold inF exactF
    dsimp only
    rw [ite_eq_right (not_main_nan hx), ite_eq_right (by
      rw [BitVec.toNat_sub, ax_nat, show (1#32).toNat = 1 from rfl]; omega), ite_eq_right e0, ite_eq_right e1]
    exact ⟨nan_add hx, nan_add hx⟩
  all_goals (unfold inF; dsimp only; rw [ite_eq_right (by decide +kernel)]; decide +kernel)

end Mathri.Special.Rerf.F32
