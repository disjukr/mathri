/-
`mathri_lgammaf_cr` without FMA (`Mathri.Lgamma.lgmFn`), from the axiom `Mathri.TMD.lgammaf_cell`
and the checks of an instance (`LgmOK`): in the four rounding modes of C (`lgmCMode`)

* in a cell (`lgm_red`), an input that the axiom lists rounds as a binary64 of its listed cell does
  (checked in every mode), any other gives a value within `(11·|l| + 58)/2^53` of
  `l = log |Γ(x)|` (`lgmKer_spec`), so in the cell of `l`;
* elsewhere the program of every mode runs.

The checks of the cells are those of `Mathri.Lgamma.F32.CR.Estrin` (`lcellOK`), and the bounds of the
scheme in any mode (`lcellMOK`).
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.NoFma.Err
public import Mathri.Lgamma.F32.CR.Estrin.Spec
import Mathri.Tgamma.F32.CR.Estrin.Spec
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Grid
import Mathri.F32.Directed
import Mathri.F32.Decode
import Mathri.F64.Err
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.CellPoly Mathri.Erf Mathri.Tgamma
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1)
open Mathri.Real (TMod)
open Mathri.F32 (inf32 ninf32 zero32 Fin32)
open Mathri.TMD (lgB LgammafCell)

/-! ## binary32 in the mode `m` -/

private theorem addM32 (m : Mode) {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b)
    (hr : |F32.val a + F32.val b| ≤ F32.maxR) :
    Fin32 (ExecFloat.Binary.add a b m) ∧ F32.val (ExecFloat.Binary.add a b m) =
      Model.roundAt F32.fmt (F32.val a + F32.val b) m := by
  unfold Fin32 F32.val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_add]
  exact Model.add_finite_roundAt F32.fmt_ieee ha hb hr

private theorem subM32 (m : Mode) {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b)
    (hg : F32.OnGrid (F32.val a - F32.val b)) (hr : |F32.val a - F32.val b| ≤ 2 ^ 30) :
    Fin32 (ExecFloat.Binary.sub a b m) ∧
      F32.val (ExecFloat.Binary.sub a b m) = F32.val a - F32.val b := by
  have h : |F32.val a - F32.val b| ≤ F32.maxR := hr.trans (by rw [F32.maxR, F32.posMax_eq]; norm_num)
  have e : Fin32 (ExecFloat.Binary.sub a b m) ∧ F32.val (ExecFloat.Binary.sub a b m) =
      Model.roundAt F32.fmt (F32.val a - F32.val b) m := by
    unfold Fin32 F32.val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_sub]
    exact Model.sub_finite_roundAt F32.fmt_ieee ha hb h
  exact ⟨e.1, e.2.trans (Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m)⟩

private theorem roundM32_grid (m : Mode) {x : ℝ} (h : F32.OnGrid x) : Model.roundAt F32.fmt x m = x :=
  Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff x).2 h) m

/-- `x - y` of two grid points within a factor `2`, or with `y = 0`, is one. -/
private theorem onGrid_diff {x y : ℝ} (hx : F32.OnGrid x) (hy : F32.OnGrid y)
    (h : y = 0 ∨ |x - y| ≤ |y| / 2) : F32.OnGrid (x - y) := by
  rcases h with rfl | h
  · rwa [sub_zero]
  have st : ∀ {a b : ℝ}, F32.OnGrid a → F32.OnGrid b → a ≤ 2 * b → b ≤ 2 * a → F32.OnGrid (a - b) :=
    fun ha hb h1 h2 => by
      rw [← Model.roundAt_sub_eq_of_sterbenz F32.fmt ((F32.onGrid_iff _).2 ha)
        ((F32.onGrid_iff _).2 hb) h1 h2]
      exact (F32.onGrid_iff _).1 (Model.genericFormat_roundAt F32.fmt _ .nearest)
  obtain ⟨d1, d2⟩ := abs_le.1 h
  rcases abs_cases y with ⟨e, h0⟩ | ⟨e, h0⟩
  · exact st hx hy (by linarith only [d2, e, h0]) (by linarith only [d1, e, h0])
  · have : x - y = -(-x - -y) := by ring
    rw [this]
    exact F32.onGrid_neg (st (F32.onGrid_neg hx) (F32.onGrid_neg hy) (by linarith only [d1, e, h0])
      (by linarith only [d2, e, h0]))

/-! ## The reduction -/

/-- The word `0x493fffd9 + k`, the value of `s`, for `k` from `0` to `88`. -/
private theorem sWords : (List.range 89).all (fun k =>
    decide (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (0x493fffd9 + k) : Binary32) =
      some (786432 + ((k : ℚ) - 39) / 16))) = true := by decide +kernel

private theorem nan_index : ∀ m : Mode,
    (¬ (lgmI m (ExecFloat.Binary.ofNatBits 0x7f800000)).toNat < 44) ∧
    (¬ (lgmI m (ExecFloat.Binary.ofNatBits 0xff800000)).toNat < 44) ∧
    ¬ (lgmI m (ExecFloat.Binary.ofNatBits 0x7f7fffff)).toNat < 44 := by
  intro m; cases m <;> decide +kernel

private theorem m_spec : Fin32 (lgmW lgmM) ∧ F32.val (lgmW lgmM) = 786432 := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := 0x49400000) (q := 786432) (by decide +kernel)
  exact ⟨f, v.trans (by norm_num)⟩

/-- The words of `s` in a cell. -/
private theorem index_word {m : Mode} {x : Binary32} (h : (lgmI m x).toNat < 44) :
    ∃ k : ℕ, k < 89 ∧ ExecFloat.Binary.toNatBits (lgmS m x) = 0x493fffd9 + k ∧
      (lgmI m x).toNat = (k + (if ExecFloat.Binary.sub (lgmS m x) (lgmW lgmM) m < x then 1 else 0) - 1) / 2 ∧
      1 ≤ k + (if ExecFloat.Binary.sub (lgmS m x) (lgmW lgmM) m < x then 1 else 0) := by
  have hw := F32.bits32_lt (lgmS m x)
  set w := ExecFloat.Binary.toNatBits (lgmS m x) with hwd
  set b : ℕ := if ExecFloat.Binary.sub (lgmS m x) (lgmW lgmM) m < x then 1 else 0 with hb
  have hb1 : b ≤ 1 := by rw [hb]; split_ifs <;> omega
  have eb : (if ExecFloat.Binary.sub (lgmS m x) (lgmW lgmM) m < x then (1#32 : BitVec 32) else 0#32) =
      BitVec.ofNat 32 b := by rw [hb]; split_ifs <;> rfl
  have e : (lgmI m x).toNat = ((w + (2 ^ 32 - 0x493fffda) + b) % 2 ^ 32) / 2 := by
    have hB : lgmB.toNat = 0x493fffda := rfl
    unfold lgmI
    rw [eb, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, ← hwd, hB, Nat.shiftRight_eq_div_pow]
    omega
  rw [e] at h
  refine ⟨w - 0x493fffd9, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [e]; omega
  · omega

/-- **The reduction.** -/
theorem lgm_red {m : Mode} {x : Binary32} (h : lgmIn m x) :
    Fin32 x ∧ (lgmI m x).toNat < 44 ∧
      |F32.val x - (((lgmI m x).toNat : ℤ) - 19 : ℤ) / 8| ≤ 1 / 16 ∧
      Fin64 (lgmH m x) ∧ val (lgmH m x) = F32.val x - (((lgmI m x).toNat : ℤ) - 19 : ℤ) / 8 ∧
      |F32.val x - cellQ (lgmI m x).toNat| ≤ 9 / 16 ∧ F32.val x ≠ cellQ (lgmI m x).toNat ∧
      Fin32 (lgmT m x) ∧ F32.val (lgmT m x) = F32.val x - cellQ (lgmI m x).toNat ∧
      1 / 2 ^ 126 ≤ |F32.val x - cellQ (lgmI m x).toNat| := by
  obtain ⟨hi, ht, -⟩ := h
  obtain ⟨k, hk, hbits, hik, hk1⟩ := index_word hi
  have hsd := of_decide_eq_true (List.all_eq_true.1 sWords k (List.mem_range.2 hk))
  rw [← hbits, ExecFloat.Binary.ofNatBits_toNatBits] at hsd
  have sf : Fin32 (lgmS m x) :=
    Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (lgmS m x)) hsd
  have sv : F32.val (lgmS m x) = 786432 + ((k : ℝ) - 39) / 16 := by
    rw [F32.val, ExecFloat.Binary.toReal_of_toRat?_eq_some hsd]; push_cast; rfl
  obtain ⟨Mf, Mv⟩ := m_spec
  -- `x` is finite
  have notnan : ¬ ExecFloat.Binary.isNaN x = true := fun hn => by
    have h1 : ExecFloat.Binary.isNaN (lgmS m x) = true := by
      unfold lgmS ExecFloat.Binary.isNaN at *
      rw [ExecFloat.Binary.toModel_add]
      exact Model.isNaN_add_of_isNaN (Or.inl hn) _
    exact F32.nan_not_fin h1 sf
  have special : ∀ w : ℕ, ExecFloat.Binary.toNatBits x = w →
      (w = 0x7f800000 ∨ w = 0xff800000 ∨ w = 0x7f7fffff) → False := fun w hw hc => by
    have ex : x = ExecFloat.Binary.ofNatBits w := by rw [← hw, ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨n1, n2, n3⟩ := nan_index m
    rw [ex] at hi
    rcases hc with rfl | rfl | rfl
    exacts [n1 hi, n2 hi, n3 hi]
  have hw32 := F32.bits32_lt x
  have hx : Fin32 x := by
    refine (F32.fin_iff_word x).2 fun hc => ?_
    have hm : 0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
    rcases hm.eq_or_lt with h0 | h0
    · exact special _ rfl (by omega)
    · exact notnan (F32.nan_of_word h0)
  -- `x + M` does not overflow
  have hxm := F32.abs_val_le_max hx
  have hsum : |F32.val x + F32.val (lgmW lgmM)| ≤ F32.maxR := by
    have hM : (786432 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    rw [Mv]
    obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
    by_cases hpos : ExecFloat.Binary.toNatBits x < 2 ^ 31
    swap
    · have := hs2 (by omega)
      obtain ⟨a1, -⟩ := abs_le.1 hxm
      rw [abs_le]; constructor <;> linarith only [a1, this, hM]
    have x0 := hs1 hpos
    rw [abs_of_nonneg (by linarith only [x0])]
    have h7 : ExecFloat.Binary.toNatBits x < 0x7f7fffff := by
      have h8 := (F32.fin_iff_word x).1 hx
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) 0x7f7fffff with h9 | h9
      · exact h9
      · exact (special _ rfl (by omega)).elim
    by_cases hsmall : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f000000
    · have h9 := (F32.word_cmp32 hx (c := 0x7f000000) (by norm_num)).1 hsmall
      rw [abs_of_nonneg x0] at h9
      have e1 : F32.wordAbs32 0x7f000000 + 786432 ≤ F32.maxR := by
        rw [F32.maxR, F32.posMax_eq]; unfold F32.wordAbs32; norm_num
      linarith only [h9, e1]
    · have hv : F32.val x = F32.wordAbs32 (ExecFloat.Binary.toNatBits x) := by
        rw [F32.val_of_word _ hx (by omega), ite_eq_right (by omega), one_mul, F32.wordAbs32,
          show ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 =
            ExecFloat.Binary.toNatBits x / 2 ^ 23 by omega]
      have h9 : F32.val x ≤ F32.wordAbs32 0x7f7ffffe := by
        rw [hv]
        rcases (show ExecFloat.Binary.toNatBits x ≤ 0x7f7ffffe by omega).eq_or_lt with h | h
        · rw [h]
        · exact (F32.wordAbs32_lt h).le
      have e1 : F32.wordAbs32 0x7f7ffffe + 786432 ≤ F32.maxR := by
        rw [F32.maxR, F32.posMax_eq]; unfold F32.wordAbs32; norm_num
      linarith only [h9, e1]
  have hsr : F32.val (lgmS m x) = Model.roundAt F32.fmt (F32.val x + 786432) m := by
    have := (addM32 m hx Mf hsum).2; rw [Mv] at this; exact this
  have mono : ∀ {a b : ℝ}, a ≤ b → Model.roundAt F32.fmt a m ≤ Model.roundAt F32.fmt b m :=
    fun h => Model.roundAt_mono F32.fmt h m
  have grid : ∀ n : ℤ, |n| < 2 ^ 24 → F32.OnGrid ((n : ℝ) / 16) := fun n hn => by
    have e : (n : ℝ) / 16 = (n : ℝ) * 2 ^ (-4 : ℤ) := by
      rw [show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num]; ring
    rw [e]; exact F32.onGrid_of_int n _ hn (by omega)
  -- `|x| < 4`
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk88 : (k : ℝ) ≤ 88 := by exact_mod_cast (by omega : k ≤ 88)
  have hx4 : -4 < F32.val x ∧ F32.val x < 4 := by
    constructor
    · by_contra hc
      have h1 := mono (show F32.val x + 786432 ≤ ((12582848 : ℤ) : ℝ) / 16 by push_cast; linarith only [hc])
      rw [← hsr, roundM32_grid m (grid _ (by decide)), sv] at h1
      push_cast at h1; linarith only [h1, hk0]
    · by_contra hc
      have h1 := mono (show ((12582976 : ℤ) : ℝ) / 16 ≤ F32.val x + 786432 by push_cast; linarith only [hc])
      rw [← hsr, roundM32_grid m (grid _ (by decide)), sv] at h1
      push_cast at h1; linarith only [h1, hk88]
  -- `|x - (s - M)| ≤ 1/16`
  have hnear : |F32.val x - ((k : ℝ) - 39) / 16| ≤ 1 / 16 := by
    set n := ⌊(F32.val x + 786432) * 16⌋ with hn
    have n1 := Int.floor_le ((F32.val x + 786432) * 16)
    have n2 := Int.lt_floor_add_one ((F32.val x + 786432) * 16)
    have nb : (12582848 : ℤ) ≤ n ∧ n < 12582976 := by
      constructor
      · rw [hn, Int.le_floor]; push_cast; linarith only [hx4.1]
      · rw [hn, Int.floor_lt]; push_cast; linarith only [hx4.2]
    have g1 := mono (show (n : ℝ) / 16 ≤ F32.val x + 786432 by rw [← hn] at n1; linarith only [n1])
    have g2 := mono (show F32.val x + 786432 ≤ ((n + 1 : ℤ) : ℝ) / 16 by
      rw [← hn] at n2; push_cast; linarith only [n2])
    rw [← hsr, roundM32_grid m (grid _ (by rw [abs_lt]; omega)), sv] at g1
    rw [← hsr, roundM32_grid m (grid _ (by rw [abs_lt]; omega)), sv] at g2
    push_cast at g2
    rw [← hn] at n1 n2
    rw [abs_le]; constructor <;> linarith only [g1, g2, n1, n2]
  have gk : F32.OnGrid (((k : ℝ) - 39) / 16) := by
    have := grid ((k : ℤ) - 39) (by rw [abs_lt]; omega)
    push_cast at this; exact this
  have dk : |((k : ℝ) - 39) / 16| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith only [hk0, hk88]
  -- `s - M`
  obtain ⟨Tf, Tv⟩ : Fin32 (ExecFloat.Binary.sub (lgmS m x) (lgmW lgmM) m) ∧
      F32.val (ExecFloat.Binary.sub (lgmS m x) (lgmW lgmM) m) = ((k : ℝ) - 39) / 16 := by
    have e : F32.val (lgmS m x) - F32.val (lgmW lgmM) = ((k : ℝ) - 39) / 16 := by rw [sv, Mv]; ring
    have := subM32 m sf Mf (by rw [e]; exact gk) (by rw [e]; exact dk.trans (by norm_num))
    exact ⟨this.1, this.2.trans e⟩
  have hlt : ExecFloat.Binary.sub (lgmS m x) (lgmW lgmM) m < x ↔ ((k : ℝ) - 39) / 16 < F32.val x := by
    rw [F32.lt_iff Tf hx, Tv]
  set i := (lgmI m x).toNat with hid
  have hib : lgmI m x = BitVec.ofNat 32 i := by rw [hid, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the cell
  have hd : |F32.val x - (((i : ℤ) - 19 : ℤ) : ℝ) / 8| ≤ 1 / 16 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hnear
    by_cases hb : ExecFloat.Binary.sub (lgmS m x) (lgmW lgmM) m < x
    · simp only [hb, ite_true] at hik hk1
      have hb' := hlt.1 hb
      have h2 : 2 * i = k ∨ 2 * i + 1 = k := by omega
      rcases h2 with h2 | h2
      · have e : (((i : ℤ) - 19 : ℤ) : ℝ) / 8 = ((k : ℝ) - 38) / 16 := by
          have : (k : ℝ) = 2 * i := by exact_mod_cast h2.symm
          rw [this]; push_cast; ring
        rw [e, abs_le]; constructor <;> linarith only [a2, hb']
      · have e : (((i : ℤ) - 19 : ℤ) : ℝ) / 8 = ((k : ℝ) - 39) / 16 := by
          have : (k : ℝ) = 2 * i + 1 := by exact_mod_cast h2.symm
          rw [this]; push_cast; ring
        rw [e]; exact hnear
    · simp only [hb, ite_false, Nat.add_zero] at hik hk1
      have hb' := not_lt.1 (mt hlt.2 hb)
      have h2 : 2 * i + 1 = k ∨ 2 * i + 2 = k := by omega
      rcases h2 with h2 | h2
      · have e : (((i : ℤ) - 19 : ℤ) : ℝ) / 8 = ((k : ℝ) - 39) / 16 := by
          have : (k : ℝ) = 2 * i + 1 := by exact_mod_cast h2.symm
          rw [this]; push_cast; ring
        rw [e]; exact hnear
      · have e : (((i : ℤ) - 19 : ℤ) : ℝ) / 8 = ((k : ℝ) - 40) / 16 := by
          have : (k : ℝ) = 2 * i + 2 := by exact_mod_cast h2.symm
          rw [this]; push_cast; ring
        rw [e, abs_le]; constructor <;> linarith only [a1, hb']
  -- the center
  have hcw : (lgmB + (BitVec.ofNat 32 i + BitVec.ofNat 32 i)).toNat = 0x493fffd9 + (2 * i + 1) := by
    have hB : lgmB.toNat = 0x493fffda := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hB]; omega
  have hcd := of_decide_eq_true (List.all_eq_true.1 sWords (2 * i + 1) (List.mem_range.2 (by omega)))
  rw [← hcw] at hcd
  have cf : Fin32 (lgmW (lgmB + (BitVec.ofNat 32 i + BitVec.ofNat 32 i))) :=
    Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel
      (lgmW (lgmB + (BitVec.ofNat 32 i + BitVec.ofNat 32 i)))) hcd
  set c : ℝ := (((i : ℤ) - 19 : ℤ) : ℝ) / 8 with hc
  have cv : F32.val (lgmW (lgmB + (BitVec.ofNat 32 i + BitVec.ofNat 32 i))) = 786432 + c := by
    rw [F32.val, ExecFloat.Binary.toReal_of_toRat?_eq_some hcd, hc]; push_cast; ring
  have hi44 : i < 44 := hi
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have i1 : (i : ℝ) ≤ 43 := by exact_mod_cast (by omega : i ≤ 43)
  have ec : c = ((2 * (i : ℤ) - 38 : ℤ) : ℝ) / 16 := by rw [hc]; push_cast; ring
  have gc : F32.OnGrid c := by rw [ec]; exact grid _ (by rw [abs_lt]; omega)
  have dc : |c| ≤ 4 := by rw [hc, abs_le]; push_cast; constructor <;> linarith only [i0, i1]
  obtain ⟨Cf, Cv⟩ : Fin32 (lgmC m (lgmI m x)) ∧ F32.val (lgmC m (lgmI m x)) = c := by
    have e : F32.val (lgmW (lgmB + (BitVec.ofNat 32 i + BitVec.ofNat 32 i))) - F32.val (lgmW lgmM) = c := by
      rw [cv, Mv]; ring
    have := subM32 m cf Mf (by rw [e]; exact gc) (by rw [e]; exact dc.trans (by norm_num))
    unfold lgmC; rw [hib]; exact ⟨this.1, this.2.trans e⟩
  -- `h`
  have gx := F32.onGrid_val hx
  have gh : F32.OnGrid (F32.val x - c) := by
    refine onGrid_diff gx gc ?_
    by_cases h19 : i = 19
    · left; rw [hc, h19]; norm_num
    · right
      have h1 : (1 : ℝ) ≤ |(((i : ℤ) - 19 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast (show (1 : ℤ) ≤ |(i : ℤ) - 19| by
          have := abs_pos.2 (show (i : ℤ) - 19 ≠ 0 by omega); omega)
      have h2 : (1 : ℝ) / 8 ≤ |c| := by
        rw [hc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        exact div_le_div_of_nonneg_right h1 (by norm_num)
      linarith only [hd, h2]
  obtain ⟨Hf, Hv⟩ := subM32 m hx Cf (by rw [Cv]; exact gh) (by rw [Cv]; exact hd.trans (by norm_num))
  rw [Cv] at Hv
  obtain ⟨hf64, hv64⟩ := extM_spec m Hf
  rw [Hv] at hv64
  -- the pole
  have hqn : ∀ i < 44, (lgmQn (BitVec.ofNat 32 i)).toNat < 8 ∧
      ((lgmQn (BitVec.ofNat 32 i)).toNat : ℤ) = cellQ i + 4 := by decide +kernel
  have hqw : ∀ n < 8, (List.range 1).all (fun _ => decide (ExecFloat.Binary.toRat?
      (lgmW (0x4b400000#32 + BitVec.ofNat 32 n)) = some (12582912 + (n : ℚ)))) = true := by
    decide +kernel
  obtain ⟨q8, qe⟩ := hqn i hi44
  set n := (lgmQn (BitVec.ofNat 32 i)).toNat with hnd
  have hnb : lgmQn (BitVec.ofNat 32 i) = BitVec.ofNat 32 n := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ofNat, ← hnd]; omega
  have hqd := of_decide_eq_true (List.all_eq_true.1 (hqw n q8) 0 (by decide))
  have qf0 : Fin32 (lgmW (0x4b400000#32 + BitVec.ofNat 32 n)) :=
    Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel
      (lgmW (0x4b400000#32 + BitVec.ofNat 32 n))) hqd
  have qv0 : F32.val (lgmW (0x4b400000#32 + BitVec.ofNat 32 n)) = 12582912 + (n : ℝ) := by
    rw [F32.val, ExecFloat.Binary.toReal_of_toRat?_eq_some hqd]; push_cast; rfl
  obtain ⟨o4f, o4v⟩ : Fin32 (lgmW 0x4b400004#32) ∧ F32.val (lgmW 0x4b400004#32) = 12582916 := by
    obtain ⟨f, v⟩ := F32.of_decodes (w := 0x4b400004) (q := 12582916) (by decide +kernel)
    exact ⟨f, v.trans (by norm_num)⟩
  set q := cellQ i with hqq
  have hq3 : ∀ i < 44, (-2 ≤ cellQ i ∧ cellQ i ≤ 3) ∧
      |(i : ℤ) - 19 - 8 * cellQ i| ≤ 4 ∧ (cellQ i = 1 ∨ cellQ i = -1 → |(i : ℤ) - 19 - 8 * cellQ i| ≤ 3) := by
    decide
  obtain ⟨⟨qlo, qhi⟩, q4, q13⟩ := hq3 i hi44
  have en : (n : ℝ) = (q : ℝ) + 4 := by exact_mod_cast qe
  have gq : F32.OnGrid (q : ℝ) := by
    have := grid (16 * q) (by rw [abs_lt]; omega)
    push_cast at this; rwa [mul_div_cancel_left₀ _ (by norm_num : (16 : ℝ) ≠ 0)] at this
  have aq : |(q : ℝ)| ≤ 3 := by
    rw [abs_le]; constructor
    · have : ((-2 : ℤ) : ℝ) ≤ q := by exact_mod_cast qlo
      push_cast at this; linarith only [this]
    · exact_mod_cast qhi
  obtain ⟨Qf, Qv⟩ : Fin32 (lgmQ m (lgmI m x)) ∧ F32.val (lgmQ m (lgmI m x)) = q := by
    have e : F32.val (lgmW (0x4b400000#32 + BitVec.ofNat 32 n)) - F32.val (lgmW 0x4b400004#32) = q := by
      rw [qv0, o4v, en]; ring
    have := subM32 m qf0 o4f (by rw [e]; exact gq) (by rw [e]; exact aq.trans (by norm_num))
    unfold lgmQ; rw [hib, hnb]; exact ⟨this.1, this.2.trans e⟩
  have cq : |c - q| ≤ (((|(i : ℤ) - 19 - 8 * q| : ℤ)) : ℝ) / 8 := by
    have e : c - q = (((i : ℤ) - 19 - 8 * q : ℤ) : ℝ) / 8 := by rw [hc]; push_cast; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), Int.cast_abs]
  have hq9 : |F32.val x - q| ≤ 9 / 16 := by
    have h1 := abs_sub_le (F32.val x) c q
    have h2 : ((|(i : ℤ) - 19 - 8 * q| : ℤ) : ℝ) ≤ 4 := by exact_mod_cast q4
    linarith only [h1, hd, cq, h2]
  have gt : F32.OnGrid (F32.val x - q) := by
    refine onGrid_diff gx gq ?_
    by_cases q0 : q = 0
    · left; rw [q0]; norm_num
    right
    by_cases q1 : q = 1 ∨ q = -1
    · have h2 : ((|(i : ℤ) - 19 - 8 * q| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast q13 q1
      have h1 := abs_sub_le (F32.val x) c q
      have e1 : |(q : ℝ)| = 1 := by rcases q1 with h | h <;> rw [h] <;> norm_num
      rw [e1]; linarith only [h1, hd, cq, h2]
    · have h2 : (2 : ℝ) ≤ |(q : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast (show (2 : ℤ) ≤ |q| by
          rcases le_abs'.1 (show (1 : ℤ) ≤ |q| by have := abs_pos.2 q0; omega) with h | h
          · rw [abs_of_nonpos (by omega)]; omega
          · rw [abs_of_nonneg (by omega)]; omega)
      linarith only [hq9, h2]
  obtain ⟨tf, tv⟩ := subM32 m hx Qf (by rw [Qv]; exact gt) (by rw [Qv]; exact hq9.trans (by norm_num))
  rw [Qv] at tv
  have htlt : 1 / 2 ^ 126 ≤ |F32.val x - q| := by
    have Tf' : Fin32 (lgmT m x) := tf
    have tv' : F32.val (lgmT m x) = F32.val x - q := tv
    have hw : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits (lgmT m x) % 2 ^ 31 := by
      unfold lgmNormal lgmWd at ht
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt _),
        show (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, show lgmTm.toNat = 2 ^ 23 - 1 from rfl] at ht
      omega
    have hc : F32.wordAbs32 (2 ^ 23) = 1 / 2 ^ 126 := by unfold F32.wordAbs32; norm_num
    obtain ⟨-, c2, c3⟩ := F32.word_cmp32 Tf' (c := 2 ^ 23) le_rfl
    rw [tv', hc] at c2 c3
    rcases hw.eq_or_lt with h | h
    · exact (c2 h.symm).ge
    · exact (c3 h).le
  have hne : F32.val x ≠ q := fun he => by
    rw [he, sub_self, abs_zero] at htlt
    exact absurd htlt (not_le.2 (by positivity))
  exact ⟨hx, hi44, hd, hf64, hv64, hq9, hne, tf, tv, htlt⟩

/-! ## The kernel -/

/-- The bounds of the scheme of a cell in any mode. -/
def lcellMOK (ws : List ℕ) : Bool :=
  est12.okM (-1 / 16) (1 / 16) (ws.map dq) &&
    decide ((est12.bndM (-1 / 16) (1 / 16) (ws.map dq)).mag ≤ 9 / 10) &&
    decide ((est12.bndM (-1 / 16) (1 / 16) (ws.map dq)).e ≤ 1 / 2 ^ 50)

/-- **A cell** in any mode: absolute accuracy `33/2^53`. -/
theorem lcellM_spec (m : Mode) {W : TMod} (hW : LogGammaWTM W) {ws : List ℕ} {i : ℕ} {C : PoleCell}
    (hok : lcellOK W ws i C = true) (hM : lcellMOK ws = true) (hi : i < 44) {h : Binary64}
    (hf : Fin64 h) (hr : |val h| ≤ 1 / 16) {x : ℝ} (hx : x = (((i : ℤ) - 19 : ℤ) : ℝ) / 8 + val h)
    (ht : |x - cellQ i| ≤ 9 / 16) (h0 : x - cellQ i ≠ 0) :
    Fin64 (est12.fltM m h ws) ∧ |val (est12.fltM m h ws)| ≤ 1 ∧
      |val (est12.fltM m h ws) - Real.log (|cellR (cellQ i) x|)| ≤ 33 / 2 ^ 53 := by
  obtain ⟨-, -, hrn⟩ := lcellOK_spec hW hok hi hf hr hx ht h0
  simp only [lcellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfin, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hT⟩, -⟩, he⟩ := hok
  simp only [lcellMOK, Bool.and_eq_true, decide_eq_true_eq] at hM
  obtain ⟨⟨hTM, hmM⟩, heM⟩ := hM
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have a1 : (((-1 / 16 : ℚ)) : ℝ) ≤ val h := by push_cast; linarith only [h1]
  have a2 : val h ≤ (((1 / 16 : ℚ)) : ℝ) := by push_cast; exact h2
  have hn := Tr.spec hf a1 a2 (getD_dq hfin) est12 hT
  have hm := Tr.specM m hf a1 a2 (getD_dq hfin) est12 hTM
  have mm := hm.abs_le.2.1
  obtain ⟨-, -, -, ne⟩ := hn
  obtain ⟨mf, -, -, me⟩ := hm
  have he' := (Rat.cast_le (K := ℝ)).2 he
  have heM' := (Rat.cast_le (K := ℝ)).2 heM
  have hmM' := (Rat.cast_le (K := ℝ)).2 hmM
  push_cast at he' heM' hmM'
  refine ⟨mf, ?_, ?_⟩
  · have h3 : (9 : ℝ) / 10 + 1 / 2 ^ 50 ≤ 1 := by norm_num
    linarith only [mm, hmM', heM', h3]
  have t1 := abs_sub_le (val (est12.fltM m h ws)) (est12.real (val h) (ws.map dq)) (val (est12.flt h ws))
  have t2 := abs_sub_le (val (est12.fltM m h ws)) (val (est12.flt h ws)) (Real.log (|cellR (cellQ i) x|))
  rw [abs_sub_comm (est12.real (val h) (ws.map dq))] at t1
  have tot : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 50 + 17 / 2 ^ 53 ≤ 33 / 2 ^ 53 := by norm_num
  linarith only [t1, t2, ne, me, he', heM', hrn, tot]

/-- The check of an exception `(w, z)` in the mode `m`: in a cell, the result is that of the
rounding of `z`. -/
noncomputable def lgmSameOK (m : Mode) (T U : List (BitVec 64)) (Q : List ℕ) (p : ℕ × ℕ) : Bool :=
  !decide (lgmIn m (ExecFloat.Binary.ofNatBits p.1)) ||
    decide (ExecFloat.Binary.toNatBits (rndM m (lgmKer m T U Q (ExecFloat.Binary.ofNatBits p.1))) =
      ExecFloat.Binary.toNatBits (rndM m (f64w p.2)))

/-- The rounding modes of C. -/
def lgmCMode (m : Mode) : Prop := m = .nearest ∨ m = .down ∨ m = .up ∨ m = .towardZero

/-- The checks of an instance. -/
structure LgmOK (T U : List (BitVec 64)) (Q : List ℕ) (W : TMod) (X : List (ℕ × ℕ))
    (near : List (ℕ × ℕ × Bool)) : Prop where
  tm : LogGammaWTM W
  log : LgOK U Q
  logM : lgQMOK Q = true
  cells : ∀ i < 44, ∃ C, lcellOK W (row16 T 12 (BitVec.ofNat 32 i)) i C = true
  cellsM : ∀ i < 44, lcellMOK (row16 T 12 (BitVec.ofNat 32 i)) = true
  cover : lgCover near X = true
  excOK : lgExcOK X near = true
  same : ∀ m : Mode, lgmCMode m → X.all (lgmSameOK m T U Q) = true

/-- **The kernel** in a cell. -/
theorem lgmKer_spec {T U : List (BitVec 64)} {Q : List ℕ} {W : TMod} {X : List (ℕ × ℕ)}
    {near : List (ℕ × ℕ × Bool)} (h : LgmOK T U Q W X near) {m : Mode} {x : Binary32}
    (hin : lgmIn m x) :
    Fin64 (lgmKer m T U Q x) ∧ |val (lgmKer m T U Q x)| ≤ 2 ^ 20 ∧
      |val (lgmKer m T U Q x) - lgam (F32.val x)| ≤ (11 * |lgam (F32.val x)| + 58) / 2 ^ 53 ∧
      (|F32.val x| < 1 / 2 ^ 18 → 3 ≤ |lgam (F32.val x)|) := by
  obtain ⟨hx, hi, hd, hrf, hrv, hq, hne, tf, tv, t18⟩ := lgm_red hin
  have hreg : Reg (F32.val x) := fun n hn => by
    have h1 := hq
    set i := (lgmI m x).toNat with hid
    have hc : ∀ i < 44, -2 ≤ cellQ i ∧ cellQ i ≤ 3 := by decide
    -- an integer of a cell is its pole
    have e : (-n : ℤ) = cellQ i := by
      have h2 := abs_le.1 h1
      rw [hn] at h2
      have a1 : ((-n - cellQ i : ℤ) : ℝ) ≤ 9 / 16 := by push_cast; linarith only [h2.2]
      have a2 : -(9 / 16) ≤ ((-n - cellQ i : ℤ) : ℝ) := by push_cast; linarith only [h2.1]
      have b1 : (-n - cellQ i : ℤ) < 1 := by
        exact_mod_cast a1.trans_lt (by norm_num : (9 : ℝ) / 16 < 1)
      have b2 : -1 < (-n - cellQ i : ℤ) := by
        exact_mod_cast (by norm_num : (-1 : ℝ) < -(9 / 16)).trans_le a2
      omega
    apply hne; rw [hn, ← e]; push_cast; ring
  obtain ⟨C, hC⟩ := h.cells _ hi
  set i := (lgmI m x).toNat with hid
  have hib : lgmI m x = BitVec.ofNat 32 i := by rw [hid, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨Lf, L1, Le⟩ := lcellM_spec m h.tm hC (h.cellsM _ hi) hi (h := lgmH m x) hrf
    (by rw [hrv]; exact hd) (x := F32.val x) (by rw [hrv]; ring) hq (sub_ne_zero.2 hne)
  obtain ⟨vf, vv, v1, v2⟩ : F32.Fin32 (lgmV m x) ∧
      |cellR (cellQ i) (F32.val x)| = |Real.Gamma (F32.val x)| * F32.val (lgmV m x) ∧
      1 / 2 ^ 126 ≤ F32.val (lgmV m x) ∧ F32.val (lgmV m x) ≤ 1 := by
    have hc : ∀ j : ℕ, j < 44 → (cellQ j ≤ 0 ↔ j < 24) := by decide
    unfold lgmV
    rw [← hid]
    by_cases h24 : i < 24
    · have h9 : |F32.val x - cellQ i| ≤ 1 := hq.trans (by norm_num)
      rw [ite_eq_left h24, F32.val_abs tf, tv]
      refine ⟨F32.abs_fin tf, ?_, t18, h9⟩
      unfold cellR; rw [ite_eq_left ((hc i hi).2 h24), abs_mul]
    · obtain ⟨wf, ov⟩ : F32.Fin32 (lgmW 0x3f800000#32) ∧ F32.val (lgmW 0x3f800000#32) = 1 := by
        obtain ⟨f, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
        exact ⟨f, v.trans (by norm_num)⟩
      rw [ite_eq_right h24, ov]
      refine ⟨wf, ?_, (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two), le_rfl⟩
      unfold cellR; rw [ite_eq_right fun h => h24 ((hc i hi).1 h)]; ring
  obtain ⟨yf, oe⟩ := lgmOut_spec m h.log h.logM vf v1 v2 Lf L1
  have hker : lgmKer m T U Q x = lgmOut m U Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (lgmV m x)))
      (est12.fltM m (lgmH m x) (row16 T 12 (BitVec.ofNat 32 i))) := by unfold lgmKer; rw [hib]
  rw [← hker] at yf oe
  have hv0 : F32.val (lgmV m x) ≠ 0 := (lt_of_lt_of_le (by positivity) v1).ne'
  have hl : lgam (F32.val x) = Real.log |cellR (cellQ i) (F32.val x)| - Real.log (F32.val (lgmV m x)) := by
    rw [vv, Real.log_mul (abs_ne_zero.2 (_root_.Real.Gamma_ne_zero hreg)) hv0]; unfold lgam; ring
  set l := lgam (F32.val x)
  set lv := Real.log (F32.val (lgmV m x))
  set lR := Real.log |cellR (cellQ i) (F32.val x)|
  set L := val (est12.fltM m (lgmH m x) (row16 T 12 (BitVec.ofNat 32 i)))
  set y := val (lgmKer m T U Q x)
  have e1 : y - l = (y - (L - lv)) + (L - lR) := by rw [hl]; ring
  have e2 : lv = (L - l) - (L - lR) := by rw [hl]; ring
  have a1 : |lv| ≤ |L| + |l| + |L - lR| := by
    rw [e2]; exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have a2 : |y - l| ≤ |y - (L - lv)| + |L - lR| := by rw [e1]; exact abs_add_le _ _
  have t1 : (33 : ℝ) / 2 ^ 53 ≤ 1 / 100 := by norm_num
  have b1 : |lv| ≤ 2 ^ 18 := by
    have hvp : 0 < F32.val (lgmV m x) := lt_of_lt_of_le (by positivity) v1
    have h1 := Real.log_le_log (by positivity) v1
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    rw [abs_of_nonpos (Real.log_nonpos hvp.le v2)]
    push_cast at h1
    exact (by linarith only [h1, h2] : -lv ≤ 126).trans (by norm_num)
  have tiny : |F32.val x| < 1 / 2 ^ 18 → 3 ≤ |l| := fun hx18 => by
    have hq0 : cellQ i = 0 := by
      have h3 := abs_sub_abs_le_abs_sub (cellQ i : ℝ) (F32.val x)
      rw [abs_sub_comm] at h3
      have h4 : (1 : ℝ) / 2 ^ 18 + 9 / 16 < 1 := by norm_num
      have h5 : |(cellQ i : ℝ)| < 1 := by linarith only [h3, hq, hx18, h4]
      rw [← Int.cast_abs] at h5
      have h6 : |cellQ i| < 1 := by exact_mod_cast h5
      exact Int.abs_lt_one_iff.1 h6
    have h24 : i < 24 := by
      have hc : ∀ j : ℕ, j < 44 → (cellQ j ≤ 0 ↔ j < 24) := by decide
      exact (hc i hi).1 hq0.le
    have ev : F32.val (lgmV m x) = |F32.val x| := by
      unfold lgmV
      rw [← hid, ite_eq_left h24, F32.val_abs tf, tv, hq0, Int.cast_zero, sub_zero]
    have h1 := Real.log_le_log (lt_of_lt_of_le (by positivity) v1) (ev.le.trans hx18.le)
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    push_cast at h1
    have h3 : lv ≤ -12 := by
      change Real.log (F32.val (lgmV m x)) ≤ -12
      linarith only [h1, h2]
    have h4 : |l| + |L| + |L - lR| ≥ |lv| := by linarith only [a1]
    have h5 : (33 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
    rw [abs_of_nonpos (h3.trans (by norm_num))] at h4
    linarith only [h3, h4, L1, Le, h5]
  refine ⟨yf, ?_, (a2.trans (add_le_add oe Le)).trans ?_, tiny⟩
  · have a3 := abs_sub_abs_le_abs_sub y (L - lv)
    have a4 := abs_sub L lv
    have t2 : (11 * |lv| + 5 * |L| + 8) / 2 ^ 53 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (by linarith only [b1, L1] : _ ≤ (11 * 2 ^ 18 + 5 * 1 + 8 : ℝ)).trans (by norm_num)
    have t3 : (2 : ℝ) ^ 18 + 1 + 1 ≤ 2 ^ 20 := by norm_num
    linarith only [a3, a4, t2, t3, oe, b1, L1]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [a1, Le, L1, t1]) (by positivity)

/-- The inputs of the pole arm are negative integers. -/
private theorem pole_int {x : Binary32} (h : lgmPole x) :
    Fin32 x ∧ ∃ n : ℕ, 0 < n ∧ F32.val x = -(n : ℝ) := by
  have hw := F32.bits32_lt x
  have h' : 0xcb000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xff800000 := by
    unfold lgmPole lgmWd at h
    have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hw)
    rw [BitVec.toNat_sub, e,
      show (0xcb000000#32 : BitVec 32).toNat = 0xcb000000 from rfl,
      show (0x34800000#32 : BitVec 32).toNat = 0x34800000 from rfl] at h
    omega
  have xf : Fin32 x := (F32.fin_iff_word x).2 (by omega)
  refine ⟨xf, (2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23) *
    2 ^ (ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 - 150), by positivity, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 150 + k :=
    Nat.exists_eq_add_of_le (by omega)
  rw [F32.val_of_word x xf (by omega), ite_eq_left (by omega), hk,
    show (((150 + k : ℕ) : ℤ) - 150) = (k : ℤ) by push_cast; ring, zpow_natCast,
    show 150 + k - 150 = k by omega]
  push_cast; ring

/-- **The program in every mode**, from the checks, the axiom's statement and the program `g` of
every mode. -/
theorem lgm_spec {T U : List (BitVec 64)} {Q : List ℕ} {W : TMod} {X : List (ℕ × ℕ)}
    {near : List (ℕ × ℕ × Bool)} {g : Fn1} (h : LgmOK T U Q W X near) (hax : LgammafCell near)
    (hg : ∀ m, LgammaSpec32RM m (g.runM m)) (cold name : String) (m : Mode)
    (hm : lgmCMode m) : LgammaSpec32RM m ((lgmFn T U Q cold g name).runM m) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hg m
  have hrun := lgmFn_runM T U Q cold g name m
  have pole : ∀ x : Binary32, lgmPole x → (lgmFn T U Q cold g name).runM m x = g.runM m x :=
    fun x hp => by
      obtain ⟨xf, n, n0, hv⟩ := pole_int hp
      rw [hrun, ite_eq_left hp, g9 x xf n n0 hv]
      rfl
  have off : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ ∀ n : ℤ, F32.val x ≠ n) →
      (lgmFn T U Q cold g name).runM m x = g.runM m x := fun x hx => by
    by_cases hp : lgmPole x
    · exact pole x hp
    rw [hrun, ite_eq_right hp, ite_eq_right]
    intro hi
    obtain ⟨xf, hi44, -, -, -, hq, hne, -⟩ := lgm_red hi.1
    refine hx ⟨xf, fun n hn => ?_⟩
    have h2 := abs_le.1 hq
    rw [hn] at h2
    set q := cellQ (lgmI m x).toNat
    have b1 : (n - q : ℤ) < 1 := by
      have : ((n - q : ℤ) : ℝ) < 1 := by push_cast; linarith only [h2.2]
      exact_mod_cast this
    have b2 : -1 < (n - q : ℤ) := by
      have : (-1 : ℝ) < ((n - q : ℤ) : ℝ) := by push_cast; linarith only [h2.1]
      exact_mod_cast this
    exact hne (by rw [hn, show n = q by omega])
  have offw : ∀ (w : ℕ) (q : ℤ), F32.decodes w q = true →
      (lgmFn T U Q cold g name).runM m (ExecFloat.Binary.ofNatBits w) =
        g.runM m (ExecFloat.Binary.ofNatBits w) := fun w q hw =>
    off _ fun h => h.2 q (by rw [(F32.of_decodes hw).2]; push_cast; rfl)
  refine ⟨fun x hx hreg => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · by_cases hp : lgmPole x
    · rw [pole x hp]; exact g1 x hx hreg
    rw [hrun, ite_eq_right hp]
    split_ifs with hi
    swap
    · exact g1 x hx hreg
    replace hi := hi.1
    obtain ⟨-, hi44, hd, -, -, hq, hne, -, -, t18⟩ := lgm_red hi
    obtain ⟨yf, ym, ye, tl⟩ := lgmKer_spec h hi
    have i0 : (0 : ℝ) ≤ (lgmI m x).toNat := Nat.cast_nonneg _
    have i1 : ((lgmI m x).toNat : ℝ) ≤ 43 := by
      exact_mod_cast (by omega : (lgmI m x).toNat ≤ 43)
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    push_cast at d1 d2
    have x1 : -5 / 2 ≤ F32.val x := by linarith only [d1, i0]
    have x2 : F32.val x < 13 / 2 := by linarith only [d2, i1]
    have xint : ∀ n : ℤ, F32.val x ≠ n := fun n hn => by
      have h2 := abs_le.1 hq
      rw [hn] at h2
      set q := cellQ (lgmI m x).toNat
      have b1 : (n - q : ℤ) < 1 := by
        have : ((n - q : ℤ) : ℝ) < 1 := by push_cast; linarith only [h2.2]
        exact_mod_cast this
      have b2 : -1 < (n - q : ℤ) := by
        have : (-1 : ℝ) < ((n - q : ℤ) : ℝ) := by push_cast; linarith only [h2.1]
        exact_mod_cast this
      exact hne (by rw [hn, show n = q by omega])
    have hB : (11 * |lgam (F32.val x)| + 58) / 2 ^ 53 ≤ lgB (F32.val x) (lgam (F32.val x)) := by
      have l0 := abs_nonneg (lgam (F32.val x))
      unfold lgB
      rw [ite_eq_right (not_le.2 (x2.trans (by norm_num))),
        ite_eq_right (not_lt.2 ((by norm_num : (-85 / 2 : ℝ) ≤ -5 / 2).trans x1))]
      rw [div_le_iff₀ (by positivity)]
      by_cases hx18 : |F32.val x| < 1 / 2 ^ 18
      · have h3 := tl hx18
        rw [ite_eq_left hx18]
        ring_nf
        linarith only [h3]
      · rw [ite_eq_right hx18, ite_eq_left ⟨x1, x2⟩]
        ring_nf
        linarith only [l0]
    have hc := hax x hx (x2.trans (by norm_num)) hreg (by exact_mod_cast xint 1)
      (by exact_mod_cast xint 2)
    set l := lgam (F32.val x)
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | some v =>
      obtain ⟨n, s⟩ := v
      rw [hl] at hc
      obtain ⟨c1, c2, cs⟩ := hc
      have hcov := List.all_eq_true.1 h.cover (ExecFloat.Binary.toNatBits x)
        (List.mem_map_of_mem (f := Prod.fst) (lookup_mem hl))
      simp only [List.contains_iff_mem, List.mem_map] at hcov
      obtain ⟨p, hpX, hp1⟩ := hcov
      have hsm := List.all_eq_true.1 (h.same m hm) p hpX
      unfold lgmSameOK at hsm
      rw [hp1, ExecFloat.Binary.ofNatBits_toNatBits] at hsm
      simp only [hi, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hsm
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndM m (lgmKer m T U Q x)), hsm,
        ExecFloat.Binary.ofNatBits_toNatBits]
      have hp := List.all_eq_true.1 h.excOK p hpX
      simp only [Bool.and_eq_true] at hp
      have hpc := hp.2
      rw [hp1, hl] at hpc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      have hz0 : val (f64w p.2) ≠ 0 := by
        intro hz; rw [hz, abs_zero] at z1
        exact absurd z1 (not_lt.2 (g25_nonneg n))
      exact F32.isRound_of_cell_signed m n zf hz0 (zs.trans cs.symm) zmax z1 z2 c1 c2
    | none =>
      rw [hl] at hc
      obtain ⟨n, c1, c2⟩ := hc
      have hle : |val (lgmKer m T U Q x) - l| ≤ lgB (F32.val x) l := ye.trans hB
      obtain ⟨y1, y2, y0, ys⟩ := cell_of_close c1 c2 hle
      refine F32.isRound_of_cell_signed m n yf y0 ys (ym.trans (by
          rw [F32.maxR, F32.posMax_eq]; norm_num)) y1 y2
        (by linarith only [c1, lgB_nonneg (F32.val x) l])
        (by linarith only [c2, lgB_nonneg (F32.val x) l])
  · rw [off x fun h => F32.nan_not_fin hx h.1]; exact g2 x hx
  · rw [show zero32 = ExecFloat.Binary.ofNatBits 0 from rfl, offw 0 0 (by decide +kernel)]; exact g3
  · rw [show nzero32 = ExecFloat.Binary.ofNatBits 0x80000000 from rfl,
      offw 0x80000000 0 (by decide +kernel)]; exact g4
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g5
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g6
  · rw [show one32 = ExecFloat.Binary.ofNatBits 0x3f800000 from rfl,
      offw 0x3f800000 1 (by decide +kernel)]; exact g7
  · rw [show two32 = ExecFloat.Binary.ofNatBits 0x40000000 from rfl,
      offw 0x40000000 2 (by decide +kernel)]; exact g8
  · rw [off x fun h => h.2 (-(n : ℤ)) (by rw [hv]; push_cast; ring)]; exact g9 x hx n hn hv

end Mathri.Lgamma
