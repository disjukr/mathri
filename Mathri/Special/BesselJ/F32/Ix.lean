/-
The rows of the binary32 Bessel functions by `x < 49/2`: for `J` the integer nearest to `x` (`ixJ`), for `Y` four rows a binade
below 8 and the nearest integer from there on (`ixY`).
-/
module

public import Mathri.Special.BesselI.F32.Row
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.EndsZ
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `2^52`. -/
def wK : ℕ := 0x4330000000000000

/-- The nearest integer. -/
def nrV (a : Binary64) : BitVec 32 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a + (ExecFloat.Binary.ofNatBits wK : Binary64)))).setWidth 32

def nrIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .u32 := .trunc (.bits64 (.add64 a (.f64 wK)))

/-- The start of the row of `J`, and on `[a, …]`. -/
def ixJ (a : Binary64) : BitVec 32 := nrV a * 13#32
def ixJIR {Γ : List Ty} : Exp (.f64 :: Γ) .u32 := .imul (nrIR (v# 0)) (.word 13#32)

/-- The start of the row of `Y`, and on `[a, ux, …]`. -/
def ixY (ux : BitVec 32) (a : Binary64) : BitVec 32 :=
  (if ux.toNat < (0x41000000#32).toNat then ux >>> 21 - 0x1f8#32 else nrV a + 8#32) * 13#32
def ixYIR {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .u32 :=
  .let_ "lo" (.isub (.shr (v# 1) 21) (.word 0x1f8#32)) <|
  .let_ "hi" (.iadd (nrIR (v# 1)) (.word 8#32)) <|
  .imul (.ite (.ult (v# 3) (.word 0x41000000#32)) (v# 1) (v# 0)) (.word 13#32)

theorem ixJIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    ixJIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = ixJ a := by
  simp only [ixJIR, nrIR, Exp.evalM, Env.get]; rfl

theorem ixYIR_eval {Γ : List Ty} (ux : BitVec 32) (a : Binary64) (ρ : Env Γ) :
    ixYIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = ixY ux a := by
  unfold ixY
  simp only [ixYIR, nrIR, Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

theorem nrV_spec {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) {N : ℕ} (hN : N ≤ 1000) (h1 : val a < N + 1 / 2) :
    ∃ j ≤ N, (nrV a).toNat = j ∧ (j : ℝ) - 1 / 2 ≤ val a ∧ val a ≤ j + 1 / 2 := by
  obtain ⟨fC, vC⟩ := of_decodes (w := wK) (q := 4503599627370496) (by decide +kernel)
  push_cast at vC
  have hNR : (N : ℝ) ≤ 1000 := by exact_mod_cast hN
  obtain ⟨fk, vk⟩ := add_ok fa fC (by rw [vC, abs_of_nonneg (by linarith only [h0])]; norm_num; linarith only [h1, hNR])
  set k := a + (ExecFloat.Binary.ofNatBits wK : Binary64) with hk
  have g1 : ∀ z : ℤ, 0 ≤ z → z ≤ 2000 → OnGrid (4503599627370496 + (z : ℝ)) := fun z z0 z1 => by
    have := onGrid_int (4503599627370496 + z) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this; exact this
  rw [vC, add_comm] at vk
  have k0 : 4503599627370496 ≤ val k := by
    rw [vk]; exact rn_ge (by simpa using g1 0 le_rfl (by norm_num)) (by linarith only [h0])
  have k1 : val k ≤ 4503599627370496 + (N + 1 : ℕ) := by
    rw [vk]; exact rn_le (by simpa using g1 (N + 1 : ℕ) (by omega) (by omega)) (by push_cast; linarith only [h1])
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fk) 52 (by rw [abs_of_nonneg (by linarith only [k0])]; norm_num; exact k0)
  norm_num at hn
  have n0 : (4503599627370496 : ℤ) ≤ n := by rw [hn] at k0; exact_mod_cast k0
  have n1 : n ≤ 4503599627370496 + (N + 1 : ℕ) := by rw [hn] at k1; exact_mod_cast k1
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = 4503599627370496 + j := ⟨(n - 4503599627370496).toNat, by omega⟩
  have hw := toNatBits_int k fk n hn n0 (by omega)
  have near : |val k - (4503599627370496 + val a)| ≤ 1 / 2 := by
    have r1 := abs_sub_round (val a)
    have r2 : (0 : ℤ) ≤ round (val a) := by
      have : (-1 : ℝ) < round (val a) := by linarith only [(abs_le.1 r1).2, h0]
      have : (-1 : ℤ) < round (val a) := by exact_mod_cast this
      omega
    have r3 : round (val a) ≤ 2000 := by
      have : (round (val a) : ℝ) ≤ 2000 := by linarith only [(abs_le.1 r1).1, h1, hNR]
      exact_mod_cast this
    rw [vk]
    refine (round_nearest (g1 _ r2 r3) _).trans (le_trans (le_of_eq ?_) r1)
    rw [abs_sub_comm]; congr 1; ring
  rw [hn, hj] at near
  push_cast at near
  obtain ⟨n2, n3⟩ := abs_le.1 near
  refine ⟨j, ?_, ?_, by linarith only [n3], by linarith only [n2]⟩
  · have : (j : ℝ) < N + 1 := by linarith only [n3, h1]
    have : j < N + 1 := by exact_mod_cast this
    omega
  · unfold nrV
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← hk]
    omega

theorem ixJ_spec {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a < 49 / 2) :
    ∃ i < 25, (ixJ a).toNat = 13 * i ∧ (i : ℝ) - 1 / 2 ≤ val a ∧ val a ≤ i + 1 / 2 := by
  obtain ⟨j, hj, e, l, u⟩ := nrV_spec fa h0 (N := 24) (by norm_num) (by push_cast; linarith only [h1])
  refine ⟨j, by omega, ?_, l, u⟩
  rw [ixJ, BitVec.toNat_mul, e, show (13#32).toNat = 13 from rfl]; omega

/-- The ends of a row of `Y`, as `lo`, `hi`, `g`. -/
def endY (i : ℕ) : ℕ × ℕ × ℕ :=
  if i < 16 then ((4 + i % 4) * 2 ^ (i / 4), (4 + i % 4) * 2 ^ (i / 4) + 2 ^ (i / 4), 3) else (2 * (i - 8) - 1, 2 * (i - 8) + 1, 1)

private theorem ends16 : ∀ i < 16, F32.wordAbs32 ((0x1f8 + i) * 2 ^ 21) = ((endY i).1 : ℝ) / 2 ^ (endY i).2.2 ∧
    F32.wordAbs32 ((0x1f8 + i + 1) * 2 ^ 21) = ((endY i).2.1 : ℝ) / 2 ^ (endY i).2.2 := by
  intro i hi
  unfold F32.wordAbs32 endY
  interval_cases i <;> norm_num

theorem ixY_spec {x : Binary32} (hx : F32.Fin32 x) (h0 : 1 / 2 ≤ F32.val x) (h1 : F32.val x < 49 / 2)
    {a : Binary64} (fa : Fin64 a) (va : val a = F32.val x) (hs : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    ∃ i < 33, (ixY (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) a).toNat = 13 * i ∧
      ((endY i).1 : ℝ) / 2 ^ (endY i).2.2 ≤ val a ∧ val a ≤ ((endY i).2.1 : ℝ) / 2 ^ (endY i).2.2 := by
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have x0 : 0 < F32.val x := by linarith only [h0]
  have wc := fun c hc => F32.word_cmp32 hx (c := c) hc
  simp only [Nat.mod_eq_of_lt hs, abs_of_pos x0] at wc
  have wh : F32.wordAbs32 0x3f000000 = 1 / 2 := by unfold F32.wordAbs32; norm_num
  have w8 : F32.wordAbs32 0x41000000 = 8 := by unfold F32.wordAbs32; norm_num
  set w := ExecFloat.Binary.toNatBits x
  have hw : 0x3f000000 ≤ w := by
    by_contra h
    have := (wc 0x3f000000 (by norm_num)).1 (not_le.1 h); rw [wh] at this; linarith only [this, h0]
  unfold ixY
  rw [hU, show (0x41000000#32).toNat = 0x41000000 from rfl]
  by_cases h8 : w < 0x41000000
  · rw [ite_eq_left h8]
    refine ⟨w / 2 ^ 21 - 0x1f8, by omega, ?_, ?_⟩
    · rw [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ushiftRight, hU, Nat.shiftRight_eq_div_pow,
        show (13#32).toNat = 13 from rfl, show (0x1f8#32).toNat = 0x1f8 from rfl]; omega
    · obtain ⟨e1, e2⟩ := ends16 (w / 2 ^ 21 - 0x1f8) (by omega)
      rw [← e1, ← e2, va]
      have le : ∀ c, 2 ^ 23 ≤ c → c ≤ w → F32.wordAbs32 c ≤ F32.val x := fun c hc h => by
        rcases h.eq_or_lt with h | h
        · exact ((wc c hc).2.1 h.symm).ge
        · exact ((wc c hc).2.2 h).le
      exact ⟨le _ (by omega) (by omega), ((wc _ (by omega)).1 (by omega)).le⟩
  · rw [ite_eq_right h8]
    have h8' : 8 ≤ F32.val x := by
      rw [← w8]
      rcases (not_lt.1 h8).eq_or_lt with h | h
      · exact ((wc _ (by norm_num)).2.1 h.symm).ge
      · exact ((wc _ (by norm_num)).2.2 h).le
    obtain ⟨j, hj, e, l, u⟩ := nrV_spec fa (by rw [va]; exact x0.le) (N := 24) (by norm_num) (by rw [va]; push_cast; linarith only [h1])
    have j8 : 8 ≤ j := by
      have : (7 : ℝ) < j := by rw [va] at u; linarith only [u, h8']
      have : 7 < j := by exact_mod_cast this
      omega
    refine ⟨j + 8, by omega, ?_, ?_⟩
    · rw [BitVec.toNat_mul, BitVec.toNat_add, e, show (13#32).toNat = 13 from rfl, show (8#32).toNat = 8 from rfl]; omega
    · rw [show endY (j + 8) = (2 * j - 1, 2 * j + 1, 1) by unfold endY; rw [ite_eq_right (by omega), Nat.add_sub_cancel]]
      dsimp only
      rw [Nat.cast_sub (by omega)]; push_cast
      constructor <;> linarith only [l, u]

/-- A binary32 from `1/2` on is a multiple of `2^-24`. -/
theorem grid24 {x : Binary32} (hx : F32.Fin32 x) (h : 1 / 2 ≤ |F32.val x|) : ∃ n : ℤ, 2 ^ 24 * F32.val x = n := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-1) (by norm_num at h ⊢; exact h)
  exact ⟨n, by rw [hn]; norm_num; ring⟩

end Mathri.Special.BesselJ.F32
