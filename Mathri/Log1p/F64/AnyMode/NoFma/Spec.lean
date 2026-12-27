/-
The programs of `Mathri.Log1p.F64.AnyMode.NoFma.Fn` from `2^-56` on, in any rounding mode: the values
`h`, `l` and the width `e` of the two arms (`lpH`, `lpL`, `lpE`) keep what the ends need
(`lp_end`), and `cr` and `pN` compute the test and `fixDD` on them.
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.Front
public import Mathri.Log.F64.AnyMode.NoFma.Fns
public import Mathri.Log1p.Spec
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log.LFN Mathri.NoFma
  Mathri.Log1p.AnyMode FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The values -/

/-- `|x| < b`, on the word. -/
def AxLt (x : Binary64) (b : BitVec 64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < b.toNat

instance (x : Binary64) (b : BitVec 64) : Decidable (AxLt x b) := by unfold AxLt; infer_instance

/-- `h` from `2^-56` on. -/
noncomputable def lpH (A : LPN) (m : Mode) (x : Binary64) : Binary64 :=
  if AxLt x wLpSmall then lnaHi m (d64 0) (smT A m x)
  else lnaHi m (lnaS m A.P (bigU m x)) (lnaT m A.e A.P A.N (bigU m x))

/-- `l` from `2^-56` on. -/
noncomputable def lpL (A : LPN) (m : Mode) (x : Binary64) : Binary64 :=
  if AxLt x wLpSmall then lnaLw m A.P x (d64 0) (smT A m x) (smA A m x)
  else lnaLw m A.P (lnaV m A.P (bigU m x)) (lnaS m A.P (bigU m x))
    (lnaT m A.e A.P A.N (bigU m x)) (bigA A m x)

/-- The width of the test from `2^-56` on. -/
noncomputable def lpE (A : LPN) (m : Mode) (x : Binary64) : Binary64 :=
  if AxLt x wLpSmall then lnaE m A.P x (lpH A m x)
  else lnaE m A.P (lnaV m A.P (bigU m x)) (lpH A m x)

/-- The inputs of the two arms. -/
theorem small_range {x : Binary64} (hx : Fin64 x) (h : AxLt x wLpSmall) : |val x| ≤ 1 / 2 ^ 8 := by
  unfold AxLt at h
  rw [ax_toNat] at h
  have := abs_lt_of_ax hx (T := 1015) (by norm_num) (lt_of_lt_of_le h (by decide +kernel))
  refine this.le.trans ?_
  rw [show (((1015 : ℕ) : ℤ) - 1023) = -8 by norm_num]
  norm_num

theorem big_range {x : Binary64} (hx : Fin64 x) (h : ¬ AxLt x wLpSmall) : 1 / 2 ^ 8 ≤ |val x| := by
  unfold AxLt at h
  rw [ax_toNat, not_lt] at h
  have := le_abs_of_ax hx (T := 1015) (by norm_num) (by norm_num) (le_trans (by decide +kernel) h)
  rw [show (((1015 : ℕ) : ℤ) - 1023) = -8 by norm_num] at this
  refine le_trans ?_ this
  norm_num

theorem tiny_range {x : Binary64} (hx : Fin64 x) (h : ¬ AxLt x wLpTiny) : 1 / 2 ^ 56 ≤ |val x| := by
  unfold AxLt at h
  rw [ax_toNat, not_lt] at h
  have := le_abs_of_ax hx (T := 967) (by norm_num) (by norm_num) (le_trans (by decide +kernel) h)
  rw [show (((967 : ℕ) : ℤ) - 1023) = -56 by norm_num] at this
  refine le_trans ?_ this
  norm_num

/-- What the constants need: the tables, the polynomial and the width. -/
structure LPNOK (A : LPN) (L : ℝ) : Prop where
  all : LFAllN A.P A.N L
  base : A.e = true → L = 1
  poly : ∃ B φ cE p0 p1 p2 p3 p4 p5 : ℚ, LFPoly A.P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5 ∧
    decodes (lnaW A.P) (4 * cE / 2 ^ 53) = true ∧ 11 * (B : ℝ) + φ ≤ 99 / 10

/-- **The values** from `2^-56` on, in any mode. -/
theorem lp_end (m : Mode) {A : LPN} {L : ℝ} (hA : LPNOK A L) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 < val x) (h0 : ¬ AxLt x wLpTiny) :
    ∃ M, LNAEnd (lpH A m x) (lpL A m x) (lpE A m x) (Real.log (1 + val x) / L) M ∧
      |val (lpH A m x) + val (lpL A m x) - Real.log (1 + val x) / L| ≤
        (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.log (1 + val x) / L| := by
  obtain ⟨B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hcE, hB⟩ := hA.poly
  by_cases h : AxLt x wLpSmall
  · have F := sm_front m hA.all hA.base hx (tiny_range hx h0) (small_range hx h)
    have E := lna_end m hQ hcE F
    refine ⟨|val (d64 0) + val (smT A m x)|, ?_⟩
    simp only [lpE, lpH, lpL, h, ↓reduceIte]
    exact ⟨E.1, E.2 hB⟩
  · have F := big_front m hA.all hA.base hx h1 (big_range hx h)
    have E := lna_end m hQ hcE F
    refine ⟨|val (lnaS m A.P (bigU m x)) + val (lnaT m A.e A.P A.N (bigU m x))|, ?_⟩
    simp only [lpE, lpH, lpL, h, ↓reduceIte]
    exact ⟨E.1, E.2 hB⟩

/-- `cr`'s value from `2^-56` on is NaN or rounded in the mode. -/
theorem lp_cr (m : Mode) {A : LPN} {L : ℝ} (hA : LPNOK A L) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 < val x) (h0 : ¬ AxLt x wLpTiny) :
    lcrTest m (lpH A m x) (lpL A m x) (lpE A m x) = altNaN64 ∨
      IsRound m (Real.log (1 + val x) / L) (lcrTest m (lpH A m x) (lpL A m x) (lpE A m x)) := by
  obtain ⟨M, E, -⟩ := lp_end m hA hx h1 h0
  exact lcrTest_spec m E.fh E.fl E.fe le_rfl E.e0 E.e1 E.hl E.hH E.hm E.hY1 E.hY2

/-- `pN`'s value from `2^-56` on is faithful. -/
theorem lp_pn (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {A : LPN} {L : ℝ}
    (hA : LPNOK A L) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (h0 : ¬ AxLt x wLpTiny) :
    Fin64 (fixDD m (lpH A m x) (lpL A m x)) ∧
      |val (fixDD m (lpH A m x) (lpL A m x)) - Real.log (1 + val x) / L| ≤
        ulp (Real.log (1 + val x) / L) := by
  obtain ⟨M, E, hV⟩ := lp_end m hA hx h1 h0
  have t1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 62 := by
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t2 : (2 : ℝ) ^ 11 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have M0 := E.hM0
  have h1h : 1 / 2 ^ 62 ≤ |val (lpH A m x)| := by
    have := E.hh
    linarith only [this, M0]
  have hY : (2 : ℝ) ^ (-1000 : ℤ) ≤ |Real.log (1 + val x) / L| := by
    have := E.hY
    exact t1.trans (by linarith only [this, M0])
  exact fixDD_faithful hm E.fh E.fl (t1.trans h1h) (E.hH.trans t2) E.hlh hY hV

/-! ## The programs -/

private theorem test_evalM (m : Mode) (pool : Nat → Binary32) (P : LFWords) {Γ : List Ty}
    (l v2 h : Binary64) (ρ : Env Γ) :
    (lnaTestIR P).evalM m pool (.cons l (.cons v2 (.cons h ρ))) =
      lcrTest m h l (ExecFloat.Binary.add (ExecFloat.Binary.mul v2 (d64 (lnaW P)) m)
        (ExecFloat.Binary.mul (lfAbs h) (d64 lnaW67) m) m) := by
  simp only [lnaTestIR, lnaWidthIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold lcrTest lfAbs d64 altNaN64
  dsimp only

theorem bigIR_evalM (m : Mode) (pool : Nat → Binary32) (A : LPN) {Γ : List Ty} {τ : Ty}
    (pre : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ → Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ)
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: Γ) τ) (x : Binary64) (ρ : Env Γ) :
    (bigIR A pre body).evalM m pool (.cons x ρ) = (pre (bigTailIR A body)).evalM m pool
      (.cons (bigC m x) (.cons (bigU m x) (.cons (bigOne x) (.cons x ρ)))) := by
  simp only [bigIR, Exp.evalM, Env.get, decide_eq_true_eq, bigC, bigU, bigOne]

/-- The arm `|x| ≥ 2^-8` with the test. -/
theorem bigCR_evalM (m : Mode) (pool : Nat → Binary32) (A : LPN) (x : Binary64)
    (h : ¬ AxLt x wLpSmall) :
    (bigIR A id (crEndIR A)).evalM m pool (.cons x .nil) =
      lcrTest m (lpH A m x) (lpL A m x) (lpE A m x) := by
  rw [bigIR_evalM]
  simp only [id_eq, bigTailIR_evalM, crEndIR, test_evalM, lpE, lpH, lpL, h, ↓reduceIte, lnaE]

theorem smallCR_evalM (m : Mode) (pool : Nat → Binary32) (A : LPN) (x : Binary64)
    (h : AxLt x wLpSmall) :
    (smallIR A (crEndIR A)).evalM m pool (.cons x .nil) =
      lcrTest m (lpH A m x) (lpL A m x) (lpE A m x) := by
  simp only [smallIR_evalM, crEndIR, test_evalM, lpE, lpH, lpL, h, ↓reduceIte, lnaE]

theorem bigPN_evalM (m : Mode) (pool : Nat → Binary32) (A : LPN) (x : Binary64)
    (h : ¬ AxLt x wLpSmall) :
    (bigIR A id pnEndIR).evalM m pool (.cons x .nil) = fixDD m (lpH A m x) (lpL A m x) := by
  rw [bigIR_evalM]
  simp only [id_eq, bigTailIR_evalM, lpH, lpL, h, ↓reduceIte]
  rfl

theorem smallPN_evalM (m : Mode) (pool : Nat → Binary32) (A : LPN) (x : Binary64)
    (h : AxLt x wLpSmall) :
    (smallIR A pnEndIR).evalM m pool (.cons x .nil) = fixDD m (lpH A m x) (lpL A m x) := by
  simp only [smallIR_evalM, lpH, lpL, h, ↓reduceIte]
  rfl

end Mathri.Log1p.AnyMode.NoFma
