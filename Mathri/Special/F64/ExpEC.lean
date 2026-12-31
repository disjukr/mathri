/-
`Mathri.Exp.expE` with FMA, for the special functions whose kernels take `e^x` as one binary64 in any
rounding mode (`silu`, `gelu`, `erfi`): the table and polynomial of `exp` of every mode with its FMAs
(`Mathri.Exp.expTQ false`), then

    E = fma(t, q, t)

`expC fm` and `expCIR fm` choose between it and `expE`, and `expC_spec` holds for both, with the
statement of `Mathri.Exp.expE_spec`.
-/
module

public import Mathri.Exp.F64.AnyMode.Sum
import Mathri.Exp.F64.AnyMode.Kernel
import Mathri.F64.Mode
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (wSH43 anyTabOK anyTF anyTrF tab512IR)

set_option exponentiation.threshold 2000

/-- `e^x ≈ fma(t, q, t)` in the mode `m`, from `exp`'s table and polynomial with FMA. -/
noncomputable def expFE (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (expTQ false T m x).1 (expTQ false T m x).2 (expTQ false T m x).1 m

/-- `E ≈ e^x` of `x` (variable 0): `expAnyIR` up to `q`, then `fma(t, q, t)`. -/
def expFEIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "E, about e^x: s = 1.5*2^43 + n/512 with n about x*512/log(2).") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wInvLn2) (.f64 wSH43))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH43))
  -- z: [z, k, s, x]
  (.note (.rem "z = x - n*log(2)/512, with log(2)/512 in two parts.") <|
    .let_ "z" (.fma64 (v# 0) (.f64 wNL2L) (.fma64 (v# 0) (.f64 wNL2H) (v# 2)))
  (expIdxIR T
  -- z2: [z2, tr, t, idx, sb, z, k, s, x]
  (.note (.rem "q is about e^z - 1 plus the table's tail; E = t + t*q.") <|
    .let_ "z2" (.mul64 (v# 4) (v# 4))
  -- P: [P, z2, tr, t, idx, sb, z, ...]
  (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 wE5) (.f64 wE4)) (.fma64 (v# 5) (.f64 wE3) (.f64 wE2)))
  -- q: [q, P, z2, tr, t, ...]
  (.let_ "q" (.fma64 (v# 1) (v# 0) (.add64 (v# 6) (v# 2)))
  -- E = fma(t, q, t)
  (.fma64 (v# 4) (v# 0) (v# 4))))))))

theorem expFEIR_evalM (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (expFEIR T).evalM m pool (.cons x ρ) = expFE T m x := by
  unfold expFEIR expFE expTQ expSB expZ expK expS anyTF anyTrF expQF expIdxIR tab512IR
  simp only [Exp.evalM, Env.pushT, Env.get, d64]
  rfl

/-- As `expE_spec`, for `expFE`. -/
theorem expFE_spec {T : List (BitVec 64)} (htab : anyTabOK T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hxa : |val x| < 690) :
    Fin64 (expFE T m x) ∧ |val (expFE T m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
      (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x) := by
  obtain ⟨ft, fq, ht1, ht2, hq, htX, hV⟩ := expTQ_spec htab false m hx hxa
  unfold expFE
  set t := (expTQ false T m x).1
  set q := (expTQ false T m x).2
  have ht0 : (0 : ℝ) ≤ val t := le_trans (by positivity) ht1
  have hq1 : |val q| ≤ 1 := hq.trans (by norm_num)
  have htq : |val t * val q| ≤ 2 ^ (1001 : ℤ) := by
    rw [abs_mul, abs_of_nonneg ht0]
    have := mul_le_mul ht2 hq1 (abs_nonneg _) (by positivity)
    linarith only [this]
  have hsum : |val t * val q + val t| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_add_le (val t * val q) (val t)
    rw [abs_of_nonneg ht0] at this
    have h2 : (2 : ℝ) * 2 ^ (1001 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (22 : ℤ) * 2 ^ (1001 : ℤ) by
        rw [← zpow_add₀ (by norm_num)]; norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [this, ht2, htq, h2]
  obtain ⟨fE, vE⟩ := Mathri.F64.fmaM_val m ft fq ft hsum
  have eE := roundAtM_err m (val t * val q + val t)
  rw [← vE] at eE
  have hX : (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x) := by
    have e : (2 : ℝ) ^ (-1000 : ℤ) = 4 * 2 ^ (-1002 : ℤ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have h0 : (0 : ℝ) ≤ 2 ^ (-1002 : ℤ) := by positivity
    rw [e] at ht1
    linarith only [ht1, htX, h0]
  refine ⟨fE, ?_, hX⟩
  have hV0 : 0 ≤ Real.exp (val x) := le_trans (by positivity) hX
  have hη : 2 * η ≤ 1 / 2 ^ 72 * Real.exp (val x) := by
    have : 2 * η = 1 / 2 ^ 72 * 2 ^ (-1002 : ℤ) := by norm_num [η]
    rw [this]; exact mul_le_mul_of_nonneg_left hX (by norm_num)
  have h2 : |val t * val q + val t| ≤
      |val t * val q + val t - Real.exp (val x)| + Real.exp (val x) := by
    have := abs_add_le (val t * val q + val t - Real.exp (val x)) (Real.exp (val x))
    rw [show val t * val q + val t - Real.exp (val x) + Real.exp (val x) =
        val t * val q + val t by ring,
      abs_of_nonneg hV0] at this
    exact this
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at eE
  have h3 := abs_add_le (val (ExecFloat.Binary.fma t q t m) - (val t * val q + val t))
    (val t * val q + val t - Real.exp (val x))
  rw [show val (ExecFloat.Binary.fma t q t m) - (val t * val q + val t) +
    (val t * val q + val t - Real.exp (val x)) = val (ExecFloat.Binary.fma t q t m) -
    Real.exp (val x) by ring] at h3
  have h4 : 1 / 2 ^ 52 * |val t * val q + val t| ≤
      1 / 2 ^ 52 * (53 / 2 ^ 60 * Real.exp (val x) + Real.exp (val x)) :=
    mul_le_mul_of_nonneg_left (by linarith only [h2, hV]) (by norm_num)
  linarith only [h3, eE, hV, h4, hη, hV0]

/-- `expFE` (`fm`) or `expE`. -/
noncomputable def expC (fm : Bool) (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if fm then expFE T m x else expE T m x

def expCIR (fm : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  if fm then expFEIR T else expEIR T

theorem expCIR_evalM (fm : Bool) (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64))
    {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (expCIR fm T).evalM m pool (.cons x ρ) = expC fm T m x := by
  cases fm
  · exact expEIR_evalM m pool T x ρ
  · exact expFEIR_evalM m pool T x ρ

/-- `expE_spec` for either. -/
theorem expC_spec (fm : Bool) {T : List (BitVec 64)} (htab : anyTabOK T = true) (m : Mode)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 690) :
    Fin64 (expC fm T m x) ∧
      |val (expC fm T m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
      (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x) := by
  cases fm
  · exact expE_spec htab m hx hxa
  · exact expFE_spec htab m hx hxa

end Mathri.Exp
