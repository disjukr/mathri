/-
`compoundn(x, n)` in the caller's rounding mode, for a finite `x > -1`, `x ≠ 0`:

    t = n·logX(x),   then `pnM` or `crM` (`Mathri.Pow.F32.AnyMode.Ends`) on `2^t`,

`1` for `n = 0`, and NaN elsewhere. `cmpPn_runM`, `cmpCr_runM` are what the programs compute in the mode `m`;
`tryCompoundnf`, `compoundnfDir` the instances.
-/
module

public import Mathri.Compoundn.F32.AnyMode.Ker
public import Mathri.Pow.F32.AnyMode.Pown
public import Mathri.Compoundn.Promise
public import Mathri.Compoundn.F32.FastInst
public import Mathri.Compoundn.F32.NoFma
public import Mathri.Compoundn.F32.P14.Inst
public import Mathri.Compoundn.F32.P14.NoFma
import Mathri.Compoundn.F32.FastFns
import Mathri.Compoundn.F32.One
import Mathri.F32.Class
import Mathri.F32.CellNeg
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Compoundn.F32.Any

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Exp2 Mathri.Pow.F32.Any Mathri.Pow.F32.Fast
  Mathri.Compoundn.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (wAdd l64TabOK)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `z·R - 1` of `[R, z]`. -/
def wzIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 := match nf with
  | false => .fma64 (v# 1) (v# 0) (.f64 wM1)
  | true =>
    .note (.rem "w = z*R - 1 with one rounding: z split at 29 bits, clamped to 1/256") <|
    .let_ "zh" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0xffffffffe0000000#64)))
    (.let_ "s" (.add64 (.add64 (.mul64 (v# 0) (v# 1)) (.f64 wM1))
      (.mul64 (.sub64 (v# 2) (v# 0)) (v# 1)))
    (.ite (.lt64 (.f64 wHi) (v# 0)) (.f64 wHi)
      (.ite (.lt64 (v# 0) (.f64 wLo)) (.f64 wLo) (v# 0))))

/-- `compoundn` of `[n, x]`: `k` on the context after `g ≈ log2(1 + x)`. -/
def cmpRedIR (nf : Bool) (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .u64, .u64, .f64, .f64, .u64,
      .f32] .f32) : Exp [.u64, .f32] .f32 :=
  .note (.rem "Only for finite x > -1, x != 0 and n != 0; NaN leaves the rest") <|
  .ite cnfG
    (.let_ "y" (.cvt64 (v# 0))
    (.note (.rem "X = 1 + x; log2 X = kt + log2(1 + w), z = 2^-k*X, w = z*R[j] - 1") <|
    .let_ "X" (.add64 (.f64 0x3ff0000000000000) (.ext (v# 2)))
    (.let_ "ix" (.bits64 (v# 0))
    (.let_ "u" (.iadd (v# 0) (.word wAdd))
    (.let_ "j" (.shl (.and (.trunc (.shr (v# 0) 45)) (.word 127#32)) 1)
    (.let_ "z" (.ofBits64 (.iadd (.isub (v# 2) (.shl (.shr (v# 1) 52) 52))
      (.word 0x4000000000000000#64)))
    (.let_ "R" (.ofBits64 (.table "" T (v# 1)))
    (.note (.rem "For |x| < 2^-20, w = x itself") <|
    .let_ "w" (.ite (.lt (.abs (v# 8)) (.f32 0x35800000)) (.ext (v# 8)) (wzIR nf))
    (.let_ "kt" (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.shr (v# 4) 52)))
        (.f64 wK2)) (.ofBits64 (.table "" T (.iadd (v# 3) (.word 1#32)))))
    (gIR nf k))))))))))
    (.ofBits (.word 0x7fc00000#32))

def cmpPnIR (nf : Bool) (T : List (BitVec 64)) : Exp [.u64, .f32] .f32 :=
  .note (.rem "(1 + x)^0 = 1") <|
  .ite (.eq (v# 0) (.word 0#64))
    (.ite cnfGz (.ofBits (.word 0x3f800000#32)) (.ofBits (.word 0x7fc00000#32)))
    (cmpRedIR nf T (.let_ "t" (.mul64 (v# 12) (v# 0)) pnIR))

/-- `1 + x` and `(1 + x)^2` for `2^-29 <= |x| < 2^29`, where `X = 1 + x` is exact. -/
def cmpFbIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .u64, .u64, .f64, .f64,
    .u64, .f32] .f32 :=
  .note (.rem "(1 + x)^1 and (1 + x)^2 are exact in binary64 where 1 + x is") <|
  .ite (.lt (.abs (v# 14)) (.f32 0x4e000000))
    (.ite (.lt (.abs (v# 14)) (.f32 0x31000000)) (.ofBits (.word 0x7fc00000#32))
      (.ite (.eq (v# 13) (.word 1#64)) (.rnd (v# 11))
        (.ite (.eq (v# 13) (.word 2#64))
          (.ite (.eq (.bits64 (.ext (.rnd (v# 11)))) (.bits64 (v# 11)))
            (.let_ "sq" (.mul64 (v# 11) (v# 11))
              (.ite (.lt64 (v# 0) (.f64 wTop)) (.rnd (v# 0)) (.ofBits (.word 0x7fc00000#32))))
            (.ofBits (.word 0x7fc00000#32)))
          (.ofBits (.word 0x7fc00000#32)))))
    (.ofBits (.word 0x7fc00000#32))

def cmpCrIR (nf : Bool) (T : List (BitVec 64)) : Exp [.u64, .f32] .f32 :=
  .note (.rem "(1 + x)^0 = 1") <|
  .ite (.eq (v# 0) (.word 0#64))
    (.ite cnfGz (.ofBits (.word 0x3f800000#32)) (.ofBits (.word 0x7fc00000#32)))
    (cmpRedIR nf T
      (.let_ "fb" cmpFbIR
      (.let_ "s" (.f64 wOne)
      (.let_ "t" (.mul64 (v# 14) (v# 2)) crIR))))

/-! ## The values -/

def cmpT (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) : Binary64 :=
  mul64M m (cvt64M m n) (logX nf m T x)

/-- The exact cases. -/
def cmpFb (m : Mode) (x : Binary32) (n : BitVec 64) : Binary32 :=
  if ExecFloat.Binary.abs x < P0 0x4e000000 then
    if ExecFloat.Binary.abs x < P0 0x31000000 then nanF
    else if n = 1#64 then rndM m (xM m x)
    else if n = 2#64 then
      if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m (rndM m (xM m x)))) =
          BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (xM m x)) then
        if mul64M m (xM m x) (xM m x) < f64w wTop then rndM m (mul64M m (xM m x) (xM m x))
        else nanF
      else nanF
    else nanF
  else nanF

/-- The guard. -/
def CmpG (x : Binary32) (n : BitVec 64) : Prop := cnfG.evalP P0 (.cons n (.cons x .nil)) = true

instance (x : Binary32) (n : BitVec 64) : Decidable (CmpG x n) := by unfold CmpG; infer_instance

def cmpPnM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    Binary32 :=
  if n = 0#64 then
    if cnfGz.evalP P0 (.cons n (.cons x .nil)) = true then ExecFloat.Binary.ofNatBits pw32.one
    else nanF
  else if CmpG x n then pnM m (cmpT nf m T x n) else nanF

def cmpCrM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    Binary32 :=
  if n = 0#64 then
    if cnfGz.evalP P0 (.cons n (.cons x .nil)) = true then ExecFloat.Binary.ofNatBits pw32.one
    else nanF
  else if CmpG x n then crM m (f64w wOne) (cmpFb m x n) (cmpT nf m T x n) else nanF

local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

private theorem cnfG_evalM (m : Mode) (x : Binary32) (n : BitVec 64) :
    cnfG.evalM m consts (.cons n (.cons x .nil)) = cnfG.evalP P0 (.cons n (.cons x .nil)) := rfl

private theorem wzIR_evalM (nf : Bool) (m : Mode) {Γ : List Ty} (R z : Binary64) (ρ : Env Γ) :
    (wzIR nf).evalM m consts (.cons R (.cons z ρ)) = wzM nf m z R := by
  cases nf
  · rfl
  · simp only [wzIR, wzM, clampW, Exp.evalM, Env.get, decide_eq_true_eq]
    rfl

private theorem cmpRedIR_evalM (nf : Bool) (m : Mode) (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .u64, .u64, .f64, .f64, .u64,
      .f32] .f32) (x : Binary32) (n : BitVec 64) (h : CmpG x n) :
    ∃ (p q w2 kt w R z : Binary64) (j : BitVec 32) (u ix : BitVec 64),
      (cmpRedIR nf T k).evalM m consts (.cons n (.cons x .nil)) = k.evalM m consts
        (.cons (logX nf m T x) (.cons p (.cons q (.cons w2 (.cons kt (.cons w (.cons R (.cons z
          (.cons j (.cons u (.cons ix (.cons (xM m x) (.cons (cvt64M m n) (.cons n
          (.cons x .nil))))))))))))))) := by
  let X := xM m x
  obtain ⟨p, q, w2, e⟩ := gIR_evalM nf m consts k (ktC m T x) (wC nf m T x)
    (.cons (tab32 T (jX X)) (.cons (zX X) (.cons (jX X) (.cons (uX X) (.cons (ixX X) (.cons X
      (.cons (cvt64M m n) (.cons n (.cons x .nil)))))))))
  refine ⟨p, q, w2, ktC m T x, wC nf m T x, tab32 T (jX X), zX X, jX X, uX X, ixX X, ?_⟩
  refine Eq.trans ?_ e
  have g : cnfG.evalM m consts (.cons n (.cons x .nil)) = true := h
  unfold cmpRedIR
  simp only [Exp.evalM, Env.get, g, ite_true, wzIR_evalM]
  rfl

private theorem cmpRedIR_nan (nf : Bool) (m : Mode) (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .u64, .u64, .f64, .f64, .u64,
      .f32] .f32) (x : Binary32) (n : BitVec 64) (h : ¬ CmpG x n) :
    (cmpRedIR nf T k).evalM m consts (.cons n (.cons x .nil)) = nanF := by
  have g : cnfG.evalM m consts (.cons n (.cons x .nil)) = false := by
    rw [cnfG_evalM]; exact Bool.eq_false_iff.2 h
  unfold cmpRedIR
  simp only [Exp.evalM, g, Bool.false_eq_true, ite_false]
  rfl

private theorem cmpFbIR_evalM (m : Mode) (g p q w2 kt w R z : Binary64) (j : BitVec 32)
    (u ix : BitVec 64) (nd : Binary64) (n : BitVec 64) (x : Binary32) :
    cmpFbIR.evalM m consts (.cons g (.cons p (.cons q (.cons w2 (.cons kt (.cons w (.cons R
      (.cons z (.cons j (.cons u (.cons ix (.cons (xM m x) (.cons nd (.cons n
      (.cons x .nil))))))))))))))) = cmpFb m x n := by
  unfold cmpFbIR cmpFb
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem cmpPn_runM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    (cmpPnIR nf T).evalM m consts (.cons n (.cons x .nil)) = cmpPnM nf m T x n := by
  have r : (cmpRedIR nf T (.let_ "t" (.mul64 (v# 12) (v# 0)) pnIR)).evalM m consts
      (.cons n (.cons x .nil)) = if CmpG x n then pnM m (cmpT nf m T x n) else nanF := by
    by_cases h : CmpG x n
    swap
    · rw [ite_eq_right h, cmpRedIR_nan nf m T _ x n h]
    rw [ite_eq_left h]
    obtain ⟨p, q, w2, kt, w, R, z, j, u, ix, e⟩ :=
      cmpRedIR_evalM nf m T (.let_ "t" (.mul64 (v# 12) (v# 0)) pnIR) x n h
    rw [e]
    simp only [Exp.evalM, Env.get, pnIR_evalM]
    rfl
  have g : cnfGz.evalM m consts (.cons n (.cons x .nil)) =
      cnfGz.evalP P0 (.cons n (.cons x .nil)) := rfl
  unfold cmpPnIR cmpPnM
  simp only [Exp.evalM, Env.get, g, r, decide_eq_true_eq]
  rfl

theorem cmpCr_runM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    (cmpCrIR nf T).evalM m consts (.cons n (.cons x .nil)) = cmpCrM nf m T x n := by
  have r : (cmpRedIR nf T (.let_ "fb" cmpFbIR (.let_ "s" (.f64 wOne)
      (.let_ "t" (.mul64 (v# 14) (v# 2)) crIR)))).evalM m consts (.cons n (.cons x .nil)) =
      if CmpG x n then crM m (f64w wOne) (cmpFb m x n) (cmpT nf m T x n) else nanF := by
    by_cases h : CmpG x n
    swap
    · rw [ite_eq_right h, cmpRedIR_nan nf m T _ x n h]
    rw [ite_eq_left h]
    obtain ⟨p, q, w2, kt, w, R, z, j, u, ix, e⟩ := cmpRedIR_evalM nf m T
      (.let_ "fb" cmpFbIR (.let_ "s" (.f64 wOne) (.let_ "t" (.mul64 (v# 14) (v# 2)) crIR))) x n h
    rw [e]
    simp only [Exp.evalM, Env.get, crIR_evalM, cmpFbIR_evalM]
    rfl
  have g : cnfGz.evalM m consts (.cons n (.cons x .nil)) =
      cnfGz.evalP P0 (.cons n (.cons x .nil)) := rfl
  unfold cmpCrIR cmpCrM
  simp only [Exp.evalM, Env.get, g, r, decide_eq_true_eq]
  rfl

/-! ## The results -/

variable {R Lh Ll : List (BitVec 64)}

/-- `t` against the exponent `X = n·log2(1 + x)`. -/
theorem cmpT_spec (nf : Bool) (m : Mode) (hT : l64TabOK R Lh Ll = true) {x : Binary32}
    {n : BitVec 64} (h : CmpG x n) :
    Fin64 (cmpT nf m (fkTab R Lh Ll) x n) ∧
      abs (val (cmpT nf m (fkTab R Lh Ll) x n) - n.toInt * Real.logb 2 (1 + F32.val x)) ≤
        1 / 2 ^ 45 * abs (n.toInt * Real.logb 2 (1 + F32.val x)) ∧
      (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) ≠ 0 ∧
      abs ((n.toInt : ℝ) * Real.logb 2 (1 + F32.val x)) ≤ 2 ^ 140 := by
  obtain ⟨fx, x0, x3, n0⟩ := cnfG_dom h
  obtain ⟨fg, eg, L0, L1⟩ := logX_spec nf m hT fx x3 x0
  obtain ⟨fy, ey, N1, N2⟩ := cvt_near m n0
  unfold cmpT
  generalize logX nf m (fkTab R Lh Ll) x = g at *
  generalize Real.logb 2 (1 + F32.val x) = L at *
  generalize cvt64M m n = yd at *
  generalize (n.toInt : ℝ) = N at *
  have a0 := abs_nonneg L
  have Np : 0 < |N| := lt_of_lt_of_le one_pos N1
  have N0 : N ≠ 0 := abs_pos.1 Np
  have L00 : L ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) L0)
  have X0 : N * L ≠ 0 := mul_ne_zero N0 L00
  have XB : |N * L| ≤ 2 ^ 140 := by
    rw [abs_mul]
    exact (mul_le_mul N2 L1 a0 (by positivity)).trans (by norm_num)
  have yu : |val yd| ≤ |N| * (1 + 4 / 2 ^ 53) := by
    have a := abs_le_of_sub ey
    linarith only [a]
  have gl : |val g| ≤ |L| * (1 + 240 / 2 ^ 53) := by
    have a := abs_le_of_sub eg
    linarith only [a]
  have pb : |val yd * val g| ≤ 2 ^ (140 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul (yu.trans (mul_le_mul_of_nonneg_right N2 (by norm_num)))
      (gl.trans (mul_le_mul_of_nonneg_right L1 (by norm_num))) (abs_nonneg _)
      (by positivity)).trans ?_
    norm_num
  obtain ⟨ft, et⟩ := mulM_err m fy fg (pb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨ft, ?_, X0, XB⟩
  have d : |val yd * val g - N * L| ≤ 245 / 2 ^ 53 * |N * L| := by
    rw [show val yd * val g - N * L = (val yd - N) * val g + N * (val g - L) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul N L]
    have p1 := mul_le_mul ey gl (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul_of_nonneg_left eg Np.le
    have p3 := mul_nonneg Np.le a0
    norm_num at p1 p2 p3 ⊢
    linarith only [p1, p2, p3]
  have pl : (2 : ℝ) ^ (-150 : ℤ) ≤ |N * L| := by
    rw [abs_mul]
    have := mul_le_mul N1 L0 (by positivity) (abs_nonneg _)
    rw [one_mul] at this
    exact le_trans (by norm_num) this
  have eta : (2 : ℝ) * η ≤ 1 / 2 ^ 100 * |N * L| := by
    have a : (η : ℝ) ≤ 1 / 2 ^ 900 := eta_small
    have b := mul_le_mul_of_nonneg_left pl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    generalize (η : ℝ) = e at a ⊢
    norm_num at a b ⊢
    linarith only [a, b]
  have hu : 2 * u = 2 / 2 ^ 53 := by norm_num [u]
  rw [hu] at et
  have a1 := abs_sub_abs_le_abs_sub (val yd * val g) (N * L)
  have a2 := abs_sub_le (val (mul64M m yd g)) (val yd * val g) (N * L)
  have a3 := abs_nonneg (N * L)
  change |val (mul64M m yd g) - val yd * val g| ≤ _ at et
  generalize (η : ℝ) = e at eta et
  linarith only [a1, a2, d, et, eta, a3]

/-- `2^X` is the power. -/
private theorem cmp_two {x : Binary32} {n : BitVec 64} (h : CmpG x n) :
    (2 : ℝ) ^ (n.toInt * Real.logb 2 (1 + F32.val x)) =
      val (f64w wOne) * (1 + F32.val x) ^ n.toInt ∧
    val (f64w wOne) * (2 : ℝ) ^ (n.toInt * Real.logb 2 (1 + F32.val x)) =
      (1 + F32.val x) ^ n.toInt := by
  have one : val (f64w wOne) = 1 := by
    have := F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at this; exact this.2
  rw [one, one_mul, one_mul]
  exact ⟨cnf_X h, cnf_X h⟩

/-- The exact cases. -/
private theorem cmpFb_spec (m : Mode) {x : Binary32} {n : BitVec 64} (h : CmpG x n) :
    ExecFloat.Binary.isNaN (cmpFb m x n) = true ∨
      F32.IsRound m ((1 + F32.val x) ^ n.toInt) (cmpFb m x n) := by
  obtain ⟨fx, x0, x3, -⟩ := cnfG_dom h
  unfold cmpFb
  by_cases c1 : ExecFloat.Binary.abs x < P0 0x4e000000
  swap
  · rw [ite_eq_right c1]; exact .inl nanF_isNaN
  rw [ite_eq_left c1]
  by_cases c2 : ExecFloat.Binary.abs x < P0 0x31000000
  · rw [ite_eq_left c2]; exact .inl nanF_isNaN
  rw [ite_eq_right c2]
  -- `1 + x` is exact
  have hi := of_toRat32' (v := P0 0x4e000000) (q := 2 ^ 29) (by decide +kernel)
  have lo := of_toRat32' (v := P0 0x31000000) (q := 1 / 2 ^ 29) (by decide +kernel)
  rw [Mathri.F32.lt_iff (Mathri.F32.abs_fin fx) hi.1, hi.2, Mathri.F32.val_abs fx] at c1
  rw [Mathri.F32.lt_iff (Mathri.F32.abs_fin fx) lo.1, lo.2, Mathri.F32.val_abs fx, not_lt] at c2
  push_cast at c1 c2
  have p : 0 < 1 + F32.val x := by linarith only [x3]
  obtain ⟨fe, ve⟩ := extM_spec m fx
  have one : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have e : val (d64 0x3ff0000000000000) + val (extM m x) = 1 + F32.val x := by rw [one.2, ve]
  have g : OnGrid (1 + F32.val x) := by
    obtain ⟨-, -, -, -, vX⟩ := add_one fx x3
    obtain ⟨fn, -, -, -, -⟩ := add_one fx x3
    rcases le_or_gt ((2 : ℝ) ^ (-20 : ℤ)) |F32.val x| with b | b
    · exact vX b c1.le ▸ onGrid_val fn
    · obtain ⟨k, hk⟩ := F32.exists_int_of_le (F32.onGrid_val fx) (-29)
        (le_trans (le_of_eq (by norm_num)) c2)
      rw [show (-29 : ℤ) - 23 = -52 by norm_num] at hk
      have hk' := hk
      rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num] at hk'
      have : 1 + F32.val x = ((2 ^ 52 + k : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
        rw [hk, show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]; push_cast; ring
      rw [this]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have b' : |F32.val x| < 1 / 2 ^ 20 := lt_of_lt_of_le b (le_of_eq (by norm_num))
      have : |((2 ^ 52 + k : ℤ) : ℝ)| < 2 ^ 53 := by
        rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat]
        rw [hk', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 52)] at b'
        have := abs_add_le ((2 : ℝ) ^ 52) k
        rw [abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52)] at this
        linarith only [this, b']
      rw [← Int.cast_abs] at this; exact_mod_cast this
  have top : 1 + F32.val x ≤ 1 + 2 ^ 29 := by
    linarith only [c1, le_abs_self (F32.val x)]
  obtain ⟨fX, vX⟩ := addM_exact m one.1 fe (by
    rw [e, abs_of_pos p]; exact top.trans (by norm_num)) (by rw [e]; exact g)
  change Fin64 (xM m x) at fX
  change val (xM m x) = _ at vX
  rw [e] at vX
  have m1 : (1 : ℝ) + 2 ^ 29 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have X0 : 0 < val (xM m x) := by rw [vX]; exact p
  by_cases n1 : n = 1#64
  · rw [ite_eq_left n1]
    right
    rw [show n.toInt = 1 by rw [n1]; rfl, zpow_one, ← vX]
    exact Mathri.F64.rndM_isRound m fX X0 (by rw [vX]; exact top.trans m1) X0 rfl
  rw [ite_eq_right n1]
  by_cases n2 : n = 2#64
  swap
  · rw [ite_eq_right n2]; exact .inl nanF_isNaN
  rw [ite_eq_left n2]
  by_cases ex : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m (rndM m (xM m x)))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (xM m x))
  swap
  · rw [ite_eq_right ex]; exact .inl nanF_isNaN
  rw [ite_eq_left ex]
  -- `1 + x` is a binary32
  have r := Mathri.F64.rndM_isRound m fX X0 (by rw [vX]; exact top.trans m1) X0 rfl
  have fr : F32.Fin32 (rndM m (xM m x)) := by
    have hr : |val (xM m x)| ≤ (Model.posMaxFinite F32.fmt).toReal := by
      rw [abs_of_pos X0, vX]; exact top.trans m1
    obtain ⟨h1, -⟩ := Model.cast_finite_roundAt F32.fmt_ieee m fX hr
    exact (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1
  have same : F32.val (rndM m (xM m x)) = val (xM m x) := by
    have e1 := (extM_spec m fr).2
    have e2 : extM m (rndM m (xM m x)) = xM m x := by
      have lt : ∀ a : Binary64, ExecFloat.Binary.toNatBits a < 2 ^ 64 := fun a =>
        (ExecFloat.Binary.toModel a).toNatBits_lt_two_pow
      have h : ExecFloat.Binary.toNatBits (extM m (rndM m (xM m x))) =
          ExecFloat.Binary.toNatBits (xM m x) := by
        have h := congrArg BitVec.toNat ex
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt _)] using h
      exact (ExecFloat.Binary.ofNatBits_toNatBits _).symm.trans
        ((congrArg ExecFloat.Binary.ofNatBits h).trans (ExecFloat.Binary.ofNatBits_toNatBits _))
    exact e1.symm.trans (congrArg val e2)
  obtain ⟨k, ee, hv, hk, he⟩ := F32.onGrid_val fr
  rw [same, vX] at hv
  have gs : OnGrid (val (xM m x) * val (xM m x)) := by
    have b : |k * k| < 2 ^ 53 := by
      have a : |k| ≤ 2 ^ 24 := by omega
      rw [abs_mul]
      exact (mul_le_mul a a (abs_nonneg _) (by positivity)).trans_lt (by norm_num)
    have eb : -500 ≤ ee := by omega
    have eu : -1074 ≤ ee + ee := by omega
    have := onGrid_of_int (k * k) (ee + ee) b eu
    rw [vX, hv]
    rwa [show (k : ℝ) * 2 ^ ee * ((k : ℝ) * 2 ^ ee) = ((k * k : ℤ) : ℝ) * 2 ^ (ee + ee) by
      rw [zpow_add₀ (by norm_num)]; push_cast; ring]
  have sb : |val (xM m x) * val (xM m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, vX, abs_of_pos p]
    exact (mul_le_mul top top p.le (by positivity)).trans (by norm_num)
  obtain ⟨fs, vs⟩ := mulM_exact m fX fX sb gs
  by_cases c3 : mul64M m (xM m x) (xM m x) < f64w wTop
  swap
  · rw [ite_eq_right c3]; exact .inl nanF_isNaN
  rw [ite_eq_left c3]
  right
  change val (mul64M m (xM m x) (xM m x)) = _ at vs
  have e2 : (1 + F32.val x) ^ n.toInt = val (mul64M m (xM m x) (xM m x)) := by
    rw [show n.toInt = 2 by rw [n2]; rfl, zpow_two, vs, vX]
  have s0 : 0 < val (mul64M m (xM m x) (xM m x)) := by rw [vs]; exact mul_pos X0 X0
  have sm : val (mul64M m (xM m x) (xM m x)) ≤ F32.maxR := by
    have t := (of_decodes (w := wTop) (q := 2 ^ 128 - 2 ^ 108) (by decide +kernel))
    have := (lt_iff fs t.1).1 c3
    change _ < val (f64w wTop) at this
    rw [show val (f64w wTop) = _ from t.2] at this
    refine this.le.trans ?_
    rw [F32.maxR, F32.posMax_eq]; push_cast; norm_num
  rw [e2]
  exact Mathri.F64.rndM_isRound m fs s0 sm s0 rfl

/-! ## The instances -/

/-- The faithful program. -/
def cmpPnFn (nf : Bool) (name : String) : Fn2N := ⟨name, cmpPnIR nf tab⟩

/-- The correctly rounded program. -/
def cmpCrFn (nf : Bool) (name : String) : Fn2N := ⟨name, cmpCrIR nf tab⟩

/-- **The faithful program** is NaN, `1` for `n = 0`, or within `2^p` ulp, for every `p ≥ 0`. -/
private theorem cmp_pn_spec (nf : Bool) (name : String) (m : Mode) {p : ℤ} (hp : 0 ≤ p)
    {x : Binary32} {n : BitVec 64}
    (h : ExecFloat.Binary.isNaN ((cmpPnFn nf name).runM m x n) = false) :
    cnfGz.evalP P0 (.cons n (.cons x .nil)) = true ∧
      (n = 0#64 → (cmpPnFn nf name).runM m x n = ExecFloat.Binary.ofNatBits pw32.one) ∧
      (n ≠ 0#64 → Close32 ((cmpPnFn nf name).runM m x n) ((1 + F32.val x) ^ n.toInt) p) := by
  have run : (cmpPnFn nf name).runM m x n = cmpPnM nf m tab x n := cmpPn_runM nf m tab x n
  rw [run] at h ⊢
  unfold cmpPnM at h ⊢
  by_cases n0 : n = 0#64
  · rw [ite_eq_left n0] at h ⊢
    by_cases g : cnfGz.evalP P0 (.cons n (.cons x .nil)) = true
    swap
    · rw [ite_eq_right g, nanF_isNaN] at h; exact (Bool.false_ne_true h.symm).elim
    rw [ite_eq_left g]
    exact ⟨g, fun _ => rfl, fun c => (c n0).elim⟩
  rw [ite_eq_right n0] at h ⊢
  by_cases g : CmpG x n
  swap
  · rw [ite_eq_right g, nanF_isNaN] at h; exact (Bool.false_ne_true h.symm).elim
  rw [ite_eq_left g] at h ⊢
  have gz : cnfGz.evalP P0 (.cons n (.cons x .nil)) = true := by
    obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 (of_decide_eq_true g)
    exact decide_eq_true h1
  refine ⟨gz, fun c => (n0 c).elim, fun _ => ?_⟩
  obtain ⟨ft, et, -, -⟩ := cmpT_spec nf m tabOK g
  have c := pnM_spec m hp (t := cmpT nf m tab x n) ft et
  rw [show (2 : ℝ) ^ (n.toInt * Real.logb 2 (1 + F32.val x)) = (1 + F32.val x) ^ n.toInt from
    cnf_X g] at c
  rcases c with q | c
  · exact (Bool.false_ne_true (h.symm.trans q)).elim
  · exact c

/-- A `_pN` program of `compoundnf` with the faithful program outside round-to-nearest. -/
def tryCompoundnf (c : CertifiedCompoundnf) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) :
    TryMode where
  F := Compoundn.compoundnf
  onRun f _ a := match a with
    | .cr => CompoundnSpec32CR fun x n => f (x, n)
    | .p k => CompoundnSpec32 (fun x n => f (x, n)) k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofCompoundnf c
  alt := cmpPnFn nf name
  anyMode m _ := by
    change CompoundnSpec32 (fun x n => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((cmpPnFn nf name).runM m x n) = false
      then (cmpPnFn nf name).runM m x n else c.fn.run x n) c.p
    refine ⟨fun x n hd => ?_, cnfEnds_patchZ c.sound.2 fun x n => ?_⟩
    · dsimp only
      split_ifs with h
      · exact (cmp_pn_spec nf name m hp h.2).2.2 hd.2.2.2
      · exact c.sound.1 x n hd
    · split_ifs with h
      · obtain ⟨g, o, -⟩ := cmp_pn_spec nf name m le_rfl h.2
        exact .inr ⟨g, o⟩
      · exact .inl rfl
  theorem_ := thm

private theorem isRound_one (m : Mode) :
    F32.IsRound m 1 (ExecFloat.Binary.ofNatBits pw32.one : Binary32) := by
  have o : F32.Fin32 (ExecFloat.Binary.ofNatBits pw32.one : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits pw32.one : Binary32) = 1 := by
    have := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have e : Model.roundAt F32.fmt 1 m = 1 := by
    have := Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 (F32.onGrid_val o.1)) m
    rwa [o.2] at this
  unfold F32.IsRound
  rw [e, ite_eq_left (show |(1 : ℝ)| ≤ F32.maxR by
    rw [← o.2]; exact Model.abs_toReal_le_posMaxFinite_of_isFinite _ o.1)]
  exact ⟨o.1, o.2, fun h => absurd h one_ne_zero⟩

/-- The guard implies the one that lets `n = 0` through. -/
private theorem cnfGz_of' {x : Binary32} {n : BitVec 64} (h : CmpG x n) :
    cnfGz.evalP P0 (.cons n (.cons x .nil)) = true := by
  have h' := (BitVec.or_eq_zero_iff.1 (of_decide_eq_true h)).1
  exact decide_eq_true h'

/-- **The correctly rounded program** is NaN, or the power rounded in the mode, on its domain. -/
private theorem cmp_cr_spec (name : String) (m : Mode) (x : Binary32) (n : BitVec 64) :
    ExecFloat.Binary.isNaN ((cmpCrFn false name).runM m x n) = true ∨
      (cnfGz.evalP P0 (.cons n (.cons x .nil)) = true ∧
        F32.IsRound m ((1 + F32.val x) ^ n.toInt) ((cmpCrFn false name).runM m x n)) := by
  have run : (cmpCrFn false name).runM m x n = cmpCrM false m tab x n :=
    cmpCr_runM false m tab x n
  rw [run]
  unfold cmpCrM
  by_cases n0 : n = 0#64
  · rw [ite_eq_left n0]
    by_cases gz : cnfGz.evalP P0 (.cons n (.cons x .nil)) = true
    swap
    · rw [ite_eq_right gz]; exact .inl nanF_isNaN
    rw [ite_eq_left gz, n0, show (0#64).toInt = 0 from rfl, zpow_zero]
    exact .inr ⟨n0 ▸ gz, isRound_one m⟩
  rw [ite_eq_right n0]
  by_cases g : CmpG x n
  swap
  · rw [ite_eq_right g]; exact .inl nanF_isNaN
  rw [ite_eq_left g]
  obtain ⟨ft, et, X0, XB⟩ := cmpT_spec false m tabOK g
  have fb := cmpFb_spec m g
  have two := (cmp_two g).2
  rw [← two] at fb ⊢
  exact (crM_spec m ft (.inl rfl) X0 XB et fb).imp_right fun c => ⟨cnfGz_of' g, c⟩

/-- `mathri_compoundnf_cr` outside round-to-nearest. -/
def compoundnfDir : TryDir where
  k := .f32n
  func := "compoundnf"
  F := .mk fun p : ℝ × ℤ => (1 + p.1) ^ p.2
  dom p := -1 < p.1 ∧ p.1 ≠ 0
  alt := cmpCrFn false "mathri_compoundnf_cr_any"
  anyMode m _ d := by
    change ExecFloat.Binary.isNaN ((cmpCrFn false "mathri_compoundnf_cr_any").runM m d.1 d.2) =
      true ∨ _
    refine (cmp_cr_spec _ m d.1 d.2).imp_right fun ⟨g, r⟩ => ?_
    obtain ⟨fx, x0, x3⟩ := cnfGz_dom g
    refine ⟨fx, ⟨x3, x0⟩, ?_⟩
    change F32.IsRound m
      ((Erased.mk fun p : ℝ × ℤ => (1 + p.1) ^ p.2).out (F32.val d.1, d.2.toInt))
      ((cmpCrFn false "mathri_compoundnf_cr_any").runM m d.1 d.2)
    rw [Erased.out_mk]; exact r
  theorem_ := "Mathri.Compoundn.F32.Any.compoundnfDir"

def compoundnf_p0 : TryMode :=
  tryCompoundnf Mathri.Compoundn.F32.FastInst.compoundnf_p0 (by decide) false
  "mathri_compoundnf_p0_any"
  "Mathri.Compoundn.F32.Any.compoundnf_p0"
def compoundnf_p7 : TryMode :=
  tryCompoundnf Mathri.Compoundn.F32.FastInst.compoundnf_p7 (by decide) false
  "mathri_compoundnf_p7_any"
  "Mathri.Compoundn.F32.Any.compoundnf_p7"
def compoundnf_p14 : TryMode :=
  tryCompoundnf Mathri.Compoundn.F32.P14.Inst.compoundnf_p14 (by decide) false
  "mathri_compoundnf_p14_any"
  "Mathri.Compoundn.F32.Any.compoundnf_p14"
def compoundnf_p14_f64 : TryMode :=
  tryCompoundnf Mathri.Compoundn.F32.FastInst.compoundnf_p14_f64 (by decide) false
  "mathri_compoundnf_p14_f64_any"
  "Mathri.Compoundn.F32.Any.compoundnf_p14_f64"

namespace NoFma

def compoundnf_p0 : TryMode :=
  tryCompoundnf Mathri.Compoundn.F32.NoFma.compoundnf_p0 (by decide) true
  "mathri_compoundnf_p0_nofma_any"
  "Mathri.Compoundn.F32.Any.NoFma.compoundnf_p0"
def compoundnf_p7 : TryMode :=
  tryCompoundnf Mathri.Compoundn.F32.NoFma.compoundnf_p7 (by decide) true
  "mathri_compoundnf_p7_nofma_any"
  "Mathri.Compoundn.F32.Any.NoFma.compoundnf_p7"
def compoundnf_p14 : TryMode :=
  tryCompoundnf Mathri.Compoundn.F32.P14.NoFma.compoundnf_p14 (by decide) true
  "mathri_compoundnf_p14_nofma_any"
  "Mathri.Compoundn.F32.Any.NoFma.compoundnf_p14"
def compoundnf_p14_f64 : TryMode :=
  tryCompoundnf Mathri.Compoundn.F32.NoFma.compoundnf_p14_f64 (by decide) true
  "mathri_compoundnf_p14_f64_nofma_any"
  "Mathri.Compoundn.F32.Any.NoFma.compoundnf_p14_f64"

end NoFma

end Mathri.Compoundn.F32.Any
