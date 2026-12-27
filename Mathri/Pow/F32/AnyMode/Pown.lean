/-
`pown(x, n)` in the caller's rounding mode: `1` for `n = 0`; for `|x|` normal and not `1`,

    t = n·logM(|x|),   then `pnM` or `crM` on `2^t` with the sign of `x^n`

and NaN elsewhere. `pownPn_runM`, `pownCr_runM` are what the programs compute in the mode `m`;
`tryPownf`, `pownfDir` the instances.
-/
module

public import Mathri.Pow.F32.AnyMode.Inst
public import Mathri.Pow.F32.ClampCRInst
import Mathri.Pow.F32.FastRed
import Mathri.Pow.F32.FastFns
import Mathri.Pow.F32.Shell
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.CellNeg
import Mathri.F64.ModeRound
import Mathri.F64.EFT
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Exp2 Mathri.Pow.F32.Fast FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (l64TabOK)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The guard of the kernels of `|x|` (in `x = v# i`): `|x|` normal and not `1`. -/
def absG {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .bool :=
  fkDomIR (.and (.bits x) (.word 0x7fffffff#32)) (.word 0x3f800000#32)

/-- `1` iff `x^n` is negative: the sign bit of `x` and the parity of `n`. -/
def signIR {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  .and (.shr (.bits x) 31) (.trunc n)

/-- `pown` of `[n, x]`: `k` on the context after `g ≈ log2 |x|`. -/
def pownRedIR (nf : Bool) (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .u64, .f32] .f32) :
    Exp [.u64, .f32] .f32 :=
  .note (.rem "Only for |x| normal and not 1; NaN leaves the rest. x^0 = 1") <|
  .ite (absG (v# 1))
    (.ite (.eq (v# 0) (.word 0#64)) (.ofBits (.word 0x3f800000#32))
      (.let_ "nd" (.cvt64 (v# 0))
      (.let_ "x" (.abs (v# 2)) (fkInIR nf T (gIR nf k)))))
    (.ofBits (.word 0x7fc00000#32))

def pownPnIR (nf : Bool) (T : List (BitVec 64)) : Exp [.u64, .f32] .f32 :=
  pownRedIR nf T
    (.let_ "t" (.mul64 (v# 10) (v# 0))
    (.let_ "r" pnIR
      (.ite (.eq (signIR (v# 14) (v# 13)) (.word 0#32)) (v# 0) (.neg (v# 0)))))

/-- `x^1` and `x^2`, which the ends never decide. -/
def pownFbIR :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .u64, .f32] .f32 :=
  .note (.rem "x^1 and x^2 are exact in binary64, and often binary32 values") <|
  .ite (.eq (v# 11) (.word 1#64)) (.rnd (.ext (v# 12)))
    (.ite (.eq (v# 11) (.word 2#64))
      (.let_ "sq" (.mul64 (.ext (v# 12)) (.ext (v# 12)))
        (.ite (.lt64 (v# 0) (.f64 wTop)) (.rnd (v# 0)) (.ofBits (.word 0x7fc00000#32))))
      (.ofBits (.word 0x7fc00000#32)))

def pownCrIR (nf : Bool) (T : List (BitVec 64)) : Exp [.u64, .f32] .f32 :=
  pownRedIR nf T
    (.let_ "fb" pownFbIR
    (.let_ "s" (.ite (.eq (signIR (v# 13) (v# 12)) (.word 0#32)) (.f64 wOne) (.f64 wMOne))
    (.let_ "t" (.mul64 (v# 12) (v# 2)) crIR)))

/-! ## The values -/

/-- The words of the guard. -/
def AbsG (x : Binary32) : Prop :=
  (fkDomIR (.word (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32))
    (.word 0x3f800000#32)).evalP P0 (.nil : Env []) = true

instance (x : Binary32) : Decidable (AbsG x) := by unfold AbsG; infer_instance

/-- The sign word of `x^n`. -/
def signW (x : Binary32) (n : BitVec 64) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31) &&& n.setWidth 32

def signD (x : Binary32) (n : BitVec 64) : Binary64 :=
  if signW x n = 0#32 then f64w wOne else f64w wMOne

def pownT (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) : Binary64 :=
  mul64M m (cvt64M m n) (logM nf m T (ExecFloat.Binary.abs x))

def pownFb (m : Mode) (x : Binary32) (n : BitVec 64) : Binary32 :=
  if n = 1#64 then rndM m (extM m x)
  else if n = 2#64 then
    if mul64M m (extM m x) (extM m x) < f64w wTop then rndM m (mul64M m (extM m x) (extM m x))
    else nanF
  else nanF

def one32 : Binary32 := ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat

def pownPnM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    Binary32 :=
  if AbsG x then
    if n = 0#64 then one32
    else if signW x n = 0#32 then pnM m (pownT nf m T x n) else -(pnM m (pownT nf m T x n))
  else nanF

def pownCrM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    Binary32 :=
  if AbsG x then
    if n = 0#64 then one32 else crM m (signD x n) (pownFb m x n) (pownT nf m T x n)
  else nanF

/-- What the guard says of `x`. -/
theorem abs_dom {x : Binary32} (h : AbsG x) :
    F32.Fin32 x ∧ F32.Fin32 (ExecFloat.Binary.abs x) ∧
      2 ^ 23 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 255 * 2 ^ 23 ∧
      F32.val (ExecFloat.Binary.abs x) ≠ 1 ∧ F32.val (ExecFloat.Binary.abs x) = |F32.val x| := by
  have g : powfG'.evalP P0 (.cons one32 (.cons (ExecFloat.Binary.abs x) .nil)) = true := by
    have b1 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 := by
      rw [F32.toNatBits_abs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have b2 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits one32) &&& 0x7fffffff#32 =
        0x3f800000#32 := by decide +kernel
    unfold powfG'
    rw [dom_evalP]
    simp only [Exp.evalP, Env.get]
    rw [b1, b2]
    exact h
  obtain ⟨x1, x2, -, x4, -, -⟩ := powfG'_dom g
  have fx : F32.Fin32 x := by
    refine (F32.fin_iff_word x).2 ?_
    rw [F32.toNatBits_abs32] at x2
    omega
  exact ⟨fx, F32.abs_fin fx, x1, x2, x4, F32.val_abs fx⟩

local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

theorem absG_evalM (m : Mode) (x : Binary32) (n : BitVec 64) :
    (absG (v# 1) : Exp [.u64, .f32] .bool).evalM m consts (.cons n (.cons x .nil)) =
      decide (AbsG x) := by
  unfold absG AbsG
  rw [dom_evalM]
  simp only [Exp.evalM, Env.get]
  rw [Bool.decide_eq_true]

private theorem pownRedIR_evalM (nf : Bool) (m : Mode) (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .u64, .f32] .f32)
    (x : Binary32) (n : BitVec 64) (hn : n ≠ 0#64) (h : AbsG x)
    (fx : F32.Fin32 (ExecFloat.Binary.abs x)) :
    ∃ (p q w2 kt w : Binary64) (j u : BitVec 32) (ix : BitVec 64),
      (pownRedIR nf T k).evalM m consts (.cons n (.cons x .nil)) = k.evalM m consts
        (.cons (logM nf m T (ExecFloat.Binary.abs x)) (.cons p (.cons q (.cons w2 (.cons kt
          (.cons w (.cons j (.cons u (.cons ix (.cons (ExecFloat.Binary.abs x)
          (.cons (cvt64M m n) (.cons n (.cons x .nil))))))))))))) := by
  obtain ⟨j, u, ix, e1⟩ := fkInIR_evalM nf m consts T (gIR nf k) fx
    (.cons (cvt64M m n) (.cons n (.cons x .nil)))
  obtain ⟨p, q, w2, e2⟩ := gIR_evalM nf m consts k (ktM m T (ExecFloat.Binary.abs x))
    (wM nf m T (ExecFloat.Binary.abs x)) (.cons j (.cons u (.cons ix
      (.cons (ExecFloat.Binary.abs x) (.cons (cvt64M m n) (.cons n (.cons x .nil)))))))
  refine ⟨p, q, w2, ktM m T (ExecFloat.Binary.abs x), wM nf m T (ExecFloat.Binary.abs x), j, u,
    ix, ?_⟩
  have z : ¬ (decide (n = 0#64) = true) := by rwa [decide_eq_true_eq]
  unfold pownRedIR
  simp only [Exp.evalM, Env.get, absG_evalM, decide_eq_true h, ite_true]
  rw [ite_eq_right z]
  exact e1.trans e2

theorem signIR_evalM (m : Mode) {Γ : List Ty} (a : Exp Γ .f32) (b : Exp Γ .u64)
    (ρ : Env Γ) : (signIR a b).evalM m consts ρ =
      signW (a.evalM m consts ρ) (b.evalM m consts ρ) := rfl

theorem pownPn_runM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    (pownPnIR nf T).evalM m consts (.cons n (.cons x .nil)) = pownPnM nf m T x n := by
  unfold pownPnIR pownPnM
  by_cases h : AbsG x
  swap
  · rw [ite_eq_right h]
    unfold pownRedIR
    have z' : ¬ (decide (AbsG x) = true) := by rwa [decide_eq_true_eq]
    simp only [Exp.evalM, Env.get, absG_evalM]
    rw [ite_eq_right z']
    rfl
  rw [ite_eq_left h]
  by_cases hn : n = 0#64
  · subst hn
    rw [ite_eq_left rfl]
    unfold pownRedIR
    simp only [Exp.evalM, Env.get, absG_evalM, decide_eq_true h, ite_true]
    rfl
  rw [ite_eq_right hn]
  have fx : F32.Fin32 (ExecFloat.Binary.abs x) := (abs_dom h).2.1
  obtain ⟨p, q, w2, kt, w, j, u, ix, e⟩ := pownRedIR_evalM nf m T
    (.let_ "t" (.mul64 (v# 10) (v# 0)) (.let_ "r" pnIR
      (.ite (.eq (signIR (v# 14) (v# 13)) (.word 0#32)) (v# 0) (.neg (v# 0))))) x n hn h fx
  rw [e]
  simp only [Exp.evalM, Env.get, pnIR_evalM, signIR_evalM, decide_eq_true_eq]
  rfl

private theorem pownFbIR_evalM (m : Mode) (g p q w2 kt w : Binary64) (j u : BitVec 32)
    (ix : BitVec 64) (x0 : Binary32) (nd : Binary64) (n : BitVec 64) (x : Binary32) :
    pownFbIR.evalM m consts (.cons g (.cons p (.cons q (.cons w2 (.cons kt (.cons w (.cons j
      (.cons u (.cons ix (.cons x0 (.cons nd (.cons n (.cons x .nil))))))))))))) =
      pownFb m x n := by
  unfold pownFbIR pownFb
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem pownCr_runM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    (pownCrIR nf T).evalM m consts (.cons n (.cons x .nil)) = pownCrM nf m T x n := by
  unfold pownCrIR pownCrM
  by_cases h : AbsG x
  swap
  · rw [ite_eq_right h]
    unfold pownRedIR
    have z' : ¬ (decide (AbsG x) = true) := by rwa [decide_eq_true_eq]
    simp only [Exp.evalM, Env.get, absG_evalM]
    rw [ite_eq_right z']
    rfl
  rw [ite_eq_left h]
  by_cases hn : n = 0#64
  · subst hn
    rw [ite_eq_left rfl]
    unfold pownRedIR
    simp only [Exp.evalM, Env.get, absG_evalM, decide_eq_true h, ite_true]
    rfl
  rw [ite_eq_right hn]
  have fx : F32.Fin32 (ExecFloat.Binary.abs x) := (abs_dom h).2.1
  obtain ⟨p, q, w2, kt, w, j, u, ix, e⟩ := pownRedIR_evalM nf m T
    (.let_ "fb" pownFbIR
      (.let_ "s" (.ite (.eq (signIR (v# 13) (v# 12)) (.word 0#32)) (.f64 wOne) (.f64 wMOne))
      (.let_ "t" (.mul64 (v# 12) (v# 2)) crIR))) x n hn h fx
  rw [e]
  simp only [Exp.evalM, Env.get, crIR_evalM, pownFbIR_evalM, signIR_evalM, decide_eq_true_eq]
  rfl

/-! ## The results -/

/-- `n` as a binary64 of the mode `m`. -/
theorem cvt_near (m : Mode) {n : BitVec 64} (h0 : n ≠ 0#64) :
    Fin64 (cvt64M m n) ∧ |val (cvt64M m n) - (n.toInt : ℝ)| ≤ 4 / 2 ^ 53 * |(n.toInt : ℝ)| ∧
      1 ≤ |(n.toInt : ℝ)| ∧ |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
  have z : n.toInt ≠ 0 := fun c => h0 (BitVec.toInt_inj.1 (c.trans (by rfl)))
  have lo : 1 ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs z
  have hi : |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
    have a := n.toInt_lt
    have b := n.le_toInt
    rw [← Int.cast_abs]
    exact_mod_cast abs_le.2 ⟨by omega, by omega⟩
  obtain ⟨f, v⟩ := cvt64M_spec m n
  refine ⟨f, ?_, lo, hi⟩
  rw [v]
  refine (roundAtM_err m _).trans ?_
  have hu : 2 * u = 2 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 2 / 2 ^ 53 := by
    have : (η : ℝ) ≤ 1 / 2 ^ 900 := by
      unfold η
      rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at this ⊢
  rw [hu]
  linarith only [hη, lo]

variable {R Lh Ll : List (BitVec 64)}

/-- `t` against the exponent `X = n·log2 |x|`. -/
theorem pownT_spec (nf : Bool) (m : Mode) (hT : l64TabOK R Lh Ll = true) {x : Binary32}
    {n : BitVec 64} (h : AbsG x) (h0 : n ≠ 0#64) :
    Fin64 (pownT nf m (fkTab R Lh Ll) x n) ∧
      abs (val (pownT nf m (fkTab R Lh Ll) x n) - (n.toInt : ℝ) * Real.logb 2 |F32.val x|) ≤
        1 / 2 ^ 45 * abs ((n.toInt : ℝ) * Real.logb 2 |F32.val x|) ∧
      (n.toInt : ℝ) * Real.logb 2 |F32.val x| ≠ 0 ∧
      abs ((n.toInt : ℝ) * Real.logb 2 |F32.val x|) ≤ 2 ^ 140 := by
  obtain ⟨-, -, x1, x2, x4, va⟩ := abs_dom h
  obtain ⟨fg, eg, L0, L1⟩ := logM_spec nf m hT x1 x2 x4
  rw [va] at eg L0 L1
  obtain ⟨fy, ey, N1, N2⟩ := cvt_near m h0
  unfold pownT
  generalize logM nf m (fkTab R Lh Ll) (ExecFloat.Binary.abs x) = g at *
  generalize Real.logb 2 |F32.val x| = L at *
  generalize cvt64M m n = yd at *
  generalize (n.toInt : ℝ) = N at *
  have a0 := abs_nonneg L
  have N0 := abs_nonneg N
  have X0 : N * L ≠ 0 :=
    mul_ne_zero (abs_pos.1 (lt_of_lt_of_le one_pos N1))
      (abs_pos.1 (lt_of_lt_of_le (by norm_num) L0))
  have XB : |N * L| ≤ 2 ^ 140 := by
    rw [abs_mul]
    exact (mul_le_mul N2 L1 a0 (by positivity)).trans (by norm_num)
  have gb : |val g| ≤ 129 := by
    have a := abs_le_of_sub eg
    linarith only [a, L1, a0]
  have yb : |val yd| ≤ 2 ^ 64 := by
    have a := abs_le_of_sub ey
    linarith only [a, N2, N0, (by norm_num : (2 : ℝ) * 2 ^ 63 ≤ 2 ^ 64)]
  have pb : |val yd * val g| ≤ 2 ^ (140 : ℤ) := by
    rw [abs_mul]
    exact (mul_le_mul yb gb (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨ft, et⟩ := mulM_err m fy fg (pb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨ft, ?_, X0, XB⟩
  have pl : (2 : ℝ) ^ (-24 : ℤ) ≤ |N * L| := by
    rw [abs_mul]
    refine le_trans ?_ (mul_le_mul N1 L0 (by norm_num) N0)
    norm_num
  have eta : (2 : ℝ) * η ≤ 1 / 2 ^ 100 * |N * L| := by
    have a : (η : ℝ) ≤ 1 / 2 ^ 900 := by
      unfold η
      rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have b := mul_le_mul_of_nonneg_left pl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    norm_num at a b ⊢
    linarith only [a, b]
  have d : |val yd * val g - N * L| ≤ 205 / 2 ^ 53 * |N * L| := by
    rw [show val yd * val g - N * L = (val yd - N) * val g + N * (val g - L) by ring,
      abs_mul N L]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have gl : |val g| ≤ |L| * (1 + 200 / 2 ^ 53) := by
      have a := abs_le_of_sub eg
      linarith only [a]
    have p1 := mul_le_mul ey gl (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul_of_nonneg_left eg N0
    have p3 := mul_nonneg N0 a0
    linarith only [p1, p2, p3]
  have hu : 2 * u = 2 / 2 ^ 53 := by norm_num [u]
  rw [hu] at et
  have a1 := abs_sub_abs_le_abs_sub (val yd * val g) (N * L)
  have a2 := abs_sub_le (val (mul64M m yd g)) (val yd * val g) (N * L)
  have a3 := abs_nonneg (N * L)
  change |val (mul64M m yd g) - val yd * val g| ≤ _ at et
  linarith only [a1, a2, d, et, eta, a3]

/-- The sign word and the sign of the power. -/
private theorem sign_spec {x : Binary32} (h : AbsG x) (n : BitVec 64) :
    (signW x n = 0#32 → F32.val x ^ n.toInt = |F32.val x| ^ n.toInt) ∧
      (signW x n ≠ 0#32 → F32.val x ^ n.toInt = -|F32.val x| ^ n.toInt) := by
  obtain ⟨fx, -, x1, x2, -, va⟩ := abs_dom h
  have v0 : F32.val x ≠ 0 := by
    have p := (word_pos x1 x2).2.1
    rw [va] at p
    exact abs_pos.1 p
  have hw := F32.bits32_lt x
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x fx
  have sh : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 =
      if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0#32 else 1#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftRight_eq_div_pow]
    split_ifs with c <;> simp <;> omega
  have par : (1#32 &&& n.setWidth 32 = 0#32) ↔ Even n.toInt := by
    have e : (1#32 &&& n.setWidth 32).toNat = n.toNat % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.and_comm,
        show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod]
      omega
    have t : n.toInt % 2 = (n.toNat : ℤ) % 2 := by
      rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]; split_ifs <;> omega
    rw [Int.even_iff, t]
    constructor
    · intro c
      have := congrArg BitVec.toNat c
      rw [e, BitVec.toNat_zero] at this
      omega
    · intro c
      apply BitVec.eq_of_toNat_eq
      rw [e, BitVec.toNat_zero]
      omega
  unfold signW
  rw [sh]
  by_cases c : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_left c, BitVec.zero_and]
    have p : 0 < F32.val x := lt_of_le_of_ne (s1 c) v0.symm
    exact ⟨fun _ => by rw [abs_of_pos p], fun g => (g rfl).elim⟩
  · rw [ite_eq_right c]
    have p : F32.val x < 0 := lt_of_le_of_ne (s2 (not_lt.1 c)) v0
    rw [abs_of_neg p]
    constructor
    · intro g
      rw [(par.1 g).neg_zpow]
    · intro g
      have o : Odd n.toInt := Int.not_even_iff_odd.1 fun e => g (par.2 e)
      rw [o.neg_zpow, neg_neg]

private theorem two_Z {a : ℝ} (ha : 0 < a) (k : ℤ) :
    (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 a) = a ^ k := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) ha,
    Real.rpow_intCast]

private theorem signD_spec (x : Binary32) (n : BitVec 64) : SignW (signD x n) := by
  unfold signD; split_ifs
  exacts [.inl rfl, .inr rfl]

/-- `x^n = s·2^X`. -/
private theorem pow_sign {x : Binary32} (h : AbsG x) (n : BitVec 64) :
    F32.val x ^ n.toInt =
      val (signD x n) * (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 |F32.val x|) := by
  obtain ⟨-, -, x1, x2, -, va⟩ := abs_dom h
  have p : 0 < |F32.val x| := va ▸ (word_pos x1 x2).2.1
  obtain ⟨a, b⟩ := sign_spec h n
  have one : val (f64w wOne) = 1 := by
    have := F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at this; exact this.2
  have mone : val (f64w wMOne) = -1 := by
    have := F64.of_decodes (w := wMOne) (q := -1) (by decide +kernel)
    push_cast at this; exact this.2
  rw [two_Z p]
  unfold signD
  by_cases c : signW x n = 0#32
  · rw [ite_eq_left c, one, one_mul]; exact a c
  · rw [ite_eq_right c, mone, neg_one_mul]; exact b c

/-- `x^1` and `x^2` of the exact test, rounded in `m`. -/
private theorem pownFb_spec (m : Mode) {x : Binary32} {n : BitVec 64} (hx : F32.Fin32 x)
    (x0 : F32.val x ≠ 0) :
    ExecFloat.Binary.isNaN (pownFb m x n) = true ∨
      F32.IsRound m (F32.val x ^ n.toInt) (pownFb m x n) := by
  obtain ⟨fa, va⟩ := extM_spec m hx
  have xm : |F32.val x| ≤ F32.maxR := F32.abs_val_le_max hx
  unfold pownFb
  by_cases c1 : n = 1#64
  · rw [ite_eq_left c1]
    right
    rw [show n.toInt = 1 by rw [c1]; rfl, zpow_one, ← va]
    rcases lt_or_gt_of_ne x0 with g | g
    · rw [← va] at g xm
      exact Mathri.F64.rndM_isRound_neg m fa g (by
        rw [abs_of_neg g] at xm; exact neg_le.1 xm) g rfl
    · rw [← va] at g xm
      exact Mathri.F64.rndM_isRound m fa g (le_trans (le_abs_self _) xm) g rfl
  rw [ite_eq_right c1]
  by_cases c2 : n = 2#64
  swap
  · rw [ite_eq_right c2]; exact .inl nanF_isNaN
  rw [ite_eq_left c2]
  have g : OnGrid (val (extM m x) * val (extM m x)) := by
    obtain ⟨k, e, hv, hk, he⟩ := F32.onGrid_val hx
    have b : |k * k| < 2 ^ 53 := by
      have a : |k| ≤ 2 ^ 24 := by omega
      rw [abs_mul]
      exact (mul_le_mul a a (abs_nonneg _) (by positivity)).trans_lt (by norm_num)
    have := onGrid_of_int (k * k) (e + e) b (by omega)
    rw [va, hv]
    rwa [show (k : ℝ) * 2 ^ e * ((k : ℝ) * 2 ^ e) = ((k * k : ℤ) : ℝ) * 2 ^ (e + e) by
      rw [zpow_add₀ (by norm_num)]; push_cast; ring]
  have sb : |val (extM m x) * val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    have a : |F32.val x| ≤ 2 ^ (128 : ℤ) := Mathri.Pow.abs_le_128 hx
    rw [va, abs_mul]
    exact (mul_le_mul a a (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fs, vs⟩ := mulM_exact m fa fa sb g
  by_cases c3 : mul64M m (extM m x) (extM m x) < f64w wTop
  swap
  · rw [ite_eq_right c3]; exact .inl nanF_isNaN
  rw [ite_eq_left c3]
  right
  have e2 : F32.val x ^ n.toInt = val (mul64M m (extM m x) (extM m x)) := by
    rw [show n.toInt = 2 by rw [c2]; rfl, zpow_two]
    change _ = val (ExecFloat.Binary.mul (extM m x) (extM m x) m)
    rw [vs, va]
  have s0 : 0 < val (mul64M m (extM m x) (extM m x)) := by
    rw [← e2, show n.toInt = 2 by rw [c2]; rfl, zpow_two]; exact mul_self_pos.2 x0
  have sm : val (mul64M m (extM m x) (extM m x)) ≤ F32.maxR := by
    have t := (of_decodes (w := wTop) (q := 2 ^ 128 - 2 ^ 108) (by decide +kernel))
    have := (lt_iff fs t.1).1 c3
    change _ < val (f64w wTop) at this
    rw [show val (f64w wTop) = _ from t.2] at this
    refine this.le.trans ?_
    rw [F32.maxR, F32.posMax_eq]; push_cast; norm_num
  rw [e2]
  exact Mathri.F64.rndM_isRound m fs s0 sm s0 rfl

/-- Negating a result within `2^p` ulp negates what it is near. -/
private theorem close_neg {z : Binary32} {r : ℝ} {p : ℤ} (r0 : r ≠ 0) (h : Close32 z r p) :
    Close32 (-z) (-r) p := by
  have e : F32.ulp (-r) = F32.ulp r := by
    unfold F32.ulp Model.ulpAt
    rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]
  rcases h with ⟨f, b⟩ | ⟨i, b⟩
  · left
    have f' : F32.Fin32 (-z) := (ExecFloat.Binary.isFinite_neg z).trans f
    refine ⟨f', ?_⟩
    rw [F32.val_neg f, e]
    rwa [show -F32.val z - -r = -(F32.val z - r) by ring, abs_neg]
  · right
    refine ⟨?_, by rwa [abs_neg, e]⟩
    rw [i]
    unfold infOf32
    rcases lt_or_gt_of_ne r0 with g | g
    · rw [ite_eq_left g, ite_eq_right (by linarith only [g])]
      decide +kernel
    · rw [ite_eq_right (not_lt.2 g.le), ite_eq_left (by linarith only [g])]
      decide +kernel

/-! ## The instances -/

/-- The faithful program. -/
def pownPnFn (nf : Bool) (name : String) : Fn2N := ⟨name, pownPnIR nf tab⟩

/-- The correctly rounded program. -/
def pownCrFn (nf : Bool) (name : String) : Fn2N := ⟨name, pownCrIR nf tab⟩

private theorem isNaN_neg (z : Binary32) :
    ExecFloat.Binary.isNaN (-z) = ExecFloat.Binary.isNaN z :=
  by
    unfold ExecFloat.Binary.isNaN
    rw [ExecFloat.Binary.toModel_neg, Model.isNaN_neg]

/-- **The faithful program** is NaN or within `2^p` ulp, for every `p ≥ 0`. -/
private theorem pown_pn_spec (nf : Bool) (name : String) (m : Mode) {p : ℤ} (hp : 0 ≤ p)
    {x : Binary32} {n : BitVec 64} (h : ExecFloat.Binary.isNaN ((pownPnFn nf name).runM m x n) =
      false) :
    AbsG x ∧ (n ≠ 0#64 → Close32 ((pownPnFn nf name).runM m x n) (F32.val x ^ n.toInt) p) ∧
      (n = 0#64 → (pownPnFn nf name).runM m x n = one32) := by
  have run : (pownPnFn nf name).runM m x n = pownPnM nf m tab x n := pownPn_runM nf m tab x n
  rw [run] at h ⊢
  unfold pownPnM at h ⊢
  by_cases g : AbsG x
  swap
  · rw [ite_eq_right g, nanF_isNaN] at h; exact (Bool.false_ne_true h.symm).elim
  rw [ite_eq_left g] at h ⊢
  by_cases n0 : n = 0#64
  · rw [ite_eq_left n0]
    exact ⟨g, fun c => (c n0).elim, fun _ => rfl⟩
  rw [ite_eq_right n0] at h ⊢
  refine ⟨g, fun _ => ?_, fun c => (n0 c).elim⟩
  obtain ⟨ft, et, -, -⟩ := pownT_spec nf m tabOK g n0
  obtain ⟨sa, sb⟩ := sign_spec g n
  obtain ⟨-, -, x1, x2, -, va⟩ := abs_dom g
  have px : 0 < |F32.val x| := va ▸ (word_pos x1 x2).2.1
  have c := pnM_spec m hp (t := pownT nf m tab x n) ft et
  rw [two_Z px] at c
  by_cases s : signW x n = 0#32
  · rw [ite_eq_left s] at h ⊢
    rcases c with q | c
    · exact (Bool.false_ne_true (h.symm.trans q)).elim
    · rwa [sa s]
  · rw [ite_eq_right s] at h ⊢
    rcases c with q | c
    · rw [isNaN_neg] at h; exact (Bool.false_ne_true (h.symm.trans q)).elim
    · rw [sb s]; exact close_neg (zpow_ne_zero _ px.ne') c

/-- Where the faithful program is not NaN, `PownEnds32` keeps. -/
private theorem pown_patch {f f' : Binary32 → BitVec 64 → Binary32} (h : PownEnds32 f)
    (H : ∀ x n, f' x n = f x n ∨ (AbsG x ∧ (n = 0#64 → f' x n = one32))) : PownEnds32 f' := by
  have h0 : ∀ x, f x 0 = one32 := h.1
  have q : ∀ x n, f' x n = f x n ∨
      (ExecFloat.Binary.isFinite x = true ∧ F32.val x ≠ 0 ∧ n ≠ 0#64) := by
    intro x n
    rcases H x n with e | ⟨g, z⟩
    · exact .inl e
    by_cases n0 : n = 0#64
    · left; rw [z n0, n0]; exact (h0 x).symm
    obtain ⟨fx, -, x1, x2, -, va⟩ := abs_dom g
    have px : 0 < |F32.val x| := va ▸ (word_pos x1 x2).2.1
    exact .inr ⟨fx, abs_pos.1 px, n0⟩
  have off : ∀ x n, (ExecFloat.Binary.isFinite x = true → F32.val x ≠ 0 → n ≠ 0#64 → False) →
      f' x n = f x n := fun x n g => (q x n).resolve_right fun ⟨a, b, c⟩ => g a b c
  unfold PownEnds32 at h ⊢
  dsimp only [PownEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4⟩ := h
  refine ⟨fun x => ?_, fun x n ha hn0 => ?_, fun x n hx hn0 => ?_, fun x n hx hn0 => ?_⟩
  · rw [show f' x 0 = f x 0 from off x 0 fun _ _ c => c rfl]; exact g1 x
  · rw [off _ _ fun fx _ _ => by rw [nan_fin32 x ha] at fx; cases fx]; exact g2 x n ha hn0
  · rw [off _ _ fun _ p _ => p hx.2]; exact g3 x n hx hn0
  · rw [off _ _ fun fx _ _ => by rw [hx.1] at fx; cases fx]; exact g4 x n hx hn0

/-- A `_pN` program of `pownf` with the faithful program outside round-to-nearest. -/
def tryPownf (c : CertifiedPownf) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) : TryMode where
  F := Pow.pownf
  onRun f _ a := match a with
    | .cr => PownSpec32CR fun x n => f (x, n)
    | .p k => PownSpec32 (fun x n => f (x, n)) k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPownf c
  alt := pownPnFn nf name
  anyMode m _ := by
    change PownSpec32 (fun x n => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((pownPnFn nf name).runM m x n) = false
      then (pownPnFn nf name).runM m x n else c.fn.run x n) c.p
    refine ⟨fun x n fx x0 => ?_, pown_patch c.sound.2 fun x n => ?_⟩
    · dsimp only
      split_ifs with h
      · obtain ⟨-, a, b⟩ := pown_pn_spec nf name m hp h.2
        by_cases n0 : n = 0#64
        · rw [b n0, show one32 = c.fn.run x n by rw [n0]; exact (c.sound.2.1 x).symm]
          exact c.sound.1 x n fx x0
        · exact a n0
      · exact c.sound.1 x n fx x0
    · split_ifs with h
      · obtain ⟨g, -, b⟩ := pown_pn_spec nf name m le_rfl h.2
        exact .inr ⟨g, b⟩
      · exact .inl rfl
  theorem_ := thm

/-- **The correctly rounded program** is NaN, or `x^n` rounded in the mode, on its domain. -/
private theorem pown_cr_spec (name : String) (m : Mode) (x : Binary32) (n : BitVec 64) :
    ExecFloat.Binary.isNaN ((pownCrFn false name).runM m x n) = true ∨
      (F32.Fin32 x ∧ F32.val x ≠ 0 ∧
        F32.IsRound m (F32.val x ^ n.toInt) ((pownCrFn false name).runM m x n)) := by
  have run : (pownCrFn false name).runM m x n = pownCrM false m tab x n :=
    pownCr_runM false m tab x n
  by_cases g : AbsG x
  swap
  · left
    rw [run]; unfold pownCrM; rw [ite_eq_right g]; exact nanF_isNaN
  obtain ⟨fx, -, x1, x2, -, va⟩ := abs_dom g
  have px : 0 < |F32.val x| := va ▸ (word_pos x1 x2).2.1
  have x0 := abs_pos.1 px
  have key : ExecFloat.Binary.isNaN (pownCrM false m tab x n) = true ∨
      F32.IsRound m (F32.val x ^ n.toInt) (pownCrM false m tab x n) := by
    unfold pownCrM
    rw [ite_eq_left g]
    by_cases n0 : n = 0#64
    · rw [ite_eq_left n0, n0, show (0#64 : BitVec 64).toInt = 0 from rfl, zpow_zero]
      right
      have one : val (f64w wOne) = 1 := by
        have := F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
        push_cast at this; exact this.2
      have fo : Fin64 (f64w wOne) := (SignW.spec (.inl rfl)).1
      have e : rndM m (f64w wOne) = one32 := by
        cases m <;> float_decide [rndM, f64w, wOne, one32]
      have m1 : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
      have := Mathri.F64.rndM_isRound m fo (by rw [one]; exact one_pos)
        (by rw [one]; exact m1) one_pos
        (by rw [one])
      rwa [e] at this
    rw [ite_eq_right n0]
    obtain ⟨ft, et, X0, XB⟩ := pownT_spec false m tabOK g n0
    have fb := pownFb_spec m (n := n) fx x0
    rw [pow_sign g n] at fb ⊢
    exact crM_spec m ft (signD_spec x n) X0 XB et fb
  rw [run]
  exact key.imp_right fun r => ⟨fx, x0, r⟩

/-- `mathri_pownf_cr` outside round-to-nearest. -/
def pownfDir : TryDir where
  k := .f32n
  func := "pownf"
  F := .mk fun p : ℝ × ℤ => p.1 ^ p.2
  dom p := p.1 ≠ 0
  alt := pownCrFn false "mathri_pownf_cr_any"
  anyMode m _ d := by
    change ExecFloat.Binary.isNaN ((pownCrFn false "mathri_pownf_cr_any").runM m d.1 d.2) = true ∨ _
    refine (pown_cr_spec _ m d.1 d.2).imp_right fun ⟨fx, x0, r⟩ => ?_
    refine ⟨fx, x0, ?_⟩
    change F32.IsRound m ((Erased.mk fun p : ℝ × ℤ => p.1 ^ p.2).out (F32.val d.1, d.2.toInt))
      ((pownCrFn false "mathri_pownf_cr_any").runM m d.1 d.2)
    rw [Erased.out_mk]; exact r
  theorem_ := "Mathri.Pow.F32.Any.pownfDir"

def pownf_p0 : TryMode := tryPownf ClampInst.pownf_p0_f64 (by decide) false "mathri_pownf_p0_any"
  "Mathri.Pow.F32.Any.pownf_p0"
def pownf_p7 : TryMode := tryPownf ClampInst.pownf_p7 (by decide) false "mathri_pownf_p7_any"
  "Mathri.Pow.F32.Any.pownf_p7"
def pownf_p9 : TryMode := tryPownf P9.Inst.pownf_p9 (by decide) false "mathri_pownf_p9_any"
  "Mathri.Pow.F32.Any.pownf_p9"
def pownf_p14 : TryMode := tryPownf P14.Inst.pownf_p14 (by decide) false "mathri_pownf_p14_any"
  "Mathri.Pow.F32.Any.pownf_p14"
def pownf_p14_f64 : TryMode := tryPownf ClampInst.pownf_p14_f64 (by decide) false
  "mathri_pownf_p14_f64_any" "Mathri.Pow.F32.Any.pownf_p14_f64"

namespace NoFma

def pownf_p0 : TryMode := tryPownf ClampInst.NoFma.pownf_p0_f64 (by decide) true
  "mathri_pownf_p0_nofma_any" "Mathri.Pow.F32.Any.NoFma.pownf_p0"
def pownf_p7 : TryMode := tryPownf ClampInst.NoFma.pownf_p7 (by decide) true
  "mathri_pownf_p7_nofma_any" "Mathri.Pow.F32.Any.NoFma.pownf_p7"
def pownf_p14 : TryMode := tryPownf P14.NoFma.pownf_p14 (by decide) true
  "mathri_pownf_p14_nofma_any" "Mathri.Pow.F32.Any.NoFma.pownf_p14"
def pownf_p14_f64 : TryMode := tryPownf ClampInst.NoFma.pownf_p14_f64 (by decide) true
  "mathri_pownf_p14_f64_nofma_any" "Mathri.Pow.F32.Any.NoFma.pownf_p14_f64"

end NoFma

end Mathri.Pow.F32.Any
