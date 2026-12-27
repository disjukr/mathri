/-
`rootn(x, n)` in the caller's rounding mode: for `|x|` normal and not `1`, `n ≠ 0`, and `x > 0` or
`n` odd,

    t = logM(|x|) / n,   then `pnM` or `crM` on `2^t` with the sign of `x`

and NaN elsewhere. `rootPn_runM`, `rootCr_runM` are what the programs compute in the mode `m`;
`tryRootnf`, `rootnfDir` the instances.
-/
module

public import Mathri.Pow.F32.AnyMode.Pown
public import Mathri.Rootn.Promise
public import Mathri.Rootn.F32.FastInst
public import Mathri.Rootn.F32.NoFma
public import Mathri.Rootn.F32.P14.Inst
public import Mathri.Rootn.F32.P14.NoFma
import Mathri.Pow.F32.FastFns
import Mathri.Pow.F32.FastRed
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.CellNeg
import Mathri.F64.ModeDiv
import Mathri.F64.ModeRound
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Rootn.F32.Any

open Mathri.IR Mathri.Pow Mathri.Pow.F32.Any Mathri.F64 Mathri.Exp2 Mathri.Pow.F32.Fast
  FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (l64TabOK)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `1` iff `x < 0` by its sign bit and `n` is even. -/
def evenNegIR {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  .and (.shr (.bits x) 31) (.xor (.trunc n) (.word 1#32))

/-- `rootn` of `[n, x]`: `k` on the context after `g ≈ log2 |x|`. -/
def rootRedIR (nf : Bool) (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .u64, .f32] .f32) :
    Exp [.u64, .f32] .f32 :=
  .note (.rem "Only for |x| normal and not 1, n != 0, and x > 0 or n odd; NaN leaves the rest") <|
  .ite (absG (v# 1))
    (.ite (.eq (v# 0) (.word 0#64)) (.ofBits (.word 0x7fc00000#32))
      (.ite (.eq (evenNegIR (v# 1) (v# 0)) (.word 0#32))
        (.let_ "nd" (.cvt64 (v# 0))
        (.let_ "x" (.abs (v# 2)) (fkInIR nf T (gIR nf k))))
        (.ofBits (.word 0x7fc00000#32))))
    (.ofBits (.word 0x7fc00000#32))

def rootPnIR (nf : Bool) (T : List (BitVec 64)) : Exp [.u64, .f32] .f32 :=
  rootRedIR nf T
    (.let_ "t" (.div64 (v# 0) (v# 10))
    (.let_ "r" pnIR
      (.ite (.eq (signIR (v# 14) (v# 13)) (.word 0#32)) (v# 0) (.neg (v# 0)))))

/-- `x^(1/1)`, which the ends never decide. -/
def rootFbIR :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .u64, .f32] .f32 :=
  .note (.rem "rootn(x, 1) = x is exact") <|
  .ite (.eq (v# 11) (.word 1#64)) (.rnd (.ext (v# 12))) (.ofBits (.word 0x7fc00000#32))

def rootCrIR (nf : Bool) (T : List (BitVec 64)) : Exp [.u64, .f32] .f32 :=
  rootRedIR nf T
    (.let_ "fb" rootFbIR
    (.let_ "s" (.ite (.eq (signIR (v# 13) (v# 12)) (.word 0#32)) (.f64 wOne) (.f64 wMOne))
    (.let_ "t" (.div64 (v# 2) (v# 12)) crIR)))

/-! ## The values -/

def evenNegW (x : Binary32) (n : BitVec 64) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31) &&& (n.setWidth 32 ^^^ 1#32)

/-- The guard. -/
def RootG (x : Binary32) (n : BitVec 64) : Prop := AbsG x ∧ n ≠ 0#64 ∧ evenNegW x n = 0#32

instance (x : Binary32) (n : BitVec 64) : Decidable (RootG x n) := by unfold RootG; infer_instance

def rootT (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) : Binary64 :=
  div64M m (logM nf m T (ExecFloat.Binary.abs x)) (cvt64M m n)

def rootFb (m : Mode) (x : Binary32) (n : BitVec 64) : Binary32 :=
  if n = 1#64 then rndM m (extM m x) else nanF

def rootPnM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    Binary32 :=
  if RootG x n then
    if signW x n = 0#32 then pnM m (rootT nf m T x n) else -(pnM m (rootT nf m T x n))
  else nanF

def rootCrM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    Binary32 :=
  if RootG x n then crM m (signD x n) (rootFb m x n) (rootT nf m T x n) else nanF

local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

private theorem rootRedIR_nan (nf : Bool) (m : Mode) (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .u64, .f32] .f32)
    (x : Binary32) (n : BitVec 64) (h : ¬ RootG x n) :
    (rootRedIR nf T k).evalM m consts (.cons n (.cons x .nil)) = nanF := by
  have e : (evenNegIR (v# 1) (v# 0) : Exp [.u64, .f32] .u32).evalM m consts
      (.cons n (.cons x .nil)) = evenNegW x n := rfl
  unfold rootRedIR
  simp only [Exp.evalM, Env.get, absG_evalM, e, decide_eq_true_eq]
  unfold RootG at h
  split_ifs with a b c
  · rfl
  · exact (h ⟨a, b, c⟩).elim
  · rfl
  · rfl

private theorem rootRedIR_evalM (nf : Bool) (m : Mode) (T : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .u64, .f32] .f32)
    (x : Binary32) (n : BitVec 64) (h : RootG x n) :
    ∃ (p q w2 kt w : Binary64) (j u : BitVec 32) (ix : BitVec 64),
      (rootRedIR nf T k).evalM m consts (.cons n (.cons x .nil)) = k.evalM m consts
        (.cons (logM nf m T (ExecFloat.Binary.abs x)) (.cons p (.cons q (.cons w2 (.cons kt
          (.cons w (.cons j (.cons u (.cons ix (.cons (ExecFloat.Binary.abs x)
          (.cons (cvt64M m n) (.cons n (.cons x .nil))))))))))))) := by
  obtain ⟨g, n0, ev⟩ := h
  have fx : F32.Fin32 (ExecFloat.Binary.abs x) := (abs_dom g).2.1
  obtain ⟨j, u, ix, e1⟩ := fkInIR_evalM nf m consts T (gIR nf k) fx
    (.cons (cvt64M m n) (.cons n (.cons x .nil)))
  obtain ⟨p, q, w2, e2⟩ := gIR_evalM nf m consts k (ktM m T (ExecFloat.Binary.abs x))
    (wM nf m T (ExecFloat.Binary.abs x)) (.cons j (.cons u (.cons ix
      (.cons (ExecFloat.Binary.abs x) (.cons (cvt64M m n) (.cons n (.cons x .nil)))))))
  refine ⟨p, q, w2, ktM m T (ExecFloat.Binary.abs x), wM nf m T (ExecFloat.Binary.abs x), j, u,
    ix, ?_⟩
  have e : (evenNegIR (v# 1) (v# 0) : Exp [.u64, .f32] .u32).evalM m consts
      (.cons n (.cons x .nil)) = evenNegW x n := rfl
  have z : ¬ (decide (n = 0#64) = true) := by rwa [decide_eq_true_eq]
  unfold rootRedIR
  simp only [Exp.evalM, Env.get, absG_evalM, e, decide_eq_true g, decide_eq_true ev, ite_true]
  rw [ite_eq_right z]
  exact e1.trans e2

private theorem rootFbIR_evalM (m : Mode) (g p q w2 kt w : Binary64) (j u : BitVec 32)
    (ix : BitVec 64) (x0 : Binary32) (nd : Binary64) (n : BitVec 64) (x : Binary32) :
    rootFbIR.evalM m consts (.cons g (.cons p (.cons q (.cons w2 (.cons kt (.cons w (.cons j
      (.cons u (.cons ix (.cons x0 (.cons nd (.cons n (.cons x .nil))))))))))))) =
      rootFb m x n := by
  unfold rootFbIR rootFb
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem rootPn_runM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    (rootPnIR nf T).evalM m consts (.cons n (.cons x .nil)) = rootPnM nf m T x n := by
  unfold rootPnIR rootPnM
  by_cases h : RootG x n
  swap
  · rw [ite_eq_right h, rootRedIR_nan nf m T _ x n h]
  rw [ite_eq_left h]
  obtain ⟨p, q, w2, kt, w, j, u, ix, e⟩ := rootRedIR_evalM nf m T
    (.let_ "t" (.div64 (v# 0) (v# 10)) (.let_ "r" pnIR
      (.ite (.eq (signIR (v# 14) (v# 13)) (.word 0#32)) (v# 0) (.neg (v# 0))))) x n h
  rw [e]
  simp only [Exp.evalM, Env.get, pnIR_evalM, signIR_evalM, decide_eq_true_eq]
  rfl

theorem rootCr_runM (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    (rootCrIR nf T).evalM m consts (.cons n (.cons x .nil)) = rootCrM nf m T x n := by
  unfold rootCrIR rootCrM
  by_cases h : RootG x n
  swap
  · rw [ite_eq_right h, rootRedIR_nan nf m T _ x n h]
  rw [ite_eq_left h]
  obtain ⟨p, q, w2, kt, w, j, u, ix, e⟩ := rootRedIR_evalM nf m T
    (.let_ "fb" rootFbIR
      (.let_ "s" (.ite (.eq (signIR (v# 13) (v# 12)) (.word 0#32)) (.f64 wOne) (.f64 wMOne))
      (.let_ "t" (.div64 (v# 2) (v# 12)) crIR))) x n h
  rw [e]
  simp only [Exp.evalM, Env.get, crIR_evalM, rootFbIR_evalM, signIR_evalM, decide_eq_true_eq]
  rfl

/-! ## The results -/

/-- `n` as a binary64 of the mode `m`. -/
private theorem cvt_near (m : Mode) {n : BitVec 64} (h0 : n ≠ 0#64) :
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

/-- `t` against the exponent `X = log2 |x| / n`. -/
theorem rootT_spec (nf : Bool) (m : Mode) (hT : l64TabOK R Lh Ll = true) {x : Binary32}
    {n : BitVec 64} (h : AbsG x) (h0 : n ≠ 0#64) :
    Fin64 (rootT nf m (fkTab R Lh Ll) x n) ∧
      abs (val (rootT nf m (fkTab R Lh Ll) x n) - Real.logb 2 |F32.val x| / (n.toInt : ℝ)) ≤
        1 / 2 ^ 45 * abs (Real.logb 2 |F32.val x| / (n.toInt : ℝ)) ∧
      Real.logb 2 |F32.val x| / (n.toInt : ℝ) ≠ 0 ∧
      abs (Real.logb 2 |F32.val x| / (n.toInt : ℝ)) ≤ 2 ^ 140 := by
  obtain ⟨-, -, x1, x2, x4, va⟩ := abs_dom h
  obtain ⟨fg, eg, L0, L1⟩ := logM_spec nf m hT x1 x2 x4
  rw [va] at eg L0 L1
  obtain ⟨fy, ey, N1, N2⟩ := cvt_near m h0
  unfold rootT
  generalize logM nf m (fkTab R Lh Ll) (ExecFloat.Binary.abs x) = g at *
  generalize Real.logb 2 |F32.val x| = L at *
  generalize cvt64M m n = yd at *
  generalize (n.toInt : ℝ) = N at *
  have a0 := abs_nonneg L
  have Np : 0 < |N| := lt_of_lt_of_le one_pos N1
  have N0 : N ≠ 0 := abs_pos.1 Np
  have L00 : L ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) L0)
  have X0 : L / N ≠ 0 := div_ne_zero L00 N0
  have XB : |L / N| ≤ 2 ^ 140 := by
    rw [abs_div]
    exact (div_le_self a0 N1).trans (L1.trans (by norm_num))
  have yl : |N| * (1 - 4 / 2 ^ 53) ≤ |val yd| := by
    have a := abs_sub_abs_le_abs_sub N (val yd)
    rw [abs_sub_comm] at a
    linarith only [a, ey]
  have yp : 0 < |val yd| := lt_of_lt_of_le (mul_pos Np (by norm_num)) yl
  have y0 : val yd ≠ 0 := abs_pos.1 yp
  have gl : |val g| ≤ |L| * (1 + 200 / 2 ^ 53) := by
    have a := abs_le_of_sub eg
    linarith only [a]
  have y1 : 1 / 2 ≤ |val yd| := by
    have := mul_le_mul_of_nonneg_right N1 (by norm_num : (0 : ℝ) ≤ 1 - 4 / 2 ^ 53)
    norm_num at this yl ⊢
    linarith only [this, yl]
  have pb : |val g / val yd| ≤ 2 ^ (140 : ℤ) := by
    rw [abs_div, div_le_iff₀ yp]
    refine le_trans (gl.trans (mul_le_mul_of_nonneg_right L1 (by norm_num))) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left y1 (by positivity))
    norm_num
  obtain ⟨ft, et⟩ :=
    divM_err m fg fy y0 (pb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨ft, ?_, X0, XB⟩
  have d : |val g / val yd - L / N| ≤ 205 / 2 ^ 53 * |L / N| := by
    rw [show val g / val yd - L / N = ((val g - L) * N + L * (N - val yd)) / (val yd * N) by
      field_simp; ring, abs_div, abs_div L N, abs_mul (val yd) N,
      div_le_iff₀ (mul_pos yp Np)]
    rw [show 205 / 2 ^ 53 * (|L| / |N|) * (|val yd| * |N|) = 205 / 2 ^ 53 * |L| * |val yd| by
      field_simp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm N]
    have p1 := mul_le_mul_of_nonneg_right eg Np.le
    have p2 := mul_le_mul_of_nonneg_left ey a0
    have p3 := mul_le_mul_of_nonneg_left yl (mul_nonneg (by norm_num : (0 : ℝ) ≤ 205 / 2 ^ 53) a0)
    have p4 := mul_nonneg a0 Np.le
    norm_num at p1 p2 p3 p4 ⊢
    linarith only [p1, p2, p3, p4]
  have pl : (2 : ℝ) ^ (-90 : ℤ) ≤ |L / N| := by
    rw [abs_div, le_div_iff₀ Np]
    refine le_trans (mul_le_mul_of_nonneg_left N2 (by positivity)) (le_trans ?_ L0)
    norm_num
  have eta : (2 : ℝ) * η ≤ 1 / 2 ^ 100 * |L / N| := by
    have a : (η : ℝ) ≤ 1 / 2 ^ 900 := by
      unfold η
      rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have b := mul_le_mul_of_nonneg_left pl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    norm_num at a b ⊢
    linarith only [a, b]
  have hu : 2 * u = 2 / 2 ^ 53 := by norm_num [u]
  rw [hu] at et
  have a1 := abs_sub_abs_le_abs_sub (val g / val yd) (L / N)
  have a2 := abs_sub_le (val (div64M m g yd)) (val g / val yd) (L / N)
  have a3 := abs_nonneg (L / N)
  change |val (div64M m g yd) - val g / val yd| ≤ _ at et
  linarith only [a1, a2, d, et, eta, a3]

/-- The guard and the sign of the root. -/
private theorem root_dom {x : Binary32} {n : BitVec 64} (h : RootG x n) :
    (0 < F32.val x ∨ OddN n) ∧
      rootR (F32.val x) n.toInt =
        val (signD x n) * (2 : ℝ) ^ (Real.logb 2 |F32.val x| / (n.toInt : ℝ)) := by
  obtain ⟨g, -, ev⟩ := h
  obtain ⟨fx, -, x1, x2, -, va⟩ := abs_dom g
  have px : 0 < |F32.val x| := va ▸ (word_pos x1 x2).2.1
  have v0 := abs_pos.1 px
  have hw := F32.bits32_lt x
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x fx
  have sh : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 =
      if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0#32 else 1#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftRight_eq_div_pow]
    split_ifs with c <;> simp <;> omega
  have one : val (f64w wOne) = 1 := by
    have := F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at this; exact this.2
  have mone : val (f64w wMOne) = -1 := by
    have := F64.of_decodes (w := wMOne) (q := -1) (by decide +kernel)
    push_cast at this; exact this.2
  have root : (2 : ℝ) ^ (Real.logb 2 |F32.val x| / (n.toInt : ℝ)) =
      |F32.val x| ^ ((1 : ℝ) / n.toInt) := by
    rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) px]
  rw [root]
  unfold rootR signD signW
  rw [sh]
  by_cases c : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have p : 0 < F32.val x := lt_of_le_of_ne (s1 c) v0.symm
    rw [ite_eq_left c, BitVec.zero_and, ite_eq_left rfl, one, one_mul,
      ite_eq_right (not_lt.2 p.le), abs_of_pos p]
    exact ⟨.inl p, rfl⟩
  · have p : F32.val x < 0 := lt_of_le_of_ne (s2 (not_lt.1 c)) v0
    unfold evenNegW at ev
    rw [sh, ite_eq_right c] at ev
    have od : n.toNat % 2 = 1 := by
      have := congrArg BitVec.toNat ev
      rw [BitVec.toNat_and, BitVec.toNat_xor, BitVec.toNat_setWidth,
        show (1#32).toNat = 1 from rfl, BitVec.toNat_zero, Nat.and_comm, Nat.and_one_is_mod,
        Nat.xor_mod_two_eq] at this
      omega
    have w1 : 1#32 &&& n.setWidth 32 = 1#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.and_comm, show (1#32).toNat = 1 from rfl,
        Nat.and_one_is_mod]
      omega
    have o : OddN n := by
      unfold OddN
      rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]; split_ifs <;> omega
    rw [ite_eq_right c, w1, ite_eq_right (show ¬(1#32 : BitVec 32) =
      0#32 by decide), mone, neg_one_mul, ite_eq_left p,
      abs_of_neg p]
    exact ⟨.inr o, rfl⟩

private theorem signD_spec (x : Binary32) (n : BitVec 64) : SignW (signD x n) := by
  unfold signD; split_ifs
  exacts [.inl rfl, .inr rfl]

/-- `rootn(x, 1) = x`, rounded in `m`. -/
private theorem rootFb_spec (m : Mode) {x : Binary32} {n : BitVec 64} (hx : F32.Fin32 x)
    (x0 : F32.val x ≠ 0) :
    ExecFloat.Binary.isNaN (rootFb m x n) = true ∨
      F32.IsRound m (rootR (F32.val x) n.toInt) (rootFb m x n) := by
  obtain ⟨fa, va⟩ := extM_spec m hx
  have xm : |F32.val x| ≤ F32.maxR := F32.abs_val_le_max hx
  unfold rootFb
  by_cases c1 : n = 1#64
  swap
  · rw [ite_eq_right c1]; exact .inl nanF_isNaN
  rw [ite_eq_left c1]
  right
  have r1 : rootR (F32.val x) n.toInt = F32.val x := by
    rw [show n.toInt = 1 by rw [c1]; rfl]
    unfold rootR
    split_ifs <;> simp
  rw [r1, ← va]
  rcases lt_or_gt_of_ne x0 with g | g
  · rw [← va] at g xm
    exact Mathri.F64.rndM_isRound_neg m fa g (by
      rw [abs_of_neg g] at xm; exact neg_le.1 xm) g rfl
  · rw [← va] at g xm
    exact Mathri.F64.rndM_isRound m fa g (le_trans (le_abs_self _) xm) g rfl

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
def rootPnFn (nf : Bool) (name : String) : Fn2N := ⟨name, rootPnIR nf tab⟩

/-- The correctly rounded program. -/
def rootCrFn (nf : Bool) (name : String) : Fn2N := ⟨name, rootCrIR nf tab⟩

private theorem isNaN_neg (z : Binary32) :
    ExecFloat.Binary.isNaN (-z) = ExecFloat.Binary.isNaN z := by
  unfold ExecFloat.Binary.isNaN
  rw [ExecFloat.Binary.toModel_neg, Model.isNaN_neg]

/-- **The faithful program** is NaN or within `2^p` ulp, for every `p ≥ 0`. -/
private theorem root_pn_spec (nf : Bool) (name : String) (m : Mode) {p : ℤ} (hp : 0 ≤ p)
    {x : Binary32} {n : BitVec 64}
    (h : ExecFloat.Binary.isNaN ((rootPnFn nf name).runM m x n) = false) :
    (F32.Fin32 x ∧ F32.val x ≠ 0 ∧ n ≠ 0#64 ∧ (0 < F32.val x ∨ OddN n)) ∧
      Close32 ((rootPnFn nf name).runM m x n) (rootR (F32.val x) n.toInt) p := by
  have run : (rootPnFn nf name).runM m x n = rootPnM nf m tab x n := rootPn_runM nf m tab x n
  rw [run] at h ⊢
  unfold rootPnM at h ⊢
  by_cases g : RootG x n
  swap
  · rw [ite_eq_right g, nanF_isNaN] at h; exact (Bool.false_ne_true h.symm).elim
  rw [ite_eq_left g] at h ⊢
  obtain ⟨o, r⟩ := root_dom g
  obtain ⟨fx, -, x1, x2, -, va⟩ := abs_dom g.1
  have px : 0 < |F32.val x| := va ▸ (word_pos x1 x2).2.1
  refine ⟨⟨fx, abs_pos.1 px, g.2.1, o⟩, ?_⟩
  obtain ⟨ft, et, -, -⟩ := rootT_spec nf m tabOK g.1 g.2.1
  have c := pnM_spec m hp (t := rootT nf m tab x n) ft et
  have pr := Mathri.Real.two_rpow_pos (Real.logb 2 |F32.val x| / (n.toInt : ℝ))
  have one : val (f64w wOne) = 1 := by
    have := F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at this; exact this.2
  have mone : val (f64w wMOne) = -1 := by
    have := F64.of_decodes (w := wMOne) (q := -1) (by decide +kernel)
    push_cast at this; exact this.2
  rw [r]
  unfold signD
  by_cases s : signW x n = 0#32
  · rw [ite_eq_left s] at h ⊢
    rw [ite_eq_left s, one, one_mul]
    rcases c with q | c
    · exact (Bool.false_ne_true (h.symm.trans q)).elim
    · exact c
  · rw [ite_eq_right s] at h ⊢
    rw [ite_eq_right s, mone, neg_one_mul]
    rcases c with q | c
    · rw [isNaN_neg] at h; exact (Bool.false_ne_true (h.symm.trans q)).elim
    · exact close_neg pr.ne' c

/-- Where the faithful program is not NaN, `RootnEnds32` keeps. -/
private theorem rootn_patch {f f' : Binary32 → BitVec 64 → Binary32} (h : RootnEnds32 f)
    (H : ∀ x n, f' x n = f x n ∨
      (F32.Fin32 x ∧ F32.val x ≠ 0 ∧ n ≠ 0#64 ∧ (0 < F32.val x ∨ OddN n))) : RootnEnds32 f' := by
  have off : ∀ x n, (F32.Fin32 x → F32.val x ≠ 0 → n ≠ 0#64 → (0 < F32.val x ∨ OddN n) → False) →
      f' x n = f x n := fun x n g => (H x n).resolve_right fun ⟨a, b, c, d⟩ => g a b c d
  unfold RootnEnds32 at h ⊢
  dsimp only [RootnEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  have ff : ∀ {x : Binary32}, ExecFloat.Binary.isFinite x = false → F32.Fin32 x → False :=
    fun a b => by unfold F32.Fin32 at b; rw [a] at b; cases b
  refine ⟨fun x => ?_, fun x n ha => ?_, fun x n hx hn0 => ?_, fun x n hx hn0 hs ho => ?_,
    fun x n hx hn0 hs => ?_, fun x n fx hx hn0 ho => ?_⟩
  · rw [show f' x 0 = f x 0 from off x 0 fun _ _ c _ => c rfl]; exact g1 x
  · rw [off _ _ fun fx _ _ _ => ff (nan_fin32 x ha) fx]; exact g2 x n ha
  · rw [off _ _ fun _ p _ _ => p hx.2]; exact g3 x n hx hn0
  · rw [off _ _ fun fx _ _ _ => ff hx.1 fx]; exact g4 x n hx hn0 hs ho
  · rw [off _ _ fun fx _ _ _ => ff hx.1 fx]; exact g5 x n hx hn0 hs
  · rw [off _ _ fun _ _ _ d => d.elim (lt_asymm hx) ho]; exact g6 x n fx hx hn0 ho

/-- A `_pN` program of `rootnf` with the faithful program outside round-to-nearest. -/
def tryRootnf (c : CertifiedRootnf) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) : TryMode where
  F := Rootn.rootnf
  onRun f _ a := match a with
    | .cr => RootnSpec32CR fun x n => f (x, n)
    | .p k => RootnSpec32 (fun x n => f (x, n)) k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofRootnf c
  alt := rootPnFn nf name
  anyMode m _ := by
    change RootnSpec32 (fun x n => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((rootPnFn nf name).runM m x n) = false
      then (rootPnFn nf name).runM m x n else c.fn.run x n) c.p
    refine ⟨fun x n hd => ?_, rootn_patch c.sound.2 fun x n => ?_⟩
    · dsimp only
      split_ifs with h
      · exact (root_pn_spec nf name m hp h.2).2
      · exact c.sound.1 x n hd
    · split_ifs with h
      · exact .inr (root_pn_spec nf name m le_rfl h.2).1
      · exact .inl rfl
  theorem_ := thm

/-- **The correctly rounded program** is NaN, or the root rounded in the mode, on its domain. -/
private theorem root_cr_spec (name : String) (m : Mode) (x : Binary32) (n : BitVec 64) :
    ExecFloat.Binary.isNaN ((rootCrFn false name).runM m x n) = true ∨
      ((F32.Fin32 x ∧ F32.val x ≠ 0 ∧ n ≠ 0#64 ∧ (0 < F32.val x ∨ OddN n)) ∧
        F32.IsRound m (rootR (F32.val x) n.toInt) ((rootCrFn false name).runM m x n)) := by
  have run : (rootCrFn false name).runM m x n = rootCrM false m tab x n :=
    rootCr_runM false m tab x n
  rw [run]
  unfold rootCrM
  by_cases g : RootG x n
  swap
  · rw [ite_eq_right g]; exact .inl nanF_isNaN
  rw [ite_eq_left g]
  obtain ⟨o, r⟩ := root_dom g
  obtain ⟨fx, -, x1, x2, -, va⟩ := abs_dom g.1
  have px : 0 < |F32.val x| := va ▸ (word_pos x1 x2).2.1
  have x0 := abs_pos.1 px
  obtain ⟨ft, et, X0, XB⟩ := rootT_spec false m tabOK g.1 g.2.1
  have fb := rootFb_spec m (n := n) fx x0
  rw [r] at fb ⊢
  exact (crM_spec m ft (signD_spec x n) X0 XB et fb).imp_right fun c =>
    ⟨⟨fx, x0, g.2.1, o⟩, c⟩

/-- `mathri_rootnf_cr` outside round-to-nearest. -/
def rootnfDir : TryDir where
  k := .f32n
  func := "rootnf"
  F := .mk fun p : ℝ × ℤ => rootR p.1 p.2
  dom p := p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (0 < p.1 ∨ p.2 % 2 = 1)
  alt := rootCrFn false "mathri_rootnf_cr_any"
  anyMode m _ d := by
    change ExecFloat.Binary.isNaN ((rootCrFn false "mathri_rootnf_cr_any").runM m d.1 d.2) =
      true ∨ _
    refine (root_cr_spec _ m d.1 d.2).imp_right fun ⟨⟨fx, x0, n0, o⟩, r⟩ => ?_
    refine ⟨fx, ⟨x0, fun e => n0 (BitVec.toInt_inj.1 (e.trans (by rfl))), o⟩, ?_⟩
    change F32.IsRound m ((Erased.mk fun p : ℝ × ℤ => rootR p.1 p.2).out (F32.val d.1, d.2.toInt))
      ((rootCrFn false "mathri_rootnf_cr_any").runM m d.1 d.2)
    rw [Erased.out_mk]; exact r
  theorem_ := "Mathri.Rootn.F32.Any.rootnfDir"

def rootnf_p0 : TryMode := tryRootnf Mathri.Rootn.F32.FastInst.rootnf_p0_f64 (by decide) false
  "mathri_rootnf_p0_any" "Mathri.Rootn.F32.Any.rootnf_p0"
def rootnf_p7 : TryMode := tryRootnf Mathri.Rootn.F32.FastInst.rootnf_p7 (by decide) false
  "mathri_rootnf_p7_any" "Mathri.Rootn.F32.Any.rootnf_p7"
def rootnf_p14 : TryMode := tryRootnf Mathri.Rootn.F32.P14.Inst.rootnf_p14 (by decide) false
  "mathri_rootnf_p14_any" "Mathri.Rootn.F32.Any.rootnf_p14"
def rootnf_p14_f64 : TryMode := tryRootnf Mathri.Rootn.F32.FastInst.rootnf_p14_f64 (by decide) false
  "mathri_rootnf_p14_f64_any" "Mathri.Rootn.F32.Any.rootnf_p14_f64"

namespace NoFma

def rootnf_p0 : TryMode := tryRootnf Mathri.Rootn.F32.NoFma.rootnf_p0_f64 (by decide) true
  "mathri_rootnf_p0_nofma_any" "Mathri.Rootn.F32.Any.NoFma.rootnf_p0"
def rootnf_p7 : TryMode := tryRootnf Mathri.Rootn.F32.NoFma.rootnf_p7 (by decide) true
  "mathri_rootnf_p7_nofma_any" "Mathri.Rootn.F32.Any.NoFma.rootnf_p7"
def rootnf_p14 : TryMode := tryRootnf Mathri.Rootn.F32.P14.NoFma.rootnf_p14 (by decide) true
  "mathri_rootnf_p14_nofma_any" "Mathri.Rootn.F32.Any.NoFma.rootnf_p14"
def rootnf_p14_f64 : TryMode := tryRootnf Mathri.Rootn.F32.NoFma.rootnf_p14_f64 (by decide) true
  "mathri_rootnf_p14_f64_nofma_any" "Mathri.Rootn.F32.Any.NoFma.rootnf_p14_f64"

end NoFma

end Mathri.Rootn.F32.Any
