/-
What the programs of the caller's rounding mode of the binary32 powers share:

    t = y·logM(x),   then `pnM` (`_pN`) or `crM` (`_cr`) on `2^t`

`expIR`, `pnIR`, `crIR` and `gIR` with their values (`pown`, `rootn` and `compoundn` run them),
and `powT_spec`, `t` against `y·log2 x`. The programs of `powf` and `powrf` are in `Clamp`.
-/
module

public import Mathri.Pow.F32.AnyMode.Log
public import Mathri.Pow.F32.AnyMode.Ends
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.Pow.F32.Shell
import Mathri.F32.Class
import Mathri.F64.ModeRound
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Exp2 Mathri.Pow.F32.Fast FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64 (maIR)
open Mathri.Log2 (l64TabOK wAdd)
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `2^t` for `t` in `v# 0`. -/
def expIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "E = 2^t: s = t + 1.5*2^46 rounds t to a multiple of 1/64, r = t - (s - SH)") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH))
  (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
  (.let_ "sb" (.bits64 (v# 1)) (e2CoreIR Exp2.F32.Inst.W)))

/-- `pnM` on `[t, …]`. -/
def pnIR {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .note (.rem "2^t from 2^-150 up to 2^128; 0 and +inf beyond") <|
  .ite (.lt64 (v# 0) (.f64 wOvf))
    (.ite (.lt64 (v# 0) (.f64 wUnd)) (.flag .underflow (.f32 1) (.f32 0))
      (.let_ "E" expIR
      (.ite (.lt64 (v# 0) (.f64 wTop)) (F32.rndWIR (v# 0)) (.ofBits (.word 0x7fc00000#32)))))
    (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32)))

/-- `crM` on `[t, s, fb, …]`. -/
def crIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f32 :: Γ) .f32 :=
  .note (.rem "|t| < 2^-30: 2^t is next to 1, and rounds like 1 -+ 2^-40") <|
  .ite (.lt64 (.mul64 (v# 0) (v# 0)) (.f64 wSqT))
    (.ite (.lt64 (v# 0) (.f64 0)) (.rnd (.mul64 (.f64 wDn) (v# 1)))
      (.rnd (.mul64 (.f64 wUp) (v# 1)))) <|
  .note (.rem "Far out: rnd of 2^-200 or of 2^200 rounds like 2^t in every mode") <|
  .ite (.lt64 (v# 0) (.f64 wOvf))
    (.ite (.lt64 (v# 0) (.f64 wUnd)) (.rnd (.mul64 (.f64 wCPTiny) (v# 1)))
      (.let_ "E" expIR
      (.let_ "hi" (.mul64 (v# 0) (.f64 wHiE))
      (.ite (.lt64 (v# 0) (.f64 wTop))
        (.note (.rem "A subnormal result is left: rounding an inexact end would raise underflow") <|
          .ite (.lt64 (v# 1) (.f64 wSub)) (v# 4)
          (.note (.rem "The result is decided when E*(1 -+ 2^-37) round to one float") <|
            .let_ "lo" (.mul64 (v# 1) (.f64 wLoE))
            (.let_ "a" (.rnd (.mul64 (v# 0) (v# 4)))
            (.ite (.eq (.bits (v# 0)) (.bits (.rnd (.mul64 (v# 2) (v# 5))))) (v# 0) (v# 6)))))
        (v# 4)))))
    (.rnd (.mul64 (.f64 wCPBig) (v# 1)))

/-- `g ≈ log2 x` from `[kt, w, …]`, then `k` on `[g, p, q, w2, kt, w, …]`. -/
def gIR (nf : Bool) {Γ : List Ty} {τ : Ty}
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) :
    Exp (.f64 :: .f64 :: Γ) τ :=
  .note (.rem "g = kt + log2(1 + w) = log2 x") <|
  .let_ "w2" (.mul64 (v# 1) (v# 1))
  (.let_ "q" (maIR nf (v# 0) (maIR nf (v# 2) (.f64 wC5) (.f64 wC4))
    (maIR nf (v# 2) (.f64 wC3) (.f64 wC2)))
  (.let_ "p" (maIR nf (v# 3) (.f64 wC1) (v# 2))
  (.let_ "g" (maIR nf (v# 2) (v# 1) (v# 0)) k)))

/-! ## The values -/

/-- `t = y·log2 x` in the mode `m`. -/
def powT (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x y : Binary32) : Binary64 :=
  mul64M m (extF y) (logM nf m T x)

/-- The value of `powFbIR`. -/
def powFb (m : Mode) (x y : Binary32) : Binary32 :=
  if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) = 0x3f800000#32 then rndM m (extM m x)
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) = 0x40000000#32 then
    if mul64M m (extM m x) (extM m x) < f64w wTop then rndM m (mul64M m (extM m x) (extM m x))
    else nanF
  else nanF

theorem expIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (t : Binary64)
    (ρ : Env Γ) : expIR.evalM m pool (.cons t ρ) = expM m t := by
  unfold expIR expM
  simp only [Exp.evalM, Env.get, e2CoreIR_evalM]

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

theorem pnIR_evalM (m : Mode) {Γ : List Ty} (t : Binary64)
    (ρ : Env Γ) : pnIR.evalM m consts (.cons t ρ) = pnM m t := by
  unfold pnIR pnM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, expIR_evalM, F32.rndWIR_evalM]
  rfl

theorem crIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (t s : Binary64)
    (fb : Binary32) (ρ : Env Γ) :
    crIR.evalM m pool (.cons t (.cons s (.cons fb ρ))) = crM m s fb t := by
  unfold crIR crM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, expIR_evalM]
  rfl

theorem maIR_evalM (nf : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (a b c : Exp Γ .f64) (ρ : Env Γ) :
    (maIR nf a b c).evalM m pool ρ =
      maM nf m (a.evalM m pool ρ) (b.evalM m pool ρ) (c.evalM m pool ρ) := by
  cases nf <;> rfl

theorem fkInIR_evalM (nf : Bool) (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64))
    {Γ : List Ty} {τ : Ty} (k : Exp (.f64 :: .f64 :: .u32 :: .u32 :: .u64 :: .f32 :: Γ) τ)
    {x : Binary32} (hx : F32.Fin32 x) (ρ : Env Γ) :
    ∃ (j u : BitVec 32) (ix : BitVec 64),
      (fkInIR nf T k).evalM m pool (.cons x ρ) = k.evalM m pool
        (.cons (ktM m T x) (.cons (wM nf m T x) (.cons j (.cons u (.cons ix (.cons x ρ)))))) := by
  refine ⟨jF x, wordOf x + 0x00ccaaaa#32, ixF x, ?_⟩
  have h : (fkInIR nf T k).evalM m pool (.cons x ρ) =
      (let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x))
      let z : Binary64 := ExecFloat.Binary.ofNatBits
        (ix - ((ix + wAdd) &&& 0xfff0000000000000#64) + 0x4000000000000000#64).toNat
      k.evalM m pool (.cons (ktM m T x) (.cons (maM nf m z (tab32 T (jF x)) (d64 wM1))
        (.cons (jF x) (.cons (wordOf x + 0x00ccaaaa#32) (.cons ix (.cons x ρ))))))) := by
    simp only [fkInIR, Exp.evalM, Env.get, maIR_evalM]
    rfl
  rw [h, extM_eq m hx]
  rfl

theorem gIR_evalM (nf : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {τ : Ty}
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) (kt w : Binary64)
    (ρ : Env Γ) :
    ∃ p q w2 : Binary64, (gIR nf k).evalM m pool (.cons kt (.cons w ρ)) = k.evalM m pool
      (.cons (gM nf m w kt) (.cons p (.cons q (.cons w2 (.cons kt (.cons w ρ)))))) := by
  refine ⟨maM nf m w (d64 wC1) kt, qM nf m w (mul64M m w w), mul64M m w w, ?_⟩
  simp only [gIR, Exp.evalM, Env.get, maIR_evalM]
  cases nf <;> rfl

theorem dom_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ux ay : Exp Γ .u32)
    (ρ : Env Γ) : (Fast.fkDomIR ux ay).evalM m pool ρ =
      (Fast.fkDomIR (.word (ux.evalM m pool ρ)) (.word (ay.evalM m pool ρ))).evalP P0
        (.nil : Env []) := by
  simp only [Fast.fkDomIR, Exp.evalM, Exp.evalP]
  rfl

theorem dom_evalP {Γ : List Ty} (ux ay : Exp Γ .u32) (ρ : Env Γ) :
    (Fast.fkDomIR ux ay).evalP P0 ρ =
      (Fast.fkDomIR (.word (ux.evalP P0 ρ)) (.word (ay.evalP P0 ρ))).evalP P0 (.nil : Env []) := by
  simp only [Fast.fkDomIR, Exp.evalP]
  rfl

/-! ## The results -/

variable {R Lh Ll : List (BitVec 64)}

/-- `t` against the exponent `X = y·log2 x`. -/
theorem powT_spec (nf : Bool) (m : Mode) (hT : l64TabOK R Lh Ll = true) {x y : Binary32}
    (h : powfG'.evalP P0 (.cons y (.cons x .nil)) = true) :
    Fin64 (powT nf m (fkTab R Lh Ll) x y) ∧
      |val (powT nf m (fkTab R Lh Ll) x y) - F32.val y * Real.logb 2 (F32.val x)| ≤
        1 / 2 ^ 45 * |F32.val y * Real.logb 2 (F32.val x)| ∧
      F32.val y * Real.logb 2 (F32.val x) ≠ 0 ∧
      |F32.val y * Real.logb 2 (F32.val x)| ≤ 2 ^ 140 := by
  obtain ⟨x1, x2, -, x4, fy, y0⟩ := powfG'_dom h
  obtain ⟨fg, eg, L0, L1⟩ := logM_spec nf m hT x1 x2 x4
  have X0 : F32.val y * Real.logb 2 (F32.val x) ≠ 0 :=
    mul_ne_zero y0 (abs_pos.1 (lt_of_lt_of_le (by norm_num) L0))
  obtain ⟨fe, ve⟩ := ext_spec fy
  unfold powT
  generalize logM nf m (fkTab R Lh Ll) x = g at *
  generalize Real.logb 2 (F32.val x) = L at *
  have y1 : |F32.val y| ≤ 2 ^ (128 : ℤ) := Mathri.Pow.abs_le_128 fy
  have y2 : (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val y| := by
    obtain ⟨n, e, hv, -, he⟩ := F32.onGrid_val fy
    have n0 : n ≠ 0 := fun c => y0 (by rw [hv, c, Int.cast_zero, zero_mul])
    have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
    rw [hv, abs_mul, abs_of_pos (F32.two_zpow_pos e)]
    exact (zpow_le_zpow_right₀ (by norm_num) he).trans
      (le_mul_of_one_le_left (F32.two_zpow_pos e).le n1)
  rw [← ve] at y1 y2 ⊢
  generalize extF y = yd at *
  have a0 := abs_nonneg L
  have gb : |val g| ≤ 129 := by
    have a := abs_le_of_sub eg
    linarith only [a, L1, a0]
  have gl : |L| / 2 ≤ |val g| := by
    have a := abs_sub_abs_le_abs_sub L (val g)
    rw [abs_sub_comm] at a
    linarith only [a, eg, a0]
  have pb : |val yd * val g| ≤ 2 ^ (140 : ℤ) := by
    rw [abs_mul]
    exact (mul_le_mul y1 gb (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨ft, et⟩ := mulM_err m fe fg (pb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have XB : |val yd * L| ≤ 2 ^ 140 := by
    rw [abs_mul]
    exact (mul_le_mul y1 L1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  refine ⟨ft, ?_, ve ▸ X0, XB⟩
  have pl : (2 : ℝ) ^ (-174 : ℤ) ≤ |val yd * L| := by
    rw [abs_mul]
    refine le_trans ?_ (mul_le_mul y2 L0 (by norm_num) (abs_nonneg _))
    norm_num
  have eta : (2 : ℝ) * η ≤ 1 / 2 ^ 100 * |val yd * L| := by
    have a : (η : ℝ) ≤ 1 / 2 ^ 900 := by
      unfold η
      rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have b := mul_le_mul_of_nonneg_left pl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    norm_num at a b ⊢
    linarith only [a, b]
  have d : |val yd * val g - val yd * L| ≤ 200 / 2 ^ 53 * |val yd * L| := by
    rw [← mul_sub, abs_mul, abs_mul (val yd) L]
    have := mul_le_mul_of_nonneg_left eg (abs_nonneg (val yd))
    linarith only [this]
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at et
  have a1 := abs_sub_abs_le_abs_sub (val yd * val g) (val yd * L)
  have a2 := abs_sub_le (val (mul64M m yd g)) (val yd * val g) (val yd * L)
  have a0' := abs_nonneg (val yd * L)
  change |val (mul64M m yd g) - val yd * val g| ≤ _ at et
  linarith only [a1, a2, d, et, eta, a0']

end Mathri.Pow.F32.Any
