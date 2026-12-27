/-
The binary64 `compoundn` of any rounding mode, for `-1 < x ≤ 2^898`, `|x| ≥ 2^-50` and
`0 < |n| ≤ 2^53`: the kernel of the powers (`Mathri.Pow.F64.AnyMode.kIR`) with `y = n` and the
logarithm of `1 + x`. With `X = 1 + x` rounded in the mode, `1 + x - X` is exactly one subtraction
away from `X - 1` or `X - x`, which Sterbenz makes exact, so `t ≈ 1 + x - X` costs one rounding in
any mode, and `log2(1 + x) = log2 X + t/(X·log 2)` up to `2^-93`. In the cells around `1`, `r = x`
and the low part is zero (`compoundn_red`).
-/
module

public import Mathri.Pow.F64.AnyMode.Spec
public import Mathri.Compoundn.F64.FsRed
import Mathri.Pow.F64.CR.FastPoly
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
public import Mathri.F64.ProdM
import Mathri.F64.FastSum
import Mathri.F64.EFT
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Compoundn.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (wAdd)
open Mathri.Pow.F64 Mathri.Pow.F64.AnyMode
open Mathri.Pow.F64.Fs (ddInIR fQ fQ_near fQ_spec C1_spec w1 wC1h)
open Mathri.Pow.F64.Dd (ddIn ddTabOK ddIn_row one_row one_cell wM1)
open Mathri.Compoundn.F64 (cnG cnG_dom cnO wOne)

set_option exponentiation.threshold 2000

/-! ## The values -/

section
variable (m : Mode) (f : Bool) (T : List (BitVec 64)) (x : Binary64)

/-- `1 + x` in the mode. -/
noncomputable def xM : Binary64 := ExecFloat.Binary.add (d64 w1) x m
/-- What `X = 1 + x` lacks. -/
noncomputable def tM : Binary64 :=
  ExecFloat.Binary.sub (if x < d64 w1 then x else d64 w1)
    (ExecFloat.Binary.sub (xM m x) (if x < d64 w1 then d64 w1 else x) m) m
noncomputable def tqM : Binary64 := ExecFloat.Binary.div (tM m x) (xM m x) m
/-- `r`: `x` itself around `1`. -/
noncomputable def rC : Binary64 := if cnO (xM m x) then x else rM m f T (xM m x)
/-- The low part, with `t/(X·log 2)`. -/
noncomputable def llC : Binary64 :=
  if cnO (xM m x) then d64 0
  else Mathri.F64.maM m f (tqM m x) (d64 wC1h) (llM T (xM m x))

end

/-! ## The program -/

/-- `X = 1 + x`, `t/X`, the reduction of `X` and the kernel, on `[n, x]`, ending with `fin`, or with `out`
out of the kernel's range. -/
def cnRedIR (f : Bool) (T E : List (BitVec 64)) {τ : Ty}
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) τ)
    (out : (Δ : List Ty) → Exp (.f64 :: .f64 :: Δ) τ) : Exp [.u64, .f64] τ :=
  .note (.rem "X = 1 + x rounded; t = 1 + x - X from the exact X - 1 or X - x") <|
    .let_ "X" (.add64 (.f64 w1) (v# 1))
  (.let_ "a" (.ite (.lt64 (v# 2) (.f64 w1)) (v# 2) (.f64 w1))
  (.let_ "b" (.ite (.lt64 (v# 3) (.f64 w1)) (.f64 w1) (v# 3))
  (.let_ "tq" (.div64 (.sub64 (v# 1) (.sub64 (v# 2) (v# 0))) (v# 2))
  (.let_ "" (v# 3)
    (ddInIR (!f) T
      (.note (.rem "In the cells around 1, r = x itself and the low part is 0") <|
        .let_ "o" (.eq (.shr (v# 4) 45) (.word wOne))
      (.let_ "r1" (.ite (v# 0) (v# 13) (v# 3))
      (.let_ "l1" (.ite (v# 1) (.f64 0) (Mathri.F64.maIR f (v# 9) (.f64 wC1h) (v# 2)))
      (.let_ "y" (.cvt64 (v# 14))
        (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["y", "r", "s0", "ll"])
          (.tcons (v# 0) (.tcons (v# 2) (.tcons (v# 5) (.tcons (v# 1) .tnil))))
          (kIRt f E fin out)))))))))))

/-- NaN outside the guard of the fast path of `compoundn`; else `cnRedIR`. -/
def compoundnIR (f : Bool) (T E : List (BitVec 64))
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64) : Exp [.u64, .f64] .f64 :=
  .ite cnG (cnRedIR f T E fin fun _ => .ofBits64 (.word 0x7ff8000000000000#64))
    (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The guard. -/
def cnDom (x : Binary64) (n : BitVec 64) : Bool :=
  cnG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))

private theorem cnG_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) (n : BitVec 64) :
    cnG.evalM m pool (.cons n (.cons x .nil)) = cnDom x n := rfl

theorem cnRedIR_evalM (f : Bool) (T E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) {τ : Ty}
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) τ)
    (out : (Δ : List Ty) → Exp (.f64 :: .f64 :: Δ) τ)
    (F : Binary64 → Binary64 → Binary64 → τ.denote) (O : Binary64 → Binary64 → τ.denote)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (hO : ∀ (Δ : List Ty) (tl th : Binary64) (ρ : Env Δ),
      (out Δ).evalM m pool (.cons tl (.cons th ρ)) = O th tl)
    (x : Binary64) (n : BitVec 64) :
    (cnRedIR f T E fin out).evalM m pool (.cons n (.cons x .nil)) =
      if kRange (kTh m (cvt64M m n) (rC m f T x) (s0M m T (xM m x)))
          (kTl m f (cvt64M m n) (rC m f T x) (s0M m T (xM m x)) (llC m f T x)) then
        F (kH E m f (cvt64M m n) (rC m f T x) (s0M m T (xM m x)) (llC m f T x))
          (kL E m f (cvt64M m n) (rC m f T x) (s0M m T (xM m x)) (llC m f T x))
          (kTl m f (cvt64M m n) (rC m f T x) (s0M m T (xM m x)) (llC m f T x))
      else O (kTh m (cvt64M m n) (rC m f T x) (s0M m T (xM m x)))
        (kTl m f (cvt64M m n) (rC m f T x) (s0M m T (xM m x)) (llC m f T x)) := by
  cases f <;> simp only [cnRedIR, Exp.evalM, Env.get, ddInIR, Mathri.Pow.F64.Dd.rIR,
    Env.pushT, List.reverseAux, kIRt_evalM _ E m pool fin out F O hF hO, decide_eq_true_eq, maIR_evalM,
    Bool.not_true, Bool.not_false] <;> unfold rC llC cnO <;> simp only [decide_eq_true_eq] <;> rfl

theorem compoundnIR_evalM (f : Bool) (T E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32)
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64)
    (F : Binary64 → Binary64 → Binary64 → Binary64)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (x : Binary64) (n : BitVec 64) :
    (compoundnIR f T E fin).evalM m pool (.cons n (.cons x .nil)) =
      if cnDom x n = true then
        kRun E m f (cvt64M m n) (rC m f T x) (s0M m T (xM m x)) (llC m f T x) F else nanD := by
  simp only [compoundnIR, Exp.evalM, cnG_evalM]
  rw [cnRedIR_evalM f T E m pool fin _ F (fun _ _ => nanD) hF (fun _ _ _ _ => rfl)]
  rfl

/-- The faithful program. -/
def compoundnFixFn (f : Bool) (T E : List (BitVec 64)) (name : String) : Fn2ND :=
  ⟨name, compoundnIR f T E fun _ => fixDDIR⟩

/-- The rounded program. -/
def compoundnCrFn (f : Bool) (T E : List (BitVec 64)) (name : String) : Fn2ND :=
  ⟨name, compoundnIR f T E fun _ => zivVIR f⟩

theorem compoundnFixFn_runM (f : Bool) (T E : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64)
    (n : BitVec 64) :
    (compoundnFixFn f T E name).runM m x n = if cnDom x n = true then
      kRun E m f (cvt64M m n) (rC m f T x) (s0M m T (xM m x)) (llC m f T x) (fun h l _ => fixDD m h l)
      else nanD := by
  exact compoundnIR_evalM f T E m _ _ (fun h l _ => fixDD m h l) (fun _ _ _ _ _ => rfl) x n

theorem compoundnCrFn_runM (f : Bool) (T E : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64)
    (n : BitVec 64) :
    (compoundnCrFn f T E name).runM m x n = if cnDom x n = true then
      kRun E m f (cvt64M m n) (rC m f T x) (s0M m T (xM m x)) (llC m f T x) (zivV m f) else nanD := by
  exact compoundnIR_evalM f T E m _ _ (zivV m f) (fun _ h l tl ρ => zivVIR_evalM m f _ h l tl ρ) x n

/-! ## The reduction -/

private theorem rnd (md : Mode) (z : ℝ) :
    |Model.roundAt fmt z md - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200 := by
  refine (roundAtM_err md z).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [u]; norm_num
  · rw [η]; norm_num

private theorem one_val : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
  have := of_decodes (w := w1) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem zero_val : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 900) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

/-- `X = 1 + x` and `t/X` against `τ = (1 + x - X)/X`. -/
private theorem sum (md : Mode) {x : Binary64} (fx : Fin64 x) (x1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (x3 : |val x| ≤ 2 ^ 898) :
    Fin64 (xM md x) ∧ 1 / 2 ^ 53 ≤ val (xM md x) ∧ val (xM md x) ≤ 2 ^ 899 ∧ Fin64 (tqM md x) ∧
      |(1 + val x - val (xM md x)) / val (xM md x)| ≤ 1 / 2 ^ 51 ∧
      |val (tqM md x) - (1 + val x - val (xM md x)) / val (xM md x)| ≤ 1 / 2 ^ 101 := by
  have x4 := abs_le.1 x3
  have p1 : 0 < 1 + val x := by
    linarith only [x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
  have g53 : OnGrid ((1 : ℝ) / 2 ^ 53) := by
    have := onGrid_of_int 1 (-53) (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have g899 : OnGrid ((2 : ℝ) ^ 899) := by
    have := onGrid_of_int 1 899 (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul, zpow_ofNat] at this
  have s898 : (1 : ℝ) + 2 ^ 898 ≤ 2 ^ 899 := by
    rw [show (2 : ℝ) ^ 899 = 2 ^ 898 + 2 ^ 898 by rw [pow_succ]; ring]
    exact add_le_add (one_le_pow₀ (by norm_num)) le_rfl
  have hi : 1 + val x ≤ 2 ^ 899 := le_trans (add_le_add le_rfl x4.2) s898
  have lo : 1 / 2 ^ 53 ≤ 1 + val x := by linarith only [x1]
  obtain ⟨fX, vX⟩ := addM_spec md one_val.1 fx (by
    rw [one_val.2, abs_of_pos p1]; exact hi.trans (by norm_num))
  change Fin64 (xM md x) at fX
  change val (xM md x) = _ at vX
  rw [one_val.2] at vX
  obtain ⟨X1, X2⟩ := roundAtM_between md g53 g899 lo hi
  rw [← vX] at X1 X2
  have eX := rnd md (1 + val x)
  rw [← vX, abs_of_pos p1] at eX
  set X := val (xM md x) with hX
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) X1
  have gX : OnGrid X := onGrid_val fX
  have gx : OnGrid (val x) := onGrid_val fx
  have g1 : OnGrid (1 : ℝ) := by have := onGrid_val one_val.1; rwa [one_val.2] at this
  -- `t` is `1 + x - X` rounded
  have T : Fin64 (tM md x) ∧ val (tM md x) = Model.roundAt fmt (1 + val x - X) md := by
    have small : |1 + val x - X| ≤ 2 ^ 900 := by
      have t := abs_sub (1 + val x) X
      rw [abs_of_pos p1, abs_of_pos X0] at t
      refine t.trans (le_trans (add_le_add hi X2) (le_of_eq ?_))
      rw [show (2 : ℝ) ^ 900 = 2 ^ 899 + 2 ^ 899 by rw [pow_succ]; ring]
    unfold tM
    by_cases c : x < d64 w1
    · simp only [c, ite_true]
      have c' := (lt_iff fx one_val.1).1 c
      rw [one_val.2] at c'
      -- `X - 1` is exact
      have ex1 : OnGrid (X - 1) ∧ |X - 1| ≤ 2 ^ 900 := by
        have hX2 : X ≤ 2 := by
          have g2 : OnGrid (2 : ℝ) := by
            have := onGrid_of_int 2 0 (by norm_num) (by norm_num)
            simpa using this
          have := (roundAtM_between md g53 g2 lo (by linarith only [c'])).2
          rwa [← vX] at this
        have b : |X - 1| ≤ 2 ^ 900 := le_trans
          (by rw [abs_le]; constructor <;> linarith only [X0, hX2])
          (le_self_pow₀ (by norm_num) (by norm_num) : (2 : ℝ) ≤ 2 ^ 900)
        refine ⟨?_, b⟩
        rcases le_or_gt (1 / 2) X with h | h
        · rw [← sterbenz gX g1 (by linarith only [hX2]) (by linarith only [h])]
          exact onGrid_roundAt _
        · -- then `1 + x` is exact
          have xm : val x ≤ -(1 / 2) := by
            have g12 : OnGrid ((1 : ℝ) / 2) := by
              have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
              simpa using this
            by_contra hc
            have := (roundAtM_between md g12 g899 (by linarith only [not_le.1 hc]) hi).1
            rw [← vX] at this
            exact absurd h (not_lt.2 this)
          have e : X = 1 + val x := by
            have s := sterbenz g1 (onGrid_neg gx) (by linarith only [xm]) (by linarith only [x1])
            rw [sub_neg_eq_add] at s
            rw [vX]
            exact roundAtM_of_onGrid md (by rw [← s]; exact onGrid_roundAt _)
          rw [e, add_sub_cancel_left]; exact gx
      obtain ⟨fz, vz⟩ := subM_exact md fX one_val.1 (by
        rw [one_val.2, ← hX]; exact big ex1.2) (by rw [one_val.2, ← hX]; exact ex1.1)
      rw [one_val.2, ← hX] at vz
      have e : val x - val (ExecFloat.Binary.sub (xM md x) (d64 w1) md) = 1 + val x - X := by
        rw [vz]; ring
      obtain ⟨ft, vt⟩ := subM_spec md fx fz (by rw [e]; exact big small)
      rw [e] at vt
      exact ⟨ft, vt⟩
    · simp only [c, ite_false]
      have c' : 1 ≤ val x := by
        have := (lt_iff fx one_val.1).not.1 c
        rw [one_val.2] at this
        exact not_lt.1 this
      -- `X - x` is exact
      have g2x : OnGrid (2 * val x) := by
        obtain ⟨a, b, hab, ha, hb⟩ := gx
        exact ⟨a, b + 1, by rw [hab, zpow_add₀ (by norm_num)]; norm_num; ring, ha, by omega⟩
      have x2 : 2 * val x ≤ 2 ^ 899 := by
        rw [show (2 : ℝ) ^ 899 = 2 * 2 ^ 898 by rw [pow_succ]; ring]
        exact mul_le_mul_of_nonneg_left x4.2 (by norm_num)
      have bx : val x ≤ X := by
        have := (roundAtM_between md gx g899 (by linarith only []) hi).1
        rwa [← vX] at this
      have bx2 : X ≤ 2 * val x := by
        have := (roundAtM_between md g53 g2x lo (by linarith only [c'])).2
        rwa [← vX] at this
      have s := sterbenz gX gx (by linarith only [bx2]) (by linarith only [bx, c'])
      have bz : |X - val x| ≤ 2 ^ 900 := by
        rw [abs_of_nonneg (by linarith only [bx])]
        refine le_trans (by linarith only [bx2, bx, c'] : X - val x ≤ X) (X2.trans ?_)
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      obtain ⟨fz, vz⟩ := subM_exact md fX fx (by rw [← hX]; exact big bz)
        (by rw [← hX, ← s]; exact onGrid_roundAt _)
      rw [← hX] at vz
      have e : val (d64 w1) - val (ExecFloat.Binary.sub (xM md x) x md) = 1 + val x - X := by
        rw [vz, one_val.2]; ring
      obtain ⟨ft, vt⟩ := subM_spec md one_val.1 fz (by rw [e]; exact big small)
      rw [e] at vt
      exact ⟨ft, vt⟩
  obtain ⟨ft, vt⟩ := T
  set t' := 1 + val x - X with ht'
  set τ := t' / X with hτ
  have et := rnd md t'
  rw [← vt] at et
  have aτ : |t'| = |τ| * X := by
    rw [hτ, abs_div, abs_of_pos X0, div_mul_cancel₀ _ X0.ne']
  have bτ : |τ| ≤ 1 / 2 ^ 51 := by
    rw [hτ, abs_div, abs_of_pos X0, div_le_iff₀ X0]
    have e1 := abs_le_of_sub eX
    rw [abs_sub_comm] at eX
    have h53 : (1 : ℝ) / 2 ^ 200 ≤ X / 2 ^ 100 := by
      have := div_le_div_of_nonneg_right X1 (by positivity : (0 : ℝ) ≤ 2 ^ 100)
      refine le_trans ?_ this
      norm_num
    have e2 := (abs_le.1 eX).2
    have e3 := (abs_le.1 eX).1
    have : |t'| ≤ 1 / 4503599627370496 * (1 + val x) + 1 / 2 ^ 200 := by
      rw [ht']; exact eX
    norm_num at this e2 e3 h53 ⊢
    linarith only [this, e2, e3, h53, X0]
  have bt : |val (tM md x) / X - τ| ≤ 1 / 4503599627370496 * |τ| + 1 / 2 ^ 140 := by
    rw [hτ, div_sub_div_same, abs_div, abs_div, abs_of_pos X0, div_le_iff₀ X0]
    have e : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 140 * X := by
      have := mul_le_mul_of_nonneg_left X1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 140)
      refine le_trans ?_ this
      norm_num
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ X0.ne']
    exact et.trans (add_le_add le_rfl e)
  have btq : |val (tM md x) / X| ≤ 1 / 2 ^ 50 := by
    have := abs_le_of_sub bt
    refine this.trans ?_
    norm_num at bτ ⊢
    linarith only [bτ]
  obtain ⟨fq, vq⟩ := divM_spec md ft fX X0.ne' (by
    rw [← hX]; exact big (btq.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))))
  change Fin64 (tqM md x) at fq
  change val (tqM md x) = _ at vq
  rw [← hX] at vq
  have eq := rnd md (val (tM md x) / X)
  rw [← vq] at eq
  refine ⟨fX, X1, X2, fq, bτ, ?_⟩
  have t1 := abs_sub_le (val (tqM md x)) (val (tM md x) / X) τ
  refine t1.trans ((add_le_add eq bt).trans ?_)
  norm_num at btq bτ ⊢
  linarith only [btq, bτ]

/-- `log2(1 + τ)` for a tiny `τ`. -/
private theorem log_tiny {τ : ℝ} (h : |τ| ≤ 1 / 2 ^ 51) :
    |Real.logb 2 (1 + τ) - τ / Real.log 2| ≤ 1 / 2 ^ 100 := by
  have hr : |τ| ≤ 3 / 1024 := h.trans (by norm_num)
  have hP := fQ_spec hr
  have hN := abs_le_of_sub (fQ_near hr)
  have sq : τ ^ 2 ≤ (1 / 2 ^ 51) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have q : |τ ^ 2 * fQ τ| ≤ (1 / 2 ^ 51) ^ 2 * 1 :=
    pm (by rw [abs_of_nonneg (sq_nonneg τ)]; exact sq) (hN.trans (by
      rw [abs_of_neg (by norm_num)]; norm_num))
  have t := abs_sub (τ ^ 2 * fQ τ) (τ / Real.log 2 + τ ^ 2 * fQ τ - Real.logb 2 (1 + τ))
  rw [show τ ^ 2 * fQ τ - (τ / Real.log 2 + τ ^ 2 * fQ τ - Real.logb 2 (1 + τ)) =
    Real.logb 2 (1 + τ) - τ / Real.log 2 by ring] at t
  linarith only [t, q, hP, sq]

/-- The cells around `1`, from `X`. -/
private theorem cells {X : Binary64} (fX : Fin64 X) (hX : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X) :
    (cnO X = true ∧ val (ddIn T0 X).2.1 = 0 ∧ |val X - 1| ≤ 27 / 10000) ∨
      (cnO X = false ∧ val (ddIn T0 X).2.1 ≠ 0) := by
  have hT : ddTabOK T0 = true := Mathri.Pow.F64.CR.DdData.ok
  obtain ⟨q, j, -, hj, -, u45, -, H, z, -, z0, z1, hz, -, -, -, -, -, vs, -⟩ := ddIn_row hT fX hX
  obtain ⟨o1, o2⟩ := one_row hj H
  have hu : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 45 = wOne ↔
      q = 1024 ∧ (j = 152 ∨ j = 153) := by
    rw [← BitVec.toNat_inj, u45, show wOne.toNat = 131148 from rfl]; omega
  by_cases ho : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 45 = wOne
  · obtain ⟨hq, hj1⟩ := hu.1 ho
    obtain ⟨-, vLh, -⟩ := o1 hj1
    refine .inl ⟨decide_eq_true ho, by rw [vs, vLh, hq]; norm_num, ?_⟩
    have c := one_cell hj1 z0 z1
    have hzX : z = val X := by rw [← hz, hq]; norm_num
    rwa [hzX] at c
  · refine .inr ⟨decide_eq_false ho, fun s0 => ?_⟩
    rw [vs] at s0
    have hl : |val (Mathri.Exp2.tabW T0 (4 * j + 1))| < 1 := by
      rcases H.row with ⟨-, g, -⟩ | ⟨-, -, g, -⟩
      · rw [g, abs_zero]; norm_num
      · linarith only [g]
    have hk : |((((q : ℤ) - 1024 : ℤ)) : ℝ)| < 1 := by
      rw [show (((q : ℤ) - 1024 : ℤ) : ℝ) = -val (Mathri.Exp2.tabW T0 (4 * j + 1)) by
        linarith only [s0], abs_neg]
      exact hl
    rw [← Int.cast_abs] at hk
    have hk : |(q : ℤ) - 1024| < 1 := by exact_mod_cast hk
    have hk := Int.abs_lt_one_iff.1 hk
    rw [hk, Int.cast_zero, zero_add] at s0
    exact ho (hu.2 ⟨by omega, o2 s0⟩)

/-- **The reduction**: `(r, s0, ll)` stands for `log2(1 + x)`. -/
theorem compoundn_red (md : Mode) (f : Bool) {x : Binary64} {n : BitVec 64} (h : cnDom x n = true) :
    Fin64 x ∧ -1 < val x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧ Fin64 (cvt64M md n) ∧
      val (cvt64M md n) = n.toInt ∧ 1 / 2 ^ 70 ≤ |val (cvt64M md n)| ∧
      |val (cvt64M md n)| ≤ 2 ^ 64 ∧
      InLm (Real.logb 2 (1 + val x)) (rC md f T0 x) (s0M md T0 (xM md x)) (llC md f T0 x) := by
  have hg : cnG.evalP Mathri.Pow.F64.Fs.P0 (.cons n (.cons x .nil)) = true := h
  have hT : ddTabOK T0 = true := Mathri.Pow.F64.CR.DdData.ok
  obtain ⟨fx, x1, x2, x3, hn0, hn⟩ := cnG_dom hg
  have x0 : val x ≠ 0 := fun h => by rw [h, abs_zero] at x2; norm_num at x2
  have xm : -1 < val x := by
    linarith only [x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
  have hn1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs fun h => hn0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hn2 : |(n.toInt : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hn
  have g : OnGrid (n.toInt : ℝ) := by
    rcases lt_or_eq_of_le hn with h | h
    · exact onGrid_int _ h
    · rcases (abs_eq (by positivity)).1 h with h | h
      · exact ⟨1, 53, by rw [h]; norm_num, by norm_num, by norm_num⟩
      · exact ⟨-1, 53, by rw [h]; norm_num, by norm_num, by norm_num⟩
  obtain ⟨fy, vy⟩ := cvt64M_spec md n
  rw [roundAtM_of_onGrid md g] at vy
  refine ⟨fx, xm, x0, hn0, fy, vy, by rw [vy]; exact le_trans (by norm_num) hn1,
    by rw [vy]; exact hn2.trans (by norm_num), ?_⟩
  obtain ⟨fX, X1, X2, fq, bτ, eτ⟩ := sum md fx x1 x3
  have X0 : 0 < val (xM md x) := lt_of_lt_of_le (by positivity) X1
  have hXn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (xM md x) :=
    le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -53))
      (by norm_num)) X1
  obtain ⟨fr, vr, fs, vs, vl⟩ := Mathri.Pow.F64.AnyMode.red_m md f hT fX hXn
  have I := Mathri.Pow.F64.Dd.ddIn_specR false hT fX hXn
  have er : val (rM md f T0 (xM md x)) = val (Mathri.Pow.F64.Dd.rOf false T0 (xM md x)) :=
    vr.trans (Mathri.Pow.F64.Dd.rOf_val false hT fX hXn).2.symm
  set X := val (xM md x) with hXd
  set τ := (1 + val x - X) / X with hτ
  have τ1 : |τ| < 1 := lt_of_le_of_lt bτ (by norm_num)
  have split : Real.logb 2 (1 + val x) = Real.logb 2 X + Real.logb 2 (1 + τ) := by
    have p : 0 < 1 + τ := by
      have := (abs_lt.1 τ1).1
      linarith only [this]
    have e : 1 + val x = X * (1 + τ) := by
      have c : τ * X = 1 + val x - X := by rw [hτ]; exact div_mul_cancel₀ _ X0.ne'
      linear_combination (-1 : ℝ) * c
    rw [e, Real.logb_mul X0.ne' p.ne']
  rcases cells fX hXn with ⟨ho, hs0, hX1⟩ | ⟨ho, hs0⟩
  · -- around `1`
    have er' : rC md f T0 x = x := by unfold rC; rw [ho]; rfl
    have el' : llC md f T0 x = d64 0 := by unfold llC; rw [ho]; rfl
    rw [er', el']
    have xb : |val x| ≤ 28 / 10000 := by
      have e : val x = (X - 1) + τ * X := by
        rw [hτ, div_mul_cancel₀ _ X0.ne']; ring
      have b := abs_add_le (X - 1) (τ * X)
      rw [← e] at b
      have hX2 : X ≤ 2 := by linarith only [(abs_le.1 hX1).2]
      have := pm bτ (show |X| ≤ 2 by rw [abs_of_pos X0]; exact hX2)
      refine b.trans ((add_le_add hX1 this).trans (by norm_num))
    refine ⟨fx, fs, zero_val.1, xb.trans (by norm_num), ?_, .inr (le_trans (by norm_num) x2),
      .inl ⟨by rw [vs]; exact hs0, x0, ?_, ?_⟩⟩
    · obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fx) (-50) (by
        rw [show (2 : ℝ) ^ (-50 : ℤ) = 1 / 2 ^ 50 by norm_num]; exact x2)
      refine ⟨m * 2 ^ 18, ?_⟩
      rw [hm, show (-50 : ℤ) - 52 = -102 by norm_num,
        show (2 : ℝ) ^ (-102 : ℤ) = 1 / 2 ^ 102 by norm_num]
      push_cast; field_simp; norm_num
    · rw [zero_val.2, abs_zero]; positivity
    · rw [zero_val.2, zero_add, sub_self, abs_zero]; positivity
  · -- elsewhere
    have er' : rC md f T0 x = rM md f T0 (xM md x) := by unfold rC; rw [ho]; rfl
    have el' : llC md f T0 x = Mathri.F64.maM md f (tqM md x) (d64 wC1h)
        (llM T0 (xM md x)) := by unfold llC; rw [ho]; rfl
    rw [er', el']
    obtain ⟨-, -, ft, hr, ⟨g, hgr⟩, cs⟩ := I
    rw [← er] at hr hgr cs
    rw [← vs] at cs
    rw [← vl] at cs ft
    obtain ⟨gs, b1, b2, b3, b4, -⟩ := cs.resolve_left fun h => hs0 (vs ▸ h.1)
    have c1 : Fin64 (d64 wC1h) ∧ val (d64 wC1h) = 3248660424278399 / 2251799813685248 := by
      have := of_decodes (w := wC1h) (q := 3248660424278399 / 2251799813685248)
        (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; norm_num⟩
    set C1 : ℝ := 3248660424278399 / 2251799813685248 with hC1
    set tq := val (tqM md x) with htq
    set l0 := val (llM T0 (xM md x)) with hl0
    have bC : |C1| ≤ 3 / 2 := by rw [hC1, abs_of_pos (by norm_num)]; norm_num
    have btq : |tq| ≤ 1 / 2 ^ 50 := by
      have := abs_le_of_sub eτ
      refine this.trans ?_
      norm_num at bτ ⊢
      linarith only [bτ]
    have ptq := pm btq bC
    have a1 := abs_add_le (tq * C1) l0
    have small : |tq * C1 + l0| ≤ 1 / 2 ^ 42 := by
      refine a1.trans ((add_le_add ptq b3).trans ?_)
      norm_num
    obtain ⟨fl, ell0, -⟩ := maM_err md f (a := tqM md x) (b := d64 wC1h) (c := llM T0 (xM md x))
      fq c1.1 ft (A := 1 / 2 ^ 50) (B := 3 / 2) (C := 1 / 2 ^ 43) (by rw [← htq]; exact btq)
      (by rw [c1.2]; exact bC) (by rw [← hl0]; exact b3) (by norm_num)
    rw [c1.2, ← htq, ← hl0] at ell0
    set ll := val (Mathri.F64.maM md f (tqM md x) (d64 wC1h) (llM T0 (xM md x))) with hll
    have ell : |ll - (tq * C1 + l0)| ≤ 1 / 4503599627370496 * |tq * C1 + l0| + 1 / 2 ^ 100 := by
      have e5 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have k := mul_le_mul_of_nonneg_left ptq (show (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 by positivity)
      have c : (1001 : ℝ) / 1000 / 2 ^ 52 * (1 / 2 ^ 50 * (3 / 2)) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 100 := by
        norm_num
      have a : (1 : ℝ) / 2 ^ 52 = 1 / 4503599627370496 := by norm_num
      rw [a] at ell0
      linarith only [ell0, k, c, e5]
    have bll : |ll| ≤ 1 / 2 ^ 41 := by
      have := abs_le_of_sub ell
      refine this.trans ?_
      norm_num at small ⊢
      linarith only [small]
    refine ⟨fr, fs, fl, hr,
      ⟨g * 2 ^ 59, by rw [hgr]; push_cast; field_simp; norm_num⟩, ?_,
      .inr ⟨gs, b1, b2, bll, ?_⟩⟩
    · rcases eq_or_ne g 0 with h | h
      · left; rw [hgr, h]; simp
      · right
        have h1 : (1 : ℝ) ≤ |(g : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
        rw [hgr, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 61)]
        exact div_le_div_of_nonneg_right h1 (by positivity)
    rw [← hll, split]
    set S := val (s0M md T0 (xM md x))
    set ℓ := Real.logb 2 (1 + val (rM md f T0 (xM md x)))
    -- the low part against `log2(1 + τ)`
    have q : |tq * C1 - Real.logb 2 (1 + τ)| ≤ 1 / 2 ^ 99 := by
      have h1 := log_tiny bτ
      have h2 : |C1 - 1 / Real.log 2| ≤ 1 / 2 ^ 54 := by
        have h5 := abs_sub (C1 + 1651415998432073 / 81129638414606681695789005144064 -
          1 / Real.log 2) (1651415998432073 / 81129638414606681695789005144064)
        rw [show C1 + 1651415998432073 / 81129638414606681695789005144064 - 1 / Real.log 2 -
            1651415998432073 / 81129638414606681695789005144064 = C1 - 1 / Real.log 2 by ring,
          abs_of_pos (by norm_num : (0 : ℝ) <
            1651415998432073 / 81129638414606681695789005144064)] at h5
        exact h5.trans ((add_le_add C1_spec le_rfl).trans (by norm_num))
      have h3 := pm btq h2
      have h4 := pm eτ bC
      have t1 := abs_add_le (tq * (C1 - 1 / Real.log 2)) ((tq - τ) / Real.log 2)
      have t2 := abs_sub (tq * (C1 - 1 / Real.log 2) + (tq - τ) / Real.log 2)
        (Real.logb 2 (1 + τ) - τ / Real.log 2)
      have h6 : |(tq - τ) / Real.log 2| ≤ |tq - τ| * (3 / 2) := by
        rw [div_eq_mul_one_div, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have l0' := Mathri.Real.log2_gt
        rw [abs_of_pos (one_div_pos.2 (by linarith only [l0'])),
          div_le_iff₀ (by linarith only [l0'])]
        linarith only [l0']
      have h4' : |tq - τ| * (3 / 2) ≤ 1 / 2 ^ 101 * (3 / 2) :=
        mul_le_mul_of_nonneg_right eτ (by norm_num)
      rw [show tq * (C1 - 1 / Real.log 2) + (tq - τ) / Real.log 2 -
        (Real.logb 2 (1 + τ) - τ / Real.log 2) = tq * C1 - Real.logb 2 (1 + τ) by ring] at t2
      refine t2.trans ((add_le_add (t1.trans (add_le_add h3 (h6.trans h4'))) h1).trans ?_)
      norm_num
    have t1 := abs_add_le (S + l0 + ℓ - Real.logb 2 X)
      ((ll - (tq * C1 + l0)) + (tq * C1 - Real.logb 2 (1 + τ)))
    have t2 := abs_add_le (ll - (tq * C1 + l0)) (tq * C1 - Real.logb 2 (1 + τ))
    rw [show S + l0 + ℓ - Real.logb 2 X +
        ((ll - (tq * C1 + l0)) + (tq * C1 - Real.logb 2 (1 + τ))) =
      S + ll + ℓ - (Real.logb 2 X + Real.logb 2 (1 + τ)) by ring] at t1
    have sq0 := sq_nonneg (val (rM md f T0 (xM md x)))
    norm_num at t1 t2 b4 ell small q ⊢
    linarith only [t1, t2, b4, ell, small, q, sq0]

end Mathri.Compoundn.F64.AnyMode
