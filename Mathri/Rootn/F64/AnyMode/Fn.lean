/-
The binary64 `rootn` of any rounding mode, for a positive normal `x ≠ 1` and `0 < |n| ≤ 2^53`: the
kernel of the powers (`Mathri.Pow.F64.AnyMode.kIR`) with `y = 1/n` in the mode. `ρ = 1 - n·y` of an
FMA (or exactly, by Dekker's product, without) makes `1/n = y·(1 + ρ)` but for `ρ²/n`, so
`ρ·(sh + C2·r²)` goes into the low part of the
logarithm, and the kernel computes `y·log2 x·(1 + ρ)` (`rootn_red`).
-/
module

public import Mathri.Pow.F64.AnyMode.Spec
import Mathri.Pow.F64.CR.FastPoly
public import Mathri.Rootn.F64.FsRed
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.FastSum
public import Mathri.F64.ProdM
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Rootn.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64 Mathri.Pow.F64.AnyMode
open Mathri.Pow.F64.Fs (ddInIR fQ fQ_near fQ_spec C1_spec)
open Mathri.Pow.F64.Dd (ddIn ddTabOK)

set_option exponentiation.threshold 2000

/-! ## The values -/

def one : ℕ := 0x3ff0000000000000

section
variable (m : Mode) (f : Bool) (T : List (BitVec 64)) (x : Binary64) (n : BitVec 64)

/-- `1/n` in the mode. -/
noncomputable def yM : Binary64 := ExecFloat.Binary.div (d64 one) (cvt64M m n) m
/-- `ρ = 1 - n·y`: by FMA, or `1 - n·y` rounded less the error of that product. -/
noncomputable def rhoM : Binary64 :=
  if f then ExecFloat.Binary.fma (-(cvt64M m n)) (yM m n) (d64 one) m
  else ExecFloat.Binary.sub
    (ExecFloat.Binary.sub (d64 one) (ExecFloat.Binary.mul (cvt64M m n) (yM m n) m) m)
    (peM m false (cvt64M m n) (yM m n) (ExecFloat.Binary.mul (cvt64M m n) (yM m n) m)) m
/-- The low part of the logarithm, with `ρ·(sh + C2·r²)`. -/
noncomputable def llR : Binary64 :=
  Mathri.F64.maM m f (rhoM m f n) (kM m f (rM m f T x) (s0M m T x)) (llM T x)

end

/-! ## The program -/

/-- `rhoM`, of `nd` and `y`. -/
def rhoIR (f : Bool) {Γ : List Ty} (nd y : Exp Γ .f64) : Exp Γ .f64 :=
  match f with
  | true => .fma64 (.neg64 nd) y (.f64 one)
  | false => .sub64 (.sub64 (.f64 one) (.mul64 nd y)) (dkPCall nd y (.mul64 nd y))

/-- NaN outside the guard of the fast path of `pown`; else `y = 1/n`, the reduction of `x`, the
correction of its low part and the kernel. -/
def rootnIR (f : Bool) (T E : List (BitVec 64))
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64) : Exp [.u64, .f64] .f64 :=
  .ite Mathri.Pow.F64.Fs.pownG'
    (.let_ "x" (v# 1)
    (.let_ "nd" (.cvt64 (v# 1))
    (.let_ "y" (.div64 (.f64 one) (v# 0))
    (.note (.rem "rho = 1 - n*y, the error of y = 1/n, goes into the low part of log2 x") <|
      .let_ "rho" (rhoIR f (v# 1) (v# 0))
    (.let_ "" (v# 3)
      (ddInIR (!f) T
        (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["y", "r", "s0", "l0"])
          (.tcons (v# 8) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
          (.let_ "k" (Mathri.F64.maIR f (.mul64 (v# 2) (v# 2)) (.f64 Mathri.Pow.F64.Fs.wC2)
              (.add64 (v# 1) (.mul64 (v# 2) (.f64 Mathri.Pow.F64.Fs.wC1h))))
          (.let_ "ll" (Mathri.F64.maIR f (v# 12) (v# 0) (v# 1))
          (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["y", "r", "s0", "ll"])
            (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 0) .tnil))))
            (kIR f E fin)))))))))))
    (.ofBits64 (.word 0x7ff8000000000000#64))

private theorem pownG'_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) (n : BitVec 64) :
    Mathri.Pow.F64.Fs.pownG'.evalM m pool (.cons n (.cons x .nil)) = pownDom x n := rfl

theorem rootnIR_evalM (f : Bool) (T E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32)
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64)
    (F : Binary64 → Binary64 → Binary64 → Binary64)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (x : Binary64) (n : BitVec 64) :
    (rootnIR f T E fin).evalM m pool (.cons n (.cons x .nil)) =
      if pownDom x n = true then
        kRun E m f (yM m n) (rM m f T x) (s0M m T x) (llR m f T x n) F else nanD := by
  cases f <;> simp only [rootnIR, rhoIR, Exp.evalM, pownG'_evalM, Env.get, ddInIR, Mathri.Pow.F64.Dd.rIR,
    Env.pushT, List.reverseAux, kIR_evalM _ E m pool fin F hF, dkPCall_evalM, maIR_evalM, Bool.not_true,
    Bool.not_false] <;> rfl

/-- The faithful program. -/
def rootnFixFn (f : Bool) (T E : List (BitVec 64)) (name : String) : Fn2ND :=
  ⟨name, rootnIR f T E fun _ => fixDDIR⟩

/-- The rounded program. -/
def rootnCrFn (f : Bool) (T E : List (BitVec 64)) (name : String) : Fn2ND :=
  ⟨name, rootnIR f T E fun _ => zivVIR f⟩

theorem rootnFixFn_runM (f : Bool) (T E : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64)
    (n : BitVec 64) :
    (rootnFixFn f T E name).runM m x n = if pownDom x n = true then
      kRun E m f (yM m n) (rM m f T x) (s0M m T x) (llR m f T x n) (fun h l _ => fixDD m h l)
      else nanD := by
  exact rootnIR_evalM f T E m _ _ (fun h l _ => fixDD m h l) (fun _ _ _ _ _ => rfl) x n

theorem rootnCrFn_runM (f : Bool) (T E : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64)
    (n : BitVec 64) :
    (rootnCrFn f T E name).runM m x n = if pownDom x n = true then
      kRun E m f (yM m n) (rM m f T x) (s0M m T x) (llR m f T x n) (zivV m f) else nanD := by
  exact rootnIR_evalM f T E m _ _ (zivV m f) (fun _ h l tl ρ => zivVIR_evalM m f _ h l tl ρ) x n

/-! ## The reduction -/

/-- A rounding in any mode, for the error analysis. -/
private theorem rnd (md : Mode) (z : ℝ) :
    |Model.roundAt fmt z md - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200 := by
  refine (roundAtM_err md z).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [u]; norm_num
  · rw [η]; norm_num

private theorem one_val : Fin64 (d64 one) ∧ val (d64 one) = 1 := by
  have := of_decodes (w := one) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 100) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

/-- `y = 1/n` and `ρ`. -/
private theorem recip (md : Mode) (f : Bool) {n : BitVec 64} (fn : Fin64 (cvt64M md n))
    (n1 : 1 ≤ |val (cvt64M md n)|) (n2 : |val (cvt64M md n)| ≤ 2 ^ 53) :
    Fin64 (yM md n) ∧ Fin64 (rhoM md f n) ∧ 1 / 2 ^ 70 ≤ |val (yM md n)| ∧
      |val (yM md n)| ≤ 2 ^ 64 ∧ |val (rhoM md f n)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 90 ∧
      |1 / val (cvt64M md n) - val (yM md n) * (1 + val (rhoM md f n))| ≤ 1 / 2 ^ 101 := by
  set N := val (cvt64M md n) with hN
  have n0 : N ≠ 0 := fun h => by rw [h, abs_zero] at n1; norm_num at n1
  have hp : 0 < |N| := by linarith only [n1]
  have i1 : |1 / N| ≤ 1 := by rw [abs_div, abs_one]; exact (div_le_one hp).2 n1
  have i2 : 1 / 2 ^ 53 ≤ |1 / N| := by
    rw [abs_div, abs_one]; exact div_le_div_of_nonneg_left (by norm_num) hp n2
  obtain ⟨fy, vy⟩ := divM_spec md one_val.1 fn n0 (by
    rw [one_val.2, ← hN]; exact big (i1.trans (by norm_num)))
  change Fin64 (yM md n) at fy
  change val (yM md n) = _ at vy
  rw [one_val.2, ← hN] at vy
  have ey := rnd md (1 / N)
  rw [← vy] at ey
  set y := val (yM md n) with hy
  have ey' : |y - 1 / N| ≤ 1 / 2 ^ 52 * |1 / N| + 1 / 2 ^ 200 :=
    ey.trans (le_of_eq (by norm_num))
  have y1 := abs_le_of_sub ey'
  have y2 := abs_sub_abs_le_abs_sub (1 / N) y
  rw [abs_sub_comm] at y2
  have r1 : |1 - N * y| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 100 := by
    have m := mul_le_mul_of_nonneg_left ey' hp.le
    rw [← abs_mul, mul_add, mul_left_comm, ← abs_mul, mul_one_div_cancel n0, abs_one] at m
    rw [show 1 - N * y = -(N * (y - 1 / N)) by field_simp; ring, abs_neg]
    have := mul_le_mul_of_nonneg_right n2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
    norm_num at m this ⊢
    linarith only [m, this]
  have nv : val (-(cvt64M md n)) = -N := val_neg fn
  have yb : |y| ≤ 2 := by linarith only [y1, i1]
  have sm : |(-N) * y + 1| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 100 := by
    rw [show (-N) * y + 1 = 1 - N * y by ring]; exact r1
  obtain ⟨fr, vr⟩ : Fin64 (rhoM md f n) ∧ val (rhoM md f n) = Model.roundAt fmt (1 - N * y) md := by
    cases f with
    | true =>
      obtain ⟨fr, vr⟩ := fmaM_val (a := -(cvt64M md n)) (b := yM md n) (c := d64 one) md (neg_fin fn)
        fy one_val.1 (by rw [nv, one_val.2, ← hy]; exact big (sm.trans (by norm_num)))
      refine ⟨fr, ?_⟩
      change val (ExecFloat.Binary.fma (-(cvt64M md n)) (yM md n) (d64 one) md) = _
      rw [vr, nv, one_val.2, ← hy, show (-N) * y + 1 = 1 - N * y by ring]
    | false =>
      have p484 : ∀ {a : ℝ}, 1 / 2 ^ 70 ≤ a → (2 : ℝ) ^ (-484 : ℤ) ≤ a := fun h => le_trans (by
        rw [zpow_neg, show (484 : ℤ) = ((484 : ℕ) : ℤ) from rfl, zpow_natCast, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h
      have p500 : ∀ {a : ℝ}, a ≤ 2 ^ 64 → a ≤ 2 ^ (500 : ℤ) := fun h => h.trans (by
        rw [show (500 : ℤ) = ((500 : ℕ) : ℤ) from rfl, zpow_natCast]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num))
      have yl : 1 / 2 ^ 70 ≤ |y| := by linarith only [y2, ey', i1, i2]
      obtain ⟨fp, fe, ve⟩ := peM_spec md false (a := cvt64M md n) (b := yM md n) fn fy
        (.inr (p484 (by rw [← hN]; exact le_trans (by norm_num) n1)))
        (p500 (by rw [← hN]; exact n2.trans (by norm_num)))
        (.inr (p484 (by rw [← hy]; exact yl))) (p500 (by rw [← hy]; exact le_trans yb (by norm_num)))
      obtain ⟨-, vp⟩ := mulM_spec md fn fy (by
        rw [← hN, ← hy, show N * y = 1 - (1 - N * y) by ring]
        refine big (le_trans (abs_sub _ _) ?_)
        rw [abs_one]; refine le_trans (add_le_add le_rfl r1) (by norm_num))
      rw [← hN, ← hy] at vp ve
      have eqr : rhoM md false n = ExecFloat.Binary.sub
          (ExecFloat.Binary.sub (d64 one) (ExecFloat.Binary.mul (cvt64M md n) (yM md n) md) md)
          (peM md false (cvt64M md n) (yM md n) (ExecFloat.Binary.mul (cvt64M md n) (yM md n) md)) md := rfl
      rw [eqr]
      generalize peM md false (cvt64M md n) (yM md n) (ExecFloat.Binary.mul (cvt64M md n) (yM md n) md) = pe
        at fe ve ⊢
      generalize ExecFloat.Binary.mul (cvt64M md n) (yM md n) md = p at fp ve vp ⊢
      have ep := rnd md (N * y)
      rw [← vp] at ep
      have pr : 1 / 2 ≤ val p ∧ val p ≤ 2 := by
        have a := abs_le.1 r1
        have nyb : |N * y| ≤ 2 := by
          rw [abs_le]; constructor <;> norm_num at a ⊢ <;> linarith only [a.1, a.2]
        have b := abs_le.1 (ep.trans (add_le_add (mul_le_mul_of_nonneg_left nyb (by norm_num)) le_rfl))
        norm_num at a b ⊢
        constructor <;> linarith only [a.1, a.2, b.1, b.2]
      have st := sterbenz (onGrid_val one_val.1) (onGrid_val fp) (by rw [one_val.2]; linarith only [pr.1])
        (by rw [one_val.2]; linarith only [pr.2])
      rw [one_val.2] at st
      have b1 : |(1 : ℝ) - val p| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith only [pr.1, pr.2]
      have one100 : (1 : ℝ) ≤ 2 ^ 100 := one_le_pow₀ (by norm_num)
      obtain ⟨fs, vs⟩ := subM_exact md one_val.1 fp (by rw [one_val.2]; exact big (b1.trans one100))
        (by rw [one_val.2, ← st]; exact onGrid_roundAt _)
      rw [one_val.2] at vs
      have e : val (ExecFloat.Binary.sub (d64 one) p md) - val pe = 1 - N * y := by rw [vs, ve]; ring
      obtain ⟨fr, vr⟩ := subM_spec md fs fe (by rw [e]; exact big (r1.trans (le_trans (by norm_num) one100)))
      rw [e] at vr
      exact ⟨fr, vr⟩
  have er := rnd md (1 - N * y)
  rw [← vr] at er
  set ρ := val (rhoM md f n) with hρ
  have er' : |ρ - (1 - N * y)| ≤ 1 / 2 ^ 103 := by
    refine er.trans ?_
    have := r1
    norm_num at this ⊢
    linarith only [this]
  have bρ := abs_le_of_sub er'
  refine ⟨fy, fr, by linarith only [y2, ey', i1, i2], yb.trans (by norm_num),
    by linarith only [bρ, r1], ?_⟩
  have q1 : |(1 - N * y) * (1 / N - y)| ≤
      (1 / 2 ^ 52 + 1 / 2 ^ 100) * (1 / 2 ^ 52 + 1 / 2 ^ 100) :=
    pm r1 (by rw [abs_sub_comm]; linarith only [ey', i1])
  have q2 : |y * (ρ - (1 - N * y))| ≤ 2 * (1 / 2 ^ 103) := pm yb er'
  have t := abs_sub ((1 - N * y) * (1 / N - y)) (y * (ρ - (1 - N * y)))
  rw [show (1 - N * y) * (1 / N - y) - y * (ρ - (1 - N * y)) = 1 / N - y * (1 + ρ) by
    field_simp; ring] at t
  exact t.trans ((add_le_add q1 q2).trans (by norm_num))

/-- `sh + C2·r²` against `s0 + log2(1 + r)`, in any mode. -/
private theorem k_near (md : Mode) (f : Bool) {r s0 : Binary64} (fr : Fin64 r) (fs : Fin64 s0)
    (hr : |val r| ≤ 3 / 1024) (hs : |val s0| ≤ 1100) :
    Fin64 (kM md f r s0) ∧ |val (kM md f r s0) - (val s0 + Real.logb 2 (1 + val r))| ≤
      val r ^ 2 / 500 + 1 / 2 ^ 49 * |val r| + 1 / 2 ^ 51 * (11 / 10) * |val s0| + 1 / 2 ^ 190 := by
  have c1 : Fin64 (d64 Mathri.Pow.F64.Fs.wC1h) ∧
      val (d64 Mathri.Pow.F64.Fs.wC1h) = 3248660424278399 / 2251799813685248 := by
    have := of_decodes (w := Mathri.Pow.F64.Fs.wC1h)
      (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have c2 : Fin64 (d64 Mathri.Pow.F64.Fs.wC2) ∧
      val (d64 Mathri.Pow.F64.Fs.wC2) = -3248660424278399 / 4503599627370496 := by
    have := of_decodes (w := Mathri.Pow.F64.Fs.wC2)
      (q := -3248660424278399 / 4503599627370496) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have r0 := abs_nonneg (val r)
  have s00 := abs_nonneg (val s0)
  have sq0 := sq_nonneg (val r)
  have sq1 : val r ^ 2 ≤ 3 / 1024 * |val r| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hr r0
  have hP := fQ_spec hr
  have hQ := fQ_near hr
  have hC := pm (le_refl |val r|) C1_spec
  set C1 : ℝ := 3248660424278399 / 2251799813685248 with hC1
  set C2 : ℝ := -3248660424278399 / 4503599627370496 with hC2
  have b1 : |C1| ≤ 3 / 2 := by rw [hC1, abs_of_pos (by norm_num)]; norm_num
  have b2 : |C2| ≤ 3 / 4 := by rw [hC2, abs_of_neg (by norm_num)]; norm_num
  have p1 : |val r * C1| ≤ 3 / 2 * |val r| := by rw [mul_comm (3 / 2)]; exact pm le_rfl b1
  -- `r·C1`
  obtain ⟨f1, v1⟩ := mulM_spec md fr c1.1 (by
    rw [c1.2]; exact big (p1.trans (by linarith only [hr])))
  rw [c1.2] at v1
  have e1 := rnd md (val r * C1)
  rw [← v1] at e1
  have m1 := abs_le_of_sub e1
  -- `sh`
  have a1 := abs_add_le (val s0) (val (ExecFloat.Binary.mul r (d64 Mathri.Pow.F64.Fs.wC1h) md))
  obtain ⟨f2, v2⟩ := addM_spec md fs f1 (big (a1.trans (by linarith only [hs, m1, p1, hr])))
  have e2 := rnd md (val s0 + val (ExecFloat.Binary.mul r (d64 Mathri.Pow.F64.Fs.wC1h) md))
  rw [← v2] at e2
  have m2 := abs_le_of_sub e2
  -- `r²`
  obtain ⟨f3, v3⟩ := mulM_spec md fr fr (by
    rw [← sq, abs_of_nonneg sq0]
    exact (sq1.trans (by linarith only [hr] : _ ≤ (1 : ℝ))).trans (by norm_num))
  rw [← sq] at v3
  have e3 := rnd md (val r ^ 2)
  rw [← v3, abs_of_nonneg sq0] at e3
  have m3 := abs_le_of_sub e3
  rw [abs_of_nonneg sq0] at m3
  change Fin64 (lSh md r s0) at f2
  change val (lSh md r s0) = _ at v2
  change |val (lSh md r s0) - _| ≤ _ at e2
  change |val (lSh md r s0)| ≤ _ at m2
  change Fin64 (lR2 md r) at f3
  change |val (lR2 md r) - _| ≤ _ at e3
  change |val (lR2 md r)| ≤ _ at m3
  set sh := val (lSh md r s0) with hsh
  set r2 := val (lR2 md r) with hr2
  set t := val (ExecFloat.Binary.mul r (d64 Mathri.Pow.F64.Fs.wC1h) md)
  clear_value sh r2 t
  have p3 : |r2 * C2| ≤ |val r| / 256 + 1 / 2 ^ 190 := by
    have := pm m3 b2
    linarith only [this, sq1, r0]
  have bsh : |sh| ≤ 16 / 10 * |val r| + 101 / 100 * |val s0| + 1 / 2 ^ 190 := by
    linarith only [m2, a1, m1, p1, r0, s00]
  have a4 := abs_add_le (r2 * C2) sh
  have b3 : |r2| ≤ 1 / 1000 := by
    have : val r ^ 2 ≤ 9 / 1000000 := by
      have := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 3 / 1024 by norm_num)
      linarith only [this, sq1]
    linarith only [m3, this]
  have bsh' : |sh| ≤ 1200 := by
    refine bsh.trans ?_
    norm_num at hr hs ⊢; linarith only [hr, hs]
  obtain ⟨f4, e4, -⟩ := maM_err md f (a := lR2 md r) (b := d64 Mathri.Pow.F64.Fs.wC2) (c := lSh md r s0)
    f3 c2.1 f2 (A := 1 / 1000) (B := 3 / 4) (C := 1200) (by rw [← hr2]; exact b3) (by rw [c2.2]; exact b2)
    (by rw [← hsh]; exact bsh') (by norm_num)
  change Fin64 (kM md f r s0) at f4
  change |val (kM md f r s0) - (val (lR2 md r) * val (d64 Mathri.Pow.F64.Fs.wC2) + val (lSh md r s0))| ≤
    1 / 2 ^ 52 * |val (lR2 md r) * val (d64 Mathri.Pow.F64.Fs.wC2) + val (lSh md r s0)| +
    1001 / 1000 / 2 ^ 52 * |val (lR2 md r) * val (d64 Mathri.Pow.F64.Fs.wC2)| + 1 / 2 ^ 1000 at e4
  rw [c2.2, ← hr2, ← hsh] at e4
  have e5 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨f4, ?_⟩
  set k := val (kM md f r s0)
  set ℓ := Real.logb 2 (1 + val r) with hℓ
  -- the exact polynomial
  have P : |val r * C1 + val r ^ 2 * C2 - ℓ| ≤ val r ^ 2 / 600 + |val r| / 2 ^ 54 := by
    have h1 := pm (le_of_eq (abs_of_nonneg sq0) : |val r ^ 2| ≤ val r ^ 2)
      (by rw [abs_sub_comm]; exact hQ : |C2 - fQ (val r)| ≤ 142 / 100000)
    have h2 := abs_add_le (val r ^ 2 * (C2 - fQ (val r)))
      ((val r / Real.log 2 + val r ^ 2 * fQ (val r) - ℓ) +
        val r * (C1 - 1 / Real.log 2))
    have h3 := abs_add_le (val r / Real.log 2 + val r ^ 2 * fQ (val r) - ℓ)
      (val r * (C1 - 1 / Real.log 2))
    have h4 : |val r * (C1 - 1 / Real.log 2)| ≤ |val r| / 2 ^ 54 := by
      have h5 := abs_sub (C1 + 1651415998432073 / 81129638414606681695789005144064 -
        1 / Real.log 2) (1651415998432073 / 81129638414606681695789005144064)
      rw [show C1 + 1651415998432073 / 81129638414606681695789005144064 - 1 / Real.log 2 -
          1651415998432073 / 81129638414606681695789005144064 = C1 - 1 / Real.log 2 by ring,
        abs_of_pos (by norm_num : (0 : ℝ) <
          1651415998432073 / 81129638414606681695789005144064)] at h5
      have h6 : |C1 - 1 / Real.log 2| ≤ 1 / 2 ^ 54 :=
        h5.trans ((add_le_add C1_spec le_rfl).trans (by norm_num))
      exact (pm (le_refl |val r|) h6).trans (le_of_eq (by ring))
    rw [show val r ^ 2 * (C2 - fQ (val r)) + ((val r / Real.log 2 + val r ^ 2 * fQ (val r) - ℓ) +
        val r * (C1 - 1 / Real.log 2)) = val r * C1 + val r ^ 2 * C2 - ℓ by ring] at h2
    linarith only [h1, h2, h3, h4, hP, sq0]
  have q3 : |(r2 - val r ^ 2) * C2| ≤ val r ^ 2 / 2 ^ 51 + 1 / 2 ^ 195 := by
    have := pm e3 b2
    linarith only [this, sq0]
  have t1 := abs_add_le (k - (r2 * C2 + sh))
    ((r2 - val r ^ 2) * C2 + (sh - (val s0 + t)) + (t - val r * C1) +
      (val r * C1 + val r ^ 2 * C2 - ℓ))
  have t2 := abs_add_le ((r2 - val r ^ 2) * C2 + (sh - (val s0 + t)) + (t - val r * C1))
    (val r * C1 + val r ^ 2 * C2 - ℓ)
  have t3 := abs_add_le ((r2 - val r ^ 2) * C2 + (sh - (val s0 + t))) (t - val r * C1)
  have t4 := abs_add_le ((r2 - val r ^ 2) * C2) (sh - (val s0 + t))
  rw [show k - (r2 * C2 + sh) + ((r2 - val r ^ 2) * C2 + (sh - (val s0 + t)) + (t - val r * C1) +
    (val r * C1 + val r ^ 2 * C2 - ℓ)) = k - (val s0 + ℓ) by ring] at t1
  have c4 : |r2 * C2 + sh| ≤ 2 * |val r| + 11 / 10 * |val s0| + 1 / 2 ^ 188 := by
    norm_num at a4 p3 bsh ⊢; linarith only [a4, p3, bsh, r0, s00]
  have c5 : |val s0 + t| ≤ 16 / 10 * |val r| + |val s0| + 1 / 2 ^ 190 := by
    linarith only [a1, m1, p1, r0, s00]
  norm_num at t1 t2 t3 t4 e4 e5 p3 c4 c5 e2 e1 p1 q3 P sq1 ⊢
  linarith only [t1, t2, t3, t4, e4, e5, p3, c4, c5, e2, e1, p1, q3, P, sq0, sq1, r0, s00]

/-- **The reduction**: the kernel computes `y·L` with `L = log2 x·(1 + ρ)`. -/
theorem rootn_red (md : Mode) (f : Bool) {x : Binary64} {n : BitVec 64} (h : pownDom x n = true) :
    Fin64 x ∧ 0 < val x ∧ n.toInt ≠ 0 ∧ Fin64 (yM md n) ∧ 1 / 2 ^ 70 ≤ |val (yM md n)| ∧
      |val (yM md n)| ≤ 2 ^ 64 ∧
      ∃ L, InLm L (rM md f T0 x) (s0M md T0 x) (llR md f T0 x n) ∧
        |1 / (n.toInt : ℝ) * Real.logb 2 (val x) - val (yM md n) * L| ≤ 1 / 2 ^ 90 := by
  have hg : Mathri.Pow.F64.Fs.pownG'.evalP Mathri.Pow.F64.Fs.P0 (.cons n (.cons x .nil)) = true := h
  have hT : ddTabOK T0 = true := Mathri.Pow.F64.CR.DdData.ok
  obtain ⟨fx, hlo⟩ := Mathri.Pow.F64.Fs.pownG'_norm hg
  obtain ⟨-, x0, -⟩ := Mathri.Pow.F64.Fs.pownG'_dom hg
  obtain ⟨-, hX, H, n1, n2, vn⟩ := Mathri.Pow.F64.Fs.pownG'_red hT hg
  obtain ⟨fnm, vnm⟩ := cvt_exact md n2 vn
  have e : val (cvt64M md n) = val (Mathri.F64.cvt64F n) := vnm.trans vn.symm
  obtain ⟨fy, fρ, y1, y2, hρ, hinv⟩ := recip md f fnm (by rw [e]; exact n1) (by rw [e]; exact n2)
  rw [vnm] at hinv
  have nz : n.toInt ≠ 0 := fun h0 => by
    rw [vn, h0, Int.cast_zero, abs_zero] at n1; norm_num at n1
  refine ⟨fx, x0, nz, fy, y1, y2, Real.logb 2 (val x) * (1 + val (rhoM md f n)), ?_⟩
  obtain ⟨fr, vr, fs, vs, vl⟩ := Mathri.Pow.F64.AnyMode.red_m md f hT fx hlo
  obtain ⟨-, -, ft, hr, ⟨g, hgr⟩, cs⟩ := H false
  have r00 := (Mathri.Pow.F64.Fs.inL_of_in hX (H false)).r0
  have er : val (rM md f T0 x) = val (Mathri.Pow.F64.Dd.rOf false T0 x) :=
    vr.trans (Mathri.Pow.F64.Dd.rOf_val false hT fx hlo).2.symm
  rw [← er] at hr hgr r00 cs
  rw [← vs] at cs
  rw [← vl] at cs ft
  have hs : |val (s0M md T0 x)| ≤ 1100 := by
    rcases cs with ⟨z, -⟩ | ⟨-, -, h, -⟩
    · rw [z, abs_zero]; norm_num
    · exact h
  obtain ⟨fk, ek⟩ := k_near md f fr fs hr hs
  set R := val (rM md f T0 x) with hR
  set S := val (s0M md T0 x) with hS
  set l := val (llM T0 x) with hl
  set k := val (kM md f (rM md f T0 x) (s0M md T0 x)) with hk
  set ρ := val (rhoM md f n)
  set X := Real.logb 2 (val x) with hXd
  set ℓ := Real.logb 2 (1 + R) with hℓ
  have R0 := abs_nonneg R
  have S0 := abs_nonneg S
  have sq0 := sq_nonneg R
  have sq1 : R ^ 2 ≤ 3 / 1024 * |R| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hr R0
  have el := Mathri.Real.abs_logb2_one_add_le (hr.trans (by norm_num) : |R| ≤ 1 / 256)
  rw [← hℓ] at el
  have bk : |k| ≤ |S + ℓ| + (R ^ 2 / 500 + 1 / 2 ^ 49 * |R| + 1 / 2 ^ 51 * (11 / 10) * |S| +
      1 / 2 ^ 190) := by
    have := abs_le_of_sub ek
    linarith only [this]
  have aSl := abs_add_le S ℓ
  have hl0 : |l| ≤ 1 / 2 ^ 43 := by
    rcases cs with ⟨-, z, -⟩ | ⟨-, -, -, h, -⟩
    · rw [z, abs_zero]; positivity
    · exact h
  have bk' : |k| ≤ 1102 := by linarith only [bk, aSl, el, hs, hr, sq1, R0]
  have pρ := pm hρ (le_refl |k|)
  have pρ' : |ρ * k| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 90) * 1102 := pm hρ bk'
  have a1 := abs_add_le (ρ * k) l
  obtain ⟨fl, ell0, -⟩ := maM_err md f (a := rhoM md f n) (b := kM md f (rM md f T0 x) (s0M md T0 x))
    (c := llM T0 x) fρ fk ft (A := 1 / 2 ^ 52 + 1 / 2 ^ 90) (B := 1102) (C := 1 / 2 ^ 43) hρ
    (by rw [← hk]; exact bk') (by rw [← hl]; exact hl0) (by norm_num)
  change Fin64 (llR md f T0 x n) at fl
  change |val (llR md f T0 x n) - (val (rhoM md f n) * val (kM md f (rM md f T0 x) (s0M md T0 x)) +
    val (llM T0 x))| ≤ 1 / 2 ^ 52 * |val (rhoM md f n) * val (kM md f (rM md f T0 x) (s0M md T0 x)) +
    val (llM T0 x)| + 1001 / 1000 / 2 ^ 52 * |val (rhoM md f n) * val (kM md f (rM md f T0 x) (s0M md T0 x))| +
    1 / 2 ^ 1000 at ell0
  rw [← hk, ← hl] at ell0
  have ell : |val (llR md f T0 x n) - (ρ * k + l)| ≤ 1 / 4503599627370496 * |ρ * k + l| +
      (1001 / 1000 / 4503599627370496 * |ρ * k| + 1 / 2 ^ 200) := by
    have e5 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num only at ell0 e5 ⊢
    linarith only [ell0, e5]
  set ll := val (llR md f T0 x n) with hll
  have bll := abs_le_of_sub ell
  refine ⟨⟨fr, fs, fl, hr, ⟨g * 2 ^ 59, by rw [← hR, hgr]; push_cast; field_simp; norm_num⟩, r00,
    ?_⟩, ?_⟩
  rotate_left
  · rw [show 1 / (n.toInt : ℝ) * X - val (yM md n) * (X * (1 + ρ)) =
      (1 / (n.toInt : ℝ) - val (yM md n) * (1 + ρ)) * X by ring]
    have hXb : |X| ≤ 1102 := by
      have := (Mathri.Rootn.F64.inL_scale false hX (H false) (ρ := d64 0)
        (of_decodes (w := 0) (q := 0) (by decide +kernel)).1
        (by rw [(of_decodes (w := 0) (q := 0) (by decide +kernel)).2]; norm_num)).2
      exact this
    exact (pm hinv hXb).trans (by norm_num)
  -- the low part against `L·(1 + ρ)`
  have key : ∀ d : ℝ, |S + l + ℓ - X| ≤ d → |S + ll + ℓ - X * (1 + ρ)| ≤
      d + (1 / 4503599627370496 * |ρ * k + l| +
        (1001 / 1000 / 4503599627370496 * |ρ * k| + 1 / 2 ^ 200)) +
        (1 / 2 ^ 52 + 1 / 2 ^ 90) *
          ((R ^ 2 / 500 + 1 / 2 ^ 49 * |R| + 1 / 2 ^ 51 * (11 / 10) * |S| + 1 / 2 ^ 190) + |l| +
              d) := by
    intro d hd
    have b1 : |k - X| ≤ (R ^ 2 / 500 + 1 / 2 ^ 49 * |R| + 1 / 2 ^ 51 * (11 / 10) * |S| +
        1 / 2 ^ 190) + |l| + d := by
      have t1 := abs_add_le (k - (S + ℓ) - l) (S + l + ℓ - X)
      have t2 := abs_sub (k - (S + ℓ)) l
      rw [show k - (S + ℓ) - l + (S + l + ℓ - X) = k - X by ring] at t1
      linarith only [t1, t2, hd, ek]
    have b2 := pm hρ b1
    have t1 := abs_add_le (S + l + ℓ - X) ((ll - (ρ * k + l)) + ρ * (k - X))
    have t2 := abs_add_le (ll - (ρ * k + l)) (ρ * (k - X))
    rw [show S + l + ℓ - X + ((ll - (ρ * k + l)) + ρ * (k - X)) = S + ll + ℓ - X * (1 + ρ) by
      ring] at t1
    linarith only [t1, t2, b2, hd, ell]
  rcases cs with ⟨z1, z2, ex⟩ | ⟨gs, b1, b2, b3, b4, -⟩
  · have rne : R ≠ 0 := fun h => hX (by rw [ex, hℓ, h, add_zero, Real.logb_one])
    have rg := r00.resolve_left rne
    have k0 := key 0 (by rw [z1, z2, ex, zero_add, zero_add, sub_self, abs_zero])
    rw [z1, z2, abs_zero] at k0
    simp only [add_zero, zero_add] at k0
    rw [z1, zero_add, abs_zero] at bk
    rw [z2, add_zero] at bll
    refine .inl ⟨z1, rne, ?_, ?_⟩
    · rw [← hll]
      have bk2 : |k| ≤ 3 / 2 * |R| := by linarith only [bk, el, sq1, rg, R0]
      have := pm hρ bk2
      linarith only [bll, this, rg]
    · have bk2 : |ρ * k| ≤ |R| / 2 ^ 50 := by
        have := pm hρ (show |k| ≤ 3 / 2 * |R| by linarith only [bk, el, sq1, rg, R0])
        linarith only [this, R0]
      linarith only [k0, bk2, sq0, rg, R0]
  · have k1 := key (1 / 2 ^ 94) b4
    refine .inr ⟨gs, b1, b2, ?_, ?_⟩
    · rw [← hll]
      have bk3 : |k| ≤ 1100 + 1 / 100 := by linarith only [bk, aSl, el, b2, hr, sq1, R0]
      have := pm hρ bk3
      linarith only [bll, this, a1, b3]
    · have : |ρ * k + l| ≤ 1 / 2 ^ 41 := by
        have bk3 : |k| ≤ 1100 + 1 / 100 := by linarith only [bk, aSl, el, b2, hr, sq1, R0]
        have := pm hρ bk3
        linarith only [this, a1, b3]
      have sq2 : R ^ 2 ≤ 1 / 100000 := by linarith only [sq1, hr]
      linarith only [k1, this, sq2, hr, b2, b3, sq0, pρ']

end Mathri.Rootn.F64.AnyMode
