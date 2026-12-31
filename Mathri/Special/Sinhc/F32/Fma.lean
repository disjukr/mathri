/-
The kernels of `sinhcf` with FMA (`shcSinhF`, `shcCoshF`): those of the FMA-free `sinhf_p0`
(`Mathri.Sinh.nfSinhA`, `nfCoshA`) with the last step of the reduction, the steps of both polynomials
and the two combinations fused,

    r = fma(-(t - SH), LN2, a)
    C = fma(s2, fma(s, C6, C4), fma(s, C2, 1))
    S = fma(r·s, fma(s2, S7, fma(s, S5, S3)), r)
    sinh a = fma(A, C, B·S),  cosh a = fma(B, C, A·S).

The bounds (`shcSinhF_spec`, `shcCoshF_spec`: within `2^-27` and `2^-28` relatively) are those of the
FMA-free kernels plus their distance from these, at most `(A + B)·2^-44`.
-/
module

public import Mathri.Sinh.F32.P0.NoFma.Fn
public import Mathri.Special.F64.CallD
import all Mathri.Sinh.F32.P0.NoFma.Kernel
import Mathri.Sinh.F32.P0.NoFma.Poly
import Mathri.Sinh.F32.P0.NoFma.PolyR
import Mathri.Sinh.F32.P0.NoFma.Red
import Mathri.Sinh.F32.P0.NoFma.Err
import Mathri.Exp.F64.Red
import Mathri.Real.Sinh
import Mathri.F64.Err
import Mathri.F64.Bits

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinhc.F32

open Mathri.IR Mathri.F64 Mathri.Sinh Mathri.Exp FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-! ## The models -/

/-- `r`, fused. -/
def fmR (a : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(nfT a - f64w wSH52)) (f64w nfLn2) a

/-- `C`, on `s` and `s2`. -/
def fmCP (s s2 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma s2 (ExecFloat.Binary.fma s (f64w nfC6) (f64w nfC4))
    (ExecFloat.Binary.fma s (f64w nfC2) (f64w wOne64))

/-- `S`. -/
def fmSP (r s s2 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (r * s)
    (ExecFloat.Binary.fma s2 (f64w nfS7) (ExecFloat.Binary.fma s (f64w nfS5) (f64w nfS3))) r

/-- `C ≈ cosh r`. -/
def fmC (a : Binary64) : Binary64 := fmCP (fmR a * fmR a) (fmR a * fmR a * (fmR a * fmR a))

/-- `S ≈ sinh r`. -/
def fmS (a : Binary64) : Binary64 :=
  fmSP (fmR a) (fmR a * fmR a) (fmR a * fmR a * (fmR a * fmR a))

/-- `sinh a`. -/
def shcSinhF (a : Binary64) : Binary64 := ExecFloat.Binary.fma (nfA a) (fmC a) (nfB a * fmS a)

/-- `cosh a`. -/
def shcCoshF (a : Binary64) : Binary64 := ExecFloat.Binary.fma (nfB a) (fmC a) (nfA a * fmS a)

/-! ## The program -/

/-- `Mathri.Sinh.nfKerIR` with the fused steps, then `body`, in a context `[ax, …]`. -/
def fmKerIR {Γ : List Ty} {t : Ty} (body : Exp (nfCtx Γ) t) : Exp (.u32 :: Γ) t :=
  -- a: [ax]
  .note (.rem "Kernel with no table: a = |x| = n*log 2 + r, n the nearest integer.") <|
    .let_ "a" (.ext (.ofBits (v# 0)))
  -- t: [a, ax]
  (.let_ "t" (.add64 (.mul64 (v# 0) (.f64 nfInv)) (.f64 wSH52))
  -- r: [t, a, ax]
  (.let_ "r" (.fma64 (.neg64 (.sub64 (v# 0) (.f64 wSH52))) (.f64 nfLn2) (v# 1))
  -- k: [r, t, a, ax]
  (.let_ "k" (.shl (.bits64 (v# 1)) 52)
  -- hi: [k, r, t, a, ax]
  (.note (.rem "\nhi = 2^(n-1) and lo = 2^(-n-1), from the bits of t.") <|
    .let_ "hi" (.ofBits64 (.iadd (v# 0) (.word nfHalfW)))
  -- lo: [hi, k, r, t, a, ax]
  (.let_ "lo" (.ofBits64 (.isub (.word nfHalfW) (v# 1)))
  -- s: [lo, hi, k, r, t, a, ax]
  (.let_ "s" (.mul64 (v# 3) (v# 3))
  -- s2: [s, lo, hi, k, r, t, a, ax]
  (.let_ "s2" (.mul64 (v# 0) (v# 0))
  -- A: [s2, s, lo, hi, k, r, t, a, ax]
  (.note (.rem "A ~ sinh(n*log 2), B ~ cosh(n*log 2); C ~ cosh r, S ~ sinh r.") <|
    .let_ "A" (.sub64 (v# 3) (v# 2))
  -- B: [A, s2, s, lo, hi, k, r, t, a, ax]
  (.let_ "B" (.add64 (v# 4) (v# 3))
  -- C: [B, A, s2, s, lo, hi, k, r, t, a, ax]
  (.let_ "C" (.fma64 (v# 2) (.fma64 (v# 3) (.f64 nfC6) (.f64 nfC4))
      (.fma64 (v# 3) (.f64 nfC2) (.f64 wOne64)))
  -- S: [C, B, A, s2, s, lo, hi, k, r, t, a, ax]
  (.let_ "S" (.fma64 (.mul64 (v# 8) (v# 4))
      (.fma64 (v# 3) (.f64 nfS7) (.fma64 (v# 4) (.f64 nfS5) (.f64 nfS3))) (v# 8))
  body)))))))))))

/-- `sinh a = fma(A, C, B·S)`, in the context of the kernel's values. -/
def fmSinhB {Γ : List Ty} : Exp (nfCtx Γ) .f64 := .note (.rem "\nsinh a = A*C + B*S.") <|
  .fma64 (v# 3) (v# 1) (.mul64 (v# 2) (v# 0))

/-- `cosh a = fma(B, C, A·S)`. -/
def fmCoshB {Γ : List Ty} : Exp (nfCtx Γ) .f64 := .note (.rem "\ncosh a = B*C + A*S.") <|
  .fma64 (v# 2) (v# 1) (.mul64 (v# 3) (v# 0))

/-! ## The steps -/

private theorem st_fma {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 900) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        1 / 9007199254740992 * |val a * val b + val c| + 1 / 2 ^ 200 := by
  have hf : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin ha hb hc (h.trans (by norm_num))
  exact ⟨hf, weaken_η (by rw [fma_val hf]; exact roundAt_err _)⟩

/-- `x` is within `e` of `α`, and finite. -/
private abbrev Cl (x : Binary64) (α e : ℝ) : Prop := Fin64 x ∧ |val x - α| ≤ e

private theorem cl_abs {x : Binary64} {α e M : ℝ} (h : Cl x α e) (hα : |α| ≤ M) : |val x| ≤ M + e := by
  have := abs_sub_abs_le_abs_sub (val x) α
  linarith only [this, h.2, hα]

private theorem cl_self {x : Binary64} (h : Fin64 x) : Cl x (val x) 0 :=
  ⟨h, by rw [sub_self, abs_zero]⟩

private theorem cl_prod {x y : Binary64} {α β e f : ℝ} (hx : Cl x α e) (hy : Cl y β f)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (he : e ≤ 1 / 2 ^ 40) (hf : f ≤ 1 / 2 ^ 40) :
    |val x * val y - α * β| ≤ e + f + 1 / 2 ^ 60 := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans hx.2
  have f0 : 0 ≤ f := (abs_nonneg _).trans hy.2
  have id : val x * val y - α * β = (val x - α) * val y + α * (val y - β) := by ring
  have k1 : |(val x - α) * val y| ≤ e * (1 + f) := by
    rw [abs_mul]; exact mul_le_mul hx.2 (cl_abs hy hβ) (abs_nonneg _) e0
  have k2 : |α * (val y - β)| ≤ 1 * f := by
    rw [abs_mul]; exact mul_le_mul hα hy.2 (abs_nonneg _) zero_le_one
  have k3 : e * f ≤ 1 / 2 ^ 40 * (1 / 2 ^ 40) := mul_le_mul he hf f0 (by positivity)
  have k4 : (1 : ℝ) / 2 ^ 40 * (1 / 2 ^ 40) ≤ 1 / 2 ^ 60 := by norm_num
  rw [id]
  refine (abs_add_le _ _).trans ?_
  linarith only [k1, k2, k3, k4]

private theorem cl_mul {x y : Binary64} {α β e f : ℝ} (hx : Cl x α e) (hy : Cl y β f)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (he : e ≤ 1 / 2 ^ 40) (hf : f ≤ 1 / 2 ^ 40) :
    Cl (x * y) (α * β) (e + f + 1 / 2 ^ 50) := by
  have hp := cl_prod hx hy hα hβ he hf
  have b : |val x * val y| ≤ 2 := by
    rw [abs_mul]
    have h1 := (cl_abs hx hα).trans (show 1 + e ≤ 14 / 10 by norm_num at he ⊢; linarith only [he])
    have h2 := (cl_abs hy hβ).trans (show 1 + f ≤ 14 / 10 by norm_num at hf ⊢; linarith only [hf])
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨g, eg⟩ := st_mul hx.1 hy.1 (b.trans (by norm_num))
  refine ⟨g, ?_⟩
  have t := abs_sub_le (val (x * y)) (val x * val y) (α * β)
  have n : (1 : ℝ) / 9007199254740992 * 2 + 1 / 2 ^ 200 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 50 := by norm_num
  linarith only [t, eg, hp, b, n]

private theorem cl_fma {x y z : Binary64} {α β γ e f g : ℝ} (hx : Cl x α e) (hy : Cl y β f)
    (hz : Cl z γ g) (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 2) (he : e ≤ 1 / 2 ^ 40)
    (hf : f ≤ 1 / 2 ^ 40) (hg : g ≤ 1 / 2 ^ 40) :
    Cl (ExecFloat.Binary.fma x y z) (α * β + γ) (e + f + g + 1 / 2 ^ 50) := by
  have hp := cl_prod hx hy hα hβ he hf
  have b : |val x * val y + val z| ≤ 5 := by
    have h1 := (cl_abs hx hα).trans (show 1 + e ≤ 14 / 10 by norm_num at he ⊢; linarith only [he])
    have h2 := (cl_abs hy hβ).trans (show 1 + f ≤ 14 / 10 by norm_num at hf ⊢; linarith only [hf])
    have h3 := (cl_abs hz hγ).trans (show 2 + g ≤ 24 / 10 by norm_num at hg ⊢; linarith only [hg])
    have h4 : |val x * val y| ≤ 14 / 10 * (14 / 10) := by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [h3, h4])
  obtain ⟨k, ek⟩ := st_fma hx.1 hy.1 hz.1 (b.trans (by norm_num))
  refine ⟨k, ?_⟩
  have t := abs_sub_le (val (ExecFloat.Binary.fma x y z)) (val x * val y + val z) (α * β + γ)
  have t2 : |val x * val y + val z - (α * β + γ)| ≤ e + f + 1 / 2 ^ 60 + g := by
    rw [show val x * val y + val z - (α * β + γ) = (val x * val y - α * β) + (val z - γ) by ring]
    exact (abs_add_le _ _).trans (add_le_add hp hz.2)
  have n : (1 : ℝ) / 9007199254740992 * 5 + 1 / 2 ^ 200 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 50 := by norm_num
  linarith only [t, t2, ek, b, n]

private theorem cl_mono {x : Binary64} {α e e' : ℝ} (h : Cl x α e) (le : e ≤ e') : Cl x α e' :=
  ⟨h.1, h.2.trans le⟩

/-! ## The polynomials -/

private theorem pw_le {x y : ℝ} (hx : |x| ≤ 3467 / 10000) (hy : |y| ≤ 3467 / 10000) (n : ℕ) :
    |x ^ n - y ^ n| ≤ |x - y| * (n * (3467 / 10000) ^ (n - 1)) := by
  refine (abs_pow_sub_pow_le x y n).trans ?_
  rw [mul_assoc]
  gcongr
  exact max_le hx hy

private theorem cr_lip {x y : ℝ} (hx : |x| ≤ 3467 / 10000) (hy : |y| ≤ 3467 / 10000) :
    |nfCR x - nfCR y| ≤ |x - y| := by
  have e : nfCR x - nfCR y = nfqC2 * (x ^ 2 - y ^ 2) + nfqC4 * (x ^ 4 - y ^ 4) +
      nfqC6 * (x ^ 6 - y ^ 6) := by
    unfold nfCR; ring
  have c : ∀ {q M : ℝ} (n : ℕ), |q| ≤ M → |q * (x ^ n - y ^ n)| ≤
      M * (|x - y| * (n * (3467 / 10000) ^ (n - 1))) := fun n h => by
    rw [abs_mul]
    exact mul_le_mul h (pw_le hx hy n) (abs_nonneg _) ((abs_nonneg _).trans h)
  have c2 := c (q := nfqC2) (M := 51 / 100) 2 (by norm_num [nfqC2])
  have c4 := c (q := nfqC4) (M := 5 / 100) 4 (by norm_num [nfqC4])
  have c6 := c (q := nfqC6) (M := 2 / 1000) 6 (by norm_num [nfqC6])
  have d := abs_nonneg (x - y)
  rw [e]
  refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
  norm_num at c2 c4 c6 ⊢
  linarith only [c2, c4, c6, d]

private theorem sr_lip {x y : ℝ} (hx : |x| ≤ 3467 / 10000) (hy : |y| ≤ 3467 / 10000) :
    |nfSR x - nfSR y| ≤ 2 * |x - y| := by
  have e : nfSR x - nfSR y = (x - y) + nfqS3 * (x ^ 3 - y ^ 3) + nfqS5 * (x ^ 5 - y ^ 5) +
      nfqS7 * (x ^ 7 - y ^ 7) := by
    unfold nfSR; ring
  have c : ∀ {q M : ℝ} (n : ℕ), |q| ≤ M → |q * (x ^ n - y ^ n)| ≤
      M * (|x - y| * (n * (3467 / 10000) ^ (n - 1))) := fun n h => by
    rw [abs_mul]
    exact mul_le_mul h (pw_le hx hy n) (abs_nonneg _) ((abs_nonneg _).trans h)
  have c3 := c (q := nfqS3) (M := 17 / 100) 3 (by norm_num [nfqS3])
  have c5 := c (q := nfqS5) (M := 1 / 100) 5 (by norm_num [nfqS5])
  have c7 := c (q := nfqS7) (M := 3 / 10000) 7 (by norm_num [nfqS7])
  have d := abs_nonneg (x - y)
  rw [e]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl) ?_)
  norm_num at c3 c5 c7 ⊢
  linarith only [c3, c5, c7, d]

/-- The fused polynomials against their exact values. -/
private theorem fm_polys {r : Binary64} (fr : Fin64 r) (hR : |val r| ≤ 3467 / 10000) :
    Cl (fmCP (r * r) (r * r * (r * r))) (nfCR (val r)) (1 / 2 ^ 47) ∧
      Cl (fmSP r (r * r) (r * r * (r * r))) (nfSR (val r)) (1 / 2 ^ 46) := by
  obtain ⟨⟨f0, v0⟩, ⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨g3, w3⟩, ⟨g5, w5⟩, ⟨g7, w7⟩⟩ := nfCoef
  have c0 : Cl (f64w wOne64) 1 0 := v0 ▸ cl_self f0
  have c2 : Cl (f64w nfC2) nfqC2 0 := v1 ▸ cl_self f1
  have c4 : Cl (f64w nfC4) nfqC4 0 := v2 ▸ cl_self f2
  have c6 : Cl (f64w nfC6) nfqC6 0 := v3 ▸ cl_self f3
  have s3 : Cl (f64w nfS3) nfqS3 0 := w3 ▸ cl_self g3
  have s5 : Cl (f64w nfS5) nfqS5 0 := w5 ▸ cl_self g5
  have s7 : Cl (f64w nfS7) nfqS7 0 := w7 ▸ cl_self g7
  have b2 : |(nfqC2 : ℝ)| ≤ 51 / 100 := by norm_num [nfqC2]
  have b4 : |(nfqC4 : ℝ)| ≤ 5 / 100 := by norm_num [nfqC4]
  have b6 : |(nfqC6 : ℝ)| ≤ 2 / 1000 := by norm_num [nfqC6]
  have d3 : |(nfqS3 : ℝ)| ≤ 17 / 100 := by norm_num [nfqS3]
  have d5 : |(nfqS5 : ℝ)| ≤ 1 / 100 := by norm_num [nfqS5]
  have d7 : |(nfqS7 : ℝ)| ≤ 3 / 10000 := by norm_num [nfqS7]
  set R := val r with hRd
  have hR1 : |R| ≤ 1 := hR.trans (by norm_num)
  have c : Cl r R 0 := cl_self fr
  have hs := cl_mul c c hR1 hR1 (by positivity) (by positivity)
  have hX : |R * R| ≤ 121 / 1000 := by
    rw [abs_mul]
    exact (mul_le_mul hR hR (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hX1 : |R * R| ≤ 1 := hX.trans (by norm_num)
  replace hs := cl_mono hs (show (0 : ℝ) + 0 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 50 by norm_num)
  have hs2 := cl_mono (cl_mul hs hs hX1 hX1 (by norm_num) (by norm_num))
    (show (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 50 + 1 / 2 ^ 50 ≤ 3 / 2 ^ 50 by norm_num)
  have hX2 : |R * R * (R * R)| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul hX1 hX1 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have small : ∀ {a b c M : ℝ}, |a| ≤ 121 / 1000 → |b| ≤ M → |c| ≤ 1 - 121 / 1000 * M →
      |a * b + c| ≤ 1 := fun {a b c M} ha hb hc => by
    have : |a * b| ≤ 121 / 1000 * M := by
      rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [this, hc])
  constructor
  · have q1 := cl_fma hs c6 c4 hX1 (b6.trans (by norm_num)) (b4.trans (by norm_num))
      (by norm_num) (by positivity) (by positivity)
    have q0 := cl_fma hs c2 c0 hX1 (b2.trans (by norm_num)) (by norm_num) (by norm_num)
      (by positivity) (by positivity)
    have m1 : |R * R * nfqC6 + nfqC4| ≤ 1 := small hX b6 (b4.trans (by norm_num))
    have m0 : |R * R * nfqC2 + 1| ≤ 2 := by
      have : |R * R * nfqC2| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul hX1 (b2.trans (by norm_num : (51 : ℝ) / 100 ≤ 1)) (abs_nonneg _)
          zero_le_one).trans (one_mul _).le
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]; linarith only [this]
    have q := cl_fma hs2 q1 q0 hX2 m1 m0 (by norm_num) (by norm_num) (by norm_num)
    have e : R * R * (R * R) * (R * R * nfqC6 + nfqC4) + (R * R * nfqC2 + 1) = nfCR R := by
      unfold nfCR; ring
    rw [e] at q
    exact cl_mono q (by norm_num)
  · have p1 := cl_fma hs s5 s3 hX1 (d5.trans (by norm_num)) (d3.trans (by norm_num))
      (by norm_num) (by positivity) (by positivity)
    have m1 : |R * R * nfqS5 + nfqS3| ≤ 1 := small hX d5 (d3.trans (by norm_num))
    have p := cl_fma hs2 s7 p1 hX2 (d7.trans (by norm_num)) (m1.trans (by norm_num))
      (by norm_num) (by positivity) (by norm_num)
    have rs := cl_mul c hs hR1 hX1 (by positivity) (by norm_num)
    have hRX : |R * (R * R)| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul hR1 hX1 (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have mP : |R * R * (R * R) * nfqS7 + (R * R * nfqS5 + nfqS3)| ≤ 1 := by
      have h1 : |R * R * (R * R)| ≤ 121 / 1000 := by
        rw [abs_mul]
        exact (mul_le_mul hX hX1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have h2 : |R * R * nfqS5 + nfqS3| ≤ 18 / 100 := by
        have : |R * R * nfqS5| ≤ 121 / 1000 * (1 / 100) := by
          rw [abs_mul]; exact mul_le_mul hX d5 (abs_nonneg _) (by norm_num)
        exact (abs_add_le _ _).trans (by linarith only [this, d3])
      exact small h1 d7 (h2.trans (by norm_num))
    have q := cl_fma rs (cl_mono p (show _ ≤ (6 : ℝ) / 2 ^ 50 by norm_num)) c hRX mP
      (hR1.trans (by norm_num)) (by norm_num) (by norm_num) (by positivity)
    have e : R * (R * R) * (R * R * (R * R) * nfqS7 + (R * R * nfqS5 + nfqS3)) + R = nfSR R := by
      unfold nfSR; ring
    rw [e] at q
    exact cl_mono q (by norm_num)

/-! ## The distance from the FMA-free values -/

/-- `r`, `C` and `S` against the FMA-free ones. -/
private theorem fm_near {a : Binary64} (fa : Fin64 a) (ha0 : 0 ≤ val a)
    (ha1 : val a ≤ 11719932 / 131072) :
    Cl (fmC a) (val (nfC a)) (1 / 2 ^ 45) ∧ Cl (fmS a) (val (nfS a)) (7 / 2 ^ 47) := by
  have a90 : val a ≤ 90 := ha1.trans (by norm_num)
  obtain ⟨N, -, hred, fr, hr, -, -, -, -, -⟩ := nfRed fa ha0 a90
  obtain ⟨fI, vI⟩ := nfInv_spec
  obtain ⟨fL, vL⟩ := nfLn2_spec
  obtain ⟨k, -, hkx, fkd, vkd, -⟩ := ef64_s fa fI rfl rfl
    (by rw [abs_of_nonneg ha0]; linarith only [a90]) (by rw [vI]; norm_num)
  rw [vI] at hkx
  have vkd' : val (nfT a - f64w wSH52) = k := vkd
  have fkd' : Fin64 (nfT a - f64w wSH52) := fkd
  have hk : |(k : ℝ)| ≤ 131 := by
    obtain ⟨k1, k2⟩ := abs_le.1 hkx
    rw [abs_le]
    constructor <;> linarith only [k1, k2, ha0, a90]
  have hL : |val (f64w nfLn2)| ≤ 7 / 10 := by rw [vL]; norm_num
  have hkL : |(k : ℝ) * val (f64w nfLn2)| ≤ 92 := by
    rw [abs_mul]; exact (mul_le_mul hk hL (abs_nonneg _) (by norm_num)).trans (by norm_num)
  set R := val (nfR a) with hRd
  have hR : |R| ≤ 34661 / 100000 := by
    have := abs_le_of_sub hr
    have n : (1 : ℝ) / 2 ^ 44 ≤ 1 / 100000 := by norm_num
    linarith only [this, hred, n]
  -- the FMA-free `r`
  obtain ⟨fm, em⟩ := st_mul fkd' fL (by rw [vkd']; exact hkL.trans (by norm_num))
  rw [vkd'] at em
  have bm : |val ((nfT a - f64w wSH52) * f64w nfLn2)| ≤ 93 := by
    have := abs_le_of_sub em
    linarith only [this, hkL]
  have bs : |val a - val ((nfT a - f64w wSH52) * f64w nfLn2)| ≤ 200 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ha0]; linarith only [a90, bm]
  obtain ⟨-, es⟩ := st_sub fa fm (bs.trans (by norm_num))
  change |R - _| ≤ _ at es
  have bs' : |val a - val ((nfT a - f64w wSH52) * f64w nfLn2)| ≤ 35 / 100 := by
    have := abs_sub_abs_le_abs_sub (val a - val ((nfT a - f64w wSH52) * f64w nfLn2)) R
    rw [abs_sub_comm] at es
    have n : (1 : ℝ) / 9007199254740992 * 200 + 1 / 2 ^ 200 ≤ 1 / 1000 := by norm_num
    linarith only [this, es, hR, bs, n]
  have d1 : |R - (val a - k * val (f64w nfLn2))| ≤ 94 / 2 ^ 53 := by
    have t := abs_sub_le R (val a - val ((nfT a - f64w wSH52) * f64w nfLn2))
      (val a - k * val (f64w nfLn2))
    rw [show val a - val ((nfT a - f64w wSH52) * f64w nfLn2) - (val a - k * val (f64w nfLn2)) =
      -(val ((nfT a - f64w wSH52) * f64w nfLn2) - k * val (f64w nfLn2)) by ring, abs_neg] at t
    have n : (1 : ℝ) / 9007199254740992 * (35 / 100) + 1 / 2 ^ 200 +
        (1 / 9007199254740992 * 92 + 1 / 2 ^ 200) ≤ 94 / 2 ^ 53 := by norm_num
    linarith only [t, es, em, bs', hkL, n]
  -- the fused `r`
  have fn : Fin64 (-(nfT a - f64w wSH52)) := neg_fin fkd'
  have vn : val (-(nfT a - f64w wSH52)) = -k := by rw [val_neg fkd', vkd']
  have ex : val (-(nfT a - f64w wSH52)) * val (f64w nfLn2) + val a =
      val a - k * val (f64w nfLn2) := by rw [vn]; ring
  have bx : |val a - k * val (f64w nfLn2)| ≤ 35 / 100 := by
    have := abs_le_of_sub (show |(val a - k * val (f64w nfLn2)) - R| ≤ 94 / 2 ^ 53 by
      rwa [abs_sub_comm])
    have n : (94 : ℝ) / 2 ^ 53 ≤ 1 / 1000 := by norm_num
    linarith only [this, hR, n]
  obtain ⟨fr', er'⟩ := st_fma fn fL fa (by rw [ex]; exact bx.trans (by norm_num))
  rw [ex] at er'
  change Fin64 (fmR a) at fr'
  change |val (fmR a) - _| ≤ _ at er'
  set R' := val (fmR a) with hR'd
  have dr : |R' - R| ≤ 1 / 2 ^ 46 := by
    have t := abs_sub_le R' (val a - k * val (f64w nfLn2)) R
    rw [abs_sub_comm (val a - _) R] at t
    have n : (1 : ℝ) / 9007199254740992 * (35 / 100) + 1 / 2 ^ 200 + 94 / 2 ^ 53 ≤ 1 / 2 ^ 46 := by
      norm_num
    linarith only [t, er', d1, bx, n]
  have hR2 : |R| ≤ 3467 / 10000 := hR.trans (by norm_num)
  have hR' : |R'| ≤ 3467 / 10000 := by
    have := abs_le_of_sub dr
    have n : (1 : ℝ) / 2 ^ 46 ≤ 1 / 100000 := by norm_num
    linarith only [this, hR, n]
  obtain ⟨⟨gC, eC⟩, ⟨gS, eS⟩⟩ := fm_polys fr' hR'
  obtain ⟨-, eC0⟩ := nfCP_spec fr hR2
  obtain ⟨-, eS0⟩ := nfSP_spec fr hR2
  change |val (fmC a) - nfCR R'| ≤ _ at eC
  change |val (fmS a) - nfSR R'| ≤ _ at eS
  change |val (nfC a) - nfCR R| ≤ _ at eC0
  change |val (nfS a) - nfSR R| ≤ _ at eS0
  refine ⟨⟨gC, ?_⟩, ⟨gS, ?_⟩⟩
  · have l := (cr_lip hR' hR2).trans dr
    have t1 := abs_sub_le (val (fmC a)) (nfCR R') (val (nfC a))
    have t2 := abs_sub_le (nfCR R') (nfCR R) (val (nfC a))
    rw [abs_sub_comm (nfCR R) (val (nfC a))] at t2
    have n : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 46 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 45 := by norm_num
    linarith only [t1, t2, eC, eC0, l, n]
  · have l := sr_lip hR' hR2
    have t1 := abs_sub_le (val (fmS a)) (nfSR R') (val (nfS a))
    have t2 := abs_sub_le (nfSR R') (nfSR R) (val (nfS a))
    rw [abs_sub_comm (nfSR R) (val (nfS a))] at t2
    have n : (1 : ℝ) / 2 ^ 46 + 2 * (1 / 2 ^ 46) + (35 / 100 / 2 ^ 52 + 1 / 2 ^ 196) ≤
        7 / 2 ^ 47 := by norm_num
    have e2 : |val (nfS a) - nfSR R| ≤ 35 / 100 / 2 ^ 52 + 1 / 2 ^ 196 := by
      refine eS0.trans (add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl)
      exact hR.trans (by norm_num)
    linarith only [t1, t2, eS, e2, l, dr, n]

/-- The fused combination against the FMA-free one. -/
private theorem comb_near {X Y C S C' S' : Binary64} (fX : Fin64 X) (fY : Fin64 Y) (fC : Fin64 C)
    (fS : Fin64 S) (hX : |val X| ≤ 2 ^ 133) (hY : |val Y| ≤ 2 ^ 133)
    (hC : |val C| ≤ 143 / 100) (hS : |val S| ≤ 51 / 100) (dC : Cl C' (val C) (1 / 2 ^ 45))
    (dS : Cl S' (val S) (7 / 2 ^ 47)) :
    Fin64 (ExecFloat.Binary.fma X C' (Y * S')) ∧
      |val (ExecFloat.Binary.fma X C' (Y * S')) - val (X * C + Y * S)| ≤
        (|val X| + |val Y|) / 2 ^ 44 + 1 / 2 ^ 190 := by
  have hC' : |val C'| ≤ 144 / 100 := by
    have := abs_le_of_sub dC.2
    have n : (1 : ℝ) / 2 ^ 45 ≤ 1 / 100 := by norm_num
    linarith only [this, hC, n]
  have hS' : |val S'| ≤ 52 / 100 := by
    have := abs_le_of_sub dS.2
    have n : (7 : ℝ) / 2 ^ 47 ≤ 1 / 100 := by norm_num
    linarith only [this, hS, n]
  have x0 := abs_nonneg (val X)
  have y0 := abs_nonneg (val Y)
  have prod : ∀ {a b : ℝ} {A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have p1 := prod (le_refl |val X|) hC'
  have p2 := prod (le_refl |val Y|) hS'
  have p3 := prod (le_refl |val X|) hC
  have p4 := prod (le_refl |val Y|) hS
  have big : (2 : ℝ) ^ 133 * 4 ≤ 2 ^ 900 := by norm_num
  have h1 : (1 : ℝ) ≤ 2 ^ 133 := one_le_pow₀ (by norm_num)
  obtain ⟨f2, e2⟩ := st_mul fY dS.1 (p2.trans (by linarith only [hY, big, h1]))
  obtain ⟨f3, e3⟩ := st_mul fX fC (p3.trans (by linarith only [hX, big, h1]))
  obtain ⟨f4, e4⟩ := st_mul fY fS (p4.trans (by linarith only [hY, big, h1]))
  have b2 := abs_le_of_sub e2
  have b3 := abs_le_of_sub e3
  have b4 := abs_le_of_sub e4
  have n53 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have s1 : |val X * val C' + val (Y * S')| ≤ (|val X| + |val Y|) * (15 / 10) + 2 * (1 / 2 ^ 200) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [p1, p2, b2, x0, y0, n53]
  obtain ⟨f1, e1⟩ := st_fma fX dC.1 f2 (s1.trans (by linarith only [hX, hY, big, h1]))
  have s2 : |val (X * C) + val (Y * S)| ≤ (|val X| + |val Y|) * (15 / 10) + 2 * (1 / 2 ^ 200) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [p3, p4, b3, b4, x0, y0, n53]
  obtain ⟨-, e5⟩ := st_add f3 f4 (s2.trans (by linarith only [hX, hY, big, h1]))
  refine ⟨f1, ?_⟩
  have k1 : |val X * val C' - val X * val C| ≤ |val X| * (1 / 2 ^ 45) := by
    rw [← mul_sub]; exact prod le_rfl dC.2
  have k2 : |val Y * val S' - val Y * val S| ≤ |val Y| * (7 / 2 ^ 47) := by
    rw [← mul_sub]; exact prod le_rfl dS.2
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨c1, c2⟩ := abs_le.1 e2
  obtain ⟨d1, d2⟩ := abs_le.1 e3
  obtain ⟨g1, g2⟩ := abs_le.1 e4
  obtain ⟨h1', h2⟩ := abs_le.1 e5
  obtain ⟨i1, i2⟩ := abs_le.1 k1
  obtain ⟨j1, j2⟩ := abs_le.1 k2
  have n190 : (8 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 190 := by norm_num
  rw [abs_le]
  norm_num only at a1 a2 c1 c2 d1 d2 g1 g2 h1' h2 i1 i2 j1 j2 s1 s2 p1 p2 p3 p4 b2 b3 b4 n190 ⊢
  constructor <;> linarith only [a1, a2, c1, c2, d1, d2, g1, g2, h1', h2, i1, i2, j1, j2, s1, s2,
    p1, p2, p3, p4, b2, b3, b4, n190, x0, y0]

/-! ## The kernels -/

/-- Both kernels against the FMA-free ones, and what `sinh a` and `cosh a` are above. -/
private theorem kers_near {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 15 ≤ val a)
    (ha1 : val a ≤ 11719932 / 131072) :
    Fin64 (shcSinhF a) ∧ Fin64 (shcCoshF a) ∧
      |val (shcSinhF a) - val (nfSinhA a)| ≤ Real.sinh (val a) / 2 ^ 28 ∧
      |val (shcCoshF a) - val (nfCoshA a)| ≤ Real.cosh (val a) / 2 ^ 30 := by
  have ha0' : 0 ≤ val a := le_trans (by positivity) ha0
  obtain ⟨N, hN, h0, fA, fB, fC, fS, eA, eB, eC, eS, -, c1, c2, sb⟩ := nf_setup fa ha0' ha1
  obtain ⟨dC, dS⟩ := fm_near fa ha0' ha1
  set ρ := val a - N * Real.log 2
  set P : ℝ := 2 ^ N with hPd
  set q : ℝ := 1 / (P * 2) with hqd
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hP2 : P ≤ 2 ^ 131 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 2 := by
    rw [hqd, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hP1]
  have tiny : (1 : ℝ) / 2 ^ 200 ≤ 1 / 4 := by norm_num
  have hA : |val (nfA a)| ≤ 2 * P := by
    have h := abs_le_of_sub eA
    have : |P / 2 - q| ≤ P / 2 := by
      rw [abs_le]; constructor <;> linarith only [hq0, hq1, hP1]
    generalize (1 : ℝ) / 2 ^ 200 = β at *
    linarith only [h, this, tiny, hP1]
  have hB : |val (nfB a)| ≤ 2 * P := by
    have h := abs_le_of_sub eB
    have : |P / 2 + q| ≤ P := by
      rw [abs_le]; constructor <;> linarith only [hq0, hq1, hP1]
    generalize (1 : ℝ) / 2 ^ 200 = β at *
    linarith only [h, this, tiny, hP1]
  have big : 2 * P ≤ 2 ^ 133 := by
    have : (2 : ℝ) * 2 ^ 131 ≤ 2 ^ 133 := by norm_num
    linarith only [this, hP2]
  have hC : |val (nfC a)| ≤ 143 / 100 := by
    have := abs_le_of_sub eC
    rw [abs_of_nonneg (a := Real.cosh ρ) (by linarith only [c1])] at this
    have n : (1 : ℝ) / 2 ^ 31 ≤ 1 / 100 := by norm_num
    linarith only [this, c2, n]
  have hS : |val (nfS a)| ≤ 51 / 100 := by
    have := abs_le_of_sub eS
    have n : (1 : ℝ) / 2 ^ 35 ≤ 1 / 100 := by norm_num
    linarith only [this, sb, n]
  obtain ⟨f1, e1⟩ := comb_near fA fB fC fS (hA.trans big) (hB.trans big) hC hS dC dS
  obtain ⟨f2, e2⟩ := comb_near fB fA fC fS (hB.trans big) (hA.trans big) hC hS dC dS
  refine ⟨f1, f2, ?_, ?_⟩
  · change |val (shcSinhF a) - val (nfSinhA a)| ≤ _ at e1
    refine e1.trans ?_
    have hsh : val a ≤ Real.sinh (val a) := Real.self_le_sinh_iff.2 ha0'
    rcases Nat.eq_zero_or_pos N with hN0 | hN1
    · obtain ⟨-, vA, vB⟩ := h0 hN0
      rw [vA, vB, abs_zero, abs_one]
      have n : ((0 : ℝ) + 1) / 2 ^ 44 + 1 / 2 ^ 190 ≤ 1 / 2 ^ 15 / 2 ^ 28 := by norm_num
      exact n.trans (div_le_div_of_nonneg_right (ha0.trans hsh) (by positivity))
    · have hP2' : 2 ≤ P := by
        rw [hPd]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN1
      have hid := (nf_ident N ρ).1
      rw [show (N : ℝ) * Real.log 2 + ρ = val a by ring, ← hPd, ← hqd] at hid
      have hqP : q ≤ P / 8 := by
        rw [hqd, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hP2']
      have l1 : (P / 2 - q) * 1 ≤ (P / 2 - q) * Real.cosh ρ :=
        mul_le_mul_of_nonneg_left c1 (by linarith only [hqP, hP1])
      have l2 : |(P / 2 + q) * Real.sinh ρ| ≤ (P / 2 + q) * (384 / 1000) := by
        rw [abs_mul, abs_of_pos (by linarith only [hq0, hP1])]
        exact mul_le_mul_of_nonneg_left sb (by linarith only [hq0, hP1])
      have l3 := neg_abs_le ((P / 2 + q) * Real.sinh ρ)
      have hlow : P / 8 ≤ Real.sinh (val a) := by
        rw [hid]; linarith only [l1, l2, l3, hqP, hP1]
      have s := div_le_div_of_nonneg_right hlow (show (0 : ℝ) ≤ 2 ^ 28 by positivity)
      have t := div_le_div_of_nonneg_right (add_le_add hA hB) (show (0 : ℝ) ≤ 2 ^ 44 by positivity)
      have n : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 40 := by norm_num
      norm_num at s t n ⊢
      linarith only [s, t, n, hP1]
  · change |val (shcCoshF a) - val (nfCoshA a)| ≤ _ at e2
    refine e2.trans ?_
    have hid := (nf_ident N ρ).2
    rw [show (N : ℝ) * Real.log 2 + ρ = val a by ring, ← hPd, ← hqd] at hid
    have hqP : q ≤ P / 2 := by linarith only [hq1, hP1]
    have l1 : (P / 2 + q) * 1 ≤ (P / 2 + q) * Real.cosh ρ :=
      mul_le_mul_of_nonneg_left c1 (by linarith only [hq0, hP1])
    have l2 : |(P / 2 - q) * Real.sinh ρ| ≤ (P / 2 - q) * (384 / 1000) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hqP])]
      exact mul_le_mul_of_nonneg_left sb (by linarith only [hqP])
    have l3 := neg_abs_le ((P / 2 - q) * Real.sinh ρ)
    have hlow : P / 10 ≤ Real.cosh (val a) := by
      rw [hid]; linarith only [l1, l2, l3, hqP, hq0, hP1]
    have s := div_le_div_of_nonneg_right hlow (show (0 : ℝ) ≤ 2 ^ 30 by positivity)
    have t := div_le_div_of_nonneg_right (add_le_add hB hA) (show (0 : ℝ) ≤ 2 ^ 44 by positivity)
    have n : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 40 := by norm_num
    norm_num at s t n ⊢
    linarith only [s, t, n, hP1]

/-- **`sinh a` and `cosh a` with FMA**, within `2^-27` and `2^-28` relatively. -/
theorem shc_kers_spec {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 15 ≤ val a)
    (ha1 : val a ≤ 11719932 / 131072) :
    (Fin64 (shcSinhF a) ∧ |val (shcSinhF a) - Real.sinh (val a)| ≤ Real.sinh (val a) / 2 ^ 27) ∧
      (Fin64 (shcCoshF a) ∧ |val (shcCoshF a) - Real.cosh (val a)| ≤ Real.cosh (val a) / 2 ^ 28) := by
  have ha0' : 0 ≤ val a := le_trans (by positivity) ha0
  obtain ⟨f1, f2, e1, e2⟩ := kers_near fa ha0 ha1
  obtain ⟨-, s1, -⟩ := nfSinhA_spec fa (le_trans (by norm_num) ha0) ha1
  obtain ⟨-, s2, -⟩ := nfCoshA_spec fa ha0' ha1
  refine ⟨⟨f1, ?_⟩, ⟨f2, ?_⟩⟩
  · have t := abs_sub_le (val (shcSinhF a)) (val (nfSinhA a)) (Real.sinh (val a))
    norm_num at e1 s1 t ⊢
    linarith only [t, e1, s1]
  · have t := abs_sub_le (val (shcCoshF a)) (val (nfCoshA a)) (Real.cosh (val a))
    have c := Real.cosh_pos (val a)
    norm_num at e2 s2 t ⊢
    linarith only [t, e2, s2, c]

end Mathri.Special.Sinhc.F32
