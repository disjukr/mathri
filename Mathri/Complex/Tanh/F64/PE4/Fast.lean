/-
The fast `mathri_ctanh_pe4`, from real functions that are only faithful (`mathri_<func>_p0`):

  `D = sinh² x + cos² y`, `re = (sinh 2x / 2) / D`, `im = (sin 2y / 2) / D`,

in the rounding mode of the program (`Mathri.Complex.Tanh.F64.PE4.FastErr`), with the special arms
and the large arm of the program from correctly rounded functions
(`Mathri.Complex.Tanh.F64.PE4.Fn`). `body` is that program for any real functions, and `spec` its
promise in any mode where they are faithful, for `|y| < 2^1022`: above, `2y` overflows, and the C
runs the other program. Each real function is behind the test for tiny arguments of
`Mathri.Complex.AnyModeArith`.
-/
module

public import Mathri.Complex.Tanh.F64.PE4.Fn
public import Mathri.Complex.Tanh.F64.PE4.FastErr
public import Mathri.Complex.RealsM
public import Mathri.Complex.Guard
public import Mathri.Complex.Sinh.F64.AnyMode.Fn
import Mathri.Complex.Sinh.Rel
import Mathri.Complex.Tanh.Lower
import Mathri.F64.Class
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Complex.Tanh.F64.PE4

open FloatLib.Floats
open Mathri.F64 (Fin64 val d64 OnGrid)
open Mathri.Complex.Sinh (evD)
open Mathri.IR

set_option exponentiation.threshold 1100

/-! ## The program -/

def gs (s : Fn1D) : Fn1D := gOdd s "mathri_c_gsin"
def gc (c : Fn1D) : Fn1D := gEven c "mathri_c_gcos"
def gh (sh : Fn1D) : Fn1D := gOdd sh "mathri_c_gsinh"

/-- Both parts on finite inputs, `|x| < 350`; the context is `[sin 2y / 2, cos y, y, x]`. -/
def smallF (sh : Fn1D) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "D = sinh^2 x + cos^2 y, re = (sinh 2x / 2) / D, im = (sin 2y / 2) / D.") <|
  .let_ "sh" (call1 (gh sh) (v# 3)) <|
  .let_ "D" (.add64 (.mul64 (v# 0) (v# 0)) (.mul64 (v# 2) (v# 2))) <|
  pairE
    (.ite (isZero64E (v# 5)) (v# 5)
      (.div64 (.mul64 (call1 (gh sh) (.add64 (v# 5) (v# 5))) (.f64 0x3fe0000000000000)) (v# 0)))
    (.ite (isZero64E (v# 4)) (v# 4) (.div64 (v# 2) (v# 0)))

/-- Both parts on finite inputs. -/
def mainF (s c sh : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "c = cos y and sc = sin 2y / 2 = sin y cos y, from faithful values.") <|
  .let_ "c" (call1 (gc c) (v# 0)) <|
  .let_ "sc" (.mul64 (call1 (gs s) (.add64 (v# 1) (v# 1))) (.f64 0x3fe0000000000000)) <|
  .ite (absLt (v# 3) 0x4075e00000000000) (smallF sh) (largeE (gh sh))

/-- `ctanh` from faithful `sin`, `cos` and `sinh`, `|y| < 2^1022`. -/
def bodyF (s c sh : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isFin64E (v# 1)) (.ite (isFin64E (v# 0)) (mainF s c sh) yE)
    (.ite (isInf64E (v# 1)) (infE (gs s) (gc c)) nanXE)

/-- The real functions are faithful in the mode `m`. -/
structure Faiths (m : Mode) (s c sh : Fn1D) : Prop where
  sin : ∀ x : Binary64, Fin64 x → Faith (s.runM m x) (Real.sin (val x))
  cos : ∀ x : Binary64, Fin64 x → Faith (c.runM m x) (Real.cos (val x))
  sinh : ∀ x : Binary64, Fin64 x → |Real.sinh (val x)| < 2 ^ 1024 →
    Faith (sh.runM m x) (Real.sinh (val x))

/-! ## The values -/

section

variable (m : Mode) (s c sh : Fn1D) (x y : Binary64)

/-- `cos y`. -/
def cV : Binary64 := (gc c).runM m y
/-- `sin 2y / 2`. -/
def scV : Binary64 :=
  ExecFloat.Binary.mul ((gs s).runM m (ExecFloat.Binary.add y y m)) half m
/-- `sinh x`. -/
def shV : Binary64 := (gh sh).runM m x
/-- `sinh² x + cos² y`. -/
def dV : Binary64 := ExecFloat.Binary.add (ExecFloat.Binary.mul (shV m sh x) (shV m sh x) m)
  (ExecFloat.Binary.mul (cV m c y) (cV m c y) m) m
/-- `sinh 2x / 2`. -/
def nV : Binary64 :=
  ExecFloat.Binary.mul ((gh sh).runM m (ExecFloat.Binary.add x x m)) half m

/-- The parts of an arm below `c` and `sc`. -/
def ev4 (e : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]))
    (ρ : Env [.f64, .f64, .f64, .f64]) : Binary64 × Binary64 :=
  let r := e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ
  (r.1, r.2.1)

/-- The context below `c` and `sc`. -/
def env4F (N C : Binary64) : Env [.f64, .f64, .f64, .f64] :=
  .cons (t := .f64) N (.cons (t := .f64) C (env x y))

private theorem note_evM {Γ : List Ty} {t : Ty} (n : Note) (b : Exp Γ t) (ρ : Env Γ) :
    (Exp.note n b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ := rfl

private theorem let_evM {nm : String} {Γ : List Ty} {a t : Ty} (e : Exp Γ a) (b : Exp (a :: Γ) t)
    (ρ : Env Γ) : (Exp.let_ nm e b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      b.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) ρ) := rfl

private theorem main_body : (mainF s c sh).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
    (env x y) = (Exp.ite (absLt (v# 3) 0x4075e00000000000) (smallF sh) (largeE (gh sh))).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (env4F x y (scV m s y) (cV m c y)) := by
  unfold mainF
  rw [note_evM, let_evM, let_evM]
  rfl

private theorem main_ev : evD m x y (mainF s c sh) =
    ev4 m (.ite (absLt (v# 3) 0x4075e00000000000) (smallF sh) (largeE (gh sh)))
      (env4F x y (scV m s y) (cV m c y)) := by
  unfold ev4
  rw [← main_body]
  rfl

private theorem lt350M (N C : Binary64) :
    (absLt (v# 3) 0x4075e00000000000 : Exp [.f64, .f64, .f64, .f64] .bool).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (env4F x y N C) =
      decide (aF x < d64 0x4075e00000000000) := rfl

private theorem small_ev (N : Binary64) (hx : Fin64 x) (hy : Fin64 y) :
    ev4 m (smallF sh) (env4F x y N (cV m c y)) =
      (oz x (ExecFloat.Binary.div (nV m sh x) (dV m c sh x y) m),
        oz y (ExecFloat.Binary.div N (dV m c sh x y) m)) := by
  let env6 : Env [.f64, .f64, .f64, .f64, .f64, .f64] :=
    .cons (t := .f64) (dV m c sh x y) (.cons (t := .f64) (shV m sh x) (env4F x y N (cV m c y)))
  have z5 := isZero64E_iff (ρ := env6) (v# 5)
  have z4 := isZero64E_iff (ρ := env6) (v# 4)
  have e : (smallF sh).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env4F x y N (cV m c y)) =
      (if (isZero64E (v# 5)).eval env6 = true then x
        else ExecFloat.Binary.div (nV m sh x) (dV m c sh x y) m,
        if (isZero64E (v# 4)).eval env6 = true then y
        else ExecFloat.Binary.div N (dV m c sh x y) m, ()) := rfl
  unfold ev4
  rw [e]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> unfold oz
  · by_cases h : val x = 0
    · rw [ite_eq_left h]; exact ite_eq_left (z5.2 ⟨hx, h⟩)
    · rw [ite_eq_right h]; exact ite_eq_right (fun h' => h (z5.1 h').2)
  · by_cases h : val y = 0
    · rw [ite_eq_left h]; exact ite_eq_left (z4.2 ⟨hy, h⟩)
    · rw [ite_eq_right h]; exact ite_eq_right (fun h' => h (z4.1 h').2)

/-- The imaginary part from `|x| = 350` up. -/
def imV (N : Binary64) : Binary64 :=
  if decide (aF x < d64 0x4085e00000000000) = true then
    ExecFloat.Binary.div (ExecFloat.Binary.div N (shV m sh x) m) (shV m sh x) m
  else ExecFloat.Binary.mul N (d64 1) m

private theorem large_ev (N C : Binary64) (hy : Fin64 y) :
    ev4 m (largeE (gh sh)) (env4F x y N C) =
      (if decide (x < d64 0) = true then d64 0xbff0000000000000 else d64 0x3ff0000000000000,
        oz y (imV m sh x N)) := by
  have z := isZero64E_iff (ρ := env4F x y N C) (v# 2)
  have e : (largeE (gh sh)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env4F x y N C) =
      (if decide (x < d64 0) = true then d64 0xbff0000000000000 else d64 0x3ff0000000000000,
        if (isZero64E (v# 2)).eval (env4F x y N C) = true then y else imV m sh x N, ()) := rfl
  unfold ev4
  rw [e]
  refine Prod.ext rfl ?_
  dsimp only
  unfold oz
  by_cases h : val y = 0
  · rw [ite_eq_left h]; exact ite_eq_left (z.2 ⟨hy, h⟩)
  · rw [ite_eq_right h]; exact ite_eq_right (fun h' => h (z.1 h').2)

private theorem run_small (hx : Fin64 x) (hy : Fin64 y)
    (h : decide (aF x < d64 0x4075e00000000000) = true) :
    evD m x y (mainF s c sh) =
      (oz x (ExecFloat.Binary.div (nV m sh x) (dV m c sh x y) m),
        oz y (ExecFloat.Binary.div (scV m s y) (dV m c sh x y) m)) := by
  rw [main_ev, ← small_ev m c sh x y _ hx hy]
  have hb := (lt350M m x y (scV m s y) (cV m c y)).trans h
  have e : (Exp.ite (absLt (v# 3) 0x4075e00000000000) (smallF sh) (largeE (gh sh))).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (env4F x y (scV m s y) (cV m c y)) =
      (smallF sh).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (env4F x y (scV m s y) (cV m c y)) := ite_eq_left hb
  unfold ev4
  rw [e]

private theorem run_large (_hx : Fin64 x) (hy : Fin64 y)
    (h : ¬ decide (aF x < d64 0x4075e00000000000) = true) :
    evD m x y (mainF s c sh) =
      (if decide (x < d64 0) = true then d64 0xbff0000000000000 else d64 0x3ff0000000000000,
        oz y (imV m sh x (scV m s y))) := by
  rw [main_ev, ← large_ev m sh x y _ (cV m c y) hy]
  have hb : ¬ (absLt (v# 3) 0x4075e00000000000 : Exp [.f64, .f64, .f64, .f64] .bool).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (env4F x y (scV m s y) (cV m c y)) = true :=
    fun h' => h ((lt350M m x y _ _).symm.trans h')
  have e : (Exp.ite (absLt (v# 3) 0x4075e00000000000) (smallF sh) (largeE (gh sh))).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (env4F x y (scV m s y) (cV m c y)) =
      (largeE (gh sh)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (env4F x y (scV m s y) (cV m c y)) := ite_eq_right hb
  unfold ev4
  rw [e]

end

/-! ## The arms of the body -/

section

variable (m : Mode) (s c sh : Fn1D) (x y : Binary64)

private theorem body_split (a b d e : Exp [.f64, .f64] (.tup [.f64, .f64])) :
    (Fin64 x → Fin64 y → evD m x y (.ite (isFin64E (v# 1)) (.ite (isFin64E (v# 0)) a b)
      (.ite (isInf64E (v# 1)) d e)) = evD m x y a) ∧
    (Fin64 x → ¬ Fin64 y → evD m x y (.ite (isFin64E (v# 1)) (.ite (isFin64E (v# 0)) a b)
      (.ite (isInf64E (v# 1)) d e)) = evD m x y b) ∧
    (Inf64 x → evD m x y (.ite (isFin64E (v# 1)) (.ite (isFin64E (v# 0)) a b)
      (.ite (isInf64E (v# 1)) d e)) = evD m x y d) ∧
    (NaN64 x → evD m x y (.ite (isFin64E (v# 1)) (.ite (isFin64E (v# 0)) a b)
      (.ite (isInf64E (v# 1)) d e)) = evD m x y e) := by
  have f1 := isFin64E_iff (ρ := env x y) (v# 1)
  have f0 := isFin64E_iff (ρ := env x y) (v# 0)
  have i1 := isInf64E_iff (ρ := env x y) (v# 1)
  have key : ∀ (b : Exp [.f64, .f64] .bool) (p q : Exp [.f64, .f64] (.tup [.f64, .f64])),
      b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env x y) = b.eval (env x y) →
      evD m x y (.ite b p q) = if b.eval (env x y) = true then evD m x y p else evD m x y q :=
    fun b p q h => Sinh.ite_evD m x y b p q h
  have k1 := key (isFin64E (v# 1)) (.ite (isFin64E (v# 0)) a b) (.ite (isInf64E (v# 1)) d e) rfl
  have k0 := key (isFin64E (v# 0)) a b rfl
  have k2 := key (isInf64E (v# 1)) d e rfl
  refine ⟨fun hx hy => ?_, fun hx hy => ?_, fun hx => ?_, fun hx => ?_⟩
  · rw [k1, ite_eq_left (f1.2 hx), k0, ite_eq_left (f0.2 hy)]
  · rw [k1, ite_eq_left (f1.2 hx), k0, ite_eq_right (fun h => hy (f0.1 h))]
  · have hf : ¬ Fin64 x := by rcases hx with rfl | rfl <;> decide
    rw [k1, ite_eq_right (fun h => hf (f1.1 h)), k2, ite_eq_left (i1.2 hx)]
  · have hi : ¬ (x = F64.inf64 ∨ x = F64.ninf64) := by
      intro h; revert hx; rcases h with rfl | rfl <;> unfold NaN64 <;> decide
    rw [k1, ite_eq_right (fun h => F64.nan_not_fin hx (f1.1 h)), k2,
      ite_eq_right (fun h => hi (i1.1 h))]

end

/-! ## Faithful values -/

private theorem m30 : Fin64 (d64 0x3e10000000000000) ∧
    val (d64 0x3e10000000000000) = 2 ^ (-30 : ℤ) := by
  have := F64.of_decodes (w := 0x3e10000000000000) (q := 1 / 2 ^ 30) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem lt1024 {v : ℝ} (h : v ≤ 2 ^ (1011 : ℤ)) : v < 2 ^ 1024 :=
  h.trans_lt (by rw [← zpow_natCast]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num))

private theorem p_le {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  zpow_le_zpow_right₀ (by norm_num) h


section

variable {m : Mode} {s c sh : Fn1D} (H : Faiths m s c sh) {x y : Binary64}
include H

private theorem cos_rel (hy : Fin64 y) : Rel (cV m c y) (Real.cos (val y)) ud :=
  rel_gcos_of hy (H.cos y hy)

omit H in
/-- Half of a faithful value of `F` at `t`: exact to halve, unless `t` is too small. -/
private theorem half_of {f : Fn1D} {t : Binary64} {z v : ℝ} (hz : val t = z + z)
    (hw : Rel (f.runM m t) v ud) (hv : |v| ≤ 2 ^ (1011 : ℤ)) (hg : OnGrid z)
    (htiny : Tiny t → f.runM m t = t) (hlo : ¬ Tiny t → (2 : ℝ) ^ (-61 : ℤ) ≤ |v|) :
    Rel (ExecFloat.Binary.mul (f.runM m t) half m) (v / 2) ud := by
  refine half_rel m hw ?_ (hv.trans (p_le (by norm_num)))
  by_cases h : Tiny t
  · rw [htiny h, hz, show (z + z) / 2 = z by ring]; exact hg
  · refine F64.onGrid_half (F64.onGrid_val hw.1) ?_
    have h1 := hlo h
    have h2 := abs_sub_abs_le_abs_sub v (val (f.runM m t))
    rw [abs_sub_comm] at h2
    have h3 := hw.2.trans (mul_le_mul_of_nonneg_right
      (show ud ≤ 1 / 2 by rw [ud_eq]; norm_num) (abs_nonneg _))
    refine le_trans ?_ (show (2 : ℝ) ^ (-62 : ℤ) ≤ |val (f.runM m t)| by
      rw [show (-62 : ℤ) = -61 + -1 by norm_num, zpow_add₀ (by norm_num), zpow_neg_one]
      generalize (2 : ℝ) ^ (-61 : ℤ) = q at h1 ⊢
      linarith only [h1, h2, h3])
    exact p_le (by norm_num)

private theorem sc_rel (hy : Fin64 y) (hyb : |val y| < 2 ^ (1022 : ℤ)) :
    Rel (scV m s y) (Real.sin (val y) * Real.cos (val y)) ud := by
  obtain ⟨f2, v2⟩ := dbl m hy hyb.le
  set t := ExecFloat.Binary.add y y m with ht
  have hr : Rel ((gs s).runM m t) (Real.sin (val t)) ud := rel_gsin_of f2 (H.sin t f2)
  have e : Real.sin (val y) * Real.cos (val y) = Real.sin (val t) / 2 := by
    rw [v2, ← two_mul, Real.sin_two_mul]; ring
  rw [e]
  refine half_of (z := val y) v2 hr ?_ (F64.onGrid_val hy) (fun h => ?_) (fun h => ?_)
  · exact (Real.abs_sin_le_one _).trans (by rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num))
  · exact (gOdd_runM s _ m t).trans (ite_eq_left h)
  · have h27 := (tiny_iff f2).2 h
    have := sin_lower64 f2 (e := -60) le_rfl
      ((p_le (by norm_num : (-60 : ℤ) ≤ -27)).trans h27)
    rwa [show (-60 : ℤ) - 1 = -61 by norm_num] at this

omit H in
private theorem sinh_abs {x : Binary64} (h : |val x| ≤ 700) :
    |Real.sinh (val x)| ≤ 2 ^ (1011 : ℤ) :=
  (abs_sinh_le _).trans (cosh_700 h)

private theorem sh_rel (hx : Fin64 x) (h : |val x| ≤ 700) :
    Rel (shV m sh x) (Real.sinh (val x)) ud :=
  rel_gsinh_of hx (H.sinh x hx (lt1024 (sinh_abs h)))

private theorem n_rel (hx : Fin64 x) (hb : |val x| < 350) :
    Rel (nV m sh x) (Real.sinh (val x) * Real.cosh (val x)) ud := by
  have h700 : |val x + val x| ≤ 700 := by
    have := abs_add_le (val x) (val x)
    linarith only [this, hb]
  obtain ⟨f2, v2⟩ := dbl m hx (hb.le.trans (le_trans (by norm_num : (350 : ℝ) ≤ 2 ^ (9 : ℤ))
    (p_le (by norm_num))))
  set t := ExecFloat.Binary.add x x m with ht
  have ht700 : |val t| ≤ 700 := by rwa [v2]
  have hr : Rel ((gh sh).runM m t) (Real.sinh (val t)) ud := rel_gsinh_of f2
    (H.sinh t f2 (lt1024 (sinh_abs ht700)))
  have e : Real.sinh (val x) * Real.cosh (val x) = Real.sinh (val t) / 2 := by
    rw [v2, ← two_mul, Real.sinh_two_mul]; ring
  rw [e]
  refine half_of (z := val x) v2 hr (sinh_abs ht700) (F64.onGrid_val hx) (fun h => ?_)
    (fun h => ?_)
  · exact (gOdd_runM sh _ m t).trans (ite_eq_left h)
  · exact ((p_le (by norm_num : (-61 : ℤ) ≤ -27)).trans ((tiny_iff f2).2 h)).trans
      (abs_le_abs_sinh _)

private theorem d_rel (hx : Fin64 x) (hy : Fin64 y) (hb : |val x| < 350) :
    Rel (dV m c sh x y) (den (val x) (val y)) (82 / 10 * 2 ^ (-53 : ℤ)) := by
  refine den_rel m (sh_rel H hx (hb.le.trans (by norm_num))) (cos_rel H hy)
    ((abs_sinh_le _).trans (cosh_350 hb.le)) (Real.abs_cos_le_one _) (cos_lower64 hy)

omit H in
/-- The denominator is at least `2^-122`. -/
private theorem d_lo (hy : Fin64 y) (x : ℝ) : (2 : ℝ) ^ (-122 : ℤ) ≤ den x (val y) := by
  have h := cos_lower64 hy
  unfold den
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
  rw [← sq_abs, pow_two, show (-122 : ℤ) = -61 + -61 by norm_num, zpow_add₀ (by norm_num)]
  exact mul_le_mul h h (by positivity) (abs_nonneg _)

omit H in
private theorem quo_le {n d : ℝ} (hd : (2 : ℝ) ^ (-122 : ℤ) ≤ d) (h : |n| ≤ d + 1) :
    |n / d| ≤ 2 ^ (1000 : ℤ) := by
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  have h4 : (1 : ℝ) ≤ 2 ^ (122 : ℤ) * d := by
    have := mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ 2 ^ (122 : ℤ) by positivity)
    rwa [← zpow_add₀ (by norm_num), show (122 : ℤ) + -122 = 0 by norm_num, zpow_zero] at this
  have h5 : (2 : ℝ) ^ (122 : ℤ) + 1 ≤ 2 ^ (1000 : ℤ) :=
    le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (123 : ℤ)) (p_le (by norm_num))
  have h6 := mul_le_mul_of_nonneg_right h5 hd0.le
  generalize (2 : ℝ) ^ (1000 : ℤ) = q at *
  linarith only [h, h4, h6]

private theorem main_small (hx : Fin64 x) (hy : Fin64 y) (hyb : |val y| < 2 ^ (1022 : ℤ))
    (h : decide (aF x < d64 0x4075e00000000000) = true) :
    CClose64 (evD m x y (mainF s c sh)) ⟨reT (val x) (val y), imT (val x) (val y)⟩ 4 := by
  have hb : |val x| < 350 := (aF_lt hx t350).1 h
  have hd := d_lo hy (val x)
  have hd0 : den (val x) (val y) ≠ 0 := (lt_of_lt_of_le (by positivity) hd).ne'
  rw [run_small m s c sh x y hx hy h]
  constructor
  · change F64.Close64 (oz x _) _ 4
    by_cases h0 : val x = 0
    · rw [oz_t h0]; exact close_zero hx (by rw [h0]; simp [reT])
    · rw [oz_f h0]
      refine quo_fast m (n_rel H hx hb) (d_rel H hx hy hb) hd0 (quo_le hd ?_)
      have h1 := abs_sinh_le (val x)
      have hc0 := Real.cosh_pos (val x)
      have h2 : |Real.sinh (val x) * Real.cosh (val x)| ≤ Real.sinh (val x) ^ 2 + 1 := by
        rw [abs_mul, abs_of_pos hc0, ← Real.cosh_sq, pow_two]
        exact mul_le_mul_of_nonneg_right h1 hc0.le
      have h3 : Real.sinh (val x) ^ 2 ≤ den (val x) (val y) := by
        unfold den; exact le_add_of_nonneg_right (sq_nonneg _)
      linarith only [h2, h3]
  · change F64.Close64 (oz y _) _ 4
    by_cases h0 : val y = 0
    · rw [oz_t h0]; exact close_zero hy (by rw [h0]; simp [imT])
    · rw [oz_f h0]
      refine quo_fast m (sc_rel H hy hyb) (d_rel H hx hy hb) hd0 (quo_le hd ?_)
      have h1 : |Real.sin (val y) * Real.cos (val y)| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one).trans (one_mul _).le
      exact h1.trans (le_add_of_nonneg_left (le_trans (by positivity) hd))

private theorem main_large (hx : Fin64 x) (hy : Fin64 y) (hyb : |val y| < 2 ^ (1022 : ℤ))
    (h : ¬ decide (aF x < d64 0x4075e00000000000) = true) :
    CClose64 (evD m x y (mainF s c sh)) ⟨reT (val x) (val y), imT (val x) (val y)⟩ 4 := by
  have hb : 350 ≤ |val x| := not_lt.1 fun h' => h ((aF_lt hx t350).2 h')
  have hr := re_far (val y) hb
  have hn1 : |Real.sin (val y) * Real.cos (val y)| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one).trans (one_mul _).le
  rw [run_large m s c sh x y hx hy h]
  constructor
  · change F64.Close64 (if decide (x < d64 0) = true then d64 0xbff0000000000000
      else d64 0x3ff0000000000000) _ 4
    have hlt : decide (x < (d64 0 : Binary64)) = decide (val x < 0) := by
      rw [decide_eq_decide, F64.lt_iff hx zero_spec.1, zero_spec.2]
    rw [hlt]
    by_cases hn : val x < 0
    · rw [ite_eq_left (decide_eq_true hn)]
      rw [ite_eq_left hn] at hr
      exact close_one none_spec (by norm_num) hr
    · rw [ite_eq_right (by simpa using hn)]
      rw [ite_eq_right hn] at hr
      exact close_one one_spec (by norm_num) hr
  · change F64.Close64 (oz y _) _ 4
    by_cases h0 : val y = 0
    · rw [oz_t h0]; exact close_zero hy (by rw [h0]; simp [imT])
    · rw [oz_f h0, imV]
      have hsc := sc_rel H hy hyb
      by_cases h7 : |val x| < 700
      · rw [ite_eq_left ((aF_lt hx t700).2 h7)]
        have hS : (2 : ℝ) ^ (500 : ℤ) ≤ |Real.sinh (val x)| := by
          rw [Real.abs_sinh]; exact sinh_350 hb
        exact mid_fast m hsc (sh_rel H hx h7.le) hn1 hS (Real.cos_sq_le_one _)
      · rw [ite_eq_right (fun h' => h7 ((aF_lt hx t700).1 h'))]
        refine far_fast m hsc hn1 eta_spec ?_
        have h1 := not_lt.1 h7
        have hx0 : val x ≠ 0 := by rintro h; rw [h, abs_zero] at h1; norm_num at h1
        refine (imT_large _ hx0).trans ?_
        have hS := sinh_700 h1
        have hS1 : (2 : ℝ) ^ (1074 : ℤ) ≤ Real.sinh |val x| ^ 2 := by
          rw [pow_two]
          refine le_trans ?_ (mul_le_mul hS hS (by positivity) (le_trans (by positivity) hS))
          rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
        unfold τ
        rw [zpow_neg, ← one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hS1

/-- The sign of `sin y · cos y`, in the mode `m`. -/
private theorem scE_sign (hy : Fin64 y) (h0 : val y ≠ 0) :
    Fin64 ((scE (gs s) (gc c)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env x y)) ∧
      (val ((scE (gs s) (gc c)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env x y)) < 0 ↔
        Real.sin (2 * val y) < 0) := by
  have e : (scE (gs s) (gc c)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env x y) =
      if decide (aF y < d64 0x3e10000000000000) = true then y
      else ExecFloat.Binary.mul ((gs s).runM m y) ((gc c).runM m y) m := rfl
  rw [e]
  have hne : Real.sin (val y) * Real.cos (val y) ≠ 0 :=
    mul_ne_zero (sin_ne_zero hy h0) (cos_ne_zero hy)
  have key : ∀ w : Binary64, |val w - Real.sin (val y) * Real.cos (val y)| ≤
      1 / 2 * |Real.sin (val y) * Real.cos (val y)| →
      (val w < 0 ↔ Real.sin (2 * val y) < 0) := by
    intro w h
    rw [Real.sin_two_mul]
    exact sign_of_rel hne h
  by_cases h : |val y| < 2 ^ (-30 : ℤ)
  · rw [ite_eq_left ((aF_lt hy m30).2 h)]
    refine ⟨hy, key y ((sin_cos_tiny (h.le.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))⟩
    have := pow_le_pow_left₀ (abs_nonneg _) h.le 2
    rw [sq_abs] at this
    exact (mul_le_mul_of_nonneg_left this zero_le_two).trans (by norm_num)
  · rw [ite_eq_right (fun h' => h ((aF_lt hy m30).1 h'))]
    have hs : Rel ((gs s).runM m y) (Real.sin (val y)) ud := rel_gsin_of hy (H.sin y hy)
    have hc : Rel ((gc c).runM m y) (Real.cos (val y)) ud := cos_rel H hy
    have hud0 : (0 : ℝ) ≤ ud := by rw [ud_eq]; norm_num
    have t := mul_rel hud0 hs.2 hc.2
    have hb : |val ((gs s).runM m y) * val ((gc c).runM m y)| ≤ 2 ^ (1023 : ℤ) := by
      have h1 := abs_sub_abs_le_abs_sub (val ((gs s).runM m y) * val ((gc c).runM m y))
        (Real.sin (val y) * Real.cos (val y))
      have h2 : |Real.sin (val y) * Real.cos (val y)| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one).trans (one_mul _).le
      have h3 := mul_le_mul_of_nonneg_right (show ud + ud + ud * ud ≤ 1 by rw [ud_eq]; norm_num)
        (abs_nonneg (Real.sin (val y) * Real.cos (val y)))
      have h4 : (3 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (2 : ℤ))
        (p_le (by norm_num))
      linarith only [t, h1, h2, h3, h4]
    obtain ⟨f, r⟩ := mulB m hs.1 hc.1 hb
    refine ⟨f, key _ ?_⟩
    have hlo : (2 : ℝ) ^ (-122 : ℤ) ≤ |Real.sin (val y) * Real.cos (val y)| := by
      have h1 : (2 : ℝ) ^ (-61 : ℤ) ≤ |Real.sin (val y)| := by
        rcases sin_lower hy with a | ⟨a, -⟩
        · exact le_trans (by norm_num) a
        · refine le_trans ?_ a
          have b := not_lt.1 h
          have b' : (2 : ℝ) ^ (-61 : ℤ) ≤ 2 ^ (-30 : ℤ) / 2 := by norm_num
          exact b'.trans (div_le_div_of_nonneg_right b (by norm_num))
      rw [abs_mul, show (-122 : ℤ) = -61 + -61 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul h1 (cos_lower64 hy) (by positivity) (abs_nonneg _)
    have hτ : τ ≤ 1 / 8 * |Real.sin (val y) * Real.cos (val y)| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by norm_num))
      unfold τ; norm_num
    have h1 := abs_add_le (val (ExecFloat.Binary.mul ((gs s).runM m y) ((gc c).runM m y) m) -
      val ((gs s).runM m y) * val ((gc c).runM m y))
      (val ((gs s).runM m y) * val ((gc c).runM m y) - Real.sin (val y) * Real.cos (val y))
    rw [sub_add_sub_cancel] at h1
    have h2 : |val ((gs s).runM m y) * val ((gc c).runM m y)| ≤
        2 * |Real.sin (val y) * Real.cos (val y)| := by
      have a := abs_sub_abs_le_abs_sub (val ((gs s).runM m y) * val ((gc c).runM m y))
        (Real.sin (val y) * Real.cos (val y))
      have b := mul_le_mul_of_nonneg_right (show ud + ud + ud * ud ≤ 1 by rw [ud_eq]; norm_num)
        (abs_nonneg (Real.sin (val y) * Real.cos (val y)))
      linarith only [t, a, b]
    have h3 := mul_le_mul_of_nonneg_left h2 hud0
    have h4 : ud * (2 * |Real.sin (val y) * Real.cos (val y)|) +
        (ud + ud + ud * ud) * |Real.sin (val y) * Real.cos (val y)| ≤
        1 / 8 * |Real.sin (val y) * Real.cos (val y)| := by
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (abs_nonneg _)
    have h5 := abs_nonneg (Real.sin (val y) * Real.cos (val y))
    refine h1.trans ((add_le_add r le_rfl).trans ?_)
    refine le_trans (add_le_add (add_le_add h3 le_rfl) t) ?_
    refine le_trans (add_le_add (add_le_add le_rfl hτ) le_rfl) ?_
    generalize |Real.sin (val y) * Real.cos (val y)| = a at h4 h5 ⊢
    nlinarith only [h4, h5]

end

/-! ## The promise -/

section

variable {m : Mode} {s c sh : Fn1D} (H : Faiths m s c sh)
include H

/-- Both parts within 16 ulp where `|y| < 2^1022`. -/
theorem body_close (x y : Binary64) (hx : Fin64 x) (hy : Fin64 y)
    (hyb : |val y| < 2 ^ (1022 : ℤ)) :
    CClose64 (evD m x y (bodyF s c sh)) (Complex.tanh (c64 (x, y))) 4 := by
  have e := (body_split m x y (mainF s c sh) yE (infE (gs s) (gc c)) nanXE).1 hx hy
  show CClose64 (evD m x y (bodyF s c sh)) _ 4
  rw [show evD m x y (bodyF s c sh) = evD m x y (mainF s c sh) from e, c64, tanh_parts]
  by_cases h : decide (aF x < d64 0x4075e00000000000) = true
  · exact main_small H hx hy hyb h
  · exact main_large H hx hy hyb h

/-- The special values, at every argument. -/
theorem body_ends : Ends64 (fun x y => evD m x y (bodyF s c sh)) := by
  have sp := fun x y => body_split m x y (mainF s c sh) yE (infE (gs s) (gc c)) nanXE
  have eb : bodyF s c sh = .ite (isFin64E (v# 1)) (.ite (isFin64E (v# 0)) (mainF s c sh) yE)
      (.ite (isInf64E (v# 1)) (infE (gs s) (gc c)) nanXE) := rfl
  rw [eb]
  have yv : ∀ x y : Binary64, evD m x y yE =
      (if (isZero64E (v# 1)).eval (env x y) = true then x else d64 0x7ff8000000000000,
        (nan64E (v# 0)).eval (env x y)) := fun x y => rfl
  have iv : ∀ x y : Binary64, evD m x y (infE (gs s) (gc c)) =
      (if (isPInf64E (v# 1)).eval (env x y) = true then d64 0x3ff0000000000000
        else d64 0xbff0000000000000,
        if (isZero64E (v# 0)).eval (env x y) = true then y
        else if (isFin64E (v# 0)).eval (env x y) = true then
          (zeroOf64E (scE (gs s) (gc c))).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env x y)
        else d64 0) := fun x y => rfl
  have nv : ∀ x y : Binary64, evD m x y nanXE =
      (d64 0x7ff8000000000000,
        if (isZero64E (v# 0)).eval (env x y) = true then y else d64 0x7ff8000000000000) :=
    fun x y => rfl
  have nanw : NaN64 (d64 0x7ff8000000000000) := by unfold NaN64; decide
  refine ⟨fun x y hx h0 => ?_, fun x y hy h0 => ?_, fun x y hx hy => ?_, fun x y hx => ?_,
    fun x y hx => ?_⟩
  · by_cases hy : Fin64 y
    · have hb : decide (aF x < d64 0x4075e00000000000) = true :=
        (aF_lt hx t350).2 (by rw [h0, abs_zero]; norm_num)
      show (evD m x y _).1 = x
      rw [(sp x y).1 hx hy, run_small m s c sh x y hx hy hb]
      exact oz_t h0
    · show (evD m x y _).1 = x
      rw [(sp x y).2.1 hx hy, yv]
      exact ite_eq_left ((isZero64E_iff (ρ := env x y) (v# 1)).2 ⟨hx, h0⟩)
  · have hz := (isZero64E_iff (ρ := env x y) (v# 0)).2 ⟨hy, h0⟩
    show (evD m x y _).2 = y
    rcases class64 x with hx | hx | hx | hx
    · rw [(sp x y).1 hx hy]
      by_cases h : decide (aF x < d64 0x4075e00000000000) = true
      · rw [run_small m s c sh x y hx hy h]; exact oz_t h0
      · rw [run_large m s c sh x y hx hy h]; exact oz_t h0
    · rw [(sp x y).2.2.1 (.inl hx), iv]; exact ite_eq_left hz
    · rw [(sp x y).2.2.1 (.inr hx), iv]; exact ite_eq_left hz
    · rw [(sp x y).2.2.2 hx, nv]; exact ite_eq_left hz
  · show (val x ≠ 0 → NaN64 (evD m x y _).1) ∧ NaN64 (evD m x y _).2
    rw [(sp x y).2.1 hx hy, yv]
    refine ⟨fun h0 => ?_, nan64E_isNaN (env x y) (v# 0)⟩
    have e : (if (isZero64E (v# 1)).eval (env x y) = true then x
        else d64 0x7ff8000000000000) = d64 0x7ff8000000000000 :=
      ite_eq_right (fun h => h0 ((isZero64E_iff (ρ := env x y) (v# 1)).1 h).2)
    exact (congrArg NaN64 e).mpr nanw
  · show (evD m x y _).1 = _ ∧ (Fin64 y → val y ≠ 0 → (evD m x y _).2 = _) ∧
      (¬ Fin64 y → (evD m x y _).2 = _)
    rw [(sp x y).2.2.1 hx, iv]
    refine ⟨?_, fun hy h0 => ?_, fun hy => ?_⟩
    · dsimp only
      by_cases hp : x = F64.inf64
      · rw [ite_eq_left hp]; exact ite_eq_left ((isPInf64E_iff (env x y) (v# 1)).2 hp)
      · rw [ite_eq_right hp]; exact ite_eq_right (fun h => hp ((isPInf64E_iff (env x y) (v# 1)).1 h))
    · dsimp only
      refine (ite_eq_right (fun h => h0 ((isZero64E_iff (ρ := env x y) (v# 0)).1 h).2)).trans
        ((ite_eq_left ((isFin64E_iff (ρ := env x y) (v# 0)).2 hy)).trans ?_)
      obtain ⟨f, r⟩ := scE_sign H (x := x) hy h0
      have e : (zeroOf64E (scE (gs s) (gc c))).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (env x y) = (zeroOf64E (v# 0)).eval (Env.cons (t := .f64)
            ((scE (gs s) (gc c)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env x y))
            .nil) := rfl
      rw [e]
      exact zeroOf64E_eval _ _ f r
    · dsimp only
      exact (ite_eq_right (fun h => hy ((isZero64E_iff (ρ := env x y) (v# 0)).1 h).1)).trans
        (ite_eq_right (fun h => hy ((isFin64E_iff (ρ := env x y) (v# 0)).1 h)))
  · show NaN64 (evD m x y _).1 ∧ (¬ (Fin64 y ∧ val y = 0) → NaN64 (evD m x y _).2)
    rw [(sp x y).2.2.2 hx, nv]
    refine ⟨nanw, fun h => ?_⟩
    have e : (if (isZero64E (v# 0)).eval (env x y) = true then y else d64 0x7ff8000000000000) =
        d64 0x7ff8000000000000 :=
      ite_eq_right (fun h' => h ((isZero64E_iff (ρ := env x y) (v# 0)).1 h'))
    exact (congrArg NaN64 e).mpr nanw

end

/-! ## The programs -/

/-- A choice between two programs that keep the special values keeps them. -/
private theorem ends_ite {f g : Binary64 → Binary64 → Binary64 × Binary64} (hf : Ends64 f)
    (hg : Ends64 g) (p : Binary64 → Binary64 → Prop) [∀ x y, Decidable (p x y)] :
    Ends64 (fun x y => if p x y then f x y else g x y) := by
  have k : ∀ x y, (if p x y then f x y else g x y) = f x y ∨
      (if p x y then f x y else g x y) = g x y := fun x y => by
    by_cases h : p x y
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  refine ⟨fun x y a b => ?_, fun x y a b => ?_, fun x y a b => ?_, fun x y a => ?_,
    fun x y a => ?_⟩ <;> dsimp only <;> rcases k x y with h | h <;> rw [h]
  exacts [f1 x y a b, g1 x y a b, f2 x y a b, g2 x y a b, f3 x y a b, g3 x y a b,
    f4 x y a, g4 x y a, f5 x y a, g5 x y a]

/-- `|y| < 2^1022`, so that `2y` is finite, by the word. -/
def smallYE : Exp [.f64, .f64] .bool := .ult (mag64 (v# 0)) (.word 0x7fd0000000000000#64)

/-- `ctanh` in a directed mode, `|y| < 2^1022` or `y` not finite (`Mathri.Complex.Guard.huge`). -/
def alt (R : RealsM) : Fn2DI := ⟨"mathri_ctanh_pe4_any", bodyF R.sin R.cos R.sinh⟩

variable (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (sh : Sinh.CertifiedSinhCR)
  (ch : Sinh.CertifiedCoshCR) (R : RealsM)

/-- The program of round-to-nearest: the fast one where `2y` is finite, else that of
`Mathri.Complex.Tanh.F64.PE4.Fn`. -/
def fastFn : Fn2DI := ⟨"mathri_ctanh_pe4",
  .ite (.expect smallYE true) (bodyF R.sinN R.cosN R.sinhN)
    (.note (.rem "|y| >= 2^1022, where sin 2y would overflow, or y is not finite") <|
      .call (ps := [.f64, .f64]) (params := ["x", "y"]) "mathri_ctanh_scaled" .dontCare
        (PE4.fn s c sh ch).body (.tcons (v# 1) (.tcons (v# 0) .tnil)))⟩

private theorem smallY_iff (x y : Binary64) :
    (Exp.expect smallYE true : Exp [.f64, .f64] .bool).eval (env x y) = true →
      Fin64 y ∧ |val y| < 2 ^ (1022 : ℤ) := by
  intro h
  change decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&&
    0x7fffffffffffffff#64).toNat < (0x7fd0000000000000#64).toNat) = true at h
  rw [decide_eq_true_iff, F64.word64_abs_toNat] at h
  have e : (0x7fd0000000000000#64).toNat = 0x7fd0000000000000 := rfl
  rw [e] at h
  have hf : Fin64 y := (F64.fin_iff_word64 y).2 (by omega)
  refine ⟨hf, ?_⟩
  have w : F64.wordAbs 0x7fd0000000000000 = 2 ^ (1022 : ℤ) := by
    rw [show (1022 : ℤ) = (1022 : ℕ) by norm_num, zpow_natCast]
    unfold F64.wordAbs
    norm_num
  exact w ▸ (F64.word_cmp hf (c := 0x7fd0000000000000) (by norm_num)).1 h

private theorem fast_run (x y : Binary64) : (fastFn s c sh ch R).run x y =
    if (Exp.expect smallYE true : Exp [.f64, .f64] .bool).eval (env x y) = true
    then evD .nearest x y (bodyF R.sinN R.cosN R.sinhN) else (PE4.fn s c sh ch).run x y := by
  have e : (PE4.fn s c sh ch).run x y = evD .nearest x y
      (.note (.rem "|y| >= 2^1022, where sin 2y would overflow, or y is not finite") <|
        .call (ps := [.f64, .f64]) (params := ["x", "y"]) "mathri_ctanh_scaled" .dontCare
          (PE4.fn s c sh ch).body (.tcons (v# 1) (.tcons (v# 0) .tnil))) := by
    rw [← Fn2DI.runM_nearest]
    rfl
  rw [e, ← Fn2DI.runM_nearest]
  exact Sinh.ite_evD .nearest x y _ _ _ rfl

private theorem faithsN : Faiths .nearest R.sinN R.cosN R.sinhN :=
  ⟨fun x hx => R.sinN_ok x hx trivial, fun x hx => R.cosN_ok x hx trivial, R.sinhN_ok⟩

/-- **`mathri_ctanh_pe4`**: each part within 16 ulp, and the special values. -/
theorem fast_spec : Spec64 (fastFn s c sh ch R).run 4 := by
  have H := faithsN R
  have old := PE4.fn_spec s c sh ch
  have bn := body_ends H
  refine ⟨fun x y hx hy => ?_, ?_⟩
  · rw [fast_run]
    split_ifs with h
    · exact body_close H x y hx hy (smallY_iff x y h).2
    · exact old.1 x y hx hy
  · have e : (fastFn s c sh ch R).run = fun x y =>
        if (Exp.expect smallYE true : Exp [.f64, .f64] .bool).eval (env x y) = true
        then evD .nearest x y (bodyF R.sinN R.cosN R.sinhN) else (PE4.fn s c sh ch).run x y := by
      funext x y; exact fast_run s c sh ch R x y
    rw [e]
    exact ends_ite bn old.2 _

/-- `mathri_ctanh_pe4`. -/
def fastImpl : CImpl ctanh := ⟨fastFn s c sh ch R, 4,
  "Mathri.Complex.Tanh.F64.PE4.fast_spec", fast_spec s c sh ch R⟩

open Classical in
/-- **The program of the directed modes**, and `g`, a program keeping the promise, where
`2^1022 ≤ |y| < ∞`. -/
theorem alt_sound {m : Mode} (hm : m.Dir) {g : Binary64 → Binary64 → Binary64 × Binary64}
    (hg : Spec64 g 4) : Spec64 (fun x y => if (Guard.huge true).holds x y then g x y
      else (alt R).runM m x y) 4 := by
  have H : Faiths m R.sin R.cos R.sinh :=
    ⟨fun x hx => R.sin_ok m hm x hx trivial, fun x hx => R.cos_ok m hm x hx trivial,
      fun x hx hv => R.sinh_ok m hm x hx hv⟩
  have e : ∀ x y, (alt R).runM m x y = evD m x y (bodyF R.sin R.cos R.sinh) := fun _ _ => rfl
  refine ⟨fun x y hx hy => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hg.1 x y hx hy
    · rw [e]; exact body_close H x y hx hy (Guard.huge_out_y hy h)
  · have eb : (fun x y => if (Guard.huge true).holds x y then g x y else (alt R).runM m x y) =
        fun x y => if (Guard.huge true).holds x y then g x y
          else evD m x y (bodyF R.sin R.cos R.sinh) := by
      funext x y; rw [e]
    rw [eb]
    exact ends_ite hg.2 (body_ends H) _

end Mathri.Complex.Tanh.F64.PE4
