/-
`csqrtf_pe0` for the directed modes: the parts of round-to-nearest without `hypot`, in the caller's
mode. In binary64 `x²` and `y²` are exact and nothing overflows or underflows, so a plain square root
of their sum is within a few `2^-52`, relatively; the parts are rounded to binary32 by
`Mathri.Complex.Near32`.
-/
module

public import Mathri.Complex.Sqrt.F32.PE0.Fn
public import Mathri.Complex.Near32
public import Mathri.Complex.RelM
public import Mathri.Complex.Sqrt.Parts64
public import Mathri.IR.ModeIn
import Mathri.Complex.NonFinite
import Mathri.Complex.Sinh.F32.Core
import Mathri.F32.Bits
import Mathri.F64.Exact
import Mathri.F64.ModeDiv

@[expose] public section

set_option exponentiation.threshold 1100

namespace Mathri.Complex.Sqrt

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF zero64)

/-! ## The program -/

/-- Both parts for finite `x = v# 1` and `y = v# 0`. -/
def mainA32 : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "The squares are exact in binary64, and their sum neither overflows nor underflows.") <|
  .let_ "ax" (abs64E (.ext (v# 1)))
  (.let_ "ay" (abs64E (.ext (v# 1)))
  (.let_ "h" (.sqrt64 (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0))))
  (.note (.rem "t = sqrt((h + |x|) / 2) is the larger part, |y| / (2t) the other") <|
  .let_ "t" (.sqrt64 (.mul64 (.add64 (v# 0) (v# 2)) (.f64 0x3fe0000000000000)))
  (.let_ "o" (abs64E (.div64 (v# 2) (dblE (v# 0))))
  (.let_ "d" dirE
  (.note (.rem "x < 0 exchanges the parts; the imaginary part takes the sign of y") <|
  pairE
    (near32E (v# 0) (.ite (.lt64 (.ext (v# 7)) (.f64 0)) (v# 1) (v# 2)))
    (near32E (v# 0) (sgXE (v# 6) (.ite (.lt64 (.ext (v# 7)) (.f64 0)) (v# 2) (v# 1))))))))))

def csqrtfAlt : Fn2I where
  name := "mathri_csqrtf_pe0_any"
  body := .ite (bothFinE (v# 1) (v# 0)) mainA32
    (.call (ps := [.f32, .f32]) (params := ["x", "y"])
      "mathri_csqrtf_special_any" .cold F32.PE0.specialE
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-! ## The values -/

private abbrev env0 (x y : Binary32) : Env [.f32, .f32] := .cons y (.cons x .nil)

/-- `2t`, or 1 for `t = 0`, in the mode. -/
noncomputable def dblM (m : Mode) (T : Binary64) : Binary64 :=
  if decide (zero64 < T) then ExecFloat.Binary.add T T m
  else ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- The larger part. -/
noncomputable def tM (m : Mode) (A B : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (ExecFloat.Binary.mul (ExecFloat.Binary.add (ExecFloat.Binary.sqrt
    (ExecFloat.Binary.add (ExecFloat.Binary.mul A A m) (ExecFloat.Binary.mul B B m) m) m) A m)
    (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) m) m

/-- The smaller part. -/
noncomputable def oM (m : Mode) (B T : Binary64) : Binary64 :=
  abs64F (ExecFloat.Binary.div B (dblM m T) m)

/-- The two parts before the rounding to binary32. -/
noncomputable def partsM (m : Mode) (X Y : Binary64) : Binary64 × Binary64 :=
  let T := tM m (abs64F X) (abs64F Y)
  let O := oM m (abs64F Y) T
  (if decide (X < zero64) then O else T, if decide (X < zero64) then T else O)

private theorem main_ev (m : Mode) (x y : Binary32) :
    mainA32.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env0 x y) =
    (near32M m (dirM m) (partsM m (F64.extM m x) (F64.extM m y)).1,
     near32M m (dirM m) (sgX y (partsM m (F64.extM m x) (F64.extM m y)).2), ()) := by
  have sg : ∀ (ρ : Env [.f64, .f64, .f64, .f64, .f64, .f64, .f32, .f32])
      (b : Exp _ .f64), (sgXE (v# 6) b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      sgX (ρ.get (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ b => by
    show (if (isNegE (v# 6)).eval ρ = true then _ else _) = _
    rw [isNegE_eq]; rfl
  unfold mainA32 pairE partsM
  simp only [Exp.evalM, near32E_evalM m _ rfl, dirE_evalM, sg]
  rfl

private theorem run_fin {m : Mode} {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    csqrtfAlt.runM m x y =
      (near32M m (dirM m) (partsM m (extF x) (extF y)).1,
       near32M m (dirM m) (sgX y (partsM m (extF x) (extF y)).2)) := by
  have c : (bothFinE (v# 1) (v# 0)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env0 x y)
      = true := (bothFinE_iff (v# 1) (v# 0) (env0 x y)).2 ⟨hx, hy⟩
  have e : csqrtfAlt.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env0 x y) =
      mainA32.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env0 x y) := ite_eq_left c
  rw [F64.extM_eq m hx |>.symm, F64.extM_eq m hy |>.symm]
  unfold Fn2I.runM
  dsimp only
  rw [e, main_ev]

private theorem specialE_evalM {m : Mode} {x y : Binary32} (hf : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    F32.PE0.specialE.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env0 x y) =
      F32.PE0.specialE.eval (env0 x y) := by
  have sb : ∀ a b : Binary32, ¬ F32.Fin32 a ∨ ¬ F32.Fin32 b →
      ExecFloat.Binary.sub a b m = a - b := fun a b h => by
    by_cases ha : F32.Fin32 a
    · exact sub32_nf' m a b (h.resolve_left (not_not_intro ha))
    · exact sub32_nf m a b ha
  have fy : ¬ (isFinE (Γ := [.f32, .f32]) (v# 0)).eval (env0 x y) = true → ¬ F32.Fin32 y :=
    mt (isFinE_iff (env0 x y) (v# 0)).2
  unfold F32.PE0.specialE
  refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => ?_) fun _ =>
    ite_congr rfl (fun _ => ?_) fun _ => ?_
  · refine congrArg (fun a => (x, a, ())) (ite_congr rfl (fun _ => rfl) fun h => ?_)
    exact sb y y (.inl (fy h))
  · refine congrArg₂ (fun a b => (a, b, ())) (ite_congr rfl (fun _ => rfl) fun h => ?_) rfl
    exact sb y y (.inl (fy h))
  · have h : ExecFloat.Binary.sub x y m = x - y := sb x y (not_and_or.1 hf)
    exact congrArg₂ (fun a b => (a, b, ())) h h

private theorem run_special {m : Mode} {x y : Binary32} (hf : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    csqrtfAlt.runM m x y = ((F32.PE0.specialE.eval (env0 x y)).1,
      (F32.PE0.specialE.eval (env0 x y)).2.1) := by
  have c : (bothFinE (v# 1) (v# 0)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env0 x y)
      ≠ true := fun h => hf ((bothFinE_iff (v# 1) (v# 0) (env0 x y)).1 h)
  have e : csqrtfAlt.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env0 x y) =
      F32.PE0.specialE.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env0 x y) :=
    ite_eq_right c
  unfold Fn2I.runM
  dsimp only
  rw [e, specialE_evalM hf]

/-! ## The errors -/

private theorem rng_of {v : ℝ} (h : v = 0 ∨ (2 : ℝ) ^ (-600 : ℤ) ≤ |v|) (hi : |v| ≤ 2 ^ (600 : ℤ)) :
    Rng v :=
  h.imp id fun h => ⟨(zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h,
    hi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))⟩

private theorem sq_rng {x : ℝ} (lo : x = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ |x|)
    (hi : |x| ≤ 2 ^ (128 : ℤ)) : Rng (x * x) := by
  have h2 : |x * x| ≤ 2 ^ (600 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul hi hi (abs_nonneg _) (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine rng_of (lo.imp (fun h => by rw [h, mul_zero]) fun h => ?_) h2
  rw [abs_mul]
  refine le_trans ?_ (mul_le_mul h h (by positivity) (abs_nonneg _))
  rw [← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The ranges of the intermediate values of the larger part. -/
private theorem ranges {a b : ℝ} (a0 : 0 ≤ a) (lo : a = 0 ∧ b = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ max a b)
    (ha : a ≤ 2 ^ (128 : ℤ)) (hb : b ≤ 2 ^ (128 : ℤ)) (b0 : 0 ≤ b) :
    Rng (a * a + b * b) ∧ Rng (Hypot.norm a b) ∧ Rng (Hypot.norm a b + a) ∧
      Rng ((Hypot.norm a b + a) * (1 / 2)) ∧ Rng (√((Hypot.norm a b + a) * (1 / 2))) := by
  have n0 : 0 ≤ Hypot.norm a b := Real.sqrt_nonneg _
  have n1 : a ≤ Hypot.norm a b := (le_abs_self _).trans (abs_le_norm a b)
  have n2 : b ≤ Hypot.norm a b := (le_abs_self _).trans (abs_le_norm' a b)
  have n3 := norm_le_add a b
  rw [abs_of_nonneg a0, abs_of_nonneg b0] at n3
  have e129 : (2 : ℝ) ^ (128 : ℤ) + 2 ^ (128 : ℤ) = 2 ^ (129 : ℤ) := by norm_num
  have n4 : Hypot.norm a b ≤ 2 ^ (129 : ℤ) := by linarith only [n3, ha, hb, e129]
  have nsq : Hypot.norm a b * Hypot.norm a b = a * a + b * b := by
    unfold Hypot.norm
    rw [Real.mul_self_sqrt (by positivity)]; ring
  rcases lo with ⟨ea, eb⟩ | lo
  · have : Hypot.norm a b = 0 := by rw [ea, eb]; unfold Hypot.norm; simp
    rw [this, ea, eb]
    simp [Rng]
  have m149 : (2 : ℝ) ^ (-149 : ℤ) ≤ Hypot.norm a b := lo.trans (max_le n1 n2)
  have big : ∀ v : ℝ, (2 : ℝ) ^ (-300 : ℤ) ≤ v → v ≤ 2 ^ (300 : ℤ) → Rng v := fun v l h => by
    have v0 : 0 ≤ v := le_trans (by positivity) l
    refine rng_of (.inr ?_) ?_ <;> rw [abs_of_nonneg v0]
    · exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans l
    · exact h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have e298 : (2 : ℝ) ^ (-300 : ℤ) ≤ 2 ^ (-149 : ℤ) * 2 ^ (-149 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e150 : (2 : ℝ) ^ (-300 : ℤ) ≤ 2 ^ (-149 : ℤ) * (1 / 2) := by
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e130 : (2 : ℝ) ^ (129 : ℤ) + 2 ^ (128 : ℤ) ≤ 2 ^ (300 : ℤ) := by
    refine le_trans (b := 2 ^ (130 : ℤ)) (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have m2 := mul_le_mul m149 m149 (by positivity) n0
  have m3 := mul_le_mul n4 n4 n0 (by positivity)
  have e258 : (2 : ℝ) ^ (129 : ℤ) * 2 ^ (129 : ℤ) ≤ 2 ^ (300 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h4 : (2 : ℝ) ^ (-149 : ℤ) * (1 / 2) ≤ (Hypot.norm a b + a) * (1 / 2) :=
    mul_le_mul_of_nonneg_right (m149.trans (le_add_of_nonneg_right a0)) (by norm_num)
  have h5 : (Hypot.norm a b + a) * (1 / 2) ≤ 2 ^ (129 : ℤ) + 2 ^ (128 : ℤ) :=
    (mul_le_of_le_one_right (add_nonneg n0 a0) (by norm_num)).trans (add_le_add n4 ha)
  have nn : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ (300 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨big _ ?_ ?_, big _ ?_ ?_, big _ ?_ ?_, big _ ?_ ?_, big _ ?_ ?_⟩
  · rw [← nsq]; exact e298.trans m2
  · rw [← nsq]; exact m3.trans e258
  · exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans m149
  · exact n4.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  · exact ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans m149).trans (le_add_of_nonneg_right a0)
  · exact (add_le_add n4 ha).trans e130
  · exact e150.trans h4
  · exact h5.trans e130
  · refine Real.le_sqrt_of_sq_le ?_
    refine le_trans ?_ (e150.trans h4)
    rw [← zpow_natCast, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · refine (Real.sqrt_le_left (by positivity)).2 (h5.trans (e130.trans ?_))
    rw [← zpow_natCast, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem half_spec : Rel (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) (1 / 2) 0 := by
  have h := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  refine ⟨h.1, ?_⟩
  rw [h.2]; norm_num

private theorem abs_rel {w : Binary64} {v k : ℝ} (h : Rel w v k) (hv : 0 ≤ v) :
    Rel (abs64F w) v k := by
  obtain ⟨f, e⟩ := abs64F_spec h.1
  refine ⟨f, ?_⟩
  rw [e]
  have := abs_abs_sub_abs_le_abs_sub (val w) v
  rw [abs_of_nonneg hv] at this ⊢
  have h2 := h.2
  rw [abs_of_nonneg hv] at h2
  exact this.trans h2

/-- Both parts within `32·2^-52`, relatively. -/
private theorem parts_rel (m : Mode) {X Y : Binary64} {x y : ℝ} (hX : Fin64 X) (ex : val X = x)
    (hY : Fin64 Y) (ey : val Y = y) (lx : x = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ |x|)
    (ly : y = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ |y|) (hx : |x| ≤ 2 ^ (128 : ℤ))
    (hy : |y| ≤ 2 ^ (128 : ℤ)) :
    Rel (tM m (abs64F X) (abs64F Y)) (sqBig x y) (32 * ud) ∧
      Rel (oM m (abs64F Y) (tM m (abs64F X) (abs64F Y))) (sqOth x y) (32 * ud) := by
  have udv : ud = 1 / 4503599627370496 := ud_eq
  have A : Rel (abs64F X) |x| 0 := by
    obtain ⟨f, v⟩ := abs64F_spec hX
    exact ⟨f, by rw [v, ex]; simp⟩
  have B : Rel (abs64F Y) |y| 0 := by
    obtain ⟨f, v⟩ := abs64F_spec hY
    exact ⟨f, by rw [v, ey]; simp⟩
  have lab : |x| = 0 ∧ |y| = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ max |x| |y| := by
    rcases lx with h | h
    · rcases ly with h' | h'
      · exact .inl ⟨by rw [h, abs_zero], by rw [h', abs_zero]⟩
      · exact .inr (h'.trans (le_max_right _ _))
    · exact .inr (h.trans (le_max_left _ _))
  obtain ⟨r1, r2, r3, r4, r5⟩ := ranges (abs_nonneg x) lab hx hy (abs_nonneg y)
  have sqx : Rng (|x| * |x|) := by
    rw [abs_mul_abs_self]; exact sq_rng lx hx
  have sqy : Rng (|y| * |y|) := by
    rw [abs_mul_abs_self]; exact sq_rng ly hy
  have X2 := relM_mul' m A A le_rfl (by norm_num) sqx
  have Y2 := relM_mul' m B B le_rfl (by norm_num) sqy
  have S := relM_add m (X2.mono (l := 2 * ud) (by rw [udv]; norm_num))
    (Y2.mono (l := 2 * ud) (by rw [udv]; norm_num)) (mul_self_nonneg _) (mul_self_nonneg _)
    (by rw [udv]; norm_num) r1
  have en : √(|x| * |x| + |y| * |y|) = Hypot.norm |x| |y| := by
    unfold Hypot.norm; rw [sq, sq]
  have H := relM_sqrt m S (by positivity) (by rw [udv]; norm_num) (by rw [en]; exact r2)
  rw [en] at H
  have W := relM_add m H (A.mono (l := 2 * ud + 2 * ud + 2 * ud) (by rw [udv]; norm_num))
    (Real.sqrt_nonneg _) (abs_nonneg _) (by rw [udv]; norm_num) r3
  have W2 := relM_mul' m W half_spec (by rw [udv]; norm_num) (by rw [udv]; norm_num) r4
  have T := relM_sqrt m W2 (by
    have := Real.sqrt_nonneg (|x| ^ 2 + |y| ^ 2)
    have := abs_nonneg x
    unfold Hypot.norm; positivity) (by rw [udv]; norm_num) r5
  have eB : √((Hypot.norm |x| |y| + |x|) * (1 / 2)) = sqBig x y := by
    unfold sqBig Hypot.norm; rw [sq_abs, sq_abs, mul_one_div]
  rw [eB] at T
  have T' : Rel (tM m (abs64F X) (abs64F Y)) (sqBig x y) (16 * ud) :=
    T.mono (by rw [udv]; norm_num)
  refine ⟨T'.mono (by rw [udv]; norm_num), ?_⟩
  set t := tM m (abs64F X) (abs64F Y)
  have B0 := sqBig_nonneg x y
  have z0 := F64.zero64_spec
  have ovf : sqBig x y ≤ 2 ^ (129 : ℤ) := by
    rw [← eB]
    have n3 := norm_le_add |x| |y|
    rw [abs_abs, abs_abs] at n3
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have e : (2 : ℝ) ^ (128 : ℤ) * 2 ≤ (2 ^ (129 : ℤ)) ^ 2 := by norm_num
    linarith only [n3, hx, hy, e, abs_nonneg x, abs_nonneg y]
  by_cases h : zero64 < t
  · have tp : 0 < val t := by
      have := (F64.lt_iff z0.1 T'.1).1 h
      rwa [z0.2] at this
    have Bp : 0 < sqBig x y := by
      refine lt_of_le_of_ne B0 fun h0 => ?_
      have := T'.2
      rw [← h0, sub_zero, abs_zero, mul_zero] at this
      exact absurd (abs_nonpos_iff.1 this) tp.ne'
    have rD : Rng (sqBig x y + sqBig x y) := by
      rcases r5 with h0 | ⟨lo, -⟩
      · rw [eB] at h0; exact absurd h0 Bp.ne'
      rw [eB, abs_of_pos Bp] at lo
      refine .inr ?_
      rw [abs_of_pos (add_pos Bp Bp)]
      refine ⟨lo.trans (le_add_of_nonneg_right Bp.le), (add_le_add ovf ovf).trans ?_⟩
      exact le_trans (b := 2 ^ (130 : ℤ)) (by norm_num)
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have D := relM_add m T' T' B0 B0 (by rw [udv]; norm_num) rD
    have ed : dblM m t = ExecFloat.Binary.add t t m := by
      unfold dblM; rw [ite_eq_left (decide_eq_true h)]
    have q : Rng (|y| / (sqBig x y + sqBig x y)) := by
      have le1 : |y| / (sqBig x y + sqBig x y) ≤ sqBig x y := by
        have := sqOth_le x y
        unfold sqOth at this; exact this
      have nn : 0 ≤ |y| / (sqBig x y + sqBig x y) := div_nonneg (abs_nonneg _) (by positivity)
      rcases ly with h0 | h0
      · left; rw [h0, abs_zero, zero_div]
      refine rng_of (.inr ?_) ?_ <;> rw [abs_of_nonneg nn]
      · rw [le_div_iff₀ (add_pos Bp Bp)]
        refine le_trans ?_ h0
        have e : (2 : ℝ) ^ (-600 : ℤ) * (2 ^ (129 : ℤ) + 2 ^ (129 : ℤ)) ≤ 2 ^ (-149 : ℤ) := by
          norm_num
        exact (mul_le_mul_of_nonneg_left (add_le_add ovf ovf) (by positivity)).trans e
      · exact le1.trans (ovf.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have Q := relM_div m (B.mono (l := 0) le_rfl) D (add_pos Bp Bp).ne' (by rw [udv]; norm_num)
      (by rw [udv]; norm_num) q
    unfold oM sqOth
    rw [ed]
    exact abs_rel (Q.mono (by rw [udv]; norm_num))
      (div_nonneg (abs_nonneg _) (by positivity))
  · have tv : val t ≤ 0 := by
      have := mt (F64.lt_iff z0.1 T'.1).2 h
      rw [z0.2] at this
      exact not_lt.1 this
    have B00 : sqBig x y = 0 := by
      have h1 := (abs_le.1 T'.2).1
      rw [abs_of_nonneg B0] at h1
      have h2 : 16 * ud * sqBig x y ≤ 1 / 2 * sqBig x y :=
        mul_le_mul_of_nonneg_right (by rw [udv]; norm_num) B0
      generalize 16 * ud * sqBig x y = q at h1 h2
      exact le_antisymm (by linarith only [h1, h2, tv]) B0
    have y0 : y = 0 := (sqBig_eq_zero B00).2
    have ed : dblM m t = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
      unfold dblM; rw [ite_eq_right (by simpa using h)]
    obtain ⟨o1, o2⟩ := F64.wOne64_spec
    have b0 : val (abs64F Y) = 0 := by
      rw [(abs64F_spec hY).2, ey, y0, abs_zero]
    obtain ⟨f, v⟩ := F64.divM_zero m B.1 o1 b0 (by rw [o2]; exact one_ne_zero)
    unfold oM sqOth
    rw [ed, B00, y0, abs_zero, zero_div]
    have v' : val (ExecFloat.Binary.div (abs64F Y)
        (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m) = 0 := v
    exact abs_rel ⟨f, by rw [v']; simp⟩ le_rfl

/-! ## The certified program -/

private theorem bounds32 {a : Binary32} (ha : F32.Fin32 a) :
    (F32.val a = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val a|) ∧ |F32.val a| ≤ 2 ^ (128 : ℤ) := by
  refine ⟨?_, (F32.abs_val_lt a ha).le⟩
  by_cases h : F32.val a = 0
  · exact .inl h
  · exact .inr (Sinh.min32 ha h)

private theorem parts32 (m : Mode) {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Rel (partsM m (extF x) (extF y)).1 (sqRe (F32.val x) (F32.val y)) (32 * ud) ∧
      Rel (partsM m (extF x) (extF y)).2 (sqIm (F32.val x) (F32.val y)) (32 * ud) := by
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  obtain ⟨fy, vy⟩ := F64.ext_spec hy
  obtain ⟨lx, bx⟩ := bounds32 hx
  obtain ⟨ly, b_y⟩ := bounds32 hy
  obtain ⟨h1, h2⟩ := parts_rel m fx vx fy vy lx ly bx b_y
  have z0 := F64.zero64_spec
  have l := F64.lt_iff fx z0.1
  rw [z0.2, vx] at l
  unfold partsM sqRe sqIm
  by_cases h : F32.val x < 0
  · have d : decide (extF x < zero64) = true := decide_eq_true (l.2 h)
    simp only [d, ite_true, ite_eq_left h]
    exact ⟨h2, h1⟩
  · have d : decide (extF x < zero64) = false := decide_eq_false fun c => h (l.1 c)
    simp only [d, Bool.false_eq_true, ite_false, ite_eq_right h]
    exact ⟨h1, h2⟩

/-- The range `near32` asks of a part. -/
private theorem part_range {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    (sqBig (F32.val x) (F32.val y) = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ |sqBig (F32.val x) (F32.val y)|) ∧
      (sqOth (F32.val x) (F32.val y) = 0 ∨
        (2 : ℝ) ^ (-300 : ℤ) ≤ |sqOth (F32.val x) (F32.val y)|) := by
  obtain ⟨lx, bx⟩ := bounds32 hx
  obtain ⟨ly, b_y⟩ := bounds32 hy
  set a := F32.val x
  set b := F32.val y
  have B0 := sqBig_nonneg a b
  have n1 := abs_le_norm a b
  have n2 := abs_le_norm' a b
  have big : ¬ (a = 0 ∧ b = 0) → (2 : ℝ) ^ (-75 : ℤ) ≤ sqBig a b := fun h => by
    have nlo : (2 : ℝ) ^ (-149 : ℤ) ≤ Hypot.norm a b := by
      by_cases ha : a = 0
      · exact (ly.resolve_left fun hb => h ⟨ha, hb⟩).trans n2
      · exact (lx.resolve_left ha).trans n1
    refine Real.le_sqrt_of_sq_le ?_
    have e : ((2 : ℝ) ^ (-75 : ℤ)) ^ 2 = 2 ^ (-149 : ℤ) / 2 := by norm_num
    rw [e]
    exact div_le_div_of_nonneg_right (nlo.trans (le_add_of_nonneg_right (abs_nonneg _)))
      (by norm_num)
  by_cases h : a = 0 ∧ b = 0
  · have : sqBig a b = 0 := by rw [h.1, h.2]; unfold sqBig Hypot.norm; simp
    exact ⟨.inl this, .inl (by unfold sqOth; rw [h.2, abs_zero, zero_div])⟩
  have Blo := big h
  have Bp : 0 < sqBig a b := lt_of_lt_of_le (by positivity) Blo
  refine ⟨.inr ?_, ?_⟩
  · rw [abs_of_pos Bp]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans Blo
  rcases ly with h0 | h0
  · left; unfold sqOth; rw [h0, abs_zero, zero_div]
  right
  have nn : 0 ≤ sqOth a b := sqOth_nonneg a b
  have ovf : sqBig a b ≤ 2 ^ (129 : ℤ) := by
    have n3 := norm_le_add a b
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have e : (2 : ℝ) ^ (128 : ℤ) * 2 ≤ (2 ^ (129 : ℤ)) ^ 2 := by norm_num
    linarith only [n3, bx, b_y, e, abs_nonneg a, abs_nonneg b]
  rw [abs_of_nonneg nn]
  unfold sqOth
  rw [le_div_iff₀ (add_pos Bp Bp)]
  refine le_trans ?_ h0
  have e : (2 : ℝ) ^ (-300 : ℤ) * (2 ^ (129 : ℤ) + 2 ^ (129 : ℤ)) ≤ 2 ^ (-149 : ℤ) := by norm_num
  exact (mul_le_mul_of_nonneg_left (add_le_add ovf ovf) (by positivity)).trans e

private theorem near_sg {m : Mode} (hm : m.Dir) {w : Binary64} {v : ℝ} (hw : Rel w v (32 * ud))
    (hv : v = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ |v|) (y : Binary32) :
    Close32 (near32M m (dirM m) (sgX y w)) (if neg32 y then -v else v) 0 := by
  have h : Rel w v (2 ^ (-47 : ℤ)) := hw.mono (by rw [ud_eq]; norm_num)
  have hv' : v = 0 ∨ (2 : ℝ) ^ (-500 : ℤ) ≤ |v| :=
    hv.imp id fun h => (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h
  unfold sgX
  split_ifs
  · exact near32_close hm h.neg (hv'.imp (fun h => by rw [h, neg_zero]) fun h => by rwa [abs_neg])
  · exact near32_close hm h hv'

private theorem alt_close {m : Mode} (hm : m.Dir) {x y : Binary32} (hx : F32.Fin32 x)
    (hy : F32.Fin32 y) :
    CClose32 (csqrtfAlt.runM m x y) (sideIm (csqrtC (c32 (x, y))) (F32.val y) (neg32 y)) 0 := by
  obtain ⟨h1, h2⟩ := parts32 m hx hy
  obtain ⟨r1, r2⟩ := part_range hx hy
  have q1 : sqRe (F32.val x) (F32.val y) = 0 ∨
      (2 : ℝ) ^ (-300 : ℤ) ≤ |sqRe (F32.val x) (F32.val y)| := by
    unfold sqRe; split_ifs <;> assumption
  have q2 : sqIm (F32.val x) (F32.val y) = 0 ∨
      (2 : ℝ) ^ (-300 : ℤ) ≤ |sqIm (F32.val x) (F32.val y)| := by
    unfold sqIm; split_ifs <;> assumption
  obtain ⟨n1, n2⟩ := neg32_val hy
  obtain ⟨s1, s2⟩ := sideIm_eq (w := csqrtC (c32 (x, y))) (fun h => csqrtC_im_nonneg h.le)
    csqrtC_im_nonpos n1 n2
  rw [run_fin hx hy]
  unfold CClose32
  rw [s1, s2]
  unfold c32
  rw [csqrtC_re, csqrtC_abs_im]
  exact ⟨near32_close hm (h1.mono (by rw [ud_eq]; norm_num)) (q1.imp id fun h =>
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h), near_sg hm h2 q2 y⟩

private theorem near_zero {m : Mode} (hm : m.Dir) : near32M m (dirM m) zero64 = F32.zero32 := by
  rw [show (zero64 : Binary64) = ExecFloat.Binary.ofNatBits 0 from rfl, (near32_zero hm).1]; rfl

private theorem near_sg_zero {m : Mode} (hm : m.Dir) {y : Binary32} (hy : F32.Fin32 y)
    (h0 : F32.val y = 0) : near32M m (dirM m) (sgX y zero64) = y := by
  have z := near32_zero hm
  rcases eq_zero32' hy h0 with rfl | rfl
  · rw [show sgX F32.zero32 zero64 = ExecFloat.Binary.ofNatBits 0 by decide, z.1]; rfl
  · rw [show sgX (-F32.zero32) zero64 = ExecFloat.Binary.ofNatBits 0x8000000000000000 by decide,
      z.2]
    decide

private theorem abs_zero_of {a : Binary32} (ha : F32.Fin32 a) (h : F32.val a = 0) :
    abs64F (extF a) = zero64 := by
  obtain ⟨f, v⟩ := F64.ext_spec ha
  obtain ⟨g, w⟩ := abs64F_spec f
  exact (abs64F_pz _).zero g (by rw [w, v, h, abs_zero])

private theorem alt_zero {m : Mode} (hm : m.Dir) {x y : Binary32} (hx : F32.Fin32 x)
    (hy : F32.Fin32 y) (h0 : F32.val y = 0) :
    (0 ≤ F32.val x → (csqrtfAlt.runM m x y).2 = y) ∧
      (F32.val x ≤ 0 → (csqrtfAlt.runM m x y).1 = F32.zero32) := by
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  have z0 := F64.zero64_spec
  have l := F64.lt_iff fx z0.1
  rw [z0.2, vx] at l
  have ay := abs_zero_of hy h0
  have oz : ∀ T, oM m zero64 T = zero64 → oM m (abs64F (extF y)) T = zero64 := fun T h => by
    rw [ay]; exact h
  -- the smaller part is `+0`
  have o0 : oM m (abs64F (extF y)) (tM m (abs64F (extF x)) (abs64F (extF y))) = zero64 := by
    have h1 := (parts32 m hx hy).1
    have h2 := (parts32 m hx hy).2
    have hn : Hypot.norm (F32.val x) 0 = |F32.val x| := by
      unfold Hypot.norm; simp [Real.sqrt_sq_eq_abs]
    have zero : ∀ w : Binary64, ∀ v : ℝ, Rel w v (32 * ud) → v = 0 → val w = 0 := fun w v h e => by
      have := h.2
      rw [e, sub_zero, abs_zero, mul_zero] at this
      exact abs_nonpos_iff.1 this
    rw [h0] at h1 h2
    have pz : Pz (oM m (abs64F (extF y)) (tM m (abs64F (extF x)) (abs64F (extF y)))) :=
      abs64F_pz _
    unfold partsM at h1 h2
    by_cases h : F32.val x < 0
    · have d : decide (extF x < zero64) = true := decide_eq_true (l.2 h)
      simp only [d, ite_true] at h1
      exact pz.zero h1.1 (zero _ _ h1 (by rw [sqRe_eq, hn, abs_of_neg h]; simp))
    · have d : decide (extF x < zero64) = false := decide_eq_false fun c => h (l.1 c)
      simp only [d, Bool.false_eq_true, ite_false] at h2
      exact pz.zero h2.1 (zero _ _ h2 (by rw [sqIm_eq, hn, abs_of_nonneg (not_lt.1 h)]; simp))
  rw [run_fin hx hy]
  unfold partsM
  constructor
  · intro hx0
    have d : decide (extF x < zero64) = false := decide_eq_false fun c => not_lt.2 hx0 (l.1 c)
    simp only [d, Bool.false_eq_true, ite_false, o0]
    exact near_sg_zero hm hy h0
  · intro hx0
    rcases hx0.lt_or_eq with h | h
    · have d : decide (extF x < zero64) = true := decide_eq_true (l.2 h)
      simp only [d, ite_true, o0]
      exact near_zero hm
    · have d : decide (extF x < zero64) = false := decide_eq_false fun c =>
        absurd (l.1 c) (by rw [h]; exact lt_irrefl _)
      simp only [d, Bool.false_eq_true, ite_false]
      have t0 : tM m (abs64F (extF x)) (abs64F (extF y)) = zero64 := by
        rw [abs_zero_of hx h, ay]
        rcases hm with rfl | rfl | rfl <;> decide +kernel
      rw [t0]
      exact near_zero hm

/-- **`csqrtf_pe0` in the directed modes.** -/
theorem csqrtfAlt_sound {m : Mode} (hm : m.Dir) : CsqrtSpec32 (csqrtfAlt.runM m) 0 :=
  ⟨fun _ _ hx hy => alt_close hm hx hy,
    F32.PE0.ends_of _ (fun _ _ hx hy h0 => alt_zero hm hx hy h0) (fun _ _ hf => run_special hf)⟩

end Mathri.Complex.Sqrt
