/-
The fast path of `csqrt_pe2`, for `|x|` and `|y|` in `[2^-64, 2^64)`: no scaling is needed, and
`t = √((|x| + √(x² + y²))/2)` and `|y|/(2t)` in plain binary64, to nearest, are within 4 ulps.
The bounds hold up to `2^±510`; the range is narrow so that the test is predictable on arguments of
any size.
-/
module

public import Mathri.Complex.Sqrt.Sign64
public import Mathri.Complex.Sqrt.Parts
public import Mathri.Complex.Sqrt.Parts64
public import Mathri.Complex.Err
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Complex.Sqrt.F64.PE2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)
open Hypot (norm)

/-! ## The program -/

/-- The word of `|a|` less that of `2^-64`: below `w` for `|a|` in `[2^-64, 2^64)`. -/
def offE {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .u64 :=
  .isub (mag64 a) (.word 0x3bf0000000000000#64)

/-- Whether both arguments, `x = v# 1` and `y = v# 0`, are in the range of the fast path: one
test of the larger offset. -/
def midE : Exp [.f64, .f64] .bool :=
  .let_ "ox" (offE (v# 1)) (.let_ "oy" (offE (v# 1))
    (.ult (.ite (.ult (v# 1) (v# 0)) (v# 0) (v# 1)) (.word 0x0800000000000000#64)))

/-- Both parts for `x = v# 1` and `y = v# 0` in range. -/
def fastE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "no scaling: t = sqrt((|x| + sqrt(x^2 + y^2))/2), the other part |y|/(2t)") <|
  .let_ "ax" (abs64E (v# 1))
  (.let_ "ay" (abs64E (v# 1))
  (.let_ "r" (.sqrt64 (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0))))
  (.let_ "t" (.sqrt64 (.mul64 (.add64 (v# 2) (v# 0)) (.f64 0x3fe0000000000000)))
  (.let_ "o" (.div64 (v# 2) (.add64 (v# 0) (v# 0)))
  (.note (.rem "x < 0 exchanges the parts; the imaginary part takes the sign of y") <|
  pairE (.ite (.lt64 (v# 6) (.f64 0)) (v# 0) (v# 1))
    (sgE64 (v# 5) (.ite (.lt64 (v# 6) (.f64 0)) (v# 1) (v# 0))))))))

/-! ## Its values -/

/-- The larger part, in magnitude. -/
def fastT (x y : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt ((abs64F x + ExecFloat.Binary.sqrt
    (abs64F x * abs64F x + abs64F y * abs64F y)) * ExecFloat.Binary.ofNatBits 0x3fe0000000000000)

/-- The smaller part, in magnitude. -/
def fastO (x y : Binary64) : Binary64 := abs64F y / (fastT x y + fastT x y)

theorem fast_eval (x y : Binary64) :
    fastE.eval (.cons y (.cons x .nil)) =
      (if decide (x < ExecFloat.Binary.ofNatBits 0) then fastO x y else fastT x y,
        sg64 y (if decide (x < ExecFloat.Binary.ofNatBits 0) then fastT x y else fastO x y), ()) := by
  have last : ∀ o t r ay : Binary64,
      (Exp.tcons (.ite (.lt64 (v# 6) (.f64 0)) (v# 0) (v# 1)) (.tcons
        (sgE64 (v# 5) (.ite (.lt64 (v# 6) (.f64 0)) (v# 1) (v# 0))) .tnil)).eval
        (.cons (t := .f64) o (.cons (t := .f64) t (.cons (t := .f64) r (.cons (t := .f64) ay
          (.cons (t := .f64) (abs64F x) (.cons y (.cons x .nil))))))) =
      (if decide (x < ExecFloat.Binary.ofNatBits 0) then o else t,
        sg64 y (if decide (x < ExecFloat.Binary.ofNatBits 0) then t else o), ()) := by
    intro o t r ay
    exact congrArg (fun c => ((if decide (x < ExecFloat.Binary.ofNatBits 0) then o else t), c, ()))
      (sgE64_eval (v# 5) (.ite (.lt64 (v# 6) (.f64 0)) (v# 1) (v# 0))
        (.cons (t := .f64) o (.cons (t := .f64) t (.cons (t := .f64) r (.cons (t := .f64) ay
          (.cons (t := .f64) (abs64F x) (.cons y (.cons x .nil))))))))
  unfold fastE
  refine (let_ev (a := abs64F x) rfl).trans ((let_ev (a := abs64F y) rfl).trans
    ((let_ev (a := ExecFloat.Binary.sqrt (abs64F x * abs64F x + abs64F y * abs64F y)) rfl).trans
    ((let_ev (a := fastT x y) rfl).trans ((let_ev (a := fastO x y) rfl).trans ?_))))
  exact last _ _ _ _

/-! ## The range -/

private theorem off_iff (m : BitVec 64) {n : ℕ} (h : m.toNat = n % 2 ^ 63) :
    (m - 0x3bf0000000000000#64).toNat < (0x0800000000000000#64).toNat ↔
      0x3bf0000000000000 ≤ n % 2 ^ 63 ∧ n % 2 ^ 63 < 0x43f0000000000000 := by
  have e1 : (0x3bf0000000000000#64).toNat = 0x3bf0000000000000 := rfl
  have e2 : (0x0800000000000000#64).toNat = 0x0800000000000000 := rfl
  rw [BitVec.toNat_sub, h, e1, e2]
  have : n % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  omega

private theorem max_lt (p q w : BitVec 64) :
    decide ((if decide (p.toNat < q.toNat) = true then q else p).toNat < w.toNat) = true ↔
      p.toNat < w.toNat ∧ q.toNat < w.toNat := by
  simp only [decide_eq_true_iff]
  split_ifs <;> omega

/-- A word in range is a finite number in range. -/
private theorem range_val {x : Binary64}
    (h : 0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x43f0000000000000) :
    Fin64 x ∧ (2 : ℝ) ^ (-510 : ℤ) ≤ |val x| ∧ |val x| ≤ 2 ^ (510 : ℤ) := by
  have hf : Fin64 x := (F64.fin_iff_word64 x).2 (by omega)
  have hv := F64.val_word hf (by omega)
  have a : |val x| = F64.wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
    rw [hv, abs_mul, abs_of_pos (F64.wordAbs_pos _)]
    split_ifs <;> simp
  obtain ⟨b1, b2⟩ := F64.wordAbs_bounds (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  refine ⟨hf, ?_, ?_⟩
  · rw [a]
    refine le_trans (zpow_le_zpow_right₀ (by norm_num) ?_) b1
    omega
  · rw [a]
    refine b2.le.trans (zpow_le_zpow_right₀ (by norm_num) ?_)
    omega

theorem mid_spec {x y : Binary64} (h : midE.eval (.cons y (.cons x .nil)) = true) :
    (Fin64 x ∧ (2 : ℝ) ^ (-510 : ℤ) ≤ |val x| ∧ |val x| ≤ 2 ^ (510 : ℤ)) ∧
      (Fin64 y ∧ (2 : ℝ) ^ (-510 : ℤ) ≤ |val y| ∧ |val y| ≤ 2 ^ (510 : ℤ)) := by
  let mx : BitVec 64 :=
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  let my : BitVec 64 :=
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64
  have c := (max_lt (mx - 0x3bf0000000000000#64) (my - 0x3bf0000000000000#64)
    (0x0800000000000000#64)).1 h
  exact ⟨range_val ((off_iff mx (F64.word64_abs_toNat x)).1 c.1),
    range_val ((off_iff my (F64.word64_abs_toNat y)).1 c.2)⟩

/-! ## The errors -/

/-- `2^-53`. -/
noncomputable abbrev uR : ℝ := 2 ^ (-53 : ℤ)

/-- The square root halves a relative error. -/
private theorem sqrt_half {a : Binary64} {x k l : ℝ} (ha : Rel a x k) (hx : 0 ≤ x)
    (_hk0 : 0 ≤ k) (hk : k ≤ 1 / 4) (hv : Nml (√x))
    (hl : k / (2 - k) + uR * (1 + k / (2 - k)) ≤ l) : Rel (ExecFloat.Binary.sqrt a) (√x) l := by
  obtain ⟨h0, he⟩ := sqrt_rel hx (hk.trans (by norm_num)) ha.2
  have h2k : 0 < 2 - k := by linarith only [hk]
  have hK : k / (2 - k) ≤ 1 / 4 := by rw [div_le_iff₀ h2k]; linarith only [hk]
  have hz : |√(val a) - √x| ≤ k / (2 - k) * |√x| := by
    have hs : 0 < √x := by
      have := lt_of_lt_of_le (by positivity) hv.1
      rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at this
    rw [abs_of_pos hs] at he ⊢
    have lo : (1 - k) * √x ≤ √(val a) := by
      have := (abs_le.1 he).1
      linarith only [this]
    have e : (√(val a) - √x) * (√(val a) + √x) = val a - x := by
      linear_combination Real.sq_sqrt h0 - Real.sq_sqrt hx
    have h1 : |√(val a) - √x| * (√(val a) + √x) = |val a - x| := by
      rw [← e, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (val a)) hs.le)]
    have h2 : |val a - x| ≤ k * √x * √x := by
      have := ha.2
      rw [abs_of_nonneg hx] at this
      rwa [mul_assoc, Real.mul_self_sqrt hx]
    have h3 : (2 - k) * √x ≤ √(val a) + √x := by linarith only [lo]
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (√(val a) - √x))
    have h5 : |√(val a) - √x| * (2 - k) ≤ k * √x := by
      refine le_of_mul_le_mul_right ?_ hs
      rw [mul_assoc]
      exact h4.trans (h1.trans_le h2)
    rw [div_mul_eq_mul_div, le_div_iff₀ h2k]
    exact h5
  exact .of_op hK hz (.inr hv) (fun _ => ⟨F64.sqrt_fin ha.1 h0, F64.sqrt_val ha.1 h0⟩) hl

private theorem nml {v : ℝ} {m n : ℤ} (h1 : (2 : ℝ) ^ m ≤ v) (h2 : v ≤ 2 ^ n)
    (hm : -1021 ≤ m) (hn : n ≤ 1022) : Nml v := by
  have h0 : 0 < v := lt_of_lt_of_le (by positivity) h1
  rw [Nml, abs_of_pos h0]
  exact ⟨(zpow_le_zpow_right₀ (by norm_num) hm).trans h1,
    h2.trans (zpow_le_zpow_right₀ (by norm_num) hn)⟩

/-- `√` of a value in `[2^(2m), 2^(2n)]` is in `[2^m, 2^n]`. -/
private theorem sqrt_range {v : ℝ} {m n M N : ℤ} (h1 : (2 : ℝ) ^ M ≤ v) (h2 : v ≤ 2 ^ N)
    (hm : 2 * m ≤ M) (hn : N ≤ 2 * n) : (2 : ℝ) ^ m ≤ √v ∧ √v ≤ 2 ^ n := by
  replace h1 := (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm).trans h1
  replace h2 := h2.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)
  have sq : ∀ k : ℤ, (2 : ℝ) ^ (2 * k) = (2 ^ k) ^ 2 := fun k => by
    rw [two_mul, zpow_add₀ (by norm_num), pow_two]
  rw [sq] at h1 h2
  exact ⟨by rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 ^ m by positivity)]; exact Real.sqrt_le_sqrt h1,
    by rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 ^ n by positivity)]; exact Real.sqrt_le_sqrt h2⟩

private theorem twice {T : Binary64} {B k : ℝ} (hT : Rel T B k) (hB : |B| ≤ 2 ^ (1000 : ℤ))
    (hk : k ≤ 1) : Rel (T + T) (B + B) k := by
  have h1 := abs_sub_abs_le_abs_sub (val T) B
  have h2 : k * |B| ≤ |B| := mul_le_of_le_one_left (abs_nonneg _) hk
  have hb : |val T + val T| ≤ 2 ^ (1023 : ℤ) := by
    have h3 : |val T| ≤ 2 * 2 ^ (1000 : ℤ) := by linarith only [h1, h2, hT.2, hB]
    have h4 := abs_add_le (val T) (val T)
    refine h4.trans ((add_le_add h3 h3).trans ?_)
    have e : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (23 : ℤ) * 2 ^ (1000 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have p : (0 : ℝ) ≤ 2 ^ (1000 : ℤ) := by positivity
    rw [e, show (2 : ℝ) ^ (23 : ℤ) = 8388608 by norm_num]
    generalize (2 : ℝ) ^ (1000 : ℤ) = M at p ⊢
    linarith only [p]
  have hf := F64.add_fin hT.1 hT.1 hb
  have hv : val (T + T) = val T + val T := F64.add_exact hf (by
    rw [← two_mul]; exact F64.onGrid_two_mul (F64.onGrid_val hT.1))
  refine ⟨hf, ?_⟩
  rw [hv, ← two_mul, ← two_mul, ← mul_sub, abs_mul, abs_mul]
  have := mul_le_mul_of_nonneg_left hT.2 (abs_nonneg (2 : ℝ))
  linarith only [this]

private theorem halve {w : Binary64} {W k : ℝ} (hw : Rel w W k) (hW : |W| ≤ 2 ^ (1000 : ℤ))
    (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val w|) (hk : k ≤ 1) :
    Rel (w * ExecFloat.Binary.ofNatBits 0x3fe0000000000000) (W / 2) k := by
  have hh : Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) = 1 / 2 := by
    have := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have h1 := abs_sub_abs_le_abs_sub (val w) W
  have h2 : k * |W| ≤ |W| := mul_le_of_le_one_left (abs_nonneg _) hk
  have hb : |val w * val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64)| ≤
      2 ^ (1023 : ℤ) := by
    rw [hh.2, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    have h3 : |val w| ≤ 2 * 2 ^ (1000 : ℤ) := by linarith only [h1, h2, hw.2, hW]
    refine (mul_le_mul_of_nonneg_right h3 (by norm_num)).trans ?_
    have e : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (23 : ℤ) * 2 ^ (1000 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have p : (0 : ℝ) ≤ 2 ^ (1000 : ℤ) := by positivity
    rw [e, show (2 : ℝ) ^ (23 : ℤ) = 8388608 by norm_num]
    generalize (2 : ℝ) ^ (1000 : ℤ) = M at p ⊢
    linarith only [p]
  have hf := F64.mul_fin hw.1 hh.1 hb
  have hv : val (w * ExecFloat.Binary.ofNatBits 0x3fe0000000000000) = val w / 2 := by
    rw [F64.mul_val hf, hh.2, show val w * (1 / 2) = val w / 2 by ring]
    exact F64.roundAt_of_onGrid (F64.onGrid_half (F64.onGrid_val hw.1) h)
  refine ⟨hf, ?_⟩
  rw [hv, ← sub_div, abs_div, abs_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hw.2 (abs_nonneg _)

/-- **The fast path**: the larger part within `2.6·2^-53` and the smaller within `3.7·2^-53`,
relatively. -/
theorem fast_rel {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (x1 : (2 : ℝ) ^ (-510 : ℤ) ≤ |val x|) (x2 : |val x| ≤ 2 ^ (510 : ℤ))
    (y1 : (2 : ℝ) ^ (-510 : ℤ) ≤ |val y|) (y2 : |val y| ≤ 2 ^ (510 : ℤ)) :
    Rel (fastT x y) (sqBig (val x) (val y)) (26 / 10 * uR) ∧
      Rel (fastO x y) (sqOth (val x) (val y)) (37 / 10 * uR) := by
  have hu : uR = 1 / 9007199254740992 := by unfold uR; norm_num
  obtain ⟨ax1, ax2⟩ := abs64F_spec hx
  obtain ⟨ay1, ay2⟩ := abs64F_spec hy
  have rx : Rel (abs64F x) |val x| 0 := ax2 ▸ Rel.exact ax1
  have ry : Rel (abs64F y) |val y| 0 := ay2 ▸ Rel.exact ay1
  have sq : ∀ a : ℝ, (2 : ℝ) ^ (-510 : ℤ) ≤ |a| → |a| ≤ 2 ^ (510 : ℤ) →
      (2 : ℝ) ^ (-1020 : ℤ) ≤ |a| * |a| ∧ |a| * |a| ≤ 2 ^ (1020 : ℤ) := fun a l h => by
    constructor
    · rw [show (-1020 : ℤ) = -510 + -510 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul l l (by positivity) (abs_nonneg _)
    · rw [show (1020 : ℤ) = 510 + 510 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul h h (abs_nonneg _) (by positivity)
  obtain ⟨sx1, sx2⟩ := sq _ x1 x2
  obtain ⟨sy1, sy2⟩ := sq _ y1 y2
  have mx : Rel (abs64F x * abs64F x) (|val x| * |val x|) uR :=
    rx.mul rx le_rfl (by norm_num) (.inr (nml sx1 sx2 (by norm_num) (by norm_num)))
      (by simp [uR])
  have my : Rel (abs64F y * abs64F y) (|val y| * |val y|) uR :=
    ry.mul ry le_rfl (by norm_num) (.inr (nml sy1 sy2 (by norm_num) (by norm_num)))
      (by simp [uR])
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (|val x|) * (|val x|) + (|val y|) * (|val y|) := ⟨_, rfl⟩
  have S1 : (2 : ℝ) ^ (-1020 : ℤ) ≤ S := by
    rw [hS]; exact sx1.trans (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have S2 : S ≤ 2 ^ (1021 : ℤ) := by
    rw [show (1021 : ℤ) = 1020 + 1 by norm_num, zpow_add_one₀ (by norm_num), mul_two]
    rw [hS]; exact add_le_add sx2 sy2
  have ms : Rel (abs64F x * abs64F x + abs64F y * abs64F y) S (201 / 100 * uR) := hS ▸
    mx.add my (mul_nonneg (by positivity) (by positivity)) (by rw [hu]; norm_num)
      (.inr (hS ▸ nml S1 S2 (by norm_num) (by norm_num))) (by simp only [uR] at hu ⊢; rw [hu]; norm_num)
  have S0 : 0 ≤ S := le_trans (by positivity) S1
  obtain ⟨r1, r2⟩ := sqrt_range (v := S) (m := -510) (n := 511) S1 S2 (by norm_num) (by norm_num)
  have mr : Rel (ExecFloat.Binary.sqrt (abs64F x * abs64F x + abs64F y * abs64F y)) (√S)
      (202 / 100 * uR) :=
    sqrt_half ms S0 (by positivity) (by rw [hu]; norm_num)
      (nml r1 r2 (by norm_num) (by norm_num)) (by rw [hu]; norm_num)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (|val x|) + √S := ⟨_, rfl⟩
  have W1 : (2 : ℝ) ^ (-510 : ℤ) ≤ W := hW ▸ x1.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have W2 : W ≤ 2 ^ (512 : ℤ) := by
    rw [hW]
    rw [show (512 : ℤ) = 511 + 1 by norm_num, zpow_add_one₀ (by norm_num), mul_two]
    exact add_le_add (x2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) r2
  have mw : Rel (abs64F x + ExecFloat.Binary.sqrt (abs64F x * abs64F x + abs64F y * abs64F y)) W
      (303 / 100 * uR) := hW ▸
    (rx.mono (by positivity)).add mr (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (by rw [hu]; norm_num) (.inr (hW ▸ nml W1 W2 (by norm_num) (by norm_num)))
      (by rw [hu]; norm_num)
  have W0 : 0 ≤ W := le_trans (by positivity) W1
  have wl : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (abs64F x + ExecFloat.Binary.sqrt
      (abs64F x * abs64F x + abs64F y * abs64F y))| := by
    have h1 := abs_sub_abs_le_abs_sub W (val (abs64F x + ExecFloat.Binary.sqrt
      (abs64F x * abs64F x + abs64F y * abs64F y)))
    rw [abs_sub_comm, abs_of_nonneg W0] at h1
    have h2 := mw.2
    rw [abs_of_nonneg W0] at h2
    have h3 : 303 / 100 * uR * W ≤ 1 / 2 * W := mul_le_mul_of_nonneg_right (by rw [hu]; norm_num) W0
    have h4 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 * 2 ^ (-510 : ℤ) := by
      rw [show (1 : ℝ) / 2 * 2 ^ (-510 : ℤ) = 2 ^ (-511 : ℤ) by
        rw [show (-510 : ℤ) = 1 + -511 by norm_num, zpow_add₀ (by norm_num), zpow_one]; ring]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, h3, h4, W1]
  have W3 : |W| ≤ 2 ^ (1000 : ℤ) := by
    rw [abs_of_nonneg W0]; exact W2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have mh := halve mw W3 wl (by rw [hu]; norm_num)
  have H1 : (2 : ℝ) ^ (-512 : ℤ) ≤ W / 2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right W1 (by norm_num))
    rw [show (2 : ℝ) ^ (-510 : ℤ) / 2 = 2 ^ (-511 : ℤ) by
      rw [show (-510 : ℤ) = 1 + -511 by norm_num, zpow_add₀ (by norm_num), zpow_one]; ring]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have H2 : W / 2 ≤ 2 ^ (512 : ℤ) := (half_le_self W0).trans W2
  obtain ⟨t1, t2⟩ := sqrt_range (v := W / 2) (m := -256) (n := 256) H1 H2 (by norm_num) (by norm_num)
  have mt : Rel (fastT x y) (√(W / 2)) (26 / 10 * uR) :=
    sqrt_half mh (div_nonneg W0 (by norm_num)) (by positivity) (by rw [hu]; norm_num)
      (nml t1 t2 (by norm_num) (by norm_num)) (by rw [hu]; norm_num)
  have eT : sqBig (val x) (val y) = √(W / 2) := by
    have : norm (val x) (val y) = √S := by
      unfold Hypot.norm
      rw [hS, abs_mul_abs_self, abs_mul_abs_self, pow_two, pow_two]
    unfold sqBig
    rw [this, hW, add_comm]
  refine ⟨eT ▸ mt, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = √(W / 2) := ⟨_, rfl⟩
  rw [← hT] at mt eT t1 t2
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) t1
  have m2 := twice mt (by
    rw [abs_of_pos T0]; exact t2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    (by rw [hu]; norm_num)
  have eO : sqOth (val x) (val y) = |val y| / (T + T) := by unfold sqOth; rw [eT]
  have q1 : (2 : ℝ) ^ (-767 : ℤ) ≤ |val y| / (T + T) := by
    rw [le_div_iff₀ (add_pos T0 T0)]
    refine le_trans ?_ y1
    have h := mul_le_mul_of_nonneg_left (add_le_add t2 t2)
      (show (0 : ℝ) ≤ 2 ^ (-767 : ℤ) by positivity)
    refine h.trans ?_
    rw [← two_mul, ← zpow_one_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    norm_num
  have q2 : |val y| / (T + T) ≤ 2 ^ (767 : ℤ) := by
    rw [div_le_iff₀ (add_pos T0 T0)]
    refine y2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add t1 t1) (by positivity)))
    rw [← two_mul, ← zpow_one_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [eO]
  exact ry.div m2 (add_pos T0 T0).ne' (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (.inr (nml q1 q2 (by norm_num) (by norm_num))) (by rw [hu]; norm_num)

end Mathri.Complex.Sqrt.F64.PE2
