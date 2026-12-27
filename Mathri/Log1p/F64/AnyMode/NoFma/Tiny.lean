/-
The tiny arm of `Mathri.Log1p.F64.AnyMode.NoFma.Fn` for the bases `b ≠ e`: `h + l` is within `2^-71`
of `2^200·log_b(1 + x)` (`tiny_near`), so the test and `fixDD` work on it, and `2^-200` brings their
results back exactly (`down_round`, `down_enclX`).
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.Spec
public import Mathri.F64.ModeEnds
import Mathri.F64.EndsW
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Log.F64.CR.FastPoly

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log.LFN Mathri.NoFma
  Mathri.Log1p.AnyMode FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The values -/

/-- `2^200·x`. -/
noncomputable def tinyXs (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.mul x (d64 wLpUp) m

/-- `h`. -/
noncomputable def tinyH (A : LPN) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (hi (tinyXs m x) 27) (d64 A.N.c0h) m

/-- `x`, or `0` below `2^-200`. -/
def tinyXr (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3370000000000000#64).toNat then d64 0 else x

/-- `l`. -/
noncomputable def tinyL (A : LPN) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub
    (ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.sub (tinyXs m x)
        (hi (tinyXs m x) 27) m) (d64 A.N.c0h) m)
      (ExecFloat.Binary.mul (tinyXs m x) (d64 A.N.c0l) m) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul (tinyXs m x)
      (ExecFloat.Binary.mul (tinyXr x) (d64 A.P.c0h) m) m) (d64 wHalf) m) m

theorem tinyIR_evalM (m : Mode) (pool : Nat → Binary32) (A : LPN) {Γ : List Ty} {τ : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) (x : Binary64) (ρ : Env Γ) :
    (tinyIR A body).evalM m pool (.cons x ρ) = body.evalM m pool
      (.cons (tinyL A m x) (.cons (tinyH A m x) (.cons (tinyXs m x) (.cons x ρ)))) := by
  have hi' : ∀ {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ),
      (hi27IR a).evalM m pool ρ = hi (a.evalM m pool ρ) 27 :=
    fun a ρ => hi27IR_eval (Γ := [.f64]) (v# 0) pool (.cons (a.evalM m pool ρ) .nil)
  have ite' : ∀ {Γ : List Ty} (c : Exp Γ .bool) (a b : Exp Γ .f64) (ρ : Env Γ),
      (Exp.ite c a b).evalM m pool ρ = if c.evalM m pool ρ = true then a.evalM m pool ρ
        else b.evalM m pool ρ := fun c a b ρ => by rw [Exp.evalM]
  simp only [tinyIR, tinyL, tinyH, tinyXs, tinyXr, Exp.evalM, Env.get, hi', d64, decide_eq_true_eq]

/-- The head `vh` of `v` and the exact product `vh·C0h`. -/
private theorem tn_hi {w c : Binary64} (fw : Fin64 w)
    (w0 : val w = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |val w|) {c0h : ℚ} {g : ℕ} (vc : val c = c0h) (hg1 : (c0h * 2 ^ g).den = 1)
    (hg2 : g ≤ 27) (hg3 : (c0h : ℝ) * 2 ^ g ≤ 2 ^ 26) (hc0 : 0 ≤ (c0h : ℝ)) :
    Fin64 (hi w 27) ∧ OnGrid (val w - val (hi w 27)) ∧ |val w - val (hi w 27)| ≤ |val w| / 2 ^ 25 ∧
      |val (hi w 27)| ≤ |val w| ∧ OnGrid (val (hi w 27) * val c) := by
  obtain ⟨fh, ⟨M, e, hM, hMb, he⟩, hlg, hl, hh⟩ := hi_spec fw w0 27 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num, one_div_mul_eq_div] at hl
  refine ⟨fh, hlg, hl, hh, ?_⟩
  obtain ⟨n, hn⟩ := int_of_den hg1
  rw [vc, hM, hn, show (M : ℝ) * 2 ^ e * (n * 2 ^ (-(g : ℤ))) =
    ((M * n : ℤ) : ℝ) * (2 ^ e * 2 ^ (-(g : ℤ))) by push_cast; ring, ← zpow_add₀ (by norm_num)]
  refine onGrid_of_int _ _ ?_ (by push_cast at he; omega)
  have hn0 : (c0h : ℝ) * 2 ^ g = n := by
    rw [hn, zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hn1 : (n : ℝ) ≤ 2 ^ 26 := by rw [← hn0]; exact hg3
  have hn2 : (0 : ℝ) ≤ n := by rw [← hn0]; exact mul_nonneg hc0 (by positivity)
  have hn3 : |n| ≤ 2 ^ 26 := by
    rw [abs_of_nonneg (by exact_mod_cast hn2)]; exact_mod_cast hn1
  rw [abs_mul]
  calc |M| * |n| ≤ (2 ^ 26 - 1) * 2 ^ 26 :=
        mul_le_mul (by have : |M| < 2 ^ 26 := by simpa using hMb
                       omega) hn3 (abs_nonneg _) (by norm_num)
    _ < 2 ^ 53 := by norm_num


/-! ## The analysis -/

private theorem big145 {y : ℝ} (h : |y| ≤ 2 ^ 146) : |y| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (2 : ℝ) ^ 146 = 2 ^ (146 : ℤ) from (zpow_natCast _ _).symm]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem eta_le : 2 * η ≤ 1 / 2 ^ 1074 := by
  rw [η, show (1 : ℝ) / 2 ^ 1074 = 2 ^ (-1074 : ℤ) by rw [zpow_neg, one_div]; congr 1,
    show (2 : ℝ) * 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by
      rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]

private theorem two_u : (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 := by rw [Mathri.F64.u]; norm_num

/-- `log(1 + x)` up to the cube. -/
private theorem log_cube {x : ℝ} (h : |x| ≤ 1 / 2 ^ 56) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ |x| / 2 ^ 111 ∧ |x| * (99 / 100) ≤ |Real.log (1 + x)| := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -x) (by
    rw [abs_neg]; exact lt_of_le_of_lt h (by norm_num)) 2
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
    zero_add, pow_one, div_one, sub_neg_eq_add, abs_neg, Nat.cast_one, Nat.reduceAdd] at h1
  have e : -x + (-x) ^ (1 + 1) / (1 + 1) + Real.log (1 + x) = Real.log (1 + x) - (x - x ^ 2 / 2) := by
    ring
  rw [e] at h1
  have ax := abs_nonneg x
  have h3 : |x| ^ 3 / (1 - |x|) ≤ |x| / 2 ^ 111 := by
    rw [div_le_iff₀ (by linarith only [h])]
    have h2 : |x| ^ 2 ≤ 1 / 2 ^ 112 := by
      have := mul_le_mul h h ax (by norm_num)
      rw [sq]; linarith only [this]
    have := mul_le_mul_of_nonneg_left h2 ax
    rw [pow_succ']
    have m : |x| / 2 ^ 112 ≤ |x| / 2 ^ 111 * (1 - |x|) := by
      have := mul_le_mul_of_nonneg_left h ax
      linarith only [this, ax]
    linarith only [‹|x| * |x| ^ 2 ≤ |x| * (1 / 2 ^ 112)›, m]
  have h4 := h1.trans h3
  refine ⟨h4, ?_⟩
  have a := abs_sub_abs_le_abs_sub (x - x ^ 2 / 2) (Real.log (1 + x))
  rw [abs_sub_comm (x - x ^ 2 / 2)] at a
  have b := abs_sub_abs_le_abs_sub x (x ^ 2 / 2)
  have c : |x ^ 2 / 2| ≤ |x| / 2 ^ 57 := by
    rw [abs_of_nonneg (by positivity), ← sq_abs]
    have := mul_le_mul_of_nonneg_left h ax
    rw [sq]; linarith only [this]
  linarith only [a, b, c, h4, ax]

/-- A rounded product below `2^146`, with the errors in units of `|X|`. -/
private theorem tn_mulE (m : Mode) {X : ℝ} (eX : 1 / 2 ^ 1074 ≤ |X| / 2 ^ 200) {a b : Binary64} {B : ℝ}
    (fa : Fin64 a) (fb : Fin64 b) (hb : |val a * val b| ≤ B) (hB : B ≤ 2 ^ 146) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ B / 2 ^ 52 + |X| / 2 ^ 200 ∧
      |val (ExecFloat.Binary.mul a b m)| ≤ B + B / 2 ^ 52 + |X| / 2 ^ 200 := by
  obtain ⟨f, e⟩ := mulM_err m fa fb (big145 (hb.trans hB))
  rw [two_u] at e
  have e' : |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ B / 2 ^ 52 + |X| / 2 ^ 200 := by
    have := eta_le
    linarith only [e, this, eX, hb]
  have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul a b m)) (val a * val b)
  exact ⟨f, e', by linarith only [this, e', hb]⟩

/-- The quadratic term `x·(x·c)/2`, scaled. -/
private theorem tn_quad (m : Mode) {A : LPN} {L : ℝ} {x xs : Binary64} {X : ℝ} {c0h' : ℚ}
    (hx : Fin64 x) (fxs : Fin64 xs) (vxs : val xs = X) (aX : |X| = |val x| * 2 ^ 200)
    (eX : 1 / 2 ^ 1074 ≤ |X| / 2 ^ 200) (h1 : |val x| ≤ 1 / 2 ^ 56) (fch' : Fin64 (d64 A.P.c0h))
    (vch' : val (d64 A.P.c0h) = c0h') (hcP : |(c0h' : ℝ) - 1 / L| ≤ 1 / 2 ^ 52) (iL : 1 / L ≤ 3 / 2)
    (iL0 : 0 < 1 / L) :
    let p6 := ExecFloat.Binary.mul (ExecFloat.Binary.mul xs
      (ExecFloat.Binary.mul (tinyXr x) (d64 A.P.c0h) m) m) (d64 wHalf) m
    Fin64 p6 ∧ |val p6| ≤ |X| / 2 ^ 53 ∧ |val p6 - X * val x * (1 / L) / 2| ≤ |X| / 2 ^ 99 := by
  intro p6'
  have ax := abs_nonneg (val x)
  have X0 : 0 ≤ |X| := abs_nonneg X
  have b146 : |X| ≤ 2 ^ 146 := by
    rw [aX]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by norm_num)
  obtain ⟨fhf, vhf⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  obtain ⟨f0, v0⟩ := val_w0
  push_cast at vhf
  have fxr : Fin64 (tinyXr x) := by unfold tinyXr; split_ifs; exacts [f0, hx]
  have xr : |val (tinyXr x)| ≤ |val x| ∧ |val (tinyXr x) - val x| ≤ 1 / 2 ^ 200 := by
    unfold tinyXr
    split_ifs with c
    · have : |val x| ≤ 1 / 2 ^ 200 := by
        rw [ax_toNat] at c
        have := abs_lt_of_ax hx (T := 823) (by norm_num) (lt_of_lt_of_le c (by decide +kernel))
        refine this.le.trans ?_
        rw [show (((823 : ℕ) : ℤ) - 1023) = -200 by norm_num, zpow_neg, one_div]
        exact le_rfl
      rw [v0, abs_zero, zero_sub, abs_neg]; exact ⟨ax, this⟩
    · rw [sub_self, abs_zero]; exact ⟨le_rfl, by positivity⟩
  have hcv : |val (d64 A.P.c0h)| ≤ 8 / 5 := by
    have := abs_sub_abs_le_abs_sub (c0h' : ℝ) (1 / L)
    rw [abs_of_pos iL0] at this
    rw [vch']; linarith only [this, hcP, iL]
  have q4 : |val (tinyXr x) * val (d64 A.P.c0h)| ≤ |val x| * (8 / 5) := by
    rw [abs_mul]; exact mul_le_mul xr.1 hcv (abs_nonneg _) ax
  obtain ⟨f4, e4⟩ := mulM_err m fxr fch' (big145 (q4.trans (le_trans (by linarith only [h1] :
    |val x| * (8 / 5) ≤ 1) (by norm_num))))
  rw [two_u] at e4
  set p4 := ExecFloat.Binary.mul (tinyXr x) (d64 A.P.c0h) m
  have eta200 : 2 * η ≤ 1 / 2 ^ 200 :=
    eta_le.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))
  have e4' : |val p4 - val x * (1 / L)| ≤ |val x| / 2 ^ 49 + 1 / 2 ^ 198 := by
    have a := abs_sub_le (val p4) (val (tinyXr x) * val (d64 A.P.c0h)) (val x * (1 / L))
    have b : |val (tinyXr x) * val (d64 A.P.c0h) - val x * (1 / L)| ≤
        |val x| / 2 ^ 52 + 1 / 2 ^ 199 := by
      have e : val (tinyXr x) * val (d64 A.P.c0h) - val x * (1 / L) =
          val (tinyXr x) * ((c0h' : ℝ) - 1 / L) + (val (tinyXr x) - val x) * (1 / L) := by
        rw [vch']; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact (mul_le_mul xr.1 hcP (abs_nonneg _) ax).trans (le_of_eq (by ring))
      · rw [abs_mul, abs_of_pos iL0]
        have := mul_le_mul xr.2 iL (by positivity) (by positivity)
        refine this.trans ?_
        norm_num
    linarith only [a, b, e4, q4, eta200, ax]
  have b4 : |val p4| ≤ |val x| * 2 + 1 / 2 ^ 198 := by
    have a := abs_sub_abs_le_abs_sub (val p4) (val x * (1 / L))
    rw [abs_mul, abs_of_pos iL0] at a
    have := mul_le_mul_of_nonneg_left iL ax
    linarith only [a, this, e4', ax]
  have q5 : |val xs * val p4| ≤ |X| / 2 ^ 54 := by
    rw [abs_mul, vxs]
    have : |val p4| ≤ 1 / 2 ^ 54 := by linarith only [b4, h1]
    have := mul_le_mul_of_nonneg_left this X0
    linarith only [this]
  obtain ⟨f5, e5, b5⟩ := tn_mulE m eX fxs f4 q5 (by linarith only [b146, X0])
  set p5 := ExecFloat.Binary.mul xs p4 m
  have q6 : |val p5 * val (d64 wHalf)| ≤ |X| / 2 ^ 54 := by
    rw [vhf, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    linarith only [b5, X0]
  obtain ⟨f6, e6, b6⟩ := tn_mulE m eX f5 fhf q6 (by linarith only [b146, X0])
  set p6 := ExecFloat.Binary.mul p5 (d64 wHalf) m
  -- the quadratic term against `x^2/(2L)`
  have eq : |val p6 - X * val x * (1 / L) / 2| ≤ |X| / 2 ^ 99 := by
    have a := abs_sub_le (val p6) (val p5 * val (d64 wHalf)) (X * val x * (1 / L) / 2)
    have b : |val p5 * val (d64 wHalf) - X * val x * (1 / L) / 2| ≤
        |val p5 - val xs * val p4| + |val xs * (val p4 - val x * (1 / L))| := by
      have e : val p5 * val (d64 wHalf) - X * val x * (1 / L) / 2 =
          ((val p5 - val xs * val p4) + val xs * (val p4 - val x * (1 / L))) / 2 := by
        rw [vhf, vxs]; ring
      rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have := abs_add_le (val p5 - val xs * val p4) (val xs * (val p4 - val x * (1 / L)))
      have := abs_nonneg ((val p5 - val xs * val p4) + val xs * (val p4 - val x * (1 / L)))
      linarith only [‹|_ + _| ≤ _›, this]
    have c : |val xs * (val p4 - val x * (1 / L))| ≤ |X| / 2 ^ 104 := by
      rw [abs_mul, vxs]
      have : |val p4 - val x * (1 / L)| ≤ 1 / 2 ^ 104 := by linarith only [e4', h1]
      have := mul_le_mul_of_nonneg_left this X0
      linarith only [this]
    linarith only [a, b, c, e5, e6, X0]
  exact ⟨f6, le_trans b6 (by linarith only [X0]), eq⟩

/-- The pair against the value, from the errors of its operations. -/
private theorem tn_val {X w L T Lv S P1 P2 P6 XH D ch cl : ℝ} (vt : T = XH * ch) (vd : D = X - XH)
    (e7 : |Lv - (S - P6)| ≤ |X| / 2 ^ 75)
    (e3 : |S - (P1 + P2)| ≤ |X| * (11 / 10) / 2 ^ 24 / 2 ^ 52 + |X| / 2 ^ 200)
    (e1 : |P1 - D * ch| ≤ |X| * (3 / 4) / 2 ^ 24 / 2 ^ 52 + |X| / 2 ^ 200)
    (e2 : |P2 - X * cl| ≤ |X| / 2 ^ 26 / 2 ^ 52 + |X| / 2 ^ 200)
    (hcc : |(ch + cl) - 1 / L| ≤ 1 / 2 ^ 77) (eq : |P6 - X * w * (1 / L) / 2| ≤ |X| / 2 ^ 99)
    (t1 : |Real.log (1 + w) - (w - w ^ 2 / 2)| ≤ |w| / 2 ^ 111)
    (t2 : |w| * (99 / 100) ≤ |Real.log (1 + w)|) (iL : 1 / L ≤ 3 / 2) (iL' : 4 / 10 ≤ 1 / L) (h1 : |w| ≤ 1 / 2 ^ 56)
    (hX : X = w * 2 ^ 200) (aX : |X| = |w| * 2 ^ 200) (hL0 : 0 < L) :
    |T + Lv - Real.log (1 + w) / L * 2 ^ 200| ≤ |X| / 2 ^ 73 ∧
      |X| * (39 / 100) ≤ |Real.log (1 + w) / L * 2 ^ 200| ∧
      |Real.log (1 + w) / L * 2 ^ 200| ≤ |X| * 2 := by
  have ax := abs_nonneg w
  have X0 : 0 ≤ |X| := abs_nonneg X
  set y := Real.log (1 + w) / L * 2 ^ 200 with hy
  have ey : |y - (X * (1 / L) - X * w * (1 / L) / 2)| ≤ |X| / 2 ^ 110 := by
    have e : y - (X * (1 / L) - X * w * (1 / L) / 2) =
        (Real.log (1 + w) - (w - w ^ 2 / 2)) * (2 ^ 200 * (1 / L)) := by
      rw [hy, hX]; ring
    rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 200 * (1 / L) by positivity)]
    have := mul_le_mul t1 (mul_le_mul_of_nonneg_left iL (show (0 : ℝ) ≤ 2 ^ 200 by positivity))
      (by positivity) (by positivity)
    refine this.trans ?_
    rw [aX]
    have := mul_nonneg ax (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
    linarith only [this]
  have ay : |X| * (39 / 100) ≤ |y| := by
    have e : |y| = |Real.log (1 + w)| * 2 ^ 200 * (1 / L) := by
      rw [hy, abs_mul, abs_div, abs_of_pos hL0,
        abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
      ring
    have := mul_le_mul (mul_le_mul_of_nonneg_right t2 (show (0 : ℝ) ≤ 2 ^ 200 by positivity)) iL'
      (by norm_num) (by positivity)
    rw [← e] at this
    rw [aX]
    have := mul_nonneg ax (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
    linarith only [this, ‹|w| * (99 / 100) * 2 ^ 200 * (4 / 10) ≤ |y|›]
  have yhi : |y| ≤ |X| * 2 := by
    have a := abs_sub_abs_le_abs_sub y (X * (1 / L) - X * w * (1 / L) / 2)
    have b := abs_sub (X * (1 / L)) (X * w * (1 / L) / 2)
    have c : |X * (1 / L)| ≤ |X| * (3 / 2) := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / L by positivity)]
      exact mul_le_mul_of_nonneg_left iL X0
    have d : |X * w * (1 / L) / 2| ≤ |X| / 2 ^ 55 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / L by positivity),
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have := mul_le_mul (mul_le_mul_of_nonneg_left h1 X0) iL (by positivity) (by positivity)
      linarith only [this, X0]
    linarith only [a, b, c, d, ey, X0]
  have hV : |T + Lv - y| ≤ |X| / 2 ^ 73 := by
    have e : T + Lv - y = (Lv - (S - P6)) + (S - (P1 + P2)) +
        (P1 - D * ch) + (P2 - X * cl) +
        X * ((ch + cl) - 1 / L) - (P6 - X * w * (1 / L) / 2) -
        (y - (X * (1 / L) - X * w * (1 / L) / 2)) := by
      rw [vt, vd]; ring
    have d3 : |X * ((ch + cl) - 1 / L)| ≤ |X| / 2 ^ 77 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hcc X0).trans (le_of_eq (by ring))
    rw [e]
    have a0 := abs_sub ((Lv - (S - P6)) + (S - (P1 + P2)) +
      (P1 - D * ch) + (P2 - X * cl) +
      X * ((ch + cl) - 1 / L) - (P6 - X * w * (1 / L) / 2))
      (y - (X * (1 / L) - X * w * (1 / L) / 2))
    have a1 := abs_sub ((Lv - (S - P6)) + (S - (P1 + P2)) +
      (P1 - D * ch) + (P2 - X * cl) +
      X * ((ch + cl) - 1 / L)) (P6 - X * w * (1 / L) / 2)
    have a2 := abs_add_le ((Lv - (S - P6)) + (S - (P1 + P2)) +
      (P1 - D * ch) + (P2 - X * cl))
      (X * ((ch + cl) - 1 / L))
    have a3 := abs_add_le ((Lv - (S - P6)) + (S - (P1 + P2)) +
      (P1 - D * ch)) (P2 - X * cl)
    have a4 := abs_add_le ((Lv - (S - P6)) + (S - (P1 + P2)))
      (P1 - D * ch)
    have a5 := abs_add_le (Lv - (S - P6)) (S - (P1 + P2))
    linarith only [a0, a1, a2, a3, a4, a5, e7, e3, e1, e2, d3, eq, ey, X0]
  exact ⟨hV, ay, yhi⟩

set_option maxRecDepth 8000 in
/-- **The tiny double-double**, `2^200` times the logarithm. -/
theorem tiny_near (m : Mode) {A : LPN} {L : ℝ} (hA : LPNOK A L) {x : Binary64} (hx : Fin64 x)
    (h1 : |val x| ≤ 1 / 2 ^ 56) (hv : 5 / 4 * 2 ^ (-1022 : ℤ) ≤ |Real.log (1 + val x) / L|) :
    NearDD (d64 wE63) (tinyH A m x) (tinyL A m x) (Real.log (1 + val x) / L * 2 ^ 200)
      (1 / 2 ^ 63) (1 / 2 ^ 71) := by
  obtain ⟨c0h', c0l', fch', vch', -, -, hL1, hL2, -, -, hcl', hcc'⟩ := lp_consts hA.all.all
  obtain ⟨Llo, Lhi, c0h, c0l, g, hN, hlo, hhi⟩ := hA.all.c0
  unfold lfC0OK at hN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨d3, d4⟩, hg1⟩, hg2⟩, hg3⟩, hnear⟩, hcl⟩, hc0⟩, hc1⟩ := hN
  obtain ⟨fc, vc⟩ := of_decodes d3
  obtain ⟨fcl, vcl⟩ := of_decodes d4
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hcl := cast hcl; replace hc0 := cast hc0; replace hc1 := cast hc1; replace hg3 := cast hg3
  push_cast at hcl hc0 hc1 hg3
  have hc00 : (0 : ℝ) ≤ c0h := by linarith only [hc0]
  have hL0 : 0 < L := by linarith only [hL1]
  have hcc : |((c0h : ℝ) + c0l) - 1 / L| ≤ 1 / 2 ^ 77 := by
    have h := lfNear_spec hnear (L := L) ⟨hlo, hhi⟩ (a := -1) (by push_cast; exact ⟨le_rfl, le_rfl⟩)
    push_cast at h
    rw [← sub_eq_add_neg] at h
    have e : ((c0h : ℝ) + c0l) - 1 / L = (((c0h : ℝ) + c0l) * L - 1) / L := by field_simp
    rw [e, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    linarith only [h, hL1]
  have hcP : |(c0h' : ℝ) - 1 / L| ≤ 1 / 2 ^ 52 := by
    have := abs_sub_le (c0h' : ℝ) (c0h' + c0l') (1 / L)
    rw [show (c0h' : ℝ) - (c0h' + c0l') = -c0l' by ring, abs_neg] at this
    linarith only [this, hcl', hcc']
  have iL : 1 / L ≤ 3 / 2 := by rw [div_le_iff₀ hL0]; linarith only [hL1]
  have iL' : 4 / 10 ≤ 1 / L := by rw [le_div_iff₀ hL0]; linarith only [hL2]
  have ax := abs_nonneg (val x)
  obtain ⟨t1, t2⟩ := log_cube h1
  -- `x` is not tiny
  have hxn : 2 ^ (-1022 : ℤ) * (2 / 5) ≤ |val x| := by
    have hη := two_zpow_pos (-1022)
    have e : |Real.log (1 + val x) / L| = |Real.log (1 + val x)| / L := by
      rw [abs_div, abs_of_pos hL0]
    have l : |Real.log (1 + val x)| ≤ |val x| * (101 / 100) := by
      have b := abs_sub_abs_le_abs_sub (Real.log (1 + val x)) (val x - val x ^ 2 / 2)
      have c := abs_sub (val x) (val x ^ 2 / 2)
      have d : |val x ^ 2 / 2| ≤ |val x| / 2 ^ 57 := by
        rw [abs_of_nonneg (by positivity), ← sq_abs]
        have := mul_le_mul_of_nonneg_left h1 ax
        rw [sq]; linarith only [this]
      linarith only [b, c, d, t1, ax]
    rw [e, le_div_iff₀ hL0] at hv
    have := mul_le_mul_of_nonneg_left hL1 (show (0 : ℝ) ≤ 5 / 4 * 2 ^ (-1022 : ℤ) by positivity)
    linarith only [hv, this, l, ax, hη]
  obtain ⟨fup, vup⟩ := wLpUp_spec
  obtain ⟨fhf, vhf⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  obtain ⟨f0, v0⟩ := val_w0
  push_cast at vup vhf
  have e200 : (2 : ℝ) ^ (200 : ℤ) = 2 ^ 200 := zpow_natCast _ _
  set X := val x * 2 ^ 200 with hX
  have aX : |X| = |val x| * 2 ^ 200 := by
    rw [hX, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 200 by positivity)]
  have Xhi : |X| ≤ 2 ^ 144 := by
    rw [aX, show (2 : ℝ) ^ 144 = 1 / 2 ^ 56 * 2 ^ 200 by norm_num]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have Xlo : (2 : ℝ) ^ (-824 : ℤ) ≤ |X| := by
    rw [aX, show (-824 : ℤ) = -1022 + 198 by norm_num, zpow_add₀ (by norm_num),
      show (2 : ℝ) ^ (198 : ℤ) = 2 ^ 198 from zpow_natCast _ _]
    have := mul_le_mul_of_nonneg_right hxn (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
    refine le_trans ?_ this
    rw [show (2 : ℝ) ^ 200 = 2 ^ 198 * 4 by rw [show 200 = 198 + 2 from rfl, pow_add]; norm_num]
    have := mul_nonneg (two_zpow_pos (-1022)).le (show (0 : ℝ) ≤ 2 ^ 198 by positivity)
    linarith only [this]
  have X0 : 0 ≤ |X| := abs_nonneg X
  -- the absolute errors are far below
  have eX : 1 / 2 ^ 1074 ≤ |X| / 2 ^ 200 := by
    have h : (1 : ℝ) / 2 ^ 1074 = 2 ^ (-1074 : ℤ) := by rw [zpow_neg, one_div]; congr 1
    have h' : (2 : ℝ) ^ (-824 : ℤ) / 2 ^ 200 = 2 ^ (-1024 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) 200, ← zpow_sub₀ (by norm_num)]; norm_num
    rw [h]
    refine le_trans ?_ (div_le_div_of_nonneg_right Xlo (by positivity))
    rw [h']
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have gX : OnGrid X := by
    obtain ⟨n, e, h, hn, he⟩ := onGrid_val hx
    exact ⟨n, e + 200, by rw [hX, h, zpow_add₀ (by norm_num), e200]; ring, hn, by omega⟩
  have h200 : val x * val (d64 wLpUp) = X := by rw [vup]
  obtain ⟨fxs, vxs⟩ := mulM_exact m hx fup (by
    rw [h200]; exact big145 (Xhi.trans (by norm_num))) (by rw [h200]; exact gX)
  rw [h200] at vxs
  change Fin64 (tinyXs m x) at fxs
  change val (tinyXs m x) = X at vxs
  set xs := tinyXs m x with hxs
  have w0 : val xs = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |val xs| := .inr (by
    rw [vxs]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) Xlo)
  obtain ⟨fh, hlg, hl, hh, hgr⟩ := tn_hi fxs w0 vc hg1 hg2 hg3 hc00
  set xh := hi xs 27
  rw [vxs] at hl hh
  have bc : |val (d64 A.N.c0h)| ≤ 3 / 2 := by rw [vc, abs_of_nonneg hc00]; exact hc1
  have bcl : |val (d64 A.N.c0l)| ≤ 1 / 2 ^ 26 := by rw [vcl]; exact hcl
  have q0 : |val xh * val (d64 A.N.c0h)| ≤ |X| * (3 / 2) := by
    rw [abs_mul]; exact mul_le_mul hh bc (abs_nonneg _) X0
  obtain ⟨ft, vt⟩ := mulM_spec m fh fc (big145 (q0.trans (by linarith only [Xhi])))
  rw [roundAtM_of_onGrid m hgr] at vt
  have et : tinyH A m x = ExecFloat.Binary.mul xh (d64 A.N.c0h) m := rfl
  set t := ExecFloat.Binary.mul xh (d64 A.N.c0h) m
  obtain ⟨fd, vd⟩ := subM_exact m fxs fh (big145 (by
    rw [vxs]; exact hl.trans (by linarith only [Xhi, X0]))) hlg
  rw [vxs] at vd
  set d := ExecFloat.Binary.sub xs xh m with hdd
  have q1 : |val d * val (d64 A.N.c0h)| ≤ |X| * (3 / 4) / 2 ^ 24 := by
    rw [abs_mul, vd]
    have := mul_le_mul hl bc (abs_nonneg _) (by positivity)
    linarith only [this, X0]
  have q2 : |val xs * val (d64 A.N.c0l)| ≤ |X| / 2 ^ 26 := by
    rw [abs_mul, vxs]
    have := mul_le_mul_of_nonneg_left bcl X0
    linarith only [this]
  have addE : ∀ {a b : Binary64} {B : ℝ}, Fin64 a → Fin64 b → |val a + val b| ≤ B → B ≤ 2 ^ 146 →
      Fin64 (ExecFloat.Binary.add a b m) ∧
        |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ B / 2 ^ 52 + |X| / 2 ^ 200 := by
    intro a b B fa fb hb hB
    obtain ⟨f, e⟩ := addM_err m fa fb (big145 (hb.trans hB))
    rw [two_u] at e
    have := eta_le
    exact ⟨f, by linarith only [e, this, eX, hb]⟩
  have b146 : |X| ≤ 2 ^ 146 := Xhi.trans (by norm_num)
  obtain ⟨f1, e1, b1⟩ := tn_mulE m eX fd fc q1 (by linarith only [b146, X0])
  obtain ⟨f2, e2, b2⟩ := tn_mulE m eX fxs fcl q2 (by linarith only [b146, X0])
  set p1 := ExecFloat.Binary.mul d (d64 A.N.c0h) m
  set p2 := ExecFloat.Binary.mul xs (d64 A.N.c0l) m
  have q3 : |val p1 + val p2| ≤ |X| * (11 / 10) / 2 ^ 24 := by
    have := abs_add_le (val p1) (val p2)
    linarith only [this, b1, b2, X0]
  obtain ⟨f3, e3⟩ := addE f1 f2 q3 (by linarith only [b146, X0])
  set s := ExecFloat.Binary.add p1 p2 m
  obtain ⟨f6, b6, eq⟩ := tn_quad m (A := A) hx fxs vxs aX eX h1 fch' vch' hcP iL
    (show (0 : ℝ) < 1 / L by positivity)
  set p6 := ExecFloat.Binary.mul (ExecFloat.Binary.mul xs
    (ExecFloat.Binary.mul (tinyXr x) (d64 A.P.c0h) m) m) (d64 wHalf) m
  have q7 : |val s - val p6| ≤ |X| * (12 / 10) / 2 ^ 24 := by
    have a := abs_sub (val s) (val p6)
    have b := abs_sub_abs_le_abs_sub (val s) (val p1 + val p2)
    linarith only [a, b, e3, q3, b6, X0]
  obtain ⟨f7, e7'⟩ := subM_err m f3 f6 (big145 (q7.trans (by linarith only [b146, X0])))
  rw [two_u] at e7'
  have e7 : |val (ExecFloat.Binary.sub s p6 m) - (val s - val p6)| ≤ |X| / 2 ^ 75 := by
    have := eta_le
    linarith only [e7', this, eX, q7, X0]
  have el : tinyL A m x = ExecFloat.Binary.sub s p6 m := rfl
  rw [et, el]
  set l := ExecFloat.Binary.sub s p6 m
  obtain ⟨hV, ay, yhi⟩ := tn_val (X := X) (w := val x) (L := L) (T := val t) (Lv := val l)
    (S := val s) (P1 := val p1) (P2 := val p2) (P6 := val p6) (XH := val xh) (D := val d)
    (ch := c0h) (cl := c0l) (by rw [vt, vc]) vd e7 e3 (by rwa [vc] at e1)
    (by rwa [vxs, vcl] at e2) hcc eq t1 t2 iL iL' h1 hX aX hL0
  set y := Real.log (1 + val x) / L * 2 ^ 200 with hy
  have bl : |val l| ≤ |X| / 2 ^ 21 := by
    have := abs_sub_abs_le_abs_sub (val l) (val s - val p6)
    linarith only [this, e7, q7, X0]
  obtain ⟨fE, wE⟩ := of_decodes (w := wE63) (q := 1 / 2 ^ 63) (by decide +kernel)
  push_cast at wE
  refine ⟨ft, f7, fE, wE, by norm_num, by positivity, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact hV.trans (by linarith only [ay, X0])
  · exact bl.trans (by linarith only [ay, X0])
  · have h : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-824 : ℤ) * (39 / 100) := by
      rw [show (-824 : ℤ) = -900 + 76 by norm_num, zpow_add₀ (by norm_num), mul_assoc]
      exact le_mul_of_one_le_right (two_zpow_pos _).le (by norm_num)
    exact h.trans (le_trans (mul_le_mul_of_nonneg_right Xlo (by norm_num)) ay)
  · have h : (2 : ℝ) ^ 146 ≤ 2 ^ (900 : ℤ) := by
      rw [show (2 : ℝ) ^ 146 = 2 ^ (146 : ℤ) from (zpow_natCast _ _).symm]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine le_trans ?_ h
    have : (2 : ℝ) ^ 146 = 2 ^ 144 * 4 := by norm_num
    linarith only [yhi, Xhi, this, X0]

/-! ## Back by `2^-200` -/

/-- A value `v·2^200` rounded, times `2^-200`, is `v` rounded. -/
theorem down_round (m : Mode) {w : Binary64} {v : ℝ} (fw : Fin64 w)
    (vw : val w = Model.roundAt fmt (v * 2 ^ 200) m) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|)
    (h2 : |v| ≤ 1) : Fin64 (ExecFloat.Binary.mul w (d64 wLpDown) m) ∧
      val (ExecFloat.Binary.mul w (d64 wLpDown) m) = Model.roundAt fmt v m := by
  obtain ⟨fdn, vdn⟩ := wLpDown_spec
  have e200 : (2 : ℝ) ^ (200 : ℤ) = 2 ^ 200 := zpow_natCast _ _
  have h2' : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ (200 : ℤ)| := by
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
    exact h1.trans (le_mul_of_one_le_right (abs_nonneg _)
      (one_le_zpow₀ (by norm_num) (by norm_num)))
  have k := roundAtM_mul_two_zpow m 200 h1 h2'
  rw [e200] at k
  have e : val w * val (d64 wLpDown) = Model.roundAt fmt v m := by
    rw [vw, k, vdn]; field_simp
  have g1 : OnGrid (1 : ℝ) := by
    have := onGrid_int 1 (by norm_num); rwa [Int.cast_one] at this
  have b1 : |Model.roundAt fmt v m| ≤ 1 := by
    have a := abs_le.1 h2
    refine abs_le.2 ⟨?_, ?_⟩
    · have := Model.roundAt_mono fmt a.1 m
      rwa [roundAtM_of_onGrid m (onGrid_neg g1)] at this
    · have := Model.roundAt_mono fmt a.2 m
      rwa [roundAtM_of_onGrid m g1] at this
  have big : |val w * val (d64 wLpDown)| ≤ 2 ^ (1023 : ℤ) := by
    rw [e]; exact b1.trans (one_le_zpow₀ (by norm_num) (by norm_num))
  obtain ⟨f, vr⟩ := mulM_spec m fw fdn big
  refine ⟨f, ?_⟩
  rw [vr, e]
  exact roundAtM_of_onGrid m (onGrid_roundAtM m v)

end Mathri.Log1p.AnyMode.NoFma
