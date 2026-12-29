/-
A power `x^y` for the sum of `zeta(s, q)`, as a pair `T + W` scaled by `2^K` (`Mathri.Special.F64.PowPair`),
from a double `X` next to `x` and the small `dl = log2 x - log2 X` (`pk_spec`); and how a term is added to the
running sum (`addF`).
-/
module

public import Mathri.Special.F64.PowPair
public import Mathri.Special.Zeta.F64.Data
public import Mathri.Pow.F64.CR.FastPow
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.SelP0Inst
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddIn rOf In ddIn_specR)
open Mathri.Special.F64.PowPair (pw pwIR pwIR_eval Pw pw_spec pw_one)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The table of the logarithm. -/
abbrev TL : List (BitVec 64) := CR.DdData.T
/-- The table of the power of two. -/
abbrev TE : List (BitVec 64) := Exp2.F64.P0.Data.T256

/-- `2^K x^y` as `(T, W)`, and `th` next to `y·log2 x`, for `log2 x = log2 X + dl`. -/
def pkF (b : Bool) (up : BitVec 64) (thr y dl X : Binary64) : Binary64 × Binary64 × Binary64 :=
  pw (!b) TE up thr y (rOf (!b) TL X) (ddIn TL X).2.1 ((ddIn TL X).2.2 + dl)

/-- The kernel as a call. -/
def callPw (b : Bool) {Γ : List Ty} (up : Exp Γ .u64) (thr y r s0 ll : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64]) :=
  .call (ps := [.u64, .f64, .f64, .f64, .f64, .f64]) (params := ["up", "thr", "y", "r", "s0", "ll"])
    (if b then "zeta_exp2" else "zeta_exp2_nofma") .hot (pwIR (!b) TE)
    (.tcons up (.tcons thr (.tcons y (.tcons r (.tcons s0 (.tcons ll .tnil))))))

/-- `pkF`, a function of `(up, thr, y, dl, X)`: on `[X, dl, y, thr, up]`. -/
def pkIR (b : Bool) : Exp [.f64, .f64, .f64, .f64, .u64] (.tup [.f64, .f64, .f64]) :=
  ddInIR (!b) TL (callPw b (v# 10) (v# 9) (v# 8) (v# 2) (v# 1) (.add64 (v# 0) (v# 7)))

/-- A tuple of the program. -/
abbrev t3 (p : Binary64 × Binary64 × Binary64) : (Ty.tup [.f64, .f64, .f64]).denote := (p.1, p.2.1, p.2.2, ())

theorem pkIR_eval (b : Bool) (up : BitVec 64) (thr y dl X : Binary64) :
    (pkIR b).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons X (.cons dl (.cons y (.cons thr (.cons up .nil))))) =
      t3 (pkF b up thr y dl X) := by
  unfold pkIR
  rw [ddInIR_eval (!b) TL X _ (f := fun r s0 ll => t3 (pw (!b) TE up thr y r s0 (ll + dl)))]
  · rfl
  · intro ll s0 r i u ix
    exact pwIR_eval (!b) TE up thr y r s0 (ll + dl)

/-! ## The logarithm -/

private theorem rn (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 :=
  weaken_η (roundAt_err z)

/-- The same number plus a zero. -/
private theorem add_zero' {a d : Binary64} (fa : Fin64 a) (fd : Fin64 d) (h : val d = 0) (h1 : |val a| ≤ 1) :
    Fin64 (a + d) ∧ val (a + d) = val a := by
  have f : Fin64 (a + d) := add_fin fa fd (by rw [h, add_zero]; exact h1.trans (by norm_num))
  exact ⟨f, by rw [add_val f, h, add_zero]; exact roundAt_of_onGrid (onGrid_val fa)⟩

/-- The logarithm of `x`, next to that of `X`. -/
private theorem inL_shift {X x d : ℝ} {r s0 ll dl : Binary64} (H : In X r s0 ll) (hX : 1 + 1 / 300 ≤ X) (fd : Fin64 dl)
    (vd : val dl = d) (d1 : |d| ≤ 1 / 2 ^ 42) (h : |Real.logb 2 x - Real.logb 2 X - d| ≤ 1 / 2 ^ 93) :
    InL (Real.logb 2 x) r s0 (ll + dl) := by
  have X0 : Real.logb 2 X ≠ 0 := (Real.logb_pos (by norm_num) (by linarith only [hX])).ne'
  have base := inL_of_in X0 H
  obtain ⟨fr, fs, ft, hr, -, cs⟩ := H
  rcases cs with ⟨-, -, e⟩ | ⟨g, b1, b2, b3, b4, -⟩
  · exfalso
    have r1 := (abs_le.1 hr).1
    have r2 := (abs_le.1 hr).2
    have := Real.logb_injOn_pos (b := 2) (by norm_num) (show X ∈ Set.Ioi 0 from by
      rw [Set.mem_Ioi]; linarith only [hX]) (show 1 + val r ∈ Set.Ioi 0 from by rw [Set.mem_Ioi]; linarith only [r1]) e
    linarith only [this, hX, r2]
  · have s := (abs_add_le (val ll) (val dl)).trans (add_le_add b3 (vd ▸ d1))
    have fl : Fin64 (ll + dl) := add_fin ft fd (s.trans (by norm_num))
    have e := rn (val ll + val dl)
    rw [← add_val fl] at e
    have e2 := abs_le_of_sub e
    refine ⟨fr, fs, fl, hr, base.gr, base.r0, .inr ⟨g, b1, b2, by linarith only [e2, s], ?_⟩⟩
    have q := sq_nonneg (val r)
    rw [show val s0 + val (ll + dl) + Real.logb 2 (1 + val r) - Real.logb 2 x =
      (val s0 + val ll + Real.logb 2 (1 + val r) - Real.logb 2 X) + (val (ll + dl) - (val ll + val dl)) -
        (Real.logb 2 x - Real.logb 2 X - val dl) by ring]
    rw [← vd] at h
    have t1 := abs_sub ((val s0 + val ll + Real.logb 2 (1 + val r) - Real.logb 2 X) + (val (ll + dl) - (val ll + val dl)))
      (Real.logb 2 x - Real.logb 2 X - val dl)
    have t2 := abs_add_le (val s0 + val ll + Real.logb 2 (1 + val r) - Real.logb 2 X) (val (ll + dl) - (val ll + val dl))
    linarith only [t1, t2, h, b4, e, s, q]

/-! ## The promise -/

/-- `T + W` stands for `Y`, or `0` for a dropped term, of at most `2^-879`. -/
structure Trm (Y : ℝ) (T W : Binary64) : Prop where
  fT : Fin64 T
  fW : Fin64 W
  Y0 : 0 < Y
  T0 : 0 ≤ val T
  aW : |val W| ≤ 16 / 10000 * val T
  cs : (val T = 0 ∧ Y ≤ (2 : ℝ) ^ (-879 : ℤ)) ∨
    ((2 : ℝ) ^ (-882 : ℤ) ≤ val T ∧ |Y - (val T + val W)| ≤ val T * (1 / 2 ^ 55 - 1 / 2 ^ 62))

/-- The scale, by whether `q > 1`. -/
structure Scl (up : BitVec 64) (thr : Binary64) (K : ℤ) : Prop where
  ft : Fin64 thr
  cs : (up = 0#64 ∧ K = 0 ∧ val thr = -880) ∨ (up = 0x10000#64 ∧ K = 256 ∧ val thr = -1136)

theorem Trm.of_pw {X K t : ℝ} {P : Binary64 × Binary64 × Binary64} (h : Pw X K t P) (ht : t + K = -880) :
    Trm ((2 : ℝ) ^ (X + K)) P.1 P.2.1 ∧ (val P.2.2 < t → val P.1 = 0) ∧ (t ≤ val P.2.2 → val P.1 ≠ 0) := by
  have Y0 := Mathri.Real.two_rpow_pos (X + K)
  rcases h.cs with ⟨a, b, c⟩ | ⟨a, b, -, d, e⟩
  · refine ⟨⟨h.fT, h.fW, Y0, b.ge, by rw [b, c]; norm_num, .inl ⟨b, ?_⟩⟩, fun _ => b, fun g => (not_lt.2 g a).elim⟩
    have n := (abs_le.1 h.near).1
    have := Mathri.Real.two_rpow_le (x := X + K) (y := ((-879 : ℤ) : ℝ)) (by push_cast; linarith only [n, a, ht])
    rw [Real.rpow_intCast] at this
    exact this
  · have T0 : 0 < val P.1 := (two_zpow_pos _).trans_le b
    exact ⟨⟨h.fT, h.fW, Y0, T0.le, d, .inr ⟨b, e⟩⟩,
      fun g => (not_lt.2 a g).elim, fun _ => T0.ne'⟩

/-- **A term.** -/
theorem pk_spec (b : Bool) {up : BitVec 64} {thr y dl X : Binary64} {K : ℤ} (S : Scl up thr K) (fX : Fin64 X)
    (hX : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X) (fd : Fin64 dl) {x : ℝ} (x0 : 0 < x)
    (h : (val dl = 0 ∧ x = val X) ∨ (1 + 1 / 300 ≤ val X ∧ |val dl| ≤ 1 / 2 ^ 42 ∧
      |Real.logb 2 x - Real.logb 2 (val X) - val dl| ≤ 1 / 2 ^ 93))
    (fy : Fin64 y) (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2048) (one : val X = 1 → K = 0)
    (hi : val y * Real.logb 2 x + K ≤ 900) :
    Trm (2 ^ K * x ^ val y) (pkF b up thr y dl X).1 (pkF b up thr y dl X).2.1 ∧
      Fin64 (pkF b up thr y dl X).2.2 ∧ |val (pkF b up thr y dl X).2.2 - val y * Real.logb 2 x| ≤ 1 / 70 ∧
      (val (pkF b up thr y dl X).2.2 < -880 - K → val (pkF b up thr y dl X).1 = 0) ∧
      (-880 - K ≤ (val (pkF b up thr y dl X).2.2 : ℝ) → val (pkF b up thr y dl X).1 ≠ 0) := by
  have H := ddIn_specR (!b) CR.DdData.ok fX hX
  have eY : (2 : ℝ) ^ (val y * Real.logb 2 x + K) = 2 ^ K * x ^ val y := by
    rw [Mathri.Real.two_rpow_add, Real.rpow_intCast, mul_comm (val y), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) x0, mul_comm]
  have vt : val thr = -880 - K := by rcases S.cs with ⟨-, k, t⟩ | ⟨-, k, t⟩ <;> rw [k, t] <;> norm_num
  have fin : ∀ P, Pw (val y * Real.logb 2 x) K (-880 - K) P → Trm (2 ^ K * x ^ val y) P.1 P.2.1 ∧
      Fin64 P.2.2 ∧ |val P.2.2 - val y * Real.logb 2 x| ≤ 1 / 70 ∧ (val P.2.2 < -880 - K → val P.1 = 0) ∧
      (-880 - K ≤ (val P.2.2 : ℝ) → val P.1 ≠ 0) := fun P hP => by
    obtain ⟨a, b, c⟩ := Trm.of_pw hP (by ring)
    rw [eY] at a
    exact ⟨a, hP.fth, hP.near, b, c⟩
  have go : InL (Real.logb 2 x) (rOf (!b) TL X) (ddIn TL X).2.1 ((ddIn TL X).2.2 + dl) →
      Pw (val y * Real.logb 2 x) K (-880 - K) (pkF b up thr y dl X) := fun I =>
    pw_spec (!b) Exp2.F64.P0.Data.tab256OK CR.DdData.expOK I fy y1 y2 (by rw [sub_self, abs_zero]; positivity)
      (S.cs.imp (fun c => ⟨c.1, c.2.1⟩) fun c => ⟨c.1, c.2.1⟩) S.ft vt
      (by rcases S.cs with ⟨-, k, -⟩ | ⟨-, k, -⟩ <;> rw [k] <;> norm_num) (by linarith only []) hi
  rcases h with ⟨d0, e⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨fl, vl⟩ := add_zero' H.ft fd d0 (by
      rcases H.cs with ⟨-, z, -⟩ | ⟨-, -, -, g, -⟩
      · rw [z, abs_zero]; norm_num
      · exact g.trans (by norm_num))
    have H' : In (val X) (rOf (!b) TL X) (ddIn TL X).2.1 ((ddIn TL X).2.2 + dl) :=
      ⟨H.fr, H.fs, fl, H.hr, H.gr, by rw [vl]; exact H.cs⟩
    by_cases c : Real.logb 2 (val X) = 0
    · have X1 : val X = 1 := by
        have := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (e ▸ x0)
        rw [c, Real.rpow_zero] at this; exact this.symm
      have k0 := one X1
      have z : val (rOf (!b) TL X) = 0 ∧ val (ddIn TL X).2.1 = 0 ∧ val ((ddIn TL X).2.2 + dl) = 0 := by
        rcases H'.cs with ⟨z1, z2, g⟩ | ⟨-, -, -, -, -, g⟩
        · have r1 := (abs_le.1 H.hr).1
          rw [c] at g
          have := Real.rpow_logb (b := 2) (x := 1 + val (rOf (!b) TL X)) (by norm_num) (by norm_num) (by linarith only [r1])
          rw [← g, Real.rpow_zero] at this
          exact ⟨by linarith only [this], z1, z2⟩
        · rw [c, abs_zero] at g; norm_num at g
      refine fin _ ?_
      have up0 : up = 0#64 := by
        rcases S.cs with c | c
        · exact c.1
        · exact absurd (k0.symm.trans c.2.1) (by norm_num)
      have := pw_one (!b) Mathri.Pow.F64.SelP0Inst.tabZ (y := y) (thr := thr) ⟨H.fr, z.1⟩ ⟨H.fs, z.2.1⟩ ⟨fl, z.2.2⟩ fy y2
        S.ft vt (by rw [k0]; norm_num)
      rw [e, c, mul_zero, k0]
      rw [k0] at this
      unfold pkF
      rw [up0]
      exact_mod_cast this
    · exact fin _ (go (by rw [e]; exact inL_of_in c H'))
  · exact fin _ (go (inL_shift H h1 fd rfl h2 h3))

/-- `th` of a power of any size. -/
theorem pk_th (b : Bool) (up : BitVec 64) (thr : Binary64) {y dl X : Binary64} (fX : Fin64 X)
    (hX : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X) (fd : Fin64 dl) (d0 : val dl = 0) (fy : Fin64 y) (y1 : 1 / 2 ^ 70 ≤ |val y|)
    (y2 : |val y| ≤ 2048) (hl : Real.logb 2 (val X) ≠ 0) :
    Fin64 (pkF b up thr y dl X).2.2 ∧ |val (pkF b up thr y dl X).2.2 - val y * Real.logb 2 (val X)| ≤ 1 / 70 := by
  have H := ddIn_specR (!b) CR.DdData.ok fX hX
  obtain ⟨fl, vl⟩ := add_zero' H.ft fd d0 (by
    rcases H.cs with ⟨-, z, -⟩ | ⟨-, -, -, g, -⟩
    · rw [z, abs_zero]; norm_num
    · exact g.trans (by norm_num))
  have H' : In (val X) (rOf (!b) TL X) (ddIn TL X).2.1 ((ddIn TL X).2.2 + dl) :=
    ⟨H.fr, H.fs, fl, H.hr, H.gr, by rw [vl]; exact H.cs⟩
  exact Mathri.Special.F64.PowPair.th_near (!b) (inL_of_in hl H') fy y1 y2 (by rw [sub_self, abs_zero]; positivity)

end Mathri.Special.Zeta.F64
