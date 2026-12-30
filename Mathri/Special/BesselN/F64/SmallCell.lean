/-
The rows of `J_n` for small `x` against `g n (x²)` (`RowsTay`), an order at a time, by computation: the fit of the row, the rounding error of its tail,
and one polynomial inequality in `x²` that says that all the errors are below `0.98·2^-53·x·J_n'`. `cellJ_spec` reads the checks (`cellJ`).
-/
module

public import Mathri.Special.BesselN.F64.Fit
public import Mathri.Special.BesselN.F64.HorErr
public import Mathri.Special.BesselN.F64.ProgData
public import Mathri.Special.BesselN.F32.RowsTay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Poly Mathri.Special.BesselN Mathri.Special.RiemannZeta FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- `f ≥ 0` on `[0, h/D]`. -/
def posT (D : ℤ) (f : List ℤ) (h : ℤ) (E : List ℤ) : Bool :=
  forceZ (l1 f) fun M => force (add [-M] f) fun f' => decide (0 < h) && tiles D f' M 0 h E

theorem posT_spec {D : ℤ} {f : List ℤ} {h : ℤ} {E : List ℤ} (H : posT D f h E = true) {x : ℝ} (h0 : 0 ≤ (D : ℝ) * x) (h1 : (D : ℝ) * x ≤ h) :
    0 ≤ ev f x := by
  simp only [posT, forceZ_eq, force_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  have t := tiles_spec H.2 H.1 (by simpa using h0) h1
  rw [ev_add] at t
  have := (abs_le.1 t).1
  simp only [ev, mul_zero, add_zero] at this
  push_cast at this
  linarith only [this]

/-- `t` equal parts of `[0, h]`. -/
def parts (t : ℕ) (h : ℤ) : List ℤ := (List.range t).map fun i => h * (Int.ofNat i + 1) / Int.ofNat t

theorem rv_pv : ∀ (l : List ℕ) (h : ℝ), rv 0 l h = pvR (l.map fun w => val (ExecFloat.Binary.ofNatBits w : Binary64)) h
  | [], _ => by simp [rv, pvR]
  | a :: l, h => by
    rw [rv, List.map_cons, pvR]
    · exact congrArg _ (congrArg _ (rv_pv l h))
    · intro m _ _ h; exact absurd h (Nat.succ_ne_zero m).symm

/-! ## The rows of `J` -/

/-- The word `k` of the order `n`. -/
def smJ (n k : ℕ) : ℕ := (ProgData.SmallJ.getD (32 * (n - 2) + k) 0).toNat

/-- The scale of `x²`, in units of `2^-40`. -/
def cJ (n : ℕ) : ℕ := (wz 200 (smJ n 21)).toNat / 2 ^ 160
/-- `x² ≤ YJ`. -/
def YJ (n : ℕ) : ℕ := 2 ^ 41 / cJ n + 1

def tailJ (n : ℕ) : List ℕ := (List.range 15).map fun k => smJ n (6 + k)
def headJ (n : ℕ) : List ℕ := smJ n 0 :: smJ n 1 :: smJ n 2 :: smJ n 3 :: smJ n 4 :: smJ n 5 :: tailJ n

/-- A pair of a head up to 1 and its last places. -/
def hdOK (a c : ℕ) : Bool :=
  decodes a (mkRat (wz 200 a) (2 ^ 200)) && decodes c (mkRat (wz 200 c) (2 ^ 200)) && decide ((wz 200 a).natAbs ≤ 2 ^ 200) && decide ((wz 200 c).natAbs ≤ 2 ^ 147)

/-- The argument of the tail: `z` in `[-1, 1]`, its error below `3/2^54`. -/
def argJ : IV := ⟨-2 ^ 200, 2 ^ 200, 3 * 2 ^ 146⟩

/-- The error of the tail is at most `Eh/2^200`, its values at most 1. -/
def horJ (b : Bool) (n Eh : ℕ) : Bool :=
  match horI b 200 ((tailJ n).map (wI 200)) argJ with
  | some r => decide (r.e ≤ Eh) && decide (-2 ^ 200 ≤ r.lo - r.e) && decide (r.hi + r.e ≤ 2 ^ 200)
  | none => false

/-- The words and the fit, within `ef/2^200`. -/
def fitJ (n N ef : ℕ) : Bool :=
  hdOK (smJ n 0) (smJ n 1) && hdOK (smJ n 2) (smJ n 3) && hdOK (smJ n 4) (smJ n 5) &&
    ((tailJ n).all fun w => decodes w (mkRat (wz 200 w) (2 ^ 200))) &&
    forceN (cJ n) fun C => forceN (YJ n) fun Y => tOK 135 Y n N && tOK 135 Y (n + 1) N &&
      force (serA 135 Y n N) fun A => forceZ (C * Y) fun a => forceZ (2 ^ n * n.factorial) fun F =>
        fitOK 200 135 0 60 0 a (2 ^ 40) (2 ^ 40) F A 3 (headJ n) ef 9 (-9) 9 cutsJ
where cutsJ : List ℤ := [-3, 3, 9]

/-- All the errors against `0.98·2^-53·e n`; `g n` is positive, and `e n` at most `2^10` times it. -/
def posJ (n N ef Eh t : ℕ) : Bool :=
  decodes (smJ n 21) (mkRat (cJ n) (2 ^ 40)) && decodes (smJ n 22) (mkRat (wz 200 (smJ n 22)).toNat (2 ^ 200)) &&
  forceN (wz 200 (smJ n 22)).toNat fun c => forceN (2 ^ n * n.factorial) fun F => forceN (Int.natAbs (Int.ofNat (c * F) - 2 ^ 200)) fun dI =>
  forceN (cJ n) fun C => forceN (YJ n) fun Y => forceN (C * Y) fun a => forceZ (101 * 2 ^ 41 / a + 1) fun h =>
    decide (0 < C) && decide (2 ^ 41 ≤ a) && decide (2 ^ 100 ≤ c) && decide (c ≤ 2 ^ 200) && decide (C ≤ 2 ^ 43) &&
    force (serA 135 Y n N) fun A => force (serE 135 Y n N) fun B => force (parts t h) fun E =>
    posT 101 (add [-(N + 1)] A) h E &&
    posT 101 (add [-(2 ^ 10 * (N + 1) + (n + Y) * (N + 1) + 1)] (add (smul (2 ^ 10) A) (smul (-1) B))) h E &&
    posT 101 (add (smul (98 * 2 ^ 292) B) (add (smul (-(100 * 2 ^ 145 * dI)) A)
      (add (smul (-(100 * c * Eh)) [2 ^ 80, -(2 ^ 41 * a), a * a])
        [-(98 * 2 ^ 292 * ((n + Y) * (N + 1)) + 100 * 2 ^ 80 * (c * ef) + 100 * 2 ^ 145 * (c * F * (N + 1) + dI * (N + 1)))]))) h E

/-- The numbers of the checks. -/
def efJ : ℕ := 30 * 2 ^ 130
def EhJ : ℕ := 5500 * 2 ^ 133

/-- The terms of the series. -/
def NJ (n : ℕ) : ℕ := [0, 0, 19, 22, 23, 25, 26, 27, 27, 28, 28].getD n 29

/-- All the checks of the order `n`. -/
structure CellJ (n : ℕ) : Prop where
  fit : fitJ n (NJ n) efJ = true
  hor1 : horJ true n EhJ = true
  hor0 : horJ false n EhJ = true
  pos : posJ n (NJ n) efJ EhJ 1 = true

end Mathri.Special.BesselN.F64
