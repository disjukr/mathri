/-
The rows of `Y_n` for small `x`, an order at a time, by computation, as `SmallCell` for `J_n`. The part of `-π·x^n·Y_n` without `log (x/2)` is
`tYR n (x²) = h n (x²) - 2·log 2·x^(2n)·g n (x²)`; the row is that over `2^n·(n-1)!`. The inequality of `posY` holds all the errors, those of the term
with the logarithm included, below `0.98·2^-53·π·x^n·|x·Y_n'|`.
-/
module

public import Mathri.Special.BesselN.F64.SmallCell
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

/-- `log 2·2^64`, rounded. -/
def lz : ℕ := 12786308645202655660

/-- `2^(P + 64)·t`. -/
def serT (P Y n N : ℕ) : List ℤ := add (serK P Y n N) (List.replicate n 0 ++ smul (-(2 * lz * Y ^ n)) (serA P Y n N))
def errT (P Y n N : ℕ) : ℕ := errK P Y n N + Y ^ n * (2 * (l1 (serA P Y n N) + N + 1) + 2 * lz * (N + 1))

/-- The word `k` of the order `n`. -/
def smY (n k : ℕ) : ℕ := (ProgData.SmallY.getD (16 * (n - 2) + k) 0).toNat
def tailY (n : ℕ) : List ℕ := (List.range 14).map fun k => smY n (2 + k)
def rowY (n : ℕ) : List ℕ := smY n 0 :: smY n 1 :: tailY n

/-- The scale of `x²`, in units of `2^-40`, and `x² ≤ YY`. -/
def cY (n : ℕ) : ℕ := (wz 200 (smJ n 23)).toNat / 2 ^ 160
def YY (n : ℕ) : ℕ := 2 ^ 40 / cY n + 1

/-- `z` in `[0, 1]`. -/
def argY : IV := ⟨0, 2 ^ 200, 3 * 2 ^ 146⟩

/-- `z²` times the tail: its error and four roundings of its size, in units of `2^-200`. -/
def horY (b : Bool) (n Ey : ℕ) : Bool :=
  match (horI b 200 ((tailY n).map (wI 200)) argY).bind fun r => (sqI 200 argY).bind fun q => mulI 200 q r with
  | some t => decide (t.e + 4 * (mg t.lo t.hi + t.e) / 2 ^ 53 + 2 ^ 109 ≤ Ey) && decide (mg t.lo t.hi + t.e ≤ 2 ^ 200)
  | none => false

def fitY (n N ef : ℕ) : Bool :=
  decide (smY n 0 = 0x3ff0000000000000) && decodes (smY n 1) (mkRat (wz 200 (smY n 1)) (2 ^ 200)) && decide ((wz 200 (smY n 1)).natAbs ≤ 2 ^ 200) &&
    ((tailY n).all fun w => decodes w (mkRat (wz 200 w) (2 ^ 200))) &&
    forceN (cY n) fun C => forceN (YY n) fun Y => tOK 135 Y n N && tOK 135 Y (n + 1) N &&
      force (serT 135 Y n N) fun T => forceZ (C * Y) fun a => forceZ (2 ^ 200 / (2 ^ n * (n - 1).factorial)) fun s =>
        fitOK 200 199 200 60 0 a 0 (2 ^ 40) s T 0 (rowY n) ef 9 0 9 [3, 6, 9]

/-- `8·|y·log y| ≤ 3 + 8y²`, and 3 for `y ≤ 1`, as a polynomial in `y/Y`, for `y` up to `(h/101)·Y`. -/
def lq (Y : ℕ) (h : ℤ) : List ℤ := if h * Y ≤ 101 then [3] else [3, 0, 8 * Y ^ 2]

def posY (n N ef Ey t : ℕ) : Bool :=
  decodes (smJ n 23) (mkRat (cY n) (2 ^ 40)) && decodes (smJ n 24) (mkRat (-(wz 200 (smJ n 24)).natAbs) (2 ^ 200)) &&
  forceN (wz 200 (smJ n 24)).natAbs fun c => forceN (2 ^ 200 / (2 ^ n * (n - 1).factorial)) fun s =>
  forceN (Int.natAbs (Int.ofNat (248902613312231085230521944621 * (c * s)) - 2 ^ 496) + 3 * (c * s)) fun dR =>
  forceN (cY n) fun C => forceN (YY n) fun Y => forceN (C * Y) fun a => forceZ (101 * 2 ^ 40 / a + 1) fun h =>
    decide (0 < C) && decide (2 ^ 40 ≤ a) && decide (2 ^ 200 ≤ c) && decide (c ≤ 2 ^ 255) && decide (C ≤ 2 ^ 43) &&
    force (serA 135 Y n N) fun A => force (serE 135 Y n N) fun E => force (serK 135 Y n N) fun H => force (serT 135 Y n N) fun T =>
    forceN (errT 135 Y n N) fun eT => force (parts t h) fun p =>
    posT 101 (add [-eT] T) h p && force (serK 135 Y (n + 1) N) fun H' =>
    posT 101 (add [-(2 ^ 10 * eT + errK 135 Y (n + 1) N + n * errK 135 Y n N)] (add (smul (2 ^ 10) T) (add (smul (-1) H') (smul n H)))) h p &&
    posT 101 (add (smul (2 ^ 443) (add (add (smul 7840 H') (smul (-(7840 * n)) H))
        (List.replicate (n - 1) 0 ++ smul (-(Y ^ (n - 1) * 2 ^ 64)) (add (smul 980 (mul (lq Y h) E)) (mul (add (smul 1000 (lq Y h)) [0, 11096 * Y]) (add (smul 8 A) E))))))
      (add (smul (-(8000 * dR)) T)
        [-(8000 * (2 ^ 199 * 248902613312231085230521944624 * c * (Ey + ef) + 2 ^ 496 * eT) +
          2 ^ 443 * (7840 * (errK 135 Y (n + 1) N + n * errK 135 Y n N) +
            Y ^ (n - 1) * 2 ^ 64 * (980 * (3 + 8 * Y ^ 2) * ((n + Y) * (N + 1)) + (3000 + 11096 * Y + 8000 * Y ^ 2) * ((8 + n + Y) * (N + 1))) + 500 * 2 ^ 199))])) h p

/-- The numbers of the checks. -/
def efY (n : ℕ) : ℕ := if n ≤ 10 then 2 ^ 142 else 30 * 2 ^ 142
def EyY (n : ℕ) : ℕ := (n - 1) * 2 ^ 146
def NY (n : ℕ) : ℕ := [0, 0, 18, 19, 20].getD n 22

/-- All the checks of the order `n`. -/
structure CellY (n : ℕ) : Prop where
  fit : fitY n (NY n) (efY n) = true
  hor1 : horY true n (EyY n) = true
  hor0 : horY false n (EyY n) = true
  pos : posY n (NY n) (efY n) (EyY n) 1 = true

end Mathri.Special.BesselN.F64
