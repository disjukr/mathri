/-
The equation of `I_v` scaled, in polynomials. For `x > 0`, `R = √(x² + (v+½)²)`, `s = 1/(1+R)` and `p = (v+½)/R`, put
`I_v(x) = e^E/√(2πR)·T(s, p)`. With `θ = x·d/dx`, `c² = 1 - p²`: `θs = -s(1-s)c²`, `θp = -p·c²`, and `θT = -c²·D` for
`D = (1-s)·(s·T_s) + p·T_p`; Bessel's equation is `(2p² + 2A)·D + θD - p·(1 - 5p/4)·T = 0`, `A = R - p/2 - c²/2`.
For a polynomial `T` in `a = 3s/2` and `p`, `iL T` is `-54s` times the left side and `iW T` is `54(1-s)·(p + s(1-s))·T`, the scale that the
residual is measured by: `x·d/dx(p + s) = -c²·(p + s(1-s))`.
-/
module

public import Mathri.Special.BesselV.Pol
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN

/-- `3·((1-s)·a∂/∂a + p∂/∂p)`: `-3/c²·θ`. -/
def iX (Za Zp : List (List ℤ)) : List (List ℤ) := add2 (mul2 [[3], [-2]] Za) (mul2 [[3]] Zp)

/-- `-54s·((2p² + 2A)·D + θD - p·(1 - 5p/4)·T)`. -/
def iL (T : List (List ℤ)) : List (List ℤ) :=
  force2 (tA T) fun t => force2 (tB T) fun e =>
    force2 (iX (tA t) (tB t)) fun X => force2 (iX (tA e) (tB e)) fun Y =>
      force2 (iX t e) fun D => force2 (mul2 [[-36], [36, 12, -36]] D) fun q₁ =>
        force2 (add2 (mul2 [[], [-6], [4]] t) (add2 (mul2 [[3], [-2]] X) (mul2 [[3]] Y))) fun q₂ =>
          add2 q₁ (add2 (mul2 [[], [4, 0, -4]] q₂) (mul2 [[], [0, 36, -45]] T))

/-- `54(1-s)·(p + s(1-s))·T`. -/
def iW (T : List (List ℤ)) : List (List ℤ) := mul2 [[0, 54], [36, -36], [-48], [16]] T

theorem iX_ev (a p : ℝ) (Za Zp : List (List ℤ)) : ev2 a p (iX Za Zp) = 3 * ((1 - 2 * a / 3) * ev2 a p Za + ev2 a p Zp) := by
  simp only [iX, add2_ev, mul2_ev, ev2, ev1]; push_cast; ring

theorem iW_ev {a p s : ℝ} (hs : a = 3 / 2 * s) (T : List (List ℤ)) :
    ev2 a p (iW T) = 54 * ((1 - s) * (p + s * (1 - s)) * ev2 a p T) := by
  subst hs; simp only [iW, mul2_ev, ev2, ev1]; push_cast; ring

/-- `s·A` is `(1-s) - s(p + c²)/2`; `Dt` stands for `θD`. -/
theorem iL_ev {a p s D Dt : ℝ} (hs : a = 3 / 2 * s) (T : List (List ℤ)) (hD : D = (1 - s) * ev2 a p (tA T) + ev2 a p (tB T))
    (hDt : Dt = s * (1 - s) * (1 - p ^ 2) * ev2 a p (tA T)
      + (1 - s) * (-(1 - p ^ 2) * ((1 - s) * ev2 a p (tA (tA T)) + ev2 a p (tB (tA T))))
      + -(1 - p ^ 2) * ((1 - s) * ev2 a p (tA (tB T)) + ev2 a p (tB (tB T)))) :
    ev2 a p (iL T) = -54 *
      ((2 * s * p ^ 2 + 2 * ((1 - s) - s * (p + (1 - p ^ 2)) / 2)) * D + s * Dt - s * p * (1 - 5 * p / 4) * ev2 a p T) := by
  simp only [iL, force2_eq, add2_ev, mul2_ev, iX_ev, ev2, ev1]
  subst hD hDt hs
  push_cast
  ring

end Mathri.Special.BesselV
