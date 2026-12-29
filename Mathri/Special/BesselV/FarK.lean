/-
The equation of `K_v` scaled, in polynomials. For `x > 0`, `R = √(x² + (v+½)²)`, `s = 1/(1+R)` and `p = (v+½)/R = 2h/(1+h²)`, put
`K_v(x) = √(π/(2R))·e^(-E)·T(s, h)`. With `θ = x·d/dx`, `c = x/R`: `θs = -s(1-s)c²`, `θh = -h·c`, and `θT = -c·D` for
`D = (1-s)c·(s·T_s) + h·T_h`; Bessel's equation is `(p² + 2A)·D + θD + c·p·(1 + 5p/4)·T = 0`, `A = -(R - p/2) - c²/2`.
For a polynomial `T` in `a = 3s` and `h`, `kL T` is `-27(1+h²)³·s` times the left side and `kW T` is `27(1+h²)³·(1-s)·(h + s(1-s)c)·T`,
the scale that the residual is measured by: `x·d/dx(h + s) = -c·(h + s(1-s)c)`.
-/
module

public import Mathri.Special.BesselV.Pol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN

/-- `3(1+h²)·((1-s)c·a∂/∂a + h∂/∂h)`: `-3(1+h²)/c·θ`. -/
def kX (Za Zh : List (List ℤ)) : List (List ℤ) := add2 (mul2 [[3, 0, -3], [-1, 0, 1]] Za) (mul2 [[3, 0, 3]] Zh)

/-- `-27(1+h²)³·s·((p² + 2A)·D + θD + c·p·(1 + 5p/4)·T)`. -/
def kL (T : List (List ℤ)) : List (List ℤ) :=
  force2 (tA T) fun t => force2 (tB T) fun e =>
    force2 (kX (tA t) (tB t)) fun X => force2 (kX (tA e) (tB e)) fun Y =>
      force2 (kX t e) fun D => force2 (mul2 [[18, 0, 36, 0, 18], [-3, -6, -30, -6, -3]] D) fun q₁ =>
        force2 (add2 (mul2 [[0, 0, -36, 0, 36], [-3, 0, 21, 0, -21, 0, 3], [1, 0, -3, 0, 3, 0, -1]] t)
          (add2 (mul2 [[3, 0, -6, 0, 3], [-1, 0, 2, 0, -1]] X) (mul2 [[3, 0, 0, 0, -3]] Y))) fun q₂ =>
          add2 q₁ (add2 ([] :: q₂) (mul2 [[], [0, -18, -45, 0, 45, 18]] T))

/-- `27(1+h²)³·(1-s)·(h + s(1-s)c)·T`. -/
def kW (T : List (List ℤ)) : List (List ℤ) :=
  mul2 [[0, 27, 0, 81, 0, 81, 0, 27], [9, -9, 9, -27, -9, -27, -9, -9], [-6, 0, -6, 0, 6, 0, 6], [1, 0, 1, 0, -1, 0, -1]] T

theorem kX_ev (a h : ℝ) (Za Zh : List (List ℤ)) :
    ev2 a h (kX Za Zh) = 3 * (1 + h ^ 2) * ((1 - a / 3) * ((1 - h ^ 2) / (1 + h ^ 2)) * ev2 a h Za + ev2 a h Zh) := by
  have : (1 + h ^ 2) ≠ 0 := by positivity
  simp only [kX, add2_ev, mul2_ev, ev2, ev1]
  push_cast
  field_simp
  ring

theorem kW_ev {a h s c : ℝ} (hs : a = 3 * s) (hc : c = (1 - h ^ 2) / (1 + h ^ 2)) (T : List (List ℤ)) :
    ev2 a h (kW T) = 27 * (1 + h ^ 2) ^ 3 * ((1 - s) * (h + s * (1 - s) * c) * ev2 a h T) := by
  have : (1 + h ^ 2) ≠ 0 := by positivity
  subst hs hc
  simp only [kW, mul2_ev, ev2, ev1]
  push_cast
  field_simp
  ring

/-- `s·A` is `-(1-s) + s(p - c²)/2`; `Dt` stands for `θD`. -/
theorem kL_ev {a h s c p D Dt : ℝ} (hs : a = 3 * s) (hc : c = (1 - h ^ 2) / (1 + h ^ 2)) (hp : p = 2 * h / (1 + h ^ 2))
    (T : List (List ℤ)) (hD : D = (1 - s) * c * ev2 a h (tA T) + ev2 a h (tB T))
    (hDt : Dt = (s * (1 - s) * c ^ 3 + (1 - s) * c * p ^ 2) * ev2 a h (tA T)
      + (1 - s) * c * (-c * ((1 - s) * c * ev2 a h (tA (tA T)) + ev2 a h (tB (tA T))))
      + -c * ((1 - s) * c * ev2 a h (tA (tB T)) + ev2 a h (tB (tB T)))) :
    ev2 a h (kL T) = -(27 * (1 + h ^ 2) ^ 3) *
      ((s * p ^ 2 + 2 * (-(1 - s) + s * (p - c ^ 2) / 2)) * D + s * Dt + s * c * p * (1 + 5 * p / 4) * ev2 a h T) := by
  have : (1 + h ^ 2) ≠ 0 := by positivity
  simp only [kL, force2_eq, add2_ev, mul2_ev, kX_ev, ev2, ev1]
  generalize ev2 a h (tA (tA T)) = x₁ at *
  generalize ev2 a h (tB (tA T)) = x₂ at *
  generalize ev2 a h (tA (tB T)) = x₃ at *
  generalize ev2 a h (tB (tB T)) = x₄ at *
  generalize ev2 a h (tA T) = x₅ at *
  generalize ev2 a h (tB T) = x₆ at *
  generalize ev2 a h T = x₇ at *
  subst hD hDt hs hc hp
  push_cast
  field_simp
  ring

end Mathri.Special.BesselV
