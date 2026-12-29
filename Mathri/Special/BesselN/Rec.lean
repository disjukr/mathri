/-
The solutions of Bessel's equation of every order from those of the orders 0 and 1, by the recurrence

    F (n+2) x = 2 (n+1)/x · F (n+1) x - F n x

(`sN`), with `x·F_n' = n·F_n - x·F_{n+1}` (`dN`), and an energy of them that is bounded through `x ≈ n`. With `R = x² - n² + c`,
`r = √R`, the function `v = √r·F_n` of `ξ`, `dξ = r·dx/x`, has `v'' + φ·v = 0`,

    φ = 1 - c/R + x² (x²/4 + n² - c)/R³,

and where `φ` increases, so does `v'² + φ·v²` (`en`).
-/
module

public import Mathri.Special.BesselJ.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Special.BesselJ

/-- The solution of order `n` with the solutions `f₀`, `f₁` of the orders 0 and 1. -/
noncomputable def sN (f₀ f₁ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f₀
  | 1 => f₁
  | n + 2 => fun x => 2 * (n + 1) / x * sN f₀ f₁ (n + 1) x - sN f₀ f₁ n x

/-- `x·F_n'`. -/
noncomputable def dN (f₀ f₁ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := n * sN f₀ f₁ n x - x * sN f₀ f₁ (n + 1) x

theorem sN_rec (f₀ f₁ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    sN f₀ f₁ (n + 2) x = 2 * (n + 1) / x * sN f₀ f₁ (n + 1) x - sN f₀ f₁ n x := rfl

theorem sN_deriv {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) {x : ℝ} (hx : 0 < x) : ∀ n : ℕ,
    HasDerivAt (sN f₀ f₁ n) (n / x * sN f₀ f₁ n x - sN f₀ f₁ (n + 1) x) x ∧
    HasDerivAt (sN f₀ f₁ (n + 1)) (sN f₀ f₁ n x - (n + 1) / x * sN f₀ f₁ (n + 1) x) x
  | 0 => ⟨(h.d0 x hx).congr_deriv (by simp [sN]), (h.d1 x hx).congr_deriv (by simp [sN]; ring)⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := sN_deriv h hx n
    refine ⟨b.congr_deriv ?_, ?_⟩
    · rw [sN_rec]; push_cast; ring
    · have c := (((hasDerivAt_const x (2 * ((n : ℝ) + 1))).div (hasDerivAt_id x) hx.ne').mul b).sub a
      refine (c.congr_deriv ?_)
      rw [sN_rec]; push_cast; simp only [Pi.div_apply, id]; field_simp; ring

theorem sN_has {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasDerivAt (sN f₀ f₁ n) (dN f₀ f₁ n x / x) x := by
  refine (sN_deriv h hx n).1.congr_deriv ?_
  rw [dN]; field_simp

theorem dN_has {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasDerivAt (dN f₀ f₁ n) ((n ^ 2 - x ^ 2) * sN f₀ f₁ n x / x) x := by
  obtain ⟨a, b⟩ := sN_deriv h hx n
  refine ((a.const_mul (n : ℝ)).sub ((hasDerivAt_id x).mul b)).congr_deriv ?_
  simp only [id]; field_simp; ring

/-- `x·F_n = (D_{n+1} + (n+1)·F_{n+1})`: the derivative of the next order in the previous value. -/
theorem dN_succ (f₀ f₁ : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    dN f₀ f₁ (n + 1) x = x * sN f₀ f₁ n x - (n + 1) * sN f₀ f₁ (n + 1) x := by
  rw [dN, sN_rec]; push_cast; field_simp; ring

/-! ## The energy -/

/-- `φ`, of `X = x²`, `N = n²` and `c`. -/
noncomputable def ph (N c X : ℝ) : ℝ := 1 - c / (X - N + c) + X * (X / 4 + N - c) / (X - N + c) ^ 3

/-- What makes `φ` increase from `X = N` on. -/
structure Adm (N c : ℝ) : Prop where
  N0 : 0 ≤ N
  c1 : 1 / 4 ≤ c
  c2 : 3 * N ≤ 2 * c ^ 2 + 5 / 2 * c
  c3 : 15 / 4 * N ^ 2 + c ^ 2 ≤ c ^ 3 + 9 / 2 * N * c

theorem Adm.R {N c X : ℝ} (h : Adm N c) (hX : N ≤ X) : 0 < X - N + c := by linarith only [h.c1, hX]

/-- The derivative of `φ` in `X`. -/
noncomputable def dph (N c X : ℝ) : ℝ :=
  (c * (X - N + c) ^ 2 - 3 * X * (X / 4 + N - c) + (X - N + c) * (X / 2 + N - c)) / (X - N + c) ^ 4

theorem dph_nonneg {N c X : ℝ} (h : Adm N c) (hX : N ≤ X) : 0 ≤ dph N c X := by
  refine div_nonneg ?_ (pow_nonneg (h.R hX).le _)
  have hY : 0 ≤ X - N := sub_nonneg.2 hX
  have a := mul_nonneg (sub_nonneg.2 h.c1) (sq_nonneg (X - N))
  have b := mul_nonneg (sub_nonneg.2 h.c2) hY
  have e : c * (X - N + c) ^ 2 - 3 * X * (X / 4 + N - c) + (X - N + c) * (X / 2 + N - c) =
    (c - 1 / 4) * (X - N) ^ 2 + (2 * c ^ 2 + 5 / 2 * c - 3 * N) * (X - N) + (c ^ 3 + 9 / 2 * N * c - (15 / 4 * N ^ 2 + c ^ 2)) := by ring
  rw [e]; linarith only [a, b, h.c3]

theorem ph_has {N c X : ℝ} (h : X - N + c ≠ 0) : HasDerivAt (ph N c) (dph N c X) X := by
  have hR : HasDerivAt (fun X : ℝ => X - N + c) 1 X := ((hasDerivAt_id X).sub_const N).add_const c
  have a := ((hasDerivAt_const X c).div hR h)
  have b := ((hasDerivAt_id X).mul ((((hasDerivAt_id X).div_const 4).add_const N).sub_const c)).div (hR.pow 3) (pow_ne_zero 3 h)
  refine (((hasDerivAt_const X (1 : ℝ)).sub a).add b).congr_deriv ?_
  simp only [dph, id, Pi.mul_apply, Pi.pow_apply]
  field_simp; ring

/-- `v'² + φ·v²`, with `F` and `D = x·F'` at `x`. -/
noncomputable def en (N c x F D : ℝ) : ℝ :=
  √(x ^ 2 - N + c) * ((D + x ^ 2 / (2 * (x ^ 2 - N + c)) * F) ^ 2 / (x ^ 2 - N + c) + ph N c (x ^ 2) * F ^ 2)

theorem en_has {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) (n : ℕ) {c x : ℝ} (hx : 0 < x) (hR : 0 < x ^ 2 - (n : ℝ) ^ 2 + c) :
    HasDerivAt (fun x => en (n ^ 2) c x (sN f₀ f₁ n x) (dN f₀ f₁ n x))
      (√(x ^ 2 - (n : ℝ) ^ 2 + c) * (dph (n ^ 2) c (x ^ 2) * (2 * x)) * sN f₀ f₁ n x ^ 2) x := by
  have hF := sN_has h hx n
  have hD := dN_has h hx n
  have hX : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hr : HasDerivAt (fun x : ℝ => x ^ 2 - (n : ℝ) ^ 2 + c) (2 * x) x := (hX.sub_const _).add_const _
  have hs := hr.sqrt hR.ne'
  have hp : HasDerivAt (fun x : ℝ => ph (n ^ 2) c (x ^ 2)) (dph (n ^ 2) c (x ^ 2) * (2 * x)) x :=
    HasDerivAt.comp (h₂ := ph (n ^ 2) c) (h := fun x : ℝ => x ^ 2) x (ph_has hR.ne') hX
  have ha := hX.div (hr.const_mul 2) (by positivity)
  have hE := hs.mul ((((hD.add (ha.mul hF)).pow 2).div hr hR.ne').add (hp.mul (hF.pow 2)))
  refine hE.congr_deriv ?_
  have s2 : √(x ^ 2 - (n : ℝ) ^ 2 + c) ^ 2 = x ^ 2 - (n : ℝ) ^ 2 + c := Real.sq_sqrt hR.le
  have s0 : √(x ^ 2 - (n : ℝ) ^ 2 + c) ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, ph]
  generalize sN f₀ f₁ n x = F
  generalize dN f₀ f₁ n x = D
  generalize dph (↑n ^ 2) c (x ^ 2) = Q
  generalize hs' : √(x ^ 2 - (n : ℝ) ^ 2 + c) = s at *
  generalize hR' : x ^ 2 - (n : ℝ) ^ 2 + c = R at *
  have hN : (n : ℝ) ^ 2 = x ^ 2 + c - R := by linarith only [hR']
  have hx0 := hx.ne'
  have hR0 := hR.ne'
  rw [show 2 * x / (2 * s) = x * s / R by rw [← s2]; field_simp, hN]
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  field_simp
  ring

end Mathri.Special.BesselN
