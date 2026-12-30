/-
Langer's variable on cells of `σ`: bounds of `Z`, of `K = Z/σ`, of `S = d(ln x)/dσ` and of `c = S'/(2S²)`, which is `x·φ'/φ` for `φ` proportional to
`√S` (`Sg.ok_spec`), and `Z` increases (`kz_mono`).
-/
module

public import Mathri.Special.BesselN.F64.FitZ
import Mathri.Special.BesselN.F64.Cert.TransZ
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly Mathri.Special.BesselN
open TransForm (TF)
open Border (kk)

theorem kz_eq (σ : ℝ) : zf 100 (0 :: TransData.kZ) σ = σ * kk σ := Border.zf_eq σ

theorem kz_mono : StrictMonoOn (fun σ => σ * kk σ) (Set.Icc (-129 / 200) (133 / 200)) := by
  have e : (fun σ => σ * kk σ) = zf 100 (0 :: TransData.kZ) := funext fun σ => (kz_eq σ).symm
  rw [e]
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (zf_has _ _ x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(zf_has _ _ x).deriv]
  exact (Cert.TransZ.ok hx.1.le hx.2.le).z₁

/-- `x·φ'/φ`. -/
noncomputable def cφ (σ : ℝ) : ℝ := TF.L σ / (2 * TF.S σ)

/-- A cell `[s₀, s₁]/2^20` and bounds in units of `2^-20`. -/
structure Sg where
  s₀ : ℤ
  s₁ : ℤ
  Zl : ℤ
  Zh : ℤ
  Kl : ℤ
  Kh : ℤ
  Sl : ℤ
  Sh : ℤ
  cl : ℤ
  ch : ℤ

/-- The sum of the coefficients below 0. -/
def negs : List ℤ → ℤ
  | [] => 0
  | c :: l => min c 0 + negs l

/-- `T ≥ 0` on `[0, 1]`. -/
def nnT (T : Ta) : Bool :=
  T.frc fun T => match T.p with
    | [] => false
    | c :: l => decide ((T.e : ℤ) ≤ c + negs l)

/-- `k/2^20`. -/
def c20 (k : ℤ) : Ta := ⟨[k * 2 ^ 80], 0⟩

def Sg.ok (r : Sg) : Bool :=
  decide (r.s₀ < r.s₁) && decide (-676331 ≤ r.s₀) && decide (r.s₁ ≤ 697303) &&
    force [r.s₀ * 2 ^ 80, (r.s₁ - r.s₀) * 2 ^ 80] fun s => (Ta.ev 100 5 ⟨s, 0⟩ TransData.kZ).frc fun K =>
      (Ta.ev 100 5 ⟨s, 0⟩ (deriv (0 :: TransData.kZ))).frc fun Z₁ => (Ta.ev 100 5 ⟨s, 0⟩ (deriv (deriv (0 :: TransData.kZ)))).frc fun Z₂ =>
        (Ta.mul 100 5 ⟨s, 0⟩ K).frc fun Z => ((c20 (2 ^ 20)).sub (Ta.mul 100 5 Z Z)).frc fun W => (Ta.mul 100 5 Z₁ Z₁).frc fun Q =>
          ((Ta.mul 100 5 Z₂ W).add ((Ta.mul 100 5 Z Q).smul 2)).frc fun N =>
            nnT (Z.sub (c20 r.Zl)) && nnT ((c20 r.Zh).sub Z) && nnT (K.sub (c20 r.Kl)) && nnT ((c20 r.Kh).sub K) &&
              nnT (Z₁.sub (Ta.mul 100 5 (c20 r.Sl) W)) && nnT ((Ta.mul 100 5 (c20 r.Sh) W).sub Z₁) &&
              nnT (N.sub (Ta.mul 100 5 (c20 (2 * r.cl)) Q)) && nnT ((Ta.mul 100 5 (c20 (2 * r.ch)) Q).sub N)

theorem negs_le {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) : ∀ l : List ℤ, ((negs l : ℤ) : ℝ) ≤ y * ev1 y l ∧ ((negs l : ℤ) : ℝ) ≤ 0
  | [] => by simp [negs, ev1]
  | c :: l => by
    obtain ⟨h, h'⟩ := negs_le y0 y1 l
    rw [negs, ev1]; push_cast
    have a : min (c : ℝ) 0 ≤ y * c := by
      rcases le_total 0 (c : ℝ) with k | k
      · rw [min_eq_right k]; exact mul_nonneg y0 k
      · rw [min_eq_left k]; have := mul_le_mul_of_nonpos_right y1 k; linarith only [this]
    have b : ((negs l : ℤ) : ℝ) ≤ y * (y * ev1 y l) := by
      rcases le_total 0 (y * ev1 y l) with k | k
      · exact h'.trans (mul_nonneg y0 k)
      · have := mul_le_mul_of_nonpos_right y1 k; linarith only [this, h]
    exact ⟨by linarith only [a, b], add_nonpos (min_le_right _ _) h'⟩

theorem nnT_ok {P : ℕ} {T : Ta} {y v : ℝ} (h : TIn P T y v) (y0 : 0 ≤ y) (y1 : y ≤ 1) (H : nnT T = true) : 0 ≤ v := by
  rw [nnT, Ta.frc_eq] at H
  split at H
  · simp at H
  rename_i c l e
  have H := of_decide_eq_true H
  have H : (T.e : ℝ) ≤ c + negs l := by exact_mod_cast H
  rw [TIn, e, ev1] at h
  have a := (abs_le.1 h).1
  have b := (negs_le y0 y1 l).1
  refine nonneg_of_mul_nonneg_right (a := 2 ^ P) (by linarith only [H, a, b]) (by positivity)

theorem c20_in (k : ℤ) (y : ℝ) : TIn 100 (c20 k) y (k / 2 ^ 20) := by
  rw [TIn, c20]; simp only [ev1]
  rw [show (2 : ℝ) ^ 100 * (k / 2 ^ 20) - ((k * 2 ^ 80 : ℤ) + y * 0) = 0 by push_cast; ring]; simp

/-- What a cell says. -/
structure Sg.Good (r : Sg) (σ : ℝ) : Prop where
  z : |σ * kk σ| < 1
  z0 : (r.Zl : ℝ) / 2 ^ 20 ≤ σ * kk σ
  z1 : σ * kk σ ≤ (r.Zh : ℝ) / 2 ^ 20
  k0 : (r.Kl : ℝ) / 2 ^ 20 ≤ kk σ
  k1 : kk σ ≤ (r.Kh : ℝ) / 2 ^ 20
  s0 : (r.Sl : ℝ) / 2 ^ 20 ≤ TF.S σ
  s1 : TF.S σ ≤ (r.Sh : ℝ) / 2 ^ 20
  c0 : (r.cl : ℝ) / 2 ^ 20 ≤ cφ σ
  c1 : cφ σ ≤ (r.ch : ℝ) / 2 ^ 20
  k₁ : TF.S σ * (1 - (σ * kk σ) ^ 2) = kk₁ σ
  k₁0 : 0 < kk₁ σ

theorem Sg.ok_spec {r : Sg} (H : r.ok = true) {σ : ℝ} (h0 : (r.s₀ : ℝ) / 2 ^ 20 ≤ σ) (h1 : σ ≤ (r.s₁ : ℝ) / 2 ^ 20) : r.Good σ := by
  simp only [Sg.ok, force_eq, Ta.frc_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨hl, l0⟩, l1⟩, ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := H
  have l0 : (-676331 : ℝ) ≤ r.s₀ := by exact_mod_cast l0
  have l1 : (r.s₁ : ℝ) ≤ 697303 := by exact_mod_cast l1
  have d0 : (0 : ℝ) < r.s₁ - r.s₀ := by have : (r.s₀ : ℝ) < r.s₁ := by exact_mod_cast hl
                                        linarith only [this]
  rw [div_le_iff₀ (by positivity)] at h0
  rw [le_div_iff₀ (by positivity)] at h1
  have zo := Cert.TransZ.ok (σ := σ) (by linarith only [h0, l0]) (by linarith only [h1, l1])
  have z := zo.z
  have z₁ := zo.z₁
  rw [kz_eq] at z
  have w : 0 < 1 - (σ * kk σ) ^ 2 := by have := (sq_lt_one_iff_abs_lt_one _).2 z; linarith only [this]
  have hS : TF.S σ = kk₁ σ / (1 - (σ * kk σ) ^ 2) := by
    show sL (zf 100 (0 :: TransData.kZ) σ) _ = _
    rw [kz_eq]; rfl
  have hL : TF.L σ = lL (σ * kk σ) (kk₁ σ) (zf 100 (deriv (deriv (0 :: TransData.kZ))) σ) := by
    show lL (zf 100 (0 :: TransData.kZ) σ) _ _ = _
    rw [kz_eq]; rfl
  change 0 < kk₁ σ at z₁
  set Z2 := zf 100 (deriv (deriv (0 :: TransData.kZ))) σ with hZ2
  have hc : cφ σ = (Z2 * (1 - (σ * kk σ) ^ 2) + 2 * (σ * kk σ * (kk₁ σ * kk₁ σ))) / (2 * (kk₁ σ * kk₁ σ)) := by
    rw [cφ, hS, hL, lL]
    generalize 1 - (σ * kk σ) ^ 2 = W at w ⊢
    generalize σ * kk σ = Z
    have := w.ne'
    field_simp
  obtain ⟨y, hy⟩ : ∃ y, y = (σ * 2 ^ 20 - r.s₀) / (r.s₁ - r.s₀) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith only [h0]) d0.le
  have y1 : y ≤ 1 := by rw [hy, div_le_one d0]; linarith only [h1]
  have ew : σ * 2 ^ 20 = r.s₀ + (r.s₁ - r.s₀) * y := by rw [hy]; field_simp; ring
  have S := TIn.pt 100 (r.s₀ * 2 ^ 80) ((r.s₁ - r.s₀) * 2 ^ 80) y
  rw [show (((r.s₀ * 2 ^ 80 : ℤ) : ℝ) + ((r.s₁ - r.s₀) * 2 ^ 80 : ℤ) * y) / 2 ^ 100 = σ by push_cast; linear_combination (-(1 / 2 ^ 20 : ℝ)) * ew] at S
  have K := S.ev 5 y0 y1 TransData.kZ
  have K₁ := S.ev 5 y0 y1 (deriv (0 :: TransData.kZ))
  have K₂ := S.ev 5 y0 y1 (deriv (deriv (0 :: TransData.kZ)))
  rw [ev1_eq] at K
  change TIn 100 _ y (kk σ) at K
  change TIn 100 _ y (kk₁ σ) at K₁
  change TIn 100 _ y Z2 at K₂
  have Z := S.mul 5 y0 y1 K
  have W := (c20_in (2 ^ 20) y).sub (Z.mul 5 y0 y1 Z)
  have Q := K₁.mul 5 y0 y1 K₁
  have N := (K₂.mul 5 y0 y1 W).add ((Z.mul 5 y0 y1 Q).smul 2)
  have b1 := nnT_ok (Z.sub (c20_in r.Zl y)) y0 y1 a1
  have b2 := nnT_ok ((c20_in r.Zh y).sub Z) y0 y1 a2
  have b3 := nnT_ok (K.sub (c20_in r.Kl y)) y0 y1 a3
  have b4 := nnT_ok ((c20_in r.Kh y).sub K) y0 y1 a4
  have b5 := nnT_ok (K₁.sub ((c20_in r.Sl y).mul 5 y0 y1 W)) y0 y1 a5
  have b6 := nnT_ok (((c20_in r.Sh y).mul 5 y0 y1 W).sub K₁) y0 y1 a6
  have b7 := nnT_ok (N.sub ((c20_in (2 * r.cl) y).mul 5 y0 y1 Q)) y0 y1 a7
  have b8 := nnT_ok (((c20_in (2 * r.ch) y).mul 5 y0 y1 Q).sub N) y0 y1 a8
  have q : 0 < 2 * (kk₁ σ * kk₁ σ) := by positivity
  push_cast at b5 b6 b7 b8
  refine ⟨z, by linarith only [b1], by linarith only [b2], by linarith only [b3], by linarith only [b4], ?_, ?_, ?_, ?_, by rw [hS, div_mul_cancel₀ _ w.ne'], z₁⟩
  · rw [hS, le_div_iff₀ w]; linarith only [b5]
  · rw [hS, div_le_iff₀ w]; linarith only [b6]
  · rw [hc, le_div_iff₀ q]; linarith only [b7]
  · rw [hc, div_le_iff₀ q]; linarith only [b8]

end Mathri.Special.BesselN.F64
