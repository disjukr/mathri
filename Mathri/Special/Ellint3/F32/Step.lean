/-
A halving of `ellint_3f` in binary64: with the roots of `x = z - σ`, `y = z - mσ`, `z` and of `p = z - Nσ`, the term
`R(e)/d` of `Mathri.Special.Real.EllPArg` and the next `p` (`trm`). `trm_spec`: their errors. `rcG` is `R_C(1, 1 + e)` where `e` comes
near `-1`: a logarithm of `1 + 2r(1 + r)/(1 + e)`, `r = √(-e)`, with `1 + e` computed without a cancellation.
-/
module

public import Mathri.Special.Ellint3.F32.Ser
public import Mathri.Special.Ellint1.F32.Step
public import Mathri.Special.F64.Rp
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `r` of the term: `1/d`. -/
def rD (X Y Z P : Binary64) : Binary64 := d64 0x3ff0000000000000 / ((P + X) * (P + Y) * (P + Z))

/-- The next `p`. -/
def nxP (X Y Z p : Binary64) : Binary64 := p + (X * Y + (X + Y) * Z)

/-- The term: `R` is `R_C(1, 1 + e)`, of `e` and `1 + e`. -/
def trm (R : Binary64 → Binary64 → Binary64) (Ks X Y Z P p' : Binary64) : Binary64 :=
  let r := rD X Y Z P
  r * R (Ks * (r * r)) (d64 0x4000000000000000 * P * p' * r)

variable {N m σ ζ k : ℝ} {X Y Z P p p' Ks : Binary64}

theorem two_ap : Ap 0 1 (d64 0x4000000000000000) 2 := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  exact Ap.exact f (by exact_mod_cast e) (by norm_num) (.inr (by norm_num)) (by norm_num)

/-- What `Ks = N(1 - N)(N - m)σ³` is within. -/
def KsOK (Ks : Binary64) (N m σ : ℝ) : Prop :=
  Fin64 Ks ∧ |val Ks - N * (1 - N) * (N - m) * (σ * σ * σ)| ≤ 6200 / 2 ^ 52 * |N * (1 - N) * (N - m) * (σ * σ * σ)| + 1 / 2 ^ 1000

/-- What `R` must do at `E`. -/
def RcOK (R : Binary64 → Binary64 → Binary64) (E : ℝ) : Prop :=
  ∀ e f : Binary64, Fin64 e → |val e - E| ≤ 1 / 2 ^ 37 * |E| + 1 / 2 ^ 60 → Ap 40000 424 f (1 + E) → 1 / 2 ^ 98 ≤ 1 + E → Ap (2 ^ 19) 64 (R e f) (rcI E)

/-- `K·q` from `K` and `q`. -/
private theorem e_err {K q a b : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 2 ^ 426) (ha : |a - K| ≤ 6200 / 2 ^ 52 * |K| + 1 / 2 ^ 1000)
    (hb : |b - q| ≤ 25900 / 2 ^ 52 * q) : |a * b - K * q| ≤ 32110 / 2 ^ 52 * |K * q| + 1 / 2 ^ 500 := by
  have e : a * b - K * q = (a - K) * b + K * (b - q) := by ring
  have b1 : |b| ≤ (1 + 25900 / 2 ^ 52) * q := by
    have := abs_sub_abs_le_abs_sub b q; rw [abs_of_nonneg q0] at this; linarith only [this, hb]
  have h1 := mul_le_mul ha b1 (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (abs_nonneg K)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg q0]
  have kq := mul_nonneg (abs_nonneg K) q0
  have t : (1 : ℝ) / 2 ^ 1000 * ((1 + 25900 / 2 ^ 52) * q) ≤ 1 / 2 ^ 500 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q1 (by positivity)) (by positivity)).trans (by norm_num)
  have r : (6200 / 2 ^ 52 * |K| + 1 / 2 ^ 1000) * ((1 + 25900 / 2 ^ 52) * q) =
    6200 / 2 ^ 52 * (1 + 25900 / 2 ^ 52) * (|K| * q) + 1 / 2 ^ 1000 * ((1 + 25900 / 2 ^ 52) * q) := by ring
  have c : (6200 / 2 ^ 52 * (1 + 25900 / 2 ^ 52) + 25900 / 2 ^ 52 : ℝ) ≤ 32110 / 2 ^ 52 := by norm_num
  have := mul_le_mul_of_nonneg_right c kq
  linarith only [h1, h2, t, r, this]

/-- `|e| ≤ 1`. -/
theorem eZ_one_le (h : StZ m σ ζ) (hN : N < 1) : |eZ N m σ ζ| ≤ 1 := eZ_abs h hN

theorem rD_spec (h : StZ m σ ζ) (hN : N < 1) (k0 : 0 ≤ k) (hk : k ≤ 8300) (hX : Ap (k / 2 + 2) 70 X √(ζ - σ)) (hY : Ap (k / 2 + 2) 70 Y √(ζ - m * σ))
    (hZ : Ap (k / 2 + 2) 70 Z √ζ) (hP : Ap (k / 2 + 2) 70 P √(ζ - N * σ)) : Ap 12930 213 (rD X Y Z P) (1 / dZ N m σ ζ) := by
  have l0 : k / 2 + 2 ≤ 2 ^ 20 := by norm_num; linarith only [hk]
  have l1 : k / 2 + 2 + 1 ≤ 2 ^ 20 := by norm_num; linarith only [hk]
  have p1 : 0 ≤ k / 2 + 2 + 1 := by linarith only [k0]
  have a := hP.add hX l0 (by norm_num)
  have b := hP.add hY l0 (by norm_num)
  have c := hP.add hZ l0 (by norm_num)
  have ab := a.mul b p1 p1 l1 l1 (by norm_num)
  have d := ab.mul c (by linarith only [k0]) p1 (by norm_num; linarith only [hk]) l1 (by norm_num)
  have r := (one_ap le_rfl 0).div d (dZ_pos h hN) le_rfl (by linarith only [k0]) (by norm_num) (by norm_num; linarith only [hk]) (by norm_num)
  exact r.mono (by linarith only [hk]) (by norm_num)

/-- **The next `p`.** -/
theorem nxP_spec (h : StZ m σ ζ) (hN : N < 1) (N1 : -1 ≤ N) (hζ : nextZ m σ ζ ≤ 2 ^ 100) (k0 : 0 ≤ k) (hk : k ≤ 8300) (hX : Ap (k / 2 + 2) 70 X √(ζ - σ))
    (hY : Ap (k / 2 + 2) 70 Y √(ζ - m * σ)) (hZ : Ap (k / 2 + 2) 70 Z √ζ) (hp : Ap k 140 p (ζ - N * σ)) :
    Ap (k + 9) 140 (nxP X Y Z p) (nextZ m σ ζ - N * σ) := by
  have l0 : k / 2 + 2 ≤ 2 ^ 20 := by norm_num; linarith only [hk]
  have l1 : k / 2 + 2 + 1 ≤ 2 ^ 20 := by norm_num; linarith only [hk]
  have p0 : 0 ≤ k / 2 + 2 := by linarith only [k0]
  have p1 : 0 ≤ k / 2 + 2 + 1 := by linarith only [k0]
  have a := hX.mul hY p0 p0 l0 l0 (by norm_num)
  have b := (hX.add hY l0 (by norm_num)).mul hZ p1 p0 l1 l0 (by norm_num)
  have c := (a.mono (show _ ≤ k + 7 by linarith only []) (by norm_num : _ ≤ 141)).add (b.mono (show _ ≤ k + 7 by linarith only []) (by norm_num)) (by norm_num; linarith only [hk]) (by norm_num)
  have d := (hp.mono (show _ ≤ k + 7 + 1 by linarith only []) (by norm_num : _ ≤ 142)).add c (by norm_num; linarith only [hk]) (by norm_num)
  rw [← next_p h] at d
  have lo : 1 / 2 ^ 140 ≤ nextZ m σ ζ - N * σ := by
    have := (hp.lo.resolve_left (h.p hN).ne')
    linarith only [this, h.le_next]
  have hi : nextZ m σ ζ - N * σ ≤ 2 ^ 140 := by
    have := mul_le_mul_of_nonneg_right (neg_le_neg N1) h.s0
    have := h.next.x
    norm_num at hζ ⊢; linarith only [hζ, this, ‹-N * σ ≤ - -1 * σ›]
  exact (d.range lo hi).mono (by linarith only []) le_rfl

/-- **The term.** -/
theorem trm_spec {R : Binary64 → Binary64 → Binary64} (h : StZ m σ ζ) (hN : N < 1) (N1 : -1 ≤ N) (ζ1 : 1 ≤ ζ) (ζ2 : ζ ≤ 2 ^ 50) (k0 : 0 ≤ k) (hk : k ≤ 8300) (hX : Ap (k / 2 + 2) 70 X √(ζ - σ))
    (hY : Ap (k / 2 + 2) 70 Y √(ζ - m * σ)) (hZ : Ap (k / 2 + 2) 70 Z √ζ) (hP : Ap (k / 2 + 2) 70 P √(ζ - N * σ))
    (hp' : Ap (k + 9) 140 p' (nextZ m σ ζ - N * σ)) (hK : KsOK Ks N m σ) (hR : RcOK R (eZ N m σ ζ)) :
    Ap 540000 277 (trm R Ks X Y Z P p') (1 / dZ N m σ ζ * rcI (eZ N m σ ζ)) := by
  have r := rD_spec h hN k0 hk hX hY hZ hP
  have rr := r.mul r (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f1 := two_ap.mul hP le_rfl (by linarith only [k0]) (by norm_num) (by norm_num; linarith only [hk]) (by norm_num)
  have f2 := f1.mul hp' (by linarith only [k0]) (by linarith only [k0]) (by norm_num; linarith only [hk]) (by norm_num; linarith only [hk]) (by norm_num)
  have f3 := f2.mul r (by linarith only [k0]) (by norm_num) (by norm_num; linarith only [hk]) (by norm_num) (by norm_num)
  rw [← eZ_one h hN] at f3
  have E1 := eZ_one_le h hN
  unfold eZ at E1
  obtain ⟨fK, eK⟩ := hK
  have ee := e_err rr.nn rr.hi eK (rr.err.trans (mul_le_mul_of_nonneg_right (by norm_num) rr.nn))
  have c5 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 100 := by norm_num
  have bb : |val Ks * val (rD X Y Z P * rD X Y Z P)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val Ks * val (rD X Y Z P * rD X Y Z P)) (N * (1 - N) * (N - m) * (σ * σ * σ) * (1 / dZ N m σ ζ * (1 / dZ N m σ ζ)))
    norm_num at this ee c5 E1 ⊢
    linarith only [this, ee, E1, c5]
  obtain ⟨fe, ve⟩ := mul_ok fK rr.fin (bb.trans (by norm_num))
  have re := rn_err (val Ks * val (rD X Y Z P * rD X Y Z P))
  rw [← ve] at re
  have key : |val (Ks * (rD X Y Z P * rD X Y Z P)) - eZ N m σ ζ| ≤ 1 / 2 ^ 37 * |eZ N m σ ζ| + 1 / 2 ^ 60 := by
    unfold eZ
    refine (abs_sub_le _ (val Ks * val (rD X Y Z P * rD X Y Z P)) _).trans ?_
    have t := abs_sub_abs_le_abs_sub (val Ks * val (rD X Y Z P * rD X Y Z P)) (N * (1 - N) * (N - m) * (σ * σ * σ) * (1 / dZ N m σ ζ * (1 / dZ N m σ ζ)))
    have E0 := abs_nonneg (N * (1 - N) * (N - m) * (σ * σ * σ) * (1 / dZ N m σ ζ * (1 / dZ N m σ ζ)))
    generalize |N * (1 - N) * (N - m) * (σ * σ * σ) * (1 / dZ N m σ ζ * (1 / dZ N m σ ζ))| = E at *
    have c2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 := by norm_num
    norm_num at t ee c5 re c2 ⊢
    linarith only [t, ee, c5, re, c2, E0]
  have q := hR _ _ fe key (f3.mono (by linarith only [hk]) (by norm_num)) (eZ_lo h hN ζ1 ζ2 N1 (hP.lo.resolve_left (Real.sqrt_pos.2 (h.p hN)).ne'))
  exact (r.mul q (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)

end Mathri.Special.Ellint3.F32
