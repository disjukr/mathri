/-
`Q(a, x) ≈ x^(a-1)·e^-x/Γ(a)·C(1/a, a/x)/c` for `x ≥ H·a` with a polynomial `C`, for all `a` of an interval at once (`cell`); `c` is a
polynomial in `1/a`, for `1/G(a)`, which `C` contains. With `u = 1/a`, `v = a/x` the derivative in `x` of the right side is the density
of `-Q` times `1 - R/c`,

    R = c - (1 - v + u·v)·C - u·v²·∂C/∂v,

which the kernel bounds (`Mathri.Special.GammaInc.Cheb`) for `u = (A + B·t)/2^i`, `v` by `z` (`Mathri.Special.GammaInc.Moeb`),
`|t|, |z| ≤ 2`. Both sides vanish at `x = ∞`, so that no constant is left.
-/
module

public import Mathri.Special.GammaInc.Moeb
public import Mathri.Special.GammaInc.Cmp
import Mathri.Special.GammaInc.Top

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Filter Topology Cheb

/-- `4·r₁·H·d·2^i·R`. -/
def cres (A B : Int) (i H r1 r2 : ℕ) (h : Row) (p : Poly) : Poly :=
  padd (pmap (rsc (4 * r1 * 2 ^ i)) (padd (pmap (rsc H) (dm r1 r2 (lift h)))
    (padd (pmap (rsc (-H)) (dm r1 r2 p)) (pmap (rsc r2) (pz 2 1 p)))))
    (pt (-A) (-B) (padd (pmap (rsc (4 * r1 * r2)) (pz 2 1 p)) (pmap (rsc r2) (pz 2 1 (pz 2 1 (dm r1 r2 (pmap rder p)))))))

theorem ev_cres (A B : Int) (i H r1 r2 : ℕ) (h : Row) (p : Poly) (t z : ℝ) : ev (cres A B i H r1 r2 h p) t z =
    4 * r1 * 2 ^ i * (H * ((2 * (r1 + r2) + (r2 - r1) * z) * rv h t) -
      (H * (2 * (r1 + r2) + (r2 - r1) * z) - r2 * (2 + z)) * ev p t z) -
      (A + B * t) * (4 * r1 * r2 * ((2 + z) * ev p t z) +
        r2 * ((2 + z) ^ 2 * ((2 * (r1 + r2) + (r2 - r1) * z) * ev (pmap rder p) t z))) := by
  simp only [cres, ev_padd, ev_sc, ev_pt, ev_pz, ev_dm, ev_lift]
  push_cast; ring

/-- **A cell of the fraction.** -/
theorem cell {a x t ε : ℝ} {A B : Int} {i H r1 r2 m N : ℕ} {h : Row} {p : Poly} (ha : 0 < a) (hx : H * a ≤ x)
    (ht : |t| ≤ 2) (hu : 1 / a = (A + B * t) / 2 ^ i) (hH : 0 < H) (h1 : 0 < r1) (h2 : 0 < r2) (m1 : m ≤ r1) (m2 : m ≤ r2)
    (c0 : 0 < rv h t) (ε0 : 0 ≤ ε) (K : pmag (pE (cres A B i H r1 r2 h p)) ≤ N) (hN : (N : ℝ) ≤ ε * (16 * m * r1 * H * 2 ^ i * rv h t)) :
    |dens a x * (ev p t (mz r1 r2 H (a / x)) / rv h t) - igammac a x| ≤ ε * igammac a x := by
  have p1 : (0 : ℝ) < r1 := by exact_mod_cast h1
  have p2 : (0 : ℝ) < r2 := by exact_mod_cast h2
  have pH : (0 : ℝ) < H := by exact_mod_cast hH
  have i0 : (0 : ℝ) < 2 ^ i := by positivity
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hA : (A + B * t : ℝ) = 2 ^ i / a := by
    field_simp at hu; field_simp; linarith only [hu]
  set c := rv h t
  have rng : ∀ y ∈ Ici x, 0 < y ∧ 0 ≤ a / y ∧ H * (a / y) ≤ 1 := fun y hy => by
    have y0 := x0.trans_le (mem_Ici.1 hy)
    exact ⟨y0, by positivity, by rw [← mul_div_assoc, div_le_one y0]; exact hx.trans hy⟩
  have dv : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => a / y) (-a / y ^ 2) y := fun y y0 => by
    refine ((hasDerivAt_id y).inv y0.ne').const_mul a |>.congr_deriv ?_
    simp only [id]; ring
  set D := fun y : ℝ => 4 * r1 * r2 / (r2 + (r1 - r2) * (H * (a / y))) with hD
  have hh := cmp_top (ε := ε) ha x0 (F := fun y => 1 - dens a y * (ev p t (mz r1 r2 H (a / y)) / c))
    (F' := fun y => dens a y * (1 - ev (cres A B i H r1 r2 h p) t (mz r1 r2 H (a / y)) / (4 * r1 * H * 2 ^ i * D y * c))) (fun y hy => by
      obtain ⟨y0, w0, w1⟩ := rng y hy
      have e0 := mz_den h1 h2 w0 w1
      obtain ⟨n1, d1⟩ := mz_spec e0
      have dz := HasDerivAt.comp (h₂ := mz r1 r2 H) (h := fun y => a / y) y (hasDerivAt_mz e0) (dv y y0)
      have d := ((hasDerivAt_ev t p (mz r1 r2 H (a / y))).comp y dz).div_const c
      refine (((hasDerivAt_dens y0).mul d).const_sub 1).congr_deriv ?_
      simp only [hD, ev_cres, hA, Function.comp, n1, d1]
      generalize ev p t (mz r1 r2 H (a / y)) = P
      generalize ev (pmap rder p) t (mz r1 r2 H (a / y)) = P'
      generalize hW : (r2 + (r1 - r2) * (H * (a / y)) : ℝ) = W at *
      field_simp
      ring) (fun y hy => by
      obtain ⟨y0, w0, w1⟩ := rng y hy
      have d := dens_pos ha y0
      have b := (abs_ev_le ht (mz_abs h1 h2 w0 w1) (cres A B i H r1 r2 h p)).trans (by exact_mod_cast K : _ ≤ (N : ℝ))
      have dl := mz_dlow h1 h2 w0 w1 m1 m2
      have D0 : 0 < D y := by have := mz_den h1 h2 w0 w1; simp only [hD]; positivity
      rw [show ∀ d e : ℝ, d * (1 - e) - d = -(e * d) by intros; ring, abs_neg, abs_mul, abs_of_pos d, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 4 * r1 * H * 2 ^ i * D y * c)]
      refine mul_le_mul_of_nonneg_right ?_ d.le
      rw [div_le_iff₀ (by positivity)]
      refine b.trans (hN.trans (mul_le_mul_of_nonneg_left ?_ ε0))
      have := mul_le_mul_of_nonneg_left dl (by positivity : 0 ≤ 4 * r1 * H * 2 ^ i * c)
      simp only [hD]
      linarith only [this]) (by
      have l1 : Tendsto (fun y : ℝ => a / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have e0 : 0 < (r2 + (r1 - r2) * (H * 0) : ℝ) := by rw [mul_zero, mul_zero, add_zero]; exact p2
      have l2 := (((hasDerivAt_ev t p (mz r1 r2 H 0)).continuousAt.tendsto.comp
        ((hasDerivAt_mz e0).continuousAt.tendsto.comp l1))).div_const c
      have := ((tendsto_dens a).mul l2).const_sub 1
      simpa using this)
  rw [show dens a x * (ev p t (mz r1 r2 H (a / x)) / c) - igammac a x =
    igamma a x - (1 - dens a x * (ev p t (mz r1 r2 H (a / x)) / c)) by unfold igammac; ring]
  exact hh

end Mathri.Special.GammaInc
