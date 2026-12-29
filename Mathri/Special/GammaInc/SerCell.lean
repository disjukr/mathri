/-
`P(a, x) ≈ x^a·e^-x/Γ(a+1)·F(1/a, x/a)/c` for `x ≤ a/H` with a polynomial `F`, for all `a` of an interval at once (`fcell`); `c` is a
polynomial in `1/a`, for `1/G(a)`, which `F` contains. With `u = 1/a`, `λ = x/a` the derivative in `x` of the right side is the density
of `P` times `1 - R/c`,

    R = c - (1 - λ)·F - u·λ·∂F/∂λ,

which the kernel bounds (`Mathri.Special.GammaInc.Cheb`) for `u = (A + B·t)/2^i`, `λ` by `z` (`Mathri.Special.GammaInc.Moeb`),
`|t|, |z| ≤ 2`. Both sides vanish at `x = 0`.
-/
module

public import Mathri.Special.GammaInc.Moeb
public import Mathri.Special.GammaInc.Cmp
import Mathri.Special.GammaInc.Top

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Filter Topology Cheb

/-- `4·r₁·H·d·2^i·R`. -/
def fres (A B : Int) (i H r1 r2 : ℕ) (h : Row) (p : Poly) : Poly :=
  padd (pmap (rsc (4 * r1 * 2 ^ i)) (padd (pmap (rsc H) (dm r1 r2 (lift h)))
    (padd (pmap (rsc (-H)) (dm r1 r2 p)) (pmap (rsc r2) (pz 2 1 p)))))
    (pmap (rsc (-H)) (pt A B (pz 2 1 (dm r1 r2 (dm r1 r2 (pmap rder p))))))

theorem ev_fres (A B : Int) (i H r1 r2 : ℕ) (h : Row) (p : Poly) (t z : ℝ) : ev (fres A B i H r1 r2 h p) t z =
    4 * r1 * 2 ^ i * (H * ((2 * (r1 + r2) + (r2 - r1) * z) * rv h t) -
      (H * (2 * (r1 + r2) + (r2 - r1) * z) - r2 * (2 + z)) * ev p t z) -
      H * ((A + B * t) * ((2 + z) * ((2 * (r1 + r2) + (r2 - r1) * z) ^ 2 * ev (pmap rder p) t z))) := by
  simp only [fres, ev_padd, ev_sc, ev_pt, ev_pz, ev_dm, ev_lift]
  push_cast; ring

/-- **A cell of the series.** -/
theorem fcell {a x t ε : ℝ} {A B : Int} {i H r1 r2 m N : ℕ} {h : Row} {p : Poly} (ha : 0 < a) (x0 : 0 < x) (hx : H * x ≤ a)
    (ht : |t| ≤ 2) (hu : 1 / a = (A + B * t) / 2 ^ i) (hH : 0 < H) (h1 : 0 < r1) (h2 : 0 < r2) (m1 : m ≤ r1) (m2 : m ≤ r2)
    (c0 : 0 < rv h t) (ε0 : 0 ≤ ε) (K : pmag (pE (fres A B i H r1 r2 h p)) ≤ N) (hN : (N : ℝ) ≤ ε * (16 * m * r1 * H * 2 ^ i * rv h t)) :
    |x * dens a x / a * (ev p t (mz r1 r2 H (x / a)) / rv h t) - igamma a x| ≤ ε * igamma a x := by
  have p1 : (0 : ℝ) < r1 := by exact_mod_cast h1
  have p2 : (0 : ℝ) < r2 := by exact_mod_cast h2
  have pH : (0 : ℝ) < H := by exact_mod_cast hH
  have i0 : (0 : ℝ) < 2 ^ i := by positivity
  have hA : (A + B * t : ℝ) = 2 ^ i / a := by
    field_simp at hu; field_simp; linarith only [hu]
  set c := rv h t
  have rng : ∀ y ∈ Ioc 0 x, 0 ≤ y / a ∧ H * (y / a) ≤ 1 := fun y hy => ⟨div_nonneg hy.1.le ha.le, by
    rw [← mul_div_assoc, div_le_one ha]; exact (mul_le_mul_of_nonneg_left hy.2 pH.le).trans hx⟩
  have dz : ∀ y, 0 < (r2 + (r1 - r2) * (H * (y / a)) : ℝ) →
      HasDerivAt (fun y => mz r1 r2 H (y / a)) (4 * r1 * r2 * H / (r2 + (r1 - r2) * (H * (y / a))) ^ 2 * (1 / a)) y := fun y e =>
    HasDerivAt.comp (h₂ := mz r1 r2 H) (h := fun y => y / a) y (hasDerivAt_mz e) ((hasDerivAt_id y).div_const a)
  set F := fun y => y * dens a y / a * (ev p t (mz r1 r2 H (y / a)) / c) with hF
  set D := fun y : ℝ => 4 * r1 * r2 / (r2 + (r1 - r2) * (H * (y / a))) with hD
  set F' := fun y => dens a y * (1 - ev (fres A B i H r1 r2 h p) t (mz r1 r2 H (y / a)) / (4 * r1 * H * 2 ^ i * D y * c)) with hF'
  have hd : ∀ y ∈ Ioc 0 x, HasDerivAt F (F' y) y := fun y hy => by
    have y0 : 0 < y := hy.1
    have e0 := mz_den h1 h2 (rng y hy).1 (rng y hy).2
    obtain ⟨n1, d1⟩ := mz_spec e0
    have d := ((hasDerivAt_ev t p (mz r1 r2 H (y / a))).comp y (dz y e0)).div_const c
    refine (((hasDerivAt_xdens y0).div_const a).mul d).congr_deriv ?_
    simp only [hF', hD, ev_fres, hA, Function.comp, n1, d1]
    generalize ev p t (mz r1 r2 H (y / a)) = P
    generalize ev (pmap rder p) t (mz r1 r2 H (y / a)) = P'
    have ey : H * (y / a) = H * y / a := by ring
    generalize hW : (r2 + (r1 - r2) * (H * (y / a)) : ℝ) = W at *
    field_simp
    ring
  have hb : ∀ y ∈ Ioc 0 x, |F' y - dens a y| ≤ ε * dens a y := fun y hy => by
    have d := dens_pos ha hy.1
    have b := (abs_ev_le ht (mz_abs h1 h2 (rng y hy).1 (rng y hy).2) (fres A B i H r1 r2 h p)).trans (by exact_mod_cast K : _ ≤ (N : ℝ))
    have dl := mz_dlow h1 h2 (rng y hy).1 (rng y hy).2 m1 m2
    have D0 : 0 < D y := by have := mz_den h1 h2 (rng y hy).1 (rng y hy).2; simp only [hD]; positivity
    simp only [hF']
    rw [show ∀ d e : ℝ, d * (1 - e) - d = -(e * d) by intros; ring, abs_neg, abs_mul, abs_of_pos d, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * r1 * H * 2 ^ i * D y * c)]
    refine mul_le_mul_of_nonneg_right ?_ d.le
    rw [div_le_iff₀ (by positivity)]
    refine b.trans (hN.trans (mul_le_mul_of_nonneg_left ?_ ε0))
    have := mul_le_mul_of_nonneg_left dl (by positivity : 0 ≤ 4 * r1 * H * 2 ^ i * c)
    simp only [hD]
    linarith only [this]
  have hl : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have e0 : 0 < (r2 + (r1 - r2) * (H * (0 / a)) : ℝ) := by rw [zero_div, mul_zero, mul_zero, add_zero]; exact p2
    have l1 := (dz 0 e0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have l2 := ((hasDerivAt_ev t p (mz r1 r2 H (0 / a))).continuousAt.tendsto.comp l1).div_const c
    have l3 : Tendsto (fun y => y * dens a y / a) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_xdens_zero ha).div_const a
      rw [zero_div] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [xdens_eq hy]
    have := l3.mul l2
    rw [zero_mul] at this
    exact this
  -- `(1 ± ε)·P` against `F`
  have two : ∀ s : ℝ, |s| = 1 → 0 ≤ ε * igamma a x + s * (igamma a x - F x) := fun s hs => by
    have h := le_zero (s := 1) ha x0 (F := fun y => igamma a y - (ε * igamma a y + s * (igamma a y - F y)))
      (F' := fun y => dens a y - (ε * dens a y + s * (dens a y - F' y))) (fun y hy => by
        have g := hasDerivAt_igamma_right ha hy.1
        exact g.sub ((g.const_mul ε).add ((g.sub (hd y hy)).const_mul s))) (fun y hy => by
        have b := hb y hy
        have : -(ε * dens a y) ≤ s * (dens a y - F' y) := by
          have k := neg_abs_le (s * (dens a y - F' y))
          rw [abs_mul, hs, one_mul, abs_sub_comm] at k
          linarith only [k, b]
        linarith only [this]) (by
        have g := tendsto_igamma_zero ha
        have := g.sub ((g.const_mul ε).add ((g.sub hl).const_mul s))
        simpa using this)
    linarith only [h]
  have h1 := two 1 abs_one
  have h2 := two (-1) (by rw [abs_neg, abs_one])
  change |F x - igamma a x| ≤ _
  rw [abs_le]; constructor <;> linarith only [h1, h2]

end Mathri.Special.GammaInc
