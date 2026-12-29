/-
Temme's form with a polynomial `S(1/a, w)`, `w = (λ-1)/(λ+1)`, for all `a` of an interval at once (`tcell`):

    ∓erfc(√(aφ(λ)))/2 - e(a, λ)·S   against   k·P,   k = c(1/a)·G(a),

`c` a polynomial for `1/G`, whose error does not enter: that `k` is near `1` follows from the form itself (`Mathri.Special.GammaInc.TemEnd`).
With a polynomial `S₀(w)` for `(1 - g)(1 - w)/(2w)` what is left of the residual is

    (1 - w)(1 - c) + 2w·(S - S₀) - (1 - w)(1 - w²)/2·u·∂S/∂w,   u = 1/a = (A + B·t)/2^i,  w = (α + β·z)/N,  |t|, |z| ≤ 2,

which the kernel bounds (`Mathri.Special.GammaInc.Cheb`).
-/
module

public import Mathri.Special.GammaInc.Moeb
public import Mathri.Special.GammaInc.Centre

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Mathri.Real Cheb

/-- `piece` against `k·P`, `k = c·G(a)`. -/
theorem piece_k {τ a lo hi ε c : ℝ} {s s' : ℝ → ℝ} (ha : 0 < a) (c0 : 0 < c) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hs : ∀ l ∈ Icc lo hi, HasDerivAt s (s' l) l) (hτ : ∀ l ∈ Ioo lo hi, l ≠ 1 ∧ τ * (l - 1) = |l - 1|)
    (hr : ∀ l ∈ Ioo lo hi, |gg l + (l - 1) * s l - l * s' l / a - c| ≤ ε * c) :
    |(igamma a (a * hi) - Real.exp (-lnG a) / c * app τ a s (a * hi)) -
        (igamma a (a * lo) - Real.exp (-lnG a) / c * app τ a s (a * lo))| ≤ ε * (igamma a (a * hi) - igamma a (a * lo)) := by
  set E := Real.exp (-lnG a)
  have E0 : 0 < E := Real.exp_pos _
  refine cmp (F := fun x => E / c * app τ a s x) (F' := fun x => E / c * (ee a (x / a) / (x / a) *
    (gg (x / a) + (x / a - 1) * s (x / a) - x / a * s' (x / a) / a))) ha (mul_pos ha hlo)
    (mul_le_mul_of_nonneg_left hlh ha.le)
    ((continuousOn_app ha hlo fun l hl => (hs l hl).continuousAt.continuousWithinAt).const_mul _) ?_ ?_
  all_goals
    intro x hx
    have m : x / a ∈ Ioo lo hi := ⟨by rw [lt_div_iff₀ ha, mul_comm]; exact hx.1, by rw [div_lt_iff₀ ha, mul_comm]; exact hx.2⟩
    have e : x = a * (x / a) := by field_simp
    have l0 := hlo.trans m.1
  · have h := hasDerivAt_app ha l0 (hτ _ m).1 (hτ _ m).2 (hs _ ⟨m.1.le, m.2.le⟩)
    rw [← e] at h
    exact h.const_mul _
  · have hd : dens a x = ee a (x / a) / (x / a) * E := by
      conv_lhs => rw [e]
      exact dens_eq ha l0
    have p : 0 < ee a (x / a) / (x / a) := div_pos (ee_pos ha _) l0
    have q : 0 < E / c * (ee a (x / a) / (x / a)) := by positivity
    rw [hd]
    have k := mul_le_mul_of_nonneg_left (hr _ m) q.le
    rw [← abs_of_pos q, ← abs_mul, abs_of_pos q] at k
    refine le_trans (le_of_eq ?_) (k.trans (le_of_eq ?_))
    · congr 1; field_simp
    · field_simp

/-- `2N³β·2^(q+i)` times the residual, all polynomials over `2^q`. -/
def sres (A B α β N : Int) (i q : ℕ) (p : Poly) (p0 h : Row) : Poly :=
  padd (pmap (rsc (2 * N ^ 2 * β * 2 ^ i)) (pz (N - α) (-β) (padd [[2 ^ q]] (pmap (rsc (-1)) (lift h)))))
    (padd (pmap (rsc (4 * N ^ 2 * β * 2 ^ i)) (pz α β (padd p (pmap (rsc (-1)) [p0]))))
      (pmap (rsc (-N)) (pt A B (pz (N - α) (-β) (pz (N - α) (-β) (pz (N + α) β (pmap rder p)))))))

theorem ev_sres (A B α β N : Int) (i q : ℕ) (p : Poly) (p0 h : Row) (t z : ℝ) : ev (sres A B α β N i q p p0 h) t z =
    2 * N ^ 2 * β * 2 ^ i * ((N - (α + β * z)) * (2 ^ q - rv h t)) + 4 * N ^ 2 * β * 2 ^ i * ((α + β * z) * (ev p t z - rv p0 z)) -
      N * ((A + B * t) * ((N - (α + β * z)) ^ 2 * ((N + (α + β * z)) * ev (pmap rder p) t z))) := by
  simp only [sres, ev_padd, ev_sc, ev_pt, ev_pz, ev_lift, ev, rv]
  push_cast; ring

/-- `z` for `w`. -/
noncomputable def wz (α β N : Int) (l : ℝ) : ℝ := (N * cw l - α) / β

theorem hasDerivAt_cw {l : ℝ} (hl : 0 < l) : HasDerivAt cw ((1 - cw l ^ 2) / 2 / l) l := by
  have p1 : 0 < l + 1 := by linarith only [hl]
  refine (((hasDerivAt_id l).sub_const 1).div ((hasDerivAt_id l).add_const 1) p1.ne').congr_deriv ?_
  simp only [id, cw]
  field_simp
  ring

/-- **A cell of Temme's form.** -/
theorem tcell {τ a t lo hi b0 ε m0 : ℝ} {A B α β N : Int} {i q M : ℕ} {p : Poly} {p0 h : Row} (ha : 0 < a) (hlo : 0 < lo) (h2 : lo ≤ hi)
    (hβ : 0 < β) (hN : 0 < N) (ht : |t| ≤ 2) (hu : 1 / a = (A + B * t) / 2 ^ i) (hz : ∀ l ∈ Icc lo hi, |wz α β N l| ≤ 2)
    (hm : ∀ l ∈ Icc lo hi, m0 ≤ 1 - cw l) (m00 : 0 < m0) (hτ : ∀ l ∈ Ioo lo hi, l ≠ 1 ∧ τ * (l - 1) = |l - 1|)
    (h0 : ∀ l ∈ Ioo lo hi, |(1 - cw l) * gg l - (1 - cw l) + 2 * cw l * (rv p0 (wz α β N l) / 2 ^ q)| ≤ b0) (c0 : 0 < rv h t)
    (H : pmag (pE (sres A B α β N i q p p0 h)) ≤ M) (hε : b0 + M / (2 * N ^ 3 * β * 2 ^ (q + i)) ≤ ε * (m0 * (rv h t / 2 ^ q))) :
    |(igamma a (a * hi) - Real.exp (-lnG a) / (rv h t / 2 ^ q) * app τ a (fun l => ev p t (wz α β N l) / 2 ^ q) (a * hi)) -
        (igamma a (a * lo) - Real.exp (-lnG a) / (rv h t / 2 ^ q) * app τ a (fun l => ev p t (wz α β N l) / 2 ^ q) (a * lo))| ≤
      ε * (igamma a (a * hi) - igamma a (a * lo)) := by
  have q0 : (0 : ℝ) < 2 ^ q := by positivity
  have i0 : (0 : ℝ) < 2 ^ i := by positivity
  have β0 : (0 : ℝ) < β := by exact_mod_cast hβ
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine piece_k (s' := fun l => ev (pmap rder p) t (wz α β N l) * (N * ((1 - cw l ^ 2) / 2 / l) / β) / 2 ^ q) ha (by positivity) hlo h2
    (fun l hl => ?_) hτ (fun l hl => ?_)
  · exact (HasDerivAt.comp (h₂ := ev p t) (h := wz α β N) l (hasDerivAt_ev t p _)
      ((((hasDerivAt_cw (hlo.trans_le hl.1)).const_mul (N : ℝ)).sub_const (α : ℝ)).div_const (β : ℝ))).div_const (2 ^ q)
  have hl' : l ∈ Icc lo hi := ⟨hl.1.le, hl.2.le⟩
  have l0 : 0 < l := hlo.trans hl.1
  have b := h0 l hl
  have R := (abs_ev_le ht (hz l hl') (sres A B α β N i q p p0 h)).trans (by exact_mod_cast H : _ ≤ (M : ℝ))
  rw [ev_sres] at R
  have ez : (α + β * wz α β N l : ℝ) = N * cw l := by unfold wz; field_simp; ring
  rw [ez] at R
  have lam : l - 1 = 2 * cw l / (1 - cw l) := by
    have p1 : 0 < l + 1 := by linarith only [l0]
    have e : 1 - cw l = 2 / (l + 1) := by unfold cw; field_simp; ring
    rw [e]; unfold cw; field_simp
  have hA : (A + B * t : ℝ) = 2 ^ i * (1 / a) := by rw [hu]; field_simp
  rw [hA] at R
  have m := hm l hl'
  set z := wz α β N l
  set w := cw l
  set c := rv h t
  set P := ev p t z
  set P0 := rv p0 z
  set P' := ev (pmap rder p) t z
  have m1 : 0 < 1 - w := m00.trans_le m
  have S0 : (0 : ℝ) < 2 * N ^ 3 * β * 2 ^ (q + i) := by positivity
  set r := (2 * N ^ 2 * β * 2 ^ i * ((N - N * w) * (2 ^ q - c)) + 4 * N ^ 2 * β * 2 ^ i * (N * w * (P - P0)) -
    N * (2 ^ i * (1 / a) * ((N - N * w) ^ 2 * ((N + N * w) * P')))) / (2 * N ^ 3 * β * 2 ^ (q + i)) with hr
  have r1 : |r| ≤ M / (2 * N ^ 3 * β * 2 ^ (q + i)) := by
    rw [hr, abs_div, abs_of_pos S0]
    exact div_le_div_of_nonneg_right R S0.le
  have e : gg l + (l - 1) * (P / 2 ^ q) - l * (P' * (N * ((1 - w ^ 2) / 2 / l) / β) / 2 ^ q) / a - c / 2 ^ q =
      (((1 - w) * gg l - (1 - w) + 2 * w * (P0 / 2 ^ q)) + r) / (1 - w) := by
    rw [lam, hr, pow_add, eq_div_iff m1.ne']
    field_simp
    ring
  rw [e, abs_div, abs_of_pos m1, div_le_iff₀ m1]
  refine (abs_add_le _ _).trans ((add_le_add b r1).trans (hε.trans ?_))
  have e0 : 0 ≤ ε * (m0 * (c / 2 ^ q)) := le_trans (add_nonneg ((abs_nonneg _).trans b) ((abs_nonneg _).trans r1)) hε
  have k0 : 0 < c / 2 ^ q := by positivity
  have ε0 : 0 ≤ ε * (c / 2 ^ q) := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) m00
    linarith only [this, e0]
  have := mul_le_mul_of_nonneg_left m ε0
  linarith only [this]

end Mathri.Special.GammaInc
