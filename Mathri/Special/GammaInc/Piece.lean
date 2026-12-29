/-
The residual of `Mathri.Special.GammaInc.piece` for `s(λ) = Σ_{k≤K} u^k·S_k(v(λ))`, `u = 1/a`, with polynomials `S_k`
in a variable `v` of `λ` for which `λ - 1 = N(v)/M(v)` and `λ·v'(λ) = θ(v)` are polynomials too. With `1/G(a) ≈ Σ γ_k·u^k`,

    M·(g + (λ-1)·s - λ·s'·u - 1/G) ≈ (M·g - M + N·S_0) + Σ_{k=1}^{K} u^k·(N·S_k - γ_k·M - M·θ·S_{k-1}') - u^(K+1)·M·θ·S_K',

each bracket a polynomial that is small on the piece, by the sum of the magnitudes of its terms (`bnd`), but the
first, for which `g` counts (`Mathri.Special.GammaInc.Tail`, `Mathri.Special.GammaInc.Centre`).
-/
module

public import Mathri.Special.GammaInc.Uniform
public import Mathri.Real.ListPoly

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Mathri.Real

/-- The derivative. -/
def pder : List ℚ → List ℚ
  | [] => []
  | _ :: cs => padd cs (0 :: pder cs)

theorem hasDerivAt_pv : ∀ (p : List ℚ) (x : ℝ), HasDerivAt (pv p) (pv (pder p) x) x
  | [], x => HasDerivAt.congr_deriv (f := pv []) (hasDerivAt_const x (0 : ℝ)) (by simp [pder])
  | c :: cs, x => by
    have h := ((hasDerivAt_id x).mul (hasDerivAt_pv cs x)).const_add (c : ℝ)
    refine HasDerivAt.congr_deriv (f := pv (c :: cs)) h ?_
    simp only [pder, pv_padd, pv_cons, id]
    push_cast; ring

/-- `Σ u^k·S_k(v)`. -/
noncomputable def sm (u : ℝ) : List (List ℚ) → ℝ → ℝ
  | [], _ => 0
  | p :: ps, v => pv p v + u * sm u ps v

theorem hasDerivAt_sm (u : ℝ) : ∀ (S : List (List ℚ)) (v : ℝ), HasDerivAt (sm u S) (sm u (S.map pder) v) v
  | [], v => by simpa [sm] using hasDerivAt_const v (0 : ℝ)
  | p :: ps, v => (hasDerivAt_pv p v).add ((hasDerivAt_sm u ps v).const_mul u)

/-- The bound of the brackets from the second on, over `u`; `q` is the polynomial before. -/
def bnd (N M T : List ℚ) (r u0 : ℚ) : List ℚ → List (List ℚ) → List ℚ → ℚ
  | g :: gs, p :: ps, q =>
    pabs (padd (pmul N p) (padd (psmul (-g) M) (psmul (-1) (pmul T (pder q))))) r + u0 * bnd N M T r u0 gs ps p
  | _, _, q => pabs (pmul T (pder q)) r

theorem bnd_nonneg {N M T : List ℚ} {r u0 : ℚ} (hr : 0 ≤ r) (hu : 0 ≤ u0) :
    ∀ (gs : List ℚ) (S : List (List ℚ)) (q : List ℚ), 0 ≤ bnd N M T r u0 gs S q
  | g :: gs, p :: ps, q => add_nonneg (pabs_nonneg hr _) (mul_nonneg hu (bnd_nonneg hr hu gs ps p))
  | [], _, q => by simp only [bnd]; exact pabs_nonneg hr _
  | _ :: _, [], q => by simp only [bnd]; exact pabs_nonneg hr _

theorem bnd_spec {N M T : List ℚ} {r u0 : ℚ} {u v : ℝ} (hv : |v| ≤ r) (hu : 0 ≤ u) (hu0 : u ≤ u0) :
    ∀ (gs : List ℚ) (S : List (List ℚ)) (q : List ℚ), gs.length = S.length →
      |pv N v * sm u S v - pv M v * pv gs u - pv T v * (pv (pder q) v + u * sm u (S.map pder) v)| ≤
        bnd N M T r u0 gs S q
  | [], [], q, _ => by
    have h := abs_pv_le hv (pmul T (pder q))
    rw [pv_pmul] at h
    simp only [sm, pv_nil, List.map_nil, mul_zero, add_zero, sub_zero, zero_sub, abs_neg, bnd]
    exact h
  | g :: gs, p :: ps, q, hl => by
    have ih := bnd_spec (N := N) (M := M) (T := T) hv hu hu0 gs ps p (by simpa using hl)
    have h := abs_pv_le hv (padd (pmul N p) (padd (psmul (-g) M) (psmul (-1) (pmul T (pder q)))))
    simp only [pv_padd, pv_pmul, pv_psmul] at h
    push_cast at h
    simp only [sm, pv_cons, List.map_cons, bnd]
    push_cast
    set A := pv N v * sm u ps v - pv M v * pv gs u - pv T v * (pv (pder p) v + u * sm u (ps.map pder) v)
    have e : pv N v * (pv p v + u * sm u ps v) - pv M v * (g + u * pv gs u) -
        pv T v * (pv (pder q) v + u * (pv (pder p) v + u * sm u (ps.map pder) v)) =
        (pv N v * pv p v + (-(g : ℝ) * pv M v + -1 * (pv T v * pv (pder q) v))) + u * A := by simp only [A]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add h ?_)
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul hu0 ih (abs_nonneg _) (hu.trans hu0)

/-- The variable `v` on `[lo, hi]`. -/
structure Coord (N M θ : List ℚ) (r m0 : ℚ) (lo hi : ℝ) (v : ℝ → ℝ) : Prop where
  lo0 : 0 < lo
  le : lo ≤ hi
  m00 : 0 < m0
  abs : ∀ l ∈ Icc lo hi, |v l| ≤ r
  der : ∀ l ∈ Icc lo hi, HasDerivAt v (pv θ (v l) / l) l
  lam : ∀ l ∈ Icc lo hi, pv N (v l) = pv M (v l) * (l - 1)
  den : ∀ l ∈ Icc lo hi, (m0 : ℝ) ≤ pv M (v l)

theorem Coord.sub {N M θ : List ℚ} {r m0 : ℚ} {lo hi lo' hi' : ℝ} {v : ℝ → ℝ} (C : Coord N M θ r m0 lo hi v)
    (h1 : lo ≤ lo') (h2 : lo' ≤ hi') (h3 : hi' ≤ hi) : Coord N M θ r m0 lo' hi' v :=
  have m : ∀ l ∈ Icc lo' hi', l ∈ Icc lo hi := fun _ hl => ⟨h1.trans hl.1, hl.2.trans h3⟩
  ⟨C.lo0.trans_le h1, h2, C.m00, fun l hl => C.abs l (m l hl), fun l hl => C.der l (m l hl), fun l hl => C.lam l (m l hl),
    fun l hl => C.den l (m l hl)⟩

/-- What is asked of `1/G(a)`: `γ` are the coefficients after the first, `1`. -/
def GOK (γ : List ℚ) (eG a : ℝ) : Prop :=
  |Real.exp (-lnG a) - (1 + 1 / a * pv γ (1 / a))| ≤ eG ∧ 98 / 100 ≤ Real.exp (-lnG a) ∧
    Real.exp (-lnG a) ≤ 102 / 100

/-- **One piece by polynomials.** -/
theorem piece_poly {N M θ : List ℚ} {r m0 : ℚ} {lo hi : ℝ} {v : ℝ → ℝ} (C : Coord N M θ r m0 lo hi v) {τ a : ℝ}
    {γ : List ℚ} {S0 : List ℚ} {S : List (List ℚ)} {u0 b0 eG ε : ℚ} (hlen : γ.length = S.length)
    (_hu0 : 0 < u0) (ha0 : 0 < a) (ha : 1 / a ≤ u0) (hG : GOK γ eG a)
    (hτ : ∀ l ∈ Ioo lo hi, l ≠ 1 ∧ τ * (l - 1) = |l - 1|)
    (h0 : ∀ l ∈ Ioo lo hi, |pv M (v l) * gg l - pv M (v l) + pv N (v l) * pv S0 (v l)| ≤ b0)
    (hε : (b0 + u0 * bnd N M (pmul M θ) r u0 γ S S0) / m0 + eG ≤ ε * (98 / 100)) :
    |(igamma a (a * hi) - app τ a (fun l => sm (1 / a) (S0 :: S) (v l)) (a * hi)) -
        (igamma a (a * lo) - app τ a (fun l => sm (1 / a) (S0 :: S) (v l)) (a * lo))| ≤
      ε * (igamma a (a * hi) - igamma a (a * lo)) := by
  have u00 : 0 ≤ 1 / a := by positivity
  have hm : (0 : ℝ) < m0 := by exact_mod_cast C.m00
  refine piece (s' := fun l => sm (1 / a) ((S0 :: S).map pder) (v l) * (pv θ (v l) / l)) ha0
    C.lo0 C.le
    (fun l hl => (hasDerivAt_sm (1 / a) (S0 :: S) (v l)).comp l (C.der l hl)) hτ ?_
  intro l hl
  have hl' : l ∈ Icc lo hi := ⟨hl.1.le, hl.2.le⟩
  have l0 : 0 < l := C.lo0.trans_le hl'.1
  have h1 := h0 l hl
  have h2 := bnd_spec (N := N) (M := M) (T := pmul M θ) (C.abs l hl') u00 ha γ S S0 hlen
  have h3 := C.lam l hl'
  have h4 := C.den l hl'
  obtain ⟨g1, g2, -⟩ := hG
  rw [pv_pmul] at h2
  set B := bnd N M (pmul M θ) r u0 γ S S0
  set m := pv M (v l)
  set u := 1 / a
  set X := gg l + (l - 1) * sm u (S0 :: S) (v l) - l * (sm u ((S0 :: S).map pder) (v l) * (pv θ (v l) / l)) / a -
    Real.exp (-lnG a)
  have m0' : 0 < m := hm.trans_le h4
  set A := m * gg l - m + pv N (v l) * pv S0 (v l) with hA
  set D := pv N (v l) * sm u S (v l) - m * pv γ u - m * pv θ (v l) * (pv (pder S0) (v l) + u * sm u (S.map pder) (v l)) with hD
  have e : X = (A + u * D) / m - (Real.exp (-lnG a) - (1 + u * pv γ u)) := by
    rw [eq_sub_iff_add_eq, eq_div_iff m0'.ne']
    simp only [X, hA, hD, sm, List.map_cons, h3, u]
    field_simp
    ring
  have hB : 0 ≤ (B : ℝ) := (abs_nonneg _).trans h2
  have hb : 0 ≤ (b0 : ℝ) := (abs_nonneg _).trans h1
  have k1 : |A + u * D| ≤ b0 + u0 * B := by
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_of_nonneg u00]
    exact mul_le_mul ha h2 (abs_nonneg _) (u00.trans ha)
  have k2 : |(A + u * D) / m| ≤ (b0 + u0 * B) / m0 := by
    rw [abs_div, abs_of_pos m0']
    exact div_le_div₀ ((abs_nonneg _).trans k1) k1 hm h4
  have hε' : ((b0 : ℝ) + u0 * B) / m0 + eG ≤ ε * (98 / 100) := by
    have h := (Rat.cast_le (K := ℝ)).2 hε
    push_cast at h
    exact h
  have ε0 : 0 ≤ (ε : ℝ) := by
    have : 0 ≤ ((b0 : ℝ) + u0 * B) / m0 := (abs_nonneg _).trans k2
    have : 0 ≤ (eG : ℝ) := (abs_nonneg _).trans g1
    linarith only [hε', this, ‹0 ≤ ((b0 : ℝ) + u0 * B) / m0›]
  change |X| ≤ _
  rw [e]
  have k3 := abs_sub ((A + u * D) / m) (Real.exp (-lnG a) - (1 + u * pv γ u))
  have k4 := mul_le_mul_of_nonneg_left g2 ε0
  linarith only [k2, k3, k4, g1, hε']

end Mathri.Special.GammaInc
