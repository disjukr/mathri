/-
What the final statements of the region below the transition need: the limits of `J_n` at 0 (`along_j_lim`), the step of the dominant solution
as a step of its state (`St.step`), and the passage to the relative error (`rel_of`) with the lower bounds of `|x·Y_n'|` (`St.d_ge`).
-/
module

public import Mathri.Special.BesselN.ExpFin
public import Mathri.Special.BesselN.Order
public import Mathri.Special.BesselN.TransPol
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Filter Topology Mathri.Special.BesselJ Mathri.Special.BesselI

theorem ev1_cont : ∀ r : List ℤ, Continuous fun b : ℝ => ev1 b r
  | [] => by simp only [ev1]; fun_prop
  | c :: r => by have := ev1_cont r; simp only [ev1]; fun_prop

theorem ev2_cont : ∀ M : List (List ℤ), Continuous fun p : ℝ × ℝ => ev2 p.1 p.2 M
  | [] => by simp only [ev2]; fun_prop
  | r :: M => by
    have := ev2_cont M
    have h := (ev1_cont r).comp (continuous_snd (X := ℝ) (Y := ℝ))
    simp only [ev2]
    exact h.add (continuous_fst.mul this)

theorem wC_lim (N k p : ℤ) (M : List (List ℤ)) {n : ℝ} (n0 : 0 < n) : ∃ w, Tendsto (wC N k p M n) (𝓝[>] 0) (𝓝 w) := by
  obtain ⟨-, g, w⟩ := k_lim n0
  have a : Tendsto (fun x => (aC p n x, bC N k n x)) (𝓝[>] 0) (𝓝 ((16 / p * 1 : ℝ), (N * s3 * (n ^ 2 / n ^ 3) - k : ℝ))) :=
    (w.const_mul (16 / p : ℝ)).prodMk_nhds ((g.const_mul (N * s3 : ℝ)).sub_const (k : ℝ))
  exact ⟨_, (((ev2_cont M).tendsto _).comp a).div_const (2 ^ 50)⟩

theorem jR_lim {n : ℕ} (hn : 1 ≤ n) : Tendsto (jR n) (𝓝[>] 0) (𝓝 0) := by
  have c : Continuous (jR n) := by
    rw [show jR n = fun x => (x / 2) ^ n * E (ic n) (-(x ^ 2 / 4)) from funext (jR_eq n)]
    have e : Continuous (E (ic n)) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_E (ic_small n) x).continuousAt
    fun_prop
  have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [jR_eq, zero_div, zero_pow (by omega), zero_mul] at this

theorem sN_lim {n : ℕ} (hn : 1 ≤ n) (c : ℝ) : Tendsto (fun x => sN (jR 0) (jR 1) n x / c) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x => dN (jR 0) (jR 1) n x / c) (𝓝[>] 0) (𝓝 0) := by
  have p : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have a : Tendsto (fun x => sN (jR 0) (jR 1) n x) (𝓝[>] 0) (𝓝 0) := (jR_lim hn).congr' (p.mono fun x hx => (sN_jR n hx).symm)
  have b : Tendsto (fun x => sN (jR 0) (jR 1) (n + 1) x) (𝓝[>] 0) (𝓝 0) :=
    (jR_lim (by omega : 1 ≤ n + 1)).congr' (p.mono fun x hx => (sN_jR _ hx).symm)
  have i : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · simpa using a.div_const c
  · simpa [dN] using ((a.const_mul (n : ℝ)).sub (i.mul b)).div_const c

theorem along_j_lim {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (N k p : ℤ) (M M₁ : List (List ℤ)) :
    Tendsto (zE (-1) n (fun x => sN (jR 0) (jR 1) n x / c) (fun x => dN (jR 0) (jR 1) n x / c) (wC N k p M n) (wC N k p M₁ n)) (𝓝[>] 0) (𝓝 0) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨y, d⟩ := sN_lim hn c
  obtain ⟨w, hw⟩ := wC_lim N k p M n0
  obtain ⟨w₁, hw₁⟩ := wC_lim N k p M₁ n0
  have a := a_lim n0
  have k' := (k_lim n0).1
  have r : Tendsto (rE n) (𝓝[>] 0) (𝓝 (rE n 0)) :=
    ((show Continuous (rE (n : ℝ)) by unfold rE; fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  have := ((a.mul hw).mul d).sub (y.mul (a.mul ((((k'.div_const 2).sub (r.const_mul (-1))).mul hw).add (k'.mul hw₁))))
  convert this using 1
  · rfl
  · simp

theorem St.step {n e K l G β : ℝ} {y d W W₁ W₂ : ℝ → ℝ} (h : Along 1 n e K y d W W₁ W₂ (l ≤ ·)) (hl : l ≤ e) {m M' E ζ p q E' ζ' : ℝ}
    (hs : St E ζ n y d W W₁ e) (m0 : 0 < m) (β0 : 0 < β) (hG : gE n e ≤ G) (hβ : β + 6 * G ≤ 2)
    (hm : ∀ t, l ≤ t → t ≤ e → m ≤ W t) (hM' : ∀ t, l ≤ t → t ≤ e → W t ≤ M') (hp : ζ / (m ^ 2 * (2 - G)) ≤ p)
    (hq : K * M' / (β * m ^ 2) * (G / 3) ≤ q) (q1 : q < 1) (hE' : E + p + (1 + E + p) / (1 - q) * q ≤ E')
    (hζ' : ζ + (1 + E + p) / (1 - q) * K * M' / β * G ^ 2 ≤ ζ') : St E' ζ' n y d W W₁ l := by
  have l0 := h.l0 l le_rfl
  have := aE_pos 1 l0 (hl.trans_lt h.en)
  have := rE_pos l0 (hl.trans_lt h.en)
  obtain ⟨a, b⟩ := dom_step h hl m0 β0 hG hβ hm hM' hs.1 hs.2 hp hq q1
  rw [abs_one] at a b
  exact ⟨a.trans hE', b.trans (mul_le_mul_of_nonneg_right hζ' (by positivity))⟩

theorem rel_of {f c A E δ : ℝ} (hc : c ≠ 0) (hA : 0 < A) (h : |f / c / A - 1| ≤ E) (hE : E < 1) (hδ : E ≤ δ * (1 - E)) :
    |c * A - f| ≤ δ * |f| ∧ (1 - E) * A ≤ |f / c| := by
  have e : f = c * A * (f / c / A) := by field_simp
  have a : 1 - E ≤ |f / c / A| := by
    have := abs_sub_abs_le_abs_sub 1 (f / c / A)
    rw [abs_one, abs_sub_comm] at this
    linarith only [this, h]
  constructor
  · have e1 : c * A - f = -(c * A * (f / c / A - 1)) := by linear_combination -e
    have e2 : |f| = |c| * A * |f / c / A| := by conv_lhs => rw [e, abs_mul, abs_mul, abs_of_pos hA]
    have c0 := abs_pos.2 hc
    have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left (((abs_nonneg _).trans h).trans hδ) (by linarith only [hE])
    rw [e1, e2, abs_neg, abs_mul, abs_mul, abs_of_pos hA]
    have b := h.trans (hδ.trans (mul_le_mul_of_nonneg_left a δ0))
    have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ |c| * A)
    linarith only [this]
  · rw [abs_div (f / c), abs_of_pos hA, le_div_iff₀ hA] at a
    exact a

theorem St.d_ge {E ζ n x : ℝ} {y d W W₁ : ℝ → ℝ} (h : St E ζ n y d W W₁ x) (hx : 0 < x) (hn : x < n) {m M₁ G ρ : ℝ} (m0 : 0 < m)
    (w0 : m ≤ W x) (w₁ : |W₁ x| ≤ M₁) (hG : gE n x ≤ G) (hE : E ≤ 1 / 2) (hρ : ρ ≤ 1 - G / 2 - G * M₁ / m - 2 * ζ / m ^ 2) :
    ρ * rE n x * |y x| ≤ |d x| := by
  obtain ⟨h1, h2⟩ := h
  have a0 := aE_pos 1 hx hn; have r0 := rE_pos hx hn; have g0 := gE_pos hx hn; have k0 := kE_pos hx hn
  have W0 := m0.trans_le w0
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h2) (by positivity)
  have G0 := g0.le.trans hG
  have M0 := (abs_nonneg _).trans w₁
  have b := (rel_of (f := y x) (E := E) (c := 1) one_ne_zero (mul_pos a0 W0) (by rwa [div_one]) (by linarith only [hE]) (δ := 2) (by linarith only [hE, (abs_nonneg _).trans h1])).2
  rw [div_one] at b
  have b : aE 1 n x * W x ≤ 2 * |y x| := by
    have := mul_le_mul_of_nonneg_right hE (mul_pos a0 W0).le
    linarith only [this, b]
  have k1 : kE n x ≤ G * rE n x := by
    rw [(k_r hx hn).1]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left g0.le (by linarith only [wE_pos hx hn])).trans hG) r0.le
  have e : y x * (aE 1 n x * (rE n x * W x)) = -(aE 1 n x * W x * d x) + zE 1 n y d W W₁ x + y x * (aE 1 n x * (kE n x * (W x / 2 + W₁ x))) := by
    rw [zE, fD]; ring
  have t := abs_add_three (-(aE 1 n x * W x * d x)) (zE 1 n y d W W₁ x) (y x * (aE 1 n x * (kE n x * (W x / 2 + W₁ x))))
  rw [← e, abs_neg, abs_mul, abs_mul (aE 1 n x * W x), abs_mul (y x), abs_mul (aE 1 n x) (kE n x * _), abs_mul (kE n x), abs_of_pos a0, abs_of_pos k0,
    abs_of_pos (by positivity : 0 < aE 1 n x * (rE n x * W x)), abs_of_pos (mul_pos a0 W0)] at t
  have s : |W x / 2 + W₁ x| ≤ W x / 2 + M₁ := (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity : 0 < W x / 2)]; linarith only [w₁])
  have s1 := mul_le_mul_of_nonneg_left (mul_le_mul k1 s (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ |y x| * aE 1 n x)
  have s2 := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ ζ * (aE 1 n x * rE n x) / W x)
  rw [show ζ * (aE 1 n x * rE n x) / W x * (aE 1 n x * W x) = ζ * (aE 1 n x ^ 2 * rE n x) by field_simp] at s2
  refine le_of_mul_le_mul_left ?_ (mul_pos a0 W0)
  have s3 : M₁ ≤ M₁ / m * W x := by rw [div_mul_eq_mul_div, le_div_iff₀ m0]; exact mul_le_mul_of_nonneg_left w0 M0
  have s4 : ζ * (aE 1 n x * rE n x) / W x ≤ ζ / m ^ 2 * (aE 1 n x * rE n x) * W x := by
    rw [div_le_iff₀ W0, show ζ / m ^ 2 * (aE 1 n x * rE n x) * W x * W x = ζ * (aE 1 n x * rE n x) * (W x ^ 2 / m ^ 2) by ring]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).2 (pow_le_pow_left₀ m0.le w0 2))
  have s5 := mul_le_mul_of_nonneg_right s4 (by positivity : 0 ≤ 2 * |y x|)
  have s6 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ |y x| * aE 1 n x * (G * rE n x))
  have s7 := mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ |y x| * aE 1 n x * rE n x * W x)
  have z : (1 - G / 2 - G * M₁ / m - 2 * ζ / m ^ 2) * (|y x| * aE 1 n x * rE n x * W x) = |y x| * (aE 1 n x * (rE n x * W x)) -
    |y x| * aE 1 n x * (G * rE n x * (W x / 2)) - |y x| * aE 1 n x * (G * rE n x) * (M₁ / m * W x) -
      ζ / m ^ 2 * (aE 1 n x * rE n x) * W x * (2 * |y x|) := by ring
  rw [z] at s7
  linarith only [t, h2, s1, s2, s5, s6, s7]

theorem exists_q {n : ℕ} (hn : 1 ≤ n) : ∃ q : ℝ, 0 < q ∧ q ^ 3 * (n : ℝ) ^ 2 = 1 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨(1 / (n : ℝ) ^ 2) ^ (1 / 3 : ℝ), by positivity, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  field_simp

/-- `r ≥ 9.8` left of the right end. -/
theorem r_ge {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ xT n q (-sE ^ 2)) : 49 / 5 ≤ rE n x := by
  obtain ⟨⟨x0, xn⟩, r, -⟩ := edgeE hn hq hq1 h3
  refine le_trans ?_ (gE_mono hx hx1 xn).2
  rw [r, le_div_iff₀ hq, sE]
  linarith only [hq1]

/-! ## The right end -/

theorem eb_out {L : ℤ} {M : List (List ℤ)} {q μ H d d' S : ℝ} {Φ V : ℝ → ℝ} (h : EB L M q Φ V μ H S) (m0 : 0 < μ) (d0 : 0 ≤ d) (d1 : 0 ≤ d')
    (h1 : H ≤ (μ * d) ^ 2) (h2 : H ≤ d' ^ 2) : |Φ S - pT L M q S| ≤ d ∧ |V S - pV L M q S| ≤ d' := by
  rw [EB] at h
  constructor
  · have := abs_le_of_sq_le_sq (h := ((le_add_of_nonneg_right (sq_nonneg _)).trans h).trans h1) (by positivity)
    rw [abs_mul, abs_of_pos m0] at this
    exact le_of_mul_le_mul_left this m0
  · exact abs_le_of_sq_le_sq (h := ((le_add_of_nonneg_left (sq_nonneg _)).trans h).trans h2) d1

theorem k0_s : K0 * √sE = √(2 / Real.pi) * (41 / 48) := by
  rw [K0, mul_assoc, ← Real.sqrt_mul (by norm_num), sE]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num

theorem edge_quot {κ Φ i ex w D B m E : ℝ} (h : |κ * Φ - ex * w| ≤ D) (hi : ex * i = 1) (i0 : 0 < i) (iB : i ≤ B) (m0 : 0 < m) (hw : m ≤ w)
    (hE : D * B / m ≤ E) : |κ * Φ * i / w - 1| ≤ E := by
  have w0 := m0.trans_le hw
  have D0 := (abs_nonneg _).trans h
  rw [show κ * Φ * i / w - 1 = (κ * Φ - ex * w) * i / w by field_simp; linear_combination w * hi, abs_div, abs_mul, abs_of_pos i0, abs_of_pos w0]
  exact (div_le_div₀ (mul_nonneg D0 (i0.le.trans iB)) (mul_le_mul h iB i0.le D0) m0 hw).trans hE

/-! ## The cells of `Y_n` -/

noncomputable def cY : ℝ := -√(2 / Real.pi)
noncomputable def yY (n : ℕ) (x : ℝ) : ℝ := sN (yR 0) (yR 1) n x / cY
noncomputable def dY (n : ℕ) (x : ℝ) : ℝ := dN (yR 0) (yR 1) n x / cY

theorem cY_ne : cY ≠ 0 := neg_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'

theorem s3_pos : 0 < s3 := by rw [s3]; norm_num

theorem cell_y {k p : ℤ} (hw : wOK 3 k p = true) {n : ℕ} (hn : 16 ≤ n) {l e : ℝ} (hl : 0 < l) (he : e < n) (h1 : (k : ℝ) ≤ 3 * s3 * gE n l)
    (h2 : 3 * s3 * gE n e ≤ k + 1) {x : ℝ} (hx : l ≤ x) (hx1 : x ≤ e) : InC 3 k p n x := by
  have s := s3_pos
  have x0 := hl.trans_le hx
  refine inC_of hw (by exact_mod_cast hn) x0 (hx1.trans_lt he) ?_ ?_
  · have := mul_le_mul_of_nonneg_left (gE_mono hl hx (hx1.trans_lt he)).1 (by positivity : 0 ≤ 3 * s3)
    push_cast; linarith only [this, h1]
  · have := mul_le_mul_of_nonneg_left (gE_mono x0 hx1 he).1 (by positivity : 0 ≤ 3 * s3)
    push_cast; linarith only [this, h2]

theorem y_step {k p K lo hi : ℤ} {m : ℕ} {D : ℤ} {E₀ : List ℤ} {M : List (List ℤ)} (hr : rcOK m D E₀ 3 k p 1 K M = true) {m' : ℕ} {D' : ℤ}
    {E₁ : List ℤ} (hb : bdOK m' D' E₁ lo hi M = true) (lo0 : 0 < lo) (hw : wOK 3 k p = true) (hp0 : 0 < p) {n : ℕ} (hn : 16 ≤ n) {l e : ℝ} (hl : 0 < l) (hle : l ≤ e)
    (he : e < n) (h1 : (k : ℝ) ≤ 3 * s3 * gE n l) (h2 : 3 * s3 * gE n e ≤ k + 1) {G β E ζ P q E' ζ' : ℝ}
    (hs : St E ζ n (yY n) (dY n) (wC 3 k p M n) (wC 3 k p (eM k 0 M) n) e) (β0 : 0 < β) (hG : (k + 1 : ℝ) ≤ 3 * s3 * G) (hβ : β + 6 * G ≤ 2)
    (hp : ζ / ((lo / 2 ^ 50) ^ 2 * (2 - G)) ≤ P) (hq : K / 2 ^ 50 * (hi / 2 ^ 50) / (β * (lo / 2 ^ 50) ^ 2) * (G / 3) ≤ q) (q1 : q < 1)
    (hE' : E + P + (1 + E + P) / (1 - q) * q ≤ E') (hζ' : ζ + (1 + E + P) / (1 - q) * (K / 2 ^ 50) * (hi / 2 ^ 50) / β * G ^ 2 ≤ ζ') :
    St E' ζ' n (yY n) (dY n) (wC 3 k p M n) (wC 3 k p (eM k 0 M) n) l := by
  have c := fun x a b => cell_y hw hn hl he h1 h2 (x := x) a b
  have A := along_of sol_y (n := n) (σ := 1) hr hb lo0 (by norm_num) (by norm_num) hp0 cY (I := (l ≤ ·)) he (fun x a => hl.trans_le a) c
  have B := fun x a b => bdOK_spec hb hp0 (hl.trans_le a) (lt_of_le_of_lt b he) (c x a b)
  rw [Int.cast_one] at A
  have l0 : (0 : ℝ) < lo := by exact_mod_cast lo0
  exact St.step A hle hs (by positivity) β0 (le_of_mul_le_mul_left (h2.trans hG) (by have := s3_pos; positivity)) hβ (fun t a b => (B t a b).1)
    (fun t a b => (B t a b).2) hp hq q1 hE' hζ'

theorem y_join {k p p' lo hi lo' hi' l₁ h₁ κ₀ κ₁ : ℤ} {M M' : List (List ℤ)} {m₁ m₂ m₃ m₄ m₅ : ℕ} {D₁ D₂ D₃ D₄ D₅ : ℤ} {E₁ E₂ E₃ E₄ E₅ : List ℤ}
    (hb' : bdOK m₁ D₁ E₁ lo' hi' M' = true) (hb : bdOK m₂ D₂ E₂ lo hi M = true) (hd : bdOK m₃ D₃ E₃ l₁ h₁ (eM (k + 1) 0 M') = true) (l0 : 0 ≤ l₁)
    (j0 : jnOK m₄ D₄ E₄ κ₀ p' p M' M = true) (j1 : jnOK m₅ D₅ E₅ κ₁ p' p (eM (k + 1) 0 M') (eM k 0 M) = true)
    (hw' : wOK 3 (k + 1) p' = true) (hw : wOK 3 k p = true) (hp : 0 < p) (hp' : 0 < p') {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (hx : 0 < x) (hx1 : x < n)
    (hg : 3 * s3 * gE n x = k + 1) {m G E ζ E' ζ' : ℝ} (hs : St E ζ n (yY n) (dY n) (wC 3 (k + 1) p' M' n) (wC 3 (k + 1) p' (eM (k + 1) 0 M') n) x)
    (m0 : 0 < m) (a1 : m ≤ lo / 2 ^ 50) (a2 : m ≤ lo' / 2 ^ 50) (hG : (k + 1 : ℝ) ≤ 3 * s3 * G)
    (e1 : E + (1 + E) * (κ₀ / 2 ^ 50 / m) ≤ E') (e2 : (1 + κ₀ / 2 ^ 50 / m) * ζ + (1 + E) * G * (hi' / 2 ^ 50 * (κ₁ / 2 ^ 50) + h₁ / 2 ^ 50 * (κ₀ / 2 ^ 50)) ≤ ζ') :
    St E' ζ' n (yY n) (dY n) (wC 3 k p M n) (wC 3 k p (eM k 0 M) n) x := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have c' : InC 3 (k + 1) p' n x := inC_of hw' hn' hx hx1 (by push_cast; linarith only [hg]) (by push_cast; linarith only [hg])
  have c : InC 3 k p n x := inC_of hw hn' hx hx1 (by push_cast; linarith only [hg]) (by push_cast; linarith only [hg])
  have b' := bdOK_spec hb' hp' hx hx1 c'
  have b := bdOK_spec hb hp hx hx1 c
  have d := bdOK_spec hd hp' hx hx1 c'
  have g : ((3 : ℤ) : ℝ) * s3 * gE n x = k + 1 := by push_cast; exact hg
  have k0 := jnOK_spec j0 hp hp' hx hx1 g c'.a1
  have k1 := jnOK_spec j1 hp hp' hx hx1 g c'.a1
  have l0 : (0 : ℝ) ≤ l₁ := by exact_mod_cast l0
  rw [abs_sub_comm] at k0 k1
  refine hs.join hx hx1 m0 (a2.trans b'.1) b'.2 (a1.trans b.1) ?_ k0 k1 (le_of_mul_le_mul_left (hg.le.trans hG) (by have := s3_pos; positivity)) e1 e2
  rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ l₁ / 2 ^ 50).trans d.1)]
  exact d.2

theorem y_rel {k p lo hi l₁ h₁ : ℤ} {M : List (List ℤ)} {m₁ m₂ : ℕ} {D₁ D₂ : ℤ} {E₁ E₂ : List ℤ} (hb : bdOK m₁ D₁ E₁ lo hi M = true) (lo0 : 0 < lo)
    (hd : bdOK m₂ D₂ E₂ l₁ h₁ (eM k 0 M) = true) (l0 : 0 ≤ l₁) (hw : wOK 3 k p = true) (hp : 0 < p) {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (hx : 0 < x) (hx1 : x < n)
    (h1 : (k : ℝ) ≤ 3 * s3 * gE n x) (h2 : 3 * s3 * gE n x ≤ k + 1) {G E ζ δ : ℝ}
    (hs : St E ζ n (yY n) (dY n) (wC 3 k p M n) (wC 3 k p (eM k 0 M) n) x) (hG : (k + 1 : ℝ) ≤ 3 * s3 * G) (hE : E ≤ 1 / 2) (hδ : E ≤ δ * (1 - E))
    (hm : (1023 / 1024 : ℝ) ≤ lo / 2 ^ 50) (hρ : 4 / 5 ≤ 1 - G / 2 - G * (h₁ / 2 ^ 50) / (lo / 2 ^ 50) - 2 * ζ / (lo / 2 ^ 50) ^ 2) :
    |cY * (aE 1 n x * wC 3 k p M n x) - yR n x| ≤ δ * |yR n x| ∧ 4 / 5 * rE n x * |yR n x| ≤ |dN (yR 0) (yR 1) n x| ∧
      1023 / 1024 ≤ wC 3 k p M n x := by
  have c := cell_y hw hn hx hx1 h1 h2 le_rfl le_rfl
  have b := bdOK_spec hb hp hx hx1 c
  have d := bdOK_spec hd hp hx hx1 c
  have l0 : (0 : ℝ) ≤ l₁ := by exact_mod_cast l0
  have lo0 : (0 : ℝ) < lo := by exact_mod_cast lo0
  have w0 : (0 : ℝ) < lo / 2 ^ 50 := by positivity
  have r := hs.d_ge hx hx1 w0 b.1 (M₁ := h₁ / 2 ^ 50) (by rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ l₁ / 2 ^ 50).trans d.1)]; exact d.2)
    (le_of_mul_le_mul_left (h2.trans hG) (by have := s3_pos; positivity)) hE hρ
  have s := (rel_of cY_ne (mul_pos (aE_pos 1 hx hx1) (w0.trans_le b.1)) hs.1 (by linarith only [hE]) hδ).1
  rw [sN_yR n hx] at s
  refine ⟨s, ?_, hm.trans b.1⟩
  rw [yY, dY, abs_div, abs_div, sN_yR n hx, ← mul_div_assoc] at r
  exact (div_le_div_iff_of_pos_right (abs_pos.2 cY_ne)).1 r

end Mathri.Special.BesselN
