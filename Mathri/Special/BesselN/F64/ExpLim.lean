/-
`J_n x·√(2π)` against `√u·e^(-η)` as `x → 0`: the limit of the quotient is `e^(-μ)`, `μ` Stirling's corrections at `n` (`quot_lim`).
-/
module

public import Mathri.Special.BesselN.ExpCell
import Mathri.Special.BesselN.ExpJ
public import Mathri.Special.Beta.F64.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.ExpLim

open Filter Topology Mathri.Special.BesselJ Mathri.Special.BesselI Mathri.Special.BesselN Mathri.Special.Beta

theorem aE_pow {n : ℕ} {x : ℝ} (hx : 0 < x) (hn : x < n) :
    aE (-1) n x = √(1 / rE n x) * (x ^ n * Real.exp (rE n x) / (n + rE n x) ^ n) := by
  have r0 := rE_pos hx hn
  have p : 0 < n + rE n x := by linarith only [hx, hn, r0]
  rw [aE, etaE]
  congr 1
  rw [show -1 * ((n : ℝ) * (Real.log (n + rE n x) - Real.log x) - rE n x) = n * Real.log x + rE n x - n * Real.log (n + rE n x) by ring, Real.exp_sub,
    Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hx, Real.exp_log p]

theorem quot_lim {n : ℕ} (hn : 16 ≤ n) : ∃ e : ℝ, |e| ≤ 1 / 2 ^ 63 ∧
    Tendsto (fun x => sN (jR 0) (jR 1) n x / (1 / √(2 * Real.pi)) / aE (-1) n x) (𝓝[>] 0) (𝓝 (Real.exp (-(mu (1 / n) + e)))) := by
  have n16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith only [n16]
  have st := lG_stir n16
  refine ⟨lG n - ((n - 1 / 2) * Real.log n - n + cS + mu (1 / n)), st, ?_⟩
  have r : Continuous (rE (n : ℝ)) := by unfold rE; fun_prop
  have r0 : rE (n : ℝ) 0 = n := by simp [rE, Real.sqrt_sq n0.le]
  have ce : Continuous (E (ic n)) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_E (ic_small n) x).continuousAt
  have c : ContinuousAt (fun x => √(2 * Real.pi) * (E (ic n) (-(x ^ 2 / 4)) / 2 ^ n) * (√(rE n x) * ((n + rE n x) ^ n / Real.exp (rE n x)))) 0 := by
    refine Continuous.continuousAt ?_
    have := fun x => (Real.exp_pos (rE (n : ℝ) x)).ne'
    fun_prop (disch := exact this)
  have L := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have v : √(2 * Real.pi) * (E (ic n) (-((0 : ℝ) ^ 2 / 4)) / 2 ^ n) * (√(rE n (0 : ℝ)) * ((n + rE n (0 : ℝ)) ^ n / Real.exp (rE n (0 : ℝ)))) =
      Real.exp (-(mu (1 / n) + (lG n - ((n - 1 / 2) * Real.log n - n + cS + mu (1 / n))))) := by
    have e0 : E (ic n) (-((0 : ℝ) ^ 2 / 4)) = 1 / n.factorial := by
      rw [show -((0 : ℝ) ^ 2 / 4) = 0 by norm_num, E, tsum_eq_single 0 (fun k hk => by rw [zero_pow hk, mul_zero])]
      simp [ic]
    have f : (n.factorial : ℝ) = n * Real.exp (lG n) := by
      have g : 0 < Real.Gamma n := Real.Gamma_pos_of_pos n0
      rw [lG, Real.exp_log g, ← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one n0.ne']
    have p : (n : ℝ) ^ n = Real.exp (n * Real.log n) := by rw [Real.exp_nat_mul, Real.exp_log n0]
    have q : √(2 * Real.pi) = Real.exp cS := by
      rw [cS, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]; congr 1; ring
    have s : √(n : ℝ) = Real.exp (Real.log n / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos n0]; congr 1; ring
    have l : (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log n0).symm
    rw [r0, e0, f, q, s, show (n + n : ℝ) = 2 * n by ring, mul_pow, p]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [show Real.exp cS * (1 / (n * Real.exp (lG n)) / 2 ^ n) * (Real.exp (Real.log n / 2) * (2 ^ n * Real.exp (n * Real.log n) / Real.exp n)) =
      Real.exp cS * Real.exp (Real.log n / 2) * Real.exp (n * Real.log n) / (n * Real.exp (lG n) * Real.exp n) by field_simp]
    nth_rewrite 4 [l]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    congr 1; ring
  rw [v] at L
  refine L.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT n0] with x hx
  have R := rE_pos hx.1 hx.2
  have p : 0 < n + rE n x := by linarith only [n0, R]
  have x0 := hx.1
  rw [aE_pow hx.1 hx.2, sN_jR n hx.1, jR_eq, div_pow x, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have := Real.sqrt_pos.2 R
  have := Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)
  field_simp

/-- `W(1, g)·e^μ` near 1 for `g = b/10 ≤ 1/16`, from `(10D)`-fold coefficients `m` of `μ` in `b`. -/
theorem stir_near {P : ℕ} {M : List (List ℤ)} {m : List ℤ} {D ε : ℝ} (hD : 0 < D) (hm : ∀ b : ℝ, ev1 b m = D * mu (b / 10)) (h1 : (va1 M).headD 0 = 2 ^ P)
    (h : ∀ b : ℝ, 0 ≤ b → b ≤ 5 / 8 → |D * ev1 b (Mathri.Poly.deriv (va1 M)) + ev1 b (Mathri.Poly.deriv m) * ev1 b (va1 M)| ≤ ε * (D * 2 ^ P)) {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 5 / 8)
    (hμ : ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 16 → mu g ≤ 1 / 100) :
    |ev1 b (va1 M) / 2 ^ P * Real.exp (mu (b / 10)) - 1| ≤ ε := by
  have p0 : (0 : ℝ) < 2 ^ P := by positivity
  have ε0 : 0 ≤ ε := by
    have := (abs_nonneg _).trans (h 0 le_rfl (by norm_num))
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hd : ∀ y, HasDerivAt (fun y => ev1 y (va1 M) / 2 ^ P * Real.exp (ev1 y m / D))
      ((D * ev1 y (Mathri.Poly.deriv (va1 M)) + ev1 y (Mathri.Poly.deriv m) * ev1 y (va1 M)) / (D * 2 ^ P) * Real.exp (ev1 y m / D)) y := fun y => by
    refine (((ev1_hasD y (va1 M)).div_const (2 ^ P)).mul ((ev1_hasD y m).div_const D).exp).congr_deriv ?_
    field_simp
  have ex : ∀ y, 0 ≤ y → y ≤ 5 / 8 → Real.exp (ev1 y m / D) ≤ 8 / 5 := fun y a b => by
    rw [hm, mul_div_cancel_left₀ _ hD.ne']
    refine (Real.exp_le_exp.2 ((hμ (y / 10) (by positivity) (by linarith only [b])).trans (by norm_num : (1 / 100 : ℝ) ≤ 1 / 4))).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have g := (convex_Icc (0 : ℝ) (5 / 8)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε * (8 / 5)) (fun y _ => (hd y).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < D * 2 ^ P)]
      refine mul_le_mul ?_ (ex y hy.1 hy.2) (Real.exp_pos _).le ε0
      rw [div_le_iff₀ (by positivity)]; exact h y hy.1 hy.2) (Set.left_mem_Icc.2 (by norm_num)) (⟨b0, b1⟩ : b ∈ Set.Icc (0 : ℝ) (5 / 8))
  have z : ev1 0 (va1 M) = 2 ^ P := by
    have e : ∀ p : List ℤ, ev1 0 p = p.headD 0 := fun p => by cases p <;> simp [ev1]
    rw [e, h1]; push_cast; rfl
  have z' : ev1 0 m = 0 := by rw [hm]; simp [mu]
  simp only [z, z', zero_div, Real.exp_zero, mul_one, div_self p0.ne', sub_zero, Real.norm_eq_abs, abs_of_nonneg b0] at g
  rw [hm, mul_div_cancel_left₀ _ hD.ne'] at g
  refine g.trans ?_
  have := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ ε * (8 / 5))
  linarith only [this]

/-- `|D·W' + m'·W| ≤ K` at `W = M(1, ·)`, on `l ≤ 25b ≤ h`. -/
def stirB (m : ℕ) (D K : ℤ) (mm : List ℤ) (M : List (List ℤ)) (l h : ℤ) : Bool :=
  Mathri.Poly.force (va1 M) fun w =>
    absT m 25 0 25 [25] (padL m [K]) [padL m (Mathri.Poly.add (Mathri.Poly.smul D (Mathri.Poly.deriv w)) (Mathri.Poly.mul (Mathri.Poly.deriv mm) w))] l h

theorem stirB_ok {m : ℕ} {D K l h : ℤ} {mm : List ℤ} {M : List (List ℤ)} (H : stirB m D K mm M l h = true) {b : ℝ} (b0 : l ≤ 25 * b) (b1 : 25 * b ≤ h) :
    |D * ev1 b (Mathri.Poly.deriv (va1 M)) + ev1 b (Mathri.Poly.deriv mm) * ev1 b (va1 M)| ≤ K := by
  have e1 : ∀ p : List ℤ, ev1 b p = Mathri.Poly.ev p b := fun p => by
    induction p with
    | nil => rfl
    | cons c p ih => rw [ev1, Mathri.Poly.ev, ih]
  rw [stirB, Mathri.Poly.force_eq] at H
  have c := absT_spec H (a := 0) (b := b) (by norm_num) (by norm_num) (by push_cast; exact b0) (by push_cast; exact b1)
  rw [ev2, ev2, padL_ev, padL_ev, adL_ev, smL_ev, e1 (Mathri.Poly.mul _ _), Mathri.Poly.ev_mul, ← e1, ← e1] at c
  simpa [ev1] using c

theorem mu_le {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1 / 16) : |mu g| ≤ 1 / 100 := by
  have q0 : 0 ≤ g * g := mul_self_nonneg g
  have q1 : g * g ≤ 1 / 256 := (mul_le_mul h1 h1 h0 (by norm_num)).trans (by norm_num)
  have s : ∀ {c B : ℝ} (v : ℝ), |v| ≤ B → |c| + 1 / 256 * B ≤ B → |c + g * g * v| ≤ B := fun {c B} v hv hB => by
    refine (abs_add_le _ _).trans (le_trans ?_ hB)
    rw [abs_mul, abs_of_nonneg q0]
    linarith only [mul_le_mul q1 hv (abs_nonneg _) (by norm_num)]
  have a : |1 / 12 + g * g * (-1 / 360 + g * g * (1 / 1260 + g * g * (-1 / 1680 + g * g * (1 / 1188 + g * g *
      (-691 / 360360 + g * g * (1 / 156 + g * g * (-3617 / 122400)))))))| ≤ 9 / 100 := by
    refine s _ (?_ : _ ≤ (9 / 100 : ℝ)) (by norm_num [abs_of_pos])
    repeat refine s _ ?_ (by norm_num [abs_of_neg, abs_of_pos])
    norm_num [abs_of_neg]
  rw [mu, abs_mul, abs_of_nonneg h0]
  exact (mul_le_mul h1 a (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem wQ_lim (P : ℕ) (M : List (List ℤ)) {n : ℝ} (n0 : 0 < n) : Tendsto (wQ P 1 0 10 0 M n) (𝓝[>] 0) (𝓝 (ev1 (10 / n) (va1 M) / 2 ^ P)) := by
  obtain ⟨-, g, w⟩ := k_lim n0
  have a : Tendsto (fun x => (((1 : ℤ) : ℝ) * wE n x - (0 : ℤ), ((10 : ℤ) : ℝ) * gE n x - (0 : ℤ))) (𝓝[>] 0) (𝓝 ((1 : ℝ), 10 / n)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · simpa using w
    · have := g.const_mul (10 : ℝ)
      rw [show 10 * (n ^ 2 / n ^ 3) = 10 / n by field_simp] at this
      simpa using this
  rw [va1_ev]
  exact (((ev2_cont M).tendsto _).comp a).div_const (2 ^ P)

private theorem z_lim {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {W W₁ : ℝ → ℝ} {w w₁ : ℝ} (hw : Tendsto W (𝓝[>] 0) (𝓝 w)) (hw₁ : Tendsto W₁ (𝓝[>] 0) (𝓝 w₁)) :
    Tendsto (zE (-1) n (fun x => sN (jR 0) (jR 1) n x / c) (fun x => dN (jR 0) (jR 1) n x / c) W W₁) (𝓝[>] 0) (𝓝 0) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨y, d⟩ := sN_lim hn c
  have a := a_lim n0
  have k' := (k_lim n0).1
  have r : Tendsto (rE n) (𝓝[>] 0) (𝓝 (rE n 0)) :=
    ((show Continuous (rE (n : ℝ)) by unfold rE; fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  have := ((a.mul hw).mul d).sub (y.mul (a.mul ((((k'.div_const 2).sub (r.const_mul (-1))).mul hw).add (k'.mul hw₁))))
  convert this using 1
  · rfl
  · simp

/-- From the limit back to the point: `1/L` near 1 and `|L - Q| ≤ |Q|·q/(1 - q)`. -/
private theorem back {L Q q u v δ ε κ : ℝ} (L0 : 0 < L) (hL : u * v * L = 1) (hu : |u - 1| ≤ δ) (hv : |v - 1| ≤ ε) (h : |L - Q| ≤ |Q| / (1 - q) * q)
    (q0 : 0 ≤ q) (hq : q ≤ 35 / 1000 * κ) (hδ : δ ≤ 1 / 1000) (hε : ε ≤ 1 / 1000) (hκ : κ ≤ 1 / 1000) : |Q - 1| ≤ 21 / 20 * (ε + δ + 4 / 100 * κ) := by
  have δ0 := (abs_nonneg _).trans hu
  have ε0 := (abs_nonneg _).trans hv
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have e : |u * v - 1| ≤ 1001 / 1000 * δ + ε := by
    rw [show u * v - 1 = (u - 1) * v + (v - 1) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hv)
    rw [abs_mul, mul_comm]
    exact mul_le_mul (abs_le.2 ⟨by linarith only [v1, hε], by linarith only [v2, hε]⟩) hu (abs_nonneg _) (by norm_num)
  obtain ⟨e1, e2⟩ := abs_le.1 e
  have L2 : L ≤ 1003 / 1000 := by
    by_contra! H
    have : (1 - (1001 / 1000 * δ + ε)) * L ≤ u * v * L := mul_le_mul_of_nonneg_right (by linarith only [e1]) L0.le
    rw [hL] at this
    have t : (997 / 1000 + 1 / 10000 : ℝ) * L ≤ (1 - (1001 / 1000 * δ + ε)) * L := mul_le_mul_of_nonneg_right (by linarith only [hδ, hε]) L0.le
    linarith only [this, t, H]
  have a : |L - 1| ≤ 1003 / 1000 * (1001 / 1000 * δ + ε) := by
    rw [show L - 1 = -(L * (u * v - 1)) by linear_combination hL, abs_neg, abs_mul, abs_of_pos L0]
    exact mul_le_mul L2 e (abs_nonneg _) (by norm_num)
  have κ0 : 0 ≤ κ := by linarith only [q0, hq]
  have b : |Q| / (1 - q) * q ≤ 351 / 10000 * κ * |Q| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hq, hκ])]
    have h1 := mul_le_mul_of_nonneg_left hq (abs_nonneg Q)
    have h2 : 351 / 10000 * κ * |Q| * q ≤ 351 / 10000 * κ * |Q| * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith only [hq, hκ]) (by positivity)
    have h3 : 0 ≤ κ * |Q| := by positivity
    linarith only [h1, h2, h3]
  have h := h.trans b
  have Q1 : |Q| ≤ 101 / 100 := by
    have t := abs_sub_abs_le_abs_sub Q L
    rw [abs_sub_comm, abs_of_pos L0] at t
    have : 351 / 10000 * κ * |Q| ≤ 351 / 10000 * (1 / 1000) * |Q| := mul_le_mul_of_nonneg_right (by linarith only [hκ]) (abs_nonneg _)
    linarith only [t, h, this, L2]
  have c := mul_le_mul_of_nonneg_left Q1 (by positivity : 0 ≤ 351 / 10000 * κ)
  have t := abs_sub_le Q L 1
  rw [abs_sub_comm Q L] at t
  linarith only [t, a, h, c, δ0, ε0, κ0]

/-- `J` below the transition: the quotient by the form and the cross term. -/
theorem j_near {P : ℕ} {K : ℤ} {M : List (List ℤ)} (H : CellOK P 1 0 10 0 (-1) K M) {δ : ℝ} (hδ : δ ≤ 1 / 1000)
    (hW : ∀ b : ℝ, 0 ≤ b → b ≤ 5 / 8 → |ev1 b (va1 M) / 2 ^ P * Real.exp (mu (b / 10)) - 1| ≤ δ) (K1 : (K : ℝ) / 2 ^ P ≤ 1 / 1000)
    {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (x0 : 0 < x) (xn : x < n) (hg : gE n x ≤ 1 / 10) :
    |sN (jR 0) (jR 1) n x / (1 / √(2 * Real.pi)) / (aE (-1) n x * wQ P 1 0 10 0 M n x) - 1| ≤ 21 / 20 * (2 / 1 / 2 ^ 63 + δ + 4 / 100 * (K / 2 ^ P)) ∧
      |zE (-1) n (fun x => sN (jR 0) (jR 1) n x / (1 / √(2 * Real.pi))) (fun x => dN (jR 0) (jR 1) n x / (1 / √(2 * Real.pi))) (wQ P 1 0 10 0 M n)
        (wQ P 1 0 10 0 (eMQ 0 0 M) n) x| ≤ 11 / 1000 * (K / 2 ^ P) * (aE (-1) n x ^ 2 * rE n x) := by
  have n16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith only [n16]
  have p0 : (0 : ℝ) < 2 ^ P := by positivity
  have cell : ∀ t, 0 < t → t ≤ x → InQ 1 0 10 0 n t := fun t a b => by
    have tn := b.trans_lt xn
    have g1 := (gE_mono a b xn).1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast
    · linarith only [wE_pos a tn]
    · linarith only [wE_lt a tn]
    · linarith only [gE_pos a tn]
    · linarith only [g1, hg]
  have A := along_q sol_j H (by norm_num) (1 / √(2 * Real.pi)) (I := (0 < ·)) xn (fun _ h => h) cell
  rw [show (((-1 : ℤ)) : ℝ) = -1 by norm_num] at A
  obtain ⟨ly, ld⟩ := sN_lim (by omega : 1 ≤ n) (1 / √(2 * Real.pi))
  have lw := wQ_lim P M n0
  have lz := z_lim (by omega : 1 ≤ n) (1 / √(2 * Real.pi)) lw (wQ_lim P (eMQ 0 0 M) n0)
  have K0 : 0 ≤ (K : ℝ) / 2 ^ P := (abs_nonneg _).trans (H.res n x x0 xn (cell x x0 le_rfl))
  have bd := fun t a (b : t ≤ x) => abs_le.1 (H.w n t a (b.trans_lt xn) (cell t a b))
  have a0 := aE_pos (-1) x0 xn
  have g0 := gE_pos x0 xn
  have W0 : 0 < wQ P 1 0 10 0 M n x := by linarith only [(bd x x0 le_rfl).1]
  set κ := (K : ℝ) / 2 ^ P
  set Y : ℝ → ℝ := fun x => sN (jR 0) (jR 1) n x / (1 / √(2 * Real.pi)) with hY
  set Q := Y x / (aE (-1) n x * wQ P 1 0 10 0 M n x) with hQ
  have q0 : 0 ≤ κ / (3 * (31 / 32)) * gE n x := by positivity
  have hq : κ / (3 * (31 / 32)) * gE n x ≤ 35 / 1000 * κ := by
    have := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ κ / (3 * (31 / 32)))
    refine this.trans ?_
    rw [show κ / (3 * (31 / 32)) * (1 / 10) = 32 / 930 * κ by ring]
    linarith only [K0]
  obtain ⟨e, he, lq⟩ := quot_lim hn
  have b0 : 0 ≤ 10 / (n : ℝ) := by positivity
  have b1 : 10 / (n : ℝ) ≤ 5 / 8 := by rw [div_le_iff₀ n0]; linarith only [n16]
  have hu := hW _ b0 b1
  rw [show 10 / (n : ℝ) / 10 = 1 / n by field_simp] at hu
  have w0 : 0 < ev1 (10 / (n : ℝ)) (va1 M) / 2 ^ P := by
    by_contra! H
    have := mul_nonpos_of_nonpos_of_nonneg H (Real.exp_pos (mu (1 / n))).le
    linarith only [(abs_le.1 hu).1, this, hδ]
  have L := lq.div lw w0.ne'
  have R : |Real.exp (-(mu (1 / n) + e)) / (ev1 (10 / (n : ℝ)) (va1 M) / 2 ^ P) - Q| ≤ |Q| / (1 - κ / (3 * (31 / 32)) * gE n x) * (κ / (3 * (31 / 32)) * gE n x) := by
    refine le_of_tendsto (L.sub_const Q).abs ?_
    filter_upwards [Ioo_mem_nhdsGT x0] with t ht
    have := rec_near A ly ld lz (m := 31 / 32) (by norm_num) (fun t a b => by linarith only [(bd t a b).1]) (c := Q) (E := 0)
      (by rw [← hQ, sub_self, abs_zero]) le_rfl (by linarith only [hq, K1]) ht.1 ht.2.le
    simp only [Pi.div_apply]
    rw [div_div]
    simpa only [zero_add, add_zero] using this
  have hv : |Real.exp e - 1| ≤ 2 / 1 / 2 ^ 63 := by
    have := Real.abs_exp_sub_one_le (he.trans (by norm_num))
    linarith only [this, he]
  have N := back (div_pos (Real.exp_pos _) w0) (by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    have := (Real.exp_pos (mu (1 / n))).ne'; have := (Real.exp_pos e).ne'
    have : ev1 (10 / (n : ℝ)) (va1 M) ≠ 0 := fun h => by rw [h, zero_div] at w0; exact lt_irrefl _ w0
    field_simp) hu hv R q0 hq hδ (by norm_num) K1
  refine ⟨N, ?_⟩
  have z := rec_z A ly ld lz x0 le_rfl
  refine z.trans ?_
  have δ0 := (abs_nonneg _).trans hu
  have Q1 : |Q| ≤ 1004 / 1000 := by
    have := abs_sub_abs_le_abs_sub Q 1
    rw [abs_one] at this
    have h2 : (2 : ℝ) / 1 / 2 ^ 63 ≤ 1 / 1000000 := by norm_num
    linarith only [this, N, hδ, K1, h2]
  have y1 : |Y x| ≤ 104 / 100 * aE (-1) n x := by
    have : Y x = Q * (aE (-1) n x * wQ P 1 0 10 0 M n x) := by rw [hQ, div_mul_cancel₀]; positivity
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < aE (-1) n x * wQ P 1 0 10 0 M n x)]
    have h1 := mul_le_mul Q1 (mul_le_mul_of_nonneg_left (by linarith only [(bd x x0 le_rfl).2] : wQ P 1 0 10 0 M n x ≤ 33 / 32) a0.le) (by positivity) (by norm_num)
    linarith only [h1, a0]
  have r0 := rE_pos x0 xn
  have w0' := wE_pos x0 xn
  have kg : kE n x * gE n x ≤ 1 / 100 * rE n x := by
    have e1 : kE n x * gE n x = (1 - wE n x) * gE n x ^ 2 * rE n x := by
      rw [kE, div_mul_eq_mul_div, div_eq_iff w0'.ne']; linear_combination -(1 - wE n x) * gE n x * wgr x0 xn
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ r0.le
    have h1 : (1 - wE n x) * gE n x ^ 2 ≤ 1 * (1 / 10) ^ 2 :=
      mul_le_mul (by linarith only [w0']) (pow_le_pow_left₀ g0.le hg 2) (by positivity) (by norm_num)
    linarith only [h1]
  have s1 := mul_le_mul_of_nonneg_left y1 K0
  have s2 := mul_le_mul_of_nonneg_left kg (by positivity : 0 ≤ κ * (104 / 100 * aE (-1) n x) * aE (-1) n x)
  have s3 := mul_le_mul_of_nonneg_right s1 (by have := kE_pos x0 xn; positivity : 0 ≤ aE (-1) n x * kE n x * gE n x)
  have s4 : 0 ≤ κ * (aE (-1) n x ^ 2 * rE n x) := by positivity
  linarith only [s2, s3, s4]

end Mathri.Special.BesselN.F64.ExpLim
