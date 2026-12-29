/-
The parts of the region below the transition put together: a cell with its certificates as an `Along` (`along_of`), the state of the dominant
solution (`St`) from a cell to the next (`St.join`) and at the right end (`edge_st`), and the borders of the cells (`border`).
-/
module

public import Mathri.Special.BesselN.ExpEdgePol
public import Mathri.Special.BesselN.ExpJ
public import Mathri.Special.BesselN.ExpY
public import Mathri.Special.BesselN.Edge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Special.BesselJ (Sol)

/-! ## Cells -/

/-- `ω ≤ p/16` where `N·s³·g ≥ k` and `n ≥ 16`. -/
def wOK (N k p : ℤ) : Bool := decide (0 < N ∧ 0 < p ∧ (16 ≤ p ∨ (0 < k ∧ 16 * N ^ 2 * 5043 ^ 6 ≤ p ^ 3 * k ^ 2 * 3200 ^ 6)))

theorem inC_of {N k p : ℤ} (h : wOK N k p = true) {n x : ℝ} (hn : 16 ≤ n) (hx : 0 < x) (h1 : x < n) (b0 : (k : ℝ) ≤ N * s3 * gE n x)
    (b1 : N * s3 * gE n x ≤ k + 1) : InC N k p n x := by
  refine ⟨?_, b0, b1⟩
  rw [wOK, decide_eq_true_eq] at h
  obtain ⟨hN, hp, h | ⟨hk, h⟩⟩ := h
  · have : (16 : ℝ) ≤ p := by exact_mod_cast h
    linarith only [this, wE_lt hx h1]
  by_contra c
  have c := not_le.1 c
  have w0 := wE_pos hx h1; have g0 := gE_pos hx h1; have r0 := rE_pos hx h1
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h : 16 * (N : ℝ) ^ 2 * 5043 ^ 6 ≤ p ^ 3 * k ^ 2 * 3200 ^ 6 := by exact_mod_cast h
  have e : wE n x ^ 3 * gE n x ^ 2 * n ^ 2 = 1 := by
    have a : gE n x * rE n x ^ 3 = n ^ 2 := by rw [gE]; field_simp
    calc _ = (wE n x * gE n x * rE n x) ^ 3 := by rw [← a]; ring
      _ = 1 := by rw [wgr hx h1, one_pow]
  have a1 := pow_lt_pow_left₀ c p0.le (by norm_num : 3 ≠ 0)
  have a2 := pow_le_pow_left₀ k0.le b0 2
  have a3 := pow_le_pow_left₀ (by norm_num) hn 2
  have a4 := mul_lt_mul a1 a2 (by positivity) (by positivity)
  have a5 := mul_lt_mul_of_pos_right a4 (by positivity : (0 : ℝ) < n ^ 2)
  have a6 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ (p : ℝ) ^ 3 * k ^ 2)
  have a7 : (16 * wE n x) ^ 3 * (N * s3 * gE n x) ^ 2 * n ^ 2 = 4096 * (N * s3) ^ 2 := by linear_combination 4096 * (N * s3) ^ 2 * e
  rw [a7, s3] at a5
  linarith only [a5, a6, h]

theorem along_of {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) {n : ℕ} {σ N k p K lo hi : ℤ} {m : ℕ} {D : ℤ} {E : List ℤ} {M : List (List ℤ)}
    (hr : rcOK m D E N k p σ K M = true) {m' : ℕ} {D' : ℤ} {E' : List ℤ} (hb : bdOK m' D' E' lo hi M = true) (lo0 : 0 < lo) (hσ : σ ^ 2 = 1)
    (hN : 0 < N) (hp : 0 < p) (c : ℝ) {I : ℝ → Prop} {e : ℝ} (he : e < n) (hI : ∀ x, I x → 0 < x) (hC : ∀ x, I x → x ≤ e → InC N k p n x) :
    Along σ n e (K / 2 ^ 50) (fun x => sN f₀ f₁ n x / c) (fun x => dN f₀ f₁ n x / c) (wC N k p M n) (wC N k p (eM k 0 M) n)
      (wC N k p (eM k 0 (eM k 0 M)) n) I where
  l0 := hI
  en := he
  sq := by exact_mod_cast hσ
  hy := fun x a _ => ((sN_has hs (hI x a) n).div_const c).congr_deriv (by ring)
  hd := fun x a b => ((dN_has hs (hI x a) n).div_const c).congr_deriv (by rw [rE_sq (hI x a) (b.trans_lt he)]; ring)
  h1 := fun x a b => wC_has M (hI x a) (b.trans_lt he)
  h2 := fun x a b => wC_has _ (hI x a) (b.trans_lt he)
  hW := fun x a b => by
    have l : (0 : ℝ) < lo := by exact_mod_cast lo0
    exact (by positivity : (0 : ℝ) < lo / 2 ^ 50).trans_le (bdOK_spec hb hp (hI x a) (b.trans_lt he) (hC x a b)).1
  hR := fun x a b => resE_ok hr hN hp (hI x a) (b.trans_lt he) (hC x a b)

theorem gE_cont {n l e : ℝ} (hl : 0 < l) (he : e < n) : ContinuousOn (gE n) (Set.Icc l e) := fun _ hx =>
  (gE_has (hl.trans_le hx.1) (hx.2.trans_lt he)).continuousAt.continuousWithinAt

/-- The border at `g = γ`. -/
theorem border {n l e γ : ℝ} (hl : 0 < l) (hle : l ≤ e) (he : e < n) (h1 : gE n l ≤ γ) (h2 : γ ≤ gE n e) : ∃ x, l ≤ x ∧ x ≤ e ∧ gE n x = γ := by
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc hle (gE_cont hl he) ⟨h1, h2⟩
  exact ⟨x, hx.1, hx.2, h⟩

theorem x_le {n x e : ℝ} (hx : 0 < x) (hn : x < n) (he : 0 < e) (hen : e < n) (h : gE n x ≤ gE n e) : x ≤ e := by
  have r := rE_pos hx hn; have r' := rE_pos he hen
  have n0 : 0 < n := hx.trans hn
  rw [gE, gE, div_le_div_iff_of_pos_left (by positivity) (by positivity) (by positivity)] at h
  have a := pow_le_pow_left₀ r'.le (le_of_pow_le_pow_left₀ (by norm_num) r.le h) 2
  rw [rE_sq hx hn, rE_sq he hen] at a
  exact le_of_pow_le_pow_left₀ (two_ne_zero) he.le (by linarith only [a])

/-! ## The state of the dominant solution -/

def St (E ζ n : ℝ) (y d W W₁ : ℝ → ℝ) (x : ℝ) : Prop :=
  |y x / (aE 1 n x * W x) - 1| ≤ E ∧ |zE 1 n y d W W₁ x| ≤ ζ * (aE 1 n x ^ 2 * rE n x)

theorem St.join {E ζ n x : ℝ} {y d W W₁ W' W₁' : ℝ → ℝ} (h : St E ζ n y d W W₁ x) (hx : 0 < x) (hn : x < n) {m M' M₁ κ₀ κ₁ G E' ζ' : ℝ} (m0 : 0 < m)
    (w0 : m ≤ W x) (w1 : W x ≤ M') (w' : m ≤ W' x) (w₁ : |W₁ x| ≤ M₁) (k0 : |W' x - W x| ≤ κ₀) (k1 : |W₁' x - W₁ x| ≤ κ₁) (hG : gE n x ≤ G)
    (e1 : E + (1 + E) * (κ₀ / m) ≤ E') (e2 : (1 + κ₀ / m) * ζ + (1 + E) * G * (M' * κ₁ + M₁ * κ₀) ≤ ζ') : St E' ζ' n y d W' W₁' x := by
  obtain ⟨h1, h2⟩ := h
  have a0 := aE_pos 1 hx hn; have r0 := rE_pos hx hn; have g0 := gE_pos hx hn; have k0' := kE_pos hx hn
  have E0 := (abs_nonneg _).trans h1
  have c0 := (abs_nonneg _).trans k0
  have c1 := (abs_nonneg _).trans k1
  have W0 := m0.trans_le w0
  have W0' := m0.trans_le w'
  have M0 := W0.trans_le w1
  have M10 := (abs_nonneg _).trans w₁
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h2) (by positivity)
  have y1 : |y x / (aE 1 n x * W x)| ≤ 1 + E := by
    have := abs_add_le (y x / (aE 1 n x * W x) - 1) 1
    rw [sub_add_cancel, abs_one] at this
    linarith only [this, h1]
  have q : ∀ w, m ≤ w → |(W' x - W x) / w| ≤ κ₀ / m := fun w hw => by
    rw [abs_div, abs_of_pos (m0.trans_le hw)]; exact div_le_div₀ c0 k0 m0 hw
  constructor
  · have e : y x / (aE 1 n x * W' x) - 1 = (y x / (aE 1 n x * W x) - 1) - y x / (aE 1 n x * W x) * ((W' x - W x) / W' x) := by field_simp; ring
    rw [e]
    refine (abs_sub _ _).trans (le_trans ?_ e1)
    rw [abs_mul]
    exact add_le_add h1 (mul_le_mul y1 (q _ w') (abs_nonneg _) (by positivity))
  · have e : zE 1 n y d W' W₁' x = (1 + (W' x - W x) / W x) * zE 1 n y d W W₁ x +
        y x / (aE 1 n x * W x) * (aE 1 n x ^ 2 * kE n x) * (W₁ x * (W' x - W x) - W x * (W₁' x - W₁ x)) := by
      rw [zE, zE, fD, fD]; field_simp; ring
    have s1 : |1 + (W' x - W x) / W x| ≤ 1 + κ₀ / m := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [q _ w0])
    have s2 : |W₁ x * (W' x - W x) - W x * (W₁' x - W₁ x)| ≤ M' * κ₁ + M₁ * κ₀ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos W0]
      linarith only [mul_le_mul w₁ k0 (abs_nonneg _) M10, mul_le_mul w1 k1 (abs_nonneg _) M0.le]
    have s3 : aE 1 n x ^ 2 * kE n x ≤ aE 1 n x ^ 2 * (G * rE n x) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [(k_r hx hn).1]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left g0.le (by linarith only [wE_pos hx hn])).trans hG) r0.le
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul (y x / _), abs_of_pos (by positivity : 0 < aE 1 n x ^ 2 * kE n x)]
    have t1 := mul_le_mul s1 h2 (abs_nonneg _) (by positivity)
    have G0 := g0.le.trans hG
    have t2 := mul_le_mul (mul_le_mul y1 s3 (by positivity) (by positivity)) s2 (abs_nonneg _) (by positivity)
    have t3 := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ aE 1 n x ^ 2 * rE n x)
    linarith only [t1, t2, t3]

/-! ## The right end -/

theorem edge_val {f₀ f₁ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1) {c κ σ : ℝ}
    (hc : c ≠ 0) (hκ : K0 * √sE = c * κ) (W W₁ : ℝ → ℝ) (w0 : 0 < W (xT n q (-sE ^ 2))) :
    sN f₀ f₁ n (xT n q (-sE ^ 2)) / c / (aE σ n (xT n q (-sE ^ 2)) * W (xT n q (-sE ^ 2))) =
        κ * (fT f₀ f₁ n q (-sE ^ 2) / K0) * Real.exp (-(σ * etT q)) / W (xT n q (-sE ^ 2)) ∧
      zE σ n (fun x => sN f₀ f₁ n x / c) (fun x => dN f₀ f₁ n x / c) W W₁ (xT n q (-sE ^ 2)) =
        κ * Real.exp (-(σ * etT q)) / sE ^ 3 * (sE ^ 2 * W (xT n q (-sE ^ 2)) * (vT f₀ f₁ n q (-sE ^ 2) / K0) - fT f₀ f₁ n q (-sE ^ 2) / K0 *
          (((1 - wE n (xT n q (-sE ^ 2))) / 2 - σ * sE ^ 3) * W (xT n q (-sE ^ 2)) + (1 - wE n (xT n q (-sE ^ 2))) * W₁ (xT n q (-sE ^ 2)))) *
        (aE σ n (xT n q (-sE ^ 2)) ^ 2 * rE n (xT n q (-sE ^ 2))) := by
  obtain ⟨⟨x0, xn⟩, r, g, -, et⟩ := edgeE hn hq hq1 h3
  have k := (k_r x0 xn).1
  have s0 : 0 < sE := by rw [sE]; norm_num
  have ss := Real.sqrt_pos.2 s0
  have sq := Real.sqrt_pos.2 hq
  have s2 := Real.sq_sqrt s0.le
  have q2 := Real.sq_sqrt hq.le
  have k0 := K0_pos
  have ex : Real.exp (σ * etT q) * Real.exp (-(σ * etT q)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have a : aE σ n (xT n q (-sE ^ 2)) = √q / √sE * Real.exp (σ * etT q) := by
    rw [aE, r, et, one_div_div, Real.sqrt_div hq.le]
  have fe : sN f₀ f₁ n (xT n q (-sE ^ 2)) = K0 * √q * (fT f₀ f₁ n q (-sE ^ 2) / K0) := by rw [fT]; field_simp
  have de : dN f₀ f₁ n (xT n q (-sE ^ 2)) = K0 * √q / q * (vT f₀ f₁ n q (-sE ^ 2) / K0) := by rw [vT]; field_simp
  have κe : κ = K0 * √sE / c := by rw [hκ]; field_simp
  have ey := (Real.exp_pos (σ * etT q)).ne'
  have ei : Real.exp (-(σ * etT q)) = 1 / Real.exp (σ * etT q) := by rw [eq_div_iff ey, mul_comm]; exact ex
  constructor
  · rw [a, fe, κe, ei]; field_simp
  · rw [zE, fD, k, g, r, a, fe, de, κe, ei]
    generalize fT f₀ f₁ n q (-sE ^ 2) / K0 = Φ
    generalize vT f₀ f₁ n q (-sE ^ 2) / K0 = V
    generalize W (xT n q (-sE ^ 2)) = w
    generalize W₁ (xT n q (-sE ^ 2)) = w₁
    generalize wE n (xT n q (-sE ^ 2)) = ω
    generalize Real.exp (σ * etT q) = X at *
    have e1 : √sE ^ 4 = sE ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, s2]
    generalize √sE = u at *
    generalize √q = v at *
    rw [← s2, ← q2]
    field_simp

theorem edge_y {κ : ℝ} {Φ pΦ X ex w M' dΦ Ke ε : ℝ} (hΦ : |Φ - pΦ| ≤ dΦ) (hX : |X - ex| ≤ ε) (w0 : 0 ≤ w) (w1 : w ≤ M') (h1 : |κ * pΦ - X * w| ≤ Ke) :
    |κ * Φ - ex * w| ≤ |κ| * dΦ + Ke + ε * M' := by
  rw [show κ * Φ - ex * w = κ * (Φ - pΦ) + (κ * pΦ - X * w) + (X - ex) * w by ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg w0]
  linarith only [mul_le_mul_of_nonneg_left hΦ (abs_nonneg κ), h1, mul_le_mul hX w1 w0 ((abs_nonneg _).trans hX)]

theorem edge_z {σ : ℝ} {Φ V pΦ pV w w₁ M' M₁ ω dΦ dV Kz : ℝ} (hΦ : |Φ - pΦ| ≤ dΦ) (hV : |V - pV| ≤ dV)
    (w0 : 0 ≤ w) (w1 : w ≤ M') (hw : |w₁| ≤ M₁) (o0 : 0 ≤ ω) (o1 : ω ≤ 1) (hσ : |σ| = 1)
    (h2 : |sE ^ 2 * w * pV - pΦ * (((1 - ω) / 2 - σ * sE ^ 3) * w + (1 - ω) * w₁)| ≤ Kz) :
    |sE ^ 2 * w * V - Φ * (((1 - ω) / 2 - σ * sE ^ 3) * w + (1 - ω) * w₁)| ≤ Kz + sE ^ 2 * M' * dV + dΦ * ((1 / 2 + sE ^ 3) * M' + M₁) := by
  have s0 : 0 < sE := by rw [sE]; norm_num
  have M0 := w0.trans w1
  rw [show sE ^ 2 * w * V - Φ * (((1 - ω) / 2 - σ * sE ^ 3) * w + (1 - ω) * w₁) =
    (sE ^ 2 * w * pV - pΦ * (((1 - ω) / 2 - σ * sE ^ 3) * w + (1 - ω) * w₁)) + sE ^ 2 * w * (V - pV) +
      -((Φ - pΦ) * (((1 - ω) / 2 - σ * sE ^ 3) * w + (1 - ω) * w₁)) by ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg, abs_mul (sE ^ 2 * w), abs_mul (Φ - pΦ), abs_of_nonneg (by positivity : 0 ≤ sE ^ 2 * w)]
  have a : |((1 - ω) / 2 - σ * sE ^ 3) * w + (1 - ω) * w₁| ≤ (1 / 2 + sE ^ 3) * M' + M₁ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg (sub_nonneg.2 o1)]
    have b : |(1 - ω) / 2 - σ * sE ^ 3| ≤ 1 / 2 + sE ^ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity : 0 < sE ^ 3), abs_of_nonneg (by linarith only [o1])]
      linarith only [o0]
    have c := mul_le_mul b w1 w0 (by positivity)
    have d := mul_le_mul (by linarith only [o0] : 1 - ω ≤ 1) hw (abs_nonneg _) zero_le_one
    linarith only [c, d]
  linarith only [h2, mul_le_mul (mul_le_mul_of_nonneg_left w1 (sq_nonneg sE)) hV (abs_nonneg _) (by positivity),
    mul_le_mul hΦ a (abs_nonneg _) ((abs_nonneg _).trans hΦ)]

end Mathri.Special.BesselN
