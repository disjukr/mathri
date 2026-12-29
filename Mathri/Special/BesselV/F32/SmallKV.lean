/-
`ksG·e^ksA` against `K_a(x)` for `x ≤ 2`, `a < 4` (`ksV_ok`).
-/
module

public import Mathri.Special.BesselV.F32.SmallArg
public import Mathri.Special.BesselV.F32.Prod
public import Mathri.Special.BesselV.SmallSpec
import Mathri.Special.BesselV.SmallLow
import Mathri.Special.BesselV.SmallRow
import Mathri.Special.BesselV.F32.SmallCell
import Mathri.Special.BesselV.F32.SmallMix
import Mathri.Special.BesselV.F32.ExSpec
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem kg : Fin64 (f64w 0x3fbeb43de8286e10) ∧ |val (f64w 0x3fbeb43de8286e10) - gK 2| ≤ 1 / 2 ^ 45 * gK 2 ∧ 1 / 9 ≤ gK 2 ∧ gK 2 ≤ 1 / 8 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fbeb43de8286e10) (q := 540151705143009 / 2 ^ 52) (by decide +kernel)
  refine ⟨f, ?_⟩
  have v' : val (f64w 0x3fbeb43de8286e10) = 540151705143009 / 2 ^ 52 := by rw [f64w, v]; norm_num
  rw [v']
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  obtain ⟨e1, e2⟩ := abs_le.1 Real.exp_one_near_20
  have g : gK 2 = √Real.pi / 2 * Real.exp (-2) := by
    rw [gK, Real.sqrt_div Real.pi_pos.le]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  have E : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  have E0 := Real.exp_pos 1
  set e := Real.exp 1
  have b1 : gK 2 * (1 - 1 / 2 ^ 45) ≤ 540151705143009 / 2 ^ 52 := by
    have h : √Real.pi ≤ (540151705143009 / 2 ^ 52) * (1 + 1 / 2 ^ 46) * 2 * (363916618873 / 133877442384 - 1 / 10 ^ 20) ^ 2 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, p2.le.trans (by norm_num)⟩
    have h2 : (363916618873 / 133877442384 - 1 / 10 ^ 20) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [e1]) 2
    have h3 := h.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    rw [g, E, div_mul_eq_mul_div, mul_comm √Real.pi, ← div_eq_inv_mul, div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := pow_pos E0 2
    linarith only [h3, this]
  have b2 : 540151705143009 / 2 ^ 52 ≤ gK 2 * (1 + 1 / 2 ^ 45) := by
    have h : (540151705143009 / 2 ^ 52) * (1 - 1 / 2 ^ 46) * 2 * (363916618873 / 133877442384 + 1 / 10 ^ 20) ^ 2 ≤ √Real.pi :=
      Real.le_sqrt_of_sq_le (le_trans (by norm_num) p1.le)
    have h2 : e ^ 2 ≤ (363916618873 / 133877442384 + 1 / 10 ^ 20) ^ 2 := pow_le_pow_left₀ E0.le (by linarith only [e2]) 2
    have h3 := (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ (540151705143009 / 2 ^ 52) * (1 - 1 / 2 ^ 46) * 2)).trans h
    rw [g, E, div_mul_eq_mul_div, mul_comm √Real.pi, ← div_eq_inv_mul, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := pow_pos E0 2
    linarith only [h3, this]
  exact ⟨abs_le.2 ⟨by linarith only [b1], by linarith only [b2]⟩, by linarith only [b2], by linarith only [b1]⟩

/-- The exponential of `D ≥ 0`, computed as `v`. -/
private theorem hi_ok (fma : Bool) {v : Binary64} (fv : Fin64 v) {D : ℝ} (D0 : 0 ≤ D) (hv : |val v - D| ≤ 1 / 2 ^ 43) :
    Fin64 (exV fma (hiF v)) ∧ Real.exp (-301) ≤ val (exV fma (hiF v)) ∧ val (exV fma (hiF v)) ≤ Real.exp 301 ∧
      (|val (exV fma (hiF v)) - Real.exp D| ≤ 1 / 2 ^ 42 * Real.exp D ∨ (299 ≤ D ∧ Real.exp 299 ≤ val (exV fma (hiF v))) ∨
        (D ≤ -300 ∧ val (exV fma (hiF v)) ≤ Real.exp (-299))) := by
  obtain ⟨f1, e1⟩ := hiF_ok fv
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have c0 : -1 ≤ val (hiF v) := by rw [e1]; exact le_min (by linarith only [h1, D0]) (by norm_num)
  have c1 : val (hiF v) ≤ 300 := by rw [e1]; exact min_le_right _ _
  obtain ⟨f2, e2⟩ := exV_ok fma f1 (abs_le.2 ⟨by linarith only [c0], by linarith only [c1]⟩)
  set c := val (hiF v)
  set w := val (exV fma (hiF v))
  obtain ⟨s1, s2⟩ := abs_le.1 e2
  have C0 := Real.exp_pos c
  have half : ∀ s, Real.exp (s - 1) ≤ 1 / 2 * Real.exp s := fun s => by
    rw [show s - 1 = -1 + s by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) (Real.exp_pos s).le
  refine ⟨f2, ?_, ?_, ?_⟩
  · have a := half (-300)
    rw [show (-300 : ℝ) - 1 = -301 by norm_num] at a
    have b := Real.exp_le_exp.2 (by linarith only [c0] : -300 ≤ c)
    linarith only [a, b, s1, C0]
  · have a := half 301
    have b := Real.exp_le_exp.2 (by linarith only [c1] : c ≤ 301 - 1)
    have p3 := Real.exp_pos 301
    generalize Real.exp (301 - 1) = p at a b
    linarith only [a, b, s2, C0, p3]
  · by_cases hc : val v ≤ 300
    · left
      have cv : c = val v := by rw [e1, min_eq_left hc]
      rw [← cv] at hv
      have h := Real.abs_exp_sub_one_sub_id_le (x := c - D) (hv.trans (by norm_num))
      have E0 := Real.exp_pos D
      have e : Real.exp c - Real.exp D = (Real.exp (c - D) - 1) * Real.exp D := by rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
      have k : |Real.exp (c - D) - 1| ≤ 5 / 4 / 2 ^ 43 := by
        have t := abs_sub_abs_le_abs_sub (Real.exp (c - D) - 1) (c - D)
        have q := mul_le_mul hv hv (abs_nonneg _) (by positivity)
        rw [abs_mul_abs_self, ← sq] at q
        linarith only [t, h, q, hv]
      have m := mul_le_mul_of_nonneg_right k E0.le
      rw [← abs_of_pos E0, ← abs_mul, ← e, abs_of_pos E0] at m
      have t := abs_sub_le w (Real.exp c) (Real.exp D)
      have := (abs_le.1 m).2
      linarith only [t, m, e2, this, E0]
    · right; left
      rw [not_le] at hc
      have cv : c = 300 := by rw [e1, min_eq_right hc.le]
      have a := half 300
      rw [show (300 : ℝ) - 1 = 299 by norm_num] at a
      rw [cv] at s1 C0
      exact ⟨by linarith only [h2, hc], by linarith only [a, s1, C0]⟩

variable {a x : Binary64}

/-- `Φ` for `μ ≥ 0`. -/
private theorem phi_log {μ t : ℝ} (hμ : 0 ≤ μ) (t0 : 0 < t) : phi μ t ≤ -Real.log t := by
  rcases hμ.eq_or_lt with h | h
  · rw [phi, ite_eq_left h.symm]
  · rw [phi, ite_eq_right h.ne', div_le_iff₀ (by linarith only [h]), Real.rpow_def_of_pos t0]
    linarith only [Real.add_one_le_exp (Real.log t * (2 * μ))]

/-- The function by its row. -/
private theorem real_row {v x : ℝ} (v0 : 0 ≤ v) (x0 : 1 / 2 ^ 149 ≤ x) (h2 : x ≤ 2) (L1 : -104 ≤ Real.log (x / 2)) {k : ℕ} (hk : k < 8)
    (k0 : 0 ≤ 2 * v - k) (k1 : 2 * v - k ≤ 1) (hμ : |v - ((k + 1) / 2 : ℕ)| ≤ 1 / 2) {Φ M W : ℝ} (hΦ : Φ = phi (v - ((k + 1) / 2 : ℕ)) (x / 2))
    (hM : M = (x ^ 2 / 4) ^ ((k + 1) / 2) * Φ) (hW : W = ev2 (2 * v - k) (x ^ 2 / 4) (sH k) / 3 ^ 42 +
      (x ^ 2 / 4) ^ ((k + 1) / 2) * (ev2 (2 * v - k) (x ^ 2 / 4) (sG k) / 3 ^ 42) * Φ) :
    |gK 2 * W * Real.exp (-(v * Real.log (x / 2))) - kV v x| ≤ 36 / 10 ^ 10 * kV v x ∧ 0 ≤ Φ ∧ Φ ≤ 2 ^ 300 ∧ 0 ≤ M ∧ M ≤ 104 ∧
      88 / 100 ≤ W ∧ (k = 0 → 88 / 100 * (1 + 2 * M) ≤ W) ∧ (k ≠ 0 → M ≤ 1 / 4) := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) x0
  have t0 : 0 < x / 2 := by linarith only [hx]
  have t1 : x / 2 ≤ 1 := by linarith only [h2]
  have Y0 : 0 < x ^ 2 / 4 := by positivity
  have ye : x ^ 2 / 4 = (x / 2) ^ 2 := by ring
  have Y1 : x ^ 2 / 4 ≤ 1 := by rw [ye]; exact pow_le_one₀ t0.le t1
  have Φ0 : 0 ≤ Φ := by rw [hΦ]; exact phi_nonneg _ t0 t1
  have q := phi_le (μ := v - ((k + 1) / 2 : ℕ)) (by linarith only [(abs_le.1 hμ).1]) t0 t1
  rw [← hΦ, ← ye] at q
  have K0 := kV_pos v hx
  have g0 := gK_pos (two_pos (α := ℝ))
  -- the approximation
  have A : |gK 2 * W * Real.exp (-(v * Real.log (x / 2))) - kV v x| ≤ 36 / 10 ^ 10 * kV v x := by
    have h := kSmall hk k0 k1 hx h2
    rw [show ((k : ℝ) + (2 * v - k)) / 2 = v by ring] at h
    have e : rK k (sH k) (sG k) (2 * v - k) x = gK 2 * W * Real.exp (-(v * Real.log (x / 2))) := by
      rw [rK, sK, rv, show ((k : ℝ) + (2 * v - k)) / 2 = v by ring, ← hΦ, Real.rpow_def_of_pos t0, hW,
        show Real.log (x / 2) * -v = -(v * Real.log (x / 2)) by ring]
      ring
    rw [e] at h; exact h
  -- the lower bound
  have kap0 := kap_ge 0
  rw [kap, le_div_iff₀ g0] at kap0
  have low : ∀ c : ℝ, 0 ≤ c → kV 0 2 * c ≤ (x / 2) ^ v * kV v x → 88 / 100 * c ≤ W := fun c c0 h => by
    have p := Real.rpow_pos_of_pos t0 v
    have a := mul_le_mul_of_nonneg_left (abs_le.1 A).1 p.le
    have e : (x / 2) ^ v * (gK 2 * W * Real.exp (-(v * Real.log (x / 2)))) = gK 2 * W := by
      rw [Real.rpow_def_of_pos t0, mul_left_comm, ← Real.exp_add, show Real.log (x / 2) * v + -(v * Real.log (x / 2)) = 0 by ring, Real.exp_zero, mul_one]
    rw [mul_sub, e] at a
    have b := mul_le_mul_of_nonneg_right kap0 c0
    refine le_of_mul_le_mul_left ?_ g0
    have := mul_nonneg g0.le c0
    linarith only [a, b, h, this]
  have Φ3 : Φ ≤ 2 ^ 300 := by
    have y0 : 1 / 2 ^ 300 ≤ x ^ 2 / 4 := by
      have := pow_le_pow_left₀ (by positivity) x0 2
      rw [div_pow, one_pow, ← pow_mul] at this
      rw [show (1 : ℝ) / 2 ^ 300 = 1 / 2 ^ (149 * 2) * (1 / 4) by rw [show 300 = 149 * 2 + 2 by rfl, pow_add]; norm_num]
      linarith only [this]
    have a := (mul_le_mul_of_nonneg_right y0 Φ0).trans q
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at a
    have : (0 : ℝ) < 2 ^ 300 := by positivity
    linarith only [a, this]
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have w1 := low 1 zero_le_one (by rw [mul_one]; exact kLow hx h2)
  have kz : k = 0 → M = phi v (x / 2) := fun h => by rw [hM, hΦ, h]; simp
  have kn : k ≠ 0 → M ≤ 1 / 4 := fun h => by
    rw [hM]
    have : (x ^ 2 / 4) ^ ((k + 1) / 2) ≤ x ^ 2 / 4 := pow_le_of_le_one Y0.le Y1 (by omega)
    exact (mul_le_mul_of_nonneg_right this Φ0).trans q
  refine ⟨A, Φ0, Φ3, M0, ?_, by linarith only [w1], fun h => ?_, kn⟩
  · by_cases h : k = 0
    · rw [kz h]; exact (phi_log v0 t0).trans (by linarith only [L1])
    · exact (kn h).trans (by norm_num)
  · rw [kz h]
    have := phi_nonneg v t0 t1
    exact low _ (by positivity) (kLowPhi hx h2)

/-- The error against `W`. -/
private theorem err_le {M W : ℝ} {k : ℕ} (M0 : 0 ≤ M) (h1 : 88 / 100 ≤ W) (h2 : k = 0 → 88 / 100 * (1 + 2 * M) ≤ W) (h3 : k ≠ 0 → M ≤ 1 / 4) :
    ((if k = 0 then 1013 else 2650) / 10 ^ 12 + 1 / 2 ^ 32) * (1 + M) + 1 / 2 ^ 28 * M + 1 / 2 ^ 33 ≤ 54 / 10 ^ 10 * W := by
  by_cases h : k = 0
  · rw [ite_eq_left h]; linarith only [h2 h, M0]
  · rw [ite_eq_right h]; linarith only [h1, h3 h]

theorem ksV_ok (fma : Bool) (h : Ar a x) (x2 : val x ≤ 2) (a4 : val a < 4) (hg : Gr (val a)) :
    let K := ksG fma a x * exV fma (ksA fma a x)
    Fin64 K ∧ 0 < val K ∧ val K ≤ 2 ^ 510 ∧ (|val K - kV (val a) (val x)| ≤ 91 / 10 ^ 10 * kV (val a) (val x) ∨
      (299 ≤ -(val a * Real.log (val x / 2)) ∧ 2 ^ 300 ≤ val K ∧ 2 ^ 300 ≤ kV (val a) (val x))) := by
  intro K
  have a0 := h.a0
  obtain ⟨k, hk, hw, k0, k1, ft, ht, et⟩ := row_ok h.fa a0 a4 hg
  obtain ⟨hn, fm, hb, m0, m1, hμ⟩ := mu_ok h.fa a0 hg hk hw k0 k1
  obtain ⟨fl, L0, L1, el⟩ := sl_ok fma h.fx h.x0 x2
  obtain ⟨fy, ey, Y0, Y1⟩ := sy_ok h.fx h.x0 x2
  have t0 : 0 < val x / 2 := by linarith only [h.xp]
  have Yp : 0 < val x ^ 2 / 4 := lt_of_lt_of_le (by positivity) Y0
  obtain ⟨fe, ee⟩ := emP_ok fma fm fl t0 m0 m1 (hμ.imp id fun h => h) L0 L1 el
  have ey' : |val (syF x) - val x ^ 2 / 4| ≤ 1 / 2 ^ 50 := by
    have := ey; rw [Rl, abs_of_pos Yp] at this
    exact this.trans (by linarith only [Y1, Yp])
  obtain ⟨fH, fG, eH, eG, bH, bG⟩ := hg_ok fma fy hk hw k0 k1 ft ht et Yp.le Y1 ey'
  obtain ⟨fp, ep⟩ := yn_ok fy ey Y0 Y1 (n := (k + 1) / 2) (by omega)
  rw [← hn] at fp ep
  obtain ⟨A, Φ0, Φ3, M0, M1, W0, W1, W2⟩ := real_row a0 h.x0 x2 L1 hk k0 k1 hb rfl rfl rfl
  have P0 := pow_pos Yp ((k + 1) / 2)
  have P1 := pow_le_one₀ (n := (k + 1) / 2) Yp.le Y1
  obtain ⟨fr, er⟩ := mix_ok fma fp fG fH fe P0.le P1 Φ0 Φ3 ep eG eH bG bH ee
  have er' := er.trans (err_le M0 W0 W1 W2)
  obtain ⟨g1, g2, g3, g4⟩ := kg
  set Φ := phi (val a - ((k + 1) / 2 : ℕ)) (val x / 2)
  set P := (val x ^ 2 / 4) ^ ((k + 1) / 2)
  set H := ev2 (2 * val a - k) (val x ^ 2 / 4) (sH k) / 3 ^ 42
  set G := ev2 (2 * val a - k) (val x ^ 2 / 4) (sG k) / 3 ^ 42
  have eb : (if k = 0 then (1013 : ℝ) else 2650) / 10 ^ 12 + 1 / 2 ^ 32 ≤ 1 := by split_ifs <;> norm_num
  have W3 : H + P * G * Φ ≤ 2 ^ 18 := by
    have h1 : |H| ≤ 258 := by
      have := abs_sub_abs_le_abs_sub H (val (cH fma a (syF x)))
      rw [abs_sub_comm] at this; linarith only [this, eH, bH, eb]
    have h2 : |G| ≤ 258 := by
      have := abs_sub_abs_le_abs_sub G (val (cG fma a (syF x)))
      rw [abs_sub_comm] at this; linarith only [this, eG, bG, eb]
    have h3 := mul_le_mul_of_nonneg_left ((le_abs_self G).trans h2) M0
    linarith only [(abs_le.1 h1).2, h3, M1]
  set W := H + P * G * Φ
  have Wp : 0 < W := by linarith only [W0]
  set r := maM .nearest fma (ynF (nW a) (syF x) * cG fma a (syF x)) (-emF fma (muF a) (slF fma x)) (cH fma a (syF x))
  -- the factor `gK 2`
  have g0 : 0 < gK 2 := by linarith only [g3]
  have m := mulE (δ := 0) (by rw [abs_of_pos Wp, add_zero]; exact er' : |val r - W| ≤ 54 / 10 ^ 10 * |W| + 0) (by rw [abs_of_pos g0, add_zero]; exact g2)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by rw [abs_of_pos Wp]; exact W3) (by rw [abs_of_pos g0]; exact g4.trans (by norm_num))
    (one_le_pow₀ (by norm_num))
  rw [mul_zero, add_zero, abs_of_pos Wp, abs_of_pos g0] at m
  have Wg := mul_pos Wp g0
  have Wg1 := mul_le_mul W3 g4 g0.le (by positivity)
  have Wg0 := mul_le_mul W0 g3 (by norm_num) Wp.le
  obtain ⟨m3, m4⟩ := abs_le.1 m
  have R0 : 0 ≤ val r * val (f64w 0x3fbeb43de8286e10) := by linarith only [m3, Wg]
  obtain ⟨f1, e1⟩ := mulA fr g1 (by
    rw [abs_of_nonneg R0]; exact le_trans (by linarith only [m4, Wg1]) (p2_le (by norm_num : 17 ≤ 900)))
  have i10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)
  have γg : |val (ksG fma a x) - gK 2 * W| ≤ (54 / 10 ^ 10 + 1 / 2 ^ 44) * (gK 2 * W) := by
    change |val (r * f64w 0x3fbeb43de8286e10) - _| ≤ _
    rw [abs_of_nonneg R0] at e1
    have t := abs_sub_le (val (r * f64w 0x3fbeb43de8286e10)) (val r * val (f64w 0x3fbeb43de8286e10)) (W * gK 2)
    rw [mul_comm (gK 2)]
    linarith only [t, m, m4, e1, i10, Wg0, Wg]
  -- the exponent
  have D0 : 0 ≤ -(val a * Real.log (val x / 2)) := by have := mul_nonneg a0 (neg_nonneg.2 L0); linarith only [this]
  have bl : |val (slF fma x)| ≤ 105 := by
    have := abs_sub_abs_le_abs_sub (val (slF fma x)) (Real.log (val x / 2))
    rw [abs_of_nonpos L0] at this; linarith only [this, el, L1]
  have al : |val a * val (slF fma x)| ≤ 420 := by
    rw [abs_mul, abs_of_nonneg a0]; linarith only [mul_le_mul a4.le bl (abs_nonneg _) (by norm_num)]
  obtain ⟨f2, e2⟩ := mulA h.fa fl (al.trans (le_trans (by norm_num) (p2_le (by norm_num : 9 ≤ 900))))
  have eD : |val (-(a * slF fma x)) - -(val a * Real.log (val x / 2))| ≤ 1 / 2 ^ 43 := by
    rw [val_neg f2, show ∀ p q : ℝ, -p - -q = -(p - q) from fun p q => by ring, abs_neg]
    have t := abs_sub_le (val (a * slF fma x)) (val a * val (slF fma x)) (val a * Real.log (val x / 2))
    rw [← mul_sub, abs_mul (val a) (_ - _), abs_of_nonneg a0] at t
    have := mul_le_mul a4.le el (abs_nonneg _) (by norm_num)
    linarith only [t, this, e2, al, i10]
  obtain ⟨f3, w0, w1, hw'⟩ := hi_ok fma (neg_fin f2) D0 eD
  obtain ⟨f, p0, p1, hr⟩ := prod_ok f1 f3 (G := gK 2 * W) (by rw [mul_comm]; exact (i2_le (by norm_num : 4 ≤ 70)).trans (le_trans (by norm_num) Wg0))
    (by rw [mul_comm]; exact Wg1.trans (by norm_num)) (by norm_num) (by norm_num) γg (by norm_num) (kV_pos _ h.xp) A (by norm_num) w0 w1 hw'
  refine ⟨f, p0, p1, hr.elim (fun h' => .inl (h'.trans (mul_le_mul_of_nonneg_right (by norm_num) (kV_pos _ h.xp).le))) fun h' => h'.elim .inr
    fun h' => absurd h'.1 (by linarith only [D0])⟩

end Mathri.Special.BesselV.F32
