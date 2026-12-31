/-
The normal quantile of path U in the program: `r = √(-log m)` for the smaller `m` of `P` and `Q`, `Z(r)`, and `η = Z(r)/√a` (`eta_near`).
-/
module

public import Mathri.Special.GammaIncInv.F32.Arg
public import Mathri.Special.GammaIncInv.UGen
public import Mathri.Special.GammaIncInv.ZData
import Mathri.Special.GammaIncInv.ZMain
import Mathri.Special.GammaInc.F32.BigE
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data Mathri.Special.GammaInc
open Mathri.Erf (dq)

/-! ## The quantile -/

/-- The `z` of `m = e^(-r²)`, `2^-149 ≤ m ≤ 1/2 + 2^-40`. -/
theorem quant_ex {m : ℝ} (h0 : 1 / 2 ^ 149 ≤ m) (h1 : m ≤ 1 / 2 + 1 / 2 ^ 40) :
    ∃ r z : ℝ, 13 / 16 ≤ r ∧ r ≤ 10163 / 1000 ∧ r ^ 2 = -Real.log m ∧ ndtr (-z) = m ∧ -(1 / 100) ≤ z ∧ z ≤ 1415 / 100 ∧
      0 < Mathri.Special.GammaInc.Cheb.rv ZData.zD r ∧
      |z - Mathri.Special.GammaInc.Cheb.rv ZData.zN r / Mathri.Special.GammaInc.Cheb.rv ZData.zD r| ≤ 1 / 2 ^ 32 * (1 + |z|) := by
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) h0
  have m1 : m < 1 := by linarith only [h1]
  obtain ⟨y, hy⟩ := exists_ndtr_eq m0 m1
  obtain ⟨z, hz⟩ : ∃ z, y = -z := ⟨-y, by ring⟩
  rw [hz] at hy
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have e1 : -Real.log m ≤ 10328 / 100 := by
    have := Real.log_le_log (by positivity) h0
    rw [one_div, Real.log_inv, Real.log_pow] at this; push_cast at this; linarith only [this, l2']
  have e0 : 69 / 100 ≤ -Real.log m := by
    have k := Real.log_le_log m0 h1
    have k2 : Real.log (1 / 2 + 1 / 2 ^ 40) = -Real.log 2 + Real.log (1 + 1 / 2 ^ 39) := by
      rw [show (1 : ℝ) / 2 + 1 / 2 ^ 40 = 2⁻¹ * (1 + 1 / 2 ^ 39) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_inv]
    have k3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 2 ^ 39 by norm_num)
    linarith only [k, k2, k3, l2]
  set r := √(-Real.log m) with hr
  have r2 : r ^ 2 = -Real.log m := Real.sq_sqrt (by linarith only [e0])
  have r0 : 13 / 16 ≤ r := Real.le_sqrt_of_sq_le (by linarith only [e0])
  have r1 : r ≤ 10163 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [e1]⟩
  have z0 : -(1 / 100) ≤ z := by
    by_contra hc
    have g := ndtr_grow (t := 0) (h := 1 / 100) (by norm_num) (by norm_num)
    have s := strictMono_ndtr (show 0 + 1 / 100 < -z by linarith only [not_le.1 hc])
    rw [ndtr_zero] at g; linarith only [g, s, hy, h1]
  have ex : ndtr (-z) = Real.exp (-r ^ 2) := by rw [hy, show -r ^ 2 = Real.log m by rw [r2, neg_neg], Real.exp_log m0]
  obtain ⟨d0, k⟩ := zprog_near r0 (by linarith only [r1]) (by linarith only [z0]) ex
  refine ⟨r, z, r0, r1, r2, hy, z0, ?_, d0, k⟩
  -- `N/D ≤ 14.14`
  have q : Mathri.Special.GammaInc.Cheb.rv ZData.zN r / Mathri.Special.GammaInc.Cheb.rv ZData.zD r ≤ 1414 / 100 := by
    rw [div_le_iff₀ d0]
    simp only [Mathri.Special.GammaInc.Cheb.rv, ZData.zN, ZData.zD]; push_cast
    have p0 : 0 < r := by linarith only [r0]
    have b2 := mul_le_mul_of_nonneg_left r1 (pow_pos p0 2).le
    have b3 := mul_le_mul_of_nonneg_left r1 (pow_pos p0 3).le
    have b4 := mul_le_mul_of_nonneg_left r1 (pow_pos p0 4).le
    have b5 := mul_le_mul_of_nonneg_left r1 (pow_pos p0 5).le
    linarith only [b2, b3, b4, b5, p0, pow_pos p0 2, pow_pos p0 3]
  by_contra hc
  have hc := not_le.1 hc
  have k2 := (abs_le.1 k).2
  rw [abs_of_pos (by linarith only [hc] : 0 < z)] at k2
  linarith only [k2, q, hc]

/-! ## The polynomials -/

private theorem stp {A B V : Binary64} {a b v ba bb : ℝ} {n m k : ℕ} (hA : Ab n A a ba) (hB : Ab m B b bb) (hV : Nr k V v) (h1 : Mid (bb * v))
    (h2 : Mid (ba + bb * v)) {j : ℕ} (hn : n ≤ j) (hm : m + k + 1 ≤ j) (hj : j ≤ 2 ^ 20) : Ab (j + 1) (A + B * V) (a + b * v) (ba + bb * v) := by
  have M := hB.mul hV h1 (by omega)
  have := Ab.addK (K := 1) (hA.mono hn le_rfl) (M.mono hm le_rfl) h2 ((abs_add_le _ _).trans (add_le_add hA.2.1 M.2.1)) (by push_cast; linarith only []) (by omega)
  rwa [one_mul] at this

private theorem cst {w : ℕ} (h : decodes w (dq w) = true) : Ab 0 (ExecFloat.Binary.ofNatBits w) (dq w : ℝ) |(dq w : ℝ)| := by
  obtain ⟨f, v⟩ := of_decodes h
  have := Ab.exact f (b := |(dq w : ℝ)|) (by rw [v]) 0
  rwa [v] at this

private theorem mids {x : ℝ} (h1 : 1 / 2 ^ 20 ≤ x) (h2 : x ≤ 2 ^ 60) : Mid x :=
  mid_of (n := 60) (by norm_num) (le_trans (by norm_num) h1) h2

/-- Seven coefficients at an `r` from 13/16 to 41/4. -/
private theorem est7 {c0 c1 c2 c3 c4 c5 c6 : Binary64} {R : Binary64} {r : ℝ} {k : ℕ} {a : Fin 7 → ℝ} (h : ∀ i, 1 / 2 ≤ |a i| ∧ |a i| ≤ 2 ^ 9)
    (h0 : Ab 0 c0 (a 0) |a 0|) (h1 : Ab 0 c1 (a 1) |a 1|) (h2 : Ab 0 c2 (a 2) |a 2|) (h3 : Ab 0 c3 (a 3) |a 3|) (h4 : Ab 0 c4 (a 4) |a 4|)
    (h5 : Ab 0 c5 (a 5) |a 5|) (h6 : Ab 0 c6 (a 6) |a 6|) (hR : Nr k R r) (r0 : 13 / 16 ≤ r) (r1 : r ≤ 41 / 4) (hk : k ≤ 100) :
    Ab (7 * k + 10) (((c0 + c1 * R) + (c2 + c3 * R) * (R * R)) + ((c4 + c5 * R) + c6 * (R * R)) * (R * R * (R * R)))
      (((a 0 + a 1 * r) + (a 2 + a 3 * r) * (r * r)) + ((a 4 + a 5 * r) + a 6 * (r * r)) * (r * r * (r * r)))
      (((|a 0| + |a 1| * r) + (|a 2| + |a 3| * r) * (r * r)) + ((|a 4| + |a 5| * r) + |a 6| * (r * r)) * (r * r * (r * r))) := by
  have p0 : 0 < r := by linarith only [r0]
  have q2 : 1 / 2 ≤ r * r ∧ r * r ≤ 2 ^ 7 := ⟨by have := mul_le_mul r0 r0 (by norm_num) p0.le; linarith only [this],
    by have := mul_le_mul r1 r1 p0.le (by norm_num); linarith only [this]⟩
  have p2 : 0 < r * r := by linarith only [q2.1]
  have q4 : 1 / 4 ≤ r * r * (r * r) ∧ r * r * (r * r) ≤ 2 ^ 14 := ⟨by have := mul_le_mul q2.1 q2.1 (by norm_num) p2.le; linarith only [this],
    by have := mul_le_mul q2.2 q2.2 p2.le (by norm_num); linarith only [this]⟩
  have H2 : Nr (2 * k + 1) (R * R) (r * r) := (hR.mul hR (mids (by linarith only [q2.1]) (by linarith only [q2.2])) (by omega)).mono (by omega) le_rfl
  have H4 : Nr (4 * k + 3) (R * R * (R * R)) (r * r * (r * r)) :=
    (H2.mul H2 (mids (by linarith only [q4.1]) (by linarith only [q4.2])) (by omega)).mono (by omega) le_rfl
  -- a sum of two terms
  have two : ∀ {x y t X Y : ℝ}, 1 / 2 ≤ x → x ≤ X → 1 / 2 ≤ y → y ≤ Y → 1 / 4 ≤ t → t ≤ 2 ^ 14 → X ≤ 2 ^ 40 → Y ≤ 2 ^ 40 →
      Mid (y * t) ∧ Mid (x + y * t) := fun {x y t X Y} x0 x1 y0 y1 t0 t1 hX hY => by
    have a1 := mul_le_mul y0 t0 (by norm_num) (by linarith only [y0])
    have a2 := mul_le_mul (y1.trans hY) t1 (by linarith only [t0]) (by positivity)
    exact ⟨mids (by linarith only [a1]) (by linarith only [a2]), mids (by linarith only [a1, x0]) (by linarith only [a2, x1, hX])⟩
  have pr : ∀ {x y : ℝ}, 1 / 2 ≤ x → x ≤ 2 ^ 9 → 1 / 2 ≤ y → y ≤ 2 ^ 9 → 1 / 2 ≤ x + y * r ∧ x + y * r ≤ 2 ^ 14 := fun {x y} x0 x1 y0 y1 => by
    have a1 := mul_le_mul y1 r1 p0.le (by positivity)
    have a2 : 0 ≤ y * r := mul_nonneg (by linarith only [y0]) p0.le
    constructor <;> linarith only [a1, a2, x0, x1]
  have half : ∀ i, 1 / 2 ≤ |a i| := fun i => (h i).1
  have L : ∀ (i j : Fin 7) {C D : Binary64}, Ab 0 C (a i) |a i| → Ab 0 D (a j) |a j| → Ab (k + 2) (C + D * R) (a i + a j * r) (|a i| + |a j| * r) :=
    fun i j {C D} hC hD => by
      obtain ⟨m1, m2⟩ := two (half i) (h i).2 (half j) (h j).2 (by linarith only [r0]) (r1.trans (by norm_num)) (by norm_num) (by norm_num)
      exact stp hC hD hR m1 m2 (j := k + 1) (by omega) (by omega) (by omega)
  have p01 := pr (h 0).1 (h 0).2 (h 1).1 (h 1).2
  have p23 := pr (h 2).1 (h 2).2 (h 3).1 (h 3).2
  have p45 := pr (h 4).1 (h 4).2 (h 5).1 (h 5).2
  have M1 := two p01.1 p01.2 p23.1 p23.2 (by linarith only [q2.1]) (q2.2.trans (by norm_num)) (by norm_num) (by norm_num)
  have M2 := two p45.1 p45.2 (half 6) (h 6).2 (by linarith only [q2.1]) (q2.2.trans (by norm_num)) (by norm_num) (by norm_num)
  have A1 := stp (L 0 1 h0 h1) (L 2 3 h2 h3) H2 M1.1 M1.2 (j := 3 * k + 4) (by omega) (by omega) (by omega)
  have A2 := stp (L 4 5 h4 h5) h6 H2 M2.1 M2.2 (j := 2 * k + 2) (by omega) (by omega) (by omega)
  have up : ∀ {x y : ℝ}, 0 ≤ y → x ≤ 2 ^ 14 → y ≤ 2 ^ 14 → x + y * (r * r) ≤ 2 ^ 30 := fun {x y} y0 x1 y1 => by
    have := mul_le_mul y1 q2.2 p2.le (by positivity); linarith only [this, x1]
  have lo : ∀ {x y : ℝ}, 0 ≤ y → 1 / 2 ≤ x → 1 / 2 ≤ x + y * (r * r) := fun {x y} y0 x1 => by linarith only [x1, mul_nonneg y0 p2.le]
  have M3 := two (lo (by linarith only [p23.1]) p01.1) (up (by linarith only [p23.1]) p01.2 p23.2) (lo (abs_nonneg (a 6)) p45.1)
    (up (abs_nonneg (a 6)) p45.2 ((h 6).2.trans (by norm_num))) q4.1 q4.2 (by norm_num) (by norm_num)
  exact stp A1 A2 H4 M3.1 M3.2 (j := 7 * k + 9) (by omega) (by omega) (by omega)

/-- Six coefficients at an `r` from 13/16 to 41/4. -/
private theorem est6 {c0 c1 c2 c3 c4 c5 : Binary64} {R : Binary64} {r : ℝ} {k : ℕ} {a : Fin 6 → ℝ} (h : ∀ i, 1 / 2 ≤ |a i| ∧ |a i| ≤ 2 ^ 9)
    (h0 : Ab 0 c0 (a 0) |a 0|) (h1 : Ab 0 c1 (a 1) |a 1|) (h2 : Ab 0 c2 (a 2) |a 2|) (h3 : Ab 0 c3 (a 3) |a 3|) (h4 : Ab 0 c4 (a 4) |a 4|)
    (h5 : Ab 0 c5 (a 5) |a 5|) (hR : Nr k R r) (r0 : 13 / 16 ≤ r) (r1 : r ≤ 41 / 4) (hk : k ≤ 100) :
    Ab (7 * k + 10) (((c0 + c1 * R) + (c2 + c3 * R) * (R * R)) + (c4 + c5 * R) * (R * R * (R * R)))
      (((a 0 + a 1 * r) + (a 2 + a 3 * r) * (r * r)) + (a 4 + a 5 * r) * (r * r * (r * r)))
      (((|a 0| + |a 1| * r) + (|a 2| + |a 3| * r) * (r * r)) + (|a 4| + |a 5| * r) * (r * r * (r * r))) := by
  have p0 : 0 < r := by linarith only [r0]
  have q2 : 1 / 2 ≤ r * r ∧ r * r ≤ 2 ^ 7 := ⟨by have := mul_le_mul r0 r0 (by norm_num) p0.le; linarith only [this],
    by have := mul_le_mul r1 r1 p0.le (by norm_num); linarith only [this]⟩
  have p2 : 0 < r * r := by linarith only [q2.1]
  have q4 : 1 / 4 ≤ r * r * (r * r) ∧ r * r * (r * r) ≤ 2 ^ 14 := ⟨by have := mul_le_mul q2.1 q2.1 (by norm_num) p2.le; linarith only [this],
    by have := mul_le_mul q2.2 q2.2 p2.le (by norm_num); linarith only [this]⟩
  have H2 : Nr (2 * k + 1) (R * R) (r * r) := (hR.mul hR (mids (by linarith only [q2.1]) (by linarith only [q2.2])) (by omega)).mono (by omega) le_rfl
  have H4 : Nr (4 * k + 3) (R * R * (R * R)) (r * r * (r * r)) :=
    (H2.mul H2 (mids (by linarith only [q4.1]) (by linarith only [q4.2])) (by omega)).mono (by omega) le_rfl
  -- a sum of two terms
  have two : ∀ {x y t X Y : ℝ}, 1 / 2 ≤ x → x ≤ X → 1 / 2 ≤ y → y ≤ Y → 1 / 4 ≤ t → t ≤ 2 ^ 14 → X ≤ 2 ^ 40 → Y ≤ 2 ^ 40 →
      Mid (y * t) ∧ Mid (x + y * t) := fun {x y t X Y} x0 x1 y0 y1 t0 t1 hX hY => by
    have a1 := mul_le_mul y0 t0 (by norm_num) (by linarith only [y0])
    have a2 := mul_le_mul (y1.trans hY) t1 (by linarith only [t0]) (by positivity)
    exact ⟨mids (by linarith only [a1]) (by linarith only [a2]), mids (by linarith only [a1, x0]) (by linarith only [a2, x1, hX])⟩
  have pr : ∀ {x y : ℝ}, 1 / 2 ≤ x → x ≤ 2 ^ 9 → 1 / 2 ≤ y → y ≤ 2 ^ 9 → 1 / 2 ≤ x + y * r ∧ x + y * r ≤ 2 ^ 14 := fun {x y} x0 x1 y0 y1 => by
    have a1 := mul_le_mul y1 r1 p0.le (by positivity)
    have a2 : 0 ≤ y * r := mul_nonneg (by linarith only [y0]) p0.le
    constructor <;> linarith only [a1, a2, x0, x1]
  have half : ∀ i, 1 / 2 ≤ |a i| := fun i => (h i).1
  have L : ∀ (i j : Fin 6) {C D : Binary64}, Ab 0 C (a i) |a i| → Ab 0 D (a j) |a j| → Ab (k + 2) (C + D * R) (a i + a j * r) (|a i| + |a j| * r) :=
    fun i j {C D} hC hD => by
      obtain ⟨m1, m2⟩ := two (half i) (h i).2 (half j) (h j).2 (by linarith only [r0]) (r1.trans (by norm_num)) (by norm_num) (by norm_num)
      exact stp hC hD hR m1 m2 (j := k + 1) (by omega) (by omega) (by omega)
  have p01 := pr (h 0).1 (h 0).2 (h 1).1 (h 1).2
  have p23 := pr (h 2).1 (h 2).2 (h 3).1 (h 3).2
  have p45 := pr (h 4).1 (h 4).2 (h 5).1 (h 5).2
  have M1 := two p01.1 p01.2 p23.1 p23.2 (by linarith only [q2.1]) (q2.2.trans (by norm_num)) (by norm_num) (by norm_num)
  have A1 := stp (L 0 1 h0 h1) (L 2 3 h2 h3) H2 M1.1 M1.2 (j := 3 * k + 4) (by omega) (by omega) (by omega)
  have up : ∀ {x y : ℝ}, 0 ≤ y → x ≤ 2 ^ 14 → y ≤ 2 ^ 14 → x + y * (r * r) ≤ 2 ^ 30 := fun {x y} y0 x1 y1 => by
    have := mul_le_mul y1 q2.2 p2.le (by positivity); linarith only [this, x1]
  have lo : ∀ {x y : ℝ}, 0 ≤ y → 1 / 2 ≤ x → 1 / 2 ≤ x + y * (r * r) := fun {x y} y0 x1 => by linarith only [x1, mul_nonneg y0 p2.le]
  have M3 := two (lo (by linarith only [p23.1]) p01.1) (up (by linarith only [p23.1]) p01.2 p23.2) p45.1 p45.2 q4.1 q4.2 (by norm_num) (by norm_num)
  exact stp A1 (L 4 5 h4 h5) H4 M3.1 M3.2 (j := 7 * k + 9) (by omega) (by omega) (by omega)

private theorem cg {n : ℕ} {X : Binary64} {x x' b b' : ℝ} (e : x' = x) (hb : b ≤ b') (h : Ab n X x b) : Ab n X x' b' := by
  rw [e]; exact h.mono le_rfl hb

/-- `Z(r)`'s two polynomials at the `R` computed for `r`. -/
private theorem nd_near {R : Binary64} {r : ℝ} (hR : Nr 6 R r) (r0 : 13 / 16 ≤ r) (r1 : r ≤ 41 / 4) :
    Ab 52 (estF (sqs R 3) (cs64 wZn)) (Mathri.Special.GammaInc.Cheb.rv ZData.zN r / 2 ^ 60) (48 * (Mathri.Special.GammaInc.Cheb.rv ZData.zD r / 2 ^ 60)) ∧
    Nr 52 (estF (sqs R 3) (cs64 wZd)) (Mathri.Special.GammaInc.Cheb.rv ZData.zD r / 2 ^ 60) := by
  have dn : wZn.map (fun w => decodes w (dq w)) = List.replicate 7 true := by decide +kernel
  have dd : wZd.map (fun w => decodes w (dq w)) = List.replicate 6 true := by decide +kernel
  have en : wZn.map (fun w => dq w * 2 ^ 60) = ZData.zN.map (fun c : ℤ => (c : ℚ)) := by decide +kernel
  have ed : wZd.map (fun w => dq w * 2 ^ 60) = ZData.zD.map (fun c : ℤ => (c : ℚ)) := by decide +kernel
  simp only [wZn, wZd, ZData.zN, ZData.zD, List.map_cons, List.map_nil, List.replicate, List.cons.injEq, and_true] at dn dd en ed
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := dn
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := dd
  obtain ⟨u0, u1, u2, u3, u4, u5, u6⟩ := en
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := ed
  have q : ∀ {w : ℕ} {c : ℚ}, dq w * 2 ^ 60 = c → (dq w : ℝ) = c / 2 ^ 60 := fun {w c} h => by
    rw [← h]; push_cast; field_simp
  have p0 : 0 < r := by linarith only [r0]
  have p1 : r ^ 6 ≤ 41 / 4 * r ^ 5 := by have := mul_le_mul_of_nonneg_left r1 (pow_pos p0 5).le; linarith only [this]
  have P := fun k => pow_pos p0 k
  constructor
  · have k := est7 (k := 6) (r := r) (R := R) (a := ![(dq 0xc00f29ce8931c5e6 : ℝ), dq 0xc0508dbb5bc4b116, dq 0xc05cd8921566ca81, dq 0x4058df606f02c6f3,
      dq 0x4061ccd238347035, dq 0x403fc29f6799d115, dq 0x3ff65db888dee0d1]) (by
        intro i; fin_cases i <;> simp [q u0, q u1, q u2, q u3, q u4, q u5, q u6] <;> norm_num [abs_of_pos, abs_of_neg])
      (cst n0) (cst n1) (cst n2) (cst n3) (cst n4) (cst n5) (cst n6) hR r0 r1 (by norm_num)
    simp only [Matrix.cons_val] at k
    rw [q u0, q u1, q u2, q u3, q u4, q u5, q u6] at k
    norm_num only [abs_of_pos, abs_of_neg] at k
    refine cg ?_ ?_ k
    · simp only [Mathri.Special.GammaInc.Cheb.rv, ZData.zN]; push_cast; ring
    · simp only [Mathri.Special.GammaInc.Cheb.rv, ZData.zD]; push_cast
      linarith only [p0, p1, P 2, P 3, P 4, P 5]
  · have k := est6 (k := 6) (r := r) (R := R) (a := ![(dq 0x3ff0000000000000 : ℝ), dq 0x403b88f327d11dc9, dq 0x405b8114c3c34a41, dq 0x4059d71e3373cfca,
      dq 0x4036778275171314, dq 0x3fefa0f24c0e66d4]) (by
        intro i; fin_cases i <;> simp [q v0, q v1, q v2, q v3, q v4, q v5] <;> norm_num [abs_of_pos, abs_of_neg])
      (cst d0) (cst d1) (cst d2) (cst d3) (cst d4) (cst d5) hR r0 r1 (by norm_num)
    simp only [Matrix.cons_val] at k
    rw [q v0, q v1, q v2, q v3, q v4, q v5] at k
    norm_num only [abs_of_pos, abs_of_neg] at k
    refine cg ?_ (le_of_eq ?_) k <;>
    · simp only [Mathri.Special.GammaInc.Cheb.rv, ZData.zD]; push_cast; ring

/-! ## The program -/

/-- **The quantile in the program**, times `1/√a`. -/
theorem eta_near {K : Ker} (hK : KerOK K) {A M : Binary64} {a m : ℝ} (fA : Fin64 A) (eA : val A = a) (a0 : 1 ≤ a) (a1 : a ≤ 2 ^ 128) (fM : Fin64 M)
    (hM : |val M - m| ≤ 1 / 2 ^ 52 * m) (h0 : 1 / 2 ^ 149 ≤ m) (h1 : m ≤ 1 / 2 + 1 / 2 ^ 40) :
    ∃ z : ℝ, ndtr (-z) = m ∧ -(1 / 100) ≤ z ∧ z ≤ 1415 / 100 ∧ Fin64 (etaF K A M) ∧ ZN z (val (etaF K A M) * √a) := by
  obtain ⟨em, hK⟩ := hK
  obtain ⟨r, z, r0, r1, r2, ez, z0, z1, D0, Z⟩ := quant_ex h0 h1
  refine ⟨z, ez, z0, z1, ?_⟩
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) h0
  have p0 : 0 < r := by linarith only [r0]
  obtain ⟨c1, c2⟩ := abs_le.1 hM
  have M0 : 0 < val M := by linarith only [c1, m0]
  have L0 : 66 / 100 ≤ r ^ 2 := by have := mul_le_mul r0 r0 (by norm_num) p0.le; linarith only [this]
  have L1 : r ^ 2 ≤ 2 ^ 7 := by have := mul_le_mul r1 r1 p0.le (by norm_num); linarith only [this]
  -- the logarithm
  obtain ⟨fL, eL⟩ := Mathri.Special.GammaInc.F32.lg_ab hK fM M0
  have lm : |Real.log (val M) - Real.log m| ≤ 1 / 2 ^ 51 := by
    set u := val M / m with hu
    have u1 : 1 - 1 / 2 ^ 52 ≤ u := by rw [hu, le_div_iff₀ m0]; linarith only [c1]
    have u2 : u ≤ 1 + 1 / 2 ^ 52 := by rw [hu, div_le_iff₀ m0]; linarith only [c2]
    have u0 : 0 < u := by linarith only [u1]
    have k1 := Real.log_le_sub_one_of_pos u0
    have k2 := Real.one_sub_inv_le_log_of_pos u0
    have k3 : u⁻¹ ≤ 1 + 1 / 2 ^ 51 := by rw [inv_le_comm₀ u0 (by positivity)]; refine le_trans ?_ u1; norm_num
    rw [← Real.log_div M0.ne' m0.ne', ← hu, abs_le]; constructor <;> linarith only [k1, k2, k3, u2]
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have NL : Nr 5 (Neg.neg (K.lg.run M)) (r ^ 2) := by
    refine ⟨neg_fin fL, (abs_of_pos (by linarith only [L0])).le, ?_⟩
    rw [val_neg fL, r2]
    have e : -val (K.lg.run M) - -Real.log m = -(val (K.lg.run M) - Real.log (val M)) - (Real.log (val M) - Real.log m) := by ring
    have k1 := abs_sub (-(val (K.lg.run M) - Real.log (val M))) (Real.log (val M) - Real.log m)
    rw [abs_neg] at k1
    have k2 : |Real.log (val M)| ≤ r ^ 2 + 1 / 2 ^ 51 := by
      have := abs_sub_abs_le_abs_sub (Real.log (val M)) (Real.log m)
      have e2 : |Real.log m| = r ^ 2 := by rw [r2, ← abs_neg, abs_of_pos (by rw [← r2]; linarith only [L0])]
      linarith only [this, lm, e2]
    rw [e, ← r2]; push_cast; linarith only [k1, k2, eL, lm, L0, sm]
  have NR : Nr 6 (ExecFloat.Binary.sqrt (Neg.neg (K.lg.run M))) r := by
    have := Mathri.Special.GammaInc.Nr.sqrt NL (.inr (mids (by linarith only [L0]) (by linarith only [L1]))) (by norm_num)
    rwa [Real.sqrt_sq p0.le] at this
  have a0' : 0 < a := by linarith only [a0]
  have NA : Nr 1 (ExecFloat.Binary.sqrt A) √a := by
    have := Mathri.Special.GammaInc.Nr.sqrt (n := 0) (by have := Nr.exact fA (by rw [eA]; exact a0'.le) 0; rwa [eA] at this)
      (.inr (mid_ge a0 (a1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))) (by norm_num)
    simpa using this
  have s0 : 1 ≤ √a := Real.one_le_sqrt.2 a0
  have s1 : √a ≤ 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, a1.trans (by norm_num)⟩
  obtain ⟨hN, hD⟩ := nd_near NR r0 (by linarith only [r1])
  set n := Mathri.Special.GammaInc.Cheb.rv ZData.zN r
  set d := Mathri.Special.GammaInc.Cheb.rv ZData.zD r with hd
  have d1 : 1 ≤ d / 2 ^ 60 ∧ d / 2 ^ 60 ≤ 2 ^ 60 := by
    have P := fun k => pow_pos p0 k
    have u := mul_le_mul_of_nonneg_left r1 p0.le
    have u2 := mul_le_mul_of_nonneg_left r1 (P 2).le
    have u3 := mul_le_mul_of_nonneg_left r1 (P 3).le
    have u4 := mul_le_mul_of_nonneg_left r1 (P 4).le
    rw [hd]; simp only [Mathri.Special.GammaInc.Cheb.rv, ZData.zD]; push_cast
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith only [p0, P 2, P 3, P 4, P 5]
    · rw [div_le_iff₀ (by positivity)]; linarith only [r1, u, u2, u3, u4]
  have d0 : 0 < d / 2 ^ 60 := by linarith only [d1.1]
  have DS : 1 ≤ d / 2 ^ 60 * √a := by have := mul_le_mul d1.1 s0 (by norm_num) d0.le; linarith only [this]
  have DS1 : d / 2 ^ 60 * √a ≤ 2 ^ 124 := by have := mul_le_mul d1.2 s1 (by linarith only [s0]) (by positivity); norm_num at this ⊢; linarith only [this]
  have hY := hD.mul NA (mid_ge DS (DS1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) (by norm_num)
  have sp : 0 < √a := by linarith only [s0]
  have q1 : 48 * (d / 2 ^ 60) / (d / 2 ^ 60 * √a) = 48 / √a := by field_simp
  have hE := hN.div hY (by linarith only [DS]) (by
    rw [q1]
    refine mid_of (n := 100) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ sp]; norm_num at s1 ⊢; linarith only [s1]
    · rw [div_le_iff₀ sp]; norm_num; linarith only [s0]) (by norm_num)
  rw [q1] at hE
  obtain ⟨fE, -, eE⟩ := hE
  refine ⟨fE, ?_⟩
  change |val (etaF K A M) * √a - z| ≤ _
  have q2 : n / 2 ^ 60 / (d / 2 ^ 60 * √a) * √a = n / d := by field_simp
  have k := mul_le_mul_of_nonneg_right eE sp.le
  rw [← abs_of_pos sp, ← abs_mul, abs_of_pos sp, sub_mul, q2, mul_assoc, div_mul_cancel₀ _ sp.ne'] at k
  have t := abs_sub_le (val (etaF K A M) * √a) (n / d) z
  rw [abs_sub_comm (n / d) z] at t
  have k' : |val (etaF K A M) * √a - n / d| ≤ 1 / 2 ^ 39 := by
    refine le_trans k ?_
    push_cast; norm_num
  have := abs_nonneg z
  linarith only [t, k', Z, this]

end Mathri.Special.GammaIncInv.F32
