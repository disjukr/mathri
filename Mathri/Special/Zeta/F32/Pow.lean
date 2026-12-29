/-
The powers of the binary32 Hurwitz zeta function against real ones: `2^(-T)` with its cut at 300
(`pow_err`), `(q+n)^-σ` (`term_err`) and `q^-s` (`head_err`, and `head_big` where it overflows
binary32).
-/
module

public import Mathri.Special.Zeta.F32.Fn
import Mathri.Special.Zeta.F32.Ker
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.F32.Bits
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Special.Zeta.F32

open Mathri.F64 Mathri.Pow Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Powers of two -/

theorem two_rel {d e : ℝ} (h : |d| ≤ e) (he : e ≤ 1 / 100) : |(2 : ℝ) ^ d - 1| ≤ 71 / 100 * e := by
  have L0 := Mathri.Real.log2_pos
  have L1 := Mathri.Real.log2_lt
  have e0 := (abs_nonneg d).trans h
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h1 : |Real.log 2 * d| ≤ 7 / 10 * e := by
    rw [abs_mul, abs_of_pos L0]
    exact mul_le_mul (by linarith only [L1]) h (abs_nonneg _) (by norm_num)
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := Real.log 2 * d) (h1.trans (by linarith only [he]))
  have h3 : (Real.log 2 * d) ^ 2 ≤ 1 / 100 * e := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have k := mul_le_mul_of_nonneg_left he e0
    nlinarith only [this, k]
  have h4 := abs_le.1 (h2.trans h3)
  have h5 := abs_le.1 h1
  rw [abs_le]; constructor <;> linarith only [h4.1, h4.2, h5.1, h5.2]

private theorem w_vals : (Fin64 (c64 wHi) ∧ val (c64 wHi) = 300) ∧ (Fin64 (c64 wLo) ∧ val (c64 wLo) = -250) ∧
    (Fin64 (c64 wNHalf) ∧ val (c64 wNHalf) = -1 / 2) ∧ (Fin64 (c64 w256) ∧ val (c64 w256) = 256) := by
  have h1 := of_decodes (w := wHi) (q := 300) (by decide +kernel)
  have h2 := of_decodes (w := wLo) (q := -250) (by decide +kernel)
  have h3 := of_decodes (w := wNHalf) (q := -1 / 2) (by decide +kernel)
  have h4 := of_decodes (w := w256) (q := 256) (by decide +kernel)
  push_cast at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem w256_val : Fin64 (c64 w256) ∧ val (c64 w256) = 256 := w_vals.2.2.2

private theorem two_pow_le {a : ℝ} {n : ℤ} (h : a ≤ n) : (2 : ℝ) ^ a ≤ 2 ^ n := by
  rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
private theorem le_two_pow {a : ℝ} {n : ℤ} (h : (n : ℝ) ≤ a) : (2 : ℝ) ^ n ≤ 2 ^ a := by
  rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- `2^(-T)` for `-250 ≤ T ≤ 300`, once `T` is cut. -/
private theorem pn_core (b : Bool) {m : Binary64} (fm : Fin64 m) (h1 : -250 ≤ val m) (h2 : val m ≤ 300) :
    Fin64 (exF b (m * c64 wNHalf) * exF b (m * c64 wNHalf)) ∧
      |val (exF b (m * c64 wNHalf) * exF b (m * c64 wNHalf)) - 2 ^ (-val m)| ≤ 25 / 10 / 2 ^ 35 * 2 ^ (-val m) := by
  obtain ⟨-, -, ⟨fh, vh⟩, -⟩ := w_vals
  obtain ⟨ft, vt⟩ := mul_ok fm fh (by
    rw [vh, abs_le]; constructor <;> linarith only [h1, h2, (by norm_num : (1000 : ℝ) ≤ 2 ^ 64)])
  rw [vh] at vt
  have e := rn_err (val m * (-1 / 2))
  rw [← vt] at e
  generalize m * c64 wNHalf = t at *
  have a1 : |val m * (-1 / 2)| ≤ 150 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
  have e' : |val t - -val m / 2| ≤ 1 / 2 ^ 45 := by
    rw [show -val m / 2 = val m * (-1 / 2) by ring]; linarith only [e, a1]
  obtain ⟨d1, d2⟩ := abs_le.1 e'
  obtain ⟨fE, eE⟩ := ex_spec b ft (by linarith only [d1, h2]) (by linarith only [d2, h1])
  generalize exF b t = E at *
  have hs : (2 : ℝ) ^ (-val m) = 2 ^ (-val m / 2) * 2 ^ (-val m / 2) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hP : (2 : ℝ) ^ val t = 2 ^ (-val m / 2) * 2 ^ (val t - -val m / 2) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have r := two_rel e' (by norm_num)
  have P0 : (0 : ℝ) < 2 ^ (-val m / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have P1 : (2 : ℝ) ^ (-val m / 2) ≤ 2 ^ (125 : ℤ) := two_pow_le (by push_cast; linarith only [h1])
  have P2 : (2 : ℝ) ^ (-150 : ℤ) ≤ 2 ^ (-val m / 2) := le_two_pow (by push_cast; linarith only [h2])
  rw [hs]
  rw [hP] at eE
  generalize (2 : ℝ) ^ (-val m / 2) = P at *
  generalize (2 : ℝ) ^ (val t - -val m / 2) = R at *
  obtain ⟨r1, r2⟩ := abs_le.1 r
  -- `E = P(1 + ε)`, `|ε| ≤ 1.01/2^35`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, val E = P * (1 + ε) := ⟨val E / P - 1, by field_simp; ring⟩
  have hεb : |ε| ≤ 101 / 100 / 2 ^ 35 := by
    have h3 : |P * (1 + ε - R)| ≤ 1 / 2 ^ 35 * (P * R) := by rw [hε] at eE; rwa [show P * (1 + ε - R) = P * (1 + ε) - P * R by ring]
    rw [abs_mul, abs_of_pos P0] at h3
    have h4 : |1 + ε - R| ≤ 1 / 2 ^ 35 * R := le_of_mul_le_mul_left (by linarith only [h3]) P0
    obtain ⟨h5, h6⟩ := abs_le.1 h4
    rw [abs_le]; constructor <;> linarith only [h5, h6, r1, r2]
  obtain ⟨q1, q2⟩ := abs_le.1 hεb
  have hz : val E * val E = P * P * (1 + (2 * ε + ε * ε)) := by rw [hε]; ring
  have sq : |ε * ε| ≤ 1 / 100 / 2 ^ 35 := by
    rw [abs_mul]
    have := mul_le_mul hεb hεb (abs_nonneg _) (by positivity)
    exact this.trans (by norm_num)
  obtain ⟨q3, q4⟩ := abs_le.1 sq
  have PP0 : 0 < P * P := mul_pos P0 P0
  have dl : |val E * val E - P * P| ≤ 21 / 10 / 2 ^ 35 * (P * P) := by
    rw [hz, show P * P * (1 + (2 * ε + ε * ε)) - P * P = (P * P) * (2 * ε + ε * ε) by ring, abs_mul, abs_of_pos PP0, mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [q1, q2, q3, q4]) PP0.le
  have PPhi : P * P ≤ 2 ^ (250 : ℤ) := by
    have := mul_le_mul P1 P1 P0.le (by positivity)
    refine this.trans (le_of_eq ?_)
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have PPlo : (2 : ℝ) ^ (-300 : ℤ) ≤ P * P := by
    have := mul_le_mul P2 P2 (by positivity) P0.le
    refine le_trans (le_of_eq ?_) this
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have ab : |val E * val E| ≤ 2 * (P * P) := by
    obtain ⟨k1, k2⟩ := abs_le.1 dl
    rw [abs_le]; constructor <;> linarith only [k1, k2, PP0]
  have f : Fin64 (E * E) := mul_fin fE fE (ab.trans ((mul_le_mul_of_nonneg_left PPhi (by norm_num)).trans (by
    rw [show (2 : ℝ) * 2 ^ (250 : ℤ) = 2 ^ (251 : ℤ) by rw [← zpow_one_add₀ (by norm_num)]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨f, ?_⟩
  have re := round_err (val E * val E)
  rw [← mul_val f, u_eq] at re
  have hη : η ≤ 1 / 2 ^ 60 * (P * P) := by
    have k1 : η ≤ 1 / 2 ^ 60 * 2 ^ (-300 : ℤ) := by
      rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact k1.trans (mul_le_mul_of_nonneg_left PPlo (by positivity))
  refine ((abs_sub_le _ (val E * val E) _).trans (add_le_add re dl)).trans ?_
  linarith only [ab, hη, PP0]

/-- The cut value of `T`. -/
private theorem cut_hi {T : Binary64} (fT : Fin64 T) :
    Fin64 (if T < c64 wHi then T else c64 wHi) ∧ val (if T < c64 wHi then T else c64 wHi) = min (val T) 300 := by
  obtain ⟨⟨f, v⟩, -⟩ := w_vals
  by_cases h : T < c64 wHi
  · rw [ite_eq_left h]
    rw [lt_iff fT f, v] at h
    exact ⟨fT, (min_eq_left h.le).symm⟩
  · rw [ite_eq_right h]
    rw [lt_iff fT f, v] at h
    exact ⟨f, by rw [v, min_eq_right (not_lt.1 h)]⟩

/-- **`2^(-T)` for `T` near `τ`.** -/
theorem pow_err (b : Bool) {T : Binary64} (fT : Fin64 T) (h1 : -250 ≤ val T) {τ e : ℝ} (hτ : |val T - τ| ≤ e)
    (he : e ≤ 1 / 1000) :
    Fin64 (pnF b T) ∧ |val (pnF b T) - 2 ^ (-τ)| ≤ (3 / 2 ^ 35 + 3 / 4 * e) * 2 ^ (-τ) + 1 / 2 ^ 298 := by
  obtain ⟨fm, vm⟩ := cut_hi fT
  unfold pnF
  dsimp only
  generalize (if T < c64 wHi then T else c64 wHi) = m at *
  obtain ⟨f, h⟩ := pn_core b fm (by rw [vm]; exact le_min h1 (by norm_num)) (by rw [vm]; exact min_le_right _ _)
  refine ⟨f, ?_⟩
  rw [vm] at h
  generalize val (exF b (m * c64 wNHalf) * exF b (m * c64 wNHalf)) = y at *
  have Q0 : (0 : ℝ) < 2 ^ (-τ) := Real.rpow_pos_of_pos (by norm_num) _
  have e0 := (abs_nonneg _).trans hτ
  obtain ⟨t1, t2⟩ := abs_le.1 hτ
  rcases le_or_gt (val T) 300 with h3 | h3
  · rw [min_eq_left h3] at h
    have hR : (2 : ℝ) ^ (-val T) = 2 ^ (-τ) * 2 ^ (-(val T - τ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have r := two_rel (d := -(val T - τ)) (by rwa [abs_neg]) (he.trans (by norm_num))
    rw [hR] at h
    generalize (2 : ℝ) ^ (-(val T - τ)) = R at *
    generalize (2 : ℝ) ^ (-τ) = Q at *
    obtain ⟨r1, r2⟩ := abs_le.1 r
    have hd : |Q * R - Q| ≤ 71 / 100 * e * Q := by
      rw [show Q * R - Q = Q * (R - 1) by ring, abs_mul, abs_of_pos Q0, mul_comm]
      exact mul_le_mul_of_nonneg_right r Q0.le
    have hQR : Q * R ≤ 101 / 100 * Q := by
      have := mul_le_mul_of_nonneg_left (show R ≤ 101 / 100 by linarith only [r2, he]) Q0.le
      linarith only [this]
    refine (abs_sub_le y (Q * R) Q).trans ((add_le_add h hd).trans ?_)
    have k : 0 ≤ e * Q := mul_nonneg e0 Q0.le
    have n0 : (0 : ℝ) ≤ 1 / 2 ^ 298 := by positivity
    linarith only [hQR, k, n0, Q0]
  · rw [min_eq_right h3.le] at h
    have e3 : (2 : ℝ) ^ (-(300 : ℝ)) = 1 / 2 ^ 300 := by
      rw [show (-(300 : ℝ)) = ((-300 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, one_div]; norm_cast
    rw [e3] at h
    have hQ : (2 : ℝ) ^ (-τ) ≤ 1 / 2 ^ 299 := by
      refine (two_pow_le (n := -299) (by push_cast; linarith only [t2, h3, he])).trans (le_of_eq ?_)
      rw [zpow_neg, one_div]; norm_cast
    have k : 0 ≤ (3 / 2 ^ 35 + 3 / 4 * e) * 2 ^ (-τ) := by positivity
    have s1 : (1 : ℝ) / 2 ^ 299 = 2 * (1 / 2 ^ 300) := by norm_num
    have s2 : (1 : ℝ) / 2 ^ 298 = 4 * (1 / 2 ^ 300) := by norm_num
    have p0 : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
    rw [s1] at hQ
    rw [s2]
    generalize (1 : ℝ) / 2 ^ 300 = z at *
    obtain ⟨k1, k2⟩ := abs_le.1 h
    rw [abs_le]; constructor <;> linarith only [k1, k2, k, hQ, Q0, p0]

/-! ## The terms -/

private theorem two_neg {v τ : ℝ} (hv : 0 < v) (p : ℝ) (h : τ = p * Real.logb 2 v) : (2 : ℝ) ^ (-τ) = v ^ (-p) := by
  rw [h, show -(p * Real.logb 2 v) = Real.logb 2 v * -p by ring, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hv]

/-- The logarithm of a rounded `v ≥ 1`. -/
private theorem log_err (b : Bool) {X : Binary64} (fX : Fin64 X) {v : ℝ} (v1 : 1 ≤ v) (v2 : v ≤ 2 ^ 129)
    (hX : |val X - v| ≤ 11 / 10 / 2 ^ 53 * v) :
    Fin64 (dLog LW (tlF b) X) ∧ |val (dLog LW (tlF b) X) - Real.logb 2 v| ≤ 101 / 100 / 2 ^ 43 ∧
      0 ≤ Real.logb 2 v ∧ Real.logb 2 v ≤ 129 := by
  have v0 : 0 < v := by linarith only [v1]
  obtain ⟨h1, h2⟩ := abs_le.1 hX
  have X0 : 1 / 2 ≤ val X := by linarith only [h1, v1]
  obtain ⟨f, e⟩ := dLog_spec Log2.F32.Inst.inst.tab le_rfl (tl_ok b) fX X0
    (by linarith only [h2, v2, (by norm_num : (0 : ℝ) < 2 ^ 129)])
  have hd : |val X / v - 1| ≤ 11 / 10 / 2 ^ 53 := by
    rw [show val X / v - 1 = (val X - v) / v by field_simp, abs_div, abs_of_pos v0, div_le_iff₀ v0]; exact hX
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have k := logb_lip (a := val X / v) (b := 1) (by linarith only [d1]) (by norm_num)
  rw [Real.logb_one, sub_zero, Real.logb_div (by linarith only [X0]) v0.ne'] at k
  refine ⟨f, ?_, Real.logb_nonneg (by norm_num) v1, ?_⟩
  · refine (abs_sub_le _ (Real.logb 2 (val X)) _).trans ?_
    linarith only [e, k, hd]
  · rw [Real.logb_le_iff_le_rpow (by norm_num) v0]
    refine v2.trans (le_of_eq ?_)
    norm_cast

/-- **`v^-p`** for `v ≥ 1` rounded and `0 < p ≤ 256`. -/
theorem term_err (b : Bool) {X p : Binary64} (fX : Fin64 X) (fp : Fin64 p) (p0 : 0 < val p) (p1 : val p ≤ 256) {v : ℝ}
    (v1 : 1 ≤ v) (v2 : v ≤ 2 ^ 129) (hX : |val X - v| ≤ 11 / 10 / 2 ^ 53 * v) :
    Fin64 (pnF b (p * dLog LW (tlF b) X)) ∧
      |val (pnF b (p * dLog LW (tlF b) X)) - v ^ (-val p)| ≤ 4 / 2 ^ 35 * v ^ (-val p) + 1 / 2 ^ 298 := by
  obtain ⟨fL, eL, l0, l1⟩ := log_err b fX v1 v2 hX
  generalize dLog LW (tlF b) X = L at *
  obtain ⟨e1, e2⟩ := abs_le.1 eL
  have ap : |val p| ≤ 256 := by rw [abs_of_pos p0]; exact p1
  have aL : |val L| ≤ 130 := by rw [abs_le]; constructor <;> linarith only [e1, e2, l0, l1]
  have aT : |val p * val L| ≤ 256 * 130 := pm ap aL
  obtain ⟨fT, vT⟩ := mul_ok fp fL (aT.trans (by norm_num))
  have eT := rn_err (val p * val L)
  rw [← vT] at eT
  have d : |val p * val L - val p * Real.logb 2 v| ≤ 256 * (101 / 100 / 2 ^ 43) := by
    rw [← mul_sub]; exact pm ap eL
  have hτ : |val (p * L) - val p * Real.logb 2 v| ≤ 115 / 100 / 2 ^ 35 :=
    (abs_sub_le _ (val p * val L) _).trans (by linarith only [eT, aT, d])
  have τ0 : 0 ≤ val p * Real.logb 2 v := mul_nonneg p0.le l0
  obtain ⟨f, h⟩ := pow_err b fT (by have := (abs_le.1 hτ).1; linarith only [this, τ0]) hτ (by norm_num)
  refine ⟨f, ?_⟩
  rw [two_neg (by linarith only [v1]) _ rfl] at h
  have : 0 ≤ v ^ (-val p) := Real.rpow_nonneg (by linarith only [v1]) _
  linarith only [h, this]

/-- The cut below. -/
private theorem cut_lo {T : Binary64} (fT : Fin64 T) :
    Fin64 (if T < c64 wLo then c64 wLo else T) ∧ val (if T < c64 wLo then c64 wLo else T) = max (val T) (-250) := by
  obtain ⟨-, ⟨f, v⟩, -⟩ := w_vals
  by_cases h : T < c64 wLo
  · rw [ite_eq_left h]
    rw [lt_iff fT f, v] at h
    exact ⟨f, by rw [v, max_eq_right h.le]⟩
  · rw [ite_eq_right h]
    rw [lt_iff fT f, v] at h
    exact ⟨fT, (max_eq_left (not_lt.1 h)).symm⟩

/-- `T = s·log2 q`. -/
private theorem head_T (b : Bool) {s : Binary64} {q : Binary32} (fs : Fin64 s) (s0 : 1 ≤ val s) (s1 : val s ≤ 2 ^ 128)
    (fq : F32.Fin32 q) (q0 : 0 < F32.val q) :
    Fin64 (s * lgF b q) ∧ |val (s * lgF b q) - val s * Real.logb 2 (F32.val q)| ≤
      101 / 100 / 2 ^ 35 * |val s * Real.logb 2 (F32.val q)| + 1 / 2 ^ 199 := by
  obtain ⟨fL, eL⟩ := lg_spec b fq q0
  have hℓ : |Real.logb 2 (F32.val q)| ≤ 150 := by
    have h1 := F32.abs_val_lt q fq
    have h2 := F32.min_le_abs_val fq q0.ne'
    rw [abs_of_pos q0] at h1 h2
    rw [abs_le]; constructor
    · rw [Real.le_logb_iff_rpow_le (by norm_num) q0]
      refine le_trans ?_ h2
      rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    · rw [Real.logb_le_iff_le_rpow (by norm_num) q0]
      refine h1.le.trans ?_
      rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  generalize lgF b q = L at *
  generalize Real.logb 2 (F32.val q) = ℓ at *
  have hη : 8 * η ≤ 1 / 2 ^ 900 := by norm_num [η]
  have aL : |val L| ≤ 151 := by
    have h := abs_le_of_sub eL
    have n0 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 := by norm_num
    linarith only [h, hℓ, hη, n0]
  have as : |val s| ≤ 2 ^ 128 := by rw [abs_of_nonneg (by linarith only [s0])]; exact s1
  have aT := pm as aL
  have fT : Fin64 (s * L) := mul_fin fs fL (aT.trans (by
    refine (show (2 : ℝ) ^ 128 * 151 ≤ 2 ^ (136 : ℤ) by norm_num).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨fT, ?_⟩
  have eT := rn_err (val s * val L)
  rw [← mul_val fT] at eT
  have d : |val s * val L - val s * ℓ| ≤ 1 / 2 ^ 35 * |val s * ℓ| + 1 / 2 ^ 700 := by
    rw [← mul_sub, abs_mul, abs_mul]
    have k1 := mul_le_mul_of_nonneg_left eL (abs_nonneg (val s))
    have k2 : |val s| * (8 * η) ≤ 1 / 2 ^ 700 := by
      refine (mul_le_mul as hη (by positivity) (by positivity)).trans ?_
      norm_num
    linarith only [k1, k2]
  have aT' := abs_le_of_sub d
  have n0 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 100 * (1 / 2 ^ 199) := by norm_num
  have n1 : (1 : ℝ) / 2 ^ 200 = 1 / 2 * (1 / 2 ^ 199) := by norm_num
  rw [n1] at eT
  refine (abs_sub_le _ (val s * val L) _).trans ?_
  linarith only [eT, d, aT', n0, abs_nonneg (val s * ℓ), (by positivity : (0 : ℝ) < 1 / 2 ^ 199)]

/-- **`q^-s`** up to `2^140`. -/
theorem head_err (b : Bool) {s : Binary64} {q : Binary32} (fs : Fin64 s) (s0 : 1 ≤ val s) (s1 : val s ≤ 2 ^ 128)
    (fq : F32.Fin32 q) (q0 : 0 < F32.val q) (h : F32.val q ^ (-val s) ≤ 2 ^ (140 : ℤ)) :
    Fin64 (headF b s q) ∧
      |val (headF b s q) - F32.val q ^ (-val s)| ≤ 112 / 2 ^ 35 * F32.val q ^ (-val s) + 1 / 2 ^ 160 := by
  obtain ⟨fT, eT⟩ := head_T b fs s0 s1 fq q0
  unfold headF
  dsimp only
  obtain ⟨fc, vc⟩ := cut_lo fT
  rw [← two_neg q0 _ rfl] at h ⊢
  generalize s * lgF b q = T at *
  generalize val s * Real.logb 2 (F32.val q) = τ at *
  have τ0 : -140 ≤ τ := by
    rw [← Real.rpow_intCast, Real.rpow_le_rpow_left_iff (by norm_num)] at h
    push_cast at h; linarith only [h]
  have hT : -250 ≤ val T := by
    have n0 : (1 : ℝ) / 2 ^ 199 ≤ 1 := by norm_num
    obtain ⟨e1, e2⟩ := abs_le.1 eT
    rcases abs_cases τ with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at e1 <;> linarith only [e1, τ0, n0]
  rw [max_eq_left hT] at vc
  generalize (if T < c64 wLo then c64 wLo else T) = c at *
  rw [← vc] at eT hT
  clear vc fT
  have n1 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 40 := by norm_num
  have n2 : (1 : ℝ) / 2 ^ 298 ≤ 1 / 100 * (1 / 2 ^ 160) := by norm_num
  have P0 : (0 : ℝ) < 1 / 2 ^ 160 := by positivity
  rcases le_or_gt τ 310 with h3 | h3
  · have aτ : |τ| ≤ 310 := by rw [abs_le]; constructor <;> linarith only [τ0, h3]
    obtain ⟨f, k⟩ := pow_err b fc hT eT (by linarith only [aτ, n1])
    refine ⟨f, k.trans ?_⟩
    rcases le_or_gt |τ| 142 with h4 | h4
    · have Q0 : (0 : ℝ) < 2 ^ (-τ) := Real.rpow_pos_of_pos (by norm_num) _
      have := mul_le_mul_of_nonneg_right (show 3 / 2 ^ 35 + 3 / 4 * (101 / 100 / 2 ^ 35 * |τ| + 1 / 2 ^ 199) ≤ 112 / 2 ^ 35 by
        linarith only [h4, n1]) Q0.le
      linarith only [this, n2, P0]
    · have h5 : 142 < τ := by
        rcases abs_cases τ with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at h4 <;> linarith only [h4, τ0]
      have hQ : (2 : ℝ) ^ (-τ) ≤ 1 / 2 ^ 140 := by
        refine (two_pow_le (n := -140) (by push_cast; linarith only [h5])).trans (le_of_eq ?_)
        norm_num
      have Q0 : (0 : ℝ) < 2 ^ (-τ) := Real.rpow_pos_of_pos (by norm_num) _
      have := mul_le_mul (show 3 / 2 ^ 35 + 3 / 4 * (101 / 100 / 2 ^ 35 * |τ| + 1 / 2 ^ 199) ≤ 250 / 2 ^ 35 by
        linarith only [aτ, n1]) hQ Q0.le (by positivity)
      have n3 : (250 : ℝ) / 2 ^ 35 * (1 / 2 ^ 140) ≤ 1 / 2 * (1 / 2 ^ 160) := by norm_num
      have n4 : 0 ≤ 112 / 2 ^ 35 * (2 : ℝ) ^ (-τ) := by positivity
      linarith only [this, n2, n3, n4, P0]
  · -- both far below
    have aτ : |τ| = τ := abs_of_pos (by linarith only [h3])
    rw [aτ] at eT
    have hc : 309 ≤ val c := by
      have := (abs_le.1 eT).1
      linarith only [this, h3, n1]
    obtain ⟨f, k⟩ := pow_err b fc hT (τ := val c) (e := 0) (by simp) (by norm_num)
    refine ⟨f, ?_⟩
    have q1 : (2 : ℝ) ^ (-val c) ≤ 1 / 2 ^ 300 := by
      refine (two_pow_le (n := -300) (by push_cast; linarith only [hc])).trans (le_of_eq ?_)
      rw [zpow_neg, one_div]; norm_cast
    have q2 : (2 : ℝ) ^ (-τ) ≤ 1 / 2 ^ 300 := by
      refine (two_pow_le (n := -300) (by push_cast; linarith only [h3])).trans (le_of_eq ?_)
      rw [zpow_neg, one_div]; norm_cast
    have q3 : (0 : ℝ) < 2 ^ (-val c) := Real.rpow_pos_of_pos (by norm_num) _
    have q4 : (0 : ℝ) < 2 ^ (-τ) := Real.rpow_pos_of_pos (by norm_num) _
    have n3 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 100 * (1 / 2 ^ 160) := by norm_num
    obtain ⟨k1, k2⟩ := abs_le.1 k
    rw [abs_le]; constructor <;> linarith only [k1, k2, q1, q2, q3, q4, n2, n3, P0]

/-- **`q^-s` from `2^130` on** exceeds `2^129`. -/
theorem head_big (b : Bool) {s : Binary64} {q : Binary32} (fs : Fin64 s) (s0 : 1 ≤ val s) (s1 : val s ≤ 2 ^ 128)
    (fq : F32.Fin32 q) (q0 : 0 < F32.val q) (h : 2 ^ (130 : ℤ) ≤ F32.val q ^ (-val s)) :
    Fin64 (headF b s q) ∧ 2 ^ 129 ≤ val (headF b s q) ∧ val (headF b s q) ≤ 2 ^ 251 := by
  obtain ⟨fT, eT⟩ := head_T b fs s0 s1 fq q0
  unfold headF
  dsimp only
  obtain ⟨fc, vc⟩ := cut_lo fT
  rw [← two_neg q0 _ rfl] at h
  generalize s * lgF b q = T at *
  generalize val s * Real.logb 2 (F32.val q) = τ at *
  have τ0 : τ ≤ -130 := by
    rw [← Real.rpow_intCast, Real.rpow_le_rpow_left_iff (by norm_num)] at h
    push_cast at h; linarith only [h]
  have n0 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 1000 := by norm_num
  have hT : val T ≤ -1295 / 10 := by
    rw [abs_of_neg (show τ < 0 by linarith only [τ0])] at eT
    linarith only [(abs_le.1 eT).2, τ0, n0]
  have c1 : -250 ≤ val (if T < c64 wLo then c64 wLo else T) := by rw [vc]; exact le_max_right _ _
  have c2 : val (if T < c64 wLo then c64 wLo else T) ≤ -1295 / 10 := by
    rw [vc]; exact max_le hT (by norm_num)
  generalize (if T < c64 wLo then c64 wLo else T) = c at *
  obtain ⟨f, k⟩ := pow_err b fc c1 (τ := val c) (e := 0) (by simp) (by norm_num)
  have n2 : (1 : ℝ) / 2 ^ 298 ≤ 1 := by norm_num
  have q1 : (2 : ℝ) ^ (-val c) ≤ 2 ^ (250 : ℤ) := two_pow_le (by push_cast; linarith only [c1])
  have q2 : (2 : ℝ) ^ (1295 / 10 : ℝ) ≤ 2 ^ (-val c) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [c2])
  have q3 : (14 / 10 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have q4 : (2 : ℝ) ^ (1295 / 10 : ℝ) = 2 ^ 129 * 2 ^ (1 / 2 : ℝ) := by
    rw [show (1295 / 10 : ℝ) = ((129 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have q5 := mul_le_mul_of_nonneg_left q3 (by positivity : (0 : ℝ) ≤ 2 ^ 129)
  rw [← q4] at q5
  have n3 : (2 : ℝ) ^ (250 : ℤ) = 1 / 2 * 2 ^ 251 := by norm_num
  rw [n3] at q1
  obtain ⟨k1, k2⟩ := abs_le.1 k
  have n4 : (1 : ℝ) ≤ 2 ^ 129 := by norm_num
  have n5 : (1 : ℝ) ≤ 1 / 100 * 2 ^ 251 := by norm_num
  exact ⟨f, by linarith only [k1, q2, q5, n2, n4], by linarith only [k2, q1, n2, n5]⟩

end Mathri.Special.Zeta.F32
