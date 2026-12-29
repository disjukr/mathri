/-
`icV` and `kfG·e^kfA` against `I_v` and `K_v` for `v ≥ 0` (`icV_ok`, `kfV_ok`): the numbers and the places of the cells, the factors
`√(1/(2πR))` and `√(π/(2R))`, and the product with the exponential.
-/
module

public import Mathri.Special.BesselV.F32.FarCov
public import Mathri.Special.BesselV.F32.Prod
public import Mathri.Special.BesselV.FarISpec
public import Mathri.Special.BesselV.FarKSpec
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV FloatLib.Floats

set_option exponentiation.threshold 2000

variable {a x : Binary64}

private theorem dw {w : ℕ} {q : ℚ} (h : decodes w q = true) {r : ℝ} (hr : (q : ℝ) = r) : Fin64 (f64w w) ∧ val (f64w w) = r := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [f64w, v, hr]⟩

private theorem c12 : Fin64 (f64w 0x4027ffffffffffa0) ∧ val (f64w 0x4027ffffffffffa0) = 12 - 3 / 2 ^ 44 := dw (q := 12 - 3 / 2 ^ 44) (by decide +kernel) (by norm_num)
private theorem c8 : Fin64 (f64w 0x401fffffffffff80) ∧ val (f64w 0x401fffffffffff80) = 8 - 1 / 2 ^ 43 := dw (q := 8 - 1 / 2 ^ 43) (by decide +kernel) (by norm_num)
private theorem c06 : Fin64 (f64w 0xbfe3333333333333) ∧ val (f64w 0xbfe3333333333333) = -5404319552844595 / 2 ^ 53 := dw (q := -5404319552844595 / 2 ^ 53) (by decide +kernel) (by norm_num)
private theorem c26 : Fin64 (f64w 0x4004cccccccccc8d) ∧ val (f64w 0x4004cccccccccc8d) = 5854679515581581 / 2 ^ 51 := dw (q := 5854679515581581 / 2 ^ 51) (by decide +kernel) (by norm_num)
private theorem cip : Fin64 (f64w 0x3fc45f306dc9c883) ∧ val (f64w 0x3fc45f306dc9c883) = 5734161139222659 / 2 ^ 55 := dw (q := 5734161139222659 / 2 ^ 55) (by decide +kernel) (by norm_num)
private theorem chp : Fin64 (f64w 0x3ff921fb54442d18) ∧ val (f64w 0x3ff921fb54442d18) = 884279719003555 / 2 ^ 49 := dw (q := 884279719003555 / 2 ^ 49) (by decide +kernel) (by norm_num)

/-! ## The coordinates -/

/-- The number and the place from a computed `Y - 1/2`. -/
private theorem at_ok {y : Binary64} {K : ℕ} (hK : K ≤ 2 ^ 20) (fy : Fin64 y) (h0 : -1 / 2 ≤ val y) (h1 : val y < K - 1 / 2) {Y : ℝ}
    (e : |val y - (Y - 1 / 2)| ≤ 1 / 2 ^ 42) :
    ∃ i < K, ixW y = BitVec.ofNat 32 i ∧ Fin64 (frF y) ∧ |val (frF y)| ≤ 1 / 2 ∧ |val (frF y) - (Y - 1 / 2 - i)| ≤ 1 / 2 ^ 42 := by
  obtain ⟨i, hi, w, f, v, b⟩ := fr_ok hK fy h0 h1
  exact ⟨i, hi, w, f, b, by rw [v, show val y - i - (Y - 1 / 2 - i) = val y - (Y - 1 / 2) by ring]; exact e⟩

private theorem i199 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)

private theorem y_ok (fma : Bool) {s : Binary64} (fs : Fin64 s) {S : ℝ} (S0 : 0 < S) (hs : Rl (val s) S 15) {K : ℕ} (K0 : 1 ≤ K) (K1 : K ≤ 8)
    (h12 : 12 * S ≤ K) :
    ∃ i < K, ixW (yF fma s) = BitVec.ofNat 32 i ∧ Fin64 (frF (yF fma s)) ∧ |val (frF (yF fma s))| ≤ 1 / 2 ∧
      |val (frF (yF fma s)) - (12 * S - 1 / 2 - i)| ≤ 1 / 2 ^ 42 := by
  rw [Rl, abs_of_pos S0] at hs
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have K0' : (1 : ℝ) ≤ K := by exact_mod_cast K0
  have K1' : (K : ℝ) ≤ 8 := by exact_mod_cast K1
  obtain ⟨f, e0, e⟩ := half_ok fma fs c12.1 (by rw [c12.2]; exact mul_nonneg (by linarith only [s1, S0]) (by norm_num))
    (by rw [c12.2]; linarith only [s2, h12, K1', S0])
  rw [c12.2] at e
  obtain ⟨e1, e2⟩ := abs_le.1 e
  exact at_ok (K1.trans (by norm_num)) f e0 (by linarith only [e2, s2, h12, K0', K1', S0, i199])
    (abs_le.2 ⟨by linarith only [e1, s1, s2, h12, K1', S0, i199], by linarith only [e2, s1, s2, h12, K1', S0, i199]⟩)

private theorem b_ok (fma : Bool) {b : Binary64} (fb : Fin64 b) {B : ℝ} (B0 : 0 < B) (B1 : B ≤ 1) (hs : Rl (val b) B 15) :
    ∃ j < 8, ixW (bF fma b) = BitVec.ofNat 32 j ∧ Fin64 (frF (bF fma b)) ∧ |val (frF (bF fma b))| ≤ 1 / 2 ∧
      |val (frF (bF fma b)) - (8 * B - 1 / 2 - j)| ≤ 1 / 2 ^ 42 := by
  rw [Rl, abs_of_pos B0] at hs
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨f, e0, e⟩ := half_ok fma fb c8.1 (by rw [c8.2]; exact mul_nonneg (by linarith only [s1, B0]) (by norm_num))
    (by rw [c8.2]; linarith only [s2, B1, B0])
  rw [c8.2] at e
  obtain ⟨e1, e2⟩ := abs_le.1 e
  exact at_ok (by norm_num) f e0 (by push_cast; linarith only [e2, s2, B1, B0, i199])
    (abs_le.2 ⟨by linarith only [e1, s1, s2, B1, B0, i199], by linarith only [e2, s1, s2, B1, B0, i199]⟩)

private theorem z_ok (fma : Bool) {p : Binary64} (fp : Fin64 p) {P : ℝ} (P0 : 0 < P) (P1 : P ≤ 1) (hs : Rl (val p) P 20) :
    ∃ j < 2, ixW (zF fma p) = BitVec.ofNat 32 j ∧ Fin64 (frF (zF fma p)) ∧ |val (frF (zF fma p))| ≤ 1 / 2 ∧
      |val (frF (zF fma p)) - (13 / 5 * P + -3 / 5 * P ^ 2 - 1 / 2 - j)| ≤ 1 / 2 ^ 42 := by
  rw [Rl, abs_of_pos P0] at hs
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have p0 : 0 ≤ val p := by linarith only [s1, P0]
  have p1 : val p ≤ 1 + 20 / 2 ^ 53 := by linarith only [s2, P1]
  obtain ⟨fm, em⟩ := mas_ok fma fp c06.1 c26.1
    (by rw [c06.2, abs_mul, abs_of_nonneg p0]; exact le_trans (by norm_num; linarith only [p1]) (p2_le (m := 2) (by norm_num)))
    (by rw [c26.2]; exact le_trans (by norm_num) (p2_le (m := 2) (by norm_num)))
  rw [c06.2, c26.2] at em
  set m := maM .nearest fma p (f64w 0xbfe3333333333333) (f64w 0x4004cccccccccc8d)
  have a1 : |val p * (-5404319552844595 / 2 ^ 53)| ≤ 61 / 100 := by
    rw [abs_mul, abs_of_nonneg p0]; norm_num at p1 ⊢; linarith only [p1]
  have a2 : |val p * (-5404319552844595 / 2 ^ 53) + 5854679515581581 / 2 ^ 51| ≤ 27 / 10 :=
    abs_le.2 ⟨by linarith only [p0, p1], by linarith only [p0, p1]⟩
  have em' : |val m - (val p * (-5404319552844595 / 2 ^ 53) + 5854679515581581 / 2 ^ 51)| ≤ 4 / 2 ^ 53 := em.trans (by linarith only [a1, a2, i199])
  obtain ⟨m1, m2⟩ := abs_le.1 em'
  have m3 : 0 ≤ val m := by linarith only [m1, p1, p0]
  have m4 : val m ≤ 3 := by linarith only [m2, p1, p0]
  -- `V = p·m` against `f(p) = 13/5·p - 3/5·p²`
  have v1 := mul_le_mul_of_nonneg_left m1 p0
  have v2 := mul_le_mul_of_nonneg_left m2 p0
  have sq : val p ^ 2 ≤ (1 + 20 / 2 ^ 53) * val p := by rw [sq]; exact mul_le_mul_of_nonneg_right p1 p0
  have sq0 := sq_nonneg (val p)
  have V1 : |val p * val m - (13 / 5 * val p + -3 / 5 * val p ^ 2)| ≤ 262 / 2 ^ 53 :=
    abs_le.2 ⟨by linarith only [v1, sq, sq0, p0, p1], by linarith only [v2, sq, sq0, p0, p1]⟩
  have V2 : val p * val m ≤ 2 - 200 / 2 ^ 53 := by
    have := sq_nonneg (1 - val p)
    linarith only [v2, sq, sq0, p0, p1, this]
  have V3 : |(13 / 5 * val p + -3 / 5 * val p ^ 2) - (13 / 5 * P + -3 / 5 * P ^ 2)| ≤ 52 / 2 ^ 53 := by
    rw [show (13 / 5 * val p + -3 / 5 * val p ^ 2) - (13 / 5 * P + -3 / 5 * P ^ 2) = (val p - P) * (13 / 5 - 3 / 5 * (val p + P)) by ring, abs_mul]
    have h : |13 / 5 - 3 / 5 * (val p + P)| ≤ 13 / 5 := abs_le.2 ⟨by linarith only [p1, P1], by linarith only [p0, P0]⟩
    have := mul_le_mul hs h (abs_nonneg _) (by positivity)
    linarith only [this, P1]
  obtain ⟨f, e0, e⟩ := half_ok fma fp fm (mul_nonneg p0 m3) (by linarith only [V2])
  obtain ⟨e1, e2⟩ := abs_le.1 e
  obtain ⟨V4, V5⟩ := abs_le.1 V1
  obtain ⟨V6, V7⟩ := abs_le.1 V3
  exact at_ok (K := 2) (by norm_num) f e0 (by push_cast; linarith only [e2, V2, i199])
    (abs_le.2 ⟨by linarith only [e1, V2, V4, V6, i199], by linarith only [e2, V2, V5, V7, i199]⟩)

/-! ## The factors -/

private theorem gp {c r : Binary64} (fc : Fin64 c) (fr : Fin64 r) {T Q γ : ℝ} (T0 : 1 / 5 ≤ T) (T1 : T ≤ 3) (hc : |val c - T| ≤ γ * T) (γ0 : 0 ≤ γ)
    (γ1 : γ ≤ 1 / 2 ^ 21) (Q0 : 1 / 2 ^ 67 ≤ Q) (Q1 : Q ≤ 2) (hr : Rl (val r) Q 11) :
    Fin64 (c * r) ∧ |val (c * r) - T * Q| ≤ (γ + 1 / 2 ^ 49) * (T * Q) ∧ 1 / 2 ^ 70 ≤ T * Q ∧ T * Q ≤ 6 := by
  have Qp : 0 < Q := lt_of_lt_of_le (by positivity) Q0
  have Tp : 0 < T := by linarith only [T0]
  have r' := hr.pos Qp (by norm_num)
  rw [Rl, abs_of_pos Qp] at hr
  have γT := mul_le_mul_of_nonneg_right γ1 Tp.le
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have c3 : T / 2 ≤ val c := by linarith only [c1, γT, Tp]
  have c4 : val c ≤ 2 * T := by linarith only [c2, γT, Tp]
  have m0 := mul_le_mul T0 Q0 (by positivity) Tp.le
  have m1 := mul_le_mul T1 Q1 Qp.le (by norm_num)
  have n0 := mul_le_mul c3 (by linarith only [r'.1, Qp] : Q / 2 ≤ val r) (by linarith only [Qp]) (by linarith only [c3, Tp])
  have n1 := mul_le_mul c4 (by linarith only [r'.2, Qp] : val r ≤ 2 * Q) (by linarith only [r'.1, Qp]) (by linarith only [Tp])
  obtain ⟨f, e⟩ := rl_mul fc fr (Rl.refl _) (Rl.refl _) (by norm_num) (by norm_num) (by norm_num)
    (mid_of (m := 72) (n := 5) (by linarith only [m0, n0]) (by linarith only [m1, n1]) (by norm_num) (by norm_num))
  have rp : 0 < val r := by linarith only [r'.1, Qp]
  rw [Rl, abs_of_pos (mul_pos (by linarith only [c3, Tp]) rp)] at e
  refine ⟨f, ?_, by linarith only [m0], by linarith only [m1]⟩
  have t := abs_sub_le (val (c * r)) (val c * val r) (T * Q)
  have t2 := abs_add_le ((val c - T) * val r) (T * (val r - Q))
  rw [show (val c - T) * val r + T * (val r - Q) = val c * val r - T * Q by ring, abs_mul, abs_mul, abs_of_pos rp, abs_of_pos Tp] at t2
  have t3 := mul_le_mul hc (by linarith only [r'.2] : val r ≤ Q + 1 / 2 ^ 43 * Q) rp.le (mul_nonneg γ0 Tp.le)
  have t4 := mul_le_mul_of_nonneg_left hr Tp.le
  have t5 := mul_le_mul_of_nonneg_right γT Qp.le
  have := mul_pos Tp Qp
  linarith only [t, t2, t3, t4, t5, e, n1, this]

/-- `√(w·c)`. -/
private theorem sq_ok {w c : Binary64} (fw : Fin64 w) (fc : Fin64 c) {R C : ℝ} (hw : Rl (val w) (1 / R) 15) (hc : Rl (val c) C 1) (R0 : 1 / 2 ≤ R)
    (R1 : R ≤ 2 ^ 129) (C0 : 1 / 8 ≤ C) (C1 : C ≤ 2) : Fin64 (ExecFloat.Binary.sqrt (w * c)) ∧
      Rl (val (ExecFloat.Binary.sqrt (w * c))) (√(1 / R * C)) 11 ∧ 1 / 2 ^ 67 ≤ √(1 / R * C) ∧ √(1 / R * C) ≤ 2 := by
  have Rp : 0 < R := by linarith only [R0]
  have r0 : 1 / 2 ^ 129 ≤ 1 / R := one_div_le_one_div_of_le Rp R1
  have r1 : 1 / R ≤ 2 := by rw [div_le_iff₀ Rp]; linarith only [R0]
  have m0 := mul_le_mul r0 C0 (by norm_num) (by positivity)
  have m1 := mul_le_mul r1 C1 (by linarith only [C0]) (by norm_num)
  obtain ⟨f1, e1⟩ := rl_mul fw fc hw hc (by norm_num) (by norm_num) (by norm_num)
    (mid_of (m := 132) (n := 2) (le_trans (by norm_num) m0) (m1.trans (by norm_num)) (by norm_num) (by norm_num))
  have s0 : 1 / 2 ^ 67 ≤ √(1 / R * C) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) m0)
  have s1 : √(1 / R * C) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, m1.trans (by norm_num)⟩
  obtain ⟨f2, e2⟩ := rl_sqrt f1 e1 (by norm_num) (mul_pos (by positivity) (by linarith only [C0]))
    (mid_of (m := 67) (n := 1) s0 (s1.trans (by norm_num)) (by norm_num) (by norm_num))
  exact ⟨f2, e2.mono (by norm_num), s0, s1⟩

theorem gapE_nn {R b : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b) : 0 ≤ gapE R b := by unfold gapE; split_ifs <;> positivity

private theorem cip_rl : Rl (val (f64w 0x3fc45f306dc9c883)) (1 / (2 * Real.pi)) 1 := by
  have p := Real.pi_pos
  rw [cip.2, Rl, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)), abs_le]
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_nonneg]
    have : 0 ≤ 5734161139222659 / 2 ^ 55 * (2 * Real.pi) + 1 / 2 ^ 53 - 1 := by linarith only [a]
    refine (div_nonneg this (by positivity : 0 ≤ 2 * Real.pi)).trans (le_of_eq ?_)
    field_simp
  · rw [sub_le_iff_le_add, ← sub_nonneg]
    have : 0 ≤ 1 / 2 ^ 53 + 1 - 5734161139222659 / 2 ^ 55 * (2 * Real.pi) := by linarith only [b]
    refine (div_nonneg this (by positivity : 0 ≤ 2 * Real.pi)).trans (le_of_eq ?_)
    field_simp

private theorem chp_rl : Rl (val (f64w 0x3ff921fb54442d18)) (Real.pi / 2) 1 := by
  have p := Real.pi_pos
  rw [chp.2, Rl, abs_of_pos (by positivity : 0 < Real.pi / 2), abs_le]
  exact ⟨by linarith only [Real.pi_lt_d20], by linarith only [Real.pi_gt_d20]⟩

/-- A value from its factors. -/
private theorem two_side {G D V τ : ℝ} (G0 : 1 / 2 ^ 70 ≤ G) (G1 : G ≤ 6) (τ1 : τ ≤ 1 / 2 ^ 20) (V0 : 0 < V) (h : |G * Real.exp D - V| ≤ τ * V) :
    Real.exp D ≤ 2 ^ 71 * V ∧ V ≤ 7 * Real.exp D := by
  have E0 := Real.exp_pos D
  have m := mul_le_mul_of_nonneg_right τ1 V0.le
  have a := mul_le_mul_of_nonneg_right G0 E0.le
  have b := mul_le_mul_of_nonneg_right G1 E0.le
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨by linarith only [h2, m, a, V0], by linarith only [h1, m, b, V0, E0]⟩

/-! ## `I_v` -/

private theorem ixI : ∀ i < 8, ∀ j < 2, ((((BitVec.ofNat 32 i <<< 1) + BitVec.ofNat 32 j) <<< 6) &&& 0x3c0#32).toNat = 64 * (2 * i + j) := by decide
private theorem ixK : ∀ i < 4, ∀ j < 8, ((((BitVec.ofNat 32 i <<< 3) + BitVec.ofNat 32 j) <<< 5) &&& 0x3e0#32).toNat = 32 * (8 * i + j) := by decide

theorem icV_ok (fma : Bool) (h : Ar a x) :
    let I := icV fma a x (rV fma a x)
    let R := aR (val a) (val x)
    Fin64 I ∧ 0 < val I ∧ val I ≤ 2 ^ 510 ∧
      (|val I - iV (val a) (val x)| ≤ (gapE R (val a) * (1 + 1 / 2 ^ 17) + 2 * (aP (val a) (val x) + aS (val a) (val x)) / (7 * 10 ^ 8 - 3) +
          42 / 10 ^ 11) * iV (val a) (val x) ∨
        (299 ≤ aE (val a) (val x) ∧ 2 ^ 300 ≤ val I ∧ 2 ^ 300 ≤ iV (val a) (val x)) ∨
        (aE (val a) (val x) ≤ -300 ∧ val I ≤ 1 / 2 ^ 300 ∧ iV (val a) (val x) ≤ 1 / 2 ^ 300)) ∧
      Real.exp (aE (val a) (val x)) ≤ 2 ^ 71 * iV (val a) (val x) ∧ iV (val a) (val x) ≤ 7 * Real.exp (aE (val a) (val x)) := by
  intro I R
  obtain ⟨b1, b2⟩ := aR_bd h
  obtain ⟨⟨fw, ew⟩, fs, es⟩ := ws_ok fma h
  obtain ⟨fh, eh⟩ := hV_ok h
  have a0 := h.a0
  have xp := h.xp
  have R0 : 0 < R := by linarith only [b1]
  have S0 := aS_pos (val a) xp
  have S1 : aS (val a) (val x) ≤ 2 / 3 := by rw [aS, div_le_div_iff₀ (by linarith only [R0]) (by norm_num)]; linarith only [b1]
  have P0 := aP_pos a0 xp
  have P1 := (aP_lt (val a) xp).le
  have P2 : 1 / 2 ≤ aP (val a) (val x) * R := by linarith only [v_eq (val a) xp, a0]
  have SR : aS (val a) (val x) * R = 1 - aS (val a) (val x) := aS_mul (val a) xp
  obtain ⟨i, hi, wi, ft, ht, et⟩ := y_ok fma (K := 8) fs S0 es (by norm_num) (by norm_num) (by push_cast; linarith only [S1])
  obtain ⟨fp, ep⟩ := rl_mul fh fw eh ew (by norm_num) (by norm_num) (by norm_num) (by
    refine mid_of (m := 131) (n := 1) ?_ ?_ (by norm_num) (by norm_num) <;> rw [mul_one_div]
    · rw [div_le_div_iff₀ (by positivity) R0]; linarith only [b2, a0]
    · exact P1.trans (by norm_num))
  rw [mul_one_div] at ep
  obtain ⟨j, hj, wj, fu, hu, eu⟩ := z_ok fma fp P0 P1 (ep.mono (by norm_num))
  have hd : 3 / 2 * aS (val a) (val x) ≤ aP (val a) (val x) * (3 - 2 * (3 / 2 * aS (val a) (val x))) := by
    have := mul_le_mul_of_nonneg_left P2 S0.le
    rw [mul_left_comm, SR] at this
    linarith only [this]
  obtain ⟨fc, T0, T1, ec⟩ := iCell fma (a := 3 / 2 * aS (val a) (val x)) (by linarith only [S0]) (by linarith only [S1]) P0 P1 hd hi hj (ixI i hi j hj)
    ft ht fu hu (by rw [show 8 * (3 / 2 * aS (val a) (val x)) = 12 * aS (val a) (val x) by ring]; exact et) eu
  have pp := Real.pi_pos
  obtain ⟨fr, er, Q0, Q1⟩ := sq_ok fw cip.1 ew cip_rl b1 b2 (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [Real.pi_lt_four])
    (by rw [div_le_iff₀ (by positivity)]; linarith only [Real.pi_gt_three])
  obtain ⟨fg, eg, G0, G1⟩ := gp fc fr T0 T1 ec (by norm_num) (by norm_num) Q0 Q1 er
  obtain ⟨f1, w0, w1, hw⟩ := ex_ok fma false h
  simp only [Bool.false_eq_true, ite_false] at f1 w0 w1 hw
  have g0 := gapE_nn R0.le a0
  have V0 := iV_pos (by linarith only [a0] : -1 < val a) xp
  have hI := iFar a0 xp
  have eI : iT (val a) (val x) / 3 ^ 36 = ev2 (3 / 2 * aS (val a) (val x)) (aP (val a) (val x)) (iPc (iKx (3 / 2 * aS (val a) (val x)))) / 3 ^ 36 *
      √(1 / R * (1 / (2 * Real.pi))) * Real.exp (aE (val a) (val x)) := by
    have q : √(1 / R * (1 / (2 * Real.pi))) = 1 / √R * (1 / √(2 * Real.pi)) := by
      rw [Real.sqrt_mul (one_div_pos.2 R0).le, Real.sqrt_div zero_le_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [q, iT, iF, iJ, id]
    ring
  rw [eI] at hI
  have τ1 : 2 * (aP (val a) (val x) + aS (val a) (val x)) / (7 * 10 ^ 8 - 3) ≤ 1 / 2 ^ 20 := by
    rw [div_le_iff₀ (by norm_num)]; linarith only [P1, S1]
  have hf : icV fma a x (rV fma a x) = _ * _ := rfl
  obtain ⟨f, p0, p1, hr⟩ := prod_ok fg f1 G0 (G1.trans (by norm_num)) (by norm_num) (by norm_num) eg τ1 V0 hI (by positivity : 0 ≤ gapE R (val a) * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 40)
    w0 w1 (hw.imp id (.imp (fun h => ⟨by linarith only [h.1], h.2⟩) id))
  have key : cwF fma spI 3 4 Data.TI ((((BitVec.ofNat 32 i <<< 1) + BitVec.ofNat 32 j) <<< 6) &&& 0x3c0#32) (frF (yF fma (sV (rV fma a x))))
      (frF (zF fma (hV a * wV (rV fma a x)))) = cI fma (yF fma (sV (rV fma a x))) (zF fma (hV a * wV (rV fma a x))) := by rw [cI, wi, wj]
  rw [key] at f p0 p1 hr
  exact ⟨f, p0, p1, hr.imp (fun hr => hr.trans (mul_le_mul_of_nonneg_right (by linarith only [g0]) V0.le)) id, two_side G0 G1 τ1 V0 hI⟩

/-! ## `K_v` -/

/-- On the domain of `K_v`. -/
private theorem kdom {v x : ℝ} (hx : 0 < x) (h : 2 ≤ x ∨ 4 ≤ v) : 3 * aS v x ≤ 6 / 11 ∨ aH v x ^ 2 * (3 + 3 * aS v x) ≤ 3 - 3 * (3 * aS v x) := by
  have s0 := aS_pos v hx
  have sR := aS_mul v hx
  have R0 := aR_pos v hx
  rcases h with x2 | h
  · right
    have b1 : 2 * aS v x ≤ aC v x * (1 - aS v x) := by
      rw [← sR, mul_left_comm, ← x_eq v hx]; linarith only [mul_le_mul_of_nonneg_left x2 s0.le]
    have b2 : aC v x * (1 + aH v x ^ 2) = 1 - aH v x ^ 2 := by rw [aC_eq v hx]; field_simp
    have := mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ 1 + aH v x ^ 2)
    have e1 : aC v x * (1 - aS v x) * (1 + aH v x ^ 2) = (1 - aS v x) * (1 - aH v x ^ 2) := by rw [← b2]; ring
    rw [e1] at this
    linarith only [this]
  · left
    have := mul_lt_mul_of_pos_left (b_lt_aR v hx) s0
    have := mul_le_mul_of_nonneg_left h s0.le
    linarith

theorem kfV_ok (fma : Bool) (h : Ar a x) (hd : 2 ≤ val x ∨ 4 ≤ val a) :
    let K := kfG fma a x (rV fma a x) * exV fma (kfA fma a x (rV fma a x))
    let R := aR (val a) (val x)
    Fin64 K ∧ 0 < val K ∧ val K ≤ 2 ^ 510 ∧
      (|val K - kV (val a) (val x)| ≤ (gapE R (val a) * (1 + 1 / 2 ^ 17) + (aH (val a) (val x) + aS (val a) (val x)) / (2 * 10 ^ 8 - 1) +
          102 / 10 ^ 11) * kV (val a) (val x) ∨
        (299 ≤ -aE (val a) (val x) ∧ 2 ^ 300 ≤ val K ∧ 2 ^ 300 ≤ kV (val a) (val x)) ∨
        (-aE (val a) (val x) ≤ -300 ∧ val K ≤ 1 / 2 ^ 300 ∧ kV (val a) (val x) ≤ 1 / 2 ^ 300)) ∧
      Real.exp (-aE (val a) (val x)) ≤ 2 ^ 71 * kV (val a) (val x) ∧ kV (val a) (val x) ≤ 7 * Real.exp (-aE (val a) (val x)) := by
  intro K R
  obtain ⟨b1, b2⟩ := aR_bd h
  obtain ⟨⟨fw, ew⟩, fs, es⟩ := ws_ok fma h
  obtain ⟨fh, eh⟩ := hV_ok h
  obtain ⟨fR, eR⟩ := rV_ok fma h
  have a0 := h.a0
  have xp := h.xp
  have x1 := h.x1
  have R0 : 0 < R := by linarith only [b1]
  have S0 := aS_pos (val a) xp
  have S1 := aS_le xp hd
  have H0 := aH_pos a0 xp
  have H1 := (aH_lt (val a) xp).le
  obtain ⟨i, hi, wi, ft, ht, et⟩ := y_ok fma (K := 4) fs S0 es (by norm_num) (by norm_num) (by push_cast; linarith only [S1])
  obtain ⟨f0, e0⟩ := rl_add fR h.fx eR ((Rl.refl _).mono (by norm_num)) (by norm_num) R0.le xp.le
    (mid_of (m := 1) (n := 130) (by linarith only [b1, xp]) (by linarith only [b2, x1]) (by norm_num) (by norm_num))
  have Q0 : 0 < R + val x := add_pos R0 xp
  obtain ⟨fp, ep⟩ := rl_div fh f0 eh e0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) Q0.ne' (by
    refine mid_of (m := 132) (n := 1) ?_ (H1.trans (by norm_num)) (by norm_num) (by norm_num)
    rw [div_le_div_iff₀ (by positivity) Q0]; linarith only [b2, x1, a0])
  obtain ⟨j, hj, wj, fu, hu, eu⟩ := b_ok fma fp H0 H1 (ep.mono (by norm_num))
  obtain ⟨fc, T0, T1, ec⟩ := kCell fma (a := 3 * aS (val a) (val x)) (by linarith only [S0]) (by linarith only [S1]) H0.le H1 (kdom xp hd) hi hj
    (ixK i hi j hj) ft ht fu hu (by rw [show 4 * (3 * aS (val a) (val x)) = 12 * aS (val a) (val x) by ring]; exact et) eu
  have pp := Real.pi_pos
  obtain ⟨fr, er, Q0, Q1⟩ := sq_ok fw chp.1 ew chp_rl b1 b2 (by linarith only [Real.pi_gt_three]) (by linarith only [Real.pi_lt_four])
  obtain ⟨fg, eg, G0, G1⟩ := gp fc fr T0 T1 ec (by norm_num) (by norm_num) Q0 Q1 er
  obtain ⟨f1, w0, w1, hw⟩ := ex_ok fma true h
  simp only [ite_true] at f1 w0 w1 hw
  have g0 := gapE_nn R0.le a0
  have V0 := kV_pos (val a) xp
  have hI := kFar a0 xp hd
  have eI : kT kQ0 (val a) (val x) / 3 ^ 32 = ev2 (3 * aS (val a) (val x)) (aH (val a) (val x)) kQ0 / 3 ^ 32 *
      √(1 / R * (Real.pi / 2)) * Real.exp (-aE (val a) (val x)) := by
    have q : √(1 / R * (Real.pi / 2)) = 1 / √R * √(Real.pi / 2) := by
      rw [Real.sqrt_mul (one_div_pos.2 R0).le, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [q, kT, kF, kP]
    ring
  rw [eI] at hI
  have τ1 : (aH (val a) (val x) + aS (val a) (val x)) / (2 * 10 ^ 8 - 1) ≤ 1 / 2 ^ 20 := by
    rw [div_le_iff₀ (by norm_num)]; linarith only [H1, S1]
  obtain ⟨f, p0, p1, hr⟩ := prod_ok fg f1 G0 (G1.trans (by norm_num)) (by norm_num) (by norm_num) eg τ1 V0 hI (by positivity : 0 ≤ gapE R (val a) * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 40)
    w0 w1 (hw.imp id (.imp (fun h => ⟨by linarith only [h.1], h.2⟩) id))
  have key : cwF fma spK 3 3 Data.TK ((((BitVec.ofNat 32 i <<< 3) + BitVec.ofNat 32 j) <<< 5) &&& 0x3e0#32) (frF (yF fma (sV (rV fma a x))))
      (frF (bF fma (hV a / (rV fma a x + x)))) = cK fma (yF fma (sV (rV fma a x))) (bF fma (hV a / (rV fma a x + x))) := by rw [cK, wi, wj]
  rw [key] at f p0 p1 hr
  exact ⟨f, p0, p1, hr.imp (fun hr => hr.trans (mul_le_mul_of_nonneg_right (by linarith only [g0]) V0.le)) id, two_side G0 G1 τ1 V0 hI⟩

end Mathri.Special.BesselV.F32
