/-
`n^(-1/3)` as a pair, for `16 ≤ n ≤ 2^31` (`cbK`): within `2^-73` relatively (`cb_ok`). A word of the table and a polynomial give a double `y` with
`|1 - y³·n| ≤ 7e-8`; the rest is `cbS_ok`.
-/
module

public import Mathri.Special.BesselN.F64.RcbrtStep
public import Mathri.Special.BesselN.F64.TurnFn
public import Mathri.Special.BesselN.F64.Fit
import Mathri.Special.BesselN.F64.LomErr
import Mathri.Special.BesselN.F64.ZmErr
import Mathri.F64.Quick
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats Mathri.Poly
open Mathri.IR.SL (word)
open Mathri.Special.RiemannZeta (wz wordsOK)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- The coefficients of the first step, from the constant one. -/
def cbC : List ℕ := [0xbfd5555555555555, 0x3fcc71c71c71c71c, 0xbfc61f9add3c0ca4, 0x3fc26fabb85cb534, 0xbfbff4c33f8fa07c, 0x3fbc67c9ff9c1ce0]

/-- `cbK` on doubles. -/
def cbY (b : Bool) (n g c : Binary64) : Binary64 :=
  let f := maD b n g (word 0xbff0000000000000)
  let p := maD b (maD b (maD b (maD b (maD b (word 0x3fbc67c9ff9c1ce0) f (word 0xbfbff4c33f8fa07c)) f (word 0x3fc26fabb85cb534)) f (word 0xbfc61f9add3c0ca4)) f
    (word 0x3fcc71c71c71c71c)) f (word 0xbfd5555555555555)
  maD b (c * f) p c

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cbK_w (b : Bool) (v : ℕ → Binary64) (n g c : Va) :
    Wp v (cbK b [n] [g, c]) fun r => r.map (Va.at v) = [(cbS b (n.at v) (cbY b (n.at v) (g.at v) (c.at v))).1, (cbS b (n.at v) (cbY b (n.at v) (g.at v) (c.at v))).2] := by
  unfold cbK
  refine (ma_w _ _ _ _ _).bind fun f hf => (ma_w _ _ _ _ _).bind fun p1 h1 => (ma_w _ _ _ _ _).bind fun p2 h2 => (ma_w _ _ _ _ _).bind fun p3 h3 =>
    (ma_w _ _ _ _ _).bind fun p4 h4 => (ma_w _ _ _ _ _).bind fun p5 h5 => (mul_w _ _ _).bind fun t ht => (ma_w _ _ _ _ _).bind fun y hy =>
    (prd_w _ _ _ _).bind fun y2 hy2 => (prd_w _ _ _ _).bind fun y3 hy3 => (ma_w _ _ _ _ _).bind fun e3 he3 => (prd_w _ _ _ _).bind fun w hw =>
    (ma_w _ _ _ _ _).bind fun e he => (sub_w _ _ _).bind fun r' hr' => (sub_w _ _ _).bind fun r hr => (mul_w _ _ _).bind fun d1 hd1 =>
    (ma_w _ _ _ _ _).bind fun d2 hd2 => (mul_w _ _ _).bind fun d hd => (fast_w _ _ _).bind fun h hh => .ret ?_
  have a1 := congrArg Prod.fst hy2; have a2 := congrArg Prod.snd hy2
  have b1 := congrArg Prod.fst hy3; have b2 := congrArg Prod.snd hy3
  have c1 := congrArg Prod.fst hw; have c2 := congrArg Prod.snd hw
  have d1' := congrArg Prod.fst hh; have d2' := congrArg Prod.snd hh
  rw [at_fst] at a1 b1 c1 d1'
  rw [at_snd] at a2 b2 c2 d2'
  have Y : y.at v = cbY b (n.at v) (g.at v) (c.at v) := by rw [hy, ht, h5, h4, h3, h2, h1, hf]; rfl
  have R : r.at v = cbR b (n.at v) (y.at v) := by rw [hr, hr', he, c1, c2, he3, b1, b2, a1, a2]; rfl
  simp only [List.map_cons, List.map_nil, d1', d2', hd, hd1, hd2, R]
  rw [← Y]; rfl

/-! ## The polynomial -/

/-- `2^180·(1 + f)·(1 + f·p(f))³`, less `2^180`. -/
private def cbQ : List ℤ :=
  add [-2 ^ 180] (mul [1, 1] (mul (2 ^ 60 :: cbC.map (wz 60)) (mul (2 ^ 60 :: cbC.map (wz 60)) (2 ^ 60 :: cbC.map (wz 60)))))

private theorem cb_words : wordsOK 60 cbC (cbC.map (wz 60)) = true := by decide +kernel

private theorem cb_tiles : (Mathri.Poly.force cbQ fun q => tiles 9000 q (2 ^ 180 * 69 / 10 ^ 9) (-1001) 1001
    [-960, -900, -820, -720, -600, -460, -300, -100, 100, 300, 460, 600, 720, 820, 900, 960, 1001]) = true := by decide +kernel

private theorem mrg0 : ∀ P : List ℤ, mrg 0 P = P
  | [] => rfl
  | a :: l => by
    rw [mrg, mrg0 l]
    intro _ _ _ h; omega

private theorem cb_poly {f : ℝ} (h : |f| ≤ 1001 / 9000) : |(1 + f) * (1 + f * rv 0 cbC f) ^ 3 - 1| ≤ 69 / 10 ^ 9 := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  have t := cb_tiles
  rw [force_eq] at t
  have t := tiles_spec t (by norm_num) (x := f) (by push_cast; linarith only [h0]) (by push_cast; linarith only [h1])
  have w := mrg_ev 0 cb_words f
  have e : ev cbQ f = 2 ^ 180 * ((1 + f) * (1 + f * rv 0 cbC f) ^ 3 - 1) := by
    rw [mrg0] at w
    simp only [cbQ, ev_add, ev_mul, ev]
    rw [w]; push_cast; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 180)] at t
  have k : ((2 ^ 180 * 69 / 10 ^ 9 : ℤ) : ℝ) ≤ 2 ^ 180 * 69 / 10 ^ 9 := by
    have := Int.floor_le ((2 ^ 180 * 69 : ℝ) / 10 ^ 9)
    norm_num
  refine le_of_mul_le_mul_left (t.trans (k.trans (le_of_eq (by ring)))) (by positivity : (0 : ℝ) < 2 ^ 180)

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (word w) ∧ val (word w) = q := of_decodes h

/-! ## The first step -/

/-- The bounds of the polynomial at an exact place in `[-1001, 1001]/9000`. -/
private def hnI (b : Bool) : List ℕ → IV → Option IV
  | [], a => some a
  | c :: l, a => (maI b 200 a ⟨-(2 ^ 200 / 8), 2 ^ 200 / 8, 0⟩ (wI 200 c)).bind (hnI b l)

private def hnOK (b : Bool) : Bool :=
  match hnI b [0xbfbff4c33f8fa07c, 0x3fc26fabb85cb534, 0xbfc61f9add3c0ca4, 0x3fcc71c71c71c71c, 0xbfd5555555555555] (wI 200 0x3fbc67c9ff9c1ce0) with
  | some r => Nat.ble r.e (2 ^ 147) && Nat.ble (mg r.lo r.hi) (2 ^ 199)
  | none => false

private theorem hn_ok : hnOK true = true ∧ hnOK false = true ∧ wordsOK 200 cbC (cbC.map (wz 200)) = true := by decide +kernel

private theorem hnI_ok (b : Bool) {f : Binary64} (ff : Fin64 f) (h : |val f| ≤ 1 / 8) :
    let p := maD b (maD b (maD b (maD b (maD b (word 0x3fbc67c9ff9c1ce0) f (word 0xbfbff4c33f8fa07c)) f (word 0x3fc26fabb85cb534)) f (word 0xbfc61f9add3c0ca4)) f
      (word 0x3fcc71c71c71c71c)) f (word 0xbfd5555555555555)
    Fin64 p ∧ |val p - rv 0 cbC (val f)| ≤ 1 / 2 ^ 53 ∧ |rv 0 cbC (val f)| ≤ 1 / 2 := by
  intro p
  have hb : hnOK b = true := by cases b; exacts [hn_ok.2.1, hn_ok.1]
  have w := hn_ok.2.2
  simp only [cbC, List.map_cons, List.map_nil, wordsOK, Bool.and_eq_true, and_true] at w
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := w
  obtain ⟨h0, h1⟩ := abs_le.1 h
  have F : (⟨-(2 ^ 200 / 8), 2 ^ 200 / 8, 0⟩ : IV).Good 200 f (val f) := ⟨ff, by push_cast; norm_num; linarith only [h0], by push_cast; norm_num; linarith only [h1], by simp⟩
  unfold hnOK at hb
  split at hb
  case h_2 => simp at hb
  rename_i r hr
  simp only [hnI, Option.bind_eq_some_iff, Option.some.injEq] at hr
  obtain ⟨r1, e1, r2, e2, r3, e3, r4, e4, r5, e5, rfl⟩ := hr
  have g1 := maI_ok (by norm_num) e1 (wI_good w5) F (wI_good w4)
  have g2 := maI_ok (by norm_num) e2 g1 F (wI_good w3)
  have g3 := maI_ok (by norm_num) e3 g2 F (wI_good w2)
  have g4 := maI_ok (by norm_num) e4 g3 F (wI_good w1)
  have g5 := maI_ok (by norm_num) e5 g4 F (wI_good w0)
  rw [Bool.and_eq_true] at hb
  have b1 : (r5.e : ℝ) ≤ 2 ^ 147 := by exact_mod_cast Nat.le_of_ble_eq_true hb.1
  have b2 : ((mg r5.lo r5.hi : ℕ) : ℝ) ≤ 2 ^ 199 := by exact_mod_cast Nat.le_of_ble_eq_true hb.2
  have X : rv 0 cbC (val f) = val (word 0xbfd5555555555555) + val f * (val (word 0x3fcc71c71c71c71c) + val f * (val (word 0xbfc61f9add3c0ca4) + val f *
      (val (word 0x3fc26fabb85cb534) + val f * (val (word 0xbfbff4c33f8fa07c) + val f * val (word 0x3fbc67c9ff9c1ce0))))) := by
    rw [← pvR_words]; simp only [cbC, List.map_cons, List.map_nil, pvR, mul_zero, add_zero]
  rw [X]
  refine ⟨g5.fin, ?_, ?_⟩
  · have := g5.e.trans b1
    refine le_of_mul_le_mul_right (this.trans (by norm_num)) (by positivity : (0 : ℝ) < 2 ^ 200)
  · have a : ∀ {l h : ℤ} {x : ℝ}, (l : ℝ) ≤ x → x ≤ h → |x| ≤ mg l h := fun {l h x} p q => by
      unfold mg
      have a1 : -((max l.natAbs h.natAbs : ℕ) : ℝ) ≤ l := by exact_mod_cast (show -((max l.natAbs h.natAbs : ℕ) : ℤ) ≤ l by omega)
      have a2 : (h : ℝ) ≤ ((max l.natAbs h.natAbs : ℕ) : ℝ) := by
        have := (Int.cast_le (R := ℝ)).2 (show h ≤ ((max l.natAbs h.natAbs : ℕ) : ℤ) by omega)
        rwa [Int.cast_natCast] at this
      exact abs_le.2 ⟨a1.trans p, q.trans a2⟩
    have := (a g5.lo g5.hi).trans b2
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200)] at this
    refine le_of_mul_le_mul_right (this.trans (by norm_num)) (by positivity : (0 : ℝ) < 2 ^ 200)

private theorem first_real {n R C f p P t q y : ℝ} (n0 : 0 < n) (C0 : 1 / 2 ^ 11 ≤ C) (hC : |C ^ 3 - R| ≤ R / 2 ^ 50) (hR : |n * R - 1| ≤ 800001 / 7200000)
    (hf : |f - (n * R - 1)| ≤ 1 / 2 ^ 52) (hp : |p| ≤ 1 / 2) (hP : |P - p| ≤ 1 / 2 ^ 53) (h1 : |t - C * f| ≤ 1 / 2 ^ 53 * |C * f| + 1 / 2 ^ 1000)
    (h2 : |q - t * P| ≤ 1 / 2 ^ 53 * |t * P| + 1 / 2 ^ 1000) (h3 : |y - (q + C)| ≤ 1 / 2 ^ 53 * |q + C| + 1 / 2 ^ 1000)
    (hb : |(1 + f) * (1 + f * p) ^ 3 - 1| ≤ 69 / 10 ^ 9) : |1 - y ^ 3 * n| ≤ 69 / 10 ^ 9 + 1 / 2 ^ 45 ∧ C * (9 / 10) ≤ y ∧ y ≤ C * (11 / 10) := by
  have s0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have C0' : 0 < C := lt_of_lt_of_le (by positivity) C0
  have aC := abs_of_pos C0'
  have F : |f| ≤ 112 / 1000 := by
    have := abs_add_le (f - (n * R - 1)) (n * R - 1); rw [sub_add_cancel] at this
    exact (this.trans (add_le_add hf hR)).trans (by norm_num)
  have k1 : |C * f| ≤ C * (112 / 1000) := by rw [abs_mul, aC]; exact mul_le_mul_of_nonneg_left F C0'.le
  have T : |t - C * f| ≤ C * (12 / 100) / 2 ^ 53 := by linarith only [h1, k1, C0, s0]
  have P1 : |P| ≤ 51 / 100 := by
    have := abs_add_le (P - p) p; rw [sub_add_cancel] at this
    exact (this.trans (add_le_add hP hp)).trans (by norm_num)
  have k2 := mul_le' T P1
  have k3 := mul_le' k1 hP
  have e1 := tri3 h2 k2 k3
  have k4 : |C * f * p| ≤ C * (56 / 1000) := (mul_le' k1 hp).trans (le_of_eq (by ring))
  have k5 : |t * P| ≤ C * (58 / 1000) := by
    have := tri3 k2 k3 k4
    rw [show (t - C * f) * P + C * f * (P - p) + C * f * p = t * P by ring] at this; linarith only [this, C0']
  rw [show q - t * P + (t - C * f) * P + C * f * (P - p) = q - C * f * p by ring] at e1
  have E : |q - C * f * p| ≤ C * (24 / 100) / 2 ^ 53 := by linarith only [e1, k5, C0, s0]
  have k6 : |q + C| ≤ C * (106 / 100) := by
    have := tri3 E k4 aC.le
    rw [show q - C * f * p + C * f * p + C = q + C by ring] at this; linarith only [this, C0']
  have Y : |y - C * (1 + f * p)| ≤ C / 2 ^ 52 := by
    have := tri2 h3 E
    rw [show y - (q + C) + (q - C * f * p) = y - C * (1 + f * p) by ring] at this
    linarith only [this, k6, C0, s0]
  obtain ⟨v, hv⟩ : ∃ v, v = y / C := ⟨_, rfl⟩
  have yv : y = C * v := by rw [hv]; field_simp
  have fp : |f * p| ≤ 56 / 1000 := (mul_le' F hp).trans (by norm_num)
  obtain ⟨p0, p1⟩ := abs_le.1 fp
  have hv' : |v - (1 + f * p)| ≤ 1 / 2 ^ 52 := by
    rw [yv, ← mul_sub, abs_mul, aC] at Y
    refine le_of_mul_le_mul_left (Y.trans (le_of_eq (by ring))) C0'
  obtain ⟨v0, v1⟩ := abs_le.1 hv'
  have V0 : 9 / 10 ≤ v := by norm_num at v0 ⊢; linarith only [v0, p0]
  have V1 : v ≤ 11 / 10 := by norm_num at v1 ⊢; linarith only [v1, p1]
  refine ⟨?_, by rw [yv]; exact mul_le_mul_of_nonneg_left V0 C0'.le, by rw [yv]; exact mul_le_mul_of_nonneg_left V1 C0'.le⟩
  set V := 1 + f * p with hV
  have V0' : 9 / 10 ≤ V := by linarith only [hV, p0]
  have V1' : V ≤ 11 / 10 := by linarith only [hV, p1]
  have cb : |v ^ 3 - V ^ 3| ≤ 4 / 2 ^ 52 := by
    rw [show v ^ 3 - V ^ 3 = (v - V) * (v ^ 2 + v * V + V ^ 2) by ring]
    have a0 : 0 ≤ v ^ 2 + v * V + V ^ 2 := by positivity
    have a1 : v ^ 2 + v * V + V ^ 2 ≤ 4 := by
      have := mul_le_mul V1 V1 (by linarith only [V0]) (by norm_num); have := mul_le_mul V1 V1' (by linarith only [V0']) (by norm_num)
      have := mul_le_mul V1' V1' (by linarith only [V0']) (by norm_num)
      nlinarith only [V0, V1, V0', V1']
    exact (mul_le' (C := 4) hv' (by rw [abs_of_nonneg a0]; exact a1)).trans (le_of_eq (by ring))
  have V3 : |V ^ 3| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; exact (pow_le_pow_left₀ (by linarith only [V0']) V1' 3).trans (by norm_num)
  have v3 : |v ^ 3| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; exact (pow_le_pow_left₀ (by linarith only [V0]) V1 3).trans (by norm_num)
  obtain ⟨r0, r1⟩ := abs_le.1 hR
  have nR : |C ^ 3 * n - n * R| ≤ 12 / 10 / 2 ^ 50 := by
    rw [show C ^ 3 * n - n * R = (C ^ 3 - R) * n by ring, abs_mul, abs_of_pos n0]
    have := mul_le_mul_of_nonneg_right hC n0.le
    linarith only [this, r1]
  have D : |C ^ 3 * n - (1 + f)| ≤ 2 / 2 ^ 50 := by
    have := tri2 nR (show |n * R - (1 + f)| ≤ 1 / 2 ^ 52 by rw [show n * R - (1 + f) = -(f - (n * R - 1)) by ring, abs_neg]; exact hf)
    rw [sub_add_sub_cancel] at this; linarith only [this]
  have F1 : |1 + f| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [F])
  have := tri3 (mul_le' D v3) (mul_le' F1 cb) hb
  rw [show (C ^ 3 * n - (1 + f)) * v ^ 3 + (1 + f) * (v ^ 3 - V ^ 3) + ((1 + f) * V ^ 3 - 1) = -(1 - (C * v) ^ 3 * n) by ring, abs_neg, ← yv] at this
  exact this.trans (by norm_num)

/-! ## The table -/

/-- The start of the interval of `n` with the leading bits `k` of the word. -/
def lo4 (k : ℕ) : ℕ := (4 + k % 4) * 2 ^ (k / 4 - 1025)

private theorem lo4_eq {k : ℕ} (hk : 4100 ≤ k) : wordAbs (k * 2 ^ 50) = lo4 k := by
  obtain ⟨m, hm⟩ : ∃ m, k / 4 = 1025 + m := ⟨k / 4 - 1025, by omega⟩
  have e1 : k * 2 ^ 50 % 2 ^ 52 = k % 4 * 2 ^ 50 := by omega
  have e2 : k * 2 ^ 50 / 2 ^ 52 = 1025 + m := by omega
  rw [wordAbs, lo4, e1, e2, hm, Nat.add_sub_cancel_left, show (((1025 + m : ℕ) : ℤ) - 1075) = (m : ℤ) - 50 by push_cast; ring,
    zpow_sub₀ (by norm_num), zpow_natCast]
  push_cast; norm_num; ring

/-- The word `i` of the row for the leading bits `k` of the word of `n`. -/
def cbW (k i : ℕ) : ℕ := (F32.TrnData.CB.getD (2 * (k % 128) + i) 0).toNat

private def rOK (k : ℕ) : Bool :=
  Mathri.Poly.force [wz 90 (cbW k 0), wz 90 (cbW k 1)] fun
    | [R, C] => decodes (cbW k 0) (mkRat R (2 ^ 90)) && decodes (cbW k 1) (mkRat C (2 ^ 90)) &&
      decide (0 < R ∧ 2 ^ 79 ≤ C ∧ 100 * C ≤ 45 * 2 ^ 90) && decide (6399999 * 2 ^ 90 ≤ 7200000 * (lo4 k * R) ∧
        7200000 * (lo4 (k + 1) * R) ≤ 8000001 * 2 ^ 90 ∧ C ^ 3 - R * 2 ^ 180 ≤ R * 2 ^ 130 ∧ -(R * 2 ^ 130) ≤ C ^ 3 - R * 2 ^ 180)
    | _ => false

private theorem tab_ok : ∀ j < 112, rOK (4108 + j) = true := by decide +kernel

/-- The leading bits of `n`. -/
theorem lead {n : Binary64} (fn : Fin64 n) (n0 : 16 ≤ val n) (n1 : val n ≤ 2 ^ 31) :
    ∃ j < 112, ExecFloat.Binary.toNatBits n / 2 ^ 50 = 4108 + j ∧ (lo4 (4108 + j) : ℝ) ≤ val n ∧ val n ≤ lo4 (4108 + j + 1) := by
  have N0 : 0 < val n := by linarith only [n0]
  have z0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by
    rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨hs, -, -⟩ := pos_word fn (z0.trans (by linarith only [n0]))
  have hm := Nat.mod_eq_of_lt hs
  have an := abs_of_pos N0
  have lo : 4108 * 2 ^ 50 ≤ ExecFloat.Binary.toNatBits n := by
    by_contra h
    have := (word_cmp fn (c := 4108 * 2 ^ 50) (by norm_num)).1 (by rw [hm]; exact not_le.1 h)
    rw [an, show wordAbs (4108 * 2 ^ 50) = 16 by unfold wordAbs; norm_num] at this
    exact absurd n0 (not_le.2 this)
  have hi : ExecFloat.Binary.toNatBits n < 4220 * 2 ^ 50 := by
    by_contra h
    have := word_ge fn (c := 4220 * 2 ^ 50) (by norm_num) (by rw [hm]; exact h)
    rw [an, show wordAbs (4220 * 2 ^ 50) = 2 ^ 32 by unfold wordAbs; norm_num] at this
    linarith only [this, n1]
  obtain ⟨j, j1, j2⟩ : ∃ j < 112, ExecFloat.Binary.toNatBits n / 2 ^ 50 = 4108 + j := ⟨ExecFloat.Binary.toNatBits n / 2 ^ 50 - 4108, by omega, by omega⟩
  refine ⟨j, j1, j2, ?_, ?_⟩
  · have := word_ge fn (c := (4108 + j) * 2 ^ 50) (by omega) (by rw [hm]; omega)
    rwa [an, lo4_eq (by omega)] at this
  · have := (word_cmp fn (c := (4108 + j + 1) * 2 ^ 50) (by omega)).1
      (by rw [hm]; exact (Nat.div_lt_iff_lt_mul (by norm_num)).1 (by rw [j2]; exact Nat.lt_succ_self _))
    rw [an, lo4_eq (by omega)] at this; exact this.le

/-- **`n^(-1/3)`.** -/
theorem cb_ok (b : Bool) {n : Binary64} (fn : Fin64 n) (n0 : 16 ≤ val n) (n1 : val n ≤ 2 ^ 31) {Y : ℝ} (Y0 : 0 < Y) (hY : Y ^ 3 * val n = 1) :
    Rb (cbS b n (cbY b n (word (cbW (ExecFloat.Binary.toNatBits n / 2 ^ 50) 0)) (word (cbW (ExecFloat.Binary.toNatBits n / 2 ^ 50) 1)))) Y (1 / 2 ^ 73) (1 / 2 ^ 280) := by
  obtain ⟨j, j1, j2, l0, l1⟩ := lead fn n0 n1
  have h := tab_ok j j1
  rw [j2]
  simp only [rOK, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, a1, a2, a3⟩, b1, b2, b3, b4⟩ := h
  generalize lo4 (4108 + j) = A at *
  generalize lo4 (4108 + j + 1) = B at *
  obtain ⟨fg, vg⟩ := of_decodes h1
  obtain ⟨fc, vc⟩ := of_decodes h2
  generalize wz 90 (cbW (4108 + j) 0) = R at *
  generalize wz 90 (cbW (4108 + j) 1) = C at *
  change Fin64 (word (cbW (4108 + j) 0)) at fg
  change Fin64 (word (cbW (4108 + j) 1)) at fc
  change val (word (cbW (4108 + j) 0)) = _ at vg
  change val (word (cbW (4108 + j) 1)) = _ at vc
  generalize word (cbW (4108 + j) 0) = g at *
  generalize word (cbW (4108 + j) 1) = c at *
  have p : (0 : ℝ) < 2 ^ 90 := by positivity
  have vg : val g = R / 2 ^ 90 := by rw [vg, Rat.mkRat_eq_div]; push_cast; norm_num
  have vc : val c = C / 2 ^ 90 := by rw [vc, Rat.mkRat_eq_div]; push_cast; norm_num
  have a1 : (0 : ℝ) < R := by exact_mod_cast a1
  have a2 : (2 : ℝ) ^ 79 ≤ C := by exact_mod_cast a2
  have a3 : (100 : ℝ) * C ≤ 45 * 2 ^ 90 := by exact_mod_cast a3
  have b1 : (6399999 : ℝ) * 2 ^ 90 ≤ 7200000 * (A * R) := by exact_mod_cast b1
  have b2 : (7200000 : ℝ) * (B * R) ≤ 8000001 * 2 ^ 90 := by exact_mod_cast b2
  have b3 : (C : ℝ) ^ 3 - R * 2 ^ 180 ≤ R * 2 ^ 130 := by exact_mod_cast b3
  have b4 : -((R : ℝ) * 2 ^ 130) ≤ (C : ℝ) ^ 3 - R * 2 ^ 180 := by exact_mod_cast b4
  have n0' : 0 < val n := by linarith only [n0]
  have k1 := mul_le_mul_of_nonneg_right l0 a1.le
  have k2 := mul_le_mul_of_nonneg_right l1 a1.le
  have NR : |val n * val g - 1| ≤ 800001 / 7200000 := by
    rw [vg, abs_le]; norm_num at b1 b2 ⊢; constructor <;> linarith only [b1, b2, k1, k2]
  have C0 : 1 / 2 ^ 11 ≤ val c := by rw [vc, le_div_iff₀ p]; norm_num at a2 ⊢; linarith only [a2]
  have C1 : val c ≤ 45 / 100 := by rw [vc, div_le_iff₀ p]; linarith only [a3]
  have CR : |val c ^ 3 - val g| ≤ val g / 2 ^ 50 := by
    rw [vg, vc, show ((C : ℝ) / 2 ^ 90) ^ 3 - R / 2 ^ 90 = ((C : ℝ) ^ 3 - R * 2 ^ 180) / 2 ^ 270 by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 270),
      div_le_iff₀ (by positivity)]
    exact (abs_le.2 ⟨b4, b3⟩).trans (le_of_eq (by ring))
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 1000 := by norm_num
  have s0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  obtain ⟨fm, vm⟩ : Fin64 (word 0xbff0000000000000) ∧ val (word 0xbff0000000000000) = -1 := by
    obtain ⟨f, v⟩ := cst (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have N2 : |val n * val g| ≤ 112 / 100 := by
    obtain ⟨u, v⟩ := abs_le.1 NR; rw [abs_le]; constructor <;> linarith only [u, v]
  obtain ⟨ff, q0, h3, h4⟩ := maD_ok b fn fg fm N2 (by rw [vm, abs_neg, abs_one]) (by norm_num) (by norm_num : (1 : ℝ) ≤ 2 ^ 900)
  unfold cbY
  dsimp only
  set f := maD b n g (word 0xbff0000000000000)
  rw [vm] at h4
  have F : |val f - (val n * val g - 1)| ≤ 1 / 2 ^ 52 := by
    have k := tri2 h4 h3
    have k3 := abs_add_le (q0 - val n * val g) (val n * val g - 1)
    rw [show q0 - val n * val g + (val n * val g - 1) = q0 + -1 by ring] at k3
    rw [show val f - (q0 + -1) + (q0 - val n * val g) = val f - (val n * val g - 1) by ring] at k
    linarith only [k, k3, h3, N2, NR, s0]
  have F1 : |val f| ≤ 1001 / 9000 := by
    have := abs_add_le (val f - (val n * val g - 1)) (val n * val g - 1); rw [sub_add_cancel] at this
    exact (this.trans (add_le_add F NR)).trans (by norm_num)
  obtain ⟨fp, p1, p2⟩ := hnI_ok b ff (F1.trans (by norm_num))
  set P := maD b (maD b (maD b (maD b (maD b (word 0x3fbc67c9ff9c1ce0) f (word 0xbfbff4c33f8fa07c)) f (word 0x3fc26fabb85cb534)) f (word 0xbfc61f9add3c0ca4)) f
      (word 0x3fcc71c71c71c71c)) f (word 0xbfd5555555555555)
  have ac : |val c| ≤ 1 := by rw [abs_of_pos (lt_of_lt_of_le (by positivity) C0)]; linarith only [C1]
  have F2 : |val f| ≤ 1 := F1.trans (by norm_num)
  obtain ⟨ft, -, h5⟩ := op_mul fc ff ((mul_le' ac F2).trans (by norm_num))
  have T1 : |val (c * f)| ≤ 2 := by
    have k1 := mul_le' ac F2
    have k3 := abs_add_le (val (c * f) - val c * val f) (val c * val f)
    rw [sub_add_cancel] at k3; linarith only [k1, k3, h5, s0]
  have P1 : |val P| ≤ 1 := by
    have := abs_add_le (val P - rv 0 cbC (val f)) (rv 0 cbC (val f)); rw [sub_add_cancel] at this
    exact (this.trans (add_le_add p1 p2)).trans (by norm_num)
  obtain ⟨fy, q, h6, h7⟩ := maD_ok b ft fp fc (mul_le' T1 P1) ac (by norm_num) (by norm_num)
  obtain ⟨r1, r2, r3⟩ := first_real n0' C0 CR NR F p2 p1 h5 h6 h7 (cb_poly F1)
  exact cbS_ok b fn fy n0 n1 (by norm_num at C0 ⊢; linarith only [r2, C0]) (by linarith only [r3, C1]) Y0 hY r1

end Mathri.Special.BesselN.F64
