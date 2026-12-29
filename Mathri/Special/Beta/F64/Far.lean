/-
The binary64 `beta` and `lbeta` for `a ≥ 16` (docs/beta64.md), with FMA (`f`) or without: the pair `farV` of

    log Γ(b) - b·log(a + b) + (b + (a - 1/2)·log(a/(a + b))) + mu(1/a) - mu(1/(a + b)),

`log Γ(1 + b)` for `b < 1`; with `z` the same without the terms of order `log b`, `b·log(b/(a + b)) + a·log(a/(a + b))`, which
is homogeneous (`farV_ap`).
-/
module

public import Mathri.Special.Beta.F64.FarParts
public import Mathri.Special.Beta.F64.FarSer
public import Mathri.Special.Beta.F64.SmallSum
public import Mathri.Special.Beta.F64.Const
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

def w16 : ℕ := 0x4030000000000000
def wP200 : ℕ := 0x4c70000000000000
def w5h : ℕ := 0x3f94000000000000

/-- `0` or `1/2`. -/
def halfZ (z : Bool) : Binary64 := if z then d64 0 else d64 wH

/-- `a + b`, or `a` from `2^200`. -/
def sumS (x y : Binary64) : Binary64 × Binary64 := if x < d64 wP200 then t2s x y else (x, d64 0)

/-- `log Γ(b)` less Stirling's correction, or a row. -/
def farG (f : Bool) (T Td : List (BitVec 64)) (z : Bool) (y : Binary64) : Binary64 × Binary64 :=
  if y < d64 w16 then rowP f T (decide (y < d64 w1P)) y
  else addP (addD (kMul f y (halfZ z) (lnF f Td y)) (-y)) (if z then (d64 0, d64 0) else (d64 wCSh, d64 wCSl))

/-- `b + (a - h)·log(a/(a + b))`. -/
def farT (f : Bool) (Td : List (BitVec 64)) (z : Bool) (x y s e : Binary64) : Binary64 × Binary64 :=
  if x < d64 wP200 then
    if d64 w5h < y / x then tbig f Td (halfZ z) x y s e else tser f (halfZ z) x y (y / x)
  else (d64 0, d64 0)

/-- The pair. -/
def farV (f : Bool) (T Td : List (BitVec 64)) (z : Bool) (x y : Binary64) : Binary64 × Binary64 :=
  let s := sumS x y
  let P := addP (addP (farG f T Td z y) (negP (mulD f y (addLo (lnF f Td s.1) (s.2 / s.1))))) (farT f Td z x y s.1 s.2)
  if z then P else addD P (corr f (decide (¬ y < d64 w16)) x y s.1)

private theorem w16_ok : Fin64 (d64 w16) ∧ val (d64 w16) = 16 := by
  have := of_decodes (w := w16) (q := 16) (by decide +kernel); push_cast at this; exact this
private theorem w200_ok : Fin64 (d64 wP200) ∧ val (d64 wP200) = 2 ^ 200 := by
  have := of_decodes (w := wP200) (q := 2 ^ 200) (by decide +kernel); push_cast at this; exact this
private theorem w5h_ok : Fin64 (d64 w5h) ∧ val (d64 w5h) = 5 / 256 := by
  have := of_decodes (w := w5h) (q := 5 / 256) (by decide +kernel); push_cast at this; exact this
private theorem zz : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this

theorem halfZ_ok (z : Bool) : Fin64 (halfZ z) ∧ val (halfZ z) = if z then 0 else 1 / 2 := by
  cases z
  · have := of_decodes (w := wH) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this
  · exact zz

private theorem zero_ap {M : ℝ} (h : 0 ≤ M) : Ap (d64 0, d64 0) 0 0 M := by
  refine ⟨zz.1, zz.1, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [zz.2]
  · norm_num
  · rw [abs_zero]; exact h
  · rw [abs_zero]; positivity

/-! ## The sum -/

/-- `a + b = s + e` as far as it matters. -/
theorem sumS_ok {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : 16 ≤ val x) (hy : 1 / 2 ^ 70 ≤ val y) (hyx : val y ≤ val x)
    (hy1 : val y ≤ 2 ^ 64) :
    Fin64 (sumS x y).1 ∧ Fin64 (sumS x y).2 ∧ val x ≤ val (sumS x y).1 ∧ |val (sumS x y).2| ≤ val (sumS x y).1 / 2 ^ 53 * (1 + 1 / 2 ^ 40) ∧
      |val (sumS x y).1 + val (sumS x y).2 - (val x + val y)| ≤ (val x + val y) / 2 ^ 135 ∧
      (val x < 2 ^ 200 → val (sumS x y).1 + val (sumS x y).2 = val x + val y ∧ val (sumS x y).1 ≤ val x * (2 + 1 / 2 ^ 40)) := by
  have x0 : 0 < val x := by linarith only [hx]
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  unfold sumS
  by_cases h : ¬ x < d64 wP200
  · rw [ite_eq_right h]
    rw [lt_iff fx w200_ok.1, w200_ok.2, not_lt] at h
    have h' := h
    refine ⟨fx, zz.1, le_rfl, by dsimp only; rw [zz.2, abs_zero]; positivity, ?_, fun j => absurd j (not_lt.2 h')⟩
    dsimp only
    rw [zz.2, show val x + 0 - (val x + val y) = -val y by ring, abs_neg, abs_of_pos y0, le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 64 * 2 ^ 135 ≤ 2 ^ 200 := by norm_num
    have := mul_le_mul_of_nonneg_right hy1 (show (0 : ℝ) ≤ 2 ^ 135 by positivity)
    linarith only [this, h', y0, ‹(2 : ℝ) ^ 64 * 2 ^ 135 ≤ _›]
  · rw [not_not] at h
    rw [ite_eq_left h]
    have h' := h
    rw [lt_iff fx w200_ok.1, w200_ok.2] at h'
    have B : (2 : ℝ) ^ 200 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    obtain ⟨g1, g2, v1, v2⟩ := t2s_spec fx fy (by rw [abs_of_pos x0]; linarith only [h', B]) (by rw [abs_of_pos y0]; linarith only [h', B, hyx])
    have r := rn_err (val x + val y)
    rw [← v1, abs_of_pos (by linarith only [x0, y0] : 0 < val x + val y)] at r
    have r' := abs_le.1 r
    have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
    have hge : val x ≤ val (t2s x y).1 := by rw [v1]; exact rn_ge (onGrid_val fx) (by linarith only [y0])
    refine ⟨g1, g2, hge, ?_, by rw [v2, sub_self, abs_zero]; positivity, fun _ => ⟨v2, by linarith only [r'.2, hyx, hx, t]⟩⟩
    rw [show val (t2s x y).2 = -(val (t2s x y).1 - (val x + val y)) by linarith only [v2], abs_neg]
    linarith only [r, r'.1, t, hge, hx]

/-- `log x` for any double. -/
private theorem log_max {x : Binary64} (fx : Fin64 x) (hx : 1 ≤ val x) : 0 ≤ Real.log (val x) ∧ Real.log (val x) ≤ 710 := by
  refine ⟨Real.log_nonneg hx, ?_⟩
  have h : val x ≤ 2 ^ 1024 := by
    have := Model.abs_toReal_le_posMaxFinite_of_isFinite _ fx
    exact (le_abs_self _).trans (this.trans max_lt_two_1024.le)
  have := Real.log_le_log (by linarith only [hx]) h
  rw [Real.log_pow] at this
  push_cast at this
  linarith only [this, Mathri.Real.log2_lt]

/-! ## The parts -/

/-- What `farG` stands for. -/
noncomputable def farGR (z : Bool) (Y : ℝ) : ℝ :=
  if Y < 16 then lG (argR (decide (Y < 1)) Y) else (Y - if z then 0 else 1 / 2) * Real.log Y - Y + if z then 0 else cS

private theorem lt16 {y : Binary64} (fy : Fin64 y) : (y < d64 w16) = (val y < 16) := by
  rw [lt_iff fy w16_ok.1, w16_ok.2]

theorem farG_ap (f : Bool) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true) (z : Bool) {y : Binary64} (fy : Fin64 y)
    (hy : 1 / 2 ^ 70 ≤ val y) (hy1 : val y ≤ 2 ^ 64) :
    Ap (farG f T Td z y) (farGR z (val y)) ((if val y < 16 then 4 / 5 / 2 ^ 57 else 1 / 2 ^ 62) + val y * (29 / 2 ^ 73) + 1 / 2 ^ 80)
      (val y * 52 + 140) := by
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  unfold farG farGR
  by_cases h : val y < 16
  · rw [ite_eq_left (by rw [lt16 fy]; exact h), ite_eq_left h, ite_eq_left h]
    have o : decide (y < d64 w1P) = decide (val y < 1) := by rw [decide_eq_decide, lt_iff fy one_P.1, one_P.2]
    rw [o]
    have a := rowP_ap f hT (o := decide (val y < 1)) fy (by
      by_cases h1 : val y < 1
      · rw [ite_eq_left (by simpa using h1)]; exact ⟨hy, by linarith only [h1]⟩
      · rw [ite_eq_right (by simpa using h1)]; exact ⟨not_lt.1 h1, by linarith only [h]⟩)
    rw [ite_eq_left h] at a
    exact a.mono (by have : (0 : ℝ) ≤ val y * (29 / 2 ^ 73) + 1 / 2 ^ 80 := by positivity
                     linarith only [this]) (by linarith only [y0])
  · rw [ite_eq_right (by rw [lt16 fy]; exact h), ite_eq_right h, ite_eq_right h]
    have h' := not_lt.1 h
    have lo := Real.log_nonneg (by linarith only [h'] : 1 ≤ val y)
    have hi := Real.log_le_log y0 hy1
    rw [Real.log_pow] at hi
    push_cast at hi
    have hL := Mathri.Real.log2_lt
    obtain ⟨a, l⟩ := lnF_ap f hTd fy (le_trans (by
        rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h') (by intro e; linarith only [e, h'])
      (M := 48) (by rw [abs_of_nonneg lo]; linarith only [hi, hL])
    obtain ⟨fh, vh⟩ := halfZ_ok z
    have k := kMul_ap f a fy fh (by rw [vh]; cases z <;> simp) (by linarith only [h']) (hy1.trans (by norm_num)) (le_trans (by norm_num) l) (by norm_num)
    have d := addD_ap k (neg_fin fy) (N := val y) (by rw [val_neg fy, abs_neg, abs_of_pos y0])
      (by linarith only [h', show (1 : ℝ) / 2 ^ 120 ≤ 1 by norm_num]) (by linarith only [hy1, y0, show (2 : ℝ) ^ 64 * 60 ≤ 2 ^ 80 by norm_num])
    rw [val_neg fy, vh] at d
    have cs : Ap (if z then (d64 0, d64 0) else (d64 wCSh, d64 wCSl)) (if z then 0 else cS) (1 / 2 ^ 62) 1 := by
      cases z
      · exact cS_ok
      · exact (zero_ap (M := 1) (by norm_num)).mono (by positivity) le_rfl
    have r := addP_ap d cs (by linarith only [h', show (1 : ℝ) / 2 ^ 120 ≤ 1 by norm_num]) (by linarith only [hy1, y0, show (2 : ℝ) ^ 64 * 60 + 1 ≤ 2 ^ 80 by norm_num])
    refine r.mono ?_ ?_
    · linarith only [h', show (1 : ℝ) / 2 ^ 189 ≤ 1 / 2 ^ 90 by norm_num]
    · linarith only [h']

/-- `b·log(a + b)`. -/
theorem farL_ap (f : Bool) {Td : List (BitVec 64)} (hTd : ddTabOK Td = true) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hx : 16 ≤ val x) (hy : 1 / 2 ^ 70 ≤ val y) (hyx : val y ≤ val x) (hy1 : val y ≤ 2 ^ 64) :
    Ap (mulD f y (addLo (lnF f Td (sumS x y).1) ((sumS x y).2 / (sumS x y).1))) (val y * Real.log (val x + val y))
      (val y * (145 / 2 / 2 ^ 73) + 1 / 2 ^ 180) (val y * 732) := by
  obtain ⟨g1, g2, h1, h2, h3, -⟩ := sumS_ok fx fy hx hy hyx hy1
  generalize sumS x y = s at *
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have s16 : 16 ≤ val s.1 := hx.trans h1
  have s0 : 0 < val s.1 := by linarith only [s16]
  obtain ⟨l0, l1⟩ := log_max g1 (by linarith only [s16])
  set w := val s.2 / val s.1 with hw
  have w1 : |w| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 40) := by rw [hw, abs_div, abs_of_pos s0, div_le_iff₀ s0]; linarith only [h2]
  obtain ⟨fd, vd⟩ := div_ok g2 g1 s0.ne' (w1.trans (by norm_num))
  have rd := rn_err w
  rw [← vd] at rd
  have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 110 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  obtain ⟨a, l⟩ := lnC_ap f hTd g1 fd (le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (by linarith only [s16] : 1 ≤ val s.1))
    (by intro e; linarith only [e, s16]) (w := w) (M := 720) (w1.trans (by norm_num)) (by linarith only [rd, w1, t])
    (by rw [abs_of_nonneg l0]; linarith only [l1]) (by norm_num) (by norm_num) (by linarith only [abs_le_of_sub rd, w1, t])
  have e : val s.1 * (1 + w) = val s.1 + val s.2 := by rw [hw]; field_simp
  rw [e] at a
  have m := mulD_ap f a fy (by rw [abs_of_pos y0]; exact le_trans (by norm_num) hy) (by rw [abs_of_pos y0]; exact hy1.trans (by norm_num))
    (le_trans (by norm_num) l) (by norm_num)
  rw [abs_of_pos y0] at m
  have S0 : 0 < val x + val y := by linarith only [hx, y0]
  -- the true sum
  have near : |Real.log (val s.1 + val s.2) - Real.log (val x + val y)| ≤ 1 / 2 ^ 134 := by
    set d := (val s.1 + val s.2 - (val x + val y)) / (val x + val y) with hd
    have d1 : |d| ≤ 1 / 2 ^ 135 := by rw [hd, abs_div, abs_of_pos S0, div_le_iff₀ S0]; linarith only [h3]
    have e2 : val s.1 + val s.2 = (val x + val y) * (1 + d) := by rw [hd]; field_simp; ring
    rw [e2, Real.log_mul S0.ne' (by linarith only [(abs_le.1 d1).1, show (1 : ℝ) / 2 ^ 135 ≤ 1 / 2 by norm_num]), add_sub_cancel_left]
    have p := log1p_tiny (d1.trans (by norm_num))
    have p2 : d * d ≤ 1 / 2 ^ 270 := by
      rw [← abs_mul_abs_self d]; exact (mul_le_mul d1 d1 (abs_nonneg _) (by positivity)).trans (by norm_num)
    linarith only [abs_le_of_sub p, d1, p2, show (1 : ℝ) / 2 ^ 270 * 2 ≤ 1 / 2 ^ 135 by norm_num, show (1 : ℝ) / 2 ^ 134 = 2 * (1 / 2 ^ 135) by norm_num]
  refine (m.of_near (δ := val y * (1 / 2 ^ 134)) ?_).mono ?_ ?_
  · rw [← mul_sub, abs_mul, abs_of_pos y0]; exact mul_le_mul_of_nonneg_left near y0.le
  · linarith only [y0, show (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 180 by norm_num]
  · linarith only [y0]

/-- The error of the last part: the logarithm, or the series. -/
def FarErr (X Y ε : ℝ) : Prop :=
  (X ≤ 257 / 5 * Y ∧ X * 5 ≤ Y * 256 * (1 + 1 / 2 ^ 50) ∧ ε = X * (55 / 2 / 2 ^ 73)) ∨
    (Y / X ≤ 5 / 256 * (1 + 1 / 2 ^ 50) ∧ ε = (41 / 10 * (Y / X / 2) + 41 / 15 * (Y * (Y / X) * (Y / X)) +
      201 / 100 * max (Y / X / 2) (Y * (Y / X) * (Y / X) / 3)) / 2 ^ 53)

/-- `b + (a - h)·log(a/(a + b))`. -/
theorem farT_ap (f : Bool) {Td : List (BitVec 64)} (hTd : ddTabOK Td = true) (z : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hx : 16 ≤ val x) (hy : 1 / 2 ^ 70 ≤ val y) (hyx : val y ≤ val x) (hy1 : val y ≤ 2 ^ 64) :
    ∃ ε, FarErr (val x) (val y) ε ∧ Ap (farT f Td z x y (sumS x y).1 (sumS x y).2)
      (val y + (val x - if z then 0 else 1 / 2) * Real.log (val x / (val x + val y))) (ε + val y / 2 ^ 90 + 1 / 2 ^ 70) (val y * 206 + 1) := by
  obtain ⟨g1, g2, h1, h2, -, h4⟩ := sumS_ok fx fy hx hy hyx hy1
  generalize sumS x y = s at *
  have x0 : 0 < val x := by linarith only [hx]
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  obtain ⟨fh, vh⟩ := halfZ_ok z
  have hh : val (halfZ z) = 0 ∨ val (halfZ z) = 1 / 2 := by rw [vh]; cases z <;> simp
  rw [← vh]
  have r0 : 0 < val y / val x := by positivity
  have r1 : val y / val x ≤ 1 := by rw [div_le_one x0]; exact hyx
  unfold farT
  by_cases hb : x < d64 wP200
  · rw [ite_eq_left hb]
    rw [lt_iff fx w200_ok.1, w200_ok.2] at hb
    obtain ⟨h5, h6⟩ := h4 hb
    obtain ⟨fr, vr⟩ := div_ok fy fx x0.ne' (by rw [abs_of_pos r0]; exact r1.trans (by norm_num))
    have er := rn_err (val y / val x)
    rw [← vr, abs_of_pos r0] at er
    have er' := abs_le.1 er
    have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
    by_cases hc : d64 w5h < y / x
    · rw [ite_eq_left hc]
      rw [lt_iff w5h_ok.1 fr, w5h_ok.2] at hc
      have r2 : 5 / 256 * (1 - 1 / 2 ^ 51) ≤ val y / val x := by linarith only [er'.2, hc, t]
      have r3 : 5 / 256 * (1 - 1 / 2 ^ 51) * val x ≤ val y := (le_div_iff₀ x0).1 r2
      refine ⟨_, .inl ⟨by linarith only [r3, x0], by linarith only [r3, x0, y0], rfl⟩, ?_⟩
      refine (tbig_ap f hTd fh hh fx fy g1 g2 (by linarith only [hx]) ?_ hyx (by linarith only [r3, x0]) h5 h2).mono ?_ ?_
      · linarith only [r3, hy1, show (2 : ℝ) ^ 64 * 52 ≤ 2 ^ 70 by norm_num, x0]
      · have : 0 ≤ val y / 2 ^ 90 := by positivity
        linarith only [this, show (1 : ℝ) / 2 ^ 180 ≤ 1 / 2 ^ 70 by norm_num]
      · linarith only [r3, x0, y0]
    · rw [ite_eq_right hc]
      rw [lt_iff w5h_ok.1 fr, w5h_ok.2, not_lt] at hc
      have r2 : val y / val x ≤ 5 / 256 * (1 + 1 / 2 ^ 50) := by linarith only [er'.1, hc, t, r1]
      refine ⟨_, .inr ⟨r2, rfl⟩, ?_⟩
      refine (tser_ap f fh hh fx fy hx hb.le hy (hy1.trans (by norm_num)) r2 hc).mono ?_ (by linarith only [y0])
      have : val y / 2 ^ 100 ≤ val y / 2 ^ 90 := div_le_div_of_nonneg_left y0.le (by positivity) (by norm_num)
      linarith only [this, show (0 : ℝ) < 1 / 2 ^ 70 by positivity]
  · rw [ite_eq_right hb]
    rw [lt_iff fx w200_ok.1, w200_ok.2, not_lt] at hb
    have r2 : val y / val x ≤ 1 / 2 ^ 136 := by
      rw [div_le_iff₀ x0]
      have := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 / 2 ^ 136 by positivity)
      refine hy1.trans (le_trans (le_of_eq ?_) this); norm_num
    refine ⟨_, .inr ⟨r2.trans (by norm_num), rfl⟩, ?_⟩
    have H := halfZ_ok z
    have tr := tser_real hx y0 (r2.trans (by norm_num)) (H := val (halfZ z)) (by rcases hh with h | h <;> rw [h]; norm_num) (by rcases hh with h | h <;> rw [h]; norm_num)
    have l := serL_le r0.le (r2.trans (by norm_num))
    have H1 : 0 ≤ val (halfZ z) ∧ val (halfZ z) ≤ 1 / 2 := by rcases hh with h | h <;> rw [h] <;> norm_num
    generalize val (halfZ z) = H at *
    refine ((zero_ap (M := val y * 206 + 1) (by positivity)).of_near (δ := 1 / 2 ^ 70) ?_).mono ?_ le_rfl
    · set r := val y / val x
      have yr : val y * r ≤ 1 / 2 ^ 72 := (mul_le_mul hy1 r2 r0.le (by positivity)).trans (by norm_num)
      have yr0 : 0 < val y * r := mul_pos y0 r0
      have yrr : val y * r * r ≤ 1 / 2 ^ 72 := by
        have := mul_le_mul_of_nonneg_left r1 yr0.le; linarith only [this, yr]
      have yrr0 : 0 < val y * r * r := mul_pos yr0 r0
      have b1 := mul_le_mul_of_nonneg_left l.2 yrr0.le
      have b0 : 0 ≤ val y * r * r * serL r := mul_nonneg yrr0.le (by linarith only [l.1])
      have rrF : r * r * serL r ≤ 1 := by
        have := mul_le_mul (mul_le_mul r1 r1 r0.le zero_le_one) l.2 (by linarith only [l.1]) (by norm_num); linarith only [this]
      have rrF0 : 0 ≤ r * r * serL r := mul_nonneg (mul_pos r0 r0).le (by linarith only [l.1])
      have g0 : 0 ≤ 1 - r / 2 + r * r * serL r := by linarith only [r1, rrF0]
      have a1 := mul_le_mul H1.2 (mul_le_mul_of_nonneg_left (show 1 - r / 2 + r * r * serL r ≤ 2 by linarith only [rrF, r0]) r0.le) (mul_nonneg r0.le g0) (by norm_num)
      have a0 := mul_nonneg H1.1 (mul_nonneg r0.le g0)
      have tr' := abs_le.1 tr
      rw [zero_sub, abs_neg, abs_le]
      constructor <;> linarith only [tr'.1, tr'.2, yr, yrr, b1, b0, a1, a0, r2, yr0, yrr0, show (1 : ℝ) / 2 ^ 136 ≤ 1 / 2 ^ 72 by norm_num, show (1 : ℝ) / 2 ^ 72 * 4 = 1 / 2 ^ 70 by norm_num, show (0 : ℝ) < 1 / 2 ^ 72 by positivity]
    · have m0 := le_max_left (val y / val x / 2) (val y * (val y / val x) * (val y / val x) / 3)
      have p1 : 0 ≤ val y * (val y / val x) * (val y / val x) := by positivity
      have : 0 ≤ (41 / 10 * (val y / val x / 2) + 41 / 15 * (val y * (val y / val x) * (val y / val x)) +
        201 / 100 * max (val y / val x / 2) (val y * (val y / val x) * (val y / val x) / 3)) / 2 ^ 53 :=
        div_nonneg (by linarith only [m0, p1, r0]) (by positivity)
      linarith only [this, show 0 < val y / 2 ^ 90 by positivity]

/-! ## The pair -/

/-- What `farV` stands for. -/
noncomputable def farR (z : Bool) (X Y : ℝ) : ℝ :=
  farGR z Y - Y * Real.log (X + Y) + (Y + (X - if z then 0 else 1 / 2) * Real.log (X / (X + Y))) +
    if z then 0 else (mu (1 / X) - mu (1 / (X + Y)) + if Y < 16 then 0 else mu (1 / Y))

/-- **The pair**. -/
theorem farV_ap (f : Bool) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true) (z : Bool) {x y : Binary64}
    (fx : Fin64 x) (fy : Fin64 y) (hx : 16 ≤ val x) (hy : 1 / 2 ^ 70 ≤ val y) (hyx : val y ≤ val x) (hy1 : val y ≤ 2 ^ 64) :
    ∃ ε, FarErr (val x) (val y) ε ∧ Ap (farV f T Td z x y) (farR z (val x) (val y))
      (ε + (if val y < 16 then 4 / 5 / 2 ^ 57 + 27 / 2 ^ 62 else 44 / 2 ^ 62) + val y * (102 / 2 ^ 73) + 1 / val x / 2 ^ 54 + 1 / 2 ^ 68)
      (val y * 1040 + 170) := by
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨ε, he, t⟩ := farT_ap f hTd z fx fy hx hy hyx hy1
  refine ⟨ε, he, ?_⟩
  have g := farG_ap f hT hTd z fy hy hy1
  have l := farL_ap f hTd fx fy hx hy hyx hy1
  obtain ⟨g1, g2, h1, h2, h3, -⟩ := sumS_ok fx fy hx hy hyx hy1
  unfold farV farR
  dsimp only
  have small : (1 : ℝ) / 2 ^ 120 ≤ 1 := by norm_num
  have a1 := addP_ap g (negP_ap l) (by linarith only [y0, small]) (by linarith only [hy1, y0, show (2 : ℝ) ^ 64 * 800 + 140 ≤ 2 ^ 80 by norm_num])
  have a2 := addP_ap a1 t (by linarith only [y0, small]) (by linarith only [hy1, y0, show (2 : ℝ) ^ 64 * 1100 + 145 ≤ 2 ^ 80 by norm_num])
  have i1 : 0 < 1 / val x / 2 ^ 54 := by positivity
  cases z
  · simp only [Bool.false_eq_true, ite_false] at a2 ⊢
    have o : decide (¬ y < d64 w16) = decide (¬ val y < 16) := by rw [decide_eq_decide, lt16 fy]
    rw [o]
    have hs := abs_le.1 h2
    have h3' := abs_le.1 h3
    have S0 : 0 < val x + val y := by linarith only [x0, y0]
    obtain ⟨fc, ec, bc⟩ := corr_ok f (decide (¬ val y < 16)) fx fy g1 (S := val x + val y) hx h1 (by linarith only [y0]) (by
        rw [abs_le]; constructor <;> linarith only [hs.1, hs.2, h3'.1, h3'.2, S0])
      (fun h => by have := of_decide_eq_true h; exact not_lt.1 this)
    have a3 := addD_ap a2 fc (N := 1 / 60) bc (by linarith only [y0, small]) (by linarith only [hy1, y0, show (2 : ℝ) ^ 64 * 1100 + 150 ≤ 2 ^ 80 by norm_num])
    have ec2 : |val (corr f (decide (¬ val y < 16)) x y (sumS x y).1) - (mu (1 / val x) - mu (1 / (val x + val y)) + if val y < 16 then 0 else mu (1 / val y))| ≤
        (if val y < 16 then 27 else 43) / 2 ^ 62 + 1 / val x / 2 ^ 54 := by
      by_cases h : val y < 16
      · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_true] at ec ⊢; exact ec
      · simp only [h, not_false_eq_true, decide_true, ite_false, ite_true] at ec ⊢; exact ec
    refine (a3.of_near (δ := (if val y < 16 then 27 else 43) / 2 ^ 62 + 1 / val x / 2 ^ 54) ?_).mono ?_ (by linarith only [y0])
    · rw [← sub_eq_add_neg, add_sub_add_left_eq_sub]; exact ec2
    · split_ifs <;> linarith only [y0, show (1 : ℝ) / 2 ^ 80 + 1 / 2 ^ 180 + 1 / 2 ^ 70 + 1000 / 2 ^ 95 ≤ 1 / 2 ^ 68 by norm_num]
  · simp only [ite_true, add_zero] at a2 ⊢
    rw [← sub_eq_add_neg] at a2
    refine a2.mono ?_ (by linarith only [y0])
    split_ifs <;> linarith only [y0, i1, show (1 : ℝ) / 2 ^ 80 + 1 / 2 ^ 180 + 1 / 2 ^ 70 + 1000 / 2 ^ 95 ≤ 1 / 2 ^ 68 by norm_num,
      show (0 : ℝ) < 1 / 2 ^ 62 by positivity]

end Mathri.Special.Beta.F64
