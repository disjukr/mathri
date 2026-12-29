/-
**Below the transition region** the binary32 `jv` and `yv` are near enough (`ep_ok`).
-/
module

public import Mathri.Special.BesselJV.F32.Part
public import Mathri.Special.BesselJV.F32.ExpVal
public import Mathri.Special.BesselJV.ExpAll
import Mathri.Special.BesselJV.F32.ExpArg
import Mathri.Special.BesselJV.F32.Cells
import Mathri.Special.BesselV.F32.ClSpec
import Mathri.Special.BesselV.F32.CellAt
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

/-! ## The places in the cells -/

private theorem wUE : Fin64 (f64w 0x401ef7bdef7bdef8) ∧ |val (f64w 0x401ef7bdef7bdef8) - 240 / 31| ≤ 1 / 2 ^ 51 := by
  obtain ⟨f, v⟩ := wq_ok (w := 0x401ef7bdef7bdef8) (q := 0x1ef7bdef7bdef8 / 2 ^ 50) (by decide +kernel)
  exact ⟨f, by rw [v, abs_le]; norm_num⟩

private theorem w4 : Fin64 (f64w 0x4010000000000000) ∧ val (f64w 0x4010000000000000) = 4 := by
  obtain ⟨f, v⟩ := wq_ok (w := 0x4010000000000000) (q := 4) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem tE_ok (fma : Bool) {u : Binary64} (fu : Fin64 u) {U : ℝ} (hu : BesselN.F32.Rl (val u) U (356 / 100)) (U0 : 0 ≤ U) (U1 : U ≤ 1 / 4) :
    let t := maM .nearest fma u (f64w 0x401ef7bdef7bdef8) (f64w 0xbff0000000000000)
    Fin64 t ∧ |val t| ≤ 1 ∧ |val t - (240 / 31 * U - 1)| ≤ 11 / 2 ^ 53 := by
  intro t
  obtain ⟨fk, ek⟩ := wUE
  rw [BesselN.F32.Rl, abs_of_nonneg U0] at hu
  have e : |val u * val (f64w 0x401ef7bdef7bdef8) - 240 / 31 * U| ≤ 8 / 2 ^ 53 := by
    have h1 := mul_le_mul_of_nonneg_right hu (abs_nonneg (val (f64w 0x401ef7bdef7bdef8)))
    have h2 := mul_le_mul_of_nonneg_left ek U0
    have h3 : |val (f64w 0x401ef7bdef7bdef8)| ≤ 240 / 31 + 1 / 2 ^ 51 := by
      have := abs_sub_abs_le_abs_sub (val (f64w 0x401ef7bdef7bdef8)) (240 / 31)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 240 / 31)] at this; linarith only [this, ek]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 356 / 100 / 2 ^ 53 * U)
    rw [← abs_mul] at h1
    rw [show val u * val (f64w 0x401ef7bdef7bdef8) - 240 / 31 * U = (val u - U) * val (f64w 0x401ef7bdef7bdef8) + U * (val (f64w 0x401ef7bdef7bdef8) - 240 / 31) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul U, abs_of_nonneg U0]
    norm_num [-abs_mul] at h1 h2 h4 ⊢; linarith only [h1, h2, h4, U0, U1]
  have u0 : 0 ≤ val u := by
    have := (abs_le.1 hu).1
    have m := mul_nonneg U0 (by norm_num : (0 : ℝ) ≤ 1 - 356 / 100 / 2 ^ 53)
    linarith only [this, m]
  have k0 : 0 ≤ val (f64w 0x401ef7bdef7bdef8) := by have := (abs_le.1 ek).1; norm_num at this ⊢; linarith only [this]
  obtain ⟨e1, e2⟩ := abs_le.1 e
  obtain ⟨f, b, r⟩ := one_ok fma fu fk (mul_nonneg u0 k0) (by norm_num at e2 ⊢; linarith only [e2, U1])
  refine ⟨f, b, ?_⟩
  change |val t - _| ≤ _ at r
  rw [abs_le] at r ⊢
  norm_num at r e1 e2 ⊢
  constructor <;> linarith only [r.1, r.2, e1, e2, U1]

private theorem sJ_ok (fma : Bool) {g : Binary64} (fg : Fin64 g) {G : ℝ} (hg : BesselN.F32.Rl (val g) G (148 / 10)) (G0 : 0 ≤ G) (G1 : G ≤ 499995 / 1000000) :
    let t := maM .nearest fma g (f64w 0x4010000000000000) (f64w 0xbff0000000000000)
    Fin64 t ∧ |val t| ≤ 1 ∧ |val t - (4 * G - 1)| ≤ 34 / 2 ^ 53 := by
  intro t
  obtain ⟨fk, vk⟩ := w4
  rw [BesselN.F32.Rl, abs_of_nonneg G0] at hg
  obtain ⟨e1, e2⟩ := abs_le.1 hg
  have g0 : 0 ≤ val g := by
    have m := mul_nonneg G0 (by norm_num : (0 : ℝ) ≤ 1 - 148 / 10 / 2 ^ 53)
    linarith only [e1, m]
  obtain ⟨f, b, r⟩ := one_ok fma fg fk (by rw [vk]; linarith only [g0]) (by rw [vk]; norm_num at e2 ⊢; linarith only [e2, G1])
  refine ⟨f, b, ?_⟩
  change |val t - _| ≤ _ at r
  rw [vk] at r
  rw [abs_le] at r ⊢
  norm_num at r e1 e2 ⊢
  constructor <;> linarith only [r.1, r.2, e1, e2, G1]

/-- The cell of `Y` and the place in it. -/
private theorem sY_ok (fma : Bool) {g : Binary64} (fg : Fin64 g) {G : ℝ} (hg : BesselN.F32.Rl (val g) G (148 / 10)) (G0 : 0 ≤ G) (G1 : G ≤ 499995 / 1000000) :
    let b := maM .nearest fma g (f64w 0x4010000000000000) (f64w 0xbfe0000000000000)
    let t := frF b + frF b
    (Fin64 t ∧ |val t| ≤ 1) ∧ ((ixW b = 0#32 ∧ G ≤ 1 / 4 + 1 / 2 ^ 20 ∧ |val t - (8 * G - 1)| ≤ 37 / 2 ^ 53) ∨
      (ixW b = 1#32 ∧ 1 / 4 - 1 / 2 ^ 20 ≤ G ∧ |val t - (8 * G - 3)| ≤ 73 / 2 ^ 53)) := by
  intro b t
  obtain ⟨fk, vk⟩ := w4
  rw [BesselN.F32.Rl, abs_of_nonneg G0] at hg
  obtain ⟨e1, e2⟩ := abs_le.1 hg
  have g0 : 0 ≤ val g := by
    have m := mul_nonneg G0 (by norm_num : (0 : ℝ) ≤ 1 - 148 / 10 / 2 ^ 53)
    linarith only [e1, m]
  obtain ⟨f, b0, r⟩ := half_ok fma fg fk (by rw [vk]; linarith only [g0]) (by rw [vk]; norm_num at e2 ⊢; linarith only [e2, G1])
  change Fin64 b at f
  change -1 / 2 ≤ val b at b0
  change |val b - _| ≤ _ at r
  rw [vk] at r
  obtain ⟨r1, r2⟩ := abs_le.1 r
  obtain ⟨i, hi, w, ff, vf, hf⟩ := fr_ok (K := 2) (by norm_num) f b0 (by push_cast; norm_num at r2 e2 ⊢; linarith only [r2, e2, G1])
  obtain ⟨k1, k2, k3⟩ := dbl_ok ff hf
  change Fin64 t at k1
  change |val t| ≤ 1 at k2
  change |val t - _| ≤ _ at k3
  refine ⟨⟨k1, k2⟩, ?_⟩
  rw [vf] at k3 hf
  obtain ⟨h1, h2⟩ := abs_le.1 hf
  obtain ⟨q1, q2⟩ := abs_le.1 k3
  interval_cases i
  · have G2 : G ≤ 1 / 4 + 1 / 2 ^ 40 := by norm_num at h1 h2 r1 r2 e1 e2 ⊢; linarith only [h2, r1, e1, G1]
    refine .inl ⟨w, G2.trans (by norm_num), ?_⟩
    rw [abs_le]
    norm_num at q1 q2 r1 r2 e1 e2 G2 ⊢
    constructor <;> linarith only [q1, q2, r1, r2, e1, e2, G2]
  · refine .inr ⟨w, by norm_num at h1 h2 r1 r2 e1 e2 ⊢; linarith only [h1, r2, e2, G1], ?_⟩
    rw [abs_le]
    norm_num at q1 q2 r1 r2 e1 e2 ⊢
    constructor <;> linarith only [q1, q2, r1, r2, e1, e2, G1]

/-! ## The polynomials -/

private theorem pJ_ok (fma : Bool) {t s : Binary64} {T S : ℝ} (ft : Fin64 t) (ht : |val t| ≤ 1) (et : |val t - T| ≤ 11 / 2 ^ 53) (fs : Fin64 s)
    (hs : |val s| ≤ 1) (es : |val s - S| ≤ 34 / 2 ^ 53) :
    Fin64 (cxF fma spEJ [] 3 4 Data.TT 896#32 0#32 t s) ∧
      |val (cxF fma spEJ [] 3 4 Data.TT 896#32 0#32 t s) - ev2 T S eJ0 / 2 ^ 120| ≤ 1 / 2 ^ 44 := by
  obtain ⟨k1, k2⟩ := ejOK
  obtain ⟨f, e⟩ := cxF_at fma (kt := 3) (by norm_num) (by norm_num) (by decide) k1 (by norm_num) (by norm_num) k2 (r := 896#32) rfl (r' := 0#32) rfl
    ft ht fs hs (et.trans (by norm_num : (11 : ℝ) / 2 ^ 53 ≤ 34 / 2 ^ 53)) es (by norm_num)
  have h : cwN spEJ Data.TT 896 ++ cwN [] Data.TT 0 = eJ0 := (List.append_nil _).trans eJ_eq
  rw [h] at e
  exact ⟨f, e.trans (by norm_num)⟩

private theorem pY_ok (fma : Bool) {t s : Binary64} {w : BitVec 32} {T G : ℝ} (ft : Fin64 t) (ht : |val t| ≤ 1) (et : |val t - T| ≤ 11 / 2 ^ 53) (fs : Fin64 s)
    (hs : |val s| ≤ 1) (h : (w = 0#32 ∧ G ≤ 1 / 4 + 1 / 2 ^ 20 ∧ |val s - (8 * G - 1)| ≤ 37 / 2 ^ 53) ∨
      (w = 1#32 ∧ 1 / 4 - 1 / 2 ^ 20 ≤ G ∧ |val s - (8 * G - 3)| ≤ 73 / 2 ^ 53)) :
    Fin64 (cxF fma spEY [] 4 5 Data.TEY (w <<< 8) 0#32 t s) ∧
      ((G ≤ 1 / 4 + 1 / 2 ^ 20 ∧ |val (cxF fma spEY [] 4 5 Data.TEY (w <<< 8) 0#32 t s) - ev2 T (8 * G - 1) eY0 / 2 ^ 120| ≤ 383 / 10 ^ 11) ∨
        (1 / 4 - 1 / 2 ^ 20 ≤ G ∧ |val (cxF fma spEY [] 4 5 Data.TEY (w <<< 8) 0#32 t s) - ev2 T (8 * G - 3) eY1 / 2 ^ 120| ≤ 383 / 10 ^ 11)) := by
  rcases h with ⟨rfl, g, es⟩ | ⟨rfl, g, es⟩
  · obtain ⟨f, e⟩ := cxF_ok fma (kt := 4) (by norm_num) (by norm_num) (by decide) ey0OK (by norm_num) (by norm_num) (r := 0#32 <<< 8) rfl (r' := 0#32) rfl ft ht fs hs
    have l := l2_ok ey0L ht hs et es (by norm_num) (by norm_num)
    have h : cwN spEY Data.TEY (0 + 256 * 0) ++ cwN [] Data.TEY 0 = eY0 := (List.append_nil _).trans eY_eq.1
    have h' : nEY 0 ++ [] = eY0 := (List.append_nil _).trans eY_eq.1
    rw [h] at e
    rw [h'] at l
    refine ⟨f, .inl ⟨g, (abs_sub_le _ _ _).trans ((add_le_add e l).trans (by norm_num))⟩⟩
  · obtain ⟨k1, k2⟩ := ey1OK
    obtain ⟨f, e⟩ := cxF_at fma (kt := 4) (by norm_num) (by norm_num) (by decide) k1 (by norm_num) (by norm_num) k2 (r := 1#32 <<< 8) rfl (r' := 0#32) rfl
      ft ht fs hs (et.trans (by norm_num : (11 : ℝ) / 2 ^ 53 ≤ 73 / 2 ^ 53)) es (by norm_num)
    have h : cwN spEY Data.TEY (0 + 256 * 1) ++ cwN [] Data.TEY 0 = eY1 := (List.append_nil _).trans eY_eq.2
    rw [h] at e
    exact ⟨f, .inr ⟨g, e.trans (by norm_num)⟩⟩

/-- The value of a table from what it approximates. -/
private theorem tab_sz {C E p V e : ℝ} (hC : 0 < C * E) (h1 : |C * E * p - V| ≤ e * |V|) (h2 : 1 / 2 * (C * E) ≤ V) (h3 : V ≤ 3 / 2 * (C * E)) (_ : 0 ≤ e) (e1 : e ≤ 1 / 100) :
    1 / 4 ≤ p ∧ p ≤ 8 / 5 := by
  have V0 : 0 < V := by linarith only [hC, h2]
  rw [abs_of_pos V0] at h1
  have m := h1.trans (mul_le_mul_of_nonneg_right e1 V0.le)
  obtain ⟨a, b⟩ := abs_le.1 m
  have l : 1 / 4 ≤ p := by
    refine le_of_mul_le_mul_left ?_ hC
    linarith only [a, h2, hC]
  have u : p ≤ 8 / 5 := by
    refine le_of_mul_le_mul_left ?_ hC
    linarith only [b, h3, hC]
  exact ⟨l, u⟩

private theorem e_big : (2 : ℝ) ^ 431 ≤ Real.exp 299 := by
  rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 431), Real.log_pow, Real.exp_le_exp]
  have := Real.log_two_lt_d9
  push_cast; linarith only [this]

private theorem size_J {C S E δ p v : ℝ} (c1 : 1 / 4 ≤ C) (c2 : C ≤ 1 / 2) (s1 : S ≤ 1) (s0 : 0 ≤ S) (E0 : 0 < E) (p1 : 1 / 4 ≤ p) (p2 : p ≤ 8 / 5)
    (dd : |δ| ≤ 1 / 2 ^ 26) (h : |v - (1 - δ) * (C * (S * E) * p)| ≤ 1 / 2 ^ 40 * (C * (S * E))) : |v| ≤ E := by
  have m : C * (S * E) ≤ 1 / 2 * E := mul_le_mul c2 ((mul_le_mul_of_nonneg_right s1 E0.le).trans (one_mul _).le) (by positivity) (by norm_num)
  have M0 : 0 ≤ C * (S * E) := by positivity
  have k : |(1 - δ) * (C * (S * E) * p)| ≤ (1 + 1 / 2 ^ 26) * (1 / 2 * E * (8 / 5)) := by
    rw [abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans (by rw [abs_one]; linarith only [dd])) ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by positivity)]; exact mul_le_mul m p2 (by linarith only [p1]) (by positivity)
  have := abs_sub_abs_le_abs_sub v ((1 - δ) * (C * (S * E) * p))
  norm_num [-abs_mul] at k h ⊢; linarith only [this, k, h, m, E0]

private theorem size_Y {C S E δ p v : ℝ} (c1 : 1 / 2 ≤ -C) (c2 : -C ≤ 1) (s0 : 1 / 2 ^ 12 ≤ S) (s1 : S ≤ 1) (E0 : 0 < E) (p1 : 1 / 4 ≤ p) (p2 : p ≤ 8 / 5)
    (dd : |δ| ≤ 1 / 2 ^ 26) (h : |v - (1 + δ) * (C * (S * E) * p)| ≤ 9 / 2 ^ 31 * (999 / 1000 * (-C * (S * E)))) :
    1 / 2 ^ 16 * E ≤ -v ∧ -v ≤ 2 * E := by
  have m : -C * (S * E) ≤ E := (mul_le_mul c2 (mul_le_mul_of_nonneg_right s1 E0.le) (by positivity) zero_le_one).trans (le_of_eq (by ring))
  have l : 1 / 2 ^ 13 * E ≤ -C * (S * E) := le_trans (le_of_eq (by ring)) (mul_le_mul c1 (mul_le_mul_of_nonneg_right s0 E0.le) (by positivity) (by linarith only [c1]))
  have M0 : 0 ≤ -C * (S * E) := le_trans (by positivity) l
  obtain ⟨d1, d2⟩ := abs_le.1 dd
  have q1 := mul_le_mul_of_nonneg_left p1 M0
  have q2 := mul_le_mul_of_nonneg_left p2 M0
  have k : |(1 + δ) * (C * (S * E) * p) - C * (S * E) * p| ≤ 1 / 2 ^ 26 * (-C * (S * E) * (8 / 5)) := by
    rw [show (1 + δ) * (C * (S * E) * p) - C * (S * E) * p = -(δ * (-C * (S * E) * p)) by ring, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg M0 (by linarith only [p1]))]
    exact mul_le_mul dd q2 (mul_nonneg M0 (by linarith only [p1])) (by positivity)
  obtain ⟨k1, k2⟩ := abs_le.1 k
  obtain ⟨h1, h2⟩ := abs_le.1 h
  norm_num at k1 k2 h1 h2 q1 q2 l ⊢
  constructor <;> linarith only [k1, k2, h1, h2, q1, q2, l, m, E0]

private theorem rough {M δ p v V : ℝ} (M0 : 0 < M) (p1 : 1 / 4 ≤ p) (p2 : p ≤ 8 / 5) (dd : |δ| ≤ 1 / 2 ^ 26) (hV : 1 / 2 * M ≤ V)
    (h : |v - (1 - δ) * (M * p)| ≤ 1 / 2 ^ 20 * M) : |v| ≤ 4 * V := by
  have k : |(1 - δ) * (M * p)| ≤ (1 + 1 / 2 ^ 26) * (M * (8 / 5)) := by
    rw [abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans (by rw [abs_one]; linarith only [dd])) ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left p2 M0.le
  have := abs_sub_abs_le_abs_sub v ((1 - δ) * (M * p))
  norm_num [-abs_mul] at k h ⊢; linarith only [this, k, h, hV, M0]

variable {a x d m : Binary64}

/-- **`epJ` and `epY`.** -/
theorem ep_ok (fma : Bool) (fa : Fin64 a) (fx : Fin64 x) (fd : Fin64 d) (fm : Fin64 m) (a6 : 6 ≤ val a) (a24 : val a ≤ 2 ^ 24) (x0 : 1 / 2 ^ 149 ≤ val x)
    (xa : val x < val a) (hd : BesselN.F32.Rl (val d) (val x ^ 2 - val a ^ 2) (304 / 100)) (hm : BesselN.F32.Rl (val m) (val a ^ 2) (101 / 100))
    (hg : gE (val a) (val x) ≤ 499995 / 1000000) : PartOK (val a) (val x) (epJ fma a x d m) (epY fma a x d m) := by
  have X0 : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have A0 : 0 < val a := X0.trans xa
  have hg' : gE (val a) (val x) ≤ 19683 / 39304 := hg.trans (by norm_num)
  obtain ⟨r4, -, -, tJ, tY0, tY1⟩ := exp_at a6 X0 xa hg'
  obtain ⟨⟨j1, j2⟩, y1, y2⟩ := exp_low a6 X0 xa hg'
  have R0 : 0 < rE (val a) (val x) := by linarith only [r4]
  have sq : rE (val a) (val x) ^ 2 = val a ^ 2 - val x ^ 2 := Real.sq_sqrt (Real.sqrt_pos.1 R0).le
  have Ra : rE (val a) (val x) ≤ val a := by
    rw [rE]; exact (Real.sqrt_le_sqrt (by linarith only [sq_nonneg (val x)])).trans (le_of_eq (Real.sqrt_sq A0.le))
  have S1 : 16 ≤ val a ^ 2 - val x ^ 2 := by rw [← sq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) r4 2)
  have A2 : val a ^ 2 ≤ 2 ^ 48 := (pow_le_pow_left₀ A0.le a24 2).trans (by norm_num)
  have fn := neg_fin fd
  have hn : BesselN.F32.Rl (val (-d)) (val a ^ 2 - val x ^ 2) (304 / 100) := by
    rw [BesselN.F32.Rl] at hd ⊢
    rw [val_neg fd, show -val d - (val a ^ 2 - val x ^ 2) = -(val d - (val x ^ 2 - val a ^ 2)) by ring, abs_neg, abs_sub_comm (val a ^ 2)]; exact hd
  obtain ⟨⟨fr, er⟩, ⟨fu, eu⟩, fg, eg⟩ := ug_ok fn fm hn hm S1 (by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) (by norm_num : 48 ≤ 258)); linarith only [A2, sq_nonneg (val x)])
    (.inr ⟨le_trans (by refine (div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans (by norm_num : (1 : ℝ) ≤ 36)) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a6 2)),
      A2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩)
  rw [show √(val a ^ 2 - val x ^ 2) = rE (val a) (val x) from rfl] at er eu eg
  rw [show val a ^ 2 * (1 / rE (val a) (val x)) ^ 3 = gE (val a) (val x) by rw [gE]; field_simp] at eg
  obtain ⟨h0, fe, ee⟩ := eta_ok fma fa fx fr a6 a24 x0 xa er r4
  have U0 : 0 < 1 / rE (val a) (val x) := by positivity
  have U1 : 1 / rE (val a) (val x) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) r4
  have U2 : 1 / 2 ^ 24 ≤ 1 / rE (val a) (val x) := one_div_le_one_div_of_le R0 (Ra.trans a24)
  have G0 : 0 ≤ gE (val a) (val x) := by rw [gE]; positivity
  obtain ⟨ft, t1, et⟩ := tE_ok fma fu eu U0.le U1
  obtain ⟨fs, s1, es⟩ := sJ_ok fma fg eg G0 hg
  obtain ⟨⟨fz, z1⟩, hz⟩ := sY_ok fma fg eg G0 hg
  obtain ⟨fP, eP⟩ := pJ_ok fma ft t1 et fs s1 es
  obtain ⟨fQ, eQ⟩ := pY_ok fma ft t1 et fz z1 hz
  have r3 : 2 * val a ^ 2 ≤ rE (val a) (val x) ^ 3 := by
    have := hg.trans (by norm_num : (499995 : ℝ) / 1000000 ≤ 1 / 2)
    rw [gE, div_le_iff₀ (pow_pos R0 3)] at this; linarith only [this]
  obtain ⟨fE, vE⟩ := hiF_ok fe
  change Fin64 (epE fma a x d) at fE
  obtain ⟨c1, c2, c3, c4⟩ := cE_sz
  have aJ : 0 < cEJ * aE (-1) (val a) (val x) := mul_pos (by linarith only [c1]) (aE_pos _ X0 xa)
  have aY : 0 < -cEY * aE 1 (val a) (val x) := mul_pos (by linarith only [c3]) (aE_pos _ X0 xa)
  obtain ⟨p1, p2⟩ := tab_sz aJ tJ j1 j2 (by norm_num) (by norm_num)
  have pY : ∃ p, (1 / 4 ≤ p ∧ p ≤ 8 / 5) ∧ |val (cxF fma spEY [] 4 5 Data.TEY (ixW (epB fma d m) <<< 8) 0#32 (epT fma d) (frF (epB fma d m) + frF (epB fma d m))) - p| ≤ 383 / 10 ^ 11 ∧
      ((gE (val a) (val x) ≤ 1 / 4 + 1 / 2 ^ 20 ∧ p = ev2 (240 / 31 * (1 / rE (val a) (val x)) - 1) (8 * gE (val a) (val x) - 1) eY0 / 2 ^ 120) ∨
        (1 / 4 - 1 / 2 ^ 20 ≤ gE (val a) (val x) ∧ p = ev2 (240 / 31 * (1 / rE (val a) (val x)) - 1) (8 * gE (val a) (val x) - 3) eY1 / 2 ^ 120)) := by
    have k : ∀ p e : ℝ, |cEY * aE 1 (val a) (val x) * p - yV (val a) (val x)| ≤ e * |yV (val a) (val x)| → 0 ≤ e → e ≤ 1 / 100 → 1 / 4 ≤ p ∧ p ≤ 8 / 5 := fun p e h e0 e1 => by
      refine tab_sz (C := -cEY) (E := aE 1 (val a) (val x)) (V := -yV (val a) (val x)) aY ?_ (by linarith only [y1, aY]) y2 e0 e1
      rw [abs_neg, show -cEY * aE 1 (val a) (val x) * p - -yV (val a) (val x) = -(cEY * aE 1 (val a) (val x) * p - yV (val a) (val x)) by ring, abs_neg]; exact h
    rcases eQ with ⟨g, e⟩ | ⟨g, e⟩
    · exact ⟨_, k _ _ (tY0 g) (by norm_num) (by norm_num), e, .inl ⟨g, rfl⟩⟩
    · exact ⟨_, k _ _ (tY1 g) (by norm_num) (by norm_num), e, .inr ⟨g, rfl⟩⟩
  obtain ⟨p, ⟨p3, p4⟩, eQ', hp⟩ := pY
  have aC : |cEJ| = cEJ := abs_of_pos (by linarith only [c1])
  have aD : |cEY| = -cEY := abs_of_neg (by linarith only [c3])
  have fnE := neg_fin fE
  -- the two products for the exponent `E = z + δ`
  have prod : ∀ z δ : ℝ, |δ| ≤ 1 / 2 ^ 26 → val (epE fma a x d) = z + δ → |val (epE fma a x d)| ≤ 300 →
      (Fin64 (epJ fma a x d m) ∧ |val (epJ fma a x d m) - (1 - δ) * (cEJ * (√(1 / rE (val a) (val x)) * Real.exp (-z)) *
          (ev2 (240 / 31 * (1 / rE (val a) (val x)) - 1) (4 * gE (val a) (val x) - 1) eJ0 / 2 ^ 120))| ≤ 1 / 2 ^ 40 * (cEJ * (√(1 / rE (val a) (val x)) * Real.exp (-z)))) ∧
      (Fin64 (epY fma a x d m) ∧ |val (epY fma a x d m) - (1 + δ) * (cEY * (√(1 / rE (val a) (val x)) * Real.exp z) * p)| ≤
          9 / 2 ^ 31 * (999 / 1000 * (-cEY * (√(1 / rE (val a) (val x)) * Real.exp z)))) := by
    intro z δ dd ez hz
    obtain ⟨f1, e1⟩ := prod_ok fma (z := -epE fma a x d) (z₀ := -z) (δ := -δ) fu kJ_ok.1 fP fnE eu (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) U2)
      (U1.trans (by norm_num)) kJ_ok.2 (by rw [aC]; exact c1) (by rw [aC]; linarith only [c2]) eP (p1.trans (le_abs_self _)) (by rw [abs_of_pos (by linarith only [p1])]; exact p2) (by norm_num) (by rw [val_neg fE, abs_neg]; exact hz)
      (by rw [val_neg fE]; exact (congrArg Neg.neg ez).trans (by ring)) (by rw [abs_neg]; exact dd)
    obtain ⟨f2, e2⟩ := prod_ok fma fu kY_ok.1 fQ fE eu (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) U2)
      (U1.trans (by norm_num)) kY_ok.2 (by rw [aD]; linarith only [c3]) (by rw [aD]; exact c4) eQ' (p3.trans (le_abs_self _)) (by rw [abs_of_pos (by linarith only [p3])]; exact p4) (by norm_num) hz ez dd
    rw [aC, ← sub_eq_add_neg] at e1
    rw [aD] at e2
    have N : ∀ t, 0 ≤ √(1 / rE (val a) (val x)) * Real.exp t := fun t => by positivity
    exact ⟨⟨f1, e1.trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by linarith only [c1]) (N _)))⟩, f2,
      e2.trans ((mul_le_mul_of_nonneg_right (by norm_num : (1001 / 1000 * (383 / 10 ^ 11) + 1 / 2 ^ 41 : ℝ) ≤ 9 / 2 ^ 31 * (999 / 1000)) (mul_nonneg (by linarith only [c3]) (N _))).trans (le_of_eq (mul_assoc _ _ _)))⟩
  have s1' : √(1 / rE (val a) (val x)) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; exact U1.trans (by norm_num)⟩
  have s0' : 1 / 2 ^ 12 ≤ √(1 / rE (val a) (val x)) := by
    rw [Real.le_sqrt' (by positivity)]; exact le_trans (by norm_num) U2
  -- the sizes of the results
  have size : ∀ z δ : ℝ, |δ| ≤ 1 / 2 ^ 26 → val (epE fma a x d) = z + δ → |val (epE fma a x d)| ≤ 300 →
      |val (epJ fma a x d m)| ≤ Real.exp (-z) ∧ 1 / 2 ^ 16 * Real.exp z ≤ -val (epY fma a x d m) ∧ -val (epY fma a x d m) ≤ 2 * Real.exp z := by
    intro z δ dd ez hz
    obtain ⟨⟨-, e1⟩, -, e2⟩ := prod z δ dd ez hz
    exact ⟨size_J c1 c2 s1' (Real.sqrt_nonneg _) (Real.exp_pos _) p1 p2 dd e1, size_Y c3 c4 s0' s1' (Real.exp_pos _) p3 p4 dd e2⟩
  obtain ⟨w1, w2⟩ := abs_le.1 ee
  have crude : (574 / 100 * val a + 46 / 10 * rE (val a) (val x) + 31 / 10 * etaE (val a) (val x)) / 2 ^ 53 ≤ 1 / 1000 + 1 / 1000 * etaE (val a) (val x) := by
    norm_num at a24 ⊢; linarith only [a24, Ra, h0]
  change val (epE fma a x d) = _ at vE
  rcases le_or_gt (val (maM .nearest fma a (lnV fma ((a + ExecFloat.Binary.sqrt (-d)) / x)) (-ExecFloat.Binary.sqrt (-d)))) 300 with h | h
  · rw [min_eq_left h] at vE
    have h1 : etaE (val a) (val x) ≤ 301 := by linarith only [w1, crude, h]
    obtain ⟨d1, d2⟩ := eta_small X0 xa a24 h1 r4 r3 ee
    have dd := d1.trans (by norm_num : (4 : ℝ) / 5 / 2 ^ 26 ≤ 1 / 2 ^ 26)
    have ez : val (epE fma a x d) = etaE (val a) (val x) + (val (epE fma a x d) - etaE (val a) (val x)) := by ring
    have hz : |val (epE fma a x d)| ≤ 300 := by rw [vE, abs_le]; exact ⟨by linarith only [w1, crude, h0, h1], h⟩
    rw [← vE] at dd d2
    obtain ⟨⟨f1, e1⟩, f2, e2⟩ := prod _ _ dd ez hz
    obtain ⟨k1, k2, k3⟩ := size _ _ dd ez hz
    have x1 : Real.exp (etaE (val a) (val x)) ≤ 2 ^ 602 := by
      have l := Real.log_two_gt_d9
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 602), Real.log_pow, Real.exp_le_exp]; push_cast; linarith only [l, h1]
    have a1 : aE 1 (val a) (val x) = √(1 / rE (val a) (val x)) * Real.exp (etaE (val a) (val x)) := by rw [aE, one_mul]
    have a2 : aE (-1) (val a) (val x) = √(1 / rE (val a) (val x)) * Real.exp (-etaE (val a) (val x)) := by rw [aE, neg_one_mul]
    rw [← a2] at e1
    rw [← a1] at e2
    refine ⟨⟨f1, k1.trans ((Real.exp_le_one_iff.2 (neg_nonpos.2 h0)).trans (one_le_pow₀ (by norm_num)))⟩, ⟨f2, ?_⟩, .inl fun c s _ => ?_⟩
    · rw [abs_of_neg (by have := Real.exp_pos (etaE (val a) (val x)); linarith only [this, k2])]
      refine k3.trans ((mul_le_mul_of_nonneg_left x1 (by norm_num)).trans ?_)
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have m1 := exp_err a6 X0 xa hg' dd (d2.trans (mul_le_mul_of_nonneg_right (by norm_num) R0.le)) ((e1.trans (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 ^ 40 : ℝ) ≤ 1 / 2 ^ 34 * (1 / 2)) aJ.le)).trans (le_of_eq (mul_assoc _ _ _)))
      (by rcases hp with ⟨g, rfl⟩ | ⟨g, rfl⟩
          · exact .inl ⟨g, e2⟩
          · exact .inr ⟨g, e2⟩) c s
    obtain ⟨σ, τ, σ1, τ1, st⟩ := abs_add_two (c * val (epJ fma a x d m)) (s * val (epY fma a x d m))
    have m2 := exp_refl a6 X0 xa hg' (eJ := σ * val (epJ fma a x d m)) (eY := τ * val (epY fma a x d m)) (εJ := 4) (εY := 4) (ε := 4)
      (by rw [abs_mul, σ1, one_mul]; exact rough aJ p1 p2 dd j1 (e1.trans (mul_le_mul_of_nonneg_right (by norm_num) aJ.le)))
      (by rw [abs_mul, τ1, one_mul, ← abs_neg]
          refine rough (p := p) (δ := -(val (epE fma a x d) - etaE (val a) (val x))) aY p3 p4 (by rw [abs_neg]; exact dd) (by linarith only [y1, aY]) ?_
          rw [show -val (epY fma a x d m) - (1 - -(val (epE fma a x d) - etaE (val a) (val x))) * (-cEY * aE 1 (val a) (val x) * p) =
            -(val (epY fma a x d m) - (1 + (val (epE fma a x d) - etaE (val a) (val x))) * (cEY * aE 1 (val a) (val x) * p)) by ring, abs_neg]
          refine e2.trans ?_
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) aY.le) (by norm_num) (by norm_num) c s
    rw [show c * (σ * val (epJ fma a x d m)) - s * (τ * val (epY fma a x d m)) = σ * (c * val (epJ fma a x d m)) - τ * (s * val (epY fma a x d m)) by ring, ← st] at m2
    change _ ≤ _ * CV _ _ _ _ at m1
    change _ ≤ _ * CV _ _ _ _ at m2
    have := CV_nonneg (val a) (val x) c s
    norm_num [-abs_mul] at m1 m2 ⊢; linarith only [m1, m2, this]
  · rw [min_eq_right h.le] at vE
    have h1 : 299 ≤ etaE (val a) (val x) := by
      by_contra c
      linarith only [w2, crude, h, not_le.1 c]
    have dd : |(0 : ℝ)| ≤ 1 / 2 ^ 26 := by rw [abs_zero]; positivity
    have ez : val (epE fma a x d) = 300 + 0 := by rw [vE, add_zero]
    have hz : |val (epE fma a x d)| ≤ 300 := by rw [vE, abs_of_pos (by norm_num)]
    obtain ⟨⟨f1, -⟩, f2, -⟩ := prod _ _ dd ez hz
    obtain ⟨k1, k2, k3⟩ := size _ _ dd ez hz
    have x1 : Real.exp 300 ≤ 2 ^ 602 := by
      have l := Real.log_two_gt_d9
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 602), Real.log_pow, Real.exp_le_exp]; push_cast; linarith only [l]
    have x2 : 2 ^ 431 ≤ Real.exp 300 := e_big.trans (Real.exp_le_exp.2 (by norm_num))
    have x3 := e_big.trans (Real.exp_le_exp.2 h1)
    have inv : ∀ z : ℝ, 2 ^ 431 ≤ Real.exp z → Real.exp (-z) ≤ 1 / 2 ^ 431 := fun z h => by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) h
    have small : (1 : ℝ) / 2 ^ 431 ≤ 1 / 2 ^ 210 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have i1 := inv _ x2
    have i2 := inv _ x3
    have b1 : (2 : ℝ) ^ 431 = 2 ^ 170 * 2 ^ 261 := by rw [← pow_add]
    have b2 : (2 : ℝ) ^ 16 ≤ 2 ^ 261 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ 2 ^ 170)
    refine ⟨⟨f1, k1.trans (i1.trans ((div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans (one_le_pow₀ (by norm_num))))⟩, ⟨f2, ?_⟩,
      .inr ⟨by linarith only [a6], k1.trans (i1.trans small), ?_, ?_, ?_⟩⟩
    · rw [abs_of_neg (by have := Real.exp_pos 300; linarith only [this, k2])]
      refine k3.trans ((mul_le_mul_of_nonneg_left x1 (by norm_num)).trans ?_)
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    · rw [abs_of_pos (by linarith only [j1, aJ])]
      refine le_trans ?_ (i2.trans small)
      rw [aE, neg_one_mul] at j2
      have q := mul_le_mul c2 (mul_le_mul_of_nonneg_right s1' (Real.exp_pos (-etaE (val a) (val x))).le) (by positivity) (by norm_num)
      have := Real.exp_pos (-etaE (val a) (val x))
      linarith only [j2, q, this]
    · refine le_trans ?_ k2
      rw [b1] at x2; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; exact b3.trans x2
    · rw [aE, one_mul] at y1
      have q := mul_le_mul c3 (mul_le_mul_of_nonneg_right s0' (Real.exp_pos (etaE (val a) (val x))).le) (by positivity) (by linarith only [c3])
      rw [b1] at x3
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left q (by norm_num)).trans y1)
      rw [show 999 / 1000 * (1 / 2 * (1 / 2 ^ 12 * Real.exp (etaE (val a) (val x)))) = 999 / 125 * Real.exp (etaE (val a) (val x)) / 2 ^ 16 by ring, le_div_iff₀ (by positivity)]
      have := Real.exp_pos (etaE (val a) (val x))
      linarith only [b3.trans x3, this]

end Mathri.Special.BesselJV.F32
