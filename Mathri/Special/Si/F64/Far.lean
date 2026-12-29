/-
`Si(a)` for `a ≥ 8` (docs/si.md): `π/2 - (F·cos a + G·sin a)·u` with `u = RN(1/a)`, `F ≈ a·f(a)` and `G ≈ a·g(a)` from their rows
(`Mathri.Special.Si.F64.FarRow`) and a faithful sine and cosine (`farF`, `far_spec`), and `RN(π/2)` for `a ≥ 2^54` (`huge_spec`).
-/
module

public import Mathri.Special.Si.F64.FarRow
import Mathri.Special.Si.F64.Near
import Mathri.Special.Si.F64.Lip
import Mathri.Special.Expint.Gamma
import Mathri.F64.Exact
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Si.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64 Mathri.Special.SinInt
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `π/2` in two parts. -/
def wP2h : ℕ := 0x3ff921fb54442d18
def wP2l : ℕ := 0x3c91a62633145c07

/-- `(F + f)·c + G·s`. -/
def dotF (b : Bool) (F f c G s : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma F c (f * c + G * s) else F * c + (f * c + G * s)

/-- `Si(a)`, `s` and `c` its sine and cosine. -/
def farF (T : List (BitVec 64)) (b : Bool) (s c a : Binary64) : Binary64 :=
  let u := d64 wOne / a
  let F := fgRow T b 80 u
  let G := fgRow T b 97 u
  d64 wP2h - (dotF b F.1 F.2 c (G.1 + G.2) s * u - d64 wP2l)

private theorem p2 : Fin64 (d64 wP2h) ∧ Fin64 (d64 wP2l) ∧ |val (d64 wP2h) + val (d64 wP2l) - Real.pi / 2| ≤ 1 / 2 ^ 60 ∧
    |val (d64 wP2l)| ≤ 1 / 2 ^ 53 ∧ 1.5 ≤ val (d64 wP2h) ∧ val (d64 wP2h) ≤ 1.6 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wP2h) (q := 884279719003555 / 2 ^ 49) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wP2l) (q := 4967757600021511 / 2 ^ 106) (by decide +kernel)
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  refine ⟨f1, f2, ?_⟩
  rw [show d64 wP2h = ExecFloat.Binary.ofNatBits wP2h from rfl, show d64 wP2l = ExecFloat.Binary.ofNatBits wP2l from rfl, v1, v2]
  push_cast
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]
  · rw [abs_of_pos (by norm_num)]; norm_num

/-- The errors, in `2^-53`. -/
private theorem far_real {q u F G f g s c S C p1 T t m L H Y U : ℝ} (hU : U = 1 / 2 ^ 53) (q0 : 0 < q) (q1 : q ≤ 1 / 8)
    (hu : |u - q| ≤ q * U + U / 1000)
    (hF : |F - f| ≤ 0.0602 * U) (hG : |G - g| ≤ 0.29 * U) (f1 : |f| ≤ 129 / 128) (g1 : |g| ≤ 5 / 32)
    (hc : |c - C| ≤ U) (hs : |s - S| ≤ U) (C1 : |C| ≤ 1) (S1 : |S| ≤ 1)
    (k1 : |p1| ≤ 1.35 * U) (k2 : |T - (F * c + G * s + p1)| ≤ 1.18 * U)
    (k3 : |t - T * u| ≤ 0.15 * U) (k4 : |m - (t - L)| ≤ 0.15 * U) (hH : |H + L - Y| ≤ U / 100) :
    |H - m - (Y - (f * C + g * S) * q)| ≤ U := by
  have U0 : 0 < U := by rw [hU]; positivity
  have U1 : U ≤ 1 / 1000 := by rw [hU]; norm_num
  have M : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have UU : U * U ≤ U / 1000 := by have := mul_le_mul_of_nonneg_left U1 U0.le; linarith only [this]
  have e1 : |F * c - f * C| ≤ 1.07 * U := by
    rw [show F * c - f * C = (F - f) * (c - C) + (F - f) * C + f * (c - C) by ring]
    have t1 := abs_add_le ((F - f) * (c - C) + (F - f) * C) (f * (c - C))
    have t2 := abs_add_le ((F - f) * (c - C)) ((F - f) * C)
    have a1 := M hF hc
    have a2 := M hF C1
    have a3 := M f1 hc
    linarith only [t1, t2, a1, a2, a3, UU, U0]
  have e2 : |G * s - g * S| ≤ 0.45 * U := by
    rw [show G * s - g * S = (G - g) * (s - S) + (G - g) * S + g * (s - S) by ring]
    have t1 := abs_add_le ((G - g) * (s - S) + (G - g) * S) (g * (s - S))
    have t2 := abs_add_le ((G - g) * (s - S)) ((G - g) * S)
    have a1 := M hG hs
    have a2 := M hG S1
    have a3 := M g1 hs
    linarith only [t1, t2, a1, a2, a3, UU, U0]
  have e3 : |T - (f * C + g * S)| ≤ 4.07 * U := by
    rw [show T - (f * C + g * S) = (T - (F * c + G * s + p1)) + (F * c - f * C) + (G * s - g * S) + p1 by ring]
    have t1 := abs_add_le ((T - (F * c + G * s + p1)) + (F * c - f * C) + (G * s - g * S)) p1
    have t2 := abs_add_le ((T - (F * c + G * s + p1)) + (F * c - f * C)) (G * s - g * S)
    have t3 := abs_add_le (T - (F * c + G * s + p1)) (F * c - f * C)
    linarith only [t1, t2, t3, e1, e2, k1, k2, U0]
  have e4 : |f * C + g * S| ≤ 1.165 := by
    have t1 := abs_add_le (f * C) (g * S)
    have a1 := M f1 C1
    have a2 := M g1 S1
    norm_num at t1 a1 a2 ⊢; linarith only [t1, a1, a2]
  have e5 : |T * u - (f * C + g * S) * q| ≤ 0.66 * U := by
    rw [show T * u - (f * C + g * S) * q = (T - (f * C + g * S)) * (u - q) + (T - (f * C + g * S)) * q + (f * C + g * S) * (u - q) by ring]
    have hu' : |u - q| ≤ 0.126 * U := hu.trans (by have := mul_le_mul_of_nonneg_right q1 U0.le; linarith only [this])
    have hq : |q| ≤ 1 / 8 := by rw [abs_of_pos q0]; exact q1
    have t1 := abs_add_le ((T - (f * C + g * S)) * (u - q) + (T - (f * C + g * S)) * q) ((f * C + g * S) * (u - q))
    have t2 := abs_add_le ((T - (f * C + g * S)) * (u - q)) ((T - (f * C + g * S)) * q)
    have a1 := M e3 hu'
    have a2 := M e3 hq
    have a3 := M e4 hu'
    linarith only [t1, t2, a1, a2, a3, UU, U0]
  rw [show H - m - (Y - (f * C + g * S) * q) = (H + L - Y) - (m - (t - L)) - (t - T * u) - (T * u - (f * C + g * S) * q) by ring]
  have t1 := abs_sub ((H + L - Y) - (m - (t - L)) - (t - T * u)) (T * u - (f * C + g * S) * q)
  have t2 := abs_sub ((H + L - Y) - (m - (t - L))) (t - T * u)
  have t3 := abs_sub (H + L - Y) (m - (t - L))
  linarith only [t1, t2, t3, e5, k3, k4, hH, U0]

/-- What a faithful sine or cosine is to be. -/
def TrigOK (y : Binary64) (v : ℝ) : Prop := Fin64 y ∧ |val y - v| ≤ ulp v

private theorem trig_abs {y : Binary64} {v : ℝ} (h : TrigOK y v) (h0 : 0 < |v|) (h1 : |v| < 1) : |val y - v| ≤ 1 / 2 ^ 53 :=
  (h.2.trans (ulp_le_of_lt (E := 0) (abs_pos.1 h0) (by norm_num) (by rwa [zpow_zero]))).trans (le_of_eq (by norm_num))

/-- One rounding, of `|z| ≤ B`. -/
private theorem r1 {z B : ℝ} (h : |z| ≤ B) : |Model.roundAt fmt z - z| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 :=
  (rn_err z).trans (by have := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 53); linarith only [this])

private theorem dot_ok (b : Bool) {F f c G s : Binary64} (fF : Fin64 F) (ff : Fin64 f) (fc : Fin64 c) (fG : Fin64 G) (fs : Fin64 s)
    (hF : |val F| ≤ 1.0085) (hf : |val f| ≤ 1 / 2 ^ 14) (hG : |val G| ≤ 0.158) (hc : |val c| ≤ 1.0001) (hs : |val s| ≤ 1.0001) :
    Fin64 (dotF b F f c G s) ∧ |val (dotF b F f c G s)| ≤ 1.17 ∧ ∃ p1, |p1| ≤ 1.35 * (1 / 2 ^ 53) ∧
      |val (dotF b F f c G s) - ((val F + val f) * val c + val G * val s + p1)| ≤ 1.18 * (1 / 2 ^ 53) := by
  have M : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have a1 := M hF hc
  have a2 := M hG hs
  have a3 := M hf hc
  obtain ⟨f2, v2⟩ := mul_ok fG fs (a2.trans (by norm_num))
  obtain ⟨f3, v3⟩ := mul_ok ff fc (a3.trans (by norm_num))
  have e2 := r1 a2
  have e3 := r1 a3
  rw [← v2] at e2
  rw [← v3] at e3
  have b2 := abs_le_of_sub e2
  have b3 := abs_le_of_sub e3
  have t4 := abs_add_le (val (f * c)) (val (G * s))
  have a4 : |val (f * c) + val (G * s)| ≤ 0.1582 := by norm_num at t4 b2 b3 a2 a3 ⊢; linarith only [t4, b2, b3, a2, a3]
  obtain ⟨f4, v4⟩ := add_ok f3 f2 (a4.trans (by norm_num))
  have e4 := r1 a4
  rw [← v4] at e4
  have b4 := abs_le_of_sub e4
  set l := f * c + G * s
  have s1 := abs_add_le (val (f * c) - val f * val c) (val (G * s) - val G * val s)
  have s2 := abs_add_le ((val (f * c) - val f * val c) + (val (G * s) - val G * val s)) (val l - (val (f * c) + val (G * s)))
  cases b
  · obtain ⟨f1, v1⟩ := mul_ok fF fc (a1.trans (by norm_num))
    have e1 := r1 a1
    rw [← v1] at e1
    have b1 := abs_le_of_sub e1
    have t := abs_add_le (val (F * c)) (val l)
    have a5 : |val (F * c) + val l| ≤ 1.1669 := by norm_num at t b1 b4 a1 a4 ⊢; linarith only [t, b1, b4, a1, a4]
    obtain ⟨f5, v5⟩ := add_ok f1 f4 (a5.trans (by norm_num))
    have e5 := r1 a5
    rw [← v5] at e5
    have b5 := abs_le_of_sub e5
    refine ⟨f5, ?_, (val (f * c) - val f * val c) + (val (G * s) - val G * val s) + (val l - (val (f * c) + val (G * s))) + (val (F * c) - val F * val c), ?_, ?_⟩
    · show |val (F * c + l)| ≤ _
      norm_num at b5 a5 ⊢; linarith only [b5, a5]
    · refine (abs_add_le _ _).trans ?_
      norm_num at s1 s2 e1 e2 e3 e4 ⊢; linarith only [s1, s2, e1, e2, e3, e4]
    · show |val (F * c + l) - _| ≤ _
      refine le_trans (le_of_eq (by congr 1; ring)) (e5.trans (by norm_num))
  · have t := abs_add_le (val F * val c) (val l)
    have a5 : |val F * val c + val l| ≤ 1.1669 := by norm_num at t b4 a1 a4 ⊢; linarith only [t, b4, a1, a4]
    have f5 : Fin64 (ExecFloat.Binary.fma F c l) := fma_fin fF fc f4 (a5.trans (by norm_num))
    have e5 := r1 a5
    rw [← fma_val f5] at e5
    have b5 := abs_le_of_sub e5
    refine ⟨f5, ?_, (val (f * c) - val f * val c) + (val (G * s) - val G * val s) + (val l - (val (f * c) + val (G * s))), ?_, ?_⟩
    · show |val (ExecFloat.Binary.fma F c l)| ≤ _
      norm_num at b5 a5 ⊢; linarith only [b5, a5]
    · norm_num at s1 s2 e2 e3 e4 ⊢; linarith only [s1, s2, e2, e3, e4]
    · show |val (ExecFloat.Binary.fma F c l) - _| ≤ _
      refine le_trans (le_of_eq (by congr 1; ring)) (e5.trans (by norm_num))

/-- `Si(x) = π/2 - (F·cos x + G·sin x)/x`. -/
private theorem si_eq {x : ℝ} (hx : 0 < x) : siR x = Real.pi / 2 - (fw (1 / x) * Real.cos x + gw (1 / x) * Real.sin x) * (1 / x) := by
  rw [siR_eq_aux hx]
  unfold fw gw
  rw [one_div_one_div]
  have : x ≠ 0 := hx.ne'
  field_simp
  ring

/-- **`Si` from `8` on.** -/
theorem far_spec (b : Bool) {T : List (BitVec 64)} (HT : FGIn T) {s c a : Binary64} (fa : Fin64 a) (h0 : 8 ≤ val a) (h1 : val a ≤ 2 ^ 59) (hs : TrigOK s (Real.sin (val a)))
    (hc : TrigOK c (Real.cos (val a))) (s0 : 0 < |Real.sin (val a)|) (s1 : |Real.sin (val a)| < 1)
    (c0 : 0 < |Real.cos (val a)|) (c1 : |Real.cos (val a)| < 1) :
    Fin64 (farF T b s c a) ∧ |val (farF T b s c a) - siR (val a)| ≤ ulp (siR (val a)) := by
  have a0 : 0 < val a := by linarith only [h0]
  obtain ⟨fu, eu, u0, u1⟩ := inv_ok fa h0 h1
  obtain ⟨p1, p2', pH, pL, pH0, pH1⟩ := p2
  have q1 : 1 / val a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h0
  have q0 : 0 < 1 / val a := by positivity
  have u00 : 0 < val (d64 wOne / a) := lt_of_lt_of_le (by positivity) u0
  obtain ⟨f1, f2, eF, lF⟩ := fRow_spec b HT fu u0 u1
  obtain ⟨g1, g2, eG, lG⟩ := gRow_spec b HT fu u0 u1
  have hdu : |1 / val a - val (d64 wOne / a)| ≤ 0.1251 / 2 ^ 53 := by
    rw [abs_sub_comm]; refine eu.trans ?_; norm_num at q1 ⊢; linarith only [q1]
  have LF := fw_lip u00 (u1.trans (by norm_num)) q0 (q1.trans (by norm_num))
  have LG := gw_lip u00 (u1.trans (by norm_num)) q0 (q1.trans (by norm_num))
  have hF := fw_bd q0 (q1.trans (by norm_num))
  have hG := gw_bd q0 (q1.trans (by norm_num))
  have sC := trig_abs hc c0 c1
  have sS := trig_abs hs s0 s1
  rw [si_eq a0]
  set q := 1 / val a
  set u := d64 wOne / a
  set S := Real.sin (val a)
  set C := Real.cos (val a)
  set F := fgRow T b 80 u
  set G := fgRow T b 97 u
  have qa : |q| = q := abs_of_pos q0
  have LF2 : |fw q - fw (val u)| ≤ 0.0595 / 2 ^ 53 := by
    have t1 := abs_sub (fw q - fw (val u) + 13 / 8 * (q ^ 2 - val u ^ 2)) (13 / 8 * (q ^ 2 - val u ^ 2))
    rw [add_sub_cancel_right] at t1
    have t2 : |13 / 8 * (q ^ 2 - val u ^ 2)| ≤ 13 / 8 * (1 / 4) * |q - val u| := by
      rw [show 13 / 8 * (q ^ 2 - val u ^ 2) = 13 / 8 * (q + val u) * (q - val u) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_pos (by linarith only [q0, u00])]; linarith only [q1, u1]
    norm_num at t1 t2 LF hdu ⊢; linarith only [t1, t2, LF, hdu]
  have LG2 : |gw q - gw (val u)| ≤ 0.1295 / 2 ^ 53 := by
    have t1 := abs_add_le (gw q - gw (val u) - 57 / 64 * (q - val u)) (57 / 64 * (q - val u))
    rw [sub_add_cancel, abs_mul (57 / 64), abs_of_pos (by norm_num : (0 : ℝ) < 57 / 64)] at t1
    norm_num at t1 LG hdu ⊢; linarith only [t1, LG, hdu]
  have GG := fw_bd u00 (u1.trans (by norm_num))
  have GG' := gw_bd u00 (u1.trans (by norm_num))
  have bF : |val F.1| ≤ 1.0085 := by
    have t1 := abs_le_of_sub eF
    have t2 := abs_sub (val F.1 + val F.2) (val F.2)
    rw [add_sub_cancel_right] at t2
    norm_num at t1 t2 lF GG ⊢; linarith only [t1, t2, lF, GG]
  have bG : |val G.1 + val G.2| ≤ 0.157 := by
    have t1 := abs_le_of_sub eG
    norm_num at t1 GG' ⊢; linarith only [t1, GG']
  obtain ⟨g3, vG⟩ := add_ok g1 g2 (bG.trans (by norm_num))
  have rG := r1 bG
  rw [← vG] at rG
  have bG2 : |val (G.1 + G.2)| ≤ 0.158 := by
    have := abs_le_of_sub rG
    norm_num at this bG ⊢; linarith only [this, bG]
  have bc : |val c| ≤ 1.0001 := by have := abs_le_of_sub sC; norm_num at this ⊢; linarith only [this, c1]
  have bs : |val s| ≤ 1.0001 := by have := abs_le_of_sub sS; norm_num at this ⊢; linarith only [this, s1]
  obtain ⟨ft, bt, p1', k1, k2⟩ := dot_ok b f1 f2 hc.1 g3 hs.1 bF lF bG2 bc bs
  set T := dotF b F.1 F.2 c (G.1 + G.2) s
  have b1 : |val T * val u| ≤ 0.1463 := by
    rw [abs_mul, abs_of_pos u00]
    exact (mul_le_mul bt u1 u00.le (by norm_num)).trans (by norm_num)
  obtain ⟨f3, v3⟩ := mul_ok ft fu (b1.trans (by norm_num))
  have k3 := r1 b1
  rw [← v3] at k3
  have b2 : |val (T * u) - val (d64 wP2l)| ≤ 0.1464 := by
    have t1 := abs_sub (val (T * u)) (val (d64 wP2l))
    have t2 := abs_le_of_sub k3
    norm_num at t1 t2 b1 pL ⊢; linarith only [t1, t2, b1, pL]
  obtain ⟨f4, v4⟩ := sub_ok f3 p2' (b2.trans (by norm_num))
  have k4 := r1 b2
  rw [← v4] at k4
  have key := far_real (U := 1 / 2 ^ 53) rfl q0 q1 (u := val u) (F := val F.1 + val F.2) (G := val (G.1 + G.2)) (f := fw q) (g := gw q) (c := val c)
    (s := val s) (S := S) (C := C) (p1 := p1') (T := val T) (t := val (T * u)) (m := val (T * u - d64 wP2l)) (L := val (d64 wP2l))
    (H := val (d64 wP2h)) (Y := Real.pi / 2)
    (by rw [mul_one_div]; refine eu.trans ?_; norm_num)
    (by
      rw [show val F.1 + val F.2 - fw q = (val F.1 + val F.2 - fw (val u)) - (fw q - fw (val u)) by ring]
      refine (abs_sub _ _).trans ?_
      norm_num at eF LF2 ⊢; linarith only [eF, LF2])
    (by
      rw [show val (G.1 + G.2) - gw q = (val (G.1 + G.2) - (val G.1 + val G.2)) + (val G.1 + val G.2 - gw (val u)) - (gw q - gw (val u)) by ring]
      have t1 := abs_sub ((val (G.1 + G.2) - (val G.1 + val G.2)) + (val G.1 + val G.2 - gw (val u))) (gw q - gw (val u))
      have t2 := abs_add_le (val (G.1 + G.2) - (val G.1 + val G.2)) (val G.1 + val G.2 - gw (val u))
      norm_num at t1 t2 rG eG LG2 ⊢; linarith only [t1, t2, rG, eG, LG2])
    hF hG sC sS c1.le s1.le k1 k2 (k3.trans (by norm_num)) (k4.trans (by norm_num)) (pH.trans (by norm_num))
  have hY : 1.3 ≤ Real.pi / 2 - (fw q * C + gw q * S) * q := by
    have t1 := abs_add_le (fw q * C) (gw q * S)
    have a1 : |fw q * C| ≤ 129 / 128 * 1 := by rw [abs_mul]; exact mul_le_mul hF c1.le (abs_nonneg _) (by norm_num)
    have a2 : |gw q * S| ≤ 5 / 32 * 1 := by rw [abs_mul]; exact mul_le_mul hG s1.le (abs_nonneg _) (by norm_num)
    have a3 : (fw q * C + gw q * S) * q ≤ (129 / 128 * 1 + 5 / 32 * 1) * (1 / 8) :=
      mul_le_mul ((le_abs_self _).trans (by linarith only [t1, a1, a2])) q1 q0.le (by norm_num)
    have := Real.pi_gt_d2
    norm_num at a3 this ⊢; linarith only [a3, this]
  set Y := Real.pi / 2 - (fw q * C + gw q * S) * q
  have hu1 := ulp_ge_pow (v := Y) (E := 0) (by rw [zpow_zero, abs_of_pos (by linarith only [hY])]; linarith only [hY])
  have b5 : |val (d64 wP2h) - val (T * u - d64 wP2l)| ≤ 2 := by
    have t1 := abs_sub (val (d64 wP2h)) (val (T * u - d64 wP2l))
    have t2 := abs_le_of_sub k4
    rw [abs_of_pos (by linarith only [pH0]) (a := val (d64 wP2h))] at t1
    norm_num at t1 t2 b2 pH1 ⊢; linarith only [t1, t2, b2, pH1]
  obtain ⟨f5, v5⟩ := sub_ok p1 f4 (b5.trans (by norm_num))
  refine ⟨f5, ?_⟩
  show |val (d64 wP2h - (T * u - d64 wP2l)) - Y| ≤ _
  rw [v5]
  refine faithful (key.trans ?_)
  norm_num at hu1 ⊢; linarith only [hu1]

/-- **`Si` from `2^54` on.** -/
theorem huge_spec {x : ℝ} (h : 2 ^ 54 ≤ x) : |val (d64 wP2h) - siR x| ≤ ulp (siR x) := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h
  have q0 : 0 < 1 / x := by positivity
  have q1 : 1 / x ≤ 1 / 2 ^ 54 := one_div_le_one_div_of_le (by positivity) h
  obtain ⟨-, -, pH, pL, -, -⟩ := p2
  have hF := fw_bd q0 (q1.trans (by norm_num))
  have hG := gw_bd q0 (q1.trans (by norm_num))
  rw [si_eq x0]
  set q := 1 / x
  set S := Real.sin x
  set C := Real.cos x
  have t1 := abs_add_le (fw q * C) (gw q * S)
  have a1 : |fw q * C| ≤ 129 / 128 * 1 := by rw [abs_mul]; exact mul_le_mul hF (Real.abs_cos_le_one x) (abs_nonneg _) (by norm_num)
  have a2 : |gw q * S| ≤ 5 / 32 * 1 := by rw [abs_mul]; exact mul_le_mul hG (Real.abs_sin_le_one x) (abs_nonneg _) (by norm_num)
  have a3 : |(fw q * C + gw q * S) * q| ≤ (129 / 128 * 1 + 5 / 32 * 1) * (1 / 2 ^ 54) := by
    rw [abs_mul, abs_of_pos q0]
    exact mul_le_mul (by linarith only [t1, a1, a2]) q1 q0.le (by norm_num)
  have hY : 1 ≤ Real.pi / 2 - (fw q * C + gw q * S) * q := by
    have := Real.pi_gt_d2
    have t := (le_abs_self _).trans a3
    norm_num at t this ⊢; linarith only [this, t]
  have hu1 := ulp_ge_pow (v := Real.pi / 2 - (fw q * C + gw q * S) * q) (E := 0) (by rw [zpow_zero, abs_of_pos (by linarith only [hY])]; exact hY)
  refine le_trans ?_ hu1
  rw [show val (d64 wP2h) - (Real.pi / 2 - (fw q * C + gw q * S) * q) =
    (val (d64 wP2h) + val (d64 wP2l) - Real.pi / 2) - val (d64 wP2l) + (fw q * C + gw q * S) * q by ring]
  have t2 := abs_add_le ((val (d64 wP2h) + val (d64 wP2l) - Real.pi / 2) - val (d64 wP2l)) ((fw q * C + gw q * S) * q)
  have t3 := abs_sub (val (d64 wP2h) + val (d64 wP2l) - Real.pi / 2) (val (d64 wP2l))
  norm_num at t2 t3 a3 pH pL ⊢; linarith only [t2, t3, a3, pH, pL]

/-- `Si` is bounded. -/
theorem siR_bd (x : ℝ) : |siR x| ≤ 8 := by
  have small : ∀ y : ℝ, 0 ≤ y → y ≤ 8 → |siR y| ≤ 8 := by
    intro y h0 h1
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (f := fun t : ℝ => Real.sin t / t) (C := 1) (fun t _ => by
      rw [Real.norm_eq_abs, abs_div]
      exact div_le_one_of_le₀ Real.abs_sin_le_abs (abs_nonneg _))
    rw [Real.norm_eq_abs, sub_zero, one_mul, abs_of_nonneg h0] at h
    exact h.trans h1
  have big : ∀ y : ℝ, 8 ≤ y → |siR y| ≤ 8 := by
    intro y h
    have x0 : 0 < y := by linarith only [h]
    have q0 : 0 < 1 / y := by positivity
    have q1 : 1 / y ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h
    have hF := fw_bd q0 (q1.trans (by norm_num))
    have hG := gw_bd q0 (q1.trans (by norm_num))
    rw [si_eq x0]
    have t1 := abs_add_le (fw (1 / y) * Real.cos y) (gw (1 / y) * Real.sin y)
    have a1 : |fw (1 / y) * Real.cos y| ≤ 129 / 128 * 1 := by rw [abs_mul]; exact mul_le_mul hF (Real.abs_cos_le_one y) (abs_nonneg _) (by norm_num)
    have a2 : |gw (1 / y) * Real.sin y| ≤ 5 / 32 * 1 := by rw [abs_mul]; exact mul_le_mul hG (Real.abs_sin_le_one y) (abs_nonneg _) (by norm_num)
    have a3 : |(fw (1 / y) * Real.cos y + gw (1 / y) * Real.sin y) * (1 / y)| ≤ (129 / 128 * 1 + 5 / 32 * 1) * (1 / 8) := by
      rw [abs_mul, abs_of_pos q0]
      exact mul_le_mul (by linarith only [t1, a1, a2]) q1 q0.le (by norm_num)
    have t2 := abs_sub (Real.pi / 2) ((fw (1 / y) * Real.cos y + gw (1 / y) * Real.sin y) * (1 / y))
    rw [abs_of_pos (by positivity : 0 < Real.pi / 2)] at t2
    have := Real.pi_lt_d2
    exact t2.trans ((add_le_add le_rfl a3).trans (by norm_num at this ⊢; linarith only [this]))
  have key : ∀ y : ℝ, 0 ≤ y → |siR y| ≤ 8 := fun y h => (le_total y 8).elim (small y h) (big y)
  rcases le_total 0 x with h | h
  · exact key x h
  · rw [← abs_neg, ← siR_neg]; exact key _ (neg_nonneg.2 h)

end Mathri.Special.Si.F64
