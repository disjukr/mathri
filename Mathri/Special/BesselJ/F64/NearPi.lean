/-
`Y₀` and `Y₁` below 1/2 for a pair `T + l` near `-(π/2)·Y`: times `-2/π`, rounded once (`pi2_spec`).
-/
module

public import Mathri.Special.BesselK.F64.Near
public import Mathri.F64.EFT
import Mathri.Special.F64.NearU
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathri.F64.Err
import Mathri.F64.Abs
import Mathri.Real.Log2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `-2/π` as `wTH + wTL`. -/
def wTH : ℕ := 0xbfe45f306dc9c883
def wTL : ℕ := 0x3c86b01ec5417056

/-- `-2/π·(T + l)`. -/
def pi2 (b : Bool) (T l : Binary64) : Binary64 :=
  let p := T * d64 wTH
  p + (mulE b T (d64 wTH) p + ma b T (d64 wTL) (l * d64 wTH))

/-- The constant. -/
theorem kT : Fin64 (d64 wTH) ∧ Fin64 (d64 wTL) ∧ |val (d64 wTH) + val (d64 wTL) + 2 / Real.pi| ≤ 1 / 2 ^ 90 ∧ 63 / 100 ≤ |val (d64 wTH)| ∧
    |val (d64 wTH)| ≤ 64 / 100 ∧ |val (d64 wTL)| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wTH) (q := (-0x145f306dc9c883 / 2 ^ 53 : ℚ)) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wTL) (q := (0x16b01ec5417056 / 2 ^ 107 : ℚ)) (by decide +kernel)
  have v1 : val (d64 wTH) = _ := v1
  have v2 : val (d64 wTL) = _ := v2
  obtain ⟨p0, p1⟩ := Mathri.Real.pi_mem96
  have hπ := Real.pi_pos
  rw [v1, v2]
  refine ⟨f1, f2, ?_, by norm_num [abs_div], by norm_num [abs_div], by norm_num [abs_div]⟩
  rw [abs_le]
  constructor
  · have h : 0x145f306dc9c883 / 2 ^ 53 - 0x16b01ec5417056 / 2 ^ 107 - 1 / 2 ^ 90 ≤ 2 / Real.pi := by
      rw [le_div_iff₀ hπ]
      refine (mul_le_mul_of_nonneg_left p1 (by norm_num)).trans ?_
      norm_num
    push_cast; linarith only [h]
  · have h : 2 / Real.pi ≤ 0x145f306dc9c883 / 2 ^ 53 - 0x16b01ec5417056 / 2 ^ 107 + 1 / 2 ^ 90 := by
      rw [div_le_iff₀ hπ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left p0 (by norm_num))
      norm_num
    push_cast; linarith only [h]

/-- The errors, `X = (2/π)·V`. -/
private theorem pi2_real {t l h g κ V lam δ p e a w s z : ℝ} (k : |h + g + κ| ≤ 1 / 2 ^ 90) (h1 : |h| ≤ 64 / 100) (g1 : |g| ≤ 1 / 2 ^ 54)
    (κ0 : 63 / 100 ≤ κ) (V0 : 1 / 2 ≤ V) (H : |t + l - V| ≤ δ * V) (hl : |l| ≤ lam * V) (l0 : 0 ≤ lam) (l1 : lam ≤ 1 / 64)
    (hd : δ + 4 * lam / 2 ^ 53 ≤ 63 / 2 ^ 60) {η : ℝ} (hη : η ≤ 1 / 2 ^ 200)
    (he : |e - (t * h - p)| ≤ |t * h| / 2 ^ 105 + η) (ha : |a - l * h| ≤ |l * h| / 2 ^ 53 + η)
    (hw : |w - (t * g + a)| ≤ |t * g + a| / 2 ^ 53 + |t * g| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + η) (hs : |s - (e + w)| ≤ |e + w| / 2 ^ 53 + η)
    (hp : |p - t * h| ≤ |t * h| / 2 ^ 53 + η) (hz : z = p + s) : |z - -(κ * V)| ≤ κ * V / 2 ^ 54 := by
  have Vp : 0 < V := by linarith only [V0]
  have d1 : δ ≤ 1 / 2 ^ 54 := by norm_num at hd ⊢; linarith only [hd, l0]
  have L1 := mul_le_mul_of_nonneg_right l1 Vp.le
  have D1 := mul_le_mul_of_nonneg_right d1 Vp.le
  have L0 := mul_nonneg l0 Vp.le
  have at1 : |t| ≤ V * (1 + 1 / 32) := by
    have a := abs_le.1 H; have b := abs_le.1 hl
    rw [abs_le]; norm_num at D1 ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2, D1, L1, Vp]
  have κV := mul_le_mul_of_nonneg_right κ0 Vp.le
  have h2 : |h| ≤ κ + 1 / 2 ^ 53 := by
    have := abs_sub (h + g + κ) (g + κ)
    rw [show h + g + κ - (g + κ) = h by ring] at this
    have c := abs_add_le g κ
    rw [abs_of_nonneg (by linarith only [κ0] : 0 ≤ κ)] at c
    norm_num at k g1 ⊢; linarith only [this, c, k, g1]
  have lh : |l * h| ≤ κ * (lam * V) + lam * V / 2 ^ 53 := by
    rw [abs_mul]; exact (mul_le_mul hl h2 (abs_nonneg _) L0).trans (le_of_eq (by ring))
  have lg : |l * g| ≤ lam * V * (1 / 2 ^ 54) := by rw [abs_mul]; exact mul_le_mul hl g1 (abs_nonneg _) L0
  have th : |t * h| ≤ V * (1 + 1 / 32) * (64 / 100) := by rw [abs_mul]; exact mul_le_mul at1 h1 (abs_nonneg _) (by positivity)
  have tg : |t * g| ≤ V * (1 + 1 / 32) * (1 / 2 ^ 54) := by rw [abs_mul]; exact mul_le_mul at1 g1 (abs_nonneg _) (by positivity)
  have b1 : |(t + l) * (h + g + κ)| ≤ V * (1 + 1 / 32 + 1 / 64) * (1 / 2 ^ 90) := by
    rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) k (abs_nonneg _) (by positivity)
    linarith only [at1, hl, L1]
  have b2 : |κ * (t + l - V)| ≤ κ * (δ * V) := by rw [abs_mul, abs_of_nonneg (by linarith only [κ0] : 0 ≤ κ)]; exact mul_le_mul_of_nonneg_left H (by linarith only [κ0])
  have D := mul_le_mul_of_nonneg_right hd (mul_nonneg (by linarith only [κ0] : 0 ≤ κ) Vp.le)
  have D' : κ * (δ * V) + 4 * (κ * (lam * V)) / 2 ^ 53 ≤ 63 / 2 ^ 60 * (κ * V) := le_trans (le_of_eq (by ring)) D
  have Λ0 : 63 / 100 * (lam * V) ≤ κ * (lam * V) := mul_le_mul_of_nonneg_right κ0 L0
  rw [hz, show p + s - -(κ * V) = (s - (e + w)) + (e - (t * h - p)) + (w - (t * g + a)) + (a - l * h) + ((t + l) * (h + g + κ) - κ * (t + l - V) - l * g) by ring]
  have c1 := abs_add_le (s - (e + w) + (e - (t * h - p)) + (w - (t * g + a)) + (a - l * h)) ((t + l) * (h + g + κ) - κ * (t + l - V) - l * g)
  have c2 := abs_add_le (s - (e + w) + (e - (t * h - p)) + (w - (t * g + a))) (a - l * h)
  have c3 := abs_add_le (s - (e + w) + (e - (t * h - p))) (w - (t * g + a))
  have c4 := abs_add_le (s - (e + w)) (e - (t * h - p))
  have c5 := abs_sub ((t + l) * (h + g + κ) - κ * (t + l - V)) (l * g)
  have c6 := abs_sub ((t + l) * (h + g + κ)) (κ * (t + l - V))
  have a1 := abs_le_of_sub ha
  have w1 := abs_le_of_sub hw
  have w2 := abs_add_le (t * g) a
  have e1 := abs_le_of_sub he
  rw [abs_sub_comm] at hp
  have s2 := abs_add_le e w
  clear hz H hd D k g1 h1 h2 at1 hl l0
  generalize |t * h| = th' at *
  generalize |t * g| = tg' at *
  generalize |l * h| = lh' at *
  generalize κ * (lam * V) = Λ at *
  generalize κ * (δ * V) = Δ at *
  generalize κ * V = U at *
  generalize lam * V = N at *
  norm_num [-abs_mul] at *
  linarith only [c1, c2, c3, c4, c5, c6, a1, w1, w2, e1, s2, hp, hη, he, ha, hw, hs, lh, lg, th, tg, b1, b2, D', Λ0, κV, V0, L1, L0]

/-- **The product.** -/
theorem pi2_spec (b : Bool) {T l : Binary64} (fT : Fin64 T) (fl : Fin64 l) {V Y lam δ : ℝ} (hY : V = -(Real.pi / 2 * Y)) (V0 : 1 / 2 ≤ V) (V1 : V ≤ 2 ^ 460)
    (h : |val T + val l - V| ≤ δ * V) (hl : |val l| ≤ lam * V) (l1 : lam ≤ 1 / 64) (hd : δ + 4 * lam / 2 ^ 53 ≤ 63 / 2 ^ 60) :
    Fin64 (pi2 b T l) ∧ |val (pi2 b T l) - Y| ≤ ulp Y := by
  obtain ⟨fh, fg, k, h0, h1, g1⟩ := kT
  have π0 := Real.pi_pos
  have κ0 : 63 / 100 ≤ 2 / Real.pi := by
    have := Real.pi_lt_d2
    rw [le_div_iff₀ π0]; norm_num at this ⊢; linarith only [this]
  have l0 : 0 ≤ lam := by
    have := (abs_nonneg _).trans hl
    exact nonneg_of_mul_nonneg_left this (by linarith only [V0])
  have eY : Y = -(2 / Real.pi * V) := by rw [hY]; field_simp
  have Vp : 0 < V := by linarith only [V0]
  have L1 := mul_le_mul_of_nonneg_right l1 Vp.le
  have dd : δ ≤ 1 / 2 ^ 54 := by norm_num at hd ⊢; linarith only [hd, l0]
  have D1 := mul_le_mul_of_nonneg_right dd Vp.le
  have at1 : |val T| ≤ V * (1 + 1 / 32) := by
    have a := abs_le.1 h; have b := abs_le.1 hl
    rw [abs_le]; norm_num at D1 ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2, D1, L1, Vp]
  have at0 : V * (1 / 2) ≤ |val T| := by
    refine le_trans ?_ (le_abs_self _)
    have a := abs_le.1 h; have b := abs_le.1 hl
    norm_num at D1 ⊢; linarith only [a.1, b.2, D1, L1, Vp]
  have z500 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_cast
  have z900 : (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 := by norm_cast
  have p5 : (2 : ℝ) ^ 460 * 2 ≤ 2 ^ 500 := by norm_num
  have p9 : (2 : ℝ) ^ 460 * 2 ≤ 2 ^ 900 := by norm_num
  have p10 : (2 : ℝ) ^ 460 * 2 ≤ 2 ^ 1000 := by norm_num
  have q4 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 4 := by
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have th : |val T * val (d64 wTH)| ≤ V * (1 + 1 / 32) * (64 / 100) := by rw [abs_mul]; exact mul_le_mul at1 h1 (abs_nonneg _) (by positivity)
  have tg : |val T * val (d64 wTL)| ≤ V * (1 + 1 / 32) * (1 / 2 ^ 54) := by rw [abs_mul]; exact mul_le_mul at1 g1 (abs_nonneg _) (by positivity)
  have lh : |val l * val (d64 wTH)| ≤ V * (1 / 64) * (64 / 100) := by
    rw [abs_mul]; exact mul_le_mul (hl.trans (L1.trans (le_of_eq (by ring)))) h1 (abs_nonneg _) (by positivity)
  obtain ⟨fp, fe, ep, ee⟩ := mulE_wide b fT fh (q4.trans (by linarith only [at0, V0])) (by rw [z500]; linarith only [at1, V1, p5, Vp])
    (q4.trans (by linarith only [h0])) (by rw [z500]; exact h1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 500)))
    (by rw [z900]; linarith only [th, V1, p9, Vp])
  obtain ⟨fa, -, ea⟩ := op_mul fl fh (lh.trans (by linarith only [V1, p10, Vp]))
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t2 : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t3 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have ba := abs_le_of_sub ea
  obtain ⟨fw, ew⟩ := ma_wide b fT fg fa (tg.trans (by norm_num at p9 V1 Vp ⊢; linarith only [p9, V1, Vp]))
    (ba.trans (by norm_num [-abs_mul] at p9 V1 Vp t1 lh V0 ⊢; linarith only [p9, V1, Vp, t1, lh, V0]))
  have be := abs_le_of_sub ee
  have bw := abs_le_of_sub ew
  have w2 := abs_add_le (val T * val (d64 wTL)) (val (l * d64 wTH))
  have s2 := abs_add_le (val (mulE b T (d64 wTH) (T * d64 wTH))) (val (ma b T (d64 wTL) (l * d64 wTH)))
  rw [abs_sub_comm] at ep
  generalize (1 : ℝ) / 2 ^ 1000 = η₁ at *
  generalize (1 : ℝ) / 2 ^ 999 = η₂ at *
  generalize (1 : ℝ) / 2 ^ 998 = η₃ at *
  have sb : |val (mulE b T (d64 wTH) (T * d64 wTH)) + val (ma b T (d64 wTL) (l * d64 wTH))| ≤ V / 32 := by
    norm_num [-abs_mul] at *
    linarith only [s2, bw, be, w2, ba, ep, th, tg, lh, t1, t2, t3, V0]
  obtain ⟨fs, -, es⟩ := op_add fe fw (sb.trans (by linarith only [V1, p10, Vp]))
  have bs := abs_le_of_sub es
  have bp := abs_le_of_sub ep
  rw [abs_sub_comm] at ep
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have key := pi2_real k h1 g1 κ0 V0 h hl l0 l1 hd (η := 1 / 2 ^ 200) le_rfl (ee.trans (by linarith only [t2])) (ea.trans (by linarith only [t1]))
    (ew.trans (by linarith only [t3])) (es.trans (by linarith only [t0])) (ep.trans (by linarith only [t1])) rfl
  rw [← eY] at key
  have ps := abs_add_le (val (T * d64 wTH)) (val (mulE b T (d64 wTH) (T * d64 wTH) + ma b T (d64 wTL) (l * d64 wTH)))
  have bp' : |val (T * d64 wTH)| ≤ V := by
    have := abs_sub_abs_le_abs_sub (val (T * d64 wTH)) (val T * val (d64 wTH))
    norm_num [-abs_mul] at ep t1 this th ⊢; linarith only [ep, t1, this, th, V0]
  have f := add_fin fp fs ((ps.trans (show _ ≤ (2 : ℝ) ^ 1000 by
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num [-abs_mul] at bs sb t0 p10 V1 bp' ⊢; linarith only [bs, sb, bp', t0, p10, V1, Vp])).trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨f, ?_⟩
  show |val (T * d64 wTH + _) - Y| ≤ _
  rw [add_val f]
  refine faithful_rel (key.trans (le_of_eq ?_))
  rw [eY, abs_neg, abs_of_pos (mul_pos (by linarith only [κ0]) Vp)]

end Mathri.Special.BesselJ.F64
