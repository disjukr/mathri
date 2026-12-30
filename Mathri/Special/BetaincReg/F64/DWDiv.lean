/-
Quotients and square roots of the pairs of `Mathri.Special.BetaincReg.F64.DW`: `pDiv` and `pSqrt`, normalized (`pDivN`, `pSqrtN`).
-/
module

public import Mathri.Special.BetaincReg.F64.DWMul
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

set_option exponentiation.threshold 2000

variable {x y z : Binary64} {k j M : ℝ} {p q : Pair} {X Y : ℝ}

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- The quotient, normalized. -/
def pDivN (b : Bool) (p q : Pair) : Pair := pF2 (pDiv b p q).1 (pDiv b p q).2

/-- The root, normalized. -/
def pSqrtN (b : Bool) (p : Pair) : Pair := pF2 (pSqrt b p).1 (pSqrt b p).2

/-- `pDivN`. -/
def pDivNB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["Q", "r"]) (pDivC b (v# 3) (v# 2) (v# 1) (v# 0)) <| pF2C (v# 1) (v# 0)

@[inherit_doc pDivNB]
def pDivNC {Γ : List Ty} (b : Bool) (ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql"]) (nm b "dw_div") (pairInl b) (pDivNB b) (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))

theorem pDivNB_eval (b : Bool) (ph pl qh ql : Binary64) :
    (pDivNB b).evalP rwPool (.cons ql (.cons qh (.cons pl (.cons ph .nil)))) = tP (pDivN b (ph, pl) (qh, ql)) := by
  ir_eval [pDivNB, pDivC_eval, pF2C_eval]

theorem pDivNC_eval {Γ : List Ty} (b : Bool) (ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    (pDivNC b ph pl qh ql).evalP rwPool ρ =
      tP (pDivN b (ph.evalP rwPool ρ, pl.evalP rwPool ρ) (qh.evalP rwPool ρ, ql.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (pDivNB_eval b _ _ _ _)

/-- `pSqrtN`. -/
def pSqrtNB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["r", "t"]) (pSqrtC b (v# 1) (v# 0)) <| pF2C (v# 1) (v# 0)

@[inherit_doc pSqrtNB]
def pSqrtNC {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["ph", "pl"]) (nm b "dw_sqrt") (pairInl b) (pSqrtNB b) (.tcons ph (.tcons pl .tnil))

theorem pSqrtNB_eval (b : Bool) (ph pl : Binary64) :
    (pSqrtNB b).evalP rwPool (.cons pl (.cons ph .nil)) = tP (pSqrtN b (ph, pl)) := by
  ir_eval [pSqrtNB, pSqrtC_eval, pF2C_eval]

theorem pSqrtNC_eval {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) (ρ : Env Γ) :
    (pSqrtNC b ph pl).evalP rwPool ρ = tP (pSqrtN b (ph.evalP rwPool ρ, pl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (pSqrtNB_eval b _ _)

/-- The residual of a quotient or a root, in the wide range. -/
theorem res_wide (b : Bool) (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (x0 : 1 / 2 ^ 895 ≤ |val x|) (x1 : |val x| ≤ 2 ^ 895)
    (y0 : 1 / 2 ^ 895 ≤ |val y|) (y1 : |val y| ≤ 2 ^ 895) (z0 : 1 / 2 ^ 893 ≤ |val z|) (z1 : |val z| ≤ 2 ^ 893)
    (h : |val z - val x * val y| ≤ 3 / 2 ^ 53 * |val z|) :
    Fin64 (pRes b x y z) ∧ |val (pRes b x y z) - (val z - val x * val y)| ≤ 1 / 2 ^ 102 * |val z| := by
  have Z0 := abs_nonneg (val z)
  have B : (2 : ℝ) ^ 895 = 4 * 2 ^ 893 := by norm_num
  have B' : (2 : ℝ) ^ 893 * 64 ≤ 2 ^ 1000 := by norm_num
  have C : (1 : ℝ) / 2 ^ 893 = 4 * (1 / 2 ^ 895) := by norm_num
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 107 * |val z| := by linarith only [z0, (by norm_num : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 107 * (1 / 2 ^ 893))]
  have p1 := T ((abs_sub_comm _ _).trans_le h) (le_refl |val z|)
  rw [sub_add_cancel] at p1
  have p2 := T h (le_refl |val x * val y|)
  rw [sub_add_cancel] at p2
  cases b
  · obtain ⟨f1, f2, v2, e1⟩ := mulE_wide false fx fy x0 x1 y0 y1 (by linarith only [p2, z0, C, Z0]) (by linarith only [p1, z1, B, Z0])
    have a1 := T h ((abs_neg _).trans_le e1)
    rw [show val z - val x * val y + -(val (x * y) - val x * val y) = val z - val (x * y) by ring] at a1
    obtain ⟨f3, e3⟩ := sub_rel fz f1 (by linarith only [a1, p1, z1, B', Z0])
    have a3 := T e3 h
    rw [show val (z - x * y) - (val z - val (x * y)) + (val z - val x * val y) = val (z - x * y) - val (mulE false x y (x * y)) by rw [v2]; ring] at a3
    obtain ⟨f4, e4⟩ := sub_rel f3 f2 (by linarith only [a1, a3, p1, z1, B', Z0])
    refine ⟨f4, ?_⟩
    have a4 := T e4 e3
    refine le_trans (le_of_eq ?_) (a4.trans ?_)
    · show |val (z - x * y - mulE false x y (x * y)) - _| = _
      congr 1; rw [v2]; ring
    · linarith only [a1, a3, p1, Z0]
  · have v := val_neg fx
    have e : val (-x) * val y + val z = val z - val x * val y := by rw [v]; ring
    obtain ⟨f, e1⟩ := op_fma (neg_fin fx) fy fz (by rw [e]; linarith only [h, z1, B', Z0])
    rw [e] at e1
    exact ⟨f, e1.trans (by linarith only [h, ti, Z0])⟩

/-- The arithmetic of the quotient of the pairs themselves. -/
private theorem div_core {x x2 y y2 Q S L : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : |x2| ≤ |x| / 2 ^ 50) (h2 : |y2| ≤ |y| / 2 ^ 50)
    (hQ : |Q - x / y| ≤ 5 / 2 / 2 ^ 53 * |x / y|) (hS : |S - (x - Q * y + (-Q * y2 + x2))| ≤ 5 / 4 / 2 ^ 100 * |x|)
    (hL : |L - S / y| ≤ 5 / 2 / 2 ^ 53 * |S / y| + 1 / 2 ^ 108 * |x / y|) :
    |L| ≤ |Q| ∧ |Q + L - (x + x2) / (y + y2)| ≤ 5 / 2 ^ 100 * |x / y| ∧ |(x + x2) / (y + y2)| ≤ (1 + 1 / 2 ^ 48) * |x / y| := by
  have x0 := abs_pos.2 hx
  have y0 := abs_pos.2 hy
  have hd : y + y2 ≠ 0 := by
    intro h
    have : |y| = |y2| := by rw [show y = -y2 by linarith only [h], abs_neg]
    linarith only [this, h2, y0]
  obtain ⟨z, hz⟩ : ∃ z, z = x / y := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (x + x2) / (y + y2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = y2 / y := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = x2 / y := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (S - (x - Q * y + (-Q * y2 + x2))) / y := ⟨_, rfl⟩
  have g1 : |g| ≤ 1 / 2 ^ 50 := by rw [hg, abs_div, div_le_iff₀ y0]; linarith only [h2]
  have c1 : |c| ≤ 1 / 2 ^ 50 * |z| := by
    rw [hc, hz, abs_div, abs_div, div_le_iff₀ y0, mul_assoc, div_mul_cancel₀ _ y0.ne']; linarith only [h1]
  have e1 : |e| ≤ 5 / 4 / 2 ^ 100 * |z| := by
    rw [he, hz, abs_div, abs_div, div_le_iff₀ y0, mul_assoc, div_mul_cancel₀ _ y0.ne']; exact hS
  have r1 : w * (1 + g) = z + c := by rw [hw, hg, hz, hc]; field_simp
  have r2 : S / y = z - Q - Q * g + c + e := by rw [hg, hz, hc, he]; field_simp; ring
  rw [← hz] at hQ hL ⊢
  rw [← hw]
  have z0 := abs_nonneg z
  have w1 : |w| ≤ (1 + 1 / 2 ^ 48) * |z| := by
    have h := T (T (le_refl |z|) c1) ((abs_neg _).trans_le (P (le_refl |w|) g1))
    rw [show z + c + -(w * g) = w by linarith only [r1]] at h
    linarith only [h, z0, abs_nonneg w]
  have d1 : |w - Q| ≤ 21 / 8 / 2 ^ 50 * |z| := by
    have h := T (T ((abs_neg _).trans_le hQ) c1) ((abs_neg _).trans_le (P w1 g1))
    rw [show -(Q - z) + c + -(w * g) = w - Q by linarith only [r1]] at h
    linarith only [h, z0]
  have k1 : |Q + S / y - w| ≤ 4 / 2 ^ 100 * |z| := by
    have h := T (P d1 g1) e1
    rw [show (w - Q) * g + e = Q + S / y - w by rw [r2]; linarith only [r1]] at h
    linarith only [h, z0]
  have k2 : |S / y| ≤ 11 / 4 / 2 ^ 50 * |z| := by
    have h := T k1 d1
    rw [show Q + S / y - w + (w - Q) = S / y by ring] at h
    linarith only [h, z0]
  refine ⟨?_, ?_, w1⟩
  · have h := T hL (le_refl |S / y|)
    rw [sub_add_cancel] at h
    have h' := abs_sub_abs_le_abs_sub z Q
    rw [abs_sub_comm] at h'
    linarith only [h, h', hQ, k2, z0]
  · have h := T hL k1
    rw [show L - S / y + (Q + S / y - w) = Q + L - w by ring] at h
    linarith only [h, k2, z0]

/-- A quotient of approximations. -/
private theorem quo_err {x y : ℝ} (hY : Y ≠ 0) (hy : y ≠ 0) (k0 : 0 ≤ k) (j0 : 0 ≤ j) (hk : k ≤ 2 ^ 40) (hj : j ≤ 2 ^ 40)
    (hx : |x - X| ≤ k / 2 ^ 100 * |X|) (h : |y - Y| ≤ j / 2 ^ 100 * |Y|) :
    |x / y - X / Y| ≤ (k + j + 1 / 2 ^ 10) / 2 ^ 100 * |X / Y| := by
  have Y0 := abs_pos.2 hY
  obtain ⟨g, hg⟩ : ∃ g, g = (y - Y) / Y := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (x - X) / Y := ⟨_, rfl⟩
  have g1 : |g| ≤ j / 2 ^ 100 := by rw [hg, abs_div, div_le_iff₀ Y0]; exact h
  have g2 : |g| ≤ 1 / 2 ^ 60 := g1.trans (by rw [div_le_iff₀ (by positivity)]; norm_num at hj ⊢; exact hj)
  have c1 : |c| ≤ k / 2 ^ 100 * |X / Y| := by
    rw [hc, abs_div, abs_div, div_le_iff₀ Y0, mul_assoc, div_mul_cancel₀ _ Y0.ne']; exact hx
  obtain ⟨d, hd⟩ : ∃ d, d = x / y - X / Y := ⟨_, rfl⟩
  have r : d = c + -(X / Y * g) + -(d * g) := by rw [hd, hg, hc]; field_simp; ring
  have Z0 := abs_nonneg (X / Y)
  have h1 := T (T c1 ((abs_neg _).trans_le (P (le_refl |X / Y|) g1))) ((abs_neg _).trans_le (P (le_refl |d|) g2))
  rw [← r] at h1
  rw [← hd]
  have k1 : k * |X / Y| ≤ 2 ^ 40 * |X / Y| := by gcongr
  have j1 : j * |X / Y| ≤ 2 ^ 40 * |X / Y| := by gcongr
  rw [show k / 2 ^ 100 * |X / Y| + |X / Y| * (j / 2 ^ 100) = 1 / 2 ^ 100 * (k * |X / Y| + j * |X / Y|) by ring] at h1
  rw [show (k + j + 1 / 2 ^ 10) / 2 ^ 100 * |X / Y| = 1 / 2 ^ 100 * (k * |X / Y| + j * |X / Y|) + 1 / 2 ^ 110 * |X / Y| by ring]
  have K0 : 0 ≤ k * |X / Y| + j * |X / Y| := by positivity
  linarith only [h1, k1, j1, Z0, K0, abs_nonneg d]

/-- **The quotient.** -/
theorem Dw.div (b : Bool) (hp : Dw k p X) (hq : Dw j q Y) (hk : k ≤ 2 ^ 40) (hj : j ≤ 2 ^ 40) (k0 : 0 ≤ k) (j0 : 0 ≤ j) (rX : Rg X) (rY : Rg Y)
    (rXY : Rg (X / Y)) : Dw (k + j + 6) (pDivN b p q) (X / Y) ∧ Nm (pDivN b p q) := by
  obtain ⟨x0, x1⟩ := Dw.wide hp hk rX
  obtain ⟨y0, y1⟩ := Dw.wide hq hj rY
  obtain ⟨hx1, hx2, -⟩ := Dw.head hp hk
  obtain ⟨hy1, hy2, -⟩ := Dw.head hq hj
  have px : 0 < |val p.1| := lt_of_lt_of_le (by positivity) x0
  have py : 0 < |val q.1| := lt_of_lt_of_le (by positivity) y0
  have X0 := rX.pos
  have Y0 := rY.pos
  have Z0 := rXY.pos
  have zu : |val p.1 / val q.1| ≤ (1 + 1 / 2 ^ 47) * |X / Y| := by
    rw [abs_div, abs_div, div_le_iff₀ py, mul_assoc, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ Y0]
    have := mul_le_mul hx1 hy2 Y0.le (by positivity)
    have h := mul_pos X0 py
    linarith only [this, h]
  have zl : |X / Y| ≤ 2 * |val p.1 / val q.1| := by
    rw [abs_div, abs_div, div_le_iff₀ Y0, mul_assoc, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ py]
    have := mul_le_mul hx2 hy1 py.le (by positivity)
    have h := mul_pos px Y0
    linarith only [this, h]
  have z0 : 1 / 2 ^ 891 ≤ |val p.1 / val q.1| := by linarith only [zl, rXY.lo, (by norm_num : (1 : ℝ) / 2 ^ 890 = 2 * (1 / 2 ^ 891))]
  have z1 : |val p.1 / val q.1| ≤ 2 ^ 891 := by linarith only [zu, rXY.hi, Z0, (by norm_num : (2 : ℝ) ^ 891 = 2 * 2 ^ 890)]
  have hx := abs_pos.1 px
  have hy := abs_pos.1 py
  obtain ⟨z, hz⟩ : ∃ z, z = val p.1 / val q.1 := ⟨_, rfl⟩
  rw [← hz] at z0 z1 zu zl
  have zp : 0 < |z| := lt_of_lt_of_le (by positivity) z0
  -- the reciprocal
  obtain ⟨fo, vo⟩ := dq_one_ok
  have hv : |1 / val q.1| = 1 / |val q.1| := by rw [abs_div, abs_one]
  have v0 : 1 / 2 ^ 893 ≤ |1 / val q.1| := by rw [hv]; exact one_div_le_one_div_of_le py y1
  have v1 : |1 / val q.1| ≤ 2 ^ 893 := by
    rw [hv, div_le_iff₀ py]; linarith only [y0, (by norm_num : (2 : ℝ) ^ 893 * (1 / 2 ^ 893) = 1)]
  obtain ⟨fi, ei⟩ := op_quo fo hq.fh hy (by rw [vo]; exact v1.trans (by norm_num))
  rw [vo] at ei
  replace ei : |val (d64 0x3ff0000000000000 / q.1) - 1 / val q.1| ≤ 9 / 8 / 2 ^ 53 * |1 / val q.1| := by
    linarith only [ei, v0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 893)), abs_nonneg (1 / val q.1)]
  set i := d64 0x3ff0000000000000 / q.1 with hi
  have mi : ∀ s : ℝ, |s * val i - s / val q.1| ≤ 9 / 8 / 2 ^ 53 * |s / val q.1| := fun s => by
    have h := P (le_refl |s|) ei
    rw [show s * (val i - 1 / val q.1) = s * val i - s / val q.1 by ring] at h
    refine h.trans (le_of_eq ?_)
    rw [show s / val q.1 = s * (1 / val q.1) by ring, abs_mul]; ring
  have xi := mi (val p.1)
  rw [← hz] at xi
  have xi1 := T xi (le_refl |z|)
  rw [sub_add_cancel] at xi1
  have B : (2 : ℝ) ^ 893 * 64 ≤ 2 ^ 1000 := by norm_num
  have B1 : (2 : ℝ) ^ 893 = 4 * 2 ^ 891 := by norm_num
  have B2 : (1 : ℝ) / 2 ^ 891 = 16 * (1 / 2 ^ 895) := by norm_num
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 105 * |z| := by linarith only [z0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 105 * (1 / 2 ^ 891))]
  have tx : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 105 * |val p.1| := by linarith only [x0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 105 * (1 / 2 ^ 893))]
  obtain ⟨fQ, -, eQ⟩ := op_mul hp.fh fi (by linarith only [xi1, z1, B, B1, zp])
  have hQ := T eQ xi
  rw [sub_add_sub_cancel] at hQ
  replace hQ : |val (p.1 * i) - z| ≤ 5 / 2 / 2 ^ 53 * |z| := by linarith only [hQ, xi1, ti, zp]
  set Q := p.1 * i with hQd
  have Q1 := T hQ (le_refl |z|)
  rw [sub_add_cancel] at Q1
  have Q2 := T ((abs_sub_comm _ _).trans_le hQ) (le_refl |val Q|)
  rw [sub_add_cancel] at Q2
  have zy : |z| * |val q.1| = |val p.1| := by rw [hz, abs_div, div_mul_cancel₀ _ py.ne']
  -- the residual
  have eR : |val p.1 - val Q * val q.1| ≤ 3 / 2 ^ 53 * |val p.1| := by
    have h := P hQ (le_refl |val q.1|)
    rw [mul_assoc, zy, show (val Q - z) * val q.1 = -(val p.1 - val Q * val q.1) by rw [hz]; field_simp; ring, abs_neg] at h
    linarith only [h, px]
  obtain ⟨fR, hR⟩ := res_wide b fQ hq.fh hp.fh (by linarith only [Q2, z0, B2, zp]) (by linarith only [Q1, z1, B1, zp, (by norm_num : (2 : ℝ) ^ 893 ≤ 2 ^ 895)])
    (lo895 y0) (hi895 y1) x0 x1 eR
  have hQy : |val (-Q) * val q.2| ≤ (1 + 1 / 2 ^ 50) / 2 ^ 50 * |val p.1| := by
    have h := P (Q1.trans (show _ ≤ (1 + 1 / 2 ^ 50) * |z| by linarith only [zp])) hq.sh
    rw [show (1 + 1 / 2 ^ 50) * |z| * (|val q.1| / 2 ^ 50) = (1 + 1 / 2 ^ 50) / 2 ^ 50 * (|z| * |val q.1|) by ring, zy] at h
    rwa [val_neg fQ, neg_mul, abs_neg]
  have hx2' : |val p.2| ≤ (1 + 1 / 2 ^ 50) / 2 ^ 50 * |val p.1| := hp.sh.trans (by linarith only [px])
  obtain ⟨fW, hW⟩ := pFm_wide b (neg_fin fQ) hq.fl hp.fl hQy hx2' (by linarith only [x1, px, (by norm_num : (2 : ℝ) ^ 893 ≤ 2 ^ 990)])
  rw [val_neg fQ] at hW hQy
  have h1 := T hR eR
  rw [sub_add_cancel] at h1
  have h2 := T hW (T hQy hx2')
  rw [sub_add_cancel] at h2
  have h3 := T h1 h2
  obtain ⟨fS, -, -, eS⟩ := add_rel fR fW (h3.trans (by linarith only [x1, B, tx, px]))
  have hS := T eS (T hR hW)
  set S := pRes b Q q.1 p.1 + pFm b (-Q) q.2 p.2 with hSd
  replace hS : |val S - (val p.1 - val Q * val q.1 + (-val Q * val q.2 + val p.2))| ≤ 5 / 4 / 2 ^ 100 * |val p.1| := by
    refine le_trans (le_of_eq ?_) (hS.trans ?_)
    · congr 1; ring
    · linarith only [h3, tx, px]
  -- the last product
  have hS1 : |val S| ≤ 1 / 2 ^ 48 * |val p.1| := by
    have h := T eS h3
    rw [sub_add_cancel] at h
    linarith only [h, h3, tx, px]
  have hS2 : |val S / val q.1| ≤ |z| := by
    rw [abs_div, div_le_iff₀ py, zy]; linarith only [hS1, px]
  have si := mi (val S)
  have si1 := T si (le_refl |val S / val q.1|)
  rw [sub_add_cancel] at si1
  obtain ⟨fL, -, eL⟩ := op_mul fS fi (by linarith only [si1, hS2, z1, B, B1, zp])
  have hL := T eL si
  rw [sub_add_sub_cancel] at hL
  rw [hz] at hQ
  obtain ⟨g1, g2, g3⟩ := div_core hx hy hp.sh hq.sh hQ hS (L := val (S * i)) (by
    rw [← hz]
    refine hL.trans ?_
    linarith only [si1, zp, abs_nonneg (val S / val q.1), z0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 109 * (1 / 2 ^ 891))])
  rw [← hz] at g2
  obtain ⟨f1, f2, e1, n1, -⟩ := f2_ord fQ fL (by linarith only [Q1, z1, B1, zp, (by norm_num : (2 : ℝ) ^ 893 ≤ 2 ^ 995)]) g1
  refine ⟨⟨f1, f2, ?_, ?_⟩, n1⟩
  · exact Nm.sh (p := pDivN b p q) n1
  · have hd : val q.1 + val q.2 ≠ 0 := fun h => by
      have : |val q.1| = |val q.2| := by rw [show val q.1 = -val q.2 by linarith only [h], abs_neg]
      linarith only [this, hq.sh, py]
    have h := T g2 (quo_err rY.ne hd k0 j0 hk hj hp.err hq.err)
    rw [sub_add_sub_cancel, ← e1] at h
    refine h.trans ?_
    rw [show (k + j + 6) / 2 ^ 100 * |X / Y| = (k + j + 1 / 2 ^ 10) / 2 ^ 100 * |X / Y| + (6 - 1 / 2 ^ 10) / 2 ^ 100 * |X / Y| by ring]
    linarith only [zu, Z0]

/-- The arithmetic of the root: `r` near the root of `x`, `w` that of `x + x2`. -/
private theorem root_core {x x2 r w S L : ℝ} (r0 : 0 < r) (w0 : 0 ≤ w) (hw : w * w = x + x2) (h1 : |x2| ≤ x / 2 ^ 50)
    (hr : |x - r * r| ≤ 3 / 2 ^ 53 * x) (hS : |S - (x - r * r + x2)| ≤ 5 / 8 / 2 ^ 100 * x)
    (hL : |L - S * (1 / 2 / r)| ≤ 5 / 2 / 2 ^ 53 * |S * (1 / 2 / r)| + 1 / 2 ^ 110 * r) :
    |L| ≤ r ∧ |r + L - w| ≤ 1 / 2 ^ 100 * r ∧ r ≤ (1 + 1 / 2 ^ 47) * w := by
  have x0 : 0 ≤ x := by have := (abs_nonneg _).trans h1; linarith only [this]
  have h1' := abs_le.1 h1
  have hr' := abs_le.1 hr
  have xr : x ≤ (1 + 1 / 2 ^ 50) * (r * r) := by linarith only [hr'.2, x0]
  have wl : (1 - 1 / 2 ^ 48) * r ≤ w := by
    refine nonneg_le_nonneg_of_sq_le_sq w0 ?_
    rw [hw, show (1 - 1 / 2 ^ 48) * r * ((1 - 1 / 2 ^ 48) * r) = (1 - 1 / 2 ^ 48) * (1 - 1 / 2 ^ 48) * (r * r) by ring]
    linarith only [h1'.1, hr'.1, x0, mul_pos r0 r0, xr]
  have D : |x - r * r + x2| ≤ 3 / 2 / 2 ^ 50 * (r * r) := (T hr h1).trans (by linarith only [xr, mul_pos r0 r0])
  obtain ⟨d, hd⟩ : ∃ d, d = w - r := ⟨_, rfl⟩
  have e1 : d * (w + r) = x - r * r + x2 := by rw [hd]; linarith only [hw]
  have d1 : |d| ≤ 7 / 8 / 2 ^ 50 * r := by
    rw [← e1, abs_mul, abs_of_pos (by linarith only [r0, w0] : 0 < w + r)] at D
    have h := mul_le_mul_of_nonneg_left (show 15 / 8 * r ≤ w + r by linarith only [wl, r0]) (abs_nonneg d)
    have h2 : |d| * r ≤ 7 / 8 / 2 ^ 50 * r * r := by linarith only [h, D, mul_pos r0 r0]
    exact le_of_mul_le_mul_right h2 r0
  obtain ⟨e, he⟩ : ∃ e, e = (S - (x - r * r + x2)) * (1 / 2 / r) := ⟨_, rfl⟩
  have hv : |1 / 2 / r| = 1 / 2 / r := abs_of_pos (by positivity)
  have e2 : |e| ≤ 21 / 64 / 2 ^ 100 * r := by
    have h := mul_le_mul_of_nonneg_right hS (show (0 : ℝ) ≤ 1 / 2 / r by positivity)
    rw [he, abs_mul, hv]
    refine h.trans ?_
    rw [mul_div_assoc', div_le_iff₀ r0]
    linarith only [xr, mul_pos r0 r0]
  have e3 : S * (1 / 2 / r) = d + d * d * (1 / 2 / r) + e := by
    rw [he, ← e1, hd]; field_simp; ring
  have e4 : |d * d * (1 / 2 / r)| ≤ 25 / 64 / 2 ^ 100 * r := by
    have h := mul_le_mul_of_nonneg_right (P d1 d1) (show (0 : ℝ) ≤ 1 / 2 / r by positivity)
    rw [abs_mul, hv]
    refine h.trans (le_of_eq_of_le (b := 49 / 128 / 2 ^ 100 * r) (by field_simp; norm_num) ?_)
    linarith only [r0]
  have k1 := T (T d1 e4) e2
  rw [← e3] at k1
  have k2 := T hL (T e4 e2)
  rw [show L - S * (1 / 2 / r) + (d * d * (1 / 2 / r) + e) = r + L - w by rw [e3, hd]; ring] at k2
  have k3 := T hL (le_refl |S * (1 / 2 / r)|)
  rw [sub_add_cancel] at k3
  exact ⟨by linarith only [k3, k1, r0], by linarith only [k2, k1, r0], by linarith only [wl, r0, w0]⟩

/-- **The square root.** -/
theorem Dw.sqrt (b : Bool) (hp : Dw k p X) (hk : k ≤ 2 ^ 40) (rX : Rg X) (hX : 0 < X) :
    Dw (k / 2 + 2) (pSqrtN b p) (Real.sqrt X) ∧ Nm (pSqrtN b p) := by
  obtain ⟨x0, x1⟩ := Dw.wide hp hk rX
  obtain ⟨-, -, hx3⟩ := Dw.head hp hk
  have err := hp.err
  have px : 0 < val p.1 := by
    have := (abs_le.1 hx3).1
    rw [abs_of_pos hX] at this
    linarith only [this, hX]
  have sh := hp.sh
  rw [abs_of_pos px] at x0 x1 sh
  have q0 := Real.sqrt_pos.2 px
  have hq := Real.mul_self_sqrt px.le
  have q1 : √(val p.1) ≤ 2 ^ 447 := by
    rw [Real.sqrt_le_left (by positivity), ← pow_mul]; exact x1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have q2 : 1 / 2 ^ 447 ≤ √(val p.1) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) x0)
  have fr := sqrt_fin hp.fh px.le
  have er : |val (ExecFloat.Binary.sqrt p.1) - √(val p.1)| ≤ 9 / 8 / 2 ^ 53 * √(val p.1) := by
    rw [sqrt_val hp.fh px.le]
    have := rerr √(val p.1)
    rw [abs_of_pos q0] at this
    linarith only [this, q2, q0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 447))]
  set r := ExecFloat.Binary.sqrt p.1 with hr
  have er' := abs_le.1 er
  have r0 : 0 < val r := by linarith only [er'.1, q0]
  have r1 : val r ≤ 2 ^ 448 := by linarith only [er'.2, q1, q0, (by norm_num : (2 : ℝ) ^ 448 = 2 * 2 ^ 447)]
  have r2 : 1 / 2 ^ 448 ≤ val r := by linarith only [er'.1, q2, q0, (by norm_num : (1 : ℝ) / 2 ^ 448 = 1 / 2 ^ 447 / 2)]
  -- the residual
  have eR : |val p.1 - val r * val r| ≤ 3 / 2 ^ 53 * val p.1 := by
    rw [show val p.1 - val r * val r = -((val r - √(val p.1)) * (val r + √(val p.1))) by linear_combination -hq, abs_neg]
    refine (P er (show |val r + √(val p.1)| ≤ (2 + 1 / 2 ^ 40) * √(val p.1) by
      rw [abs_of_pos (by positivity)]; linarith only [er'.2, q0])).trans ?_
    rw [show 9 / 8 / 2 ^ 53 * √(val p.1) * ((2 + 1 / 2 ^ 40) * √(val p.1)) = 9 / 8 / 2 ^ 53 * (2 + 1 / 2 ^ 40) * (√(val p.1) * √(val p.1)) by ring, hq]
    exact mul_le_mul_of_nonneg_right (by norm_num) px.le
  have r3 : 1 / 2 ^ 895 ≤ |val r| := by rw [abs_of_pos r0]; exact le_trans (by norm_num) r2
  have r4 : |val r| ≤ 2 ^ 895 := by rw [abs_of_pos r0]; exact r1.trans (by norm_num)
  obtain ⟨fR, hR⟩ := res_wide b fr fr hp.fh r3 r4 r3 r4 (by rw [abs_of_pos px]; exact x0) (by rw [abs_of_pos px]; exact x1) (by rw [abs_of_pos px]; exact eR)
  rw [abs_of_pos px] at hR
  have h1 := T (T hR eR) sh
  rw [sub_add_cancel] at h1
  have B : (2 : ℝ) ^ 893 * 64 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨fS, -, -, eS⟩ := add_rel fR hp.fl (h1.trans (by linarith only [x1, B, px]))
  have hS := T eS hR
  have hS1 := T eS h1
  rw [sub_add_cancel] at hS1
  set S := pRes b r r p.1 + p.2 with hSd
  replace hS : |val S - (val p.1 - val r * val r + val p.2)| ≤ 5 / 8 / 2 ^ 100 * val p.1 := by
    refine le_trans (le_of_eq ?_) (hS.trans ?_)
    · congr 1; ring
    · linarith only [h1, px]
  -- half the reciprocal, and the product
  obtain ⟨fh, vh⟩ := dq_half_ok
  have h2r : 0 < 1 / 2 / val r := by positivity
  have h3r : 1 / 2 / val r ≤ 2 ^ 448 := by
    rw [div_le_iff₀ r0]; linarith only [r2, (by norm_num : (2 : ℝ) ^ 448 * (1 / 2 ^ 448) = 1)]
  have h4r : 1 / 2 ^ 449 ≤ 1 / 2 / val r := by
    rw [le_div_iff₀ r0]; linarith only [r1, (by norm_num : (1 : ℝ) / 2 ^ 449 * 2 ^ 448 = 1 / 2)]
  obtain ⟨fd, ed⟩ := op_quo fh fr r0.ne' (by rw [vh, abs_of_pos h2r]; exact h3r.trans (by norm_num))
  rw [vh, abs_of_pos h2r] at ed
  set h := d64 0x3fe0000000000000 / r with hh
  have hd : |val h - 1 / 2 / val r| ≤ 9 / 8 / 2 ^ 53 * (1 / 2 / val r) := by
    linarith only [ed, h4r, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 8 / 2 ^ 53 * (1 / 2 ^ 449))]
  have si : |val S * val h - val S * (1 / 2 / val r)| ≤ 9 / 8 / 2 ^ 53 * |val S * (1 / 2 / val r)| := by
    have := P (le_refl |val S|) hd
    rw [mul_sub] at this
    refine this.trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos h2r]; ring
  have s2 : |val S * (1 / 2 / val r)| ≤ val r := by
    rw [abs_mul, abs_of_pos h2r, mul_div_assoc', div_le_iff₀ r0]
    linarith only [hS1, h1, (abs_le.1 eR).2, px]
  have si1 := T si (le_refl |val S * (1 / 2 / val r)|)
  rw [sub_add_cancel] at si1
  obtain ⟨fL, -, eL⟩ := op_mul fS fd (by linarith only [si1, s2, r1, r0, (by norm_num : (2 : ℝ) ^ 448 * 8 ≤ 2 ^ 1000)])
  have hL := T eL si
  rw [sub_add_sub_cancel] at hL
  have w0 : 0 ≤ val p.1 + val p.2 := by linarith only [(abs_le.1 sh).1, px]
  obtain ⟨g1, g2, g3⟩ := root_core r0 (Real.sqrt_nonneg _) (Real.mul_self_sqrt w0) sh eR hS (L := val (S * h)) (by
    refine hL.trans ?_
    linarith only [si1, r2, r0, abs_nonneg (val S * (1 / 2 / val r)), (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 110 * (1 / 2 ^ 448))])
  obtain ⟨f1, f2, e1, n1, -⟩ := f2_ord fr fL (by rw [abs_of_pos r0]; exact r1.trans (by norm_num)) (by rw [abs_of_pos r0]; exact g1)
  refine ⟨⟨f1, f2, ?_, ?_⟩, n1⟩
  · exact Nm.sh (p := pSqrtN b p) n1
  · -- the root of the value
    have t0 := Real.sqrt_pos.2 hX
    have ht := Real.mul_self_sqrt hX.le
    have w1 := Real.sqrt_nonneg (val p.1 + val p.2)
    have hw := Real.mul_self_sqrt w0
    rw [abs_of_pos hX] at err
    have k1 : k * X ≤ 2 ^ 40 * X := mul_le_mul_of_nonneg_right hk hX.le
    set w := √(val p.1 + val p.2)
    set t := √X
    have wt : (1 - 1 / 2 ^ 59) * t ≤ w := by
      refine nonneg_le_nonneg_of_sq_le_sq w1 ?_
      rw [hw, show (1 - 1 / 2 ^ 59) * t * ((1 - 1 / 2 ^ 59) * t) = (1 - 1 / 2 ^ 59) * (1 - 1 / 2 ^ 59) * (t * t) by ring, ht]
      linarith only [(abs_le.1 err).1, k1, hX]
    have d1 : |w - t| ≤ (k / 2 + 1 / 2 ^ 10) / 2 ^ 100 * t := by
      have e : (w - t) * (w + t) = val p.1 + val p.2 - X := by linear_combination hw - ht
      have a := err
      rw [← e, abs_mul, abs_of_pos (by linarith only [w1, t0] : 0 < w + t)] at a
      have b := mul_le_mul_of_nonneg_left (show (2 - 1 / 2 ^ 59) * t ≤ w + t by linarith only [wt]) (abs_nonneg (w - t))
      rw [← ht] at a k1
      have c : |w - t| * t ≤ (k / 2 + 1 / 2 ^ 10) / 2 ^ 100 * t * t := by linarith only [a, b, k1, mul_pos t0 t0]
      exact le_of_mul_le_mul_right c t0
    have h := T g2 d1
    rw [sub_add_sub_cancel, ← e1] at h
    refine h.trans ?_
    have wu : w ≤ (1 + 1 / 2 ^ 50) * t := by
      have : k / 2 ^ 100 * t ≤ 1 / 2 ^ 60 * t := by have := small_k hk t; rwa [abs_of_pos t0] at this
      linarith only [(abs_le.1 d1).2, this, t0]
    rw [abs_of_pos t0, show (k / 2 + 2) / 2 ^ 100 * t = (k / 2 + 1 / 2 ^ 10) / 2 ^ 100 * t + (2 - 1 / 2 ^ 10) / 2 ^ 100 * t by ring]
    linarith only [g3, wu, t0]

end Mathri.Special.BetaincReg.F64
