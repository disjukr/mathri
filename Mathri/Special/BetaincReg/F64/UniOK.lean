/-
The uniform form of `I_x(a, b)` for `a, b ≥ 32` and `-3/20 ≤ w ≤ 0`, with the tables of `Mathri.Special.BetaincReg.F64.UniData`, within
`2^-52` of its value (`uni_near`): the chain of `Mathri.Special.BetaincReg.F64.UniChain` over the cells

    A (-3/10, 0], B (-2/5, -3/10], C (-3/5, -2/5], D (-3/4, -3/5], E (-6/7, -3/4],

from `C` on with one table for `m ≥ -1/2` and one for `m ≤ -1/2`.
-/
module

public import Mathri.Special.BetaincReg.F64.UniChain
public import Mathri.Special.BetaincReg.F64.UniCheck
public import Mathri.Special.BetaincReg.F64.UniData
import Mathri.Special.BetaincReg.F64.UniG
import Mathri.Special.BetaincReg.F64.Cert.UniGn
import Mathri.Special.BetaincReg.F64.Cert.UniGp
import Mathri.Special.BetaincReg.F64.Cert.UniS0EM
import Mathri.Special.BetaincReg.F64.Cert.UniS0EP
import Mathri.Special.BetaincReg.F64.Cert.UniSAn
import Mathri.Special.BetaincReg.F64.Cert.UniSAp
import Mathri.Special.BetaincReg.F64.Cert.UniSBn
import Mathri.Special.BetaincReg.F64.Cert.UniSBp
import Mathri.Special.BetaincReg.F64.Cert.UniSCMs
import Mathri.Special.BetaincReg.F64.Cert.UniSCMt
import Mathri.Special.BetaincReg.F64.Cert.UniSCPp
import Mathri.Special.BetaincReg.F64.Cert.UniSCPq
import Mathri.Special.BetaincReg.F64.Cert.UniSDMs
import Mathri.Special.BetaincReg.F64.Cert.UniSDMt
import Mathri.Special.BetaincReg.F64.Cert.UniSDPp
import Mathri.Special.BetaincReg.F64.Cert.UniSDPq
import Mathri.Special.BetaincReg.F64.Cert.UniSEMr
import Mathri.Special.BetaincReg.F64.Cert.UniSEPh
import Mathri.Special.BetaincReg.F64.Cert.UniSJABn
import Mathri.Special.BetaincReg.F64.Cert.UniSJABp
import Mathri.Special.BetaincReg.F64.Cert.UniSJBCMr
import Mathri.Special.BetaincReg.F64.Cert.UniSJBCPh
import Mathri.Special.BetaincReg.F64.Cert.UniSJCDMr
import Mathri.Special.BetaincReg.F64.Cert.UniSJCDPh
import Mathri.Special.BetaincReg.F64.Cert.UniSJDEMr
import Mathri.Special.BetaincReg.F64.Cert.UniSJDEPh
import Mathri.Special.BetaincReg.F64.Cert.UniYAn
import Mathri.Special.BetaincReg.F64.Cert.UniYAp
import Mathri.Special.BetaincReg.F64.Cert.UniYBn
import Mathri.Special.BetaincReg.F64.Cert.UniYBp
import Mathri.Special.BetaincReg.F64.Cert.UniYCMr
import Mathri.Special.BetaincReg.F64.Cert.UniYCPh
import Mathri.Special.BetaincReg.F64.Cert.UniYDMr
import Mathri.Special.BetaincReg.F64.Cert.UniYDPh
import Mathri.Special.BetaincReg.F64.Cert.UniYEMr
import Mathri.Special.BetaincReg.F64.Cert.UniYEPh
import Mathri.Special.BetaincReg.F64.Cert.UniYJABn
import Mathri.Special.BetaincReg.F64.Cert.UniYJABp
import Mathri.Special.BetaincReg.F64.Cert.UniYJBCMs
import Mathri.Special.BetaincReg.F64.Cert.UniYJBCMt
import Mathri.Special.BetaincReg.F64.Cert.UniYJBCPp
import Mathri.Special.BetaincReg.F64.Cert.UniYJBCPq
import Mathri.Special.BetaincReg.F64.Cert.UniYJCDMs
import Mathri.Special.BetaincReg.F64.Cert.UniYJCDMt
import Mathri.Special.BetaincReg.F64.Cert.UniYJCDPp
import Mathri.Special.BetaincReg.F64.Cert.UniYJCDPq
import Mathri.Special.BetaincReg.F64.Cert.UniYJDEMs
import Mathri.Special.BetaincReg.F64.Cert.UniYJDEMt
import Mathri.Special.BetaincReg.F64.Cert.UniYJDEPp
import Mathri.Special.BetaincReg.F64.Cert.UniYJDEPq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Set

private def z1 : Iv := ⟨0, 0, 1, 0⟩

private theorem in_z : z1.In 0 := by simpa [z1] using Iv.in_pt 0 (q := 1) one_pos

private theorem yT_c (Y : List (List ℤ)) (m t : ℝ) : ContinuousAt (fun w => yT Y w m) t := by
  obtain ⟨_, _, _, h⟩ := t2_ok (b := ⟨1, 1, 1, z1, z1, z1⟩) dx_ok dy_ok Y
  exact ((h t m 0).div_const _).continuousAt

private theorem sT_c (S : List (List (List ℤ))) (c m t : ℝ) : ContinuousAt (fun w => sT S c w m) t := by
  obtain ⟨_, _, _, h⟩ := t3_ok (b := ⟨1, 1, 1, z1, z1, z1⟩) dz_ok dx_ok dy_ok S
  exact ((h t m c).div_const _).continuousAt

/-- `y` solves its equation on a cell. -/
private def YC (Y : List (List ℤ)) (e : ℕ) (m w0 w1 : ℝ) : Prop := ∀ t, w0 < t → t ≤ w1 → ∃ y', HasDerivAt (fun w => yT Y w m) y' t ∧
  |(yT Y t m - t * y') * ((1 - t * m) * (1 - t * t)) - yT Y t m ^ 3| ≤ yT Y t m ^ 3 * (1 / 2 ^ e) ∧ 0 < yT Y t m ∧ yT Y t m ≤ 3 * (1 - t * m)

/-- `S` solves its equation on a cell. -/
private def SC (S : List (List (List ℤ))) (Y : List (List ℤ)) (e : ℕ) (c m w0 w1 : ℝ) : Prop := ∀ t, w0 < t → t ≤ w1 →
  ∃ s', HasDerivAt (fun w => sT S c w m) s' t ∧
    |2 * yT gA c m * (1 - t * m) - 2 * yT Y t m + (4 * (t * sT S c t m) - c * ((1 - t * m) * (1 - t * t) * s'))| ≤
      2 * yT gA c m * (1 - t * m) * (1 / 2 ^ e)

private theorem yc {Y : List (List ℤ)} {e T W D E : ℕ} {l h q g l' h' q' g' : ℤ} {Z : Iv}
    (k : yBox Y e T ⟨W, D, E, ⟨l, h, q, g⟩, ⟨l', h', q', g'⟩, Z⟩ = true) (hW : 0 < W) (hq : 0 < q) (hg : 0 < g) (hZ : Z = z1)
    {m w0 w1 : ℝ} (hm : (⟨l', h', q', g'⟩ : Iv).In m) (h0 : (h : ℝ) ≤ w0 * g) (h1 : w1 * q ≤ l) : YC Y e m w0 w1 := fun t t0 t1 => by
  subst hZ
  exact yBox_spec k hW (Iv.in_down hq hg ((mul_le_mul_of_nonneg_right t1 (by exact_mod_cast hq.le)).trans h1)
    (h0.trans_lt (mul_lt_mul_of_pos_right t0 (by exact_mod_cast hg)))) hm in_z

private theorem c_in {c : ℝ} (c0 : 0 < c) (c1 : c ≤ 1 / 16) : (⟨1, 0, 16, 1⟩ : Iv).In c :=
  Iv.in_down (show (0 : ℤ) < 16 by decide) (show (0 : ℤ) < 1 by decide) (by norm_num; linarith only [c1]) (by simpa using c0)

private theorem sc {S : List (List (List ℤ))} {Y : List (List ℤ)} {e T W D E : ℕ} {l h q g l' h' q' g' : ℤ}
    (k : sBox S Y gA e T ⟨W, D, E, ⟨l, h, q, g⟩, ⟨l', h', q', g'⟩, ⟨1, 0, 16, 1⟩⟩ = true) (hW : 0 < W) (hq : 0 < q) (hg : 0 < g)
    {c m w0 w1 : ℝ} (c0 : 0 < c) (c1 : c ≤ 1 / 16) (hm : (⟨l', h', q', g'⟩ : Iv).In m) (h0 : (h : ℝ) ≤ w0 * g) (h1 : w1 * q ≤ l) :
    SC S Y e c m w0 w1 := fun t t0 t1 =>
  sBox_spec k hW (Iv.in_down hq hg ((mul_le_mul_of_nonneg_right t1 (by exact_mod_cast hq.le)).trans h1)
    (h0.trans_lt (mul_lt_mul_of_pos_right t0 (by exact_mod_cast hg)))) hm (c_in c0 c1)

section
variable {a b : ℝ}

/-- `y` along a cell, down to `t`. -/
private theorem y_cell {Y : List (List ℤ)} {e : ℕ} {η w0 w1 t : ℝ} (ha : 0 < a) (hb : 0 < b) (h : YC Y e (um a b) w0 w1) (he : 1 / 2 ^ e ≤ η)
    (hw : -1 < t) (h1 : w1 ≤ 0) (t0 : w0 ≤ t) (t1 : t ≤ w1) (p : 0 < yT Y t (um a b)) (H : YOK (fun w => yT Y w (um a b)) η a b w1) :
    YOK (fun w => yT Y w (um a b)) η a b t := by
  choose! y' y1 y2 y3 y4 using h
  refine y_step ha hb hw t1 h1 (y' := y') (fun s hs => ⟨yT_c Y _ s, ?_⟩) (fun s hs => ⟨y1 s (t0.trans_lt hs.1) hs.2.le, ?_⟩) H
  · rcases hs.1.eq_or_lt with e | l
    · rw [← e]; exact p
    · exact y3 s (t0.trans_lt l) hs.2
  · exact (y2 s (t0.trans_lt hs.1) hs.2.le).trans (mul_le_mul_of_nonneg_left he (pow_pos (y3 s (t0.trans_lt hs.1) hs.2.le) 3).le)

/-- From one cell's `y` to the next. -/
private theorem y_next {Y Z : List (List ℤ)} {e j : ℕ} {η η' w0 w1 v : ℝ} (ha : 0 < a) (hb : 0 < b) (h : YC Y e (um a b) w0 w1)
    (he : 1 / 2 ^ e ≤ η) (hw : -1 < w0) (h1 : w1 ≤ 0) (h01 : w0 < w1) (H : YOK (fun w => yT Y w (um a b)) η a b w1)
    {e' : ℕ} (h' : YC Z e' (um a b) v w0) (hv : v < w0) (hJ : |yT Z w0 (um a b) - yT Y w0 (um a b)| ≤ yT Z w0 (um a b) * (1 / 2 ^ j))
    (hj : (1 : ℝ) / 2 ^ j < 1) (hη : η + (1 + η) * (2 * (1 / 2 ^ j) + (1 / 2 ^ j) ^ 2) ≤ η') : YOK (fun w => yT Z w (um a b)) η' a b w0 := by
  obtain ⟨_, -, -, z0, -⟩ := h' w0 hv le_rfl
  have p : 0 < yT Y w0 (um a b) := by
    have k := (abs_le.1 hJ).2
    have := mul_lt_mul_of_pos_left hj z0
    linarith only [k, this]
  exact y_jump (y := fun w => yT Y w (um a b)) ha hb hw (h01.trans_le h1) p z0 hJ (y_cell ha hb h he hw h1 le_rfl h01.le p H) hη

/-- `UA` along a cell. -/
private theorem u_cell {S : List (List (List ℤ))} {Y : List (List ℤ)} {e e' : ℕ} {η ε R w0 w1 t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : |yT gA (uc a b) (um a b) - Real.exp (lg a b)| ≤ 1 / 2 ^ 60 * Real.exp (lg a b)) (hG : 99 / 100 ≤ Real.exp (lg a b))
    (hy : YC Y e (um a b) w0 w1) (hs : SC S Y e' (uc a b) (um a b) w0 w1) (he : 1 / 2 ^ e ≤ η)
    (hw : -1 < w0) (h1 : w1 ≤ 0) (t0 : w0 ≤ t) (t1 : t ≤ w1) (H : YOK (fun w => yT Y w (um a b)) η a b w1)
    (hε : 1 / 2 ^ e' * (1 + 1 / 2 ^ 60) + 1 / 2 ^ 60 + 304 / 100 * η ≤ ε)
    (h : |UA (fun w => sT S (uc a b) w (um a b)) a b w0 - betainc a b (ux a b w0)| ≤ ε * betainc a b (ux a b w0) + R) :
    |UA (fun w => sT S (uc a b) w (um a b)) a b t - betainc a b (ux a b t)| ≤ ε * betainc a b (ux a b t) + R := by
  choose! s' s1 s2 using hs
  have η0 : 0 ≤ η := le_trans (by positivity) he
  refine u_step (S' := s') (y := fun w => yT Y w (um a b)) ha hb hw t0 (t1.trans h1) (fun s _ => sT_c S _ _ s) hg hG (fun s hs => ?_) η0
    (by positivity) hε h
  have l := hs.2.le.trans t1
  obtain ⟨_, -, -, y3, y4⟩ := hy s hs.1 l
  exact ⟨s1 s hs.1 l, y3, y4, y_cell ha hb hy he (hw.trans hs.1) h1 hs.1.le l y3 H, s2 s hs.1 l⟩

/-- **The chain**, for given tables of `C`, `D` and `E`. -/
private theorem chain {yC yD yE : List (List ℤ)} {sC sD sE : List (List (List ℤ))} (ha : 32 ≤ a) (hb : 32 ≤ b)
    (hg : |yT gA (uc a b) (um a b) - Real.exp (lg a b)| ≤ 1 / 2 ^ 60 * Real.exp (lg a b)) (hG : 99 / 100 ≤ Real.exp (lg a b))
    (ya : YC yA 58 (um a b) (-3 / 10) 0) (yb : YC yB 55 (um a b) (-2 / 5) (-3 / 10)) (yc : YC yC 52 (um a b) (-3 / 5) (-2 / 5))
    (yd : YC yD 39 (um a b) (-3 / 4) (-3 / 5)) (ye : YC yE 23 (um a b) (-6 / 7) (-3 / 4))
    (sa : SC sA yA 54 (uc a b) (um a b) (-3 / 10) 0) (sb : SC sB yB 53 (uc a b) (um a b) (-2 / 5) (-3 / 10))
    (sc : SC sC yC 48 (uc a b) (um a b) (-3 / 5) (-2 / 5)) (sd : SC sD yD 36 (uc a b) (um a b) (-3 / 4) (-3 / 5))
    (se : SC sE yE 20 (uc a b) (um a b) (-6 / 7) (-3 / 4))
    (jab : |yT yB (-3 / 10) (um a b) - yT yA (-3 / 10) (um a b)| ≤ yT yB (-3 / 10) (um a b) * (1 / 2 ^ 57))
    (jbc : |yT yC (-2 / 5) (um a b) - yT yB (-2 / 5) (um a b)| ≤ yT yC (-2 / 5) (um a b) * (1 / 2 ^ 54))
    (jcd : |yT yD (-3 / 5) (um a b) - yT yC (-3 / 5) (um a b)| ≤ yT yD (-3 / 5) (um a b) * (1 / 2 ^ 41))
    (jde : |yT yE (-3 / 4) (um a b) - yT yD (-3 / 4) (um a b)| ≤ yT yE (-3 / 4) (um a b) * (1 / 2 ^ 25))
    (tab : |sT sB (uc a b) (-3 / 10) (um a b) - sT sA (uc a b) (-3 / 10) (um a b)| ≤ 1 / 2 ^ 55)
    (tbc : |sT sC (uc a b) (-2 / 5) (um a b) - sT sB (uc a b) (-2 / 5) (um a b)| ≤ 1 / 2 ^ 50)
    (tcd : |sT sD (uc a b) (-3 / 5) (um a b) - sT sC (uc a b) (-3 / 5) (um a b)| ≤ 1 / 2 ^ 37)
    (tde : |sT sE (uc a b) (-3 / 4) (um a b) - sT sD (uc a b) (-3 / 4) (um a b)| ≤ 1 / 2 ^ 20)
    (s0 : |sT sE (uc a b) (-6 / 7) (um a b)| ≤ 1) {w : ℝ} (h1 : -(3 / 20) ≤ w) (h0 : w ≤ 0) :
    |UA (fun w => sT sA (uc a b) w (um a b)) a b w - betainc a b (ux a b w)| ≤ 1 / 2 ^ 52 * betainc a b (ux a b w) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have Ya : YOK (fun w => yT yA w (um a b)) (1 / 2 ^ 58) a b 0 := by simp [YOK, ue_zero]
  have Yb := y_next (η' := 1 / 2 ^ 55) a0 b0 ya le_rfl (by norm_num) le_rfl (by norm_num) Ya yb (by norm_num) jab (by norm_num) (by norm_num)
  have Yc := y_next (η' := 1 / 2 ^ 52) a0 b0 yb le_rfl (by norm_num) (by norm_num) (by norm_num) Yb yc (by norm_num) jbc (by norm_num) (by norm_num)
  have Yd := y_next (η' := 1 / 2 ^ 39) a0 b0 yc le_rfl (by norm_num) (by norm_num) (by norm_num) Yc yd (by norm_num) jcd (by norm_num) (by norm_num)
  have Ye := y_next (η' := 1 / 2 ^ 23) a0 b0 yd le_rfl (by norm_num) (by norm_num) (by norm_num) Yd ye (by norm_num) jde (by norm_num) (by norm_num)
  have rev : ∀ {x y e : ℝ}, |x - y| ≤ e → |y - x| ≤ e := fun h => by rwa [abs_sub_comm]
  have inn : ∀ {t ε}, -1 < t → t ≤ 0 → 0 ≤ ε → 0 ≤ ε * betainc a b (ux a b t) := fun {t _} h h' hε => by
    obtain ⟨x0, x1⟩ := ux_mem a0 b0 h h'
    exact mul_nonneg hε (betainc_nonneg a0 b0 x0.le x1.le)
  have f := far (S := fun w => sT sE (uc a b) w (um a b)) (B := 1 / 2 ^ 53 * (52 / 1000)) ha hb hG (w := -6 / 7) (by norm_num) (by norm_num) s0
    (by unfold UQ; norm_num)
  have ue := u_cell (ε := 140 / 100 / 2 ^ 20) a0 b0 hg hG ye se le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl Ye (by norm_num)
    (le_add_of_nonneg_of_le (inn (t := -6 / 7) (ε := 140 / 100 / 2 ^ 20) (by norm_num) (by norm_num) (by norm_num)) f)
  have ud := u_jump (T := fun w => sT sD (uc a b) w (um a b)) (B := 1 / 2 ^ 53 * (178 / 1000)) ha hb hG (by norm_num) (by norm_num) (rev tde) (by norm_num) ue
    (by unfold UQ; norm_num)
  have ud := u_cell (ε := 140 / 100 / 2 ^ 36) a0 b0 hg hG yd sd le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl Yd (by norm_num)
    (le_add_of_nonneg_of_le (inn (t := -3 / 4) (ε := 140 / 100 / 2 ^ 36) (by norm_num) (by norm_num) (by norm_num)) ud)
  have uc' := u_jump (T := fun w => sT sC (uc a b) w (um a b)) (B := 1 / 2 ^ 53 * (497 / 1000)) ha hb hG (by norm_num) (by norm_num) (rev tcd) (by norm_num) ud
    (by unfold UQ; norm_num)
  have uc' := u_cell (ε := 120 / 100 / 2 ^ 48) a0 b0 hg hG yc sc le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl Yc (by norm_num)
    (le_add_of_nonneg_of_le (inn (t := -3 / 5) (ε := 120 / 100 / 2 ^ 48) (by norm_num) (by norm_num) (by norm_num)) uc')
  have ub := u_jump (T := fun w => sT sB (uc a b) w (um a b)) (B := 1 / 2 ^ 53 * (987 / 1000)) ha hb hG (by norm_num) (by norm_num) (rev tbc) (by norm_num) uc'
    (by unfold UQ; norm_num)
  have ub := u_cell (ε := 178 / 100 / 2 ^ 53) a0 b0 hg hG yb sb le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl Yb (by norm_num)
    (le_add_of_nonneg_of_le (inn (t := -2 / 5) (ε := 178 / 100 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)) ub)
  have ua := u_jump (T := fun w => sT sA (uc a b) w (um a b)) (B := 1 / 2 ^ 53 * (1352 / 1000)) ha hb hG (by norm_num) (by norm_num) (rev tab) (by norm_num) ub
    (by unfold UQ; norm_num)
  have ua := u_cell (ε := 1 / 2 ^ 53 * (61 / 100)) (t := w) a0 b0 hg hG ya sa le_rfl (by norm_num) le_rfl (by linarith only [h1]) h0 Ya (by norm_num)
    (le_add_of_nonneg_of_le (inn (t := -3 / 10) (ε := 1 / 2 ^ 53 * (61 / 100)) (by norm_num) (by norm_num) (by norm_num)) ua)
  have l := ul_le a0 b0 h1 h0
  linarith only [ua, l, ul_pos a0 b0]
end

private theorem m_p {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) : (⟨0, 1, 1, 1⟩ : Iv).In m :=
  Iv.in_up (show (0 : ℤ) < 1 by decide) (show (0 : ℤ) < 1 by decide) (by simpa using h0) (by simpa using h1)
private theorem m_n {m : ℝ} (h0 : m ≤ 0) (h1 : -1 < m) : (⟨0, -1, 1, 1⟩ : Iv).In m :=
  Iv.in_down (show (0 : ℤ) < 1 by decide) (show (0 : ℤ) < 1 by decide) (by simpa using h0) (by simpa using h1)
private theorem m_h {m : ℝ} (h0 : -(1 / 2) ≤ m) (h1 : m < 1) : (⟨-1, 1, 2, 1⟩ : Iv).In m :=
  Iv.in_up (show (0 : ℤ) < 2 by decide) (show (0 : ℤ) < 1 by decide) (by norm_num; linarith only [h0]) (by simpa using h1)
private theorem m_q {m : ℝ} (h0 : m ≤ 0) (h1 : -(1 / 2) < m) : (⟨0, -1, 1, 2⟩ : Iv).In m :=
  Iv.in_down (show (0 : ℤ) < 1 by decide) (show (0 : ℤ) < 2 by decide) (by simpa using h0) (by norm_num; linarith only [h1])
private theorem m_r {m : ℝ} (h0 : m ≤ -(1 / 2)) (h1 : -1 < m) : (⟨-1, -1, 2, 1⟩ : Iv).In m :=
  Iv.in_down (show (0 : ℤ) < 2 by decide) (show (0 : ℤ) < 1 by decide) (by norm_num; linarith only [h0]) (by simpa using h1)
private theorem m_s {m : ℝ} (h0 : m ≤ -(1 / 2)) (h1 : -(3 / 4) < m) : (⟨-1, -3, 2, 4⟩ : Iv).In m :=
  Iv.in_down (show (0 : ℤ) < 2 by decide) (show (0 : ℤ) < 4 by decide) (by norm_num; linarith only [h0]) (by norm_num; linarith only [h1])
private theorem m_t {m : ℝ} (h0 : m ≤ -(3 / 4)) (h1 : -1 < m) : (⟨-3, -1, 4, 1⟩ : Iv).In m :=
  Iv.in_down (show (0 : ℤ) < 4 by decide) (show (0 : ℤ) < 1 by decide) (by norm_num; linarith only [h0]) (by simpa using h1)

private theorem g_ok : GOK' := fun c m c0 c1 m0 m1 => by
  have hc : (⟨0, 2, 1, 31⟩ : Iv).In c :=
    Iv.in_up (show (0 : ℤ) < 1 by decide) (show (0 : ℤ) < 31 by decide) (by simpa using c0) (by norm_num; linarith only [c1])
  rcases le_total 0 m with h | h
  · exact gBox_spec cGp (show 0 < 900 by decide) (by norm_num [lamD]) hc (m_p h m1) in_z
  · exact gBox_spec cGn (show 0 < 900 by decide) (by norm_num [lamD]) hc (m_n h m0) in_z

private theorem w_pt {l q : ℤ} (hq : 0 < q) {w : ℝ} (h : w = l / q) : (⟨l, 0, q, 0⟩ : Iv).In w := h ▸ Iv.in_pt l hq

/-- **The uniform form near the mean** in units of the relative error `2^-52`, all `a, b ≥ 32`, `x ≤ a/(a+b)`. -/
theorem uni_near {a b w : ℝ} (ha : 32 ≤ a) (hb : 32 ≤ b) (h1 : -(3 / 20) ≤ w) (h0 : w ≤ 0) :
    |UA (fun w => sT sA (uc a b) w (um a b)) a b w - betainc a b (ux a b w)| ≤ 1 / 2 ^ 52 * betainc a b (ux a b w) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have c0 := c_pos a0 b0
  have c1 : uc a b ≤ 1 / 16 := by simpa using c_mul (w := 0) ha hb (by norm_num) le_rfl
  obtain ⟨m0, m1⟩ := m_bd a0 b0
  have hg := g_near g_ok ha hb
  have hG : 99 / 100 ≤ Real.exp (lg a b) := g_low ha hb
  have hc := c_in c0 c1
  change |yT gA (uc a b) (um a b) - _| ≤ _ at hg
  have w1 : (⟨-3, 0, 10, 0⟩ : Iv).In (-3 / 10) := w_pt (by decide) (by norm_num)
  have w2 : (⟨-2, 0, 5, 0⟩ : Iv).In (-2 / 5) := w_pt (by decide) (by norm_num)
  have w3 : (⟨-3, 0, 5, 0⟩ : Iv).In (-3 / 5) := w_pt (by decide) (by norm_num)
  have w4 : (⟨-3, 0, 4, 0⟩ : Iv).In (-3 / 4) := w_pt (by decide) (by norm_num)
  have w5 : (⟨-6, 0, 7, 0⟩ : Iv).In (-6 / 7) := w_pt (by decide) (by norm_num)
  have weak : ∀ {S Y e e' w0 w1}, SC S Y e (uc a b) (um a b) w0 w1 → e' ≤ e → SC S Y e' (uc a b) (um a b) w0 w1 := by
    intro S Y e e' w0 w1 h he t t0 t1
    obtain ⟨s', k1, k2⟩ := h t t0 t1
    refine ⟨s', k1, ?_⟩
    have p : 0 ≤ 2 * yT gA (uc a b) (um a b) * (1 - t * um a b) := by
      have := (abs_nonneg _).trans k2
      exact nonneg_of_mul_nonneg_left this (by positivity)
    exact k2.trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)) p)
  have z : ∀ {S w}, |sT S (uc a b) w (um a b) - sT [] (uc a b) w (um a b)| ≤ 1 / 2 ^ 0 → |sT S (uc a b) w (um a b)| ≤ 1 := by
    intro S w h
    simpa [sT, t3, tab, re_c] using h
  have key : YC yA 58 (um a b) (-3 / 10) 0 ∧ YC yB 55 (um a b) (-2 / 5) (-3 / 10) ∧ SC sA yA 54 (uc a b) (um a b) (-3 / 10) 0 ∧
      SC sB yB 53 (uc a b) (um a b) (-2 / 5) (-3 / 10) ∧
      |yT yB (-3 / 10) (um a b) - yT yA (-3 / 10) (um a b)| ≤ yT yB (-3 / 10) (um a b) * (1 / 2 ^ 57) ∧
      |sT sB (uc a b) (-3 / 10) (um a b) - sT sA (uc a b) (-3 / 10) (um a b)| ≤ 1 / 2 ^ 55 := by
    rcases le_total 0 (um a b) with h | h
    · have hm := m_p h m1
      exact ⟨yc cYAp (by decide) (by decide) (by decide) rfl hm (by norm_num) (by norm_num),
        yc cYBp (by decide) (by decide) (by decide) rfl hm (by norm_num) (by norm_num),
        sc cSAp (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
        sc cSBp (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
        yJ_spec cYJABp (show 0 < 600 by decide) w1 hm in_z, sJ_spec cSJABp (show 0 < 500 by decide) w1 hm hc⟩
    · have hm := m_n h m0
      exact ⟨yc cYAn (by decide) (by decide) (by decide) rfl hm (by norm_num) (by norm_num),
        yc cYBn (by decide) (by decide) (by decide) rfl hm (by norm_num) (by norm_num),
        sc cSAn (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
        sc cSBn (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
        yJ_spec cYJABn (show 0 < 600 by decide) w1 hm in_z, sJ_spec cSJABn (show 0 < 500 by decide) w1 hm hc⟩
  obtain ⟨ya, yb, sa, sb, jab, tab⟩ := key
  rcases lt_or_ge (-(1 / 2)) (um a b) with h | h
  · have hh := m_h h.le m1
    have key : SC sCP yCP 49 (uc a b) (um a b) (-3 / 5) (-2 / 5) ∧ SC sDP yDP 36 (uc a b) (um a b) (-3 / 4) (-3 / 5) ∧
        |yT yCP (-2 / 5) (um a b) - yT yB (-2 / 5) (um a b)| ≤ yT yCP (-2 / 5) (um a b) * (1 / 2 ^ 54) ∧
        |yT yDP (-3 / 5) (um a b) - yT yCP (-3 / 5) (um a b)| ≤ yT yDP (-3 / 5) (um a b) * (1 / 2 ^ 41) ∧
        |yT yEP (-3 / 4) (um a b) - yT yDP (-3 / 4) (um a b)| ≤ yT yEP (-3 / 4) (um a b) * (1 / 2 ^ 25) := by
      rcases le_total 0 (um a b) with h' | h'
      · have hm := m_p h' m1
        exact ⟨sc cSCPp (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
          sc cSDPp (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
          yJ_spec cYJBCPp (show 0 < 600 by decide) w2 hm in_z, yJ_spec cYJCDPp (show 0 < 600 by decide) w3 hm in_z,
          yJ_spec cYJDEPp (show 0 < 600 by decide) w4 hm in_z⟩
      · have hm := m_q h' h
        exact ⟨sc cSCPq (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
          sc cSDPq (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
          yJ_spec cYJBCPq (show 0 < 600 by decide) w2 hm in_z, yJ_spec cYJCDPq (show 0 < 600 by decide) w3 hm in_z,
          yJ_spec cYJDEPq (show 0 < 600 by decide) w4 hm in_z⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ := key
    exact chain ha hb hg hG ya yb (yc cYCPh (by decide) (by decide) (by decide) rfl hh (by norm_num) (by norm_num))
      (yc cYDPh (by decide) (by decide) (by decide) rfl hh (by norm_num) (by norm_num))
      (yc cYEPh (by decide) (by decide) (by decide) rfl hh (by norm_num) (by norm_num)) sa sb (weak k1 (by decide)) k2
      (sc cSEPh (by decide) (by decide) (by decide) c0 c1 hh (by norm_num) (by norm_num)) jab k3 k4 k5 tab
      (sJ_spec cSJBCPh (show 0 < 500 by decide) w2 hh hc) (sJ_spec cSJCDPh (show 0 < 500 by decide) w3 hh hc)
      (sJ_spec cSJDEPh (show 0 < 500 by decide) w4 hh hc) (z (sJ_spec cS0EP (show 0 < 400 by decide) w5 hh hc)) h1 h0
  · have hh := m_r h m0
    have key : SC sCM yCM 48 (uc a b) (um a b) (-3 / 5) (-2 / 5) ∧ SC sDM yDM 36 (uc a b) (um a b) (-3 / 4) (-3 / 5) ∧
        |yT yCM (-2 / 5) (um a b) - yT yB (-2 / 5) (um a b)| ≤ yT yCM (-2 / 5) (um a b) * (1 / 2 ^ 54) ∧
        |yT yDM (-3 / 5) (um a b) - yT yCM (-3 / 5) (um a b)| ≤ yT yDM (-3 / 5) (um a b) * (1 / 2 ^ 41) ∧
        |yT yEM (-3 / 4) (um a b) - yT yDM (-3 / 4) (um a b)| ≤ yT yEM (-3 / 4) (um a b) * (1 / 2 ^ 25) := by
      rcases lt_or_ge (-(3 / 4)) (um a b) with h' | h'
      · have hm := m_s h h'
        exact ⟨sc cSCMs (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
          sc cSDMs (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
          yJ_spec cYJBCMs (show 0 < 600 by decide) w2 hm in_z, yJ_spec cYJCDMs (show 0 < 600 by decide) w3 hm in_z,
          yJ_spec cYJDEMs (show 0 < 600 by decide) w4 hm in_z⟩
      · have hm := m_t h' m0
        exact ⟨sc cSCMt (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
          sc cSDMt (by decide) (by decide) (by decide) c0 c1 hm (by norm_num) (by norm_num),
          yJ_spec cYJBCMt (show 0 < 600 by decide) w2 hm in_z, yJ_spec cYJCDMt (show 0 < 600 by decide) w3 hm in_z,
          yJ_spec cYJDEMt (show 0 < 600 by decide) w4 hm in_z⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ := key
    exact chain ha hb hg hG ya yb (yc cYCMr (by decide) (by decide) (by decide) rfl hh (by norm_num) (by norm_num))
      (yc cYDMr (by decide) (by decide) (by decide) rfl hh (by norm_num) (by norm_num))
      (yc cYEMr (by decide) (by decide) (by decide) rfl hh (by norm_num) (by norm_num)) sa sb k1 k2
      (sc cSEMr (by decide) (by decide) (by decide) c0 c1 hh (by norm_num) (by norm_num)) jab k3 k4 k5 tab
      (sJ_spec cSJBCMr (show 0 < 500 by decide) w2 hh hc) (sJ_spec cSJCDMr (show 0 < 500 by decide) w3 hh hc)
      (sJ_spec cSJDEMr (show 0 < 500 by decide) w4 hh hc) (z (sJ_spec cS0EM (show 0 < 400 by decide) w5 hh hc)) h1 h0

end Mathri.Special.BetaincReg.F64
