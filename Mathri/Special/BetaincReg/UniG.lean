/-
The factor `G = G(a+b)/(G(a)·G(b))` of the density, `G(z) = Γ(z)·(e/z)^z·√(z/2π)`, against the table `gR` in `c = 1/a + 1/b` and
`m = (b-a)/(a+b)` (`g_near`), from the polynomials of `1/G(z)` (`Mathri.Special.GammaInc.gOK`); and the fraction of 8 terms at
`x/(1-x) = a/(2b)` (`acc8`).
-/
module

public import Mathri.Special.BetaincReg.UniSpec
public import Mathri.Special.GammaInc.Cmp
public import Mathri.Special.BetaincReg.Boxes
import Mathri.Special.BetaincReg.Cert.UniG
import Mathri.Special.GammaInc.GStar
import Mathri.Special.GammaInc.GStar16
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BetaincReg

open Mathri.Special.GammaInc Mathri.Real

private theorem pwA_ok {b : Bx} {d : ℝ → ℝ → ℝ → ℝ} {D : DH} (h : IsD b d D) :
    ∀ n, IsD b (fun u v s => pwA Alg.re (d u v s) n) (pwA (Alg.du b) D n)
  | 0 => du_c 1
  | n + 1 => du_mul (pwA_ok h n) h

private theorem tabH_ok {b : Bx} {β : Type} {x d : ℝ → ℝ → ℝ → ℝ} {X D : DH} (hX : IsD b x X) (hD : IsD b d D) {F : β → DH}
    {r : β → ℝ → ℝ → ℝ → ℝ} (h : ∀ a, IsD b (r a) (F a)) :
    ∀ l : List β, IsD b (fun u v s => tabH Alg.re (x u v s) (d u v s) (fun a => r a u v s) l) (tabH (Alg.du b) X D F l)
  | [] => du_c 0
  | [a] => h a
  | a :: c :: l => by
    rw [tabH, du_fo]
    · exact du_add (du_mul (h a) (pwA_ok hD _)) (du_mul hX (tabH_ok hX hD h (c :: l)))
    · simp

private theorem pwA_re (d : ℝ) : ∀ n, pwA Alg.re d n = d ^ n
  | 0 => by simp [pwA, re_c]
  | n + 1 => by rw [pwA, pwA_re d n, re_mul, pow_succ]

private theorem tabH_re {β : Type} (x : ℝ) {d : ℝ} (hd : d ≠ 0) (F : β → ℝ) :
    ∀ l : List β, tabH Alg.re x d F l = d ^ (l.length - 1) * tab Alg.re (x / d) F l
  | [] => by simp [tabH, tab, re_c]
  | [a] => by simp [tabH, tab]
  | a :: c :: l => by
    rw [tabH, tab, re_fo, re_fo, tabH_re x hd F (c :: l), pwA_re, re_add, re_mul, re_mul, re_add, re_mul]
    · simp only [List.length_cons, Nat.add_sub_cancel]
      rw [pow_succ]; field_simp
    · simp
    · simp

private theorem gA_eq (u : ℝ) : t1 Alg.re (2 * u) gA = 75246796800 * 2 ^ 6 * (1 + u * pv gamT u) := by
  simp only [t1, tab, gA, gamT, re_add, re_mul, re_c, re_fo, pv_cons, pv_nil]; push_cast; ring
private theorem gB_eq (u : ℝ) : t1 Alg.re (4 * u) gB = 75246796800 * 4 ^ 6 * (1 + u * pv gamT u) := by
  simp only [t1, tab, gB, gamT, re_add, re_mul, re_c, re_fo, pv_cons, pv_nil]; push_cast; ring

private theorem gT_len : gT.length - 1 = 6 := by decide
private theorem gA_len : gA.length - 1 = 6 := by decide

attribute [local irreducible] gT gA gB

private theorem gChk_ok {b : Bx} (σ τ : ℤ) : IsD b (fun c m _ => gChk Alg.re σ τ c m) (gChk (Alg.du b) σ τ (dx b) (dy b)) := by
  have d1 : IsD b _ _ := du_add (du_c 1) (du_sm τ (dy_ok (b := b)))
  have d2 : IsD b _ _ := du_add (du_c 1) (du_sm (-τ) (dy_ok (b := b)))
  exact du_add (du_mul (du_c _) (pwA_ok d1 6)) (du_sm σ (du_add
    (du_sm _ (du_mul (tabH_ok dx_ok d1 (r := fun a _ m _ => t1 Alg.re m a) (t1_ok dy_ok) gT) (t1_ok (du_mul dx_ok d2) gB)))
    (du_sm (-1) (du_sm _ (du_mul (t1_ok dx_ok gA) (tabH_ok (du_mul dx_ok d2) d1 (r := fun a _ _ _ => Alg.re.c a) du_c gA))))))

private theorem g_tab {a b c m : ℝ} (m0 : -1 < m) (m1 : m < 1) (e1 : c * (1 - m * m) = 4 * (1 / (a + b))) (e2 : c * (1 + m) = 2 * (1 / a))
    (e3 : c * (1 - m) = 2 * (1 / b)) (q : Bx) (τ : ℤ) (k : gk q τ = true) (hτ : (τ : ℝ) = 1 ∨ (τ : ℝ) = -1) (hB : 0 < q.B)
    (hC : q.X.In (c * (1 + τ * m))) (hM : q.Y.In m) (hZ : q.Z.In 0) :
    |gR c m * (1 + 1 / (a + b) * pv gamT (1 / (a + b))) - (1 + 1 / a * pv gamT (1 / a)) * (1 + 1 / b * pv gamT (1 / b))| ≤ 1 / 2 ^ 30 := by
  rw [gk, Bool.and_eq_true] at k
  have k1 := dnn_spec (gChk_ok 1 τ) k.1 hB hC hM hZ
  have k2 := dnn_spec (gChk_ok (-1) τ) k.2 hB hC hM hZ
  have d0 : 0 < 1 + τ * m := by rcases hτ with h | h <;> rw [h] <;> linarith only [m0, m1]
  simp only [gChk, re_add, re_mul, re_sm, re_c, pwA_re, Int.cast_one, tabH_re _ d0.ne'] at k1 k2
  have f1 : c * (1 + τ * m) / (1 + τ * m) = c := by field_simp
  have f2 : c * (1 + τ * m) * (1 + (-τ : ℤ) * m) = 4 * (1 / (a + b)) := by
    rw [← e1]; rcases hτ with h | h <;> push_cast <;> rw [h] <;> ring
  have f3 : t1 Alg.re (c * (1 + τ * m)) gA * t1 Alg.re (c * (1 + τ * m) * (1 + (-τ : ℤ) * m) / (1 + τ * m)) gA =
      t1 Alg.re (2 * (1 / a)) gA * t1 Alg.re (2 * (1 / b)) gA := by
    have : c * (1 + τ * m) * (1 + (-τ : ℤ) * m) / (1 + τ * m) = c * (1 - τ * m) := by push_cast; field_simp; ring
    rw [this]
    rcases hτ with h | h
    · rw [h, one_mul, e2, e3]
    · rw [h, show c * (1 + -1 * m) = c * (1 - m) by ring, show c * (1 - -1 * m) = c * (1 + m) by ring, e2, e3, mul_comm]
  have f4 : tab Alg.re (c * (1 + τ * m) * (1 + (-τ : ℤ) * m) / (1 + τ * m)) Alg.re.c gA =
    t1 Alg.re (c * (1 + τ * m) * (1 + (-τ : ℤ) * m) / (1 + τ * m)) gA := rfl
  have f5 : tab Alg.re c (t1 Alg.re m) gT = 2 ^ 50 * gR c m := by unfold gR t2; field_simp
  have f3' := f3
  rw [gA_eq, gA_eq, f2] at f3'
  rw [gT_len, gA_len, f4, f1, f5, f2, gB_eq] at k1 k2
  set D := (1 + τ * m) ^ 6 with hD
  have D0 : 0 < D := by positivity
  have g1 := nonneg_of_mul_nonneg_right (a := D * (75246796800 ^ 2 * 2 ^ 62)) (b := 1 / 2 ^ 30 + 1 * (gR c m * (1 + 1 / (a + b) * pv gamT (1 / (a + b))) -
    (1 + 1 / a * pv gamT (1 / a)) * (1 + 1 / b * pv gamT (1 / b)))) (by
      refine le_of_le_of_eq k1 ?_
      push_cast; linear_combination (-(2 ^ 50 * D)) * f3') (by positivity)
  have g2 := nonneg_of_mul_nonneg_right (a := D * (75246796800 ^ 2 * 2 ^ 62)) (b := 1 / 2 ^ 30 + -1 * (gR c m * (1 + 1 / (a + b) * pv gamT (1 / (a + b))) -
    (1 + 1 / a * pv gamT (1 / a)) * (1 + 1 / b * pv gamT (1 / b)))) (by
      refine le_of_le_of_eq k2 ?_
      push_cast; linear_combination (2 ^ 50 * D) * f3') (by positivity)
  rw [abs_le]; constructor <;> linarith only [g1, g2]

/-- `log G`. -/
noncomputable def lg (a b : ℝ) : ℝ := lnG (a + b) - lnG a - lnG b

theorem g_near {a b : ℝ} (ha : 8 ≤ a) (hb : 8 ≤ b) :
    |gR (1 / a + 1 / b) ((b - a) / (a + b)) - Real.exp (lg a b)| ≤ 21 / 10 / 2 ^ 30 * Real.exp (lg a b) ∧ 94 / 100 ≤ Real.exp (lg a b) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have r0 : 0 < a + b := by positivity
  set c := 1 / a + 1 / b with hc
  set m := (b - a) / (a + b) with hm
  have c0 : 0 < c := by positivity
  have c1 : c ≤ 1 / 4 := by
    have h1 := one_div_le_one_div_of_le (by norm_num) ha
    have h2 := one_div_le_one_div_of_le (by norm_num) hb
    linarith only [h1, h2]
  have m0 : -1 < m := by rw [hm, lt_div_iff₀ r0]; linarith only [b0]
  have m1 : m < 1 := by rw [hm, div_lt_iff₀ r0]; linarith only [a0]
  have hZ : gb1.Z.In 0 := by simpa [gb1] using Iv.in_pt 0 (q := 1) one_pos
  have e1 : c * (1 - m * m) = 4 * (1 / (a + b)) := by rw [hc, hm]; field_simp; ring
  have e2 : c * (1 + m) = 2 * (1 / a) := by rw [hc, hm]; field_simp; ring
  have e3 : c * (1 - m) = 2 * (1 / b) := by rw [hc, hm]; field_simp; ring
  have ia := one_div_le_one_div_of_le (by norm_num) ha
  have ib := one_div_le_one_div_of_le (by norm_num) hb
  have h1 : |gR c m * (1 + 1 / (a + b) * pv gamT (1 / (a + b))) - (1 + 1 / a * pv gamT (1 / a)) * (1 + 1 / b * pv gamT (1 / b))| ≤ 1 / 2 ^ 30 := by
    rcases le_total 0 m with h | h
    · refine g_tab m0 m1 e1 e2 e3 gb1 1 kg1 (.inl (by norm_num)) (by decide) ?_ ?_ hZ
      · refine Iv.in_down (by decide) (by decide) ?_ ?_
        · simp only [gb1]; push_cast; rw [one_mul, e2]; linarith only [ia]
        · simp only [gb1]; push_cast; rw [one_mul, e2]; positivity
      · exact Iv.in_up (by decide) (by decide) (by simpa [gb1] using h) (by simpa [gb1] using m1)
    · refine g_tab m0 m1 e1 e2 e3 gb2 (-1) kg2 (.inr (by norm_num)) (by decide) ?_ ?_ hZ
      · refine Iv.in_down (by decide) (by decide) ?_ ?_
        · simp only [gb2]; push_cast; rw [show c * (1 + -1 * m) = c * (1 - m) by ring, e3]; linarith only [ib]
        · simp only [gb2]; push_cast; rw [show c * (1 + -1 * m) = c * (1 - m) by ring, e3]; positivity
      · exact Iv.in_down (by decide) (by decide) (by simpa [gb2] using h) (by simpa [gb2] using m0)
  clear hZ e1 e2 e3 ia ib
  obtain ⟨p1, p2, p3⟩ := gOK ha
  obtain ⟨q1, q2, q3⟩ := gOK hb
  have r1 := g16 (a := a + b) (by linarith only [ha, hb])
  obtain ⟨-, r2, r3⟩ := gOK (a := a + b) (by linarith only [ha, hb])
  have eG : Real.exp (lg a b) = Real.exp (-lnG a) * Real.exp (-lnG b) / Real.exp (-lnG (a + b)) := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; unfold lg; ring
  rw [eG]
  clear eG
  generalize 1 + 1 / a * pv gamT (1 / a) = ya at *
  generalize 1 + 1 / b * pv gamT (1 / b) = yb at *
  generalize 1 + 1 / (a + b) * pv gamT (1 / (a + b)) = yr at *
  generalize Real.exp (-lnG a) = ea at *
  generalize Real.exp (-lnG b) = eb at *
  generalize Real.exp (-lnG (a + b)) = er at *
  generalize gR c m = g at *
  have er0 : 0 < er := by linarith only [r2]
  unfold gamE at p1 q1
  push_cast at p1 q1
  have P0 : 96 / 100 ≤ ea * eb := by nlinarith only [p2, q2]
  -- `g` is about 1
  have ha' := abs_le.1 p1
  have hb' := abs_le.1 q1
  have hr' := abs_le.1 r1
  have h1' := abs_le.1 h1
  norm_num at ha' hb' hr' h1'
  have t1 : |ea * eb - ya * yb| ≤ 144 / 10 / 2 ^ 34 := by
    have e : ea * eb - ya * yb = (ea - ya) * eb + ya * (eb - yb) := by ring
    have hy : |ya| ≤ 1021 / 1000 := by rw [abs_le]; constructor <;> linarith only [ha'.1, ha'.2, p2, p3]
    have he : |eb| ≤ 102 / 100 := by rw [abs_le]; constructor <;> linarith only [q2, q3]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have s1 := mul_le_mul p1 he (abs_nonneg _) (by norm_num)
    have s2 := mul_le_mul hy q1 (abs_nonneg _) (by norm_num)
    refine (add_le_add s1 s2).trans ?_
    norm_num
  have yr1 : 97 / 100 ≤ yr := by linarith only [hr'.2, r2]
  have yab : ya * yb ≤ 105 / 100 := by
    have := (abs_le.1 t1).1
    have : ea * eb ≤ 102 / 100 * (102 / 100) := mul_le_mul p3 q3 (by linarith only [q2]) (by norm_num)
    norm_num at *; linarith
  have yab0 : 95 / 100 ≤ ya * yb := by
    have := (abs_le.1 t1).2
    norm_num at *; linarith
  have g1 : |g| ≤ 11 / 10 := by
    have hyr : 0 < yr := by linarith only [yr1]
    rw [abs_le]; constructor
    · by_contra h
      have : g * yr < -(11 / 10) * yr := mul_lt_mul_of_pos_right (not_le.1 h) hyr
      linarith only [this, h1'.1, yab0, yr1]
    · by_contra h
      have : 11 / 10 * yr < g * yr := mul_lt_mul_of_pos_right (not_le.1 h) hyr
      linarith only [this, h1'.2, yab, yr1]
  have h2 : |g * er - ea * eb| ≤ 31 / 2 ^ 34 := by
    have e : g * er - ea * eb = g * (er - yr) + (g * yr - ya * yb) - (ea * eb - ya * yb) := by ring
    have s1 := mul_le_mul g1 r1 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at s1
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ((add_le_add (add_le_add s1 h1) t1).trans ?_))
    norm_num
  constructor
  · have e : g - ea * eb / er = (g * er - ea * eb) / er := by field_simp
    rw [e, abs_div, abs_of_pos er0, mul_div_assoc', div_le_div_iff_of_pos_right er0]
    refine h2.trans ?_
    norm_num; linarith only [P0]
  · rw [le_div_iff₀ er0]; linarith only [P0, r3]

/-! The fraction. -/

theorem acc8 {a b : ℝ} (ha : 8 ≤ a) (hb : 8 ≤ b) {x : ℝ} (hx : x = a / (a + 2 * b)) :
    |FloatLib.Numerics.betainc a b x - dn a b x * (pn a b x 8 / qn a b x 8)| ≤ 1 / 2 ^ 30 * FloatLib.Numerics.betainc a b x ∧
      0 < qn a b x 8 := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have h0 : 0 < x := by rw [hx]; positivity
  have h1 : x < 1 := by rw [hx, div_lt_one (by positivity)]; linarith only [b0]
  have k := k8
  rw [Bool.and_eq_true] at k
  have eA : (uu bA 8 8).A.r (a - 8) (b - 8) = a := by simp [uu, bA, PE.lin, PE.r]
  have eB : (uu bA 8 8).B.r (a - 8) (b - 8) = b := by simp [uu, bA, PE.lin, PE.r]
  have eK : (uu bA 8 8).K.r (a - 8) (b - 8) = 1 := by simp [uu, bA, PE.r]
  have eX : (uu bA 8 8).X.r (a - 8) (b - 8) = 1025 * a := by simp [uu, bA, PE.lin, PE.r]
  have eZ : (uu bA 8 8).Z.r (a - 8) (b - 8) = 1025 * a + 2048 * b := by simp [uu, bA, PE.lin, PE.r]
  have hx' : x ≤ 1025 * a / (1025 * a + 2048 * b) := by
    rw [hx, div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [mul_pos a0 b0]
  have tl : ∀ t, 0 < t → t ≤ x → 0 < qn a b t 8 ∧ |cn a b t 8| ≤ 1 / 2 ^ 30 * qn a b t 8 ^ 2 := fun t t0 tx => by
    have := box_tail ((uu bA 8 8).isBox 420 32 32) ((uu bA 8 8).isBox 1000 80 80) (by norm_num) (by norm_num) (by norm_num) k.1 k.2
      (sub_nonneg.2 ha) (sub_nonneg.2 hb) a0 (by rw [eK]; exact one_pos) (by rw [eZ]; positivity)
      (by positivity : 0 < 1025 * a / (1025 * a + 2048 * b)) (by rw [eA, eK, mul_one]) (by rw [eB, eK, mul_one])
      (by rw [eX, eZ]; field_simp) t0 (tx.trans hx')
    simpa using this
  refine ⟨frac_near a0 b0 h0 h1 8 (fun t ht => ?_) fun t ht => (tl t ht.1 ht.2.le).2, (tl x h0 le_rfl).1⟩
  rcases ht.1.eq_or_lt with e | e
  · rw [← e]; exact (qn_at0 a0 b 8).ne'
  · exact (tl t e ht.2).1.ne'

end Mathri.Special.BetaincReg
