/-
The table of `smL` (`lnQ`, from the program's words) against the series in `1/l²` of `Mathri.Special.BetaincReg.F64.GamSer` and those of `log Γ` at `1`
(for `B ≤ 1/2`) and `2`: checks of polynomials in `B` and `n = 1/l²` (`lnBox1`, `lnBox2`, the second times `B`), within `15/2^58`.
-/
module

public import Mathri.Special.BetaincReg.F64.GamSer
public import Mathri.Special.BetaincReg.F64.LnData
public import Mathri.Real.LogGammaTM1
import Mathri.Special.BetaincReg.UniSpec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

/-- `2^46` times the scale of `n`. -/
def lnC : ℕ := 0x1c1702e05c0b82

/-- `2^634·gsD` times the table without the series. -/
def lnU {α : Type} (A : Alg α) (B n : α) : α :=
  A.fo (A.add (A.sm lnC n) (A.c (-(2 ^ 46 : ℕ)))) fun t => A.fo (A.add (A.sm 2 B) (A.c (-1))) fun s => A.fo (A.mul B B) fun w =>
    A.add (A.sm (gsD * 2 ^ 200 : ℕ) (tabH A t (A.c (2 ^ 46 : ℕ)) (t1 A s) lnZ)) (A.sm (-(lnI * 2 ^ 534 : ℕ)) (A.mul n (tab A n (t1 A w) gsT)))

/-- The table: `s0 = 2B - 1`, `s1 = lnC/2^46·n - 1`. -/
noncomputable def lnQ (B n : ℝ) : ℝ := tab Alg.re (lnC / 2 ^ 46 * n - 1) (t1 Alg.re (2 * B - 1)) lnZ / 2 ^ 112

/-- The series in `n`. -/
noncomputable def lnS (B n : ℝ) : ℝ := n * tab Alg.re n (t1 Alg.re (B ^ 2)) gsT / gsD

def lnBox1 (T : ℕ) (b : Bx) : Bool :=
  forceH (hx b) fun B => forceH (hy b) fun n => forceH ((Alg.hp b).add (lnU (Alg.hp b) B n) ((Alg.hp b).sm (gsD * lnI * 2 ^ 434 : ℕ) (t1 (Alg.hp b) B lnG1))) fun d =>
    hnS b T ((Alg.hp b).add ((Alg.hp b).c (gsD * 15 * 2 ^ 576 : ℕ)) d) && hnS b T ((Alg.hp b).add ((Alg.hp b).c (gsD * 15 * 2 ^ 576 : ℕ)) ((Alg.hp b).sm (-1) d))

def lnBox2 (T : ℕ) (b : Bx) : Bool :=
  forceH (hx b) fun B => forceH (hy b) fun n => forceH ((Alg.hp b).add B ((Alg.hp b).c (-1))) fun h =>
    forceH ((Alg.hp b).add ((Alg.hp b).mul B (lnU (Alg.hp b) B n)) ((Alg.hp b).sm (gsD * lnI * 2 ^ 434 : ℕ) ((Alg.hp b).mul h (t1 (Alg.hp b) h lnG2)))) fun d =>
      hnS b T ((Alg.hp b).add ((Alg.hp b).sm (gsD * 15 * 2 ^ 576 : ℕ) B) d) &&
        hnS b T ((Alg.hp b).add ((Alg.hp b).sm (gsD * 15 * 2 ^ 576 : ℕ) B) ((Alg.hp b).sm (-1) d))

set_option exponentiation.threshold 700 in
set_option maxRecDepth 10000 in
private theorem lnU_re (B n : ℝ) : lnU Alg.re B n = 2 ^ 634 * gsD * (lnQ B n - lnI / 2 ^ 100 * lnS B n) := by
  have D0 : (gsD : ℝ) ≠ 0 := by norm_num [gsD]
  simp only [lnU, re_fo, re_add, re_sm, re_mul, re_c]
  rw [gs_tabH_re _ (by norm_num), show lnZ.length - 1 = 7 by decide, lnQ, lnS]
  push_cast
  rw [show ((lnC : ℝ) * n + -70368744177664) / 70368744177664 = lnC / 2 ^ 46 * n - 1 by ring, show 2 * B + -1 = 2 * B - 1 by ring, show B * B = B ^ 2 by ring]
  generalize tab Alg.re _ _ lnZ = q
  generalize tab Alg.re _ _ gsT = r
  field_simp
  ring

private theorem lnU_hp {b : Bx} : IsH b (fun x y _ => lnU Alg.re x y) (lnU (Alg.hp b) (hx b) (hy b)) := by
  have kt := hp_add (hp_sm lnC (hy_ok (b := b))) (hp_c (-(2 ^ 46 : ℕ)))
  have ks := hp_add (hp_sm 2 (hx_ok (b := b))) (hp_c (-1))
  have kw := hp_mul (hx_ok (b := b)) hx_ok
  have r1 : ∀ a : List ℤ, IsH b _ (t1 (Alg.hp b) _ a) := gs_tab_hp ks (r := fun a _ _ _ => Alg.re.c a) hp_c
  have r2 : ∀ a : List ℤ, IsH b _ (t1 (Alg.hp b) _ a) := gs_tab_hp kw (r := fun a _ _ _ => Alg.re.c a) hp_c
  have h := hp_add (hp_sm (gsD * 2 ^ 200 : ℕ) (gs_tabH_hp kt (hp_c (2 ^ 46 : ℕ)) r1 lnZ))
    (hp_sm (-(lnI * 2 ^ 534 : ℕ)) (hp_mul hy_ok (gs_tab_hp hy_ok r2 gsT)))
  simp only [lnU, hp_fo]
  exact h.congr fun x y _ => by simp only [re_fo]; rfl

private theorem two {K e D : ℝ} (hK : 0 < K) (h1 : 0 ≤ K * e + K * D) (h2 : 0 ≤ K * e + -1 * (K * D)) : |D| ≤ e := by
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ hK
  · linarith only [h1]
  · linarith only [h2]

set_option exponentiation.threshold 700 in
set_option maxRecDepth 10000 in
theorem lnBox1_spec {T : ℕ} {b : Bx} (h : lnBox1 T b = true) (hB : 0 < b.B) {B n z : ℝ} (h1 : b.X.In B) (h2 : b.Y.In n) (h3 : b.Z.In z) :
    |lnQ B n - lnI / 2 ^ 100 * (lnS B n - t1 Alg.re B lnG1 / 2 ^ 100)| ≤ 15 / 2 ^ 58 := by
  have D0 : (0 : ℝ) < gsD := by norm_num [gsD]
  have k1 : IsH b (fun x _ _ => t1 Alg.re x lnG1) (t1 (Alg.hp b) (hx b) lnG1) := gs_tab_hp hx_ok (r := fun a _ _ _ => Alg.re.c a) hp_c lnG1
  have kd := hp_add (lnU_hp (b := b)) (hp_sm (gsD * lnI * 2 ^ 434 : ℕ) k1)
  simp only [lnBox1, forceH_eq, Bool.and_eq_true] at h
  have b1 := hnS_spec (hp_add (hp_c (gsD * 15 * 2 ^ 576 : ℕ)) kd) h.1 hB h1 h2 h3
  have b2 := hnS_spec (hp_add (hp_c (gsD * 15 * 2 ^ 576 : ℕ)) (hp_sm (-1) kd)) h.2 hB h1 h2 h3
  simp only [re_add, re_sm, re_c, lnU_re] at b1 b2
  push_cast at b1 b2
  generalize lnQ B n = q at *
  generalize lnS B n = r at *
  generalize t1 Alg.re B lnG1 = v at *
  refine two (K := 2 ^ 634 * gsD) (by positivity) (b1.trans_eq ?_) (b2.trans_eq ?_) <;> ring

set_option exponentiation.threshold 700 in
set_option maxRecDepth 10000 in
theorem lnBox2_spec {T : ℕ} {b : Bx} (h : lnBox2 T b = true) (hB : 0 < b.B) {B n z : ℝ} (h1 : b.X.In B) (h2 : b.Y.In n) (h3 : b.Z.In z)
    (B0 : 0 < B) : |lnQ B n - lnI / 2 ^ 100 * (lnS B n - (B - 1) * t1 Alg.re (B - 1) lnG2 / 2 ^ 100 / B)| ≤ 15 / 2 ^ 58 := by
  have D0 : (0 : ℝ) < gsD := by norm_num [gsD]
  have kh := hp_add (hx_ok (b := b)) (hp_c (-1))
  have k1 : IsH b (fun x _ _ => t1 Alg.re (Alg.re.add x (Alg.re.c (-1))) lnG2) (t1 (Alg.hp b) ((Alg.hp b).add (hx b) ((Alg.hp b).c (-1))) lnG2) :=
    gs_tab_hp kh (r := fun a _ _ _ => Alg.re.c a) hp_c lnG2
  have kd := hp_add (hp_mul hx_ok (lnU_hp (b := b))) (hp_sm (gsD * lnI * 2 ^ 434 : ℕ) (hp_mul kh k1))
  simp only [lnBox2, forceH_eq, Bool.and_eq_true] at h
  have b1 := hnS_spec (hp_add (hp_sm (gsD * 15 * 2 ^ 576 : ℕ) hx_ok) kd) h.1 hB h1 h2 h3
  have b2 := hnS_spec (hp_add (hp_sm (gsD * 15 * 2 ^ 576 : ℕ) hx_ok) (hp_sm (-1) kd)) h.2 hB h1 h2 h3
  simp only [re_add, re_sm, re_mul, re_c, lnU_re] at b1 b2
  push_cast at b1 b2
  rw [← sub_eq_add_neg] at b1 b2
  generalize lnQ B n = q at *
  generalize lnS B n = r at *
  generalize t1 Alg.re (B - 1) lnG2 = v at *
  have B1 := B0.ne'
  refine two (K := 2 ^ 634 * gsD * B) (by positivity) (b1.trans_eq ?_) (b2.trans_eq ?_) <;> (field_simp; ring)

/-! `log Γ`. -/

open Mathri.Real in
/-- The error of `l` for `(log Γ(c+h) - log Γ(c))/h` on `|h| ≤ 1/2`. -/
def lgE (c : ℚ) (hc : 0 < c) (N : ℕ) (l : List ℤ) : ℚ :=
  let T := lgTM1 c (1 / 2) hc N 64 110
  T.e + pabs (padd T.p.tail (psmul (-1) (l.map fun z : ℤ => (z : ℚ) / 2 ^ 100))) (1 / 2)

private theorem pv_t1 (h : ℝ) : ∀ l : List ℤ, Mathri.Real.pv (l.map fun z : ℤ => (z : ℚ) / 2 ^ 100) h = t1 Alg.re h l / 2 ^ 100
  | [] => by simp [t1, tab, re_c]
  | [a] => by simp [t1, tab, re_c]
  | a :: c :: l => by
    have i := pv_t1 h (c :: l)
    simp only [t1, tab, List.map_cons, Mathri.Real.pv_cons, re_fo, re_add, re_mul, re_c] at i ⊢
    rw [i]; push_cast; ring

open Mathri.Real in
theorem lgE_spec {c : ℚ} (hc : 0 < c) (h1 : 1 / 2 < c) {N : ℕ} {l : List ℤ} {E : ℚ} (H : lgE c hc N l ≤ E) {h : ℝ} (hh : |h| ≤ 1 / 2) :
    |Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) - h * t1 Alg.re h l / 2 ^ 100| ≤ E * |h| := by
  have hh' : |h| ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; exact hh
  have a := tm1_lgTM1 hc (by norm_num : (0 : ℚ) ≤ 1 / 2) h1 N 64 110 h hh'
  have b := abs_pv_le hh' (padd (lgTM1 c (1 / 2) hc N 64 110).p.tail (psmul (-1) (l.map fun z : ℤ => (z : ℚ) / 2 ^ 100)))
  rw [pv_padd, pv_psmul, pv_t1] at b
  have e : pv (lgTM1 c (1 / 2) hc N 64 110).p h = h * pv (lgTM1 c (1 / 2) hc N 64 110).p.tail h := by
    simp [lgTM1, lgTM]
  have H' : ((lgE c hc N l : ℚ) : ℝ) ≤ E := by exact_mod_cast H
  refine le_trans ?_ (mul_le_mul_of_nonneg_right H' (abs_nonneg h))
  simp only [lgE]
  rw [e] at a
  generalize (lgTM1 c (1 / 2) hc N 64 110).p.tail = p at *
  have b' := mul_le_mul_of_nonneg_left b (abs_nonneg h)
  rw [← abs_mul] at b'
  push_cast at b' ⊢
  have t := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) - h * pv p h) (h * (pv p h + -1 * (t1 Alg.re h l / 2 ^ 100)))
  rw [show Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) - h * pv p h + h * (pv p h + -1 * (t1 Alg.re h l / 2 ^ 100)) =
    Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) - h * t1 Alg.re h l / 2 ^ 100 by ring] at t
  linarith only [t, a, b']

end Mathri.Special.BetaincReg.F64
