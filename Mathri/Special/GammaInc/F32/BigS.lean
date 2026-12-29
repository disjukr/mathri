/-
The other factors for `a ≥ 8`: `1/√(2πa)` (`rt_near`), Temme's sum `S(1/a, w)` (`sF_near`), `1/G(a)` (`gi_near`) and `D` (`dF_ok`).
-/
module

public import Mathri.Special.GammaInc.F32.Kern
public import Mathri.Special.GammaInc.F32.BigE
public import Mathri.Special.GammaInc.F32.Temme
import Mathri.Special.GammaInc.GStar16
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data
open Mathri.Erf (dq)

private theorem w2pi_ok : decodes w2pi (dq w2pi) = true ∧ |dq w2pi - 2 * 3.14159265358979323846| ≤ 1 / 2 ^ 51 := by decide +kernel

theorem rt_nr {A : Binary64} {a : ℝ} (hA : Nr 1 A a) (a8 : 8 ≤ a) (aM : a ≤ 2 ^ 128) : Nr 5 (rtF A) (1 / √(2 * Real.pi * a)) := by
  have a0 : 0 < a := by linarith only [a8]
  obtain ⟨h1, h2⟩ := w2pi_ok
  obtain ⟨f, v⟩ := of_decodes h1
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have pp := Real.pi_pos
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  have P : Nr 1 (c64 w2pi) (2 * Real.pi) := ⟨f, by rw [abs_of_pos (by positivity)], by
    rw [v]; push_cast at h2' ⊢
    obtain ⟨b1, b2⟩ := abs_le.1 h2'
    norm_num at b1 b2 p1 p2 ⊢
    rw [abs_le]; constructor <;> linarith only [b1, b2, p1, p2]⟩
  have m1 : 1 ≤ 2 * Real.pi * a := by
    have := mul_le_mul (by linarith only [p1] : 1 ≤ 2 * Real.pi) (by linarith only [a8] : 1 ≤ a) (by norm_num) (by positivity)
    linarith only [this]
  have m2 : 2 * Real.pi * a ≤ 2 ^ 131 := by
    have := mul_le_mul (by linarith only [p2] : 2 * Real.pi ≤ 8) aM a0.le (by norm_num)
    exact this.trans (by norm_num)
  have M := P.mul hA (mid_ge m1 (m2.trans (by norm_num))) (by norm_num)
  have R := Nr.sqrt M (Or.inr (mid_ge m1 (m2.trans (by norm_num)))) (by norm_num)
  have s1 : 1 ≤ √(2 * Real.pi * a) := Real.one_le_sqrt.2 m1
  have s2 : √(2 * Real.pi * a) ≤ 2 ^ 131 := (Real.sqrt_le_iff.2 ⟨by linarith only [m1], by
    have := mul_le_mul_of_nonneg_left m1 (by linarith only [m1] : 0 ≤ 2 * Real.pi * a); rw [mul_one] at this; rwa [pow_two]⟩).trans m2
  have O : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this
  have s0 : 0 < √(2 * Real.pi * a) := by linarith only [s1]
  exact (O.div R s0 (mid_of (n := 131) (by norm_num) (one_div_le_one_div_of_le s0 s2)
    ((div_le_self (by norm_num) s1).trans (by norm_num))) (by norm_num)).mono (by norm_num) le_rfl

theorem rt_near {A : Binary64} (fA : Fin64 A) (a8 : 8 ≤ val A) (aM : val A ≤ 2 ^ 128) : Nr 5 (rtF A) (1 / √(2 * Real.pi * val A)) :=
  rt_nr (Nr.exact fA (by linarith only [a8]) 1) a8 aM

theorem inv_nr {A : Binary64} {a : ℝ} (hA : Nr 1 A a) (a8 : 8 ≤ a) (aM : a ≤ 2 ^ 128) : Ab 2 (cN 1 / A) (1 / a) ((1 / 8 : ℚ) : ℝ) := by
  have a0 : 0 < a := by linarith only [a8]
  have O : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this
  refine (O.div hA a0 (mid_of (n := 128) (by norm_num) (one_div_le_one_div_of_le a0 aM)
    ((div_le_self (by norm_num) (by linarith only [a8])).trans (by norm_num))) (by norm_num)).mono (by norm_num) ?_
  push_cast; exact one_div_le_one_div_of_le (by norm_num) a8

theorem inv_near {A : Binary64} (fA : Fin64 A) (a8 : 8 ≤ val A) (aM : val A ≤ 2 ^ 128) : Ab 1 (cN 1 / A) (1 / val A) ((1 / 8 : ℚ) : ℝ) := by
  have a0 : 0 < val A := by linarith only [a8]
  have O : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this
  refine (O.div (Nr.exact fA a0.le 0) a0 (mid_of (n := 128) (by norm_num) (one_div_le_one_div_of_le a0 aM)
    ((div_le_self (by norm_num) (by linarith only [a8])).trans (by norm_num))) (by norm_num)).mono (by norm_num) ?_
  push_cast; exact one_div_le_one_div_of_le (by norm_num) a8

private theorem ws_ok : wsOK 1 w0 = true ∧ wsOK 1 w1 = true ∧ wsOK 1 w2 = true ∧ wsOK 1 w3 = true ∧ wsOK 1 w4 = true ∧ wsOK 1 w5 = true ∧
    wsOK 1 w6 = true ∧ wsOK 1 wG = true := by decide +kernel
private theorem ss_eq : s0 = w0.map dq ∧ s1 = w1.map dq ∧ s2 = w2.map dq ∧ s3 = w3.map dq ∧ s4 = w4.map dq ∧ s5 = w5.map dq ∧
    s6 = w6.map dq := by decide +kernel
private theorem sb_ok : ([s0, s1, s2, s3, s4, s5, s6].all fun s => decide (1 / 2 ^ 60 ≤ pabs s (1 / 3)) && decide (pabs s (1 / 3) ≤ 2 ^ 1)) = true ∧
    pabs s0 (1 / 3) + 1 / 8 * (pabs s1 (1 / 3) + 1 / 8 * (pabs s2 (1 / 3) + 1 / 8 * (pabs s3 (1 / 3) + 1 / 8 * (pabs s4 (1 / 3) +
      1 / 8 * (pabs s5 (1 / 3) + 1 / 8 * pabs s6 (1 / 3)))))) ≤ 3 / 5 := by decide +kernel
private theorem wG_ok : pabs (wG.map dq) (1 / 8) ≤ 6 / 5 ∧
    pabs (padd (wG.map dq) (psmul (-1) (1 :: gamT))) (1 / 8) ≤ 1 / 2 ^ 50 := by decide +kernel

/-- `S(1/a, w)`. -/
theorem sF_near {A W : Binary64} {w : ℝ} (fA : Fin64 A) (a8 : 8 ≤ val A) (aM : val A ≤ 2 ^ 128) (hW : Ab 3 W w |w|) (hw : |w| ≤ 1 / 3) :
    Ab 146 (sF A W) (sm (1 / val A) (s0 :: S1) w) (3 / 5) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, -⟩ := ws_ok
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := ss_eq
  obtain ⟨b, b'⟩ := sb_ok
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at b
  obtain ⟨⟨p0, q0⟩, ⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, ⟨p4, q4⟩, ⟨p5, q5⟩, ⟨p6, q6⟩⟩ := b
  have hW3 : Ab 3 W w ((1 / 3 : ℚ) : ℝ) := hW.mono le_rfl (by push_cast; exact hw)
  have E : ∀ {ws : List ℕ}, wsOK 1 ws = true → ws ≠ [] → ws.length ≤ 2 ^ 5 → Ab 129 (estF (sqs W 5) (cs64 ws)) (pv (ws.map dq) w)
      ((pabs (ws.map dq) (1 / 3) : ℚ) : ℝ) := fun h h' h'' => by
    have := est_words (l := 5) h h' h'' hW3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    rwa [show estC 5 0 3 = 129 by decide] at this
  have c : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ q := fun h => (Rat.cast_le (K := ℝ)).2 h
  have E0 := E o0 (by decide) (by decide)
  have E1 := E o1 (by decide) (by decide)
  have E2 := E o2 (by decide) (by decide)
  have E3 := E o3 (by decide) (by decide)
  have E4 := E o4 (by decide) (by decide)
  have E5 := E o5 (by decide) (by decide)
  have E6 := E o6 (by decide) (by decide)
  rw [← e0] at E0; rw [← e1] at E1; rw [← e2] at E2; rw [← e3] at E3; rw [← e4] at E4; rw [← e5] at E5; rw [← e6] at E6
  have al : Al 129 1 [estF (sqs W 5) (cs64 w0), estF (sqs W 5) (cs64 w1), estF (sqs W 5) (cs64 w2), estF (sqs W 5) (cs64 w3),
      estF (sqs W 5) (cs64 w4), estF (sqs W 5) (cs64 w5), estF (sqs W 5) (cs64 w6)]
      [pv s0 w, pv s1 w, pv s2 w, pv s3 w, pv s4 w, pv s5 w, pv s6 w] _ :=
    .cons E0 (by have := c p0; push_cast at this; exact this) (by have := c q0; push_cast at this; exact this) <|
    .cons E1 (by have := c p1; push_cast at this; exact this) (by have := c q1; push_cast at this; exact this) <|
    .cons E2 (by have := c p2; push_cast at this; exact this) (by have := c q2; push_cast at this; exact this) <|
    .cons E3 (by have := c p3; push_cast at this; exact this) (by have := c q3; push_cast at this; exact this) <|
    .cons E4 (by have := c p4; push_cast at this; exact this) (by have := c q4; push_cast at this; exact this) <|
    .cons E5 (by have := c p5; push_cast at this; exact this) (by have := c q5; push_cast at this; exact this) <|
    .cons E6 (by have := c p6; push_cast at this; exact this) (by have := c q6; push_cast at this; exact this) .nil
  have U := inv_near fA a8 aM
  have := est_near (sqs (cN 1 / A) 3) (1 / val A) ((1 / 8 : ℚ) : ℝ) 129 1 1 _ _ _ (by simp) (by change (7 : ℕ) ≤ 2 ^ 3; norm_num)
    (by change estC 3 129 1 ≤ 2 ^ 22; decide) (by change (1 + 3 : ℕ) ≤ 700; norm_num) al
    (pw_sqs 3 U (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [show estC (sqs (cN 1 / A) 3).length 129 1 = 146 from rfl] at this
  have e : sm (1 / val A) (s0 :: S1) w = pr [pv s0 w, pv s1 w, pv s2 w, pv s3 w, pv s4 w, pv s5 w, pv s6 w] (1 / val A) := by
    simp only [sm, S1, pr]
  rw [e]
  refine this.mono le_rfl ?_
  have b2 := c b'
  simp only [pr]
  push_cast at b2 ⊢
  linarith only [b2]

/-- The polynomial of `1/G(a)`. -/
private theorem gp_near {A : Binary64} {a : ℝ} (hA : Nr 1 A a) (a8 : 8 ≤ a) (aM : a ≤ 2 ^ 128) :
    Fin64 (estF (sqs (cN 1 / A) 3) (cs64 wG)) ∧
      |val (estF (sqs (cN 1 / A) 3) (cs64 wG)) - (1 + 1 / a * pv gamT (1 / a))| ≤ 1 / 2 ^ 46 := by
  obtain ⟨-, -, -, -, -, -, -, o⟩ := ws_ok
  obtain ⟨b1, b2⟩ := wG_ok
  have U := inv_nr hA a8 aM
  have u8 : |1 / a| ≤ ((1 / 8 : ℚ) : ℝ) := U.2.1
  have P := est_words (l := 3) o (by decide) (by decide) U (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
  rw [show estC 3 0 2 = 24 by decide] at P
  have h1 : ((pabs (wG.map dq) (1 / 8) : ℚ) : ℝ) ≤ 6 / 5 := by have := (Rat.cast_le (K := ℝ)).2 b1; push_cast at this ⊢; exact this
  have h2 : ((pabs (padd (wG.map dq) (psmul (-1) (1 :: gamT))) (1 / 8) : ℚ) : ℝ) ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 b2; push_cast at this ⊢; exact this
  have h3 := abs_pv_le u8 (padd (wG.map dq) (psmul (-1) (1 :: gamT)))
  have e : pv (padd (wG.map dq) (psmul (-1) (1 :: gamT))) (1 / a) = pv (wG.map dq) (1 / a) - (1 + 1 / a * pv gamT (1 / a)) := by
    rw [pv_padd, pv_psmul]; simp only [pv]; push_cast; ring
  rw [e] at h3
  have P2 := (P.mono le_rfl h1).2.2
  refine ⟨P.1, ?_⟩
  have s1 := abs_sub_le (val (estF (sqs (cN 1 / A) 3) (cs64 wG))) (pv (wG.map dq) (1 / a)) (1 + 1 / a * pv gamT (1 / a))
  norm_num at P2 h3 h2 s1 ⊢
  linarith only [P2, h3, h2, s1]

/-- `1/G(a)`. -/
theorem gi_near {A : Binary64} {a : ℝ} (hA : Nr 1 A a) (a8 : 8 ≤ a) (aM : a ≤ 2 ^ 128) :
    Rt (1 / 2 ^ 31) 0 (estF (sqs (cN 1 / A) 3) (cs64 wG)) (Real.exp (-lnG (a))) := by
  obtain ⟨f, p⟩ := gp_near hA a8 aM
  obtain ⟨g1, g2, -⟩ := gOK a8
  have eg : ((gamE : ℚ) : ℝ) = 7 / 2 ^ 34 := by unfold gamE; push_cast; norm_num
  rw [eg] at g1
  refine ⟨f, (Real.exp_pos _).le, ?_⟩
  have s2 := abs_sub_le (val (estF (sqs (cN 1 / A) 3) (cs64 wG))) (1 + 1 / a * pv gamT (1 / a)) (Real.exp (-lnG (a)))
  rw [abs_sub_comm (1 + 1 / a * pv gamT (1 / a)) (Real.exp (-lnG (a)))] at s2
  have n0 := eta_pos 0
  norm_num at p g1 g2 s2 ⊢
  linarith only [p, g1, g2, s2, n0]

/-- It is closer for `a ≥ 16`. -/
theorem gi16_near {A : Binary64} {a : ℝ} (hA : Nr 1 A a) (a16 : 16 ≤ a) (aM : a ≤ 2 ^ 128) :
    Rt (11 / 10 / 2 ^ 38) 0 (estF (sqs (cN 1 / A) 3) (cs64 wG)) (Real.exp (-lnG (a))) := by
  obtain ⟨f, p⟩ := gp_near hA (by linarith only [a16]) aM
  obtain ⟨-, g2, -⟩ := gOK (by linarith only [a16] : 8 ≤ a)
  have g1 := g16 a16
  refine ⟨f, (Real.exp_pos _).le, ?_⟩
  have s2 := abs_sub_le (val (estF (sqs (cN 1 / A) 3) (cs64 wG))) (1 + 1 / a * pv gamT (1 / a)) (Real.exp (-lnG (a)))
  rw [abs_sub_comm (1 + 1 / a * pv gamT (1 / a)) (Real.exp (-lnG (a)))] at s2
  have n0 := eta_pos 0
  norm_num at p g1 g2 s2 ⊢
  linarith only [p, g1, g2, s2, n0]

/-- The program's `e^-e/(√(2πa)·G(a))`, from an `E` within `d` of `e` and a `1/G` within `g`. -/
theorem dF_gen {K : Ker} (hK : KerOK K) {A E : Binary64} {a e d g : ℝ} (hA : Nr 1 A a) (a8 : 8 ≤ a) (aM : a ≤ 2 ^ 128)
    (e0 : 0 ≤ e) (fE : Fin64 E) (hE : |val E - e| ≤ d) (hd : d ≤ 1 / 2 ^ 30) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2 ^ 31)
    (G : Rt g 0 (estF (sqs (cN 1 / A) 3) (cs64 wG)) (Real.exp (-lnG (a)))) :
    Rt (d + g + 1 / 2 ^ 42) 2 (dF K A E) (Real.exp (-e) * (1 / √(2 * Real.pi * a)) * Real.exp (-lnG (a))) := by
  have a0 : 0 < a := by linarith only [a8]
  have d0 := (abs_nonneg _).trans hE
  have X := ex_rt hK (T := -E) (t := -e) (d := d) (neg_fin fE) (by rw [val_neg fE, ← neg_sub', abs_neg]; exact hE)
    (hd.trans (by norm_num)) (by linarith only [e0])
  have R := rt_nr hA a8 aM
  have r1 : 1 / √(2 * Real.pi * a) ≤ 1 := by
    refine (div_le_one (Real.sqrt_pos.2 (by positivity))).2 (Real.one_le_sqrt.2 ?_)
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le a0.le
    linarith only [this, a8]
  have ex1 : Real.exp (-e) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [e0])
  have M := X.mul (nr_rt R (by positivity) 0) (by positivity) (by norm_num at hd ⊢; linarith only [hd]) (by norm_num) (by norm_num)
    (ex1.trans (by norm_num)) (r1.trans (by norm_num)) (by norm_num)
  obtain ⟨-, -, g3⟩ := gOK a8
  have N := M.mul (G.mono le_rfl (Nat.zero_le 1)) (by positivity) (by norm_num at hd ⊢; linarith only [hd]) hg (hg'.trans (by norm_num))
    ((mul_le_mul ex1 r1 (by positivity) (by norm_num)).trans (by norm_num)) (g3.trans (by norm_num)) (by norm_num)
  refine N.mono ?_ le_rfl
  norm_num at hd hg' ⊢
  nlinarith only [hd, hg', d0, hg, mul_nonneg d0 hg, mul_le_mul hd hg' hg (by norm_num)]

/-- `D` for `a ≥ 8`, from an `E` within `d ≤ 2^-30`. -/
theorem dF_ok {K : Ker} (hK : KerOK K) {A E : Binary64} {l d : ℝ} (fA : Fin64 A) (a8 : 8 ≤ val A) (aM : val A ≤ 2 ^ 128) (l0 : 0 < l)
    (fE : Fin64 E) (hE : |val E - val A * phi l| ≤ d) (hd : d ≤ 1 / 2 ^ 30) :
    Rt (d + 33 / 2 ^ 36) 2 (dF K A E) (val A * l * dens (val A) (val A * l) / val A) := by
  have a0 : 0 < val A := by linarith only [a8]
  have h := dF_gen hK (Nr.exact fA a0.le 1) a8 aM (mul_nonneg a0.le (phi_nonneg l0)) fE hE hd (by norm_num) le_rfl (gi_near (Nr.exact fA a0.le 1) a8 aM)
  have e : val A * l * dens (val A) (val A * l) / val A = Real.exp (-(val A * phi l)) * (1 / √(2 * Real.pi * val A)) * Real.exp (-lnG (val A)) := by
    rw [dens_eq a0 l0, ee]; field_simp
  rw [e]
  exact h.mono (by norm_num; linarith only []) le_rfl

end Mathri.Special.GammaInc.F32
