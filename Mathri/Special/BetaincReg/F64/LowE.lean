/-
The exponent `a·(U - log(1 + U)) + b·(V - log(1 + V))`, `U = D/a`, `V = -D/b`, `D = (a + b)x - a`, as the program computes it from numbers scaled by
`s` (`loE_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.LowU
public import Mathri.Special.BetaincReg.F64.PhiL
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1 + U = (a + b)x/a`: `r = (a + b)s`, `x` scaled by `f`, `af = a·s·f`. -/
def loO (b : Bool) (r x : Pair) (af : Binary64) : Pair := pDivN b (pMul b r x) (af, d64 0)

/-- The exponent: `d`, `d·s`, the two parameters and them scaled. -/
noncomputable def loE (b : Bool) (d ds : Pair) (a as c cs : Binary64) (o : Pair) : Pair :=
  let v := pDivN b (pNeg ds) (cs, d64 0)
  pAd2 (eph b d a (pDivN b ds (as, d64 0)) o) (eph b (pNeg d) c v (pAd2 (d64 0x3ff0000000000000, d64 0) v))

variable {r x d ds o : Pair} {af a as c cs : Binary64} {X R F U V D D0 D1 s k : ℝ}

theorem loO_spec (b : Bool) (hr : Dw 0 r R) (hx : Dw 0 x X) (ff : Fin64 af) (r0 : 1 / 2 ^ 397 ≤ R) (r1 : R ≤ 2 ^ 625) (x0 : 1 / 2 ^ 881 ≤ X) (x1 : X ≤ 2 ^ 200)
    (f0 : 1 / 2 ^ 397 ≤ val af) (f1 : val af ≤ 2 ^ 824) (hU : 1 + U = R * X / val af) (u0 : 1 / 2 ^ 399 ≤ 1 + U) (u1 : 1 + U ≤ 2 ^ 601) :
    Dw 8 (loO b r x af) (1 + U) ∧ Nm (loO b r x af) := by
  have hq := (Dw.single ff d64_zero.1 d64_zero.2).1
  have fp : 0 < val af := lt_of_lt_of_le (by positivity) f0
  have rp : 0 < R := lt_of_lt_of_le (by positivity) r0
  have xp : 0 < X := lt_of_lt_of_le (by positivity) x0
  have rg : ∀ {z : ℝ}, 1 / 2 ^ 890 ≤ z → z ≤ 2 ^ 890 → Rg z := fun {z} h1 h2 => by
    have : 0 < z := lt_of_lt_of_le (by positivity) h1
    exact ⟨by rwa [abs_of_pos this], by rwa [abs_of_pos this]⟩
  have pr : R * X = (1 + U) * val af := by rw [hU]; field_simp
  have p0 : 1 / 2 ^ 890 ≤ R * X := by
    rw [pr]; exact le_trans (by norm_num) (mul_le_mul u0 f0 (by positivity) (le_trans (by positivity) u0))
  have p1 : R * X ≤ 2 ^ 890 := (mul_le_mul r1 x1 xp.le (by positivity)).trans (by norm_num)
  have m := (Dw.mul b hr hx (by norm_num) (by norm_num) (rg (le_trans (by norm_num) r0) (r1.trans (by norm_num)))
    (rg (le_trans (by norm_num) x0) (x1.trans (by norm_num))) (rg p0 p1)).1
  have q := Dw.div b m hq (by norm_num) (by norm_num) (by norm_num) le_rfl (rg p0 p1) (rg (le_trans (by norm_num) f0) (f1.trans (by norm_num)))
    (by rw [← hU]; exact rg (le_trans (by norm_num) u0) (u1.trans (by norm_num)))
  rw [← hU] at q
  exact ⟨q.1.mono (by norm_num), q.2⟩

theorem loE_spec (b : Bool) (hd : Dw 0 d D0) (hds : Dw 0 ds D1) (fa : Fin64 a) (fc : Fin64 c) (fas : Fin64 as) (fcs : Fin64 cs) (vas : val as = val a * s)
    (vcs : val cs = val c * s) (s0 : 1 / 2 ^ 400 ≤ s) (s1 : s ≤ 1) (a0 : 8 ≤ val a) (c0 : 8 ≤ val c) (a1 : val a * s ≤ 2 ^ 624) (c1 : val c * s ≤ 2 ^ 624)
    (e0 : |D0 - D| ≤ 1 / 2 ^ 90 * |D| + 1 / 2 ^ 107) (e1 : |D1 - D * s| ≤ (1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) * s + 1 / 2 ^ 1000) (hD : |D| ≤ 2 ^ 599)
    (hU : U = D / val a) (hV : V = -D / val c) (ho : Dw 8 o (1 + U)) (no : Nm o) (u0 : 1 / 2 ^ 399 ≤ 1 + U) (v0 : -(1 / 2) ≤ V)
    (A1 : 1 / 17 ≤ |U| → val a ≤ 2 ^ 40) (C1 : 1 / 17 ≤ |V| → val c ≤ 2 ^ 40) (b1 : val a * (U - Real.log (1 + U)) ≤ 2 ^ 890)
    (b2 : val c * (V - Real.log (1 + V)) ≤ 2 ^ 890) :
    Da (1 / 2 ^ 66 * (val a * (U - Real.log (1 + U)) + val c * (V - Real.log (1 + V))) + 1 / 2 ^ 101 * (|U| + |V|) + 5 / 2 ^ 201)
      (loE b d ds a as c cs o) (val a * (U - Real.log (1 + U)) + val c * (V - Real.log (1 + V))) := by
  have ap : 0 < val a := by linarith only [a0]
  have cp : 0 < val c := by linarith only [c0]
  have dv : ∀ {z : ℝ}, 8 ≤ z → |D / z| ≤ 2 ^ 600 := fun {z} h => by
    have zp : 0 < z := by linarith only [h]
    rw [abs_div, abs_of_pos zp]
    exact (div_le_self (abs_nonneg _) (by linarith only [h])).trans (hD.trans (by norm_num))
  have aU : |U| ≤ 2 ^ 600 := hU ▸ dv a0
  have aV : |V| ≤ 2 ^ 600 := by rw [hV, neg_div, abs_neg]; exact dv c0
  have hD0 : |D0| ≤ 2 ^ 600 := by
    have t := abs_add_le (D0 - D) D
    rw [sub_add_cancel] at t
    norm_num at t e0 hD ⊢; linarith only [t, e0, hD]
  obtain ⟨U0, δ, hu, δ0, δ1, δ2, eu⟩ := lowU b hds fas vas s0 a0 a1 e1 (hD.trans (by norm_num)) s1
  have n1 : |-D1 - -D * s| ≤ (1 / 2 ^ 100 * |(-D)| + 1 / 2 ^ 108) * s + 1 / 2 ^ 1000 := by
    rw [show -D1 - -D * s = -(D1 - D * s) by ring, abs_neg, abs_neg]; exact e1
  obtain ⟨V0, δ', hv, δ0', δ1', δ2', ev⟩ := lowU b (Dw.neg hds) fcs vcs s0 c0 c1 n1 (by rw [abs_neg]; exact hD.trans (by norm_num)) s1
  rw [← hU] at eu
  rw [← hV] at ev
  have e0' : |-D0 - -D| ≤ 1 / 2 ^ 90 * |(-D)| + 1 / 2 ^ 107 := by rw [show -D0 - -D = -(D0 - D) by ring, abs_neg, abs_neg]; exact e0
  have wk : ∀ {z : ℝ}, 1 / 2 ^ 91 * |z| ≤ 1 / 2 ^ 90 * |z| := fun {z} => mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg z)
  have g1 := eph_spec b hd hu ho no (by norm_num) (by norm_num) (by linarith only [u0, (by positivity : (0 : ℝ) < 1 / 2 ^ 399)]) u0 aU hD0 fa (by linarith only [a0]) A1
    (by rw [hU]; field_simp) e0 δ0 δ1 δ2 (eu.trans (by linarith only [wk (z := U)]))
  -- `1 + V`
  have i1 : 3 / 2 ^ 109 / val c ≤ 3 / 2 ^ 109 / 8 := div_le_div_of_nonneg_left (by positivity) (by norm_num) c0
  have ev' : |V0 - V| ≤ 1 / 2 ^ 91 * |V| + 1 / 2 ^ 110 := ev.trans (by
    generalize 3 / 2 ^ 109 / val c = q at i1 ⊢
    norm_num at i1 δ1' ⊢; linarith only [i1, δ1'])
  have hv' : Da (1 / 2 ^ 91 * |V| + 1 / 2 ^ 110) (pDivN b (pNeg ds) (cs, d64 0)) V := (Da.to hv ev').mono (by rw [zero_div, zero_mul, zero_add])
  have one := (Dw.single d64_one.1 d64_zero.1 d64_zero.2).1
  rw [d64_one.2] at one
  have v2 := abs_nonneg V
  have big : (2 : ℝ) ^ 600 * 4 ≤ 2 ^ 899 := by norm_num
  have big2 : (4 : ℝ) ≤ 2 ^ 600 := by norm_num
  obtain ⟨w1, w2⟩ := Da.add one hv' (by rw [abs_one]; norm_num) (by
    generalize (2 : ℝ) ^ 600 = t1 at aV big big2
    generalize (2 : ℝ) ^ 899 = t2 at big ⊢
    norm_num; linarith only [aV, big, big2, v2])
  have v3 : |V| ≤ 1 + V := abs_le.2 ⟨by linarith only [v0], by linarith only [v0]⟩
  have p1 : 0 < 1 + V := by linarith only [v0]
  have a3 : |1 + V| = 1 + V := abs_of_pos p1
  have w1' : Dw (2 ^ 10) (pAd2 (d64 0x3ff0000000000000, d64 0) (pDivN b (pNeg ds) (cs, d64 0))) (1 + V) := by
    refine Da.mono w1 ?_
    rw [a3, abs_one]; norm_num; linarith only [v3, v0, v2]
  have w2' := w2 (by rw [a3, abs_one]; norm_num; linarith only [v3, v0]) (by rw [a3, abs_one]; norm_num; linarith only [v3, v0])
  have g2 := eph_spec b (Dw.neg hd) hv w1' w2' (by norm_num) le_rfl (by linarith only [v0]) (le_trans (by norm_num) (by linarith only [v0] : (1 : ℝ) / 2 ≤ 1 + V)) aV
    (by rw [abs_neg]; exact hD0) fc (by linarith only [c0]) C1 (by rw [hV]; field_simp) e0' δ0' δ1' δ2' (ev.trans (by linarith only [wk (z := V)]))
  have q1 := mul_nonneg ap.le (psi_lo (U := U) (by linarith only [u0, (by positivity : (0 : ℝ) < 1 / 2 ^ 399)])).1
  have q2 := mul_nonneg cp.le (psi_lo (U := V) (by linarith only [v0])).1
  show Da _ (pAd2 _ _) _
  have u2 := abs_nonneg U
  generalize val a * (U - Real.log (1 + U)) = Φ1 at *
  generalize val c * (V - Real.log (1 + V)) = Φ2 at *
  have B : (2 : ℝ) ^ 890 * 4 ≤ 2 ^ 899 := by norm_num
  have B2 : (2 : ℝ) ^ 600 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have sz : ∀ {Φ z : ℝ}, 0 ≤ Φ → Φ ≤ 2 ^ 890 → |z| ≤ 2 ^ 600 → |Φ| + (1 / 2 ^ 67 * Φ + 1 / 2 ^ 102 * |z| + 1 / 2 ^ 200) ≤ 2 ^ 899 := fun {Φ z} h1 h2 h3 => by
    rw [abs_of_nonneg h1]
    generalize (2 : ℝ) ^ 890 = t1 at *
    generalize (2 : ℝ) ^ 899 = t2 at *
    generalize (2 : ℝ) ^ 600 = t3 at *
    norm_num; linarith only [h1, h2, h3, B, B2, big2]
  refine Da.mono (Da.add g1 g2 (sz q1 b1 aU) (sz q2 b2 aV)).1 ?_
  rw [abs_of_nonneg q1, abs_of_nonneg q2]
  norm_num; linarith only [q1, q2, u2, v2]

end Mathri.Special.BetaincReg.F64
