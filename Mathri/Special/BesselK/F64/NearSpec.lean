/-
`K₀` and `K₁` near 0: the pairs `near0` and `near1` are within `29/2^59` of them, relatively, below 1/4
(`near0_spec`, `near1_spec`).
-/
module

public import Mathri.Special.BesselK.F64.Ser
public import Mathri.Special.BesselK.F64.Rcp
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What a pair near 0 satisfies. -/
structure NearOK (P : Binary64 × Binary64) (V : ℝ) : Prop where
  fp : Fin64 P.1
  fl : Fin64 P.2
  err : |val P.1 + val P.2 - V| ≤ 29 / 2 ^ 59 * V
  lo : |val P.2| ≤ V / 2 ^ 3
  pos : 0 < V

/-- `x²`, rounded. -/
theorem sq_near {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 1) :
    Fin64 (x * x) ∧ val (x * x) = Model.roundAt fmt (val x ^ 2) ∧ |val (x * x) - val x ^ 2| ≤ val x ^ 2 / 2 ^ 53 + 1 / 2 ^ 1000 := by
  have p : val x * val x ≤ 1 := (mul_le_mul h1 h1 h0.le (by norm_num)).trans (by norm_num)
  have a : |val x * val x| = val x * val x := abs_of_pos (mul_pos h0 h0)
  obtain ⟨f, v, e⟩ := op_mul fx fx (by rw [a]; exact p.trans (one_le_pow₀ (by norm_num)))
  rw [a] at e
  rw [pow_two]
  exact ⟨f, v, e.trans (le_of_eq (by ring))⟩

private theorem tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 ∧ (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 ∧ (0 : ℝ) < 1 / 2 ^ 1000 ∧ (0 : ℝ) < 1 / 2 ^ 998 :=
  ⟨one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num), one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num),
    by positivity, by positivity⟩

/-- `z·P`, `z ≈ s`, `P ≈ w`. -/
private theorem prod_near {z P s w e C : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hz : |z - s| ≤ s / 2 ^ 53 + 1 / 2 ^ 1000) (hP : |P - w| ≤ e) (hw : |w| ≤ C)
    (e1 : e ≤ 1 / 2 ^ 40) (hC : C ≤ 2 ^ 20) : |z * P - s * w| ≤ s * e + s * C / 2 ^ 53 + 1 / 2 ^ 79 := by
  obtain ⟨t1, -, t2, -⟩ := tiny
  have e0 := (abs_nonneg _).trans hP
  have C0 := (abs_nonneg _).trans hw
  have hP' : |P| ≤ C + e := (abs_le_of_sub hP).trans (by linarith only [hw])
  rw [show z * P - s * w = s * (P - w) + (z - s) * P by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg s0]
  have a := mul_le_mul_of_nonneg_left hP s0
  have b := mul_le_mul hz hP' (abs_nonneg _) (by positivity)
  have c : s * e ≤ 1 / 2 ^ 40 := (mul_le_mul s1 e1 e0 (by norm_num)).trans (by norm_num)
  have d : 1 / 2 ^ 1000 * (C + e) ≤ 1 / 2 ^ 100 * (2 ^ 20 + 1 / 2 ^ 40) := mul_le_mul t1 (add_le_add hC e1) (by positivity) (by positivity)
  rw [show (s / 2 ^ 53 + 1 / 2 ^ 1000) * (C + e) = s * C / 2 ^ 53 + s * e / 2 ^ 53 + 1 / 2 ^ 1000 * (C + e) by ring] at b
  generalize 1 / 2 ^ 1000 * (C + e) = D at *
  norm_num at a b c d ⊢; linarith only [a, b, c, d]

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

private theorem two1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 449 := by
  rw [show (1 : ℝ) / 2 ^ 449 = 2 ^ (-449 : ℤ) by rw [zpow_neg, one_div]; norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **`K₁`.** -/
theorem near1_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h0 : 1 / 2 ^ 449 ≤ val x) (h1 : val x ≤ 1 / 4) :
    NearOK (near1 b W x) (kR 1 (val x)) ∧ 1 ≤ kR 1 (val x) ∧ |val (near1 b W x).2| ≤ 26 / 100 + 1 / val x / 2 ^ 51 := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have hlo := two1022.trans h0
  obtain ⟨g0, g1, -⟩ := gK_near
  obtain ⟨-, m2, m3, m4⟩ := m_size hlo (h1.trans (by norm_num))
  obtain ⟨-, m6⟩ := m_quarter x0 h1 g0 g1
  rw [← m4] at m6
  obtain ⟨fm, em⟩ := lgM_spec b hI fx hlo (lt_of_le_of_lt h1 (by norm_num))
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / val x := ⟨_, rfl⟩
  have X4 : 4 ≤ X := by rw [hX, le_div_iff₀ x0]; linarith only [h1]
  have Xb : X ≤ 2 ^ 449 := by
    rw [hX, div_le_iff₀ x0]; rw [div_le_iff₀ (by positivity)] at h0; linarith only [h0]
  obtain ⟨fq, fr, -, -, r2, r3⟩ := rcp_spec b fx h0 (h1.trans (by norm_num)) hX
  obtain ⟨fz, vz, -⟩ := sq_near fx x0 (h1.trans (by norm_num))
  have s0 : 0 ≤ val x ^ 2 := by positivity
  have s1 : val x ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ x0.le h1 2).trans (by norm_num)
  obtain ⟨-, -, bA⟩ := (pol_spec b (n := 1) (by norm_num) fz vz s0 (s1.trans (by simp [rS]))).1
  obtain ⟨-, -, bB⟩ := (pol_spec b (n := 1) (by norm_num) fz vz s0 (s1.trans (by simp [rS]))).2
  obtain ⟨fP, eP⟩ := polM_spec b (n := 1) (by norm_num) fz vz s0 (s1.trans (by simp [rS])) fm (by linarith only [m3]) m2 em
  have ks := k1_ser (N := 6) x0 (by push_cast; linarith only [s1])
  obtain ⟨t0, t1⟩ := tl_le (N := 6) (t := 1 / 2 ^ 54) s0 s1 (by simp only [Nat.factorial]; norm_num)
  rw [← hX] at ks
  change |kR 1 (val x) - (X + val x * ((Real.log (val x) - gK) * sA 1 (val x ^ 2) + sB 1 (val x ^ 2)))| ≤ _ at ks
  rw [← hX]
  show NearOK ((rcp b x).1, ma b x (polM b 1 (lgM b W x) (x * x)) (rcp b x).2) _ ∧ _ ∧
    |val (ma b x (polM b 1 (lgM b W x) (x * x)) (rcp b x).2)| ≤ _
  set P := polM b 1 (lgM b W x) (x * x)
  set q := (rcp b x).1
  set r := (rcp b x).2
  set m := Real.log (val x) - gK
  set w := m * sA 1 (val x ^ 2) + sB 1 (val x ^ 2)
  have M0 := abs_nonneg m
  have hw : |w| ≤ |m| * (504 / 1000) + 255 / 1000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left bA M0
    simp only [mA, mB] at this bB; norm_num at this bB ⊢; linarith only [this, bB]
  have eP' : |val P - w| ≤ (|m| * 2091 + 603) / 2 ^ 63 := by simp only [cM, cN] at eP; exact_mod_cast eP
  obtain ⟨T, hT⟩ : ∃ T, T = tl 6 (val x ^ 2) := ⟨_, rfl⟩
  rw [← hT] at ks t0 t1
  clear_value m w P q r
  -- times `x`
  have y1 : |val x * val P - val x * w| ≤ 940 / 2 ^ 63 := by
    rw [← mul_sub, abs_mul, abs_of_pos x0]
    refine (mul_le_mul_of_nonneg_left eP' x0.le).trans ?_
    rw [show val x * ((|m| * 2091 + 603) / 2 ^ 63) = (val x * |m| * 2091 + val x * 603) / 2 ^ 63 by ring]
    exact div_le_div_of_nonneg_right (by linarith only [m6, h1]) (by positivity)
  have y2 : |val x * w| ≤ 2534 / 10000 := by
    rw [abs_mul, abs_of_pos x0]
    refine (mul_le_mul_of_nonneg_left hw x0.le).trans ?_
    rw [show val x * (|m| * (504 / 1000) + 255 / 1000) = val x * |m| * (504 / 1000) + val x * (255 / 1000) by ring]
    linarith only [m6, h1]
  have y3 : |kR 1 (val x) - (X + val x * w)| ≤ 1 / 2 ^ 55 := by
    refine ks.trans ?_
    have a : val x * (((|m| + 1) / ((6 : ℕ) + 1 : ℝ) + 1) * T) = (val x * |m| / 7 + val x * (8 / 7)) * T := by push_cast; ring
    rw [a]
    refine (mul_le_mul_of_nonneg_right (show val x * |m| / 7 + val x * (8 / 7) ≤ 1 / 2 by linarith only [m6, h1]) t0).trans ?_
    norm_num at t1 ⊢; linarith only [t1]
  have y4 := abs_le_of_sub y1
  obtain ⟨-, n2, -, n4⟩ := tiny
  have b9 : (2 : ℝ) ^ 449 * 4 ≤ 2 ^ 900 := by norm_num
  obtain ⟨fl, el⟩ := ma_wide b fx fP fr (y4.trans (by norm_num at y2 ⊢; linarith only [y2]))
    (r2.trans (by norm_num at b9 Xb ⊢; linarith only [Xb, b9, X4]))
  have y5 := abs_add_le (val x * val P) (val r)
  have y6 := abs_le_of_sub el
  have K0 : X - 26 / 100 ≤ kR 1 (val x) := by
    have a := (abs_le.1 y3).1; have c := (abs_le.1 y2).1; norm_num at a c ⊢; linarith only [a, c]
  generalize (1 : ℝ) / 2 ^ 998 = η at *
  refine ⟨⟨fq, fl, ?_, ?_, by linarith only [K0, X4]⟩, by linarith only [K0, X4], ?_⟩
  · show |val q + val (ma b x P r) - kR 1 (val x)| ≤ _
    rw [show val q + val (ma b x P r) - kR 1 (val x) = (val q + val r - X) + (val (ma b x P r) - (val x * val P + val r)) +
      (val x * val P - val x * w) - (kR 1 (val x) - (X + val x * w)) by ring]
    have a1 := abs_le.1 r3; have a2 := abs_le.1 el; have a3 := abs_le.1 y1; have a4 := abs_le.1 y3
    norm_num [-abs_mul] at a1 a2 a3 a4 y2 y4 y5 r2 n2 K0 ⊢
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, y2, y4, y5, r2, n2, K0, X4]
  · show |val (ma b x P r)| ≤ _
    norm_num [-abs_mul] at y2 y4 y5 y6 r2 n2 K0 ⊢
    linarith only [y2, y4, y5, y6, r2, n2, K0, X4]
  · norm_num [-abs_mul] at y2 y4 y5 y6 r2 n2 K0 ⊢
    linarith only [y2, y4, y5, y6, r2, n2, X4]

/-- `-m` as a pair. -/
private theorem negM (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h0 : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x < 1) :
    let L := lnPair b W x
    let S := t2s (d64 wGH) (-L.1)
    let R := S.2 + (d64 wGL - L.2)
    let M := |Real.log (val x) - gK|
    Fin64 S.1 ∧ Fin64 R ∧ |val S.1 + val R - M| ≤ (M + 1) / 2 ^ 60 ∧ |val R| ≤ (M + 1) / 2 ^ 10 := by
  intro L S R M
  obtain ⟨m1, m2, m3, m4⟩ := m_size h0 h1.le
  obtain ⟨-, g1, gg, fG, fg, gl, G0, G1⟩ := gK_near
  obtain ⟨f1, f2, e, d⟩ := lnPair_near b hI fx h0 (log_far ((two_zpow_pos _).trans_le h0) (below_one fx h1))
  change M = _ at m4
  change _ ≤ M at m1
  change M ≤ _ at m2
  change _ ≤ M at m3
  change |val L.1 + val L.2 - _| ≤ _ at e
  change |val L.2| ≤ _ at d
  set ℓ := Real.log (val x)
  have l0 := abs_nonneg ℓ
  have big : (4000 : ℝ) ≤ 2 ^ 900 := by norm_num
  have big' : (4000 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have ti := tiny.1
  have k1 : |val L.1| ≤ M * (1 + 1 / 2 ^ 10) := by
    have a := abs_le.1 e; have c := abs_le.1 d; have h := le_abs_self ℓ; have h' := neg_abs_le ℓ
    rw [abs_le]; norm_num at a c ⊢; constructor <;> linarith only [a.1, a.2, c.1, c.2, h, h', m1, l0]
  obtain ⟨fS, fE, vS, sS⟩ := t2s_spec fG (neg_fin f1) (by rw [abs_of_nonneg G0]; linarith only [G1, big])
    (by rw [val_neg f1, abs_neg]; norm_num at k1 ⊢; linarith only [k1, m2, big, m3])
  rw [val_neg f1] at vS sS
  have hE : |val S.2| ≤ 1 / 2 ^ 53 * |val (d64 wGH) + -val L.1| + 1 / 2 ^ 1000 := by
    have := rerr (val (d64 wGH) + -val L.1)
    rw [← vS] at this
    rw [show val S.2 = -(val S.1 - (val (d64 wGH) + -val L.1)) by linarith only [sS], abs_neg]
    exact this
  have k3 := abs_add_le (val (d64 wGH)) (-val L.1)
  rw [abs_neg, abs_of_nonneg G0] at k3
  have k4 := abs_sub (val (d64 wGL)) (val L.2)
  obtain ⟨f3, -, e3⟩ := op_sub fg f2 (k4.trans (by norm_num at gl d ⊢; linarith only [gl, d, m1, m2, big']))
  have e3' := abs_le_of_sub e3
  have k5 := abs_add_le (val S.2) (val (d64 wGL - L.2))
  obtain ⟨f4, -, e4⟩ := op_add fE f3 (k5.trans (by
    norm_num at hE k3 k4 e3' gl d k1 G1 ti ⊢; linarith only [hE, k3, k4, e3', gl, d, k1, G1, m1, m2, big', ti]))
  have e4' := abs_le_of_sub e4
  generalize (1 : ℝ) / 2 ^ 1000 = η at *
  refine ⟨fS, f4, ?_, ?_⟩
  · show |val S.1 + val (S.2 + (d64 wGL - L.2)) - M| ≤ _
    rw [show val S.1 + val (S.2 + (d64 wGL - L.2)) - M = (val (S.2 + (d64 wGL - L.2)) - (val S.2 + val (d64 wGL - L.2))) +
      (val (d64 wGL - L.2) - (val (d64 wGL) - val L.2)) + (val (d64 wGH) + val (d64 wGL) - gK) - (val L.1 + val L.2 - ℓ) by
        linear_combination sS - m4]
    have a1 := abs_le.1 e4; have a2 := abs_le.1 e3; have a3 := abs_le.1 gg; have a4 := abs_le.1 e
    rw [abs_le]
    norm_num at a1 a2 a3 a4 hE k3 k4 k5 e3' gl d k1 G1 ti ⊢
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, hE, k3, k4, k5, e3', gl, d, k1, G1, m1, ti, m3]
  · show |val (S.2 + (d64 wGL - L.2))| ≤ _
    norm_num at e4' hE k3 k4 k5 e3' gl d k1 G1 ti ⊢
    linarith only [e4', hE, k3, k4, k5, e3', gl, d, k1, G1, m1, ti, m3]

/-- **`K₀`.** -/
theorem near0_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h0 : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≤ 1 / 4) :
    NearOK (near0 b W x) (kR 0 (val x)) ∧ 1 ≤ kR 0 (val x) ∧ kR 0 (val x) ≤ 2 ^ 10 := by
  have x0 : 0 < val x := (two_zpow_pos _).trans_le h0
  obtain ⟨g0, g1, -⟩ := gK_near
  obtain ⟨-, m2, m3, m4⟩ := m_size h0 (h1.trans (by norm_num))
  obtain ⟨m5, m6⟩ := m_quarter x0 h1 g0 g1
  obtain ⟨fS, fR, eS, bR⟩ := negM b hI fx h0 (lt_of_le_of_lt h1 (by norm_num))
  obtain ⟨fz, vz, ez⟩ := sq_near fx x0 (h1.trans (by norm_num))
  have s0 : 0 ≤ val x ^ 2 := by positivity
  have s1 : val x ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ x0.le h1 2).trans (by norm_num)
  have ks := k0_ser (N := 7) x0 (by norm_num) (by push_cast; linarith only [s1])
  rw [show sm a0 7 (val x ^ 2) = 1 + val x ^ 2 * sA 0 (val x ^ 2) by
      rw [sm_succ]; simp [sA, a0, icQ],
    show sm b0 7 (val x ^ 2) = val x ^ 2 * sB 0 (val x ^ 2) by
      rw [sm_succ]; simp [sB, b0, hQ]] at ks
  obtain ⟨t0, t1⟩ := tl_le (N := 7) (t := 1 / 2 ^ 66) s0 s1 (by simp only [Nat.factorial]; norm_num)
  rw [← m4] at ks m6
  rw [show Real.log (val x) - gK = -|Real.log (val x) - gK| by rw [m4]; ring] at m5
  unfold near0
  dsimp only at eS bR fS fR ⊢
  set S := (t2s (d64 wGH) (-(lnPair b W x).1)).1
  set R := (t2s (d64 wGH) (-(lnPair b W x).1)).2 + (d64 wGL - (lnPair b W x).2)
  generalize hM : |Real.log (val x) - gK| = M at *
  have M0 : 1501 / 1000 ≤ M := by linarith only [m5]
  have aM : |M| = M := abs_of_nonneg (by linarith only [M0])
  obtain ⟨n1, n2, n3, n4⟩ := tiny
  have big' : (4000 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have big : (4000 : ℝ) ≤ 2 ^ 900 := by norm_num
  have eS' := abs_le_of_sub eS
  rw [aM] at eS'
  obtain ⟨fm, -, em⟩ := op_add fS fR (eS'.trans (by norm_num; linarith only [m2, big']))
  have em' : |val (S + R) - M| ≤ (65 / 64 * |M| + 3 / 25) / 2 ^ 53 := by
    rw [aM, show val (S + R) - M = (val (S + R) - (val S + val R)) + (val S + val R - M) by ring]
    refine (abs_add_le _ _).trans ?_
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at em eS eS' n1 ⊢; linarith only [em, eS, eS', n1, M0]
  obtain ⟨-, -, bA⟩ := (pol_spec b (n := 0) (by norm_num) fz vz s0 (s1.trans (by simp [rS]))).1
  obtain ⟨-, -, bB⟩ := (pol_spec b (n := 0) (by norm_num) fz vz s0 (s1.trans (by simp [rS]))).2
  obtain ⟨fP, eP⟩ := polM_spec b (n := 0) (by norm_num) fz vz s0 (s1.trans (by simp [rS])) fm (by rw [aM]; linarith only [M0])
    (by rw [aM]; exact m2) em'
  rw [aM] at eP
  set P := polM b 0 (S + R) (x * x)
  set s := val x ^ 2
  obtain ⟨w, hw0⟩ : ∃ w, w = M * sA 0 s + sB 0 s := ⟨_, rfl⟩
  rw [← hw0] at eP
  have hw : |w| ≤ M * (251 / 1000) + 2515 / 10000 := by
    rw [hw0]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, aM]
    have := mul_le_mul_of_nonneg_left bA (by linarith only [M0] : 0 ≤ M)
    simp only [mA, mB] at this bB; norm_num at this bB ⊢; linarith only [this, bB]
  have eP' : |val P - w| ≤ (M * 1557 + 1071) / 2 ^ 63 := by simp only [cM, cN] at eP; exact_mod_cast eP
  have sM : s * M ≤ 94 / 1000 := by
    rw [show s * M = val x * (val x * M) by simp only [s]; ring]
    exact (mul_le_mul h1 m6 (mul_nonneg x0.le (by linarith only [M0])) (by norm_num)).trans (by norm_num)
  have y1 := prod_near s0 (s1.trans (by norm_num)) ez eP' hw (by norm_num; linarith only [m2]) (by norm_num; linarith only [m2])
  have y1' : |val (x * x) * val P - s * w| ≤ 256 / 2 ^ 63 := by
    refine y1.trans ?_
    rw [show s * ((M * 1557 + 1071) / 2 ^ 63) + s * (M * (251 / 1000) + 2515 / 10000) / 2 ^ 53 + 1 / 2 ^ 79 =
      (s * M * 1557 + s * 1071) / 2 ^ 63 + (s * M * (251 / 1000) + s * (2515 / 10000)) / 2 ^ 53 + 1 / 2 ^ 79 by ring]
    norm_num; linarith only [sM, s1]
  have y2 : |s * w| ≤ 394 / 10000 := by
    rw [abs_mul, abs_of_nonneg s0]
    refine (mul_le_mul_of_nonneg_left hw s0).trans ?_
    rw [show s * (M * (251 / 1000) + 2515 / 10000) = s * M * (251 / 1000) + s * (2515 / 10000) by ring]
    linarith only [sM, s1]
  have y3 : |kR 0 (val x) - (M + s * w)| ≤ (M + 7) / 2 ^ 65 := by
    rw [show M + s * w = M * (1 + s * sA 0 s) + s * sB 0 s by rw [hw0]; ring]
    refine ks.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 (by norm_num)) (by push_cast; linarith only [M0])).trans (le_of_eq ?_))
    push_cast; ring
  clear_value s P S R
  have y4 := abs_le_of_sub y1'
  have K0 : M - 4 / 100 ≤ kR 0 (val x) := by
    have a := (abs_le.1 y3).1; have c := (abs_le.1 y2).1; norm_num at a c ⊢; linarith only [a, c, m2]
  obtain ⟨fl, el⟩ := ma_wide b fz fP fR (y4.trans (by norm_num at y2 ⊢; linarith only [y2, big]))
    (bR.trans (by norm_num at big ⊢; linarith only [m2, big]))
  have y5 := abs_add_le (val (x * x) * val P) (val R)
  have y6 := abs_le_of_sub el
  generalize (1 : ℝ) / 2 ^ 998 = η at *
  have K1 : kR 0 (val x) ≤ M + 4 / 100 := by
    have a := (abs_le.1 y3).2; have c := (abs_le.1 y2).2; norm_num at a c ⊢; linarith only [a, c, m2]
  refine ⟨⟨fS, fl, ?_, ?_, by linarith only [K0, M0]⟩, by linarith only [K0, M0], K1.trans (by norm_num; linarith only [m2])⟩
  · show |val S + val (ma b (x * x) P R) - kR 0 (val x)| ≤ _
    rw [show val S + val (ma b (x * x) P R) - kR 0 (val x) = (val S + val R - M) + (val (ma b (x * x) P R) - (val (x * x) * val P + val R)) +
      (val (x * x) * val P - s * w) - (kR 0 (val x) - (M + s * w)) by ring]
    have a1 := abs_le.1 eS; have a2 := abs_le.1 el; have a3 := abs_le.1 y1'; have a4 := abs_le.1 y3
    norm_num [-abs_mul] at a1 a2 a3 a4 y2 y4 y5 bR n2 K0 ⊢
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, y2, y4, y5, bR, n2, K0, M0]
  · show |val (ma b (x * x) P R)| ≤ _
    norm_num [-abs_mul] at y2 y4 y5 y6 bR n2 K0 ⊢
    linarith only [y2, y4, y5, y6, bR, n2, K0, M0]

end

end Mathri.Special.BesselK.F64
