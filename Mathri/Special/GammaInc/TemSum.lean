/-
The sum of Temme's form, `G = erfcx(s)/2 ± S/√a`, `S < 0`, in double-double: the program `temSum` and its
error (`temSum_near`).
-/
module

public import Mathri.Special.GammaInc.TemLow
public import Mathri.Special.GammaInc.VInv
public import Mathri.Special.GammaInc.VCell
public import Mathri.Special.GammaInc.Pair
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `erfcx(s)·(3 + s)/2` in two words from the pair `v` of `1/(3 + s)`. -/
def temRow (b : Bool) (v : Binary64 × Binary64) : List Binary64 :=
  let k := vK b v.1
  ecRow b (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 7#64).toNat (vT b v.1 v.2 (vN k))

def temSum (b : Bool) (sg z zl S Se g ge : Binary64) : Binary64 × Binary64 :=
  let d := vDen z zl
  let v := vInv b d.1 d.2
  let r := temRow b v
  pSum sg (pMul b (r.getD 2 (SL.word 0)) (r.getD 0 (SL.word 0)) v.1 v.2) (pMul b S Se g ge)

/-- The row, with its relative errors. -/
theorem temRow_near (b : Bool) {v : Binary64 × Binary64} {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 28) (f1 : Fin64 v.1) (f2 : Fin64 v.2)
    (h1 : |val v.1 - 1 / (3 + s)| ≤ 1 / 2 ^ 50 * (1 / (3 + s))) (h2 : |val v.2| ≤ 1 / 2 ^ 50 * (1 / (3 + s)))
    (h3 : |val v.1 + val v.2 - 1 / (3 + s)| ≤ 1 / 2 ^ 62 * (1 / (3 + s))) :
    29 / 100 ≤ erfcx s * (3 + s) / 2 ∧ ∃ e, e ≤ 106 / 100 / 2 ^ 53 * (erfcx s * (3 + s) / 2) ∧ (92 / 100 ≤ s → e ≤ 93 / 100 / 2 ^ 53 * (erfcx s * (3 + s) / 2)) ∧
      (4 ≤ s → e ≤ 80 / 100 / 2 ^ 53 * (erfcx s * (3 + s) / 2)) ∧
      PNear ((temRow b v).getD 2 (SL.word 0)) ((temRow b v).getD 0 (SL.word 0)) (erfcx s * (3 + s) / 2) e := by
  have D0 : 0 < 3 + s := by linarith only [s0]
  have V1 : 1 / (3 + s) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith only [s0])
  have V2 : 1 / 31 ≤ 1 / (3 + s) := one_div_le_one_div_of_le D0 (by linarith only [s1])
  have V4 : 4 ≤ s → 1 / (3 + s) ≤ 1 / 7 := fun h => one_div_le_one_div_of_le (by norm_num) (by linarith only [h])
  have V6 : 92 / 100 ≤ s → 1 / (3 + s) ≤ 100 / 392 := fun h => by
    rw [div_le_div_iff₀ D0 (by norm_num)]; linarith only [h]
  have ea : ∀ n : ℕ, ecArg n s = n / 4 - 6 * (1 / (3 + s)) := fun n => by unfold ecArg; ring
  unfold temRow
  generalize 1 / (3 + s) = V at *
  have a1 := abs_le.1 h1
  have m1 : 1 / 2 ^ 50 * V ≤ 1 / 2 ^ 50 * (1 / 3) := mul_le_mul_of_nonneg_left V1 (by positivity)
  have n3 : 1 / 2 ^ 62 * V ≤ 1 / 2 ^ 62 * (1 / 3) := mul_le_mul_of_nonneg_left V1 (by positivity)
  have c1 : (1 : ℝ) / 2 ^ 50 * (1 / 3) ≤ 1 / 2000 := by norm_num
  have v1 : 1 / 32 ≤ val v.1 := by linarith only [a1.1, m1, c1, V2]
  have v2 : val v.1 ≤ 334 / 1000 := by linarith only [a1.2, m1, c1, V1]
  obtain ⟨n, n1, n8, fn, vn, hn, e1, e2⟩ := vK_near b f1 v1 v2
  have ve : |val v.2| ≤ 1 / 2 ^ 51 := h2.trans ((mul_le_mul_of_nonneg_left V1 (by positivity)).trans (by norm_num))
  obtain ⟨ft, et⟩ := vT_near b f1 f2 fn v1 v2 vn n8 e1 e2 ve
  have em : ∀ t, ecRow b (n % 8) t = ecRow b n t := fun t => by unfold ecRow; rw [Nat.mod_mod]
  simp only [hn, em]
  have p1 : |ecArg n s| ≤ 1 / 8 + 1 / 2 ^ 43 := by
    have t := abs_sub ((24 * val v.1 - n) / 4) (6 * (val v.1 - V))
    rw [show (24 * val v.1 - n) / 4 - 6 * (val v.1 - V) = -(n / 4 - 6 * V) by ring, abs_neg, ← ea, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 6)] at t
    have c : (1 / 2 + 1 / 2 ^ 46) / 4 + 6 * (1 / 2 ^ 50 * (1 / 3)) ≤ (1 : ℝ) / 8 + 1 / 2 ^ 43 := by norm_num
    linarith only [t, e1, h1, m1, c]
  have p2 : |val (vT b v.1 v.2 (vN (vK b v.1))) - ecArg n s| ≤ 1 / 2 ^ 56 + 1 / 2 ^ 60 := by
    have t := abs_sub (val (vT b v.1 v.2 (vN (vK b v.1))) - (n / 4 - 6 * (val v.1 + val v.2))) (6 * (val v.1 + val v.2 - V))
    rw [show val (vT b v.1 v.2 (vN (vK b v.1))) - (n / 4 - 6 * (val v.1 + val v.2)) - 6 * (val v.1 + val v.2 - V) =
      val (vT b v.1 v.2 (vN (vK b v.1))) - (n / 4 - 6 * V) by ring, ← ea, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at t
    have c : (1 / 2 ^ 56 + 1 / 2 ^ 98) + 6 * (1 / 2 ^ 62 * (1 / 3)) ≤ (1 : ℝ) / 2 ^ 56 + 1 / 2 ^ 60 := by norm_num
    linarith only [t, et, h3, n3, c]
  have R := er_near b n1 n8 ft s0 (by linarith only [s1]) p1 p2
  obtain ⟨q0, l0⟩ := er_lo s0 R
  obtain ⟨e, r1, r2, r6, r3⟩ := er_rel s0 R
  have n3 : 4 ≤ s → n ≤ 3 := fun h => by
    have b := V4 h
    have c := (abs_le.1 e1).1
    have : (n : ℝ) < 4 := by
      have m2 : (1 : ℝ) / 2 + 1 / 2 ^ 46 + 24 * (1 / 7 + 1 / 2000) < 4 := by norm_num
      linarith only [a1.2, m1, c1, b, c, m2]
    have : n < 4 := by exact_mod_cast this
    omega
  have n6 : 92 / 100 ≤ s → n ≤ 6 := fun h => by
    have b := V6 h
    have c := (abs_le.1 e1).1
    have : (n : ℝ) < 7 := by
      have m2 : (1 : ℝ) / 2 + 1 / 2 ^ 46 + 24 * (100 / 392 + 1 / 2000) < 7 := by norm_num
      linarith only [a1.2, m1, c1, b, c, m2]
    have : n < 7 := by exact_mod_cast this
    omega
  refine ⟨q0, e, r2, fun h => r6 n1 (n6 h), fun h => r3 n1 (n3 h), R.1, R.2.1, l0.trans ?_, r1⟩
  rw [abs_of_pos (by linarith only [q0])]
  exact mul_le_mul_of_nonneg_left q0 (by positivity)

/-- **The sum**, `G = erfcx(s)/2 - σ·U/√a`: `σ = -1` for `P`, `σ = 1` for `Q`, where `1/√a ≤ c·G`. -/
theorem temSum_near (b : Bool) {sg z zl Sh Sl gh gl : Binary64} {σ s U g M K c C η : ℝ} (fs : Fin64 sg) (hs : val sg = σ) (s0 : 0 ≤ s) (s1 : s ≤ 28)
    (fz : Fin64 z) (fl : Fin64 zl) (h1 : |val z - s| ≤ 203 / 100 * (1 / 2 ^ 53) * s) (h2 : |val zl| ≤ 2 * (1 / 2 ^ 53) * s)
    (h3 : |val z + val zl - s| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 67) * s) (hS : PNear Sh Sl (-U) (η / 2 ^ 53)) (η0 : 0 ≤ η) (η1 : η ≤ 69 / 100) (U1 : 87 / 1000 ≤ U) (U2 : U ≤ M)
    (U3 : M ≤ 18 / 100) (hg : PNear gh gl g (1 / 2 ^ 100 * g)) (g1 : 1 / 2 ^ 250 ≤ g) (g2 : g ≤ 1) (hK : K = 106 / 100 ∨ K = 93 / 100 ∧ 92 / 100 ≤ s ∨ K = 80 / 100 ∧ 4 ≤ s)
    (c0 : 0 ≤ c) (c2 : c ≤ 12) (hg' : g ≤ c * (erfcx s / 2 - σ * (U * g)))
    (H : σ = -1 ∧ K + 1 / 100 + (η + 1 / 10000) * c + 1 / 1000 ≤ C ∨ σ = 1 ∧ (K + 1 / 100) * (1 + M * c) + (η + 1 / 10000) * c + 1 / 1000 ≤ C) :
    let r := temSum b sg z zl Sh Sl gh gl
    let G := erfcx s / 2 - σ * (U * g)
    1 / 400 ≤ G ∧ G ≤ 1 ∧ Fin64 r.1 ∧ Fin64 r.2 ∧ |val r.2| ≤ 1 / 2 ^ 40 * G ∧ |val r.1 + val r.2 - G| ≤ C / 2 ^ 53 * G := by
  intro r G
  have D0 : 0 < 3 + s := by linarith only [s0]
  obtain ⟨d1, d2, d3, d4, d5⟩ := vDen_near fz fl s0 (by linarith only [s1]) h1 h2 h3
  obtain ⟨v1, v2, v3, v4, v5⟩ := vInv_near b d1 d2 (by linarith only [s0]) (by linarith only [s1]) d3 d4 d5
  obtain ⟨q0, e, he, he6, he', hr⟩ := temRow_near b s0 s1 v1 v2 v3 v4 v5
  have V1 : 1 / (3 + s) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith only [s0])
  have V2 : 1 / 31 ≤ 1 / (3 + s) := one_div_le_one_div_of_le D0 (by linarith only [s1])
  have E : erfcx s / 2 = erfcx s * (3 + s) / 2 * (1 / (3 + s)) := by field_simp
  have E1 : erfcx s ≤ 1 := erfcx_le_one s0
  have q1 : erfcx s * (3 + s) / 2 ≤ 31 / 2 := by
    have := mul_le_mul_of_nonneg_right E1 D0.le; linarith only [this, s1]
  have heK : e ≤ K / 2 ^ 53 * (erfcx s * (3 + s) / 2) := by rcases hK with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩; exacts [he, he6 h, he' h]
  have K0 : 80 / 100 ≤ K := by rcases hK with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have K1 : K ≤ 106 / 100 := by rcases hK with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have U0 : 0 < U := by linarith only [U1]
  -- the products
  have wq : Wide (erfcx s * (3 + s) / 2) := ⟨le_trans (by norm_num) (q0.trans (le_abs_self _)), by
    rw [abs_of_pos (by linarith only [q0])]; exact q1.trans (by norm_num)⟩
  have hv : PNear (vInv b (vDen z zl).1 (vDen z zl).2).1 (vInv b (vDen z zl).1 (vDen z zl).2).2 (1 / (3 + s)) (1 / 2 ^ 62 * (1 / (3 + s))) :=
    ⟨v1, v2, v4.trans (by
      rw [abs_of_pos (by linarith only [V2])]; exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [V2])), v5⟩
  have wv : Wide (1 / (3 + s)) := ⟨le_trans (by norm_num) (V2.trans (le_abs_self _)), by
    rw [abs_of_pos (by linarith only [V2])]; exact V1.trans (by norm_num)⟩
  have aU : |-U| = U := by rw [abs_neg, abs_of_pos U0]
  have wS : Wide (-U) := ⟨by rw [aU]; exact le_trans (by norm_num) U1, by rw [aU]; exact (U2.trans U3).trans (by norm_num)⟩
  have g0 : 0 < g := lt_of_lt_of_le (by positivity) g1
  have wg : Wide g := ⟨le_trans (by norm_num) (g1.trans (le_abs_self _)), by rw [abs_of_pos g0]; exact g2.trans (by norm_num)⟩
  obtain ⟨m1, m2, m3, m4, m5⟩ := pMul_near b hr hv wq wv (by
    rw [abs_of_pos (by linarith only [q0])]
    exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [q0]))) (by
    rw [abs_of_pos (by linarith only [V2])]; exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [V2]))
  obtain ⟨w1, w2, w3, w4, w5⟩ := pMul_near b hS hg wS wg (by
    rw [aU]; exact le_trans (by rw [div_le_iff₀ (by positivity)]; norm_num; linarith only [η1]) (mul_le_mul_of_nonneg_left U1 (by positivity))) (by
    rw [abs_of_pos g0]; exact mul_le_mul_of_nonneg_right (by norm_num) g0.le)
  have er : r = pSum sg (pMul b ((temRow b (vInv b (vDen z zl).1 (vDen z zl).2)).getD 2 (SL.word 0)) ((temRow b (vInv b (vDen z zl).1 (vDen z zl).2)).getD 0 (SL.word 0))
    (vInv b (vDen z zl).1 (vDen z zl).2).1 (vInv b (vDen z zl).1 (vDen z zl).2).2) (pMul b Sh Sl gh gl) := rfl
  clear_value r
  have GG : G = erfcx s / 2 - σ * (U * g) := rfl
  clear_value G
  generalize pMul b ((temRow b (vInv b (vDen z zl).1 (vDen z zl).2)).getD 2 (SL.word 0)) ((temRow b (vInv b (vDen z zl).1 (vDen z zl).2)).getD 0 (SL.word 0)) (vInv b (vDen z zl).1 (vDen z zl).2).1 (vInv b (vDen z zl).1 (vDen z zl).2).2 = m at *
  generalize pMul b Sh Sl gh gl = w at *
  have half : erfcx s * (3 + s) / 2 * (1 / (3 + s)) ≤ 1 / 2 := by rw [← E]; linarith only [E1]
  rw [← GG] at hg'
  rw [E] at GG
  clear hr hv wq wv wS wg hS hg E E1 d1 d2 d3 d4 d5 v1 v2 v3 v4 v5 h1 h2 h3 fz fl he he'
  generalize erfcx s * (3 + s) / 2 = q at *
  generalize 1 / (3 + s) = V at *
  have Q0 : 0 < q := by linarith only [q0]
  have V0 : 0 < V := by linarith only [V2]
  have qV := mul_pos Q0 V0
  have Ug := mul_pos U0 g0
  have qVl : 29 / 100 * (1 / 31) ≤ q * V := mul_le_mul q0 V2 (by norm_num) Q0.le
  rw [show -U * g = -(U * g) by ring] at w3 w4 w5
  simp only [abs_neg, abs_of_pos Ug, abs_of_pos U0, abs_of_pos g0] at w3 w4 w5
  rw [abs_of_pos qV] at m3 m4 m5
  rw [abs_of_pos Q0, abs_of_pos V0] at m5
  subst er
  -- the errors of the terms
  have M5 : |val m.1 + val m.2 - q * V| ≤ ((K + 1 / 100) / 2 ^ 53 * q) * V := by
    refine m5.trans ?_
    have a := mul_le_mul_of_nonneg_right heK V0.le
    have n : (1 : ℝ) / 2 ^ 62 + 1 / 2 ^ 94 ≤ 1 / 100 / 2 ^ 53 := by norm_num
    have := mul_le_mul_of_nonneg_right n qV.le
    linarith only [this, a]
  have W5 : |val w.1 + val w.2 - -(U * g)| ≤ ((η + 1 / 10000) / 2 ^ 53) * g := by
    refine w5.trans ?_
    have a := mul_le_mul_of_nonneg_right (U2.trans U3) g0.le
    have n : (1 : ℝ) / 2 ^ 100 * (18 / 100) + 1 / 2 ^ 94 * (18 / 100) ≤ 1 / 10000 / 2 ^ 53 := by norm_num
    have := mul_le_mul_of_nonneg_right n g0.le
    linarith only [this, a]
  have W6 : |-(val w.1 + val w.2) - U * g| ≤ ((η + 1 / 10000) / 2 ^ 53) * g := by
    rw [show -(val w.1 + val w.2) - U * g = -(val w.1 + val w.2 - -(U * g)) by ring, abs_neg]; exact W5
  have M0 : 0 ≤ M := by linarith only [U1, U2]
  -- the sum
  obtain ⟨G0, G1, G2, G3⟩ : 1 / 400 ≤ G ∧ q * V ≤ 317 / 100 * G ∧ U * g ≤ 317 / 100 * G ∧
      |val m.1 + val m.2 - q * V| + |val w.1 + val w.2 - -(U * g)| ≤ (C - 1 / 2000) / 2 ^ 53 * G := by
    rw [show |val w.1 + val w.2 - -(U * g)| = |-(val w.1 + val w.2) - U * g| by rw [← abs_neg]; ring_nf]
    have Gp : 0 < G := by
      by_contra h; have := mul_nonneg c0 (by linarith only [h] : 0 ≤ -G); linarith only [this, hg', g0]
    have a := mul_le_mul_of_nonneg_right (U2.trans U3) g0.le
    have k := mul_le_mul_of_nonneg_right c2 Gp.le
    have K2 : 0 ≤ (K + 1 / 100) / 2 ^ 53 := div_nonneg (by linarith only [K0]) (by positivity)
    have η2 : 0 ≤ (η + 1 / 10000) / 2 ^ 53 := div_nonneg (by linarith only [η0]) (by positivity)
    rcases H with ⟨rfl, hC⟩ | ⟨rfl, hC⟩
    · have GG : G = q * V + U * g := by rw [GG]; ring
      refine ⟨by linarith only [GG, qVl, Ug], by linarith only [GG, qV, Ug], by linarith only [GG, qV, Ug], ?_⟩
      have := mix_add V0.le Ug.le K2 η2 M5 W6 le_rfl (by rw [← GG]; exact hg')
      rw [← GG] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ Gp.le)
      rw [div_mul_eq_mul_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)
    · have GG : G = q * V - U * g := by rw [GG]; ring
      refine ⟨by linarith only [GG, a, k, hg', qVl], by linarith only [GG, a, k, hg', Gp], by linarith only [a, k, hg', Gp], ?_⟩
      have := mix_sub V0.le g0.le K2 η2 M5 W6 le_rfl U2 M0 (by rw [← GG]; exact hg')
      rw [← GG] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ Gp.le)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)
  have Gp : 0 < G := by linarith only [G0]
  have G5 : G ≤ 1 := by
    have a := mul_le_mul (U2.trans U3) g2 g0.le (by norm_num)
    rcases H with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith only [GG, a, half, Ug]
  have h : σ = 1 ∨ σ = -1 := by rcases H with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have G4 : 4 * G ≤ 4 := by linarith only [G5]
  have GD : 1 / 2 ^ 600 ≤ 4 * G := le_trans (by norm_num) (mul_le_mul_of_nonneg_left G0 (by norm_num : (0 : ℝ) ≤ 4))
  have top : ∀ {x X y : ℝ}, 0 < X → X ≤ 317 / 100 * G → |y| = X → |x - y| ≤ 7 / 2 ^ 50 * X → |x| ≤ 4 * G := fun {x X y} X0 h1 hy h2 => by
    have a := abs_le_of_sub h2
    rw [hy] at a
    have : 7 / 2 ^ 50 * X ≤ 1 / 100 * X := mul_le_mul_of_nonneg_right (by norm_num) X0.le
    linarith only [a, this, h1, Gp]
  have bot : ∀ {x X : ℝ}, X ≤ 317 / 100 * G → |x| ≤ 5 / 2 ^ 49 * X → |x| ≤ 1 / 2 ^ 46 * (4 * G) := fun {x X} h1 h2 => by
    have a := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5 / 2 ^ 49)
    have n := mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) / 2 ^ 49 * (317 / 100) ≤ 1 / 2 ^ 46 * 4) Gp.le
    linarith only [a, n, h2]
  obtain ⟨p1, p2, p3, p4⟩ := pSum_near fs hs h G4 GD m1 m2 w1 w2 (top qV G1 (abs_of_pos qV) m3) (top Ug G2 (by rw [abs_neg, abs_of_pos Ug]) w3)
    (bot G1 m4) (bot G2 w4) le_rfl le_rfl
  refine ⟨G0, G5, p1, p2, p3.trans ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 44 * 4 ≤ 1 / 2 ^ 40) Gp.le
    linarith only [this]
  · rw [show q * V + σ * -(U * g) = G by rw [GG]; ring] at p4
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 97 * 4 ≤ 1 / 2000 / 2 ^ 53) Gp.le
    linarith only [this, p4, G3]

end Mathri.Special.GammaInc
