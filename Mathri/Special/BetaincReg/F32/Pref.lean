/-
`I_x(a, b)` by the fraction in binary64: the density `x^a·(1-x)^b/B(a, b)` without its exponential (`gF_near`, `rF_near`), and all of it
(`vF_near`).
-/
module

public import Mathri.Special.BetaincReg.F32.ExpE
public import Mathri.Special.BetaincReg.F32.RgF
public import Mathri.Special.BetaincReg.F32.HG
public import Mathri.Special.BetaincReg.Boxes
public import Mathri.Special.GammaInc.F32.Kern
import Mathri.Special.GammaInc.F32.BigE
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32
open Mathri.Erf (dq)
open FloatLib.Numerics (betainc betainc_pos betainc_le_one)

/-- `1/(2π)`. -/
def wI2pi : Nat := 0x3fc45f306dc9c883

/-- `nz`, `1/G(z)` or `z/Γ(1+z)`. -/
def nF (c : Bool) (Z : Binary64) : Binary64 := if c then hF (cN 1 / Z) else rgF Z * Z
/-- `nz a·nz b/nz (a+b)`. -/
def gF (c d e : Bool) (A B R : Binary64) : Binary64 := nF c A * nF d B / nF e R
/-- The root of `rz a·rz b/rz (a+b)`. -/
def rF (c d e : Bool) (A B R : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt ((if c then A * c64 wI2pi else cN 1) * (if d then B * c64 wI2pi else cN 1) * (if e then cN 1 / R * c64 w2pi else cN 1))
/-- The fraction with its factor. -/
def vF (K : Ker) (f g c d e : Bool) (A B R X Y D : Binary64) : Binary64 :=
  rF c d e A B R * gF c d e A B R * K.ex.run (expF g c d e A B R X Y D) * loF f A B R X Y (-D)

private theorem w2pi_ok : decodes w2pi (dq w2pi) = true ∧ |dq w2pi - 2 * 3.14159265358979323846| ≤ 1 / 2 ^ 51 ∧
    decodes wI2pi (dq wI2pi) = true ∧ |dq wI2pi * (2 * 3.14159265358979323846) - 1| ≤ 1 / 2 ^ 53 := by decide +kernel

private theorem nO : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this

private theorem p_nr : Nr 1 (c64 w2pi) (2 * Real.pi) := by
  obtain ⟨h1, h2, -, -⟩ := w2pi_ok
  obtain ⟨f, v⟩ := of_decodes h1
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  refine ⟨f, by rw [abs_of_pos (by positivity)], ?_⟩
  rw [v]; push_cast at h2' ⊢
  obtain ⟨b1, b2⟩ := abs_le.1 h2'
  norm_num at b1 b2 p1 p2 ⊢
  rw [abs_le]; constructor <;> linarith only [b1, b2, p1, p2]

private theorem i_nr : Nr 1 (c64 wI2pi) (1 / (2 * Real.pi)) := by
  obtain ⟨-, -, h1, h2⟩ := w2pi_ok
  obtain ⟨f, v⟩ := of_decodes h1
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have pp := Real.pi_pos
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  refine ⟨f, by rw [abs_of_pos (by positivity)], ?_⟩
  rw [v]
  have e : ((dq wI2pi : ℚ) : ℝ) - 1 / (2 * Real.pi) = (dq wI2pi * (2 * Real.pi) - 1) * (1 / (2 * Real.pi)) := by field_simp
  rw [e, abs_mul, abs_of_pos (show 0 < 1 / (2 * Real.pi) by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast at h2'
  obtain ⟨b1, b2⟩ := abs_le.1 h2'
  have w0 : (0 : ℝ) < dq wI2pi := by
    by_contra hh
    have := mul_le_mul_of_nonneg_right (not_lt.1 hh) (by norm_num : (0 : ℝ) ≤ 2 * 3.14159265358979323846)
    norm_num at this b1; linarith only [this, b1]
  have w1 : (dq wI2pi : ℝ) ≤ 1 := by norm_num at b2; linarith only [b2]
  have q : |(dq wI2pi : ℝ) * (2 * Real.pi) - dq wI2pi * (2 * 3.14159265358979323846)| ≤ 1 / 2 ^ 60 := by
    rw [← mul_sub, abs_mul, abs_of_pos w0]
    refine (mul_le_of_le_one_left (abs_nonneg _) w1).trans ?_
    norm_num at p1 p2 ⊢; rw [abs_le]; constructor <;> linarith only [p1, p2]
  have t := abs_sub_le ((dq wI2pi : ℝ) * (2 * Real.pi)) (dq wI2pi * (2 * 3.14159265358979323846)) 1
  push_cast; norm_num at q h2' t ⊢; linarith only [q, h2', t]

section
variable {c d e : Bool} {Z A B R : Binary64} {z a b : ℝ}

theorem nz_bd (h1 : c = true → 8 ≤ z) (h0 : c = false → z ≤ 8 + 1 / 2 ^ 40) (z0 : 1 / 2 ^ 149 ≤ z) : Bd 170 6 (nz c z) := by
  have zp : 0 < z := lt_of_lt_of_le (by positivity) z0
  unfold nz
  cases c with
  | true =>
    simp only [ite_true]
    have l := abs_le.1 (lnG_abs (h1 rfl))
    have u := Real.exp_le_exp.2 (show -lnG z ≤ 1 by linarith only [l.1])
    have v := Real.add_one_le_exp (-lnG z)
    exact ⟨by norm_num; linarith only [v, l.2], by norm_num; linarith only [u, Real.exp_one_lt_d9]⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have g1 := gam_low zp
    have g2 := gam_up zp (h0 rfl)
    have gp : 0 < Real.Gamma (1 + z) := by linarith only [g1]
    have z8 := h0 rfl
    constructor
    · rw [le_div_iff₀ gp]
      refine (mul_le_mul_of_nonneg_left g2 (by positivity)).trans (le_trans ?_ z0)
      norm_num
    · rw [div_le_iff₀ gp]
      have := mul_le_mul_of_nonneg_left g1 (by norm_num : (0 : ℝ) ≤ 2 ^ 6)
      norm_num at this z8 ⊢; linarith only [this, z8]

/-- **One of the three factors.** -/
theorem nF_near (hZ : Nr 1 Z z) (h1 : c = true → 8 ≤ z) (h0 : c = false → z ≤ 8 + 1 / 2 ^ 40 ∧ val Z ≤ 8 + 1 / 2 ^ 40) (z0 : 1 / 2 ^ 149 ≤ z)
    (z1 : z ≤ 2 ^ 129) : Nr (2 ^ 19 + 2) (nF c Z) (nz c z) := by
  have zp : 0 < z := lt_of_lt_of_le (by positivity) z0
  have bn := nz_bd h1 (fun h => (h0 h).1) z0
  unfold nF
  cases c with
  | true =>
    have z8 := h1 rfl
    have i := nO.div hZ zp (mid_of (n := 129) (by norm_num) (one_div_le_one_div_of_le zp z1)
      ((div_le_self (by norm_num) (by linarith only [z8])).trans (by norm_num))) (by norm_num)
    obtain ⟨f, k⟩ := hF_near z8 (i.mono (by norm_num) le_rfl)
    simp only [nz, ite_true] at bn ⊢
    have p := Real.exp_pos (-lnG z)
    refine ⟨f, (abs_of_pos p).le, ?_⟩
    have e : val (hF (cN 1 / Z)) - Real.exp (-lnG z) = (val (hF (cN 1 / Z)) * Real.exp (lnG z) - 1) * Real.exp (-lnG z) := by
      rw [sub_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
    rw [e, abs_mul, abs_of_pos p]
    exact mul_le_mul_of_nonneg_right (k.trans (by norm_num)) p.le
  | false =>
    obtain ⟨k0, k1⟩ := h0 rfl
    have zZ := hZ.2.2
    have v0 : 0 ≤ val Z := by have := (abs_le.1 zZ).1; norm_num at this; linarith only [this, zp]
    obtain ⟨f, k⟩ := rgF_near hZ.1 v0 k1 zp.le (zZ.trans (by norm_num at k0 ⊢; linarith only [k0]))
    have g1 := gam_low zp
    have g2 := gam_up zp k0
    have gp : 0 < Real.Gamma (1 + z) := by linarith only [g1]
    have n : Nr (2 ^ 19) (rgF Z) (Real.Gamma (1 + z))⁻¹ := by
      refine ⟨f, (abs_of_pos (inv_pos.2 gp)).le, ?_⟩
      have e : val (rgF Z) - (Real.Gamma (1 + z))⁻¹ = (val (rgF Z) * Real.Gamma (1 + z) - 1) * (Real.Gamma (1 + z))⁻¹ := by field_simp
      rw [e, abs_mul, abs_of_pos (inv_pos.2 gp)]
      exact mul_le_mul_of_nonneg_right (k.trans (by norm_num)) (inv_pos.2 gp).le
    have e : nz false z = (Real.Gamma (1 + z))⁻¹ * z := by simp only [nz, Bool.false_eq_true, ite_false]; rw [div_eq_inv_mul]
    simp only [Bool.false_eq_true, ite_false]
    rw [e] at bn ⊢
    exact n.mul hZ (bn.mid (by norm_num) (by norm_num)) (by norm_num)

/-- What is known of the parameters. -/
structure PaIn (c d e : Bool) (A B R : Binary64) (a b : ℝ) : Prop where
  pA : Fin64 A ∧ val A = a
  pB : Fin64 B ∧ val B = b
  pR : Nr 1 R (a + b)
  a0 : 1 / 2 ^ 149 ≤ a
  a1 : a ≤ 2 ^ 128
  b0 : 1 / 2 ^ 149 ≤ b
  b1 : b ≤ 2 ^ 128
  f : Flg c d e a b
  r8 : e = false → val R ≤ 8

theorem gF_near (h : PaIn c d e A B R a b) : Nr (3 * 2 ^ 19 + 8) (gF c d e A B R) (nz c a * nz d b / nz e (a + b)) ∧
    Bd 346 182 (nz c a * nz d b / nz e (a + b)) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have nr : ∀ {Z : Binary64} {z : ℝ}, Fin64 Z ∧ val Z = z → 0 < z → Nr 1 Z z := fun h p => by
    have := Nr.exact h.1 (by rw [h.2]; exact p.le) 1; rwa [h.2] at this
  have lo : ∀ {k : Bool} {z : ℝ}, (k = true ↔ 8 ≤ z) → k = false → z ≤ 8 + 1 / 2 ^ 40 := fun {k z} h hk => by
    have : z < 8 := by by_contra hh; rw [h.2 (not_lt.1 hh)] at hk; exact absurd hk (by decide)
    have q : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
    linarith only [this, q]
  have q : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
  have r0 : 1 / 2 ^ 149 ≤ a + b := by linarith only [h.a0, bp]
  have r1 : a + b ≤ 2 ^ 129 := by have h1 := h.a1; have h2 := h.b1; norm_num at h1 h2 ⊢; linarith only [h1, h2]
  have nA := nF_near (nr h.pA ap) h.f.c1.1 (fun k => ⟨lo h.f.c1 k, by rw [h.pA.2]; exact lo h.f.c1 k⟩) h.a0 (h.a1.trans (by norm_num))
  have nB := nF_near (nr h.pB bp) h.f.d1.1 (fun k => ⟨lo h.f.d1 k, by rw [h.pB.2]; exact lo h.f.d1 k⟩) h.b0 (h.b1.trans (by norm_num))
  have nR := nF_near h.pR h.f.e1 (fun k => ⟨h.f.e0 k, by linarith only [h.r8 k, q]⟩) r0 r1
  have bA := nz_bd h.f.c1.1 (lo h.f.c1) h.a0
  have bB := nz_bd h.f.d1.1 (lo h.f.d1) h.b0
  have bR := nz_bd h.f.e1 h.f.e0 r0
  have b1 := bA.mul bB
  have b2 := b1.div bR
  have m1 := nA.mul nB (b1.mid (by norm_num) (by norm_num)) (by norm_num)
  exact ⟨(Ab.div m1 nR bR.pos (b2.mid (by norm_num) (by norm_num)) (by norm_num)).mono (by norm_num) le_rfl, b2.mono (by norm_num) (by norm_num)⟩

theorem rF_near (h : PaIn c d e A B R a b) : Nr 20 (rF c d e A B R) √(rz c a * rz d b / rz e (a + b)) ∧
    Bd 200 300 √(rz c a * rz d b / rz e (a + b)) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have rp : 0 < a + b := by positivity
  have p1 := Real.pi_gt_three
  have p2 := Real.pi_lt_four
  have bO : Bd 0 0 1 := ⟨by norm_num, by norm_num⟩
  have bi : Bd 3 0 (1 / (2 * Real.pi)) := ⟨one_div_le_one_div_of_le (by positivity) (by linarith only [p2]), by
    rw [pow_zero, div_le_one (by positivity)]; linarith only [p1]⟩
  have bp' : Bd 0 3 (2 * Real.pi) := ⟨by norm_num; linarith only [p1], by linarith only [p2]⟩
  have one : ∀ {k : Bool} {Z : Binary64} {z : ℝ}, Fin64 Z ∧ val Z = z → 0 < z → (k = true → 8 ≤ z) → z ≤ 2 ^ 128 →
      Nr 3 (if k then Z * c64 wI2pi else cN 1) (rz k z) ∧ Bd 3 128 (rz k z) := fun {k Z z} h p z8 z1 => by
    unfold rz
    cases k with
    | true =>
      have nZ : Nr 0 Z z := by have := Nr.exact h.1 (by rw [h.2]; exact p.le) 0; rwa [h.2] at this
      have bz : Bd 0 128 z := ⟨by norm_num; linarith only [z8 rfl], z1⟩
      simp only [ite_true]
      rw [← mul_one_div]
      exact ⟨(nZ.mul i_nr ((bz.mul bi).mid (by norm_num) (by norm_num)) (by norm_num)).mono (by norm_num) le_rfl, (bz.mul bi).mono (by norm_num) (by norm_num)⟩
    | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨nO.mono (by norm_num) le_rfl, bO.mono (by norm_num) (by norm_num)⟩
  obtain ⟨nA, bA⟩ := one h.pA ap h.f.c1.1 h.a1
  obtain ⟨nB, bB⟩ := one h.pB bp h.f.d1.1 h.b1
  have iR : Nr 5 (if e then cN 1 / R * c64 w2pi else cN 1) (1 / rz e (a + b)) ∧ Bd 129 3 (1 / rz e (a + b)) := by
    have e1 := h.f.e1
    unfold rz
    cases e with
    | true =>
      simp only [ite_true]
      have r8 := e1 rfl
      have br : Bd 129 0 (1 / (a + b)) := ⟨one_div_le_one_div_of_le rp (by have h1 := h.a1; have h2 := h.b1; norm_num at h1 h2 ⊢; linarith only [h1, h2]), by
        rw [pow_zero, div_le_one rp]; linarith only [r8]⟩
      have i := nO.div h.pR rp (br.mid (by norm_num) (by norm_num)) (by norm_num)
      rw [show 1 / ((a + b) / (2 * Real.pi)) = 1 / (a + b) * (2 * Real.pi) by field_simp]
      exact ⟨(i.mul p_nr ((br.mul bp').mid (by norm_num) (by norm_num)) (by norm_num)).mono (by norm_num) le_rfl, (br.mul bp').mono (by norm_num) (by norm_num)⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [div_one]; exact ⟨nO.mono (by norm_num) le_rfl, bO.mono (by norm_num) (by norm_num)⟩
  obtain ⟨nR, bR⟩ := iR
  have m1 := nA.mul nB ((bA.mul bB).mid (by norm_num) (by norm_num)) (by norm_num)
  have b2 := (bA.mul bB).mul bR
  have m2 := m1.mul nR (b2.mid (by norm_num) (by norm_num)) (by norm_num)
  rw [mul_one_div] at m2 b2
  refine ⟨(Nr.sqrt m2 (Or.inr (b2.mid (by norm_num) (by norm_num))) (by norm_num)).mono (by norm_num) le_rfl, ?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ b2.1); norm_num
  · refine Real.sqrt_le_iff.2 ⟨by positivity, b2.2.trans ?_⟩; norm_num
end

/-- **The fraction with its factor.** -/
theorem vF_near {K : Ker} (hK : KerOK K) {f g c d e : Bool} {A B R X Y D : Binary64} {a b x N : ℝ} {m : ℕ} (h : PaIn c d e A B R a b)
    (hX : Nr 1 X x) (hY : Nr 1 Y (1 - x)) (hD : Fin64 D ∧ |val D - ((a + b) * x - a)| ≤ 3 / 2 ^ 53 * |(a + b) * x - a| + 1 / 2 ^ 1000)
    (x0 : 1 / 2 ^ 149 ≤ x) (x1 : x < 1) (y0 : 1 / 2 ^ 149 ≤ 1 - x)
    (hr : Reg a b x) (hG : Grow a b x) (g1 : g = true → c = true ∧ -(1 / 2) ≤ val (D * (cN 1 / A)))
    (g2 : g = false → c = true → val (D * (cN 1 / A)) ≤ -(1 / 2)) (N0 : 0 ≤ N) (N1 : N ≤ 126) (hN : -N ≤ sE c d e a b x)
    (hacc : |betainc a b x - ap a b x| ≤ 1 / 2 ^ 26 * betainc a b x)
    (hm : 24000 * N + 150020 ≤ m) (hm' : m ≤ 3200000) :
    Nr (m + 3 * 2 ^ 19 + 2300040) (vF K f g c d e A B R X Y D) (ap a b x) := by
  have ap' : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) h.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have rp : 0 < a + b := by positivity
  obtain ⟨fE, kE⟩ := expF_near h.pA h.pB h.pR hX hY hD h.a0 h.a1 h.b0 h.b1 x0 x1 y0 h.f hr g1 g2 N0 hN
  obtain ⟨s1, s2, s3⟩ := expo_size ap' bp xp x1 h.f hr N0 hN
  have k0 : (24000 * N + 150000) / 2 ^ 52 ≤ 1 / 2 ^ 25 := by norm_num; linarith only [N1]
  have t6 : sE c d e a b x ≤ 180 := by
    -- where `S ≥ 0`, `N = 0` will do
    rcases le_total (sE c d e a b x) 0 with s | s
    · linarith only [s]
    · obtain ⟨-, u2, u3⟩ := expo_size ap' bp xp x1 h.f hr le_rfl (by rw [neg_zero]; exact s)
      have z : ez c d e a b ≤ 0 := by
        unfold ez; cases c <;> cases d <;> cases e <;> simp <;> linarith only [ap', bp]
      have := le_abs_self (tA c e a b x)
      have := le_abs_self (tB d e a b x)
      have es : sE c d e a b x = tA c e a b x + tB d e a b x + ez c d e a b := rfl
      rw [es]; linarith only [u2, u3, z, this, ‹tA c e a b x ≤ |_|›]
  obtain ⟨fX, -, kX⟩ := ex_rt hK fE kE k0 (t6.trans (by norm_num))
  have be : Bd 182 260 (Real.exp (sE c d e a b x)) := by
    have l2 := Real.log_two_gt_d9
    constructor
    · rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 ^ 182 by positivity)]
      refine Real.exp_le_exp.2 ?_
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [l2, hN, N1]
    · rw [← Real.exp_log (show (0 : ℝ) < 2 ^ 260 by positivity)]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_pow]; push_cast; linarith only [l2, t6]
  have nE : Nr m (K.ex.run (expF g c d e A B R X Y D)) (Real.exp (sE c d e a b x)) := by
    have p := be.pos
    refine ⟨fX, (abs_of_pos p).le, kX.trans ?_⟩
    have e0 : eta 0 ≤ 1 / 2 ^ 60 * Real.exp (sE c d e a b x) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left be.1 (by positivity)); norm_num [eta]
    have := mul_le_mul_of_nonneg_right hm p.le
    norm_num at e0 ⊢; linarith only [e0, this, p]
  obtain ⟨nG, bG⟩ := gF_near h
  obtain ⟨nT, bT⟩ := rF_near h
  have hd : |(a + b) * x - a| ≤ 2 ^ 14 := by norm_num; linarith only [s1, N1]
  have hL := loF_near (f := f) (Y := Y) (L := -D) (R := R) (X := X) (A := A) (B := B) (a := a) (b := b) (x := x)
    { A := h.pA, B := h.pB, R := h.pR, X := hX, Y := hY
      L := by
        have e : |a - (a + b) * x| = |(a + b) * x - a| := abs_sub_comm _ _
        refine ⟨neg_fin hD.1, by have : (0 : ℝ) < 1 / 2 ^ 60 := by positivity
                                 linarith only [this], ?_⟩
        rw [val_neg hD.1, show -val D - (a - (a + b) * x) = -(val D - ((a + b) * x - a)) by ring, abs_neg, e]
        have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 * (1 / 2 ^ 60) := by norm_num
        have n := abs_nonneg ((a + b) * x - a)
        refine hD.2.trans ?_
        generalize (1 : ℝ) / 2 ^ 1000 = z at *
        norm_num at t ⊢; linarith only [t, n]
      a0 := h.a0, a1 := h.a1, b0 := h.b0, b1 := h.b1, x0 := x0, x1 := x1, y0 := y0
      l := by rw [abs_sub_comm]; exact hd
      t := by
        have d3 := reg_d ap' bp xp x1 hr
        rcases hr with ⟨-, -, q⟩ | ⟨h8, -⟩
        · have k := (abs_le.1 s1).1
          norm_num; linarith only [q, k, N1]
        · rcases lt_or_ge a 8 with a8 | a8
          · have := mul_pos ap' xp
            norm_num; linarith only [d3, a8, this]
          · have b8 : b < 8 := by by_contra hh; exact h8 ⟨a8, not_lt.1 hh⟩
            have := mul_le_of_le_one_right bp.le x1.le
            norm_num; linarith only [this, b8] } hG
  obtain ⟨nL, -⟩ := hL
  have hdn := dn_kD h.f ap' bp xp x1
  have I0 := betainc_pos ap' bp xp x1.le
  have I1 := betainc_le_one ap' bp xp.le x1.le
  have b3 : Bd 728 742 _ := ((bT.mul bG).mul be).mono (by norm_num) (by norm_num)
  have m1 := nT.mul nG ((bT.mul bG).mid (by norm_num) (by norm_num)) (by norm_num)
  have m2 := m1.mul nE (b3.mid (by norm_num) (by norm_num)) (by norm_num; omega)
  have eD : √(rz c a * rz d b / rz e (a + b)) * (nz c a * nz d b / nz e (a + b)) * Real.exp (sE c d e a b x) = dn a b x := by
    rw [hdn, kD]; ring
  rw [eD] at m2 b3
  have mA : Mid (ap a b x) := by
    have k := abs_le.1 hacc
    have dl := dn_le ap' bp xp x1
    constructor
    · have : 1 / 2 ^ 728 ≤ 2 ^ 128 * betainc a b x := b3.1.trans (dl.trans (mul_le_mul_of_nonneg_right h.a1 I0.le))
      have t : (1 : ℝ) / 2 ^ 900 = 1 / 2 ^ 44 * (1 / 2 ^ 128 * (1 / 2 ^ 728)) := by norm_num
      have u := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 128)
      rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul] at u
      rw [t]
      generalize (1 : ℝ) / 2 ^ 128 * (1 / 2 ^ 728) = z at *
      norm_num at k ⊢; linarith only [k.2, u, I0]
    · have : (2 : ℝ) ≤ 2 ^ 900 := le_self_pow₀ (by norm_num) (by norm_num)
      norm_num at k; refine le_trans ?_ this; linarith only [k.1, I1]
  unfold vF
  unfold ap at mA ⊢
  generalize pn a b x 14 / qn a b x 14 = w at *
  generalize dn a b x = w' at *
  generalize rF c d e A B R * gF c d e A B R * K.ex.run (expF g c d e A B R X Y D) = V at *
  generalize loF f A B R X Y (-D) = V' at *
  have h1 : 20 + (3 * 2 ^ 19 + 8) + 1 + m + 1 + 2300000 ≤ 2 ^ 23 := by omega
  have h2 : 20 + (3 * 2 ^ 19 + 8) + 1 + m + 1 + 2300000 + 1 ≤ m + 3 * 2 ^ 19 + 2300040 := by omega
  generalize 20 + (3 * 2 ^ 19 + 8) + 1 + m + 1 = n1 at *
  generalize m + 3 * 2 ^ 19 + 2300040 = n3 at *
  exact (Ab.mul m2 nL mA h1).mono h2 le_rfl

end Mathri.Special.BetaincReg.F32
