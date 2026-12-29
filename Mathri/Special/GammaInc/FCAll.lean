/-
The series for `P` (`serAll`) and the fraction for `Q` (`fracAll`), `a ≥ 1`, from the arguments to within 8 ulp of the two functions, for any
cell and any range of `x/a` in it with its certificate.
-/
module

public import Mathri.Special.GammaInc.FC
public import Mathri.Special.GammaInc.MobArg
public import Mathri.Special.GammaInc.RootM
public import Mathri.Special.GammaInc.TemAll
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Cheb

set_option exponentiation.threshold 2000

/-- A cell of the program: the polynomial and the coefficients of its arguments. -/
structure FProg where
  os : Bool → List SL.Stp
  co : List ℕ
  i : Bool → ℕ
  j : Bool → ℕ
  σ : Binary64
  τ : Binary64
  q0 : Binary64
  q1 : Binary64
  q2 : Binary64
  q3 : Binary64

def FProg.y (T : FProg) (b : Bool) (a x : Binary64) : Binary64 := mArg b T.q0 T.q1 T.q2 T.q3 x a

/-- The two words of the polynomial. -/
def FProg.S (T : FProg) (b : Bool) (a ia x : Binary64) : Binary64 × Binary64 :=
  let r := SL.run (SL.flat (T.os b)) ([sArg b T.σ T.τ ia, T.y b a x] ++ T.co.map SL.word)
  (r.getD (T.i b) (SL.word 0), r.getD (T.j b) (SL.word 0))

def serAll (b : Bool) (K : Ker64) (T : FProg) (a ia x E El : Binary64) : Binary64 :=
  let S := T.S b a ia x
  let g := gPair b a ia (ExecFloat.Binary.sqrt a)
  fcPQ b K E El S.1 S.2 g.1 g.2

def fracAll (b : Bool) (K : Ker64) (T : FProg) (a ia x ix E El : Binary64) : Binary64 :=
  let S := T.S b a ia x
  let g := rxPair b a ia x ix (ExecFloat.Binary.sqrt a)
  fcPQ b K E El S.1 S.2 g.1 g.2

/-- What a cell needs for an argument `a`: the constants of `s`, and `s` in the certificate's variable `t`. -/
structure FProg.At (T : FProg) (B : Sb) (a t : ℝ) : Prop where
  fσ : Fin64 T.σ
  fτ : Fin64 T.τ
  ht : |t| ≤ 2
  s4 : |val T.σ / a| ≤ 4
  s1 : |val T.σ / a + val T.τ| ≤ 1
  hs : (B.A + B.B * t) / B.E = val T.σ / a + val T.τ
  gs : 1 ≤ |val T.σ| ∧ |val T.σ| ≤ 64 ∧ 1 ≤ |val T.τ|

/-- What a range of `x/a` needs of `y`. -/
structure FProg.YAt (T : FProg) (b : Bool) (B : Sb) (Y f : ℕ) (a x : Binary64) (z : ℝ) : Prop where
  hz : |z| ≤ 2
  fy : Fin64 (T.y b a x)
  y1 : |(B.a + B.b * z) / B.D| * 2 ^ 256 ≤ Y
  ey : |val (T.y b a x) - (B.a + B.b * z) / B.D| ≤ (f : ℝ) / 8 / 2 ^ 53
  gy : ∃ k : ℤ, val (T.y b a x) * 2 ^ 200 = k

/-- `YAt` from the coefficients: `y = z/2`, `κ` as in `mArg_near`. -/
theorem FProg.yAt {T : FProg} (b : Bool) {B : Sb} {Y f : ℕ} {a x : Binary64} {z Q0 Q1 Q2 Q3 r0 r1 r2 r3 e0 e1 e2 e3 κ Y0 : ℝ} (h0 : Cf T.q0 Q0 r0 e0) (h1 : Cf T.q1 Q1 r1 e1)
    (h2 : Cf T.q2 Q2 r2 e2) (h3 : Cf T.q3 Q3 r3 e3) (l0 : 1 / 16 ≤ |Q0|) (l1 : 1 / 16 ≤ |Q1|) (fx : Fin64 x) (fa : Fin64 a) (x0 : 0 < val x) (hx : 1 / 2 ^ 600 ≤ val x ∨ e0 = 1 ∧ e2 = 1) (x1 : val x ≤ 2 ^ 600)
    (a0 : 1 ≤ val a) (a1 : val a ≤ 2 ^ 600) (hD1 : val a / 16 ≤ Q2 * val x + Q3 * val a)
    (hκ : (r0 + e0 + 1 / 1000) * (|Q0| * val x) + (r1 + e1 + 1 / 1000) * (|Q1| * val a) + ((r2 + e2 + 1 / 1000) * (|Q2| * val x) + (r3 + e3 + 1 / 1000) * (|Q3| * val a)) ≤
      κ * (Q2 * val x + Q3 * val a)) (κ4 : κ ≤ 8) (hB : B.a = 0 ∧ B.b = 1 ∧ B.D = 2) (hz : z / 2 = (Q0 * val x + Q1 * val a) / (Q2 * val x + Q3 * val a)) (hz2 : |z| ≤ 2 * Y0) (Y1 : Y0 ≤ 1)
    (hY : Y0 * 2 ^ 256 ≤ Y) (hf : κ + 3 * Y0 + 1 / 100 ≤ (f : ℝ) / 8) : T.YAt b B Y f a x z := by
  have e' : ∀ {e : ℝ} {q}, (e = 1 ∨ e = 0 ∧ q) → 0 ≤ e := fun h => by rcases h with h | h <;> [(rw [h]; norm_num); rw [h.1]]
  have xp := x0
  have ap : 0 < val a := by linarith only [a0]
  have p : ∀ {q : Binary64} {Q r e : ℝ}, Cf q Q r e → ∀ {v : ℝ}, 0 < v → 0 ≤ (r + e + 1 / 1000) * (|Q| * v) := fun h v hv =>
    mul_nonneg (by linarith only [h.r0, e' h.ex]) (mul_nonneg (abs_nonneg _) hv.le)
  have hY0 : |z / 2| ≤ Y0 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hz2]
  have a0' : (1 : ℝ) / 2 ^ 600 ≤ val a := le_trans (by norm_num) a0
  obtain ⟨g1, g2⟩ := mArg_near b h0 h1 h2 h3 fx fa x0 hx x1 a0' a1 le_rfl le_rfl (add_nonneg (p h0 xp) (p h1 ap)) (add_nonneg (p h2 xp) (p h3 ap)) rfl hD1 hκ κ4 hz hY0 Y1
  have eB : (B.a + B.b * z) / B.D = z / 2 := by rw [hB.1, hB.2.1, hB.2.2]; push_cast; ring
  refine ⟨by linarith only [hz2, Y1], g1, ?_, ?_, mArg_grid b h0 h1 h2 h3 fx fa x0 hx x1 a0 a1 l0 l1 rfl hD1 hz (hY0.trans Y1) g1 (g2.trans ?_)⟩
  · rw [eB]; exact (mul_le_mul_of_nonneg_right hY0 (by positivity)).trans hY
  · rw [eB]; exact g2.trans (div_le_div_of_nonneg_right hf (by positivity))
  · exact div_le_div_of_nonneg_right (by linarith only [κ4, Y1]) (by positivity)

theorem W_le {E El : Binary64} {W : ℝ} (H : ENear E El W) (hE : val E ≤ 745) : W ≤ 746 := by
  have := (abs_le.1 H.hi).1
  by_contra h
  have n := mul_le_mul_of_nonneg_left (not_le.1 h).le (by norm_num : (0 : ℝ) ≤ 1 - 101 / 100 * (1 / 2 ^ 53))
  have m : (745 : ℝ) < (1 - 101 / 100 * (1 / 2 ^ 53)) * 746 := by norm_num
  linarith only [this, n, m, hE]

/-- `φ` away from 1. -/
theorem phi_low {l : ℝ} (l0 : 0 < l) (l1 : l ≤ 1 / 2) : 19 / 100 ≤ phi l := by
  have a := Real.log_le_sub_one_of_pos (show 0 < 2 * l by positivity)
  rw [Real.log_mul (by norm_num) l0.ne'] at a
  have := Real.log_two_gt_d9
  unfold phi; linarith only [a, this, l1]

theorem phi_lin {l : ℝ} (l1 : 4 ≤ l) : 2 / 5 * l ≤ phi l := by
  have l0 : 0 < l := by linarith only [l1]
  have a := Real.log_le_sub_one_of_pos (show 0 < l / 4 by positivity)
  rw [Real.log_div l0.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at a
  have := Real.log_two_lt_d9
  push_cast at a
  unfold phi; linarith only [a, this, l1]

variable {T : FProg} {B : Sb} {Y f h lo u : ℕ} {t : ℝ}

/-- **The series**, `x ≤ a/2`: `P` and `Q` within 8 ulp. `xl` is a lower bound of the polynomial, `ρ` its relative error in units of `2^-53`. -/
theorem serAll_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {C : AC} {a ia x E El : Binary64} {xl ρ : ℝ} (H : T.At B (val a) t)
    (HY : T.YAt b B Y f a x (mz C.f1 C.f2 C.fH (val x / val a))) {w : ℕ} (HC : FCertW w C.f (T.os b) T.co (T.i b) (T.j b) B Y f h lo u) (w1 : w ≤ 10000 ∨ w = lo)
    (hw : ∀ X : ℝ, X = C.F t (val x / val a) / √(2 * Real.pi) → (lo : ℝ) / 10000 ≤ X → (w : ℝ) / 10000 ≤ X)
    (fa : Fin64 a) (fi : Fin64 ia) (a1 : 1 ≤ val a) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x0 : 0 < val x) (x1 : val x ≤ val a / 2)
    (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 745) (l0 : 2500 ≤ lo) (hu : (u : ℝ) / 10000 * (1 / √(val a)) ≤ 57 / 100)
    (hN : |ee (val a) (val x / val a) * C.F t (val x / val a) - igamma (val a) (val x)| ≤ 1 / 2 ^ 60 * igamma (val a) (val x))
    (hl : ∀ X : ℝ, (lo : ℝ) / 10000 ≤ X → X = C.F t (val x / val a) / √(2 * Real.pi) → xl ≤ X) (ρ0 : 0 ≤ ρ) (hρ : (h : ℝ) / 10000 ≤ ρ * xl)
    (ρ7 : ρ + val a * phi (val x / val a) * (33 / 16384) + 53 / 100 ≤ 6999 / 1000) :
    Close64 (serAll b K T a ia x E El) (igamma (val a) (val x)) 3 ∧ Close64 (comp (serAll b K T a ia x E El)) (igammac (val a) (val x)) 3 := by
  have a0 : 0 < val a := by linarith only [a1]
  have L0 : 0 < val x / val a := by positivity
  have L1 : val x / val a ≤ 1 / 2 := by rw [div_le_iff₀ a0]; linarith only [x1]
  have φ := phi_low L0 L1
  have W1 := W_le HE hE
  have aφ : val a * (19 / 100) ≤ val a * phi (val x / val a) := mul_le_mul_of_nonneg_left φ a0.le
  have a2 : val a ≤ 2 ^ 12 := by norm_num; linarith only [aφ, W1]
  have r1 : 1 ≤ √(val a) := Real.one_le_sqrt.2 a1
  have r0 : 0 < √(val a) := by linarith only [r1]
  have g1 : 1 / √(val a) ≤ 1 := by rw [div_le_one r0]; exact r1
  have g0 : 1 / 2 ^ 16 ≤ 1 / √(val a) := one_div_le_one_div_of_le r0 (Real.sqrt_le_iff.2 ⟨by positivity, a2.trans (by norm_num)⟩)
  have P0 : 0 < igamma (val a) (val x) := igamma_pos a0 x0
  have pi0 := Real.pi_pos
  have r2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hN' := abs_le.1 hN
  have eF : ee (val a) (val x / val a) * C.F t (val x / val a) = Real.exp (-(val a * phi (val x / val a))) * (C.F t (val x / val a) / √(2 * Real.pi) * (1 / √(val a))) := ee_split a0
  have n60 : 1 / 2 ^ 60 * igamma (val a) (val x) ≤ 1 / 1000 * igamma (val a) (val x) := mul_le_mul_of_nonneg_right (by norm_num) P0.le
  have X := Real.exp_pos (-(val a * phi (val x / val a)))
  have F0 : 0 < C.F t (val x / val a) := by
    by_contra hh
    have k : ee (val a) (val x / val a) * C.F t (val x / val a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by unfold ee; positivity) (not_lt.1 hh)
    linarith only [k, hN'.1, n60, P0]
  obtain ⟨f1, e1⟩ := sArg_near b fi H.fσ H.fτ a1 hi H.s4 H.s1
  obtain ⟨Z, hZ, Z1, Z2, hS⟩ := HC.near w1 H.ht HY.hz f1 HY.fy (by rw [H.hs]; exact H.s1) (by rw [H.hs]; exact e1) HY.y1 HY.ey (sArg_grid b fi H.fσ H.fτ a1 hi H.s4 H.s1 H.gs.1 H.gs.2.1 H.gs.2.2) HY.gy
    (by unfold AC.F at F0; by_contra hh; exact absurd F0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hh) (by positivity)))) hw
  change Z = C.F t (val x / val a) / √(2 * Real.pi) at hZ
  rw [eF, ← hZ] at hN hN'
  have hl' := hl Z Z1 hZ
  have l0' : (1 : ℝ) / 4 ≤ lo / 10000 := by
    have : (2500 : ℝ) ≤ lo := by exact_mod_cast l0
    rw [le_div_iff₀ (by norm_num)]; linarith only [this]
  have Zp : 0 < Z := by linarith only [l0', Z1]
  have u1 : (u : ℝ) / 10000 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast HC.u1.2.1
  have hg := gPair_near b fa fi a1 (a2.trans (by norm_num)) hi
  have Y1 : igamma (val a) (val x) ≤ 1 / 2 := by
    have e2 : Real.exp (-(val a * phi (val x / val a))) ≤ 100 / 119 := by
      have k := Real.add_one_le_exp (val a * phi (val x / val a))
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith only [k, aφ, a1]
    have k1 : Z * (1 / √(val a)) ≤ 57 / 100 := (mul_le_mul_of_nonneg_right Z2 (by positivity)).trans hu
    have k2 := mul_le_mul e2 k1 (by positivity) (by norm_num)
    linarith only [k2, hN'.1, n60]
  have := fcPQ_near b hK (Y := igamma (val a) (val x)) (ρ := ρ) HE (by positivity) hE hS hg (by linarith only [l0', Z1]) (Z2.trans u1) g0 g1
    (hρ.trans (mul_le_mul_of_nonneg_left hl' ρ0)) ρ7 P0 Y1 (by rw [show Z * (1 / √(val a)) * Real.exp (-(val a * phi (val x / val a))) =
      Real.exp (-(val a * phi (val x / val a))) * (Z * (1 / √(val a))) by ring]; exact hN)
  exact this

/-- **The fraction**, `x ≥ 4a`. -/
theorem fracAll_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {C : AC} {a ia x ix E El : Binary64} {ρ : ℝ} (H : T.At B (val a) t)
    (HY : T.YAt b B Y f a x (mz C.c1 C.c2 C.cH (1 / (val x / val a)))) (HC : FCert C.c (T.os b) T.co (T.i b) (T.j b) B Y f h lo u)
    (fa : Fin64 a) (fi : Fin64 ia) (a1 : 1 ≤ val a) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (fx : Fin64 x) (fix : Fin64 ix)
    (hx : val ix = Model.roundAt fmt (1 / val x)) (x1 : 4 * val a ≤ val x)
    (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 745) (l0 : 2500 ≤ lo)
    (hN : |ee (val a) (val x / val a) / (val x / val a) * C.C t (val x / val a) - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * igammac (val a) (val x))
    (ρ0 : 0 ≤ ρ) (hρ : (h : ℝ) ≤ ρ * lo) (ρ7 : ρ ≤ 496 / 100) :
    Close64 (fracAll b K T a ia x ix E El) (igammac (val a) (val x)) 3 ∧ Close64 (comp (fracAll b K T a ia x ix E El)) (igamma (val a) (val x)) 3 := by
  have a0 : 0 < val a := by linarith only [a1]
  have x0 : 0 < val x := by linarith only [x1, a0]
  have L1 : 4 ≤ val x / val a := by rw [le_div_iff₀ a0]; exact x1
  have L0 : 0 < val x / val a := by linarith only [L1]
  have W1 := W_le HE hE
  have xφ : 2 / 5 * val x ≤ val a * phi (val x / val a) := by
    have := mul_le_mul_of_nonneg_left (phi_lin L1) a0.le
    rw [show val a * (2 / 5 * (val x / val a)) = 2 / 5 * val x by field_simp] at this; exact this
  have x2 : val x ≤ 2 ^ 11 := by norm_num; linarith only [xφ, W1]
  have r1 : 1 ≤ √(val a) := Real.one_le_sqrt.2 a1
  have r0 : 0 < √(val a) := by linarith only [r1]
  have r3 : √(val a) ≤ val a := Real.sqrt_le_iff.2 ⟨a0.le, by have := le_mul_of_one_le_left a0.le a1; rw [sq]; exact this⟩
  have g1 : √(val a) / val x ≤ 1 / 4 := by rw [div_le_iff₀ x0]; linarith only [r3, x1]
  have g0 : 1 / 2 ^ 16 ≤ √(val a) / val x := by
    rw [le_div_iff₀ x0]; have := mul_le_mul_of_nonneg_left x2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 16)
    have n : (1 : ℝ) / 2 ^ 16 * 2 ^ 11 ≤ 1 := by norm_num
    linarith only [this, n, r1]
  have Q0 : 0 < igammac (val a) (val x) := igammac_pos a0 x0.le
  have pi0 := Real.pi_pos
  have r2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have eF : ee (val a) (val x / val a) / (val x / val a) * C.C t (val x / val a) =
      Real.exp (-(val a * phi (val x / val a))) * (C.C t (val x / val a) / √(2 * Real.pi) * (√(val a) / val x)) := by
    have k := ee_split (l := val x / val a) (X := C.C t (val x / val a) / (val x / val a)) a0
    rw [show ee (val a) (val x / val a) / (val x / val a) * C.C t (val x / val a) = ee (val a) (val x / val a) * (C.C t (val x / val a) / (val x / val a)) by ring, k]
    have sq := Real.mul_self_sqrt a0.le
    have e : 1 / √(val a) * val a = √(val a) := by rw [div_mul_eq_mul_div, one_mul, div_eq_iff r0.ne', sq]
    rw [show C.C t (val x / val a) / (val x / val a) / √(2 * Real.pi) * (1 / √(val a)) = C.C t (val x / val a) / √(2 * Real.pi) * ((1 / √(val a) * val a) / val x) by field_simp, e]
  have hN' := abs_le.1 hN
  have n60 : 1 / 2 ^ 60 * igammac (val a) (val x) ≤ 1 / 1000 * igammac (val a) (val x) := mul_le_mul_of_nonneg_right (by norm_num) Q0.le
  have X := Real.exp_pos (-(val a * phi (val x / val a)))
  have F0 : 0 < C.C t (val x / val a) := by
    by_contra hh
    have k : ee (val a) (val x / val a) / (val x / val a) * C.C t (val x / val a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by unfold ee; positivity) (not_lt.1 hh)
    linarith only [k, hN'.1, n60, Q0]
  obtain ⟨f1, e1⟩ := sArg_near b fi H.fσ H.fτ a1 hi H.s4 H.s1
  obtain ⟨Z, hZ, Z1, Z2, hS⟩ := HC.near (.inr rfl) H.ht HY.hz f1 HY.fy (by rw [H.hs]; exact H.s1) (by rw [H.hs]; exact e1) HY.y1 HY.ey (sArg_grid b fi H.fσ H.fτ a1 hi H.s4 H.s1 H.gs.1 H.gs.2.1 H.gs.2.2) HY.gy
    (by unfold AC.C at F0; by_contra hh; exact absurd F0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hh) (by positivity)))) (fun _ _ h => h)
  change Z = C.C t (val x / val a) / √(2 * Real.pi) at hZ
  rw [eF, ← hZ] at hN hN'
  have l0' : (1 : ℝ) / 4 ≤ lo / 10000 := by
    have : (2500 : ℝ) ≤ lo := by exact_mod_cast l0
    rw [le_div_iff₀ (by norm_num)]; linarith only [this]
  have Zp : 0 < Z := by linarith only [l0', Z1]
  have u1 : (u : ℝ) / 10000 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast HC.u1.2.1
  have hg := rxPair_near b fa fi a1 (by linarith only [x1, x2, a0, (by norm_num : (2 : ℝ) ^ 11 ≤ 2 ^ 498)]) hi fx fix (by linarith only [x1, a1]) (x2.trans (by norm_num)) hx
  have Y1 : igammac (val a) (val x) ≤ 1 / 2 := by
    have e2 : Real.exp (-(val a * phi (val x / val a))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [xφ, x0])
    have k2 := mul_le_mul e2 (mul_le_mul (Z2.trans u1) g1 (by positivity) zero_le_one) (by positivity) zero_le_one
    linarith only [k2, hN'.1, n60]
  have PQ : igamma (val a) (val x) = 1 - igammac (val a) (val x) := by unfold igammac; ring
  rw [PQ]
  have k9 : (h : ℝ) / 10000 ≤ ρ * Z := by
    have := mul_le_mul_of_nonneg_left Z1 ρ0; linarith only [this, hρ]
  exact fcPQ_near b hK (Y := igammac (val a) (val x)) (ρ := ρ) HE (by linarith only [xφ, x0]) hE hS hg (by linarith only [l0', Z1]) (Z2.trans u1) g0 (g1.trans (by norm_num))
    k9 (by linarith only [ρ7, W1]) Q0 Y1 (by rw [show Z * (√(val a) / val x) * Real.exp (-(val a * phi (val x / val a))) =
      Real.exp (-(val a * phi (val x / val a))) * (Z * (√(val a) / val x)) by ring]; exact hN)

end Mathri.Special.GammaInc
