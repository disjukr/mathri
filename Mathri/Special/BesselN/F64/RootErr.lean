/-
The errors of the square root of a pair of doubles (`rootdD`), with and without FMA.
-/
module

public import Mathri.Special.BesselN.F64.PairErr
import Mathri.F64.Sqrt
import Mathri.F64.TwoSum
import Mathri.F64.FastSum
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

private theorem ng {a M : ℝ} (h : |a| ≤ M) : |-a| ≤ M := by rwa [abs_neg]

/-- What is divided: the rest `v + xl - r²`, within a few units of its last places. `W = s²`. -/
private theorem rest {W r2 v P E g1 g2 g3 xl M η t : ℝ} (W0 : 0 ≤ W) (η0 : 0 ≤ η) (ht : t ≤ W / 2 ^ 120) (htη : t ≤ η)
    (h0 : |v - r2| ≤ 201 / 100 * (W / 2 ^ 53)) (hr : |r2| ≤ 101 / 100 * W) (hx : |xl| ≤ M)
    (h1 : |P - r2| ≤ 1 / 2 ^ 53 * |r2| + t) (h2 : |g1 - (v - P)| ≤ 1 / 2 ^ 53 * |v - P| + t) (h3 : |E - (r2 - P)| ≤ η)
    (h4 : |g2 - (g1 - E)| ≤ 1 / 2 ^ 53 * |g1 - E| + t) (h5 : |g3 - (g2 + xl)| ≤ 1 / 2 ^ 53 * |g2 + xl| + t) :
    |g3 - (v + xl - r2)| ≤ (8 * (W / 2 ^ 53) + M) / 2 ^ 53 + 5 * η ∧ |g3| ≤ 203 / 100 * (W / 2 ^ 53) + M * (1 + 1 / 2 ^ 53) + 6 * η := by
  have M0 := (abs_nonneg _).trans hx
  have a1 := tri2 h0 (ng h1)
  rw [show v - r2 + -(P - r2) = v - P by ring] at a1
  have a2 := tri3 h2 h0 (ng h3)
  rw [show g1 - (v - P) + (v - r2) + -(E - (r2 - P)) = g1 - E by ring] at a2
  have a3 := tri2 h4 a2
  rw [sub_add_cancel] at a3
  have a4 := tri2 a3 hx
  have a5 := tri3 h2 (ng h3) h4
  rw [show g1 - (v - P) + -(E - (r2 - P)) + (g2 - (g1 - E)) = g2 - (v - r2) by ring] at a5
  have a6 := tri2 h5 a5
  rw [show g3 - (g2 + xl) + (g2 - (v - r2)) = g3 - (v + xl - r2) by ring] at a6
  have b1 : |v - P| ≤ 304 / 100 * (W / 2 ^ 53) := by linarith only [a1, hr, ht, W0]
  have b2 : |g1 - E| ≤ 202 / 100 * (W / 2 ^ 53) + η := by linarith only [a2, b1, ht, W0]
  have b4 : |g2 + xl| ≤ 2025 / 1000 * (W / 2 ^ 53) + M + 3 * η := by linarith only [a4, b1, b2, ht, htη, W0, η0]
  have c : |g3 - (v + xl - r2)| ≤ (8 * (W / 2 ^ 53) + M) / 2 ^ 53 + 5 * η := by linarith only [a6, b1, b2, b4, htη, W0, η0]
  refine ⟨c, ?_⟩
  have a7 := tri2 h5 b4
  rw [sub_add_cancel] at a7
  linarith only [a7, b4, htη, W0, η0]

/-- One step of Newton's method for the root of `s² + xl` from `r` near `s`. -/
private theorem root_real {s r xl X lam th kap c g3 η : ℝ} (s0 : 0 < s) (hr : |r - s| ≤ s / 2 ^ 53 * (1 + 1 / 2 ^ 10)) (hx : |xl| ≤ lam * s)
    (hl : lam ≤ th * s) (hth : th ≤ 1 / 2 ^ 20) (X0 : 0 ≤ X) (hX : |s ^ 2 + xl - X| ≤ kap * s) (η0 : 0 ≤ η)
    (h1 : |g3 - (s ^ 2 + xl - r * r)| ≤ (8 * (s / 2 ^ 53) + lam) / 2 ^ 53 * s + 5 * η * s)
    (h2 : |g3| ≤ (203 / 100 * (s / 2 ^ 53) + lam * (1 + 1 / 2 ^ 53)) * s + 6 * η * s)
    (h3 : |c - g3 / (2 * r)| ≤ 1 / 2 ^ 53 * |g3 / (2 * r)| + η) :
    |c| ≤ 11 / 10 * (s / 2 ^ 53 + lam) + 8 * η ∧ |r + c - √X| ≤ 11 / 10 * kap + (s / 2 ^ 53 + lam) * th + 7 * (s / 2 ^ 53 + lam) / 2 ^ 53 + 8 * η := by
  have l0 : 0 ≤ lam := le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans hx) s0
  have k0 : 0 ≤ kap := le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans hX) s0
  have th0 : 0 ≤ th := le_of_mul_le_mul_right (by rw [zero_mul]; exact l0.trans hl) s0
  have ls : lam ≤ s / 2 ^ 20 := hl.trans (by have := mul_le_mul_of_nonneg_right hth s0.le; linarith only [this])
  have r1 : s * (1 - 1 / 2 ^ 20) ≤ r := by have := (abs_le.1 hr).1; linarith only [this, s0]
  have r0 : 0 < r := lt_of_lt_of_le (mul_pos s0 (by norm_num)) r1
  have dv : ∀ {z K : ℝ}, |z| ≤ K * s → |z / (2 * r)| ≤ 501 / 1000 * K := fun {z K} h => by
    have K0 : 0 ≤ K := le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans h) s0
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left r1 K0
    have q := mul_nonneg K0 s0.le
    linarith only [h, this, q]
  have e2 := dv (h2.trans (le_of_eq (add_mul _ (6 * η) s).symm))
  have e1 := dv (h1.trans (le_of_eq (add_mul _ (5 * η) s).symm))
  rw [sub_div] at e1
  -- the root of the sum
  have W0 : 0 ≤ s ^ 2 + xl := by
    have a := (abs_le.1 hx).1
    have b := mul_le_mul_of_nonneg_right ls s0.le
    have q : 0 ≤ s * s := by positivity
    rw [pow_two]; linarith only [a, b, q]
  set T := √(s ^ 2 + xl) with hT
  have T0 : 0 ≤ T := Real.sqrt_nonneg _
  have T2 : T * T = s ^ 2 + xl := Real.mul_self_sqrt W0
  have t1 : |T - s| ≤ lam := by
    refine le_of_mul_le_mul_right (a := s) ?_ s0
    have e : (T - s) * (T + s) = xl := by linear_combination T2
    have : |T - s| * s ≤ |T - s| * (T + s) := mul_le_mul_of_nonneg_left (by linarith only [T0]) (abs_nonneg _)
    refine this.trans (le_trans (le_of_eq ?_) hx)
    rw [← e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ T + s)]
  have t3 : s * (1 - 1 / 2 ^ 20) ≤ T := by have := (abs_le.1 t1).1; linarith only [this, ls]
  have t4 : |T - r| ≤ lam + s / 2 ^ 53 * (1 + 1 / 2 ^ 10) := by
    have := tri2 t1 (ng hr); rwa [show T - s + -(r - s) = T - r by ring] at this
  -- Newton's remainder
  set D := s / 2 ^ 53 + lam with hD
  have D0 : 0 ≤ D := by positivity
  have t5 : |(T - r) * (T - r)| ≤ (101 / 100 * (D * (1 / 2 ^ 53 + th))) * s := by
    have a : |T - r| ≤ 1001 / 1000 * D := t4.trans (by rw [hD]; linarith only [l0, s0])
    have d : D ≤ (1 / 2 ^ 53 + th) * s := by rw [hD]; linarith only [hl]
    refine (mul_le' a a).trans ?_
    have q := mul_le_mul_of_nonneg_left d D0
    have q0 : 0 ≤ D * D := by positivity
    linarith only [q, q0]
  have e3 := dv t5
  have e4 : |T - √X| ≤ 11 / 10 * kap := by
    refine le_of_mul_le_mul_right (a := T) ?_ (lt_of_lt_of_le (mul_pos s0 (by norm_num)) t3)
    have e : (T - √X) * (T + √X) = s ^ 2 + xl - X := by linear_combination T2 - Real.mul_self_sqrt X0
    have s1 := Real.sqrt_nonneg X
    have : |T - √X| * T ≤ |T - √X| * (T + √X) := mul_le_mul_of_nonneg_left (by linarith only [s1]) (abs_nonneg _)
    have g : |T - √X| * (T + √X) ≤ kap * s := by
      refine le_trans (le_of_eq ?_) hX
      rw [← e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ T + √X)]
    have q := mul_le_mul_of_nonneg_left t3 k0
    have q0 := mul_nonneg k0 s0.le
    linarith only [this, g, q, q0]
  constructor
  · have := tri2 h3 e2
    rw [sub_add_cancel] at this
    rw [hD]
    linarith only [this, e2, l0, s0, η0]
  · have k := tri2 (tri3 h3 e1 e3) e4
    have e : (s ^ 2 + xl - r * r) / (2 * r) = T - r + (T - r) * (T - r) / (2 * r) := by rw [← T2]; field_simp; ring
    rw [show c - g3 / (2 * r) + (g3 / (2 * r) - (s ^ 2 + xl - r * r) / (2 * r)) + (T - r) * (T - r) / (2 * r) + (T - √X) = r + c - √X by
      rw [e]; ring] at k
    refine k.trans ?_
    have q : 0 ≤ D * th := mul_nonneg D0 th0
    rw [hD] at q ⊢
    linarith only [e2, l0, s0, η0, q]

variable {p : Binary64 × Binary64} {X H L ρ S lam th kap : ℝ}

/-- `Pb.rootd` for a root up to `2^500`. -/
theorem Pb.rootdW (b : Bool) (hp : Pb p X H (lam * ρ) (kap * ρ)) (h0 : 0 ≤ val p.1) (h1 : ρ ≤ √(val p.1)) (h2 : √(val p.1) ≤ S)
    (hρ : 1 / 2 ^ 60 ≤ ρ) (hS : S ≤ 2 ^ 500) (hl : lam ≤ th * ρ) (hth : th ≤ 1 / 2 ^ 20) (X0 : 0 ≤ X) :
    Pb (rootdD b p) (√X) (S + 5 * (S / 2 ^ 53 + lam) + 1 / 2 ^ 200) (S / 2 ^ 53 + 12 * (S / 2 ^ 53 + lam) / 2 ^ 53 + 1 / 2 ^ 200)
      (11 / 10 * kap + (S / 2 ^ 53 + lam) * th + 16 * (S / 2 ^ 53 + lam) / 2 ^ 53 + 1 / 2 ^ 200) := by
  set s := √(val p.1) with hs
  have ρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have s1 : 1 / 2 ^ 60 ≤ s := hρ.trans h1
  have s0 : 0 < s := ρ0.trans_le h1
  have S1 : s ≤ 2 ^ 500 := h2.trans hS
  have v2 : val p.1 = s ^ 2 := (Real.sq_sqrt h0).symm
  have l0 : 0 ≤ lam := le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans hp.l) ρ0
  have k0 : 0 ≤ kap := le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans hp.e) ρ0
  have th0 : 0 ≤ th := le_of_mul_le_mul_right (by rw [zero_mul]; exact l0.trans hl) ρ0
  have hxl : |val p.2| ≤ lam * s := hp.l.trans (mul_le_mul_of_nonneg_left h1 l0)
  have ls : lam ≤ th * s := hl.trans (mul_le_mul_of_nonneg_left h1 th0)
  have lw : lam ≤ s / 2 ^ 20 := ls.trans (by have := mul_le_mul_of_nonneg_right hth s0.le; linarith only [this])
  have ls' : lam ≤ s := lw.trans (by linarith only [s0])
  -- the root of the head
  have fr := sqrt_fin hp.fh h0
  have er := rerr (√(val p.1))
  rw [← sqrt_val hp.fh h0, ← hs, abs_of_pos s0] at er
  set r := ExecFloat.Binary.sqrt p.1 with hrd
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 63 * (1 / 2 ^ 60) := by norm_num
  have hr : |val r - s| ≤ s / 2 ^ 53 * (1 + 1 / 2 ^ 10) := by linarith only [er, T, s1]
  have r1 : |val r| ≤ s * (1 + 1 / 2 ^ 52) := by
    have := tri2 hr (le_of_eq (abs_of_pos s0)); rw [sub_add_cancel] at this; linarith only [this, s0]
  have r2 : s * (1 - 1 / 2 ^ 52) ≤ val r := by have := (abs_le.1 hr).1; linarith only [this, s0]
  have r0 : 0 < val r := lt_of_lt_of_le (mul_pos s0 (by norm_num)) r2
  have ss : s * s ≤ 2 ^ 1000 := (mul_le_mul S1 S1 s0.le (by positivity)).trans (by norm_num)
  have r5 : val r ≤ 2 ^ 500 := by
    have g : OnGrid ((2 : ℝ) ^ 500) := ⟨1, 500, by norm_num, by norm_num, by norm_num⟩
    rw [hrd, sqrt_val hp.fh h0, ← roundAt_of_onGrid g]
    exact Model.roundAt_mono _ S1
  have W0 : 0 ≤ s * s := by positivity
  have rr : |val r * val r| ≤ s * s * (1 + 1 / 2 ^ 50) := by
    refine (mul_le' r1 r1).trans ?_
    have : (1 + 1 / 2 ^ 52 : ℝ) * (1 + 1 / 2 ^ 52) ≤ 1 + 1 / 2 ^ 50 := by norm_num
    have := mul_le_mul_of_nonneg_left this W0
    linarith only [this]
  have r3 : |val r| = val r := abs_of_pos r0
  -- the product and the rest
  have rP : |val r * val r| ≤ 2 ^ 1000 := by
    rw [← r3] at r5; exact (mul_le' r5 r5).trans (by norm_num)
  have fit : Fit r r := by
    have a : 1 / 2 ^ 400 ≤ |val r| := by
      rw [r3]; linarith only [r2, s1, show (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 60 * (1 - 1 / 2 ^ 52) by norm_num]
    have c : |val r| ≤ 2 ^ 900 := r1.trans (by linarith only [S1, show (2 : ℝ) ^ 500 * (1 + 1 / 2 ^ 52) ≤ 2 ^ 900 by norm_num])
    exact .inr ⟨a, a, c, c⟩
  obtain ⟨fP, -, eP⟩ := op_mul fr fr rP
  obtain ⟨fE, eE⟩ := mulE_err b fr fr fit rP
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  have small : (1 : ℝ) / 2 ^ 300 ≤ 1 := by norm_num
  have W1 : 1 / 2 ^ 120 ≤ s * s := le_trans (le_of_eq (by norm_num)) (mul_le_mul s1 s1 (by positivity) s0.le)
  have one : (1 : ℝ) * 2 ^ 53 ≤ 2 ^ 998 := by norm_num
  have d0 : |val p.1 - val r * val r| ≤ 201 / 100 * (s * s / 2 ^ 53) := by
    have e : val p.1 - val r * val r = -((val r - s) * (val r + s)) := by rw [v2]; ring
    have q : |val r + s| ≤ s * (2 + 1 / 2 ^ 52) := by
      refine (tri2 r1 (le_of_eq (abs_of_pos s0))).trans (le_of_eq (by ring))
    rw [e, abs_neg]
    refine (mul_le' hr q).trans ?_
    linarith only [W0]
  have d1 : |val p.1 - val (r * r)| ≤ s * s / 2 ^ 50 := by
    have := tri2 d0 (ng eP); rw [show val p.1 - val r * val r + -(val (r * r) - val r * val r) = val p.1 - val (r * r) by ring] at this
    linarith only [this, rr, W0, W1, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 * (1 / 2) by norm_num]
  obtain ⟨f1, -, e1⟩ := op_sub hp.fh fP (d1.trans (by linarith only [ss, W0]))
  have d2 : |val (p.1 - r * r) - val (mulE b r r (r * r))| ≤ s * s / 2 ^ 49 + 1 := by
    have h := tri3 e1 d0 (ng eE)
    rw [show val (p.1 - r * r) - (val p.1 - val (r * r)) + (val p.1 - val r * val r) + -(val (mulE b r r (r * r)) - (val r * val r - val (r * r))) =
      val (p.1 - r * r) - val (mulE b r r (r * r)) by ring] at h
    linarith only [h, d1, W0, t1, small, show (1 : ℝ) / 2 ^ 300 + 1 / 2 ^ 300 ≤ 1 by norm_num]
  obtain ⟨f2, -, e2⟩ := op_sub f1 fE (d2.trans (by linarith only [ss, one]))
  have M1 : lam * s ≤ s * s := mul_le_mul_of_nonneg_right ls' s0.le
  have M2 : lam * s ≤ s * s / 2 ^ 20 := (mul_le_mul_of_nonneg_right lw s0.le).trans (le_of_eq (by ring))
  have d3 : |val (p.1 - r * r - mulE b r r (r * r)) + val p.2| ≤ s * s / 2 ^ 10 + 3 := by
    have h := tri3 e2 d2 hxl
    rw [sub_add_cancel] at h
    linarith only [h, d2, M2, W0, t1, small]
  obtain ⟨f3, -, e3⟩ := op_add f2 hp.fl (d3.trans (by linarith only [ss, one]))
  obtain ⟨g1, g2⟩ := rest (η := 1 / 2 ^ 300) (t := 1 / 2 ^ 1000) W0 (by positivity)
    (by linarith only [W1, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 / 2 ^ 120 by norm_num]) t1 d0
    (rr.trans (by linarith only [W0])) hxl eP e1 eE e2 e3
  -- the divisor
  obtain ⟨-, c2⟩ : Fin64 (word 0x4000000000000000) ∧ val (word 0x4000000000000000) = 2 := by
    have := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
    exact ⟨this.1, by have h := this.2; norm_num at h; exact h⟩
  have fc2 : Fin64 (word 0x4000000000000000) := (of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)).1
  obtain ⟨fd, vd, -⟩ := op_mul fc2 fr (by
    rw [c2, abs_mul, abs_two]; linarith only [r1, S1, show (2 : ℝ) ^ 500 * 4 ≤ 2 ^ 1000 by norm_num, s0])
  rw [c2, roundAt_of_onGrid (onGrid_two_mul (onGrid_val fr))] at vd
  set g3 := p.1 - r * r - mulE b r r (r * r) + p.2 with hg3
  have η1 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 240 * s := by
    linarith only [s1, show (1 : ℝ) / 2 ^ 300 = 1 / 2 ^ 240 * (1 / 2 ^ 60) by norm_num]
  have d4 : |val g3 / val (word 0x4000000000000000 * r)| ≤ 4 * s + 1 := by
    rw [vd, abs_div, abs_of_pos (by positivity : 0 < 2 * val r), div_le_iff₀ (by positivity)]
    have q := mul_le_mul_of_nonneg_left r2 s0.le
    linarith only [g2, q, M1, W0, r2, s1, s0, show (1 : ℝ) / 2 ^ 300 * 6 ≤ 1 / 2 ^ 60 by norm_num]
  have fc := div_fin f3 fd (by rw [vd]; positivity) ((d4.trans (by linarith only [S1, show (2 : ℝ) ^ 500 * 4 + 1 ≤ 2 ^ 1000 by norm_num])).trans big900)
  have ec := rerr (val g3 / val (word 0x4000000000000000 * r))
  rw [← div_val fd fc, vd] at ec
  obtain ⟨k1, k2⟩ := root_real (s := s) (r := val r) (xl := val p.2) (X := X) (lam := lam) (th := th) (kap := kap) (g3 := val g3) (η := 1 / 2 ^ 240)
    s0 hr hxl ls hth X0 (by rw [← v2]; exact hp.e.trans (mul_le_mul_of_nonneg_left h1 k0)) (by positivity)
    (by rw [← v2]; exact g1.trans (by linarith only [η1])) (g2.trans (by linarith only [η1]))
    (ec.trans (by linarith only [show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 240 by norm_num]))
  -- the last sum
  have lS : lam ≤ 2 ^ 500 := ls'.trans S1
  have e8 : (8 : ℝ) * (1 / 2 ^ 240) ≤ 1 / 2 ^ 230 := by norm_num
  have lc : |val (g3 / (word 0x4000000000000000 * r))| ≤ 11 / 10 * (S / 2 ^ 53 + lam) + 1 / 2 ^ 230 := k1.trans (by linarith only [h2, e8])
  have F := fast_err fr fc (r1.trans (by linarith only [S1, s0, show (2 : ℝ) ^ 500 * 2 ≤ 2 ^ 900 by norm_num])) lc
    (by linarith only [hS, lS, show (2 : ℝ) ^ 500 * 4 + 1 ≤ 2 ^ 900 by norm_num, show (1 : ℝ) / 2 ^ 230 ≤ 1 by norm_num])
    (tri2 (r1.trans (by linarith only [h2] : _ ≤ S * (1 + 1 / 2 ^ 52))) lc)
  have S0 : 0 < S := s0.trans_le h2
  have a1 : (1 : ℝ) / 2 ^ 230 * 2 + 1 / 2 ^ 990 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have th1 := mul_le_mul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 53)) lam) th0
  have F := (F.near k2).mono (H' := S + 5 * (S / 2 ^ 53 + lam) + 1 / 2 ^ 200) (L' := S / 2 ^ 53 + 12 * (S / 2 ^ 53 + lam) / 2 ^ 53 + 1 / 2 ^ 200)
    (e' := 11 / 10 * kap + (S / 2 ^ 53 + lam) * th + 16 * (S / 2 ^ 53 + lam) / 2 ^ 53 + 1 / 2 ^ 200)
    (by linarith only [a1, l0, S0]) (by linarith only [a1, l0, S0])
    (by linarith only [a1, l0, S0, h2, th1, e8, show (1 : ℝ) / 2 ^ 991 ≤ 1 / 2 ^ 990 by norm_num])
  exact F

/-- The square root of a pair, whose head has a root in `[ρ, S]`. -/
theorem Pb.rootd (b : Bool) (hp : Pb p X H (lam * ρ) (kap * ρ)) (h0 : 0 ≤ val p.1) (h1 : ρ ≤ √(val p.1)) (h2 : √(val p.1) ≤ S)
    (hρ : 1 / 2 ^ 60 ≤ ρ) (hS : S ≤ 2 ^ 499) (hl : lam ≤ th * ρ) (hth : th ≤ 1 / 2 ^ 20) (X0 : 0 ≤ X) :
    Pb (rootdD b p) (√X) (S + 5 * (S / 2 ^ 53 + lam) + 1 / 2 ^ 200) (S / 2 ^ 53 + 12 * (S / 2 ^ 53 + lam) / 2 ^ 53 + 1 / 2 ^ 200)
      (11 / 10 * kap + (S / 2 ^ 53 + lam) * th + 16 * (S / 2 ^ 53 + lam) / 2 ^ 53 + 1 / 2 ^ 200) :=
  hp.rootdW b h0 h1 h2 hρ (hS.trans (by norm_num)) hl hth X0

end Mathri.Special.BesselN.F64
