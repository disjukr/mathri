/-
`zeta(s, q)` by direct terms and Euler–Maclaurin's formula at `q + 7` (`sumF`) is within an ulp (`near`).

The bound, in units of `2^-55 ζ(s, q)`, of which `BackAbs` allows 29/16: 1.003 from the powers, 0.25 from the formula's
remainder, 0.08 from the running sum, 0.32 from the last step and 0.07 from `q - qh`, dropped in one term.
-/
module

public import Mathri.Special.Zeta.F64.Terms
public import Mathri.Special.Zeta.Bounds
import Mathri.Special.Zeta.F64.NearCore
import Mathri.Special.Zeta.F64.Bnd
import Mathri.Special.F64.BackAbs

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem ex0 {x y c : ℝ} {n : ℕ} (h : |x - y| ≤ if n = 1 then c else 0) (hn : n ≠ 1) : x = y := by
  rw [ite_eq_right hn] at h
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))

/-- **`sumF`**, for `q^-s` below `2^896`. -/
theorem near (b : Bool) {s q : Binary64} (D : Dom s q) {K : ℤ} (S : Scl (upF q) (thrF q) K) (fb : Fin64 (backF q))
    (vb : val (backF q) = 2 ^ (-K)) (hK : (K = 0 ∧ val q ≤ 1) ∨ (K = 256 ∧ 1 < val q))
    {P0 : Binary64 × Binary64 × Binary64} (p0 : Pk K (val s) (val q) P0) (big : (2 : ℝ) ^ K * val q ^ (-val s) ≤ 2 ^ 896) :
    Close64 (sumF b s q P0 * backF q) (hz (val s) (val q)) 0 := by
  have s1 := D.one
  have q0 := D.pos
  have sp : 0 < val s := by linarith only [s1]
  have k1 := two_pow_K K (hK.imp And.left And.left)
  have kp : (0 : ℝ) < 2 ^ K := two_zpow_pos K
  obtain ⟨-, h0, fl, vl, l1, -, gr⟩ := split D.fq q0 D.q1
  obtain ⟨fX, vX⟩ := gr 7 (by norm_num) le_rfl
  push_cast at vX
  -- the powers
  obtain ⟨x1, p1, r1, e1⟩ := term b D S hK (n := 1) le_rfl (by norm_num)
    (c := if q < d64 wT8 then d64 0 else (q - qhF q) * d64 wC) (by
      split_ifs with c
      · exact .inr ⟨rfl, by have := (lt_iff D.fq cw.1).1 c; rwa [cw.2] at this, rfl⟩
      · exact .inl ⟨rfl, fun _ => by
          by_contra g
          exact c ((lt_iff D.fq cw.1).2 (by rw [cw.2]; exact not_le.1 g))⟩)
  obtain ⟨x2, p2, r2, e2⟩ := term b D S hK (n := 2) (by norm_num) (by norm_num) (.inl ⟨rfl, fun h => by norm_num at h⟩)
  obtain ⟨x3, p3, r3, e3⟩ := term b D S hK (n := 3) (by norm_num) (by norm_num) (.inl ⟨rfl, fun h => by norm_num at h⟩)
  obtain ⟨x4, p4, r4, e4⟩ := term b D S hK (n := 4) (by norm_num) (by norm_num) (.inl ⟨rfl, fun h => by norm_num at h⟩)
  obtain ⟨x5, p5, r5, e5⟩ := term b D S hK (n := 5) (by norm_num) (by norm_num) (.inl ⟨rfl, fun h => by norm_num at h⟩)
  obtain ⟨x6, p6, r6, e6⟩ := term b D S hK (n := 6) (by norm_num) (by norm_num) (.inl ⟨rfl, fun h => by norm_num at h⟩)
  have p7 := last b D S hK
  have E1 : |x1 ^ (-val s) - (val q + 1) ^ (-val s)| ≤ 101 / 100 / 2 ^ 59 * val q ^ (-val s) := by simpa using e1
  have E2 : x2 ^ (-val s) = (val q + 2) ^ (-val s) := by simpa using ex0 e2 (by norm_num)
  have E3 : x3 ^ (-val s) = (val q + 3) ^ (-val s) := by simpa using ex0 e3 (by norm_num)
  have E4 : x4 ^ (-val s) = (val q + 4) ^ (-val s) := by simpa using ex0 e4 (by norm_num)
  have E5 : x5 ^ (-val s) = (val q + 5) ^ (-val s) := by simpa using ex0 e5 (by norm_num)
  have E6 : x6 ^ (-val s) = (val q + 6) ^ (-val s) := by simpa using ex0 e6 (by norm_num)
  clear e1 e2 e3 e4 e5 e6
  have m1 := p0.le p1 r1
  have m2 := p0.le p2 r2
  have m3 := p0.le p3 r3
  have m4 := p0.le p4 r4
  have m5 := p0.le p5 r5
  have m6 := p0.le p6 r6
  have m7 := p0.le p7 (ratio s1.le q0 (by linarith only []) D.r)
  clear r1 r2 r3 r4 r5 r6
  -- the bracket
  have x0 : 0 < val q + 7 := by linarith only [q0]
  have hr : (val q + 7) / (val s - 1) ≤ 2 ^ 64 := by
    rw [div_le_iff₀ (by linarith only [s1])]
    rcases le_total (val s) (3 / 2) with g | g
    · linarith only [D.r, g, D.s0]
    · linarith only [D.q1, g]
  obtain ⟨fh, fhl, eh, bl, A0, A1, a0, ak, K2, cK, eC⟩ := brk b D.fs D.s0 D.s1 fl fX (x := val q + 7) (by rw [vX, vl]; ring)
    (l1.trans (by have := x0; linarith only [this])) (by linarith only [q0]) (by linarith only [D.q1]) hr rfl rfl rfl
  have fo := formula s1 q0
  have hem := (hz_em13 s1 x0).trans (rem_le sp q0)
  have c1 := corr_first sp q0
  have c2 := corr_rest sp q0
  have c3 := corr_le sp q0
  have dr := drop (K := K) k1 s1 q0 D.q1
  have hb := hz_big (hK.imp And.left And.left) D.s0 q0 big
  have hp := hz_pos s1 q0
  have h77 := hz_pos s1 x0
  have y11 := Real.rpow_pos_of_pos (show 0 < val q + 1 by linarith only [q0]) (-val s)
  have one : K = 0 → 1 ≤ hz (val s) (val q) := fun k => by
    have g1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos q0 ((hK.resolve_right (by rw [k]; norm_num)).2)
      (by linarith only [sp] : -val s ≤ 0)
    have g2 := hz_split s1 q0
    have g3 := hz_pos s1 (show 0 < val q + 1 by linarith only [q0])
    linarith only [g1, g2, g3]
  have pQ := Real.rpow_pos_of_pos q0 (-val s)
  have p7' := Real.rpow_pos_of_pos x0 (-val s)
  rw [mul_sub] at c2
  unfold sumF termF
  dsimp only
  rw [tailF_eq]
  dsimp only
  clear hr l1 gr h0 vX vl fl fX
  generalize brkF b s (q - qhF q) (qhF q + d64 (wN 7)) = H at *
  generalize pkF b (upF q) (thrF q) (-s) ((if q < d64 wT8 then d64 0 else (q - qhF q) * d64 wC) / (qhF q + d64 (wN 1)))
    (qhF q + d64 (wN 1)) = P1 at *
  generalize pkF b (upF q) (thrF q) (-s) ((q - qhF q) * d64 wC / (qhF q + d64 (wN 2))) (qhF q + d64 (wN 2)) = P2 at *
  generalize pkF b (upF q) (thrF q) (-s) ((q - qhF q) * d64 wC / (qhF q + d64 (wN 3))) (qhF q + d64 (wN 3)) = P3 at *
  generalize pkF b (upF q) (thrF q) (-s) ((q - qhF q) * d64 wC / (qhF q + d64 (wN 4))) (qhF q + d64 (wN 4)) = P4 at *
  generalize pkF b (upF q) (thrF q) (-s) ((q - qhF q) * d64 wC / (qhF q + d64 (wN 5))) (qhF q + d64 (wN 5)) = P5 at *
  generalize pkF b (upF q) (thrF q) (-s) ((q - qhF q) * d64 wC / (qhF q + d64 (wN 6))) (qhF q + d64 (wN 6)) = P6 at *
  generalize pkF b (upF q) (thrF q) (-s) ((q - qhF q) * d64 wC * (d64 wOne / (qhF q + d64 (wN 7)))) (qhF q + d64 (wN 7)) =
    P7 at *
  have t0 := p0.T
  have t1 := p1.T
  have t2 := p2.T
  have t3 := p3.T
  have t4 := p4.T
  have t5 := p5.T
  have t6 := p6.T
  have t7 := p7.T
  have n0 : val P0.1 = 0 → val P7.1 = 0 := fun h => le_antisymm (h ▸ m7) t7.T0
  clear p0 p1 p2 p3 p4 p5 p6 p7
  rw [E2] at t2; rw [E3] at t3; rw [E4] at t4; rw [E5] at t5; rw [E6] at t6
  clear E2 E3 E4 E5 E6
  generalize val s / (val q + 7) * em (val s / (val q + 7)) (1 / (val q + 7)) bR 1 = R at *
  generalize val s / (val q + 7) * em (val s / (val q + 7)) (1 / (val q + 7)) bM 1 = Kc at *
  generalize val s / (val q + 7) = a at *
  generalize (val q + 7) / (val s - 1) + 1 / 2 = A at *
  generalize hz (val s) (val q + 7) = H7 at *
  have dist : ∀ {u v w : ℝ}, u ≤ v * w → 2 ^ K * u ≤ v * (2 ^ K * w) := fun h => by
    have := mul_le_mul_of_nonneg_left h kp.le; linarith only [this]
  have sc : ∀ {u v w : ℝ}, |u| ≤ v * w → |2 ^ K * u| ≤ v * (2 ^ K * w) := fun h => by
    rw [abs_mul, abs_of_pos kp]; exact dist h
  have C := core b (H := H) (A := A) (R := R) (Kc := Kc) (a := a) (Y1' := 2 ^ K * (val q + 1) ^ (-val s)) (H7 := 2 ^ K * H7)
    (σ := 2 ^ K * hz (val s) (val q)) t0 t1 t2 t3 t4 t5 t6 t7 m1 m2 m3 m4 m5 m6 n0
    (by rw [← mul_sub]; exact sc E1) (by rw [fo]; ring) (mul_pos kp h77).le (mul_pos kp y11).le
    (by rw [mul_assoc, ← mul_sub]; exact sc hem) (by rw [mul_assoc]; exact dist c1)
    (by rw [mul_assoc]; refine dist (le_trans (le_of_eq ?_) c2); ring) (by rw [mul_assoc]; exact dist c3) (fun h => dr h) hb fh fhl eh bl A0 A1 a0 ak
    K2 cK eC
  obtain ⟨f, g, z, vz, hd⟩ := C
  rcases hK with ⟨k, -⟩ | ⟨k, -⟩
  · rw [k, zpow_zero, one_mul] at hd
    refine Mathri.Special.F64.back_one f g fb (by rw [vb, k, neg_zero, zpow_zero]) vz (one k) (hd.trans ?_)
    have := one k
    have n : (2 : ℝ) ^ (-825 : ℤ) ≤ 1 / 2 ^ 59 := by norm_num
    linarith only [this, n]
  · have := Mathri.Special.F64.back_abs (σ := 2 ^ K * hz (val s) (val q)) (k := -K) f g fb vb vz (by rw [k]; norm_num) (by positivity)
      (hd.trans (by rw [k]; norm_num))
    rwa [mul_comm (2 ^ K : ℝ), mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one] at this

end Mathri.Special.Zeta.F64
