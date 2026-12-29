/-
**`I_x(a, b)` within an ulp** (`ker_ok`): the kernel of `Mathri.Special.BetaincReg.F32.Fn` on each of its paths, for all finite binary32
`a, b > 0` and `0 < x < 1`.
-/
module

public import Mathri.Special.BetaincReg.F32.Fn
public import Mathri.Special.Beta.Spec
import Mathri.Special.BetaincReg.F32.Far
import Mathri.Special.BetaincReg.F32.Side
import Mathri.F64.Scale
import Mathri.F32.Class
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32
open Mathri.Special.Beta (Pos32)
open FloatLib.Numerics (betainc betainc_add_betainc)

/-- **The kernel.** -/
theorem ker_ok {K : Ker} (hK : KerOK K) (f : Bool) {a b x : Binary32} (ha : Pos32 a) (hb : Pos32 b) (hx : Pos32 x) (x1 : F32.val x < 1) :
    Ulp1 (kerF K f (extF a) (extF b) (extF x)) (betainc (F32.val a) (F32.val b) (F32.val x)) := by
  obtain ⟨fA, vA⟩ := ext_spec ha.1
  obtain ⟨fB, vB⟩ := ext_spec hb.1
  obtain ⟨fX, vX⟩ := ext_spec hx.1
  have hi : ∀ {y : Binary32}, Pos32 y → F32.val y ≤ 2 ^ 128 := fun {y} hy => by
    have := F32.abs_val_lt y hy.1
    rw [abs_of_pos hy.2] at this
    exact_mod_cast this.le
  have lo : ∀ {y : Binary32}, Pos32 y → 1 / 2 ^ 149 ≤ F32.val y := fun {y} hy => by
    obtain ⟨n, hn⟩ := mul149 hy.1
    have h0 := hy.2
    rw [hn] at h0 ⊢
    have : 0 < n := by
      by_contra hc
      have : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hc
      have := mul_nonpos_of_nonpos_of_nonneg this (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 149)
      linarith only [this, h0]
    have : (1 : ℝ) ≤ n := by exact_mod_cast this
    exact le_mul_of_one_le_left (by positivity) this
  have y0 : 1 / 2 ^ 149 ≤ 1 - F32.val x := by
    obtain ⟨n, hn⟩ := mul149 hx.1
    have e : 1 - F32.val x = ((2 ^ 149 - n : ℤ) : ℝ) * (1 / 2 ^ 149) := by rw [hn]; push_cast; field_simp; norm_num
    have h0 : 0 < 1 - F32.val x := by linarith only [x1]
    rw [e] at h0 ⊢
    have : 0 < 2 ^ 149 - n := by
      by_contra hc
      have : ((2 ^ 149 - n : ℤ) : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hc
      have := mul_nonpos_of_nonpos_of_nonneg this (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 149)
      linarith only [this, h0]
    have : (1 : ℝ) ≤ ((2 ^ 149 - n : ℤ) : ℝ) := by exact_mod_cast this
    exact le_mul_of_one_le_left (by positivity) this
  have a1 := hi ha
  have b1 := hi hb
  have G := lam_grid ha.1 hb.1 hx.1
  obtain ⟨fD, kD, zD⟩ := lam_near ha.1 hb.1 hx.1 ha.2 hb.2 hx.2 a1 b1 x1.le
  have S := s0_near ha hb hx x1 a1 b1 lo y0
  have la := lo ha
  have lb := lo hb
  have lx := lo hx
  have a0 := ha.2
  have b0 := hb.2
  have x0 := hx.2
  unfold kerF
  simp only
  generalize lamF (extF a) (extF b) (extF x) = D at *
  generalize s0F (extF a) (extF b) (extF x) = S0 at *
  generalize extF a = A at *
  generalize extF b = B at *
  generalize extF x = X at *
  generalize F32.val a = a' at *
  generalize F32.val b = b' at *
  generalize F32.val x = x' at *
  obtain ⟨f0, v0⟩ := cN_val (n := 0) (by norm_num)
  obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
  obtain ⟨f8, v8⟩ := cN_val (n := 8) (by norm_num)
  push_cast at v0 v1 v8
  have nX : Nr 1 X x' := by have := Nr.exact fX (by rw [vX]; exact x0.le) 1; rwa [vX] at this
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 300) := by
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t400 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 54 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have yp : 0 < 1 - x' := lt_of_lt_of_le (by positivity) y0
  have nY : Nr 1 (cN 1 - X) (1 - x') := by
    have f := sub_fin f1 fX (by rw [v1, vX, abs_of_pos yp]; exact (by linarith only [x0] : 1 - x' ≤ 1).trans (by norm_num))
    refine ⟨f, by rw [abs_of_pos yp], ?_⟩
    have r := rn64 (1 - x')
    rw [sub_val f, v1, vX]
    refine r.trans ?_
    rw [abs_of_pos yp]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 149) := by
      rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have m := mul_le_mul_of_nonneg_left y0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    refine (add_le_add le_rfl (this.trans m)).trans (le_of_eq ?_)
    norm_num; ring
  have ab0 : 0 < a' + b' := add_pos a0 b0
  have fR : Fin64 (A + B) := add_fin fA fB (big (by rw [vA, vB, abs_of_pos ab0]; norm_num at a1 b1 ⊢; linarith only [a1, b1]))
  have hR : val (A + B) = Model.roundAt fmt (a' + b') := by rw [add_val fR, vA, vB]
  have nR : Nr 1 (A + B) (a' + b') := by
    have nA : Nr 0 A a' := by have := Nr.exact fA (by rw [vA]; exact a0.le) 0; rwa [vA] at this
    have nB : Nr 0 B b' := by have := Nr.exact fB (by rw [vB]; exact b0.le) 0; rwa [vB] at this
    exact Nr.add nA nB (mid_of (n := 149) (by norm_num) (by linarith only [la, b0]) (by norm_num at a1 b1 ⊢; linarith only [a1, b1])) (by norm_num)
  -- `d` and `D`
  set d := (a' + b') * x' - a' with hd
  have kD' : |val D - d| ≤ 7 / 2 ^ 54 * |d| := by
    rcases G with g | g
    · rw [zD g, g]; simp
    · refine kD.trans ?_
      have := t1000.trans (mul_le_mul t400 g (by positivity) (by positivity))
      generalize (1 : ℝ) / 2 ^ 1000 = z at *
      norm_num at this ⊢; linarith only [this]
  have dp : 0 < val D ↔ 0 < d := by
    have k := abs_le.1 kD'
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h] at k
      norm_num at k
      exact ⟨fun h' => by linarith only [k.2, h'], fun h' => by linarith only [k.1, h']⟩
    · rw [abs_of_nonpos h] at k
      norm_num at k
      exact ⟨fun h' => by linarith only [k.2, h', h], fun h' => absurd h' (not_lt.2 h)⟩
  have dn : 0 ≤ val D ↔ 0 ≤ d := by
    have k := abs_le.1 kD'
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h] at k
      norm_num at k
      exact ⟨fun _ => h, fun _ => by linarith only [k.1, h]⟩
    · rw [abs_of_nonpos h] at k
      norm_num at k
      exact ⟨fun h' => by linarith only [k.2, h'], fun h' => by linarith only [k.1, h', h]⟩
  have p1 := mul_pos x0 b0
  have p2 : 0 < a' - x' * a' := by have := mul_pos a0 yp; linarith only [this]
  have dM : |d| ≤ 2 ^ 130 := by
    have k1 := mul_le_mul_of_nonneg_left x1.le ab0.le
    have k2 := mul_pos ab0 x0
    rw [abs_le]; norm_num at a1 b1 ⊢; constructor <;> linarith only [k1, k2, a1, b1, a0, b0, hd]
  -- `(3 + 2^-20)·|D|`
  obtain ⟨f3, v3⟩ := of_decodes (w := w3) (q := 3 + 1 / 2 ^ 20) (by decide +kernel)
  obtain ⟨fm, vm⟩ := of_decodes (w := wm1) (q := -1) (by decide +kernel)
  have v3' : val (c64 w3) = 3 + 1 / 2 ^ 20 := by rw [v3]; norm_num
  have vm' : val (c64 wm1) = -1 := by rw [vm]; norm_num
  obtain ⟨fa, va⟩ := selp_val (c := D < cN 0) (neg_fin fD) fD
  have va' : val (if D < cN 0 then -D else D) = |val D| := by
    rw [va, val_neg fD]
    have L := lt_iff fD f0
    rw [v0] at L
    by_cases h : D < cN 0
    · rw [ite_eq_left h, abs_of_neg (L.1 h)]
    · rw [ite_eq_right h, abs_of_nonneg (not_lt.1 fun h' => h (L.2 h'))]
  have b2 : |val (c64 w3) * val (if D < cN 0 then -D else D)| = (3 + 1 / 2 ^ 20) * |val D| := by rw [v3', va', abs_mul, abs_abs, abs_of_pos (by norm_num)]
  have kA : |val D| ≤ (1 + 7 / 2 ^ 54) * |d| ∧ (1 - 7 / 2 ^ 54) * |d| ≤ |val D| := by
    have t1 := abs_sub_abs_le_abs_sub (val D) d
    have t2 := abs_sub_abs_le_abs_sub d (val D)
    rw [abs_sub_comm d (val D)] at t2
    constructor <;> linarith only [t1, t2, kD']
  have fW := mul_fin f3 fa (big (by rw [b2]; have := kA.1; norm_num at this dM ⊢; linarith only [this, dM]))
  have kW : |val (c64 w3 * (if D < cN 0 then -D else D)) - (3 + 1 / 2 ^ 20) * (|val D|)| ≤ 1 / 2 ^ 53 * ((3 + 1 / 2 ^ 20) * |val D|) + 1 / 2 ^ 1000 := by
    have := rn64 (val (c64 w3) * val (if D < cN 0 then -D else D))
    rw [b2, ← mul_val fW, v3', va'] at this
    exact this
  have W0 : 0 ≤ val (c64 w3 * (if D < cN 0 then -D else D)) := by
    rw [mul_val fW, v3', va']
    have : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))
    rw [← this]; exact Model.roundAt_mono fmt (by positivity)
  have wz : d = 0 → val (c64 w3 * (if D < cN 0 then -D else D)) = 0 := fun h => by
    rw [mul_val fW, va', zD h, abs_zero, mul_zero]; exact roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))
  generalize c64 w3 * (if D < cN 0 then -D else D) = W at *
  have LAB := lt_iff fA fB
  have hM : Fin64 (if A < B then A else B) ∧ val (if A < B then A else B) = min a' b' := by
    refine ⟨(selp_val fA fB).1, ?_⟩
    rw [(selp_val fA fB).2]
    rw [vA, vB] at LAB ⊢
    by_cases c : a' < b'
    · rw [ite_eq_left (LAB.2 c), min_eq_left c.le]
    · rw [ite_eq_right (fun h => c (LAB.1 h)), min_eq_right (not_lt.1 c)]
  have L8 : (if A < B then A else B) < cN 8 ↔ ¬(8 ≤ a' ∧ 8 ≤ b') := by
    rw [lt_iff hM.1 f8, hM.2, v8, min_lt_iff, not_and_or, not_le, not_le]
  have Sd := side_ok fA fB nX nY (by rw [vA, vB]; exact nR) (by rw [vA]; exact a0) (by rw [vA]; exact a1) (by rw [vB]; exact b0) (by rw [vB]; exact b1) lx y0
  simp only [vA, vB] at Sd
  generalize (if A < B then A else B) = M at *
  have key : ∀ s : Bool, (s = false → Reg a' b' x') → (s = true → Reg b' a' (1 - x')) →
      Ulp1 (if (if s then (if s then B else A) else cN 1) < cN 1 then rndF (smF K (if s then B else A) (if s then A else B) (if s then cN 1 - X else X))
        else farF K f (if s then B else A) (if s then A else B) (if s then cN 1 - X else X) (if s then X else cN 1 - X) (if s then -D else D) (A + B) s)
        (betainc a' b' x') := fun s h1 h2 => by
    cases s with
    | false => exact far_ok hK f false ⟨fA, vA⟩ ⟨fB, vB⟩ nX nY ⟨fD, kD⟩ ⟨fR, hR⟩ nR la a1 lb b1 lx x1 y0 (h1 rfl)
    | true =>
      have e : (b' + a') * (1 - x') - b' = -d := by rw [hd]; ring
      have := far_ok hK f true (A := B) (B := A) (X := cN 1 - X) (Y := X) (D := -D) (R := A + B) ⟨fB, vB⟩ ⟨fA, vA⟩ nY (by rw [sub_sub_cancel]; exact nX)
        ⟨neg_fin fD, by rw [e, val_neg fD, abs_neg, show -val D - -d = -(val D - d) by ring, abs_neg]; exact kD⟩
        ⟨fR, by rw [hR, add_comm]⟩ (by rw [add_comm b']; exact nR) lb b1 la a1 y0 (by linarith only [x0]) (by rw [sub_sub_cancel]; exact lx) (h2 rfl)
      have s1 := betainc_add_betainc a0 b0 x0.le x1.le
      rwa [show co true (betainc b' a' (1 - x')) = betainc a' b' x' by simp only [co, ite_true]; linarith only [s1]] at this
  have t53 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have kS := abs_le.1 S.2.2
  have dg : d ≠ 0 → (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 54 * |d| := fun h => by
    rcases G with g | g
    · exact absurd g h
    · exact t1000.trans (mul_le_mul t400 g (by positivity) (by positivity))
  by_cases c8 : 8 ≤ a' ∧ 8 ≤ b'
  · have c8' : ¬ M < cN 8 := fun h => (L8.1 h) c8
    simp only [ite_eq_right c8']
    by_cases c : S0 < W
    · rw [ite_eq_left c]
      rw [lt_iff S.1 fW] at c
      have d0 : d ≠ 0 := fun h => by
        rw [wz h] at c
        have := kS.1; norm_num at this; linarith only [this, c, p1, p2]
      have far : x' * b' + (a' - x' * a') ≤ (3 + 1 / 2 ^ 19) * |d| := by
        have k1 := (abs_le.1 kW).2
        have k2 := kA.1
        have k3 := kS.1
        have k4 := dg d0
        generalize (1 : ℝ) / 2 ^ 1000 = z at *
        norm_num at k1 k2 k3 k4 ⊢
        have := abs_nonneg d
        linarith only [k1, k2, k3, k4, c, this]
      refine key (decide (cN 0 < D)) (fun h => .inl ⟨c8.1, c8.2, ?_⟩) (fun h => .inl ⟨c8.2, c8.1, ?_⟩)
      · have h' : d ≤ 0 := by
          rw [decide_eq_false_iff_not, lt_iff f0 fD, v0, dp] at h; exact not_lt.1 h
        exact reg_big a0 b0 x0 x1 h' far
      · have h' : 0 < d := by rw [decide_eq_true_eq, lt_iff f0 fD, v0, dp] at h; exact h
        have e : (b' + a') * (1 - x') - b' = -d := by rw [hd]; ring
        have := reg_big b0 a0 yp (by linarith only [x0]) (by rw [e]; linarith only [h']) (by rw [e, abs_neg]; linarith only [far])
        exact this
    · rw [ite_eq_right c]
      rw [lt_iff S.1 fW, not_lt] at c
      have near : 3 * |d| ≤ x' * b' + (a' - x' * a') := by
        rcases eq_or_ne d 0 with h | h
        · rw [h, abs_zero, mul_zero]; exact (add_pos p1 p2).le
        · have k1 := (abs_le.1 kW).1
          have k2 := kA.2
          have k3 := kS.2
          have k4 := dg h
          have k5 := abs_pos.2 h
          by_contra hh
          rw [not_le] at hh
          generalize (1 : ℝ) / 2 ^ 1000 = z at *
          norm_num at k1 k2 k3 k4
          linarith only [k1, k2, k3, k4, k5, c, hh]
      have IN : MiIn A B D S0 a' b' x' :=
        { A := ⟨fA, vA⟩, B := ⟨fB, vB⟩, S := S, a8 := c8.1, a1 := a1, b8 := c8.2, b1 := b1, x0 := x0, x1 := x1, h3 := near
          D := ⟨fD, by
            rcases G with g | g
            · exact .inl ⟨g, zD g⟩
            · refine .inr ⟨g, kD'.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩⟩ }
      have g0 := ge0_iff fD
      rw [dn] at g0
      refine mid_good hK f IN (fun h => ?_) (fun h => g0.1 h)
      by_contra hh
      rw [g0.2 (not_le.1 hh).le] at h; exact absurd h (by decide)
  · have c8' : M < cN 8 := L8.2 c8
    simp only [ite_eq_left c8']
    rw [ite_eq_left (by rw [lt_iff fm fW, vm']; linarith only [W0])]
    refine key (decide (cN 0 < sideF A B X (cN 1 - X) (A + B) M)) (fun h => .inr ⟨c8, Sd.2.2 ?_⟩) (fun h => .inr ⟨fun h' => c8 ⟨h'.2, h'.1⟩, Sd.2.1 ?_⟩)
    · rw [decide_eq_false_iff_not, lt_iff f0 Sd.1, v0] at h; exact h
    · rw [decide_eq_true_eq, lt_iff f0 Sd.1, v0] at h; exact h

end Mathri.Special.BetaincReg.F32
