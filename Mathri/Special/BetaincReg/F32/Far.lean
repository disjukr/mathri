/-
On the side chosen, the fraction or the small form within an ulp (`far_ok`), and the sum `S0` of the comparison for the uniform form
(`s0_near`).
-/
module

public import Mathri.Special.BetaincReg.F32.Fn
public import Mathri.Special.Beta.Spec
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

theorem big {z : ℝ} (h : |z| ≤ 2 ^ 400) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- On the side chosen. -/
theorem far_ok {K : Ker} (hK : KerOK K) (f s : Bool) {A B X Y D R : Binary64} {a b x : ℝ} (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b)
    (hX : Nr 1 X x) (hY : Nr 1 Y (1 - x)) (hD : Fin64 D ∧ |val D - ((a + b) * x - a)| ≤ 3 / 2 ^ 53 * |(a + b) * x - a| + 1 / 2 ^ 1000)
    (hR : Fin64 R ∧ val R = Model.roundAt fmt (a + b)) (hR1 : Nr 1 R (a + b)) (a0 : 1 / 2 ^ 149 ≤ a) (a1 : a ≤ 2 ^ 128) (b0 : 1 / 2 ^ 149 ≤ b)
    (b1 : b ≤ 2 ^ 128) (x0 : 1 / 2 ^ 149 ≤ x) (x1 : x < 1) (y0 : 1 / 2 ^ 149 ≤ 1 - x) (hr : Reg a b x) :
    Ulp1 (if (if s then A else cN 1) < cN 1 then rndF (smF K A B X) else farF K f A B X Y D R s) (co s (betainc a b x)) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
  push_cast at v1
  have L1 : (if s then A else cN 1) < cN 1 ↔ s = true ∧ a < 1 := by
    cases s with
    | false => rw [lt_iff (by exact f1) f1]; simp
    | true => rw [lt_iff (by exact hA.1) f1, v1]; simp [hA.2]
  by_cases c : (if s then A else cN 1) < cN 1
  · rw [ite_eq_left c]
    obtain ⟨rfl, ca⟩ := L1.1 c
    have nA : Nr 0 A a := by have := Nr.exact hA.1 (by rw [hA.2]; exact ap.le) 0; rwa [hA.2] at this
    obtain ⟨h1, h2⟩ : x ≤ 1025 / 2048 ∧ x * (a + b + 2) ≤ 3075 / 1024 := by
      rcases hr with ⟨h, -⟩ | ⟨-, h⟩
      · linarith only [h, ca]
      · rcases h with ⟨h, -, -⟩ | ⟨-, -, h⟩ | ⟨hb, -, h⟩
        · linarith only [h, ca]
        · have g1 := mul_le_mul_of_nonneg_left (le_max_right (a + b + 2) 6) xp.le
          have g2 := mul_le_mul_of_nonneg_left (le_max_left (a + b + 2) 6) xp.le
          constructor <;> linarith only [h, g1, g2]
        · rw [max_eq_right (by linarith only [hb, ca])] at h
          have g : x ≤ 1025 / 2048 := by linarith only [h]
          have := mul_le_mul g (by linarith only [hb, ca] : a + b + 2 ≤ 4) (by positivity) (by norm_num)
          exact ⟨g, this.trans (by norm_num)⟩
    obtain ⟨g1, g2⟩ := smF_near hK nA hB hX a0 ca b0 b1 x0 h1 h2
    have I1 := FloatLib.Numerics.betainc_le_one ap bp xp.le x1.le
    have I0 := FloatLib.Numerics.betainc_nonneg ap bp xp.le x1.le
    simp only [co, ite_true]
    exact rnd31 g1 (by linarith only [I1]) (by linarith only [I0]) (g2.trans (le_add_of_nonneg_right (by positivity)))
  · rw [ite_eq_right c]
    rw [L1, not_and, not_lt] at c
    have hR' : Fin64 R ∧ val R = Model.roundAt fmt (val A + val B) := by rw [hA.2, hB.2]; exact hR
    obtain ⟨F, r8⟩ := flags_ok hA.1 hB.1 hR' (by rw [hA.2]; exact ap) (by rw [hB.2]; exact bp)
    rw [hA.2, hB.2] at F
    unfold farF
    simp only
    obtain ⟨fH, vH⟩ := of_decodes (w := wmH) (q := -(1 / 2)) (by decide +kernel)
    have vH' : val (c64 wmH) = -(1 / 2) := by rw [vH]; norm_num
    -- `d/a` where `a ≥ 8`
    have fQ : ge8 A = true → Fin64 (D * (cN 1 / A)) := fun h => by
      have a8 := (ge8_iff hA.1).1 h
      rw [hA.2] at a8
      have fI := div_fin f1 hA.1 (by rw [hA.2]; exact ap.ne') (by
        rw [v1, hA.2, abs_of_pos (by positivity)]
        exact ((div_le_one ap).2 (by linarith only [a8])).trans (by norm_num))
      have r := (abs_le.1 (rn64 (1 / a))).2
      have r' := (abs_le.1 (rn64 (1 / a))).1
      have vI : val (cN 1 / A) = Model.roundAt fmt (1 / a) := by rw [div_val hA.1 fI, v1, hA.2]
      rw [← vI, abs_of_pos (by positivity)] at r r'
      have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
      have i8 : 1 / a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) a8
      have i0 : 0 < 1 / a := by positivity
      have dl : |(a + b) * x - a| ≤ 2 ^ 130 := by
        have k1 := mul_le_mul_of_nonneg_left x1.le (add_pos ap bp).le
        have k2 := mul_pos (add_pos ap bp) xp
        rw [abs_le]; norm_num at a1 b1 ⊢; constructor <;> linarith only [k1, k2, a1, b1, ap, bp]
      have hd := hD.2
      have k := abs_sub_abs_le_abs_sub (val D) ((a + b) * x - a)
      refine mul_fin hD.1 fI (big ?_)
      rw [abs_mul]
      generalize (1 : ℝ) / 2 ^ 1000 = z at *
      have g1 : |val D| ≤ 2 ^ 131 := by norm_num at hd dl k t ⊢; linarith only [hd, dl, k, t]
      have g2 : |val (cN 1 / A)| ≤ 1 := by
        generalize 1 / a = w at *
        norm_num at r r' t; rw [abs_le]; constructor <;> linarith only [r, r', t, i8, i0]
      exact (mul_le_mul g1 g2 (abs_nonneg _) (by positivity)).trans (by norm_num)
    refine frac_good hK ⟨hA, hB, hR1, a0, a1, b0, b1, F, r8⟩ hX hY hD x0 x1 y0 hr (fun h => ?_) (fun h h' => ?_) c
    · unfold gfl at h
      split_ifs at h with q
      rw [lt_iff (fQ h) fH, vH'] at q
      exact ⟨h, not_lt.1 q⟩
    · unfold gfl at h
      split_ifs at h with q
      · rw [lt_iff (fQ h') fH, vH'] at q; exact q.le
      · rw [h'] at h; exact absurd h (by decide)

/-- `S0`. -/
theorem s0_near {a b x : Binary32} (ha : Pos32 a) (hb : Pos32 b) (hx : Pos32 x) (x1 : F32.val x < 1)
    (a1 : F32.val a ≤ 2 ^ 128) (b1 : F32.val b ≤ 2 ^ 128) (lo : ∀ {y : Binary32}, Pos32 y → 1 / 2 ^ 149 ≤ F32.val y) (y0 : 1 / 2 ^ 149 ≤ 1 - F32.val x) :
    Nr 4 (s0F (extF a) (extF b) (extF x)) (F32.val x * F32.val b + (F32.val a - F32.val x * F32.val a)) := by
  obtain ⟨fA, vA⟩ := ext_spec ha.1
  have pr : ∀ {z : Binary32}, Pos32 z → F32.val z ≤ 2 ^ 128 → Fin64 (extF x * extF z) ∧ val (extF x * extF z) = F32.val x * F32.val z := fun {z} hz z1 => by
    obtain ⟨fX, vX⟩ := ext_spec hx.1
    obtain ⟨fZ, vZ⟩ := ext_spec hz.1
    have g := prod_grid hx.1 hz.1
    have p := mul_pos hx.2 hz.2
    have f := mul_fin fX fZ (big (by
      rw [vX, vZ, abs_of_pos p]
      exact (mul_le_mul x1.le z1 hz.2.le zero_le_one).trans (by norm_num)))
    exact ⟨f, by rw [mul_val f, vX, vZ, roundAt_of_onGrid g]⟩
  obtain ⟨f1, v1⟩ := pr hb b1
  obtain ⟨f2, v2⟩ := pr ha a1
  have P : Nr 0 (extF x * extF b) (F32.val x * F32.val b) := by
    have := Nr.exact f1 (by rw [v1]; exact (mul_pos hx.2 hb.2).le) 0; rwa [v1] at this
  have la := lo ha
  have lb := lo hb
  have lx := lo hx
  have a0 := ha.2
  have b0 := hb.2
  have x0 := hx.2
  generalize F32.val a = a' at *
  generalize F32.val b = b' at *
  generalize F32.val x = x' at *
  have q1 : 1 / 2 ^ 298 ≤ a' - x' * a' := by
    have := mul_le_mul la y0 (by positivity) a0.le
    rw [one_div_mul_one_div, ← pow_add] at this
    linarith only [this]
  have q2 : a' - x' * a' ≤ 2 ^ 128 := by have := mul_pos x0 a0; linarith only [this, a1]
  have p1 : 0 < x' * b' := mul_pos x0 b0
  have p2 : x' * b' ≤ 2 ^ 128 := (mul_le_mul x1.le b1 b0.le zero_le_one).trans (by norm_num)
  have q0 : 0 < a' - x' * a' := lt_of_lt_of_le (by positivity) q1
  have Q : Nr 1 (extF a - extF x * extF a) (a' - x' * a') := by
    have f := sub_fin fA f2 (big (by rw [vA, v2, abs_of_pos q0]; exact q2.trans (by norm_num)))
    refine ⟨f, by rw [abs_of_pos q0], ?_⟩
    have r := rn64 (a' - x' * a')
    rw [sub_val f, vA, v2]
    refine r.trans ?_
    rw [abs_of_pos q0]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 298) := by
      rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have m := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    refine (add_le_add le_rfl (this.trans m)).trans (le_of_eq ?_)
    norm_num; ring
  exact (Nr.add (P.mono (by norm_num) le_rfl) Q (mid_of (n := 298) (by norm_num) (by linarith only [q1, p1])
    ((add_le_add p2 q2).trans (by norm_num))) (by norm_num)).mono (by norm_num) le_rfl

end Mathri.Special.BetaincReg.F32
