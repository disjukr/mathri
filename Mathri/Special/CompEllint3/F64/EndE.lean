/-
The defect `E = W - P A` of a state in pairs, as a double (`endE_nd`), and the heads of the pairs, at the scale of the state
(`nd_head`), for `cjD` of `Mathri.Special.CompEllint3.F64.Step`.
-/
module

public import Mathri.Special.CompEllint3.F64.StepOk
public import Mathri.Special.F64.Nd
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {κ l e s x X M P A W ε ρ : ℝ} {p q w : Pair}

/-- A finite double at a scale, exactly. -/
theorem nd_self {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 200 ≤ s) (h1 : s ≤ 2 ^ 200) : Nd x s (val x / s) 0 := by
  have : 0 < s := lt_of_lt_of_le (by positivity) h0
  exact ⟨fx, h0, h1, by rw [mul_div_cancel₀ _ this.ne']; simp⟩

/-- The head of a pair. -/
theorem nd_head (h : Wq κ l p X) (hX : X = s * x) (hx : |x| ≤ M) (l0 : 0 ≤ l) (hk : κ ≤ 2 ^ 34) (h0 : 1 / 2 ^ 200 ≤ s)
    (h1 : s ≤ 2 ^ 200) (he : (l / 2 ^ 53 + 1 / 2 ^ 66) * M ≤ e) : Nd p.1 s x e := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) h0
  refine ⟨h.fh, h0, h1, ?_⟩
  have aX : |X| = s * |x| := by rw [hX, abs_mul, abs_of_pos sp]
  have hk' : κ / 2 ^ 100 ≤ 1 / 2 ^ 66 := by rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; exact hk
  rw [← hX, show val p.1 - X = (val p.1 + val p.2 - X) - val p.2 by ring]
  refine (abs_sub _ _).trans ?_
  have i1 := mul_le_mul_of_nonneg_right hk' (abs_nonneg X)
  have i2 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (l / 2 ^ 53 + 1 / 2 ^ 66) * s)
  have i3 := mul_le_mul_of_nonneg_right he sp.le
  have a := h.err
  have c := h.ln
  rw [aX] at i1 a c
  linarith only [i1, i2, i3, a, c]

/-- **The defect**: `(w - q)` of pairs of `W` and `P A`, relative to `P A`. -/
theorem endE_nd (hw : Wp κ 5 40 w W) (hq : Wp (2 * κ + 2 ^ 15) 4 80 q X) (X0 : 0 < X) (h0 : 1 / 2 ^ 200 ≤ X) (h1 : X ≤ 2 ^ 200)
    (hk : κ ≤ 2 ^ 34) (hε : W = X * (1 + ε)) (he : |ε| ≤ ρ) (r1 : ρ ≤ 7 / 100) :
    Nd ((w.1 - q.1) + (w.2 - q.2)) X ε (201 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 64) := by
  have e0 := abs_le.1 he
  have aW : |W| ≤ 107 / 100 * X := by
    rw [hε, abs_mul, abs_of_pos X0, abs_of_pos (by linarith only [e0.1, r1])]
    have := mul_le_mul_of_nonneg_left (by linarith only [e0.2, r1] : 1 + ε ≤ 107 / 100) X0.le
    linarith only [this]
  have a1 := hw.err
  have a2 := hw.ln
  have b1 := hq.err
  have b2 := hq.ln
  rw [abs_of_pos X0] at b1 b2
  have hk1 : κ / 2 ^ 100 ≤ 1 / 2 ^ 66 := by rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; exact hk
  have hk2 : (2 * κ + 2 ^ 15) / 2 ^ 100 ≤ 201 / 100 / 2 ^ 66 := by rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]
  have a1' : |val w.1 + val w.2 - W| ≤ 107 / 100 / 2 ^ 66 * X :=
    a1.trans ((mul_le_mul hk1 aW (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
  have a2' : |val w.2| ≤ 107 / 20 / 2 ^ 53 * X :=
    a2.trans ((mul_le_mul_of_nonneg_left aW (by positivity)).trans (le_of_eq (by ring)))
  have b1' := b1.trans (mul_le_mul_of_nonneg_right hk2 X0.le)
  have dv : ∀ {y c : ℝ}, |y| ≤ c * X → |y / X| ≤ c := fun h => by rw [abs_div, abs_of_pos X0, div_le_iff₀ X0]; exact h
  have a3 := dv a1'
  have a4 := dv a2'
  have b3 := dv b1'
  have b4 := dv b2
  have n1 := nd_self hw.fh h0 h1
  have n2 := nd_self hw.fl h0 h1
  have n3 := nd_self hq.fh h0 h1
  have n4 := nd_self hq.fl h0 h1
  rw [show (val w.1 + val w.2 - W) / X = val w.1 / X + val w.2 / X - (1 + ε) by rw [hε]; field_simp] at a3
  rw [show (val q.1 + val q.2 - X) / X = val q.1 / X + val q.2 / X - 1 by field_simp] at b3
  generalize val w.1 / X = w1 at *
  generalize val w.2 / X = w2 at *
  generalize val q.1 / X = q1 at *
  generalize val q.2 / X = q2 at *
  clear a1 a2 b1 b2 a1' a2' b1' hw hq hε aW dv h0 h1 X0 hk hk1 hk2
  rw [abs_le] at a3 a4 b3 b4
  norm_num at a3 a4 b3 b4
  have m1 := n1.sub n3 (A := ρ + 1 / 2 ^ 49) (e := ρ / 2 ^ 53 + 1 / 2 ^ 100) (abs_le.2 ⟨by norm_num; linarith only [a3.1, a4.2, b3.2, b4.1, e0.1], by norm_num; linarith only [a3.2, a4.1, b3.1, b4.2, e0.2]⟩)
    (by norm_num; linarith only []) (by norm_num; linarith only [r1])
  have m2 := n2.sub n4 (A := 1 / 2 ^ 49) (e := 1 / 2 ^ 100) (abs_le.2 ⟨by norm_num; linarith only [a4.1, b4.2], by norm_num; linarith only [a4.2, b4.1]⟩)
    (by norm_num) (by norm_num)
  have d : |w1 - q1 + (w2 - q2) - ε| ≤ 308 / 100 / 2 ^ 66 := abs_le.2 ⟨by norm_num; linarith only [a3.1, b3.2], by norm_num; linarith only [a3.2, b3.1]⟩
  have d' := abs_le.1 d
  norm_num at d'
  exact (m1.add m2 (A := ρ + 1 / 2 ^ 60) (e := 2 * ρ / 2 ^ 53 + 1 / 2 ^ 70) (abs_le.2 ⟨by norm_num; linarith only [d'.1, e0.1], by norm_num; linarith only [d'.2, e0.2]⟩)
    (by norm_num; linarith only [r1]) (by norm_num; linarith only [r1])).to (by
      have r0 := (abs_nonneg _).trans he
      norm_num at d ⊢; linarith only [d, r0])

end Mathri.Special.CompEllint3.F64
