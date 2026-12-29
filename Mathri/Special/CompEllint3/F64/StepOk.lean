/-
The steps of `Mathri.Special.CompEllint3.F64.Step` against those of `Mathri.Real.CS`: a pair within `κ·2^-100` of each part of the
state goes to one within `(4κ + 2^20)·2^-100` of the next (`cjStep_ok`), whatever the sizes between `2^-60` and `2^60`.
-/
module

public import Mathri.Special.CompEllint3.F64.Mean
public import Mathri.Special.F64.WpMul
public import Mathri.Special.F64.WpDiv
public import Mathri.Special.Real.CelGap
import Mathri.F64.TwoSum
import Mathri.Special.F64.NearU
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {k l κ X Y : ℝ} {n : ℕ} {p q : Pair}

/-- What a pair of a positive real of the size of the state satisfies. -/
def Wq (κ l : ℝ) (p : Pair) (X : ℝ) : Prop := Wp κ l 40 p X

/-- The pairs of a state. -/
structure CVars.Ok (v : CVars) (κ : ℝ) (s : CS) : Prop where
  a : Wq κ (5 / 4) v.a s.a
  b : Wq κ (7 / 2) v.b s.b
  P : Wq κ (5 / 4) v.P s.P
  A : Wq κ 4 v.A s.A
  W : Wq κ 5 v.W s.W

/-- Between `2^-n` and `2^n`. -/
def Mid (n : ℕ) (x : ℝ) : Prop := 1 / 2 ^ n ≤ x ∧ x ≤ 2 ^ n

theorem Mid.pos (h : Mid n X) : 0 < X := lt_of_lt_of_le (by positivity) h.1

theorem wq_of {m : ℕ} {i : ℝ} (h : Wp k l m p X) (hk : k ≤ κ) (hl : l ≤ i) (hX : Mid 40 X) : Wq κ i p X := by
  have e := abs_of_pos hX.pos
  exact (h.size (.inr (by rw [e]; exact hX.1)) (by rw [e]; exact hX.2)).mono hk hl le_rfl

/-- The sizes of a state. -/
structure SBox (s : CS) : Prop where
  a : Mid 40 s.a
  b : Mid 40 s.b
  P : Mid 40 s.P
  A : Mid 40 s.A
  W : Mid 40 s.W

/-- `ab/P` and `W/P`, of the size of the means they go into. -/
structure SMid (s : CS) : Prop extends SBox s where
  g : Mid 40 s.g
  w : Mid 40 (s.W / s.P)
  t : Mid 40 (s.A * s.g)

/-- **A step.** -/
theorem cjStep_ok (b : Bool) {v : CVars} {s : CS} (h : v.Ok κ s) (k0 : 0 ≤ κ) (hk : κ ≤ 2 ^ 34) (B : SMid s) (B' : SBox s.next) :
    (cjStep b v).Ok (4 * κ + 2 ^ 20) s.next := by
  have a0 := B.a.pos
  have b0 := B.b.pos
  have P0 := B.P.pos
  have A0 := B.A.pos
  have W0 := B.W.pos
  norm_num at hk
  have m := h.a.mul b h.b (hk.trans (by norm_num)) (hk.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun z => absurd z (by simp [a0.ne', b0.ne'])
  have g := m.div b h.P (by norm_num; linarith only [hk]) (hk.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (mul_pos a0 b0).ne' P0.ne'
  have g' : Wp (3 * κ + 2 ^ 18) 14 40 (pDiv b (pMul b v.a v.b) v.P) s.g := by
    have e := abs_of_pos B.g.pos
    exact ((show Wp _ _ _ _ s.g from g).size (.inr (by rw [e]; exact B.g.1)) (by rw [e]; exact B.g.2)).mono (by norm_num; linarith only []) (by norm_num) le_rfl
  have w := h.W.div b h.P (hk.trans (by norm_num)) (hk.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) W0.ne' P0.ne'
  have w' : Wp (3 * κ + 2 ^ 18) 20 40 (pDiv b v.W v.P) (s.W / s.P) := by
    have e := abs_of_pos B.w.pos
    exact (w.size (.inr (by rw [e]; exact B.w.1)) (by rw [e]; exact B.w.2)).mono (by norm_num; linarith only [k0]) (by norm_num) le_rfl
  have t := h.A.mul b g' (hk.trans (by norm_num)) (by norm_num; linarith only [hk]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun z => absurd z (by simp [A0.ne', B.g.pos.ne'])
  have t' : Wp (4 * κ + 2 ^ 19) 5 40 (pMul b v.A (pDiv b (pMul b v.a v.b) v.P)) (s.A * s.g) := by
    have e := abs_of_pos B.t.pos
    exact (t.size (.inr (by rw [e]; exact B.t.1)) (by rw [e]; exact B.t.2)).mono (by norm_num; linarith only []) (by norm_num) le_rfl
  have c1 : κ ≤ 3 * κ + 2 ^ 18 := by linarith only [k0, (by norm_num : (0 : ℝ) ≤ 2 ^ 18)]
  have c2 : κ ≤ 4 * κ + 2 ^ 19 := by linarith only [k0, (by norm_num : (0 : ℝ) ≤ 2 ^ 19)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact wq_of (wp_mean (h.a.mono le_rfl (by norm_num : (5 / 4 : ℝ) ≤ 7 / 2) le_rfl) h.b a0 b0 (hk.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)) (by norm_num; linarith only [k0]) (by norm_num) B'.a
  · exact wq_of (m.sqrt b (mul_pos a0 b0) (by norm_num; linarith only [hk]) (by norm_num) (by norm_num)) (by norm_num; linarith only [k0]) (by norm_num) B'.b
  · exact wq_of (wp_mean (h.P.mono c1 (by norm_num : (5 / 4 : ℝ) ≤ 14) le_rfl) g' P0 B.g.pos (by norm_num; linarith only [hk]) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num; linarith only [k0]) (by norm_num) B'.P
  · exact wq_of (wp_mean (h.A.mono c1 (by norm_num : (4 : ℝ) ≤ 20) le_rfl) w' A0 B.w.pos (by norm_num; linarith only [hk]) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num; linarith only [k0]) (by norm_num) B'.A
  · exact wq_of (wp_mean t' (h.W.mono c2 le_rfl le_rfl) B.t.pos W0 (by norm_num; linarith only [hk]) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num; linarith only []) (by norm_num) B'.W

end Mathri.Special.CompEllint3.F64
