/-
The start of the recurrence in `B`: what it promises (`StOn`), the table's (`mdSt_on`), and the choice between it and the fraction (`stK_ok`).
-/
module

public import Mathri.Special.BetaincReg.F64.KerT
public import Mathri.Special.BetaincReg.F64.KerI
public import Mathri.Special.BetaincReg.F64.MidStart
import Mathri.Special.BetaincReg.F64.PhiR
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A start from `β`, `l_β`, `A`, `y`, `y·A`, `x` and `R_β`. -/
abbrev StF := Binary64 → Pair → Pair → Pair → Pair → Pair → Binary64 → Pair × Pair

/-- The start `St` holds for `R` in `[lo, hi]`, within `eb β R` ulps. -/
def StOn (St : StF) (lo hi : ℝ) (eb : ℝ → ℝ → ℝ) : Prop :=
  ∀ {β R : Binary64} {l ap y yA x : Pair} {A X : ℝ}, Fin64 β → 0 < val β → val β ≤ 1 → 8 ≤ A → A ≤ 2 ^ 834 → Dw 0 ap A → Nm ap → Dw 8 l (lm A (val β)) → Nm l →
    Dw 8 y (1 - X) → Nm y → Dw 8 x X → Nm x → Dw (2 ^ 8) yA ((1 - X) * A) → Nm yA → 0 < X → X < 1 → 1 / 2 ^ 885 ≤ 1 - X → Fin64 R →
    |val R - rR0 A (val β) X| ≤ 1 / 2 ^ 30 * rR0 A (val β) X → lo ≤ rR0 A (val β) X → rR0 A (val β) X ≤ hi →
    ∃ e M w : ℝ, DnSt A (val β) X (e / 2 ^ 53) M (St β l ap y yA x R) ∧ 0 ≤ e ∧ e ≤ eb (val β) (rR0 A (val β) X) ∧ 16 ≤ w ∧ (1 - X) * A + 8 ≤ w ∧ w ≤ 2 ^ 11 ∧
      M * w ^ 7 ≤ 2 ^ 864

/-- The error of the start, in `2^-53`. -/
noncomputable def eSt (β r : ℝ) : ℝ := if 7 / 8 ≤ r then 448 / 100 else if 19 / 20 ≤ β then 338 / 100 else if 3 / 4 ≤ β then 378 / 100 else 563 / 100

theorem mt_rR {A B X : ℝ} (hl : 0 < lm A B) (X0 : 0 < X) (X1 : X < 1) : mt (lm A B) X = 1 / (1 + rR0 A B X) := by
  have a : 0 < 1 + X := by linarith only [X0]
  have b : 0 < 2 * lm A B * (1 - X) := mul_pos (by linarith only [hl]) (by linarith only [X1])
  rw [mt, rR0]
  field_simp

theorem mdSt_on (b : Bool) : StOn (fun β l ap y _ x _ => mdSt b β l ap y x) (4998 / 10000) (696 / 100) eSt := by
  intro β R l ap y yA x A X fβ β0 β1 A8 A1 ha na hl nl hy ny hx nx hw _ X0 X1 Y0 fR hR r0 r1
  have y0 : 0 < 1 - X := by linarith only [X1]
  have big : (2 : ℝ) ^ 834 * 2 = 2 ^ 835 := by norm_num
  have big2 : (1 : ℝ) ≤ 2 ^ 834 := one_le_pow₀ (by norm_num)
  have eL : lm A (val β) = A + (val β - 1) / 2 := rfl
  have L7 : 15 / 2 ≤ lm A (val β) := by linarith only [eL, A8, β0]
  have LA : lm A (val β) ≤ A := by linarith only [eL, β1]
  have AL : A ≤ 16 / 15 * lm A (val β) := by linarith only [eL, A8, β0]
  have t := mt_rR (by linarith only [L7]) X0 X1 (A := A) (B := val β)
  obtain ⟨r, hr⟩ : ∃ r, r = rR0 A (val β) X := ⟨_, rfl⟩
  have x1 : 0 < 1 + X := by linarith only [X0]
  have ly : lm A (val β) * (1 - X) = r * (1 + X) / 2 := by rw [hr, rR0]; field_simp
  rw [← hr] at r0 r1 t ⊢
  have r' : 0 < 1 + r := by linarith only [r0]
  have T0 : 1 / 8 ≤ mt (lm A (val β)) X := by rw [t, div_le_div_iff₀ (by norm_num) r']; linarith only [r1]
  have T1 : mt (lm A (val β)) X ≤ 6668 / 10000 := by rw [t, div_le_div_iff₀ r' (by norm_num)]; linarith only [r0]
  have rY : Rg (1 - X) := ⟨by
    rw [abs_of_pos y0]; exact le_trans (by norm_num) Y0, by rw [abs_of_pos y0]; exact le_trans (by linarith only [X0]) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 890)⟩
  have A' : A ≤ 2 ^ 835 := by linarith only [A1, big, big2]
  have h1 := mdSt_near b fβ β0 β1 hl nl hy hx ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) rY A8 A' X0 X1 T0 T1
  have h2 := fun c1 c2 => (mdSt_near_hi b fβ β0 β1 hl nl hy hx ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) rY A8 A' X0 X1 T0 T1 c1 c2).2.2.2
  obtain ⟨p0, p1⟩ := bPhi_one (B := val β) (by linarith only [A8] : 0 < A) β0 β1 X0 X1
  have rX := mul_pos (by linarith only [r0] : 0 < r) X0
  have rX1 := mul_le_mul_of_nonneg_left X1.le (by linarith only [r0] : 0 ≤ r)
  have W0 : 2499 / 10000 ≤ (1 - X) * A := by linarith only [mul_le_mul_of_nonneg_right LA y0.le, ly, rX, r0]
  have W1 : (1 - X) * A ≤ 8 := by linarith only [mul_le_mul_of_nonneg_right AL y0.le, ly, rX1, r1]
  have p2 : 1 / 8 ≤ bPhi A (val β) X := le_trans (by rw [div_le_div_iff₀ (by norm_num) (by linarith only [W0])]; linarith only [W0]) p0
  obtain ⟨e, he, e0, D⟩ : ∃ e : ℝ, e = eSt (val β) r ∧ 0 ≤ e ∧ Da (e / 2 ^ 53 * (bPhi A (val β) X * lm A (val β))) (mdSt b β l ap y x).1
    (bPhi A (val β) X * lm A (val β)) := by
    refine ⟨_, rfl, by unfold eSt; split_ifs <;> norm_num, ?_⟩
    have c : mt (lm A (val β)) X ≤ 8 / 15 ↔ 7 / 8 ≤ r := by
      rw [t, div_le_div_iff₀ r' (by norm_num)]; constructor <;> intro h <;> linarith only [h]
    have h := h1.2.2.2
    unfold eSt
    simp only [c] at h
    by_cases c1 : 7 / 8 ≤ r
    · rw [ite_eq_left c1] at h ⊢; exact h
    · rw [ite_eq_right c1] at h ⊢
      have c' : 8 / 15 < mt (lm A (val β)) X := not_le.1 fun k => c1 (c.1 k)
      by_cases c2 : 19 / 20 ≤ val β
      · have k := h2 (by linarith only [c2]) c'
        rw [ite_eq_left c2] at k ⊢; exact k
      · rw [ite_eq_right c2]
        by_cases c3 : 3 / 4 ≤ val β
        · have k := h2 c3 c'
          rw [ite_eq_right c2] at k
          rwa [ite_eq_left c3]
        · rwa [ite_eq_right c3]
  refine ⟨e, 2 ^ 835, 16, ⟨⟨lm A (val β), bPhi A (val β) X * lm A (val β), ?_, D, ?_, by linarith only [LA, A'], ?_, ?_, rfl⟩, by
    linarith only [p2], by linarith only [p1]⟩, e0, he.le,
    le_rfl, by linarith only [W1], by norm_num, by norm_num⟩
  · rw [h1.1]; exact hl.mono (by norm_num)
  · linarith only [L7]
  · have := mul_le_mul p2 L7 (by norm_num) (by linarith only [p2]); linarith only [this]
  · have := mul_le_mul p1 (LA.trans A') (by linarith only [L7]) (by norm_num); linarith only [this, big2, big]

/-- The table below `R = 6.95`, the fraction `Fr` from there on. -/
def stK (b : Bool) (Fr : StF) : StF := fun β l ap y yA x R => if R < d64 0x401bcccccccccccd then mdSt b β l ap y x else Fr β l ap y yA x R

theorem stK_ok (b : Bool) {Fr : StF} (h : StOn Fr (694 / 100) 1505 fun _ _ => 448 / 100) : StOn (stK b Fr) (4998 / 10000) 1505 eSt := by
  intro β R l ap y yA x A X fβ β0 β1 A8 A1 ha na hl nl hy ny hx nx hw nw X0 X1 Y0 fR hR r0 r1
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x401bcccccccccccd) (q := 7825004352556237 / 2 ^ 50) (by decide +kernel)
  push_cast at v1
  have lt := lt_iff fR f1
  have hR' := abs_le.1 hR
  unfold stK
  by_cases c : R < d64 0x401bcccccccccccd
  · have k := lt.1 c
    rw [ite_eq_left c]
    exact mdSt_on b fβ β0 β1 A8 A1 ha na hl nl hy ny hx nx hw nw X0 X1 Y0 fR hR r0 (by rw [v1] at k; linarith only [k, hR'.1, r1])
  · have k := not_lt.1 fun j => c (lt.2 j)
    rw [ite_eq_right c]
    have r2 : 694 / 100 ≤ rR0 A (val β) X := by rw [v1] at k; linarith only [k, hR'.2, r1]
    obtain ⟨e, M, w, D, e0, e1, h⟩ := h fβ β0 β1 A8 A1 ha na hl nl hy ny hx nx hw nw X0 X1 Y0 fR hR r2 r1
    refine ⟨e, M, w, D, e0, e1.trans ?_, h⟩
    unfold eSt; rw [ite_eq_left (by linarith only [r2] : 7 / 8 ≤ rR0 A (val β) X)]

end Mathri.Special.BetaincReg.F64
