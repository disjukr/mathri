/-
One step of fraction 1 in doubles (`fr1S`) and the errors of its coefficients (`f1co`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac1O
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Two steps of the recurrence, `k` a small integer, `a` near `1 - B`, `al` near `1/A`, `V` near `x/((1-x)A)`. -/
def fr1S (k a al V : Binary64) (s : Pair) : Pair :=
  let w := k * (dK 1 + (k - a) * al) * V
  let v := (a + k - dK 1) * (dK 1 + (k - dK 1) * al) * V
  let t := (dK 1 + (dK 2 * k - dK 1) * al) * s.1 + w * s.2
  ((dK 1 + (dK 2 * k - dK 2) * al) * t + v * s.1, t)

variable {A B V : ℝ} {k a al W : Binary64} {n : ℕ}

/-- The coefficient `v`. -/
private theorem f1co_v (h : F1In A B V a al W) (n2 : (2 : ℝ) ≤ n) (n21 : (n : ℝ) ≤ 21) (fk : Fin64 k) (vk : val k = n) (m1 : Fin64 (dK 1 + (k - dK 1) * al))
    (m2 : Re (403 / 100) 0 (val (dK 1 + (k - dK 1) * al)) (1 + (n - 1) / A)) (m3 : 1 ≤ 1 + (n - 1) / A) (m4 : 1 + (n - 1) / A ≤ 8) :
    Fin64 ((a + k - dK 1) * (dK 1 + (k - dK 1) * al) * W) ∧ Re (143 / 10) (1 / 2 ^ 880) (val ((a + k - dK 1) * (dK 1 + (k - dK 1) * al) * W)) (f1v A B V n) := by
  obtain ⟨fo, vo⟩ := dK_ok (k := 1) (by norm_num)
  obtain ⟨a1, a2⟩ := abs_le.1 h.ea
  have B0 := h.B0
  have B1 := h.B1
  have g : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 := by norm_num
  obtain ⟨f1, v1, -⟩ := op_add h.fa fk (by rw [vk, abs_le]; constructor <;> norm_num at a1 a2 ⊢ <;> linarith)
  have e1 := u_eta (val a + val k)
  rw [← v1, vk, abs_of_pos (show 0 < val a + n by norm_num at a1; linarith)] at e1
  obtain ⟨b1, b2⟩ := abs_le.1 e1
  obtain ⟨f2, v2, -⟩ := op_sub f1 fo (by rw [vo, abs_le]; push_cast; constructor <;> norm_num at a1 a2 b1 b2 ⊢ <;> linarith)
  have e2 := u_eta (val (a + k) - val (dK 1))
  rw [← v2, vo, Nat.cast_one, abs_of_pos (show 0 < val (a + k) - 1 by norm_num at a1 b1 g; linarith)] at e2
  have r : Re (51 / 10) 0 (val (a + k - dK 1)) (n - B) := by
    obtain ⟨k1, k2⟩ := abs_le.1 e2
    unfold Re
    rw [abs_of_pos (show 0 < (n : ℝ) - B by linarith), abs_le]
    constructor <;> norm_num at a1 a2 b1 b2 k1 k2 g ⊢ <;> linarith
  obtain ⟨f3, r3⟩ := f1mul f2 m1 r m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by positivity)
    (f1sz (by linarith) m4 (by norm_num)).1 (f1sz (mul_nonneg (by linarith) (by linarith)) (mul_le_mul (show n - B ≤ 21 by linarith) m4 (by linarith) (by norm_num))
        (by norm_num)).2
  have p1 : 1 ≤ (n - B) * (1 + (n - 1) / A) := one_le_mul_of_one_le_of_one_le (by linarith) m3
  have p2 : (n - B) * (1 + (n - 1) / A) ≤ 21 * 8 := mul_le_mul (by linarith) m4 (by linarith) (by norm_num)
  have r4 := (f1abs r3 p1 (by rw [mul_zero, zero_mul, zero_add]; exact g)).mono (show _ ≤ (1015 : ℝ) / 100 by norm_num) le_rfl
  obtain ⟨f5, r5⟩ := f1mulE f3 h.fW r4 h.eW (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (f1sz (by linarith) p2 (by norm_num)).1 (f1sz (mul_nonneg (by linarith) h.V0) (mul_le_mul p2 h.V1 h.V0 (by norm_num)) (by norm_num)).2
  refine ⟨f5, r5.mono (by norm_num) ?_⟩
  rw [abs_of_pos (by linarith)]
  have := mul_le_mul_of_nonneg_left p2 (show (0 : ℝ) ≤ 4 * (1 / 2 ^ 900) by positivity)
  refine (add_le_add_left this _).trans (by norm_num)

/-- The coefficient `w`. -/
private theorem f1co_w (h : F1In A B V a al W) (n2 : (2 : ℝ) ≤ n) (n21 : (n : ℝ) ≤ 21) (fk : Fin64 k) (vk : val k = n) :
    Fin64 (k * (dK 1 + (k - a) * al) * W) ∧ Re (143 / 10) (1 / 2 ^ 880) (val (k * (dK 1 + (k - a) * al) * W)) (f1w A B V n) := by
  obtain ⟨a1, a2⟩ := abs_le.1 h.ea
  have B0 := h.B0
  have B1 := h.B1
  have g : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 := by norm_num
  obtain ⟨f1, v1, -⟩ := op_sub fk h.fa (by rw [vk, abs_le]; constructor <;> norm_num at a1 a2 ⊢ <;> linarith)
  have e1 := u_eta (val k - val a)
  rw [← v1, vk, abs_of_pos (show 0 < n - val a by norm_num at a2; linarith)] at e1
  have r : Re (21 / 10) 0 (val (k - a)) (n - 1 + B) := by
    obtain ⟨k1, k2⟩ := abs_le.1 e1
    unfold Re
    rw [abs_of_pos (show 0 < (n : ℝ) - 1 + B by linarith), abs_le]
    constructor <;> norm_num at a1 a2 k1 k2 g ⊢ <;> linarith
  obtain ⟨g1, g2, g3, g4⟩ := f1lin h f1 r (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hk : Re 0 0 (val k) n := by rw [vk]; exact Re.ex _
  obtain ⟨f3, r3⟩ := f1mul fk g1 hk g2 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by positivity)
    (f1sz (by linarith) g4 (by norm_num)).1 (f1sz (mul_nonneg (by linarith) (by linarith)) (mul_le_mul n21 g4 (by linarith) (by norm_num)) (by norm_num)).2
  have p1 : 1 ≤ n * (1 + (n - 1 + B) / A) := one_le_mul_of_one_le_of_one_le (by linarith) g3
  have p2 : n * (1 + (n - 1 + B) / A) ≤ 21 * 8 := mul_le_mul n21 g4 (by linarith) (by norm_num)
  have r4 := (f1abs r3 p1 (by rw [mul_zero, zero_mul, zero_add]; exact g)).mono (show _ ≤ (72 : ℝ) / 10 by norm_num) le_rfl
  obtain ⟨f5, r5⟩ := f1mulE f3 h.fW r4 h.eW (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (f1sz (by linarith) p2 (by norm_num)).1 (f1sz (mul_nonneg (by linarith) h.V0) (mul_le_mul p2 h.V1 h.V0 (by norm_num)) (by norm_num)).2
  refine ⟨f5, r5.mono (by norm_num) ?_⟩
  rw [abs_of_pos (by linarith)]
  have := mul_le_mul_of_nonneg_left p2 (show (0 : ℝ) ≤ 4 * (1 / 2 ^ 900) by positivity)
  refine (add_le_add_left this _).trans (by norm_num)

/-- **The coefficients** of a step in doubles. -/
theorem f1co (h : F1In A B V a al W) (hn : 2 ≤ n) (hn' : n ≤ 21) (fk : Fin64 k) (vk : val k = n) :
    (Fin64 (dK 1 + (dK 2 * k - dK 2) * al) ∧ Re (403 / 100) 0 (val (dK 1 + (dK 2 * k - dK 2) * al)) (f1c A n) ∧ f1c A n ≤ 8) ∧
    (Fin64 (dK 1 + (dK 2 * k - dK 1) * al) ∧ Re (403 / 100) 0 (val (dK 1 + (dK 2 * k - dK 1) * al)) (f1d A n) ∧ f1d A n ≤ 8) ∧
    (Fin64 ((a + k - dK 1) * (dK 1 + (k - dK 1) * al) * W) ∧ Re (143 / 10) (1 / 2 ^ 880) (val ((a + k - dK 1) * (dK 1 + (k - dK 1) * al) * W)) (f1v A B V n)) ∧
    (Fin64 (k * (dK 1 + (k - a) * al) * W) ∧ Re (143 / 10) (1 / 2 ^ 880) (val (k * (dK 1 + (k - a) * al) * W)) (f1w A B V n)) := by
  obtain ⟨fo, vo⟩ := dK_ok (k := 1) (by norm_num)
  obtain ⟨ft, vt⟩ := dK_ok (k := 2) (by norm_num)
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n21 : (n : ℝ) ≤ 21 := by exact_mod_cast hn'
  have z1 : |((1 : ℕ) : ℤ)| ≤ 100 := by norm_num
  have z2 : |((2 : ℕ) : ℤ)| ≤ 100 := by norm_num
  have zn : |((n : ℕ) : ℤ)| ≤ 100 := by rw [abs_of_nonneg (by positivity)]; omega
  have zn2 : |((2 : ℕ) : ℤ) * (n : ℤ)| ≤ 100 := by rw [abs_of_nonneg (by positivity)]; push_cast; omega
  obtain ⟨-, f2k, v2k⟩ := int_op (m := (2 : ℕ)) (j := (n : ℕ)) ft fk (by rw [vt]; norm_cast) (by rw [vk]; norm_cast) z2 zn
  obtain ⟨⟨fc0, vc0⟩, -⟩ := int_op f2k ft v2k (j := (2 : ℕ)) (by rw [vt]; norm_cast) zn2 z2
  obtain ⟨⟨fd0, vd0⟩, -⟩ := int_op f2k fo v2k (j := (1 : ℕ)) (by rw [vo]; norm_cast) zn2 z1
  obtain ⟨⟨fk1, vk1⟩, -⟩ := int_op (m := (n : ℕ)) (j := (1 : ℕ)) fk fo (by rw [vk]; norm_cast) (by rw [vo]; norm_cast) zn z1
  push_cast at vc0 vd0 vk1
  have lin0 : ∀ {x : Binary64} {X : ℝ}, Fin64 x → val x = X → 0 ≤ X → X ≤ 50 → Fin64 (dK 1 + x * al) ∧ Re (403 / 100) 0 (val (dK 1 + x * al)) (1 + X / A) ∧
      1 ≤ 1 + X / A ∧ 1 + X / A ≤ 8 := fun {x X} f v X0 X1 => by
    obtain ⟨g1, g2, g3⟩ := f1lin h f (k := 0) (X := X) (by rw [v]; exact Re.ex X) le_rfl (by norm_num) X0 X1
    exact ⟨g1, g2.mono (by norm_num) le_rfl, g3⟩
  obtain ⟨c1, c2, -, c4⟩ := lin0 fc0 vc0 (by linarith) (by linarith)
  obtain ⟨d1, d2, -, d4⟩ := lin0 fd0 vd0 (by linarith) (by linarith)
  obtain ⟨m1, m2, m3, m4⟩ := lin0 fk1 vk1 (by linarith) (by linarith)
  refine ⟨⟨c1, c2, c4⟩, ⟨d1, d2, d4⟩, f1co_v h n2 n21 fk vk m1 m2 m3 m4, f1co_w h n2 n21 fk vk⟩

end Mathri.Special.BetaincReg.F64
