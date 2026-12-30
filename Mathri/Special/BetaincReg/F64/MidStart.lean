/-
**The start of the recurrence from the table** (one parameter at least 8, the other `b ≤ 1`): the pairs `F·A` and `l`, whose quotient is
`Phi = I_x(A, b)·A·y·Beta(A, b)/(x^A·y^b)` (`bPhi`) within `5.63 u`, and `4.48 u` for `R = 2ly/(1+x) ≥ 7/8`: `mdSt_near`. For `R < 7/8`,
within `3.78 u` if `b ≥ 3/4` and `3.38 u` if `b ≥ 19/20`: `mdSt_near_hi`.
-/
module

public import Mathri.Special.BetaincReg.F64.MidNu
public import Mathri.Special.BetaincReg.F64.MidOK
import Mathri.Special.BetaincReg.F64.MidTab
import Mathri.Special.BetaincReg.F64.MidHi
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {l x y a p : Pair} {L X Y A N : ℝ} {k : ℝ}

private theorem T3 {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a - c| ≤ A + C := (abs_sub _ _).trans (add_le_add h1 h2)

/-- What the table gives: a pair within `η·2^-53` of one of the tables of `mid_near` that hold at `T`. -/
def TabOK (b : Bool) (B n : Binary64) (t : Pair) (N T η : ℝ) : Prop :=
  ∃ P t0 t1, MNear P t0 t1 ∧ t0 ≤ T ∧ T ≤ t1 ∧ 45 / 100 ≤ mR P N (val B) T ∧ mR P N (val B) T ≤ 9 ∧
    Da (η / 2 ^ 53 * mR P N (val B) T) (mdPr b B n t) (mR P N (val B) T)

/-- **The pair `F·A`**: `N` is `1/L²`, or both are at most `2^-61`. -/
theorem mdSt_spec (b : Bool) {η : ℝ} {B : Binary64} {kl ky kx ka : ℝ} (hl : Dw kl l L) (nl : Nm l) (hy : Dw ky y Y)
    (hx : Dw kx x X) (ha : Dw ka a A) (l1 : kl ≤ 2 ^ 8) (y1 : ky ≤ 2 ^ 8) (x1 : kx ≤ 2 ^ 8) (a1 : ka ≤ 2 ^ 8)
    (rY : Rg Y) (L0 : 15 / 2 ≤ L) (L1 : L ≤ 2 ^ 835) (A0 : 8 ≤ A) (A1 : A ≤ 2 ^ 835) (X0 : 0 ≤ X) (X1 : X ≤ 1) (N0 : 0 ≤ N)
    (hN : |1 / L ^ 2 - N| ≤ 1 / 2 ^ 62) {T : ℝ} (hT : T = (1 + X) / (1 + X + 2 * (L * Y))) (T0 : 1 / 8 ≤ T) (T1 : T ≤ 6668 / 10000) (hη : η ≤ 6)
    (tab : ∀ {n : Binary64} {t : Pair}, Fin64 n → |val n - N| ≤ 9 / 8 / 2 ^ 51 * N + 1 / 2 ^ 60 → Da (1 / 2 ^ 88) t T → TabOK b B n t N T η) :
    ∃ P t0 t1, MNear P t0 t1 ∧ t0 ≤ T ∧ T ≤ t1 ∧ 45 / 100 ≤ mR P N (val B) T ∧ mR P N (val B) T ≤ 9 ∧ (mdSt b B l a y x).2 = l ∧
      Da ((η + 1 / 100) / 2 ^ 53 * (mR P N (val B) T * A)) (mdSt b B l a y x).1 (mR P N (val B) T * A) ∧
      Nm (mdSt b B l a y x).1 := by
  have rg : ∀ {r : ℝ}, 1 / 5 ≤ r → r ≤ 2 ^ 840 → Rg r := fun {r} h1 h2 => by
    constructor
    · rw [abs_of_pos (by linarith only [h1])]; exact le_trans (by norm_num) h1
    · rw [abs_of_pos (by linarith only [h1])]; exact h2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : (2 : ℝ) ^ 835 * 32 = 2 ^ 840 := by norm_num
  have p0 : (0 : ℝ) < 2 ^ 835 := by positivity
  -- the product from `T`
  have LY : 0 < 1 + X + 2 * (L * Y) := by
    by_contra h
    have := div_nonpos_of_nonneg_of_nonpos (by linarith only [X0] : 0 ≤ 1 + X) (not_lt.1 h)
    linarith only [this, hT, T0]
  have hT' := hT
  rw [eq_div_iff LY.ne'] at hT'
  have R1 : L * Y ≤ 16 := by
    have := mul_le_mul_of_nonneg_right T0 LY.le
    linarith only [this, hT', X1]
  have R0 : 1 / 5 ≤ L * Y := by
    have := mul_le_mul_of_nonneg_right T1 LY.le
    linarith only [this, hT', X0]
  have t := mdTp_ok b hl hy hx l1 y1 x1 (rg (by linarith only [L0]) (by linarith only [L1, big, p0])) rY X0 X1 R0 R1
  rw [← hT] at t
  obtain ⟨fn, en⟩ := mdN_ok hl nl (l1.trans (by norm_num)) L0 L1
  have en' : |val (mdN l) - N| ≤ 9 / 8 / 2 ^ 51 * N + 1 / 2 ^ 60 := by
    have k := (abs_add_le _ _).trans (add_le_add en hN)
    rw [sub_add_sub_cancel] at k
    have k2 := (abs_le.1 hN).2
    refine k.trans ?_
    have t : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 62 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 900 = t1 at *
    norm_num at k2 t ⊢; linarith only [k2, t, N0]
  obtain ⟨P, t0, t1, h1, h2, h3, f0, f1, d⟩ := tab fn en' t
  refine ⟨P, t0, t1, h1, h2, h3, f0, f1, rfl, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F, F = mR P N (val B) T := ⟨_, rfl⟩
  rw [← hF] at f0 f1 d ⊢
  obtain ⟨V, hV⟩ : ∃ V, V = val (mdPr b B (mdN l) (mdTp b l y x)).1 + val (mdPr b B (mdN l) (mdTp b l y x)).2 := ⟨_, rfl⟩
  have s := d.self
  have e := d.err
  rw [← hV] at s e
  have b0 : η / 2 ^ 53 * F ≤ 6 / 2 ^ 53 * F := by gcongr
  obtain ⟨v1, v2⟩ := abs_le.1 (e.trans b0)
  have V0 : 44 / 100 ≤ V := by norm_num at v1; linarith only [v1, f0]
  have V1 : V ≤ F * (1 + 1 / 2 ^ 40) := by norm_num at v2 ⊢; linarith only [v2, f0]
  have V2 : V ≤ 10 := by norm_num at V1; linarith only [V1, f1]
  have A2 : 0 < A := by linarith only [A0]
  have VA := mul_le_mul_of_nonneg_right V0 A2.le
  have VA2 := mul_le_mul V2 A1 A2.le (by norm_num)
  obtain ⟨m, nm⟩ := Dw.mul b s ha (by norm_num) (a1.trans (by norm_num)) (rg (by linarith only [V0]) (V2.trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num)
      (by norm_num : 4 ≤ 840)))))
    (rg (by linarith only [A0]) (by linarith only [A1, big, p0])) (rg (by linarith only [VA, A0]) (by linarith only [VA2, big, p0]))
  refine ⟨(m.to (Y := F * A) (F := η / 2 ^ 53 * F * A) ?_).mono ?_, nm⟩
  · rw [← sub_mul, abs_mul, abs_of_pos A2]; exact mul_le_mul_of_nonneg_right e A2.le
  · rw [abs_of_pos (mul_pos (by linarith only [V0]) A2)]
    have c := mul_le_mul_of_nonneg_right V1 A2.le
    have FA : 0 < F * A := mul_pos (by linarith only [f0]) A2
    have k : (0 + ka + 2) / 2 ^ 100 * (V * A) ≤ (2 ^ 9 : ℝ) / 2 ^ 100 * (V * A) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_pos (by linarith only [V0]) A2).le
      gcongr; norm_num at a1 ⊢; linarith only [a1]
    rw [show (η + 1 / 100) / 2 ^ 53 * (F * A) = η / 2 ^ 53 * F * A + 1 / 100 / 2 ^ 53 * (F * A) by ring]
    norm_num at c k ⊢; linarith only [c, k, FA]

open FloatLib.Numerics in
/-- `I_x(A, b)·A·(1-x)·Beta(A, b)/(x^A·(1-x)^b)`. -/
noncomputable def bPhi (A B x : ℝ) : ℝ := betainc A B x * A * (1 - x) / dn A B x

open FloatLib.Numerics in
/-- **The start of the recurrence**, for any error `η` of the table. -/
theorem mdSt_nearG (b : Bool) {η : ℝ} {B : Binary64} {kl ky kx ka : ℝ} (B0 : 0 < val B) (B1 : val B ≤ 1) (hl : Dw kl l (lm A (val B))) (nl : Nm l)
    (hy : Dw ky y (1 - X)) (hx : Dw kx x X) (ha : Dw ka a A) (l1 : kl ≤ 2 ^ 8) (y1 : ky ≤ 2 ^ 8) (x1 : kx ≤ 2 ^ 8) (a1 : ka ≤ 2 ^ 8)
    (rY : Rg (1 - X)) (A0 : 8 ≤ A) (A1 : A ≤ 2 ^ 835) (X0 : 0 < X) (X1 : X < 1) (T0 : 1 / 8 ≤ mt (lm A (val B)) X)
    (T1 : mt (lm A (val B)) X ≤ 6668 / 10000) (hη0 : 0 ≤ η) (hη : η ≤ 6)
    (tab : ∀ {n : Binary64} {t : Pair}, Fin64 n → |val n - 1 / lm A (val B) ^ 2| ≤ 9 / 8 / 2 ^ 51 * (1 / lm A (val B) ^ 2) + 1 / 2 ^ 60 →
      Da (1 / 2 ^ 88) t (mt (lm A (val B)) X) → TabOK b B n t (1 / lm A (val B) ^ 2) (mt (lm A (val B)) X) η) :
    (mdSt b B l a y x).2 = l ∧ 0 < bPhi A (val B) X ∧ Nm (mdSt b B l a y x).1 ∧
      Da ((η + 87 / 100) / 2 ^ 53 * (bPhi A (val B) X * lm A (val B))) (mdSt b B l a y x).1
        (bPhi A (val B) X * lm A (val B)) := by
  have L0 : 15 / 2 ≤ lm A (val B) := by unfold lm; linarith only [A0, B0]
  have L1 : lm A (val B) ≤ 2 ^ 835 := by unfold lm; linarith only [A1, B1]
  have L2 : 0 < lm A (val B) := by linarith only [L0]
  have N1 : 1 / lm A (val B) ^ 2 ≤ 4 / 225 := by
    rw [show (4 : ℝ) / 225 = 1 / (15 / 2) ^ 2 by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) L0 2)
  obtain ⟨P, t0, t1, h1, h2, h3, f0, -, e2, d, nm⟩ := mdSt_spec b hl nl hy hx ha l1 y1 x1 a1 rY L0 L1 A0 A1 X0.le X1.le (by positivity)
    (by rw [sub_self, abs_zero]; positivity) (T := mt (lm A (val B)) X) (by unfold mt; ring_nf) T0 T1 hη tab
  have near := h1 A (val B) X A0 B0 B1 X0 X1 h2 h3
  have A2 : 0 < A := by linarith only [A0]
  have D0 := dn_pos A2 B0 X0 X1
  have x0 : 0 < 1 - X := by linarith only [X1]
  unfold mV at near
  obtain ⟨F, hF⟩ : ∃ F, F = mR P (1 / lm A (val B) ^ 2) (val B) (mt (lm A (val B)) X) := ⟨_, rfl⟩
  rw [← hF] at near f0 d
  obtain ⟨G, hG⟩ : ∃ G, G = betainc A (val B) X * (1 - X) * lm A (val B) / dn A (val B) X := ⟨_, rfl⟩
  have eG : bPhi A (val B) X * lm A (val B) = G * A := by rw [hG, bPhi]; ring
  have eI : betainc A (val B) X = dn A (val B) X * (G / (lm A (val B) * (1 - X))) := by rw [hG]; field_simp
  have c0 : 0 < dn A (val B) X / (lm A (val B) * (1 - X)) := by positivity
  have k : |G - F| ≤ 85 / 100 / 2 ^ 53 * G := by
    rw [eI] at near
    rw [show dn A (val B) X * (G / (lm A (val B) * (1 - X))) - dn A (val B) X * (F / (lm A (val B) * (1 - X))) =
        dn A (val B) X / (lm A (val B) * (1 - X)) * (G - F) by ring, abs_mul, abs_of_pos c0] at near
    refine le_of_mul_le_mul_left (near.trans (le_of_eq ?_)) c0
    ring
  obtain ⟨k1, k2⟩ := abs_le.1 k
  have G0 : 0 < G := by norm_num at k1; linarith only [k1, f0]
  have GA : 0 < G * A := mul_pos G0 A2
  refine ⟨e2, ?_, nm, ?_⟩
  · have : 0 < bPhi A (val B) X * lm A (val B) := by rw [eG]; exact GA
    exact (pos_iff_pos_of_mul_pos this).2 L2
  rw [eG]
  have kA : |F * A - G * A| ≤ 85 / 100 / 2 ^ 53 * (G * A) := by
    rw [← sub_mul, abs_mul, abs_of_pos A2, abs_sub_comm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right k A2.le
  refine (d.to kA).mono ?_
  have FA : F * A ≤ (1 + 1 / 2 ^ 53) * (G * A) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num at k1 ⊢; linarith only [k1, G0]) A2.le
  have FA' := mul_le_mul_of_nonneg_left FA (show 0 ≤ (η + 1 / 100) / 2 ^ 53 by positivity)
  have FA2 := mul_le_mul_of_nonneg_right hη GA.le
  norm_num at FA' ⊢; linarith only [FA', FA2, GA]

/-- **The start of the recurrence.** -/
theorem mdSt_near (b : Bool) {B : Binary64} {kl ky kx ka : ℝ} (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) (hl : Dw kl l (lm A (val B))) (nl : Nm l)
    (hy : Dw ky y (1 - X)) (hx : Dw kx x X) (ha : Dw ka a A) (l1 : kl ≤ 2 ^ 8) (y1 : ky ≤ 2 ^ 8) (x1 : kx ≤ 2 ^ 8) (a1 : ka ≤ 2 ^ 8)
    (rY : Rg (1 - X)) (A0 : 8 ≤ A) (A1 : A ≤ 2 ^ 835) (X0 : 0 < X) (X1 : X < 1) (T0 : 1 / 8 ≤ mt (lm A (val B)) X)
    (T1 : mt (lm A (val B)) X ≤ 6668 / 10000) :
    (mdSt b B l a y x).2 = l ∧ 0 < bPhi A (val B) X ∧ Nm (mdSt b B l a y x).1 ∧
      Da ((if mt (lm A (val B)) X ≤ 8 / 15 then 448 / 100 else 563 / 100) / 2 ^ 53 * (bPhi A (val B) X * lm A (val B)))
          (mdSt b B l a y x).1 (bPhi A (val B) X * lm A (val B)) := by
  have L0 : 15 / 2 ≤ lm A (val B) := by unfold lm; linarith only [A0, B0]
  have N0 : 0 ≤ 1 / lm A (val B) ^ 2 := by positivity
  have N1 : 1 / lm A (val B) ^ 2 ≤ 4 / 225 := by
    rw [show (4 : ℝ) / 225 = 1 / (15 / 2) ^ 2 by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) L0 2)
  have := mdSt_nearG b (η := if mt (lm A (val B)) X ≤ 8 / 15 then 361 / 100 else 476 / 100) B0 B1 hl nl hy hx ha l1 y1 x1 a1 rY A0 A1 X0 X1 T0 T1
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    fun fn hn ht => mdPr_near b fB B0 B1 fn N0 N1 hn ht T0 T1
  rwa [show (if mt (lm A (val B)) X ≤ 8 / 15 then 361 / 100 else 476 / 100 : ℝ) + 87 / 100 =
    if mt (lm A (val B)) X ≤ 8 / 15 then 448 / 100 else 563 / 100 by split_ifs <;> norm_num] at this

/-- **The start of the recurrence** for `R < 7/8` and large `b`, where `I_x(A, b)` can be more than 1/2. -/
theorem mdSt_near_hi (b : Bool) {B : Binary64} {kl ky kx ka : ℝ} (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) (hl : Dw kl l (lm A (val B))) (nl : Nm l)
    (hy : Dw ky y (1 - X)) (hx : Dw kx x X) (ha : Dw ka a A) (l1 : kl ≤ 2 ^ 8) (y1 : ky ≤ 2 ^ 8) (x1 : kx ≤ 2 ^ 8) (a1 : ka ≤ 2 ^ 8)
    (rY : Rg (1 - X)) (A0 : 8 ≤ A) (A1 : A ≤ 2 ^ 835) (X0 : 0 < X) (X1 : X < 1) (T0 : 1 / 8 ≤ mt (lm A (val B)) X)
    (T1 : mt (lm A (val B)) X ≤ 6668 / 10000)
    (B2 : 3 / 4 ≤ val B) (T2 : 8 / 15 < mt (lm A (val B)) X) :
    (mdSt b B l a y x).2 = l ∧ 0 < bPhi A (val B) X ∧ Nm (mdSt b B l a y x).1 ∧
      Da ((if 19 / 20 ≤ val B then 338 / 100 else 378 / 100) / 2 ^ 53 * (bPhi A (val B) X * lm A (val B))) (mdSt b B l a y x).1 (bPhi A (val B) X * lm A (val B)) := by
  have L0 : 15 / 2 ≤ lm A (val B) := by unfold lm; linarith only [A0, B0]
  have N0 : 0 ≤ 1 / lm A (val B) ^ 2 := by positivity
  have N1 : 1 / lm A (val B) ^ 2 ≤ 4 / 225 := by
    rw [show (4 : ℝ) / 225 = 1 / (15 / 2) ^ 2 by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) L0 2)
  have := mdSt_nearG b (η := hiE (val B)) B0 B1 hl nl hy hx ha l1 y1 x1 a1 rY A0 A1 X0 X1 T0 T1 (by unfold hiE; split_ifs <;> norm_num)
      (by unfold hiE; split_ifs <;> norm_num)
    fun fn hn ht => mdPr_hi b fB B2 B1 fn N0 N1 hn ht T2 T1
  rwa [show hiE (val B) + 87 / 100 = if 19 / 20 ≤ val B then 338 / 100 else 378 / 100 by unfold hiE; split_ifs <;> norm_num] at this

end Mathri.Special.BetaincReg.F64
