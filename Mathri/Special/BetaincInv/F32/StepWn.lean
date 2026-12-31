/-
The interval of the inverse's step: it holds the step with a margin (`dd_ok`), and what the windows say of the numbers (`wn_ok`).
-/
module

public import Mathri.Special.BetaincInv.F32.StepSz
import Mathri.Special.F64.CallD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange St

/-- The error of the first order step, but for the part relative to it. -/
noncomputable def wE (g : ℝ) : ℝ := min (24 / 25 / 2 ^ 26) (1 / 2 ^ 25 / g)

theorem wE_le (g : ℝ) : wE g ≤ 24 / 25 / 2 ^ 26 := min_le_left _ _

/-- The interval holds the step with a margin. -/
theorem dd_ok {DL G : Binary64} {g : ℝ} (fL : Fin64 DL) (hL : |val DL| ≤ 1) (fG : Fin64 G) (hG : |val G - g| ≤ 1 / 2 ^ 23 * g) (g0 : 1 / 2 ^ 160 ≤ g)
    (g1 : g ≤ 2 ^ 130) : Fin64 (ddF DL G) ∧ val (ddF DL G) ≤ 2 ∧
      ∃ N, 1 / 2 ^ 148 ≤ N ∧ wE g ≤ 1 / 32 * N ∧ |val DL| + 1 / 2 ^ 10 * |val DL| + N ≤ val (ddF DL G) := by
  unfold ddF
  have gp : 0 < g := lt_of_lt_of_le (by positivity) g0
  obtain ⟨G1, G2⟩ := abs_le.1 hG
  have G0 : 0 < val G := by norm_num at G1; linarith only [G1, gp]
  have cD := of_decodes (w := kDD) (q := 513 / 512) (by decide +kernel)
  have cA := of_decodes (w := e16) (q := 1 / 2 ^ 16) (by decide +kernel)
  have cB := of_decodes (w := e20) (q := 1 / 2 ^ 20) (by decide +kernel)
  push_cast at cD cA cB
  have fa := abs_fin fL
  have va := val_abs fL
  have a0 := abs_nonneg (val DL)
  have B : ∀ {x : ℝ}, x ≤ 2 ^ 200 → x ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- the quotient
  set j := 1 / 2 ^ 16 / g with hj
  have j0 : 1 / 2 ^ 147 ≤ j := by
    rw [hj, le_div_iff₀ gp]; norm_num at g1 ⊢; linarith only [g1]
  have j1 : j ≤ 2 ^ 144 := by
    rw [hj, div_le_iff₀ gp]; norm_num at g0 ⊢; linarith only [g0]
  have jq : |1 / 2 ^ 16 / val G - j| ≤ 1 / 2 ^ 22 * j := by
    have e : 1 / 2 ^ 16 / val G - j = j * ((g - val G) / val G) := by rw [hj]; field_simp
    rw [e, abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) j0), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (le_trans (by positivity) j0)
    rw [abs_div, abs_of_pos G0, abs_sub_comm, div_le_iff₀ G0]
    norm_num at hG G1 ⊢; linarith only [hG, G1, gp]
  obtain ⟨q1, q2⟩ := abs_le.1 jq
  have j2 : 0 < j := lt_of_lt_of_le (by positivity) j0
  have fq : Fin64 (f64w e16 / G) := div_fin cA.1 fG G0.ne' (B (by
    rw [cA.2, abs_of_nonneg (by positivity : 0 ≤ 1 / 2 ^ 16 / val G)]
    norm_num at q2 j1 ⊢; linarith only [q2, j1]))
  have rq := rn64 (val (f64w e16) / val G)
  rw [← div_val fG fq] at rq
  change |val (f64w e16 / G) - val (f64w e16) / val G| ≤ _ at rq
  have eA : val (f64w e16) = 1 / 2 ^ 16 := cA.2
  have eB : val (f64w e20) = 1 / 2 ^ 20 := cB.2
  have eD : val (f64w kDD) = 513 / 512 := cD.2
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 148) := by
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [eA, abs_of_nonneg (by positivity : 0 ≤ 1 / 2 ^ 16 / val G)] at rq
  -- the smaller one
  obtain ⟨fN, N0, N1, N2⟩ : Fin64 (if f64w e16 / G < f64w e20 then f64w e16 / G else f64w e20) ∧
      1 / 2 ^ 148 * (17 / 16) ≤ val (if f64w e16 / G < f64w e20 then f64w e16 / G else f64w e20) ∧
      wE g ≤ 1 / 40 * val (if f64w e16 / G < f64w e20 then f64w e16 / G else f64w e20) ∧
      val (if f64w e16 / G < f64w e20 then f64w e16 / G else f64w e20) ≤ 1 / 2 ^ 20 := by
    obtain ⟨r1, r2⟩ := abs_le.1 rq
    have w2 : wE g ≤ 1 / 2 ^ 9 * j := (min_le_right _ _).trans (le_of_eq (by rw [hj]; ring))
    by_cases c : f64w e16 / G < f64w e20
    · rw [ite_eq_left c]
      have c' := (lt_iff fq cB.1).1 c
      change _ < val (f64w e20) at c'
      rw [eB] at c'
      generalize val (f64w e16 / G) = Z at *
      generalize 1 / 2 ^ 16 / val G = y at *
      generalize (1 : ℝ) / 2 ^ 1000 = z at *
      norm_num at r1 q1 j0 t0 c' w2 ⊢
      exact ⟨fq, by linarith only [r1, q1, j0, t0], by linarith only [r1, q1, j0, t0, w2], by linarith only [c']⟩
    · rw [ite_eq_right c, eB]
      have := wE_le g
      norm_num at this ⊢; exact ⟨cB.1, by linarith only [this]⟩
  generalize (if f64w e16 / G < f64w e20 then f64w e16 / G else f64w e20) = N at *
  -- the sum
  have fP : Fin64 (ab DL * f64w kDD) := mul_fin fa cD.1 (B (by
    rw [va, eD, abs_of_nonneg (by positivity : 0 ≤ |val DL| * (513 / 512))]; norm_num; linarith only [hL]))
  have rP := rn64 (val (ab DL) * val (f64w kDD))
  rw [← mul_val fP, va, eD, abs_of_nonneg (by positivity : 0 ≤ |val DL| * (513 / 512))] at rP
  obtain ⟨p1, p2⟩ := abs_le.1 rP
  have tt : (1 : ℝ) / 2 ^ 60 * (1 / 2 ^ 148) ≤ 1 / 2 ^ 60 := by norm_num
  have fS : Fin64 (ab DL * f64w kDD + N) := add_fin fP fN (B (by
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    generalize (1 : ℝ) / 2 ^ 60 * (1 / 2 ^ 148) = z' at *
    have N3 : 0 ≤ val N := le_trans (by positivity) N0
    norm_num at p1 p2 tt N2 ⊢
    rw [abs_le]; constructor <;> linarith only [p1, p2, tt, t0, N2, N3, hL, a0]))
  have rS := rn64 (val (ab DL * f64w kDD) + val N)
  rw [← add_val fS] at rS
  obtain ⟨s1, s2⟩ := abs_le.1 rS
  have N3 : 0 ≤ val N := le_trans (by positivity) N0
  have X : |val (ab DL * f64w kDD) + val N| ≤ 2 * |val DL| + 2 * val N := by
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at p1 p2 t0 N0 ⊢
    rw [abs_le]; constructor <;> linarith only [p1, p2, t0, N0, N3, a0]
  generalize val (ab DL * f64w kDD + N) = V at *
  generalize val (ab DL * f64w kDD) = P at *
  generalize |P + val N| = X' at *
  generalize (1 : ℝ) / 2 ^ 1000 = z at *
  refine ⟨fS, ?_, 31 / 32 * val N, ?_, ?_, ?_⟩
  · norm_num at s2 p2 t0 N2 tt; linarith only [s2, p2, t0, X, N2, hL, N3, tt]
  · norm_num at N0 ⊢; linarith only [N0]
  · linarith only [N1, N3]
  · norm_num at s1 p1 t0 N0 ⊢; linarith only [s1, p1, t0, X, N0, N3, a0]

/-- A window. -/
def Wn (c1 c2 c3 c4 : ℕ) (DD G H M : Binary64) : Prop :=
  DD ≤ f64w c1 ∧ G * DD ≤ f64w c2 ∧ ab H * DD ≤ f64w c3 ∧ M * (DD * DD) ≤ f64w c4

section
variable {U G H M Sg : Binary64} {u g h m s : ℝ}

/-- What a window says of the numbers. -/
theorem wn_ok {c1 c2 c3 c4 : ℕ} {q1 q2 q3 q4 : ℚ} {DD : Binary64} (I : StepIn U G H M Sg u g h m s) (fD : Fin64 DD) (D0 : 0 < val DD) (D1 : val DD ≤ 2)
    (k1 : decodes c1 q1 = true) (k2 : decodes c2 q2 = true) (k3 : decodes c3 q3 = true) (k4 : decodes c4 q4 = true)
    (b : |q1| ≤ 1 ∧ |q2| ≤ 1 ∧ |q3| ≤ 1 ∧ |q4| ≤ 1) (hw : Wn c1 c2 c3 c4 DD G H M) :
    val DD ≤ q1 ∧ g * val DD ≤ |(q2 : ℝ)| + 1 / 2 ^ 22 ∧ |h| * val DD ≤ |(q3 : ℝ)| + 1 / 2 ^ 21 ∧ m * val DD ^ 2 ≤ |(q4 : ℝ)| + 1 / 2 ^ 40 := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have K1 := of_decodes k1; have K2 := of_decodes k2; have K3 := of_decodes k3; have K4 := of_decodes k4
  have b2 : |(q2 : ℝ)| ≤ 1 := by exact_mod_cast b.2.1
  have b3 : |(q3 : ℝ)| ≤ 1 := by exact_mod_cast b.2.2.1
  have b4 : |(q4 : ℝ)| ≤ 1 := by exact_mod_cast b.2.2.2
  have fh := abs_fin I.fH
  have vh := val_abs I.fH
  have gp : 0 < g := lt_of_lt_of_le (by positivity) I.g0
  obtain ⟨G1, G2⟩ := abs_le.1 I.G
  have G3 : val G ≤ 2 ^ 131 := by have := I.g1; norm_num at G2 this ⊢; linarith only [G2, this]
  have G0 : 0 < val G := by norm_num at G1; linarith only [G1, gp]
  have H2 := abs_sub_abs_le_abs_sub (val H) h
  have H3 := abs_sub_abs_le_abs_sub h (val H)
  rw [abs_sub_comm h (val H)] at H3
  have IH := I.H
  have Hb : |val H| ≤ 2 ^ 132 := by have := I.g1; have := I.h1; norm_num at IH ‹g ≤ _› ‹|h| ≤ _› ⊢; linarith only [IH, H2, ‹g ≤ _›, ‹|h| ≤ _›]
  obtain ⟨M1, M2⟩ := abs_le.1 I.M
  have M3 : val M ≤ 2 ^ 131 := by have := I.m1; norm_num at M2 this ⊢; linarith only [M2, this, I.m0]
  have M0 : 0 ≤ val M := by have := I.m0; norm_num at M1; linarith only [M1, this]
  have sm : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have cap : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 2 ^ 132 → 0 ≤ y → y ≤ 5 → |x * y| ≤ 2 ^ 1000 := fun {x y} hx hx' hy hy' => by
    rw [abs_of_nonneg (mul_nonneg hx hy)]
    refine (mul_le_mul hx' hy' hy (by positivity)).trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 200 ≤ 1000)))
  have b132 : (2 : ℝ) ^ 131 ≤ 2 ^ 132 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p2 := prod_le I.fG fD K2 (cap G0.le (G3.trans b132) D0.le (by linarith only [D1])) h2
  have p3 := prod_le fh fD K3 (by rw [vh]; exact cap (abs_nonneg _) Hb D0.le (by linarith only [D1])) h3
  rw [vh] at p3
  have q0 := mul_pos D0 D0
  have q1' : val DD * val DD ≤ 4 := (mul_le_mul D1 D1 D0.le (by norm_num)).trans (by norm_num)
  have fq := mul_fin fD fD (by
    rw [abs_of_nonneg q0.le]
    exact q1'.trans (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  have rq := rn64 (val DD * val DD)
  rw [← mul_val fq, abs_of_nonneg q0.le] at rq
  obtain ⟨r1, r2⟩ := abs_le.1 rq
  have sq : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have p4 := prod_le I.fM fq K4 (by
    rw [abs_mul, abs_of_nonneg M0]
    have : |val (DD * DD)| ≤ 5 := by
      have t2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 4 := by norm_num
      generalize (1 : ℝ) / 2 ^ 1000 = z at *
      generalize (1 : ℝ) / 2 ^ 200 = z' at *
      norm_num at r1 r2; rw [abs_le]; constructor <;> linarith only [r1, r2, q1', q0, sq, t2]
    refine (mul_le_mul (M3.trans b132) this (abs_nonneg _) (by positivity)).trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 200 ≤ 1000)))) h4
  have p4' : val M * (val DD * val DD) ≤ |(q4 : ℝ)| + 1 / 2 ^ 42 := by
    have t := mul_le_mul_of_nonneg_left r1 M0
    have t2 : val M * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 60 := (mul_le_mul M3 sq (by positivity) (by positivity)).trans (by norm_num)
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    generalize (1 : ℝ) / 2 ^ 900 = z' at *
    norm_num at t t2 p4 sm ⊢; linarith only [t, t2, p4, sm, b4]
  generalize (1 : ℝ) / 2 ^ 900 = z' at *
  have ug : g * val DD ≤ |(q2 : ℝ)| + 1 / 2 ^ 22 := by
    have t := mul_le_mul_of_nonneg_right G1 D0.le
    have t2 := mul_pos gp D0
    norm_num at t p2 sm ⊢; linarith only [t, p2, sm, t2, b2]
  refine ⟨?_, ug, ?_, ?_⟩
  · have := (ExecFloat.Binary.le_iff_toReal_le fD K1.1).1 h1
    change val DD ≤ val (ExecFloat.Binary.ofNatBits c1 : Binary64) at this
    rwa [K1.2] at this
  · have t := mul_le_mul_of_nonneg_right (H3.trans IH) D0.le
    have t2 := mul_nonneg (abs_nonneg h) D0.le
    norm_num at t p3 sm ug ⊢; linarith only [t, p3, sm, t2, ug, b2, b3]
  · have t := mul_le_mul_of_nonneg_right M1 q0.le
    have t2 := mul_nonneg I.m0 q0.le
    norm_num at t p4' ⊢; linarith only [t, p4', t2, b4]
end

end Mathri.Special.BetaincInv.F32
