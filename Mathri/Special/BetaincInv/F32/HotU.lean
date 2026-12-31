/-
The fast path by the uniform form from a start `D` (`ub_ok`): the point is `x = (a + d)/(a + b)`, `d` the exact value of `D`.
-/
module

public import Mathri.Special.BetaincInv.F32.Fin
import Mathri.Special.BetaincInv.F32.Pt
import Mathri.Special.BetaincInv.F32.Eps
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.BetaincReg.F32.Far
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

section
variable {A B P Q R D : Binary64} {a b p d : ℝ}

/-- What the test says. -/
theorem uok_iff (hA : Ar A a) : uokF A B D R = true ↔ 8 ≤ a ∧ c64 w3 * ab D < usF A B D R ∧ ab D < B := by
  obtain ⟨f8, v8⟩ := cN_val (n := 8) (by norm_num)
  push_cast at v8
  unfold uokF
  by_cases c : A < cN 8
  · rw [ite_eq_left c]; rw [lt_iff hA.f f8, hA.v, v8] at c
    exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 (not_le.2 c)⟩
  · rw [ite_eq_right c, andb_iff, decide_eq_true_eq, decide_eq_true_eq]; rw [lt_iff hA.f f8, hA.v, v8, not_lt] at c
    exact ⟨fun h => ⟨c, h⟩, fun h => h.2⟩

/-- A sum with a cancellation of a third at most, over `r`. -/
theorem ux_near (hA : Ar A a) (hB : Ar B b) (hR : Nr 1 R (a + b)) (a8 : 8 ≤ a) (b8 : 8 ≤ b) (fD : Fin64 D) (h0 : -(11 / 12 * a) ≤ val D) (h1 : val D ≤ b) :
    Nr 4 (uxF A D R) ((a + val D) / (a + b)) := by
  have a1 := hA.hi
  have b1 := hB.hi
  have s0 : a / 12 ≤ a + val D := by linarith only [h0]
  have sp : 0 < a + val D := by linarith only [s0, a8]
  have ab : 0 < a + b := by linarith only [a8, b8]
  have f := add_fin hA.f fD (big (by rw [hA.v, abs_of_pos sp]; norm_num at a1 b1 ⊢; linarith only [a1, b1, h1]))
  have S : Nr 1 (A + D) (a + val D) := by
    refine ⟨f, (abs_of_pos sp).le, ?_⟩
    have r := rn64 (a + val D)
    rw [add_val f, hA.v]
    refine r.trans ?_
    rw [abs_of_pos sp]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num : 54 ≤ 1000)) |>.trans (by norm_num)
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at this ⊢; linarith only [this, s0, a8]
  have m0 : 1 / 2 ^ 130 ≤ (a + val D) / (a + b) := by
    rw [le_div_iff₀ ab]; norm_num at a1 b1 ⊢; linarith only [a1, b1, s0, a8]
  have m1 : (a + val D) / (a + b) ≤ 2 ^ 130 := (div_le_one ab).2 (by linarith only [h1]) |>.trans (by norm_num)
  exact (S.div hR ab (mid_of (n := 130) (by norm_num) m0 m1) (by norm_num)).mono (by norm_num) le_rfl

/-- The real numbers behind the test: `s = (2ab + d(b-a))/r`. -/
theorem us_real {s e S W : ℝ} (a0 : 8 ≤ a) (b0 : 8 ≤ b) (hs : s = (2 * (a * b) + d * (b - a)) / (a + b)) (he : e = (2 * (a * b) + |d| * |b - a|) / (a + b))
    (hS : |S - s| ≤ 5 / 2 ^ 52 * e) (hW : (3 + 1 / 2 ^ 21) * |d| ≤ W + 1 / 2 ^ 900) (h : W < S) :
    3 * |d| ≤ s ∧ e ≤ 3 * s ∧ -(11 / 12 * a) ≤ d ∧ d ≤ 11 / 12 * b ∧ 1 ≤ s := by
  have r0 : 0 < a + b := by linarith only [a0, b0]
  have ap : 0 < a := by linarith only [a0]
  have bp : 0 < b := by linarith only [b0]
  have z : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 900 = t at *
  set u := a * b / (a + b) with hu
  have ur : u * (a + b) = a * b := div_mul_cancel₀ _ r0.ne'
  have sr : s * (a + b) = 2 * (a * b) + d * (b - a) := by rw [hs]; exact div_mul_cancel₀ _ r0.ne'
  have er : e * (a + b) = 2 * (a * b) + |d| * |b - a| := by rw [he]; exact div_mul_cancel₀ _ r0.ne'
  have u4 : 4 ≤ u := by
    rw [hu, le_div_iff₀ r0]
    have := mul_le_mul_of_nonneg_left b0 ap.le
    have := mul_le_mul_of_nonneg_right a0 bp.le
    linarith only [this, ‹a * 8 ≤ a * b›]
  have m0 := abs_nonneg d
  have ba : |b - a| ≤ a + b := abs_le.2 ⟨by linarith only [bp], by linarith only [ap]⟩
  -- `e ≤ 2u + |d|`, `s ≤ e`
  have e1 : e ≤ 2 * u + |d| := by
    have := mul_le_mul_of_nonneg_left ba m0
    exact le_of_mul_le_mul_right (by rw [er]; linarith only [this, ur]) r0
  have dm : |d * (b - a)| = |d| * |b - a| := abs_mul _ _
  have s1 : s ≤ e := le_of_mul_le_mul_right (by rw [er, sr, ← dm]; linarith only [le_abs_self (d * (b - a))]) r0
  have k := (abs_le.1 hS).2
  have m1 : |d| ≤ u := by norm_num at k hW z; linarith only [k, hW, h, s1, e1, u4, z, m0]
  -- `s ≥ 2u - |d| ≥ u`
  have s2 : u ≤ s := by
    have := mul_le_mul_of_nonneg_left ba m0
    have h2 := mul_le_mul_of_nonneg_right m1 r0.le
    refine le_of_mul_le_mul_right ?_ r0
    rw [sr, ur]; linarith only [this, neg_abs_le (d * (b - a)), dm, h2, ur]
  have e3 : e ≤ 3 * s := by linarith only [e1, m1, s2]
  have h3 : 3 * |d| ≤ s := by
    by_contra c
    rw [not_le] at c
    norm_num at k hW z; linarith only [k, hW, h, c, e3, s2, u4, z]
  refine ⟨h3, e3, ?_, ?_, by linarith only [s2, u4]⟩
  · rcases le_total 0 d with c | c
    · linarith only [c, ap]
    · rw [abs_of_nonpos c] at h3
      have := mul_le_mul_of_nonneg_right h3 r0.le
      rw [sr] at this
      by_contra q
      rw [not_le] at q
      have := mul_lt_mul_of_pos_right q (by linarith only [ap, bp] : 0 < 4 * b + 2 * a)
      have := mul_pos ap ap
      have := mul_pos ap bp
      linarith only [‹-(11 / 12 * a) > d›, ‹3 * -d * (a + b) ≤ _›, ‹d * (4 * b + 2 * a) < _›, ‹0 < a * a›, this]
  · rcases le_total d 0 with c | c
    · linarith only [c, bp]
    · rw [abs_of_nonneg c] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 r0.le
      rw [sr] at h4
      by_contra q
      rw [not_le] at q
      have h5 := mul_lt_mul_of_pos_right q (by linarith only [ap, bp] : 0 < 4 * a + 2 * b)
      have h6 := mul_pos bp bp
      have h7 := mul_pos ap bp
      linarith only [h4, h5, h6, h7]

/-- The computed `s`, before anything is known of `d` but `|d| < b`. -/
theorem us_near (hA : Ar A a) (hB : Ar B b) (hR : Nr 1 R (a + b)) (a8 : 8 ≤ a) (b8 : 8 ≤ b) (fD : Fin64 D) (h1 : |val D| ≤ b) :
    Ab 5 (usF A B D R) ((2 * (a * b) + val D * (b - a)) / (a + b)) ((2 * (a * b) + |val D| * |b - a|) / (a + b)) := by
  have a1 := hA.hi
  have b1 := hB.hi
  have ap := hA.pos
  have bp := hB.pos
  have r0 : 0 < a + b := add_pos ap bp
  have nA : Nr 0 A a := by have := Nr.exact hA.f (by rw [hA.v]; exact ap.le) 0; rwa [hA.v] at this
  have nB : Nr 0 B b := by have := Nr.exact hB.f (by rw [hB.v]; exact bp.le) 0; rwa [hB.v] at this
  have q0 : 64 ≤ a * b := by have := mul_le_mul a8 b8 (by norm_num) ap.le; linarith only [this]
  have q1 : a * b ≤ 2 ^ 256 := by have := mul_le_mul a1 b1 bp.le (by positivity); norm_num at this ⊢; linarith only [this]
  have n2 := cN_nr (n := 2) (by norm_num) 0
  push_cast at n2
  have P := n2.mul (nA.mul nB (mid_of (n := 256) (by norm_num) (le_trans (by norm_num) q0) q1) (by norm_num))
    (mid_of (n := 257) (by norm_num) (le_trans (by norm_num) (by linarith only [q0] : 1 ≤ 2 * (a * b))) (by norm_num at q1 ⊢; linarith only [q1])) (by norm_num)
  norm_num only at P
  -- the second product
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 200) := by
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have tp : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  set d := val D with hd
  have m0 := abs_nonneg d
  have g0 := abs_nonneg (b - a)
  have gM : |b - a| ≤ 2 ^ 128 := abs_le.2 ⟨by linarith only [a1, bp], by linarith only [b1, ap]⟩
  have mM : |d| ≤ 2 ^ 128 := h1.trans b1
  have fG := sub_fin hB.f hA.f (big (by rw [hA.v, hB.v]; exact gM.trans (by norm_num)))
  have kG := rn64 (b - a)
  have eG : val (B - A) = Model.roundAt fmt (b - a) := by rw [sub_val fG, hA.v, hB.v]
  rw [← eG] at kG
  have G1 : |val (B - A)| ≤ (1 + 1 / 2 ^ 53) * |b - a| + 1 / 2 ^ 1000 := by
    have := abs_sub_abs_le_abs_sub (val (B - A)) (b - a); linarith only [this, kG]
  have dG : |d * val (B - A)| ≤ |d| * ((1 + 1 / 2 ^ 53) * |b - a| + 1 / 2 ^ 1000) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left G1 m0
  have dgM : |d| * |b - a| ≤ 2 ^ 256 := by have := mul_le_mul mM gM g0 (by positivity); norm_num at this ⊢; linarith only [this]
  have dz : |d| * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 200 := by
    have := mul_le_mul mM t0 tp.le (by positivity); norm_num at this ⊢; linarith only [this]
  have dg0 := mul_nonneg m0 g0
  have fT := mul_fin fD fG (big (by
    refine dG.trans ?_
    rw [mul_add, ← mul_assoc, mul_comm |d| (1 + _), mul_assoc]
    generalize |d| * |b - a| = w at *
    generalize |d| * (1 / 2 ^ 1000) = w' at *
    norm_num at dgM dz ⊢; linarith only [dgM, dz]))
  have kT := rn64 (d * val (B - A))
  have eT : val (D * (B - A)) = Model.roundAt fmt (d * val (B - A)) := mul_val fT
  rw [← eT] at kT
  have T : |val (D * (B - A)) - d * (b - a)| ≤ 2 / 2 ^ 52 * (|d| * |b - a|) + 1 / 2 ^ 190 := by
    have e : |d * val (B - A) - d * (b - a)| ≤ |d| * (1 / 2 ^ 53 * |b - a| + 1 / 2 ^ 1000) := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left kG m0
    have := abs_sub_le (val (D * (B - A))) (d * val (B - A)) (d * (b - a))
    rw [mul_add, ← mul_assoc, mul_comm |d| (1 / _), mul_assoc] at e
    rw [mul_add, ← mul_assoc, mul_comm |d| (1 + _), mul_assoc] at dG
    have t1 := t0
    generalize |d| * |b - a| = w at *
    generalize |d| * (1 / 2 ^ 1000) = w' at *
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at *
    linarith only [this, e, dG, kT, t1, dz, dg0]
  have dn : |d * (b - a)| = |d| * |b - a| := abs_mul _ _
  have P2 := P.2.2
  have tv : |2 * (a * b) + d * (b - a)| ≤ 2 * (a * b) + |d| * |b - a| := by
    refine (abs_add_le _ _).trans ?_; rw [dn, abs_of_pos (by linarith only [q0])]
  have hs : |val (cN 2 * (A * B)) + val (D * (B - A)) - (2 * (a * b) + d * (b - a))| ≤ 9 / 4 / 2 ^ 52 * (2 * (a * b) + |d| * |b - a|) := by
    rw [show val (cN 2 * (A * B)) + val (D * (B - A)) - (2 * (a * b) + d * (b - a)) =
      (val (cN 2 * (A * B)) - 2 * (a * b)) + (val (D * (B - A)) - d * (b - a)) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at P2 T ⊢; linarith only [P2, T, q0, dg0]
  have sv := abs_sub_abs_le_abs_sub (val (cN 2 * (A * B)) + val (D * (B - A))) (2 * (a * b) + d * (b - a))
  have fS := add_fin P.1 fT (big (by
    norm_num at q1 dgM hs ⊢; linarith only [sv, hs, tv, q1, dgM, q0]))
  have kS := rn64 (val (cN 2 * (A * B)) + val (D * (B - A)))
  rw [← add_val fS] at kS
  have S : Ab 3 (cN 2 * (A * B) + D * (B - A)) (2 * (a * b) + d * (b - a)) (2 * (a * b) + |d| * |b - a|) := by
    refine ⟨fS, tv, ?_⟩
    have := abs_sub_le (val (cN 2 * (A * B) + D * (B - A))) (val (cN 2 * (A * B)) + val (D * (B - A))) (2 * (a * b) + d * (b - a))
    have t1 := t0
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at t1 hs kS ⊢; linarith only [this, kS, hs, sv, tv, t1, q0, dg0]
  have m1 : 1 ≤ (2 * (a * b) + |d| * |b - a|) / (a + b) := by
    rw [le_div_iff₀ r0]
    have := mul_le_mul_of_nonneg_left b8 ap.le
    have := mul_le_mul_of_nonneg_right a8 bp.le
    linarith only [this, ‹a * 8 ≤ a * b›, dg0, ap, bp]
  have m2 : (2 * (a * b) + |d| * |b - a|) / (a + b) ≤ 2 ^ 260 := by
    rw [div_le_iff₀ r0]; norm_num at q1 dgM ⊢; linarith only [q1, dgM, a8, b8]
  exact S.div hR r0 (mid_of (n := 260) (by norm_num) (le_trans (by norm_num) m1) m2) (by norm_num)

/-- **By the uniform form.** -/
theorem ub_ok (f : Bool) (hA : Ar A a) (hB : Ar B b) (hP : PIn P Q p) (hR : Fin64 R ∧ val R = Model.roundAt fmt (a + b)) (b8 : 8 ≤ b) (sw : Bool)
    {C : Binary32} (hC : SolS sw a b p C) (hD : Fin64 D → val D = 0 ∨ 1 / 2 ^ 300 ≤ |val D|) (hu : uokF A B D R = true) :
    SolS sw a b p (ubF f A B P Q R D sw C) := by
  obtain ⟨a8, c1, c2⟩ := (uok_iff hA).1 hu
  have fD := fin_of_ab hB.f c2
  have va : Fin64 (ExecFloat.Binary.abs D) ∧ val (ExecFloat.Binary.abs D) = |val D| := ⟨abs_fin fD, val_abs fD⟩
  rw [lt_iff va.1 hB.f, va.2, hB.v] at c2
  have nR := nr_add hR hA.lo hB.pos
  have S := us_near hA hB nR a8 b8 fD c2.le
  obtain ⟨f3, v3⟩ := of_decodes (w := w3) (q := 3 + 1 / 2 ^ 20) (by decide +kernel)
  have v3' : val (c64 w3) = 3 + 1 / 2 ^ 20 := by rw [v3]; norm_num
  have b1 := hB.hi
  have m0 := abs_nonneg (val D)
  have b2 : |val (c64 w3) * val (ExecFloat.Binary.abs D)| = (3 + 1 / 2 ^ 20) * |val D| := by
    rw [v3', va.2, abs_mul, abs_abs, abs_of_pos (by norm_num)]
  have fW := mul_fin f3 va.1 (big (by rw [b2]; norm_num at b1 ⊢; linarith only [b1, c2, m0]))
  have kW := rn64 (val (c64 w3) * val (ExecFloat.Binary.abs D))
  rw [b2, ← mul_val fW, v3', va.2] at kW
  rw [lt_iff fW S.1] at c1
  set d := val D with hd
  have hW : (3 + 1 / 2 ^ 21) * |d| ≤ val (c64 w3 * ExecFloat.Binary.abs D) + 1 / 2 ^ 900 := by
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have := (abs_le.1 kW).1
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    generalize (1 : ℝ) / 2 ^ 900 = z' at *
    norm_num at this ⊢; linarith only [this, t, m0]
  obtain ⟨r1, r2, r3, r4, r5⟩ := us_real a8 b8 rfl rfl S.2.2 hW c1
  have ap := hA.pos
  have bp := hB.pos
  have r0 : 0 < a + b := add_pos ap bp
  have X := ux_near hA hB nR a8 b8 fD r3 (by linarith only [r4, bp])
  have Y := ux_near hB hA (by rw [add_comm]; exact nR) b8 a8 (neg_fin fD) (by rw [val_neg fD]; linarith only [r4]) (by rw [val_neg fD]; linarith only [r3, ap])
  have ey : (b + val (-D)) / (b + a) = 1 - (a + d) / (a + b) := by rw [val_neg fD, add_comm b a, eq_sub_iff_add_eq, ← add_div]; exact (div_eq_one_iff_eq r0.ne').2 (by ring)
  rw [ey] at Y
  set x := (a + d) / (a + b) with hx
  have xr : (a + b) * x = a + d := mul_div_cancel₀ _ r0.ne'
  have ed : (a + b) * x - a = d := by rw [xr]; ring
  have es : x * b + (a - x * a) = (2 * (a * b) + d * (b - a)) / (a + b) := by
    rw [eq_div_iff r0.ne', show (x * b + (a - x * a)) * (a + b) = ((a + b) * x) * (b - a) + a * (a + b) by ring, xr]; ring
  have IN : UIn A B D (usF A B D R) a b x :=
    { A := ⟨hA.f, hA.v⟩, B := ⟨hB.f, hB.v⟩
      D := by
        rw [ed]; refine ⟨fD, (hD fD).imp (fun h => ⟨h, h⟩) fun h => ⟨h, ?_⟩⟩
        rw [← hd, sub_self, abs_zero]; positivity
      S := by
        rw [es]
        exact ⟨S.1, (abs_of_pos (by linarith only [r5])).le, S.2.2.trans (by norm_num at r2 r5 ⊢; linarith only [r2, r5])⟩
      a8 := a8, a1 := hA.hi, b8 := b8, b1 := hB.hi
      x0 := div_pos (by linarith only [r3, ap]) r0
      x1 := (div_lt_one r0).2 (by linarith only [r4, bp])
      h3 := by rw [ed, es]; exact r1 }
  obtain ⟨E1, E2⟩ := uni_ep f hA hB IN X Y nR (by rw [ed, ← hd, sub_self, abs_zero]; positivity) hP
  unfold ubF
  simp only
  rw [← solS_xor (ge0 D) sw]
  refine fin_ok (x := if ge0 D then 1 - x else x) (by split_ifs <;> assumption) (by split_ifs <;> assumption) _ _ _ _ ((solS_xor _ _).2 hC) (fun _ => ?_)
    (fun h => absurd h (by decide))
  cases h : ge0 D
  · exact E2 h
  · exact E1 h
end

end Mathri.Special.BetaincInv.F32
