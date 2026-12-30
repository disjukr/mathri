/-
`β_n·is` in doubles, for two parameters of at least 8 (`f2B_re`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2E
public import Mathri.Special.BetaincReg.F64.Frac2K
import Mathri.Special.BetaincReg.F64.Frac1D
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

variable {c : F2C} {a b x w s σ : ℝ}

theorem dK1 : Fin64 (dK 1) ∧ val (dK 1) = 1 := by obtain ⟨f, v⟩ := dK_ok (k := 1) (by norm_num); exact ⟨f, by rw [v, Nat.cast_one]⟩

/-- The integers of a step. -/
theorem f2ints {k : Binary64} {N : ℕ} (hN : N ≤ 27) (h1 : 1 ≤ N) (fk : Fin64 k) (vk : val k = (N + 1 : ℕ)) :
    (Fin64 (k - dK 1) ∧ val (k - dK 1) = N) ∧ (Fin64 (dK 2 * (k - dK 1) - dK 1) ∧ val (dK 2 * (k - dK 1) - dK 1) = (2 * N - 1 : ℕ)) := by
  obtain ⟨fo, vo⟩ := dK1
  obtain ⟨ft, vt⟩ := dK_ok (k := 2) (by norm_num)
  obtain ⟨⟨f1, v1⟩, -⟩ := int_op (m := ((N + 1 : ℕ) : ℤ)) (j := 1) fk fo (by rw [vk]; norm_cast) (by rw [vo, Int.cast_one])
      (by rw [abs_of_nonneg (by positivity)]; omega) (by norm_num)
  have v1' : val (k - dK 1) = (N : ℤ) := by rw [v1]; push_cast; ring
  obtain ⟨-, f2, v2⟩ := int_op (m := ((2 : ℕ) : ℤ)) (j := (N : ℤ)) ft f1 (by rw [vt]; norm_cast) v1' (by norm_num) (by rw [abs_of_nonneg (by positivity)]; omega)
  obtain ⟨⟨f3, v3⟩, -⟩ := int_op (j := 1) f2 fo v2 (by rw [vo, Int.cast_one]) (by rw [abs_of_nonneg (by positivity)]; push_cast; omega) (by norm_num)
  refine ⟨⟨f1, by rw [v1']; norm_cast⟩, f3, ?_⟩
  rw [v3, Nat.cast_sub (by omega)]; push_cast; ring

/-- `(b - n)·s·X`. -/
theorem F2D.bX (β : Bool) (h : F2D c a b x w s σ) {k : Binary64} {n : ℕ} (hn : n ≤ 60) (fk : Fin64 k) (vk : val k = -n) :
    Fin64 (pFm β k c.e c.bs * c.X) ∧ Re (302 / 100) (1 / 2 ^ 1073) (val (pFm β k c.e c.bs * c.X)) ((b - n) * s * x) := by
  obtain ⟨sp, -⟩ := h.sp
  have b8 := h.H.b8
  have x0 := h.H.x0
  have x1 := h.H.x1
  have n60 : (n : ℝ) ≤ 60 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨f, e⟩ := h.lin β (n := -(n : ℤ)) fk (by rw [vk]; push_cast; ring) (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hn) h.fbs h.vbs
      (by linarith) h.b1
  rw [show b + ((-(n : ℤ) : ℤ) : ℝ) = b - n by push_cast; ring] at e
  have m : |(b - n) * s * x| ≤ 2 ^ 990 := by
    have b1 := h.b1
    have p := mul_le_mul n60 h.hs.pos.2 sp.le (by norm_num)
    have p0 := mul_nonneg n0 sp.le
    have b0 : 0 ≤ b * s := mul_nonneg (by linarith) sp.le
    rw [abs_mul, abs_of_pos x0]
    refine (mul_le_of_le_one_right (abs_nonneg _) x1.le).trans ?_
    have t : (2 : ℝ) ^ 624 + 60 ≤ 2 ^ 990 := by norm_num
    rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ 2 ^ 624 by positivity, show (0 : ℝ) ≤ 2 ^ 990 by positivity]
  have ax : |x| ≤ 1 := by rw [abs_of_pos x0]; exact x1.le
  have t1 := mul_le_mul_of_nonneg_left ax (show (0 : ℝ) ≤ 1 / 2 ^ 1075 by positivity)
  have one : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 4 := by norm_num
  obtain ⟨g, r⟩ := Re.pr f h.fX e h.eX (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by positivity) le_rfl (by simp only [zero_mul, mul_zero, add_zero]; linarith) m
  refine ⟨g, r.mono (by norm_num) ?_⟩
  simp only [zero_mul, mul_zero, add_zero]
  have k2 : (1 : ℝ) / 2 ^ 1073 = 4 * (1 / 2 ^ 1075) := by norm_num
  rw [k2]
  have t2 := mul_le_mul_of_nonneg_left t1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 40 by positivity)
  have η0 : (0 : ℝ) < 1 / 2 ^ 1075 := by positivity
  generalize (1 : ℝ) / 2 ^ 1075 = η at *
  norm_num at t2 ⊢; linarith

/-- `n + n·(b - n)x/(a + 2n - 1)`, where `b` may be below `n`. -/
private theorem sum1 {k t : Binary64} {N r : ℝ} (fk : Fin64 k) (vk : val k = N) (N0 : 0 ≤ N) (N1 : N ≤ 27) (ft : Fin64 t) (ht : Re (706 / 100) (1 / 2 ^ 600) (val t)
    (N * r))
    (r0 : -(1 / 2) ≤ r) (r1 : r ≤ 1) : Fin64 (k + t) ∧ Re (807 / 100) (1 / 2 ^ 598) (val (k + t)) (N + N * r) := by
  have h' : |val t - N * r| ≤ 706 / 100 / 2 ^ 53 * |N * r| + 1 / 2 ^ 600 := ht
  have p0 : 0 ≤ N + N * r := by have := mul_nonneg N0 (show 0 ≤ 1 + r by linarith); linarith
  have a1 : |N * r| ≤ N + N * r := by
    have := mul_nonneg N0 (show 0 ≤ 1 + 2 * r by linarith)
    rw [abs_le]; constructor <;> linarith
  have a2 : N + N * r ≤ 54 := by have := mul_le_mul_of_nonneg_left r1 N0; linarith
  have m : |val k + val t - (N + N * r)| ≤ 706 / 100 / 2 ^ 53 * (N + N * r) + 1 / 2 ^ 600 := by
    rw [vk, show N + val t - (N + N * r) = val t - N * r by ring]
    exact h'.trans (add_le_add_left (mul_le_mul_of_nonneg_left a1 (by positivity)) _)
  have T := abs_add_le (val k + val t - (N + N * r)) (N + N * r)
  rw [sub_add_cancel, abs_of_nonneg p0] at T
  have q : (1 : ℝ) / 2 ^ 600 ≤ 1 := by norm_num
  obtain ⟨f, v, -⟩ := op_add fk ft (le_trans (show |val k + val t| ≤ 100 by norm_num at m q; linarith) (by norm_num))
  refine ⟨f, ?_⟩
  have er := u_eta (val k + val t)
  rw [← v] at er
  have R := abs_add_le (val (k + t) - (val k + val t)) (val k + val t - (N + N * r))
  rw [sub_add_sub_cancel] at R
  unfold Re
  rw [abs_of_nonneg p0]
  have q1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 600 := by norm_num
  have q2 : (1 : ℝ) / 2 ^ 598 = 4 * (1 / 2 ^ 600) := by norm_num
  have q3 : (0 : ℝ) < 1 / 2 ^ 600 := by positivity
  rw [q2]
  generalize (1 : ℝ) / 2 ^ 600 = τ at *
  generalize (1 : ℝ) / 2 ^ 1075 = η at *
  generalize N + N * r = Z at *
  norm_num at m er ⊢; linarith

/-- `β·σ` is not small. -/
theorem F2D.lo (h : F2D c a b x w s σ) (n : ℕ) : 1 / 16 ≤ σ * bt a b x n := by
  have L0 := h.H.L0
  have a8 := h.H.a8
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have g : 1 / 2 ≤ (a + n) / (a + 2 * n + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have t := f2bt_ge h.H (n := n) (M := 1 + f2L a b x) (by linarith)
  have t2 := mul_le_mul_of_nonneg_right g (show 0 ≤ 1 + f2L a b x by linarith)
  have t3 := mul_le_mul_of_nonneg_left (t2.trans t) h.sp.2.le
  have := h.sL
  linarith

/-- `(a + n)/(a + 2n + 1)`. -/
theorem F2D.q (β : Bool) (h : F2D c a b x w s σ) {k iv : Binary64} {n : ℕ} (hn : n ≤ 27) (fk : Fin64 k) (vk : val k = n) (fi : Fin64 iv)
    (ei : Re (201 / 100) 0 (val iv) (((a + (2 * n + 1 : ℕ)) * s)⁻¹)) :
    Fin64 (pFm β k c.e c.as * iv) ∧ Re (402 / 100) 0 (val (pFm β k c.e c.as * iv)) ((a + n) / (a + 2 * n + 1)) ∧
      1 / 2 ≤ (a + n) / (a + 2 * n + 1) ∧ (a + n) / (a + 2 * n + 1) ≤ 1 := by
  obtain ⟨sp, -⟩ := h.sp
  have a8 := h.H.a8
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have g1 : 1 / 2 ≤ (a + n) / (a + 2 * n + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have g2 : (a + n) / (a + 2 * n + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have g0 : 0 ≤ (a + n) / (a + 2 * n + 1) := by linarith
  obtain ⟨f1, e1⟩ := h.lina β fk vk (by omega)
  have ev : (a + n) * s * ((a + (2 * n + 1 : ℕ)) * s)⁻¹ = (a + n) / (a + 2 * n + 1) := by push_cast; field_simp; ring
  obtain ⟨f, r⟩ := Re.pr f1 fi e1 ei (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by simp)
    (by rw [ev, abs_of_nonneg g0]; exact g2.trans (one_le_pow₀ (by norm_num)))
  rw [ev] at r
  refine ⟨f, (r.ab (m := 1 / 2) (by rw [abs_of_nonneg g0]; exact g1) (by norm_num)).mono (by norm_num) le_rfl, g1, g2⟩

/-- **`β_n·σ` in doubles.** -/
theorem f2B_re (β : Bool) (h : F2D c a b x w s σ) {k iv iv1 : Binary64} {N : ℕ} (h1 : 1 ≤ N) (hN : N ≤ 27) (fk : Fin64 k) (vk : val k = (N + 1 : ℕ))
    (fi : Fin64 iv) (ei : Re (201 / 100) 0 (val iv) (((a + (2 * N + 1 : ℕ)) * s)⁻¹))
    (fi1 : Fin64 iv1) (ei1 : Re (201 / 100) 0 (val iv1) (((a + (2 * N - 1 : ℕ)) * s)⁻¹)) :
    Fin64 (f2B β c k iv iv1) ∧ Re (112 / 10) 0 (val (f2B β c k iv iv1)) (σ * bt a b x N) := by
  obtain ⟨sp, σp⟩ := h.sp
  have a8 := h.H.a8
  have b8 := h.H.b8
  have x0 := h.H.x0
  have x1 := h.H.x1
  have L0 := h.H.L0
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast h1
  have n27 : (N : ℝ) ≤ 27 := by exact_mod_cast hN
  obtain ⟨⟨fK, vK⟩, -⟩ := f2ints hN h1 fk vk
  obtain ⟨fo, vo⟩ := dK1
  have cN : ((2 * N - 1 : ℕ) : ℝ) = 2 * N - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have aN : |(N : ℝ)| ≤ 27 := by rw [abs_of_nonneg (by linarith)]; exact n27
  have hK : Re 0 0 (val (k - dK 1)) N := by rw [vK]; exact Re.ex _
  rw [cN] at ei1
  have d1 : 0 < a + (2 * N - 1) := by linarith
  -- `r = (b - n)x/(a + 2n - 1)`
  obtain ⟨r, hr⟩ : ∃ r, r = (b - N) * x / (a + 2 * N - 1) := ⟨_, rfl⟩
  have bx : b * x ≤ a := by unfold f2L at L0; have := mul_pos (show 0 < a by linarith) x0; linarith
  have r1 : r ≤ 1 := by
    rw [hr, div_le_one (by linarith)]
    have := mul_nonneg (show (0 : ℝ) ≤ N by linarith) x0.le
    linarith
  have r0 : -(1 / 2) ≤ r := by
    rw [hr, le_div_iff₀ (by linarith)]
    have t1 := mul_le_mul_of_nonneg_left x1.le (show (0 : ℝ) ≤ N by linarith)
    have t2 := mul_pos (show 0 < b by linarith) x0
    rcases le_total (N : ℝ) b with q | q
    · have := mul_nonneg (sub_nonneg.2 q) x0.le; linarith
    · have := mul_le_mul_of_nonneg_left x1.le (sub_nonneg.2 q); linarith
  have ar : |r| ≤ 1 := abs_le.2 ⟨by linarith, r1⟩
  have ev1 : (b - N) * s * x * ((a + (2 * N - 1)) * s)⁻¹ = r := by rw [hr]; field_simp; ring
  have iu : |((a + (2 * N - 1)) * s)⁻¹| ≤ 2 ^ 400 := by
    have p : 1 / 2 ^ 400 ≤ (a + (2 * N - 1)) * s := h.hs.pos.1.trans (le_mul_of_one_le_left sp.le (by linarith))
    rw [abs_of_pos (inv_pos.2 (mul_pos d1 sp))]
    have := inv_anti₀ (by positivity) p
    rwa [one_div, inv_inv] at this
  obtain ⟨f1, e1⟩ := h.bX β (n := N) (by omega) (neg_fin fK) (by rw [val_neg fK, vK])
  have s1 := mul_le_mul_of_nonneg_left iu (show (0 : ℝ) ≤ 1 / 2 ^ 1073 by positivity)
  have k1 : (1 : ℝ) / 2 ^ 1073 * 2 ^ 400 = 1 / 2 ^ 673 := by norm_num
  rw [k1] at s1
  obtain ⟨f2, e2⟩ := Re.pr f1 fi1 e1 ei1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) le_rfl
    (by simp only [zero_mul, mul_zero, add_zero]; exact s1.trans (by norm_num)) (by rw [ev1]; exact ar.trans (one_le_pow₀ (by norm_num)))
  rw [ev1] at e2
  have e2' : Re (605 / 100) (1 / 2 ^ 670) (val (pFm β (-(k - dK 1)) c.e c.bs * c.X * iv1)) r := by
    refine e2.mono (by norm_num) ?_
    simp only [zero_mul, mul_zero, add_zero]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left s1 (by positivity)) _).trans (by norm_num)
  have mr : |(N : ℝ) * r| ≤ 27 := by rw [abs_mul]; exact (mul_le_mul aN ar (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have s2 := mul_le_mul_of_nonneg_left aN (show (0 : ℝ) ≤ 1 / 2 ^ 670 by positivity)
  obtain ⟨f3, e3⟩ := Re.pr fK f2 hK e2' le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl (by positivity)
    (by simp only [zero_mul, zero_add, add_zero]; exact s2.trans (by norm_num)) (mr.trans (by norm_num))
  obtain ⟨f4, e4⟩ := sum1 fK vK (by linarith) n27 f3 (e3.mono (by norm_num) (by
    simp only [zero_mul, zero_add, add_zero]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left s2 (by positivity)) _).trans (by norm_num))) r0 r1
  -- the second part
  obtain ⟨g1, e5, G0, G1⟩ := h.q β hN fK vK fi ei
  obtain ⟨g2, e6⟩ := Re.sm h.fL fo h.eL (by rw [vo]; exact (Re.ex 1).mono (by norm_num) le_rfl) (by norm_num) (by positivity) le_rfl (by norm_num) L0 zero_le_one
    (by have := h.L1; exact (add_le_add_left this 1).trans (by norm_num))
  have y0 : 0 ≤ 2 - x := by linarith
  have my : (N : ℝ) * (2 - x) ≤ 54 := (mul_le_mul n27 (show 2 - x ≤ 2 by linarith) y0 (by norm_num)).trans (by norm_num)
  have my0 : 0 ≤ (N : ℝ) * (2 - x) := mul_nonneg (by linarith) y0
  obtain ⟨g3, e7⟩ := Re.pr fK h.fY hK h.eY le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by simp)
      (by rw [abs_of_nonneg my0]; exact my.trans (by norm_num))
  obtain ⟨g4, e8⟩ := Re.sm (k := 302 / 100) g2 g3 (e6.mono (t := 1 / 2 ^ 98) (by norm_num) (by norm_num)) (e7.mono (t := 1 / 2 ^ 98) (by norm_num)
      (by simp only [zero_mul, mul_zero, add_zero]; norm_num))
    (by norm_num) (by positivity) (by positivity) (by norm_num) (by linarith) my0 (by have := h.L1; exact (add_le_add (add_le_add_left this 1) my).trans (by norm_num))
  have M1 : 1 ≤ f2L a b x + 1 + N * (2 - x) := by linarith
  have e8' := (e8.ab (m := 1) (by rw [abs_of_nonneg (by linarith)]; exact M1) (by norm_num)).mono (show _ ≤ (403 : ℝ) / 100 by norm_num) le_rfl
  have M2 : f2L a b x + 1 + N * (2 - x) ≤ 2 ^ 522 := by have := h.L1; exact (add_le_add (add_le_add_left this 1) my).trans (by norm_num)
  have M0 : 0 ≤ f2L a b x + 1 + N * (2 - x) := by linarith
  have P0 : 0 ≤ (a + N) / (a + 2 * N + 1) * (f2L a b x + 1 + N * (2 - x)) := mul_nonneg (by linarith) M0
  have P1 : (a + N) / (a + 2 * N + 1) * (f2L a b x + 1 + N * (2 - x)) ≤ 2 ^ 522 := (mul_le_of_le_one_left M0 G1).trans M2
  obtain ⟨g5, e9⟩ := Re.pr g1 g4 e5 e8' (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by simp)
      (by rw [abs_of_nonneg P0]; exact P1.trans (by norm_num))
  have Q0 : 0 ≤ (N : ℝ) + N * r := by have := mul_nonneg (show (0 : ℝ) ≤ N by linarith) (show 0 ≤ 1 + r by linarith); linarith
  have Q1 : (N : ℝ) + N * r ≤ 54 := by have := (abs_le.1 mr).2; linarith
  obtain ⟨g6, e10⟩ := Re.sm (k := 906 / 100) f4 g5 (e4.mono (t := 1 / 2 ^ 598) (by norm_num) le_rfl) (e9.mono (t := 1 / 2 ^ 598) (by norm_num)
      (by simp only [zero_mul, mul_zero, add_zero]; norm_num))
    (by norm_num) (by positivity) (by positivity) (by norm_num) Q0 P0 ((add_le_add Q1 P1).trans (by norm_num))
  have eb : (N : ℝ) + N * r + (a + N) / (a + 2 * N + 1) * (f2L a b x + 1 + N * (2 - x)) = bt a b x N := by rw [hr]; unfold bt f2L; ring
  have hsum : bt a b x N ≤ 2 ^ 523 := by rw [← eb]; exact (add_le_add Q1 P1).trans (by norm_num)
  have hpos := f2bt_pos h.H N
  rw [eb] at e10
  have as : |σ| ≤ 1 := by rw [abs_of_pos σp]; exact h.s1
  have s3 := mul_le_mul_of_nonneg_left as (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 40) * (1 / 2 ^ 598 + 1 / 2 ^ 598) + 1 / 2 ^ 1075 by positivity)
  obtain ⟨g7, e11⟩ := Re.pr g6 h.fis e10 (by rw [h.vis]; exact Re.ex σ) (by norm_num) (by norm_num) le_rfl (by norm_num) (by positivity) le_rfl
    (by simp only [zero_mul, mul_zero, add_zero]; exact s3.trans (by norm_num))
    (by rw [abs_of_nonneg (mul_nonneg hpos.le σp.le)]; exact ((mul_le_of_le_one_right hpos.le h.s1).trans hsum).trans (by norm_num))
  rw [mul_comm (bt a b x N)] at e11
  refine ⟨g7, (e11.ab (m := 1 / 16) (by rw [abs_of_nonneg (mul_nonneg σp.le hpos.le)]; exact h.lo N) ?_).mono (by norm_num) le_rfl⟩
  simp only [zero_mul, mul_zero, add_zero]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left s3 (by positivity)) _).trans (by norm_num)

end Mathri.Special.BetaincReg.F64
