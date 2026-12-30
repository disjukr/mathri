/-
`α_n·is²` in doubles, for two parameters of at least 8 (`f2A_re`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2F
import Mathri.Special.BetaincReg.F64.Frac1D
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

variable {c : F2C} {a b x w s σ : ℝ}

/-- What the cancellation in `a - L` costs. -/
theorem f2LG (h : F2In a b x w) {N : ℕ} (h1 : 1 ≤ N) :
    f2L a b x / (a + 2 * N + 1) * ((a + N) / (a + 2 * N + 1)) * ((N + 1) * |b - (N + 1)| * x) ≤ 1 / 4 * (bt a b x N * bt a b x (N + 1 : ℕ)) := by
  have L0 := h.L0
  have t0 := f2bt_ge h (n := N) le_rfl
  have t1 := f2bt_ge h (n := N + 1) le_rfl
  obtain ⟨a8, b8, x0, x1, -, -, -⟩ := h
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast h1
  push_cast at t1 ⊢
  have d0 : 0 < a + 2 * N + 1 := by linarith
  have d1 : 0 < a + 2 * (N + 1) + 1 := by linarith
  have G0 : 0 ≤ (a + N) / (a + 2 * N + 1) := div_nonneg (by linarith) d0.le
  have G1 : 0 ≤ (a + (N + 1)) / (a + 2 * (N + 1) + 1) := div_nonneg (by linarith) d1.le
  have bx : b * x ≤ a := by unfold f2L at L0; have := mul_pos (show 0 < a by linarith) x0; linarith
  have key : |b - (N + 1)| * x / (a + 2 * N + 1) ≤ (a + (N + 1)) / (a + 2 * (N + 1) + 1) := by
    rw [div_le_div_iff₀ d0 d1]
    rcases le_total ((N : ℝ) + 1) b with q | q
    · rw [abs_of_nonneg (sub_nonneg.2 q)]
      have e : (b - (N + 1)) * x ≤ a := by have := mul_nonneg (show (0 : ℝ) ≤ N + 1 by linarith) x0.le; linarith
      refine (mul_le_mul_of_nonneg_right e d1.le).trans ?_
      have := mul_nonneg (show 0 ≤ a by linarith) (show (0 : ℝ) ≤ N - 1 by linarith)
      have := mul_nonneg (show (0 : ℝ) ≤ N by linarith) (show (0 : ℝ) ≤ N by linarith)
      linarith
    · rw [abs_of_nonpos (sub_nonpos.2 q)]
      have e : -(b - (N + 1)) * x ≤ N + 1 := (mul_le_of_le_one_right (by linarith) x1.le).trans (by linarith)
      refine (mul_le_mul_of_nonneg_right e d1.le).trans ?_
      have := mul_nonneg (show 0 ≤ a - 8 by linarith) (show (0 : ℝ) ≤ a + 2 * N + 1 by linarith)
      linarith
  have m0 : 0 ≤ 2 * (N : ℝ) + 1 + f2L a b x := by linarith
  have m1 : 0 ≤ 2 * ((N : ℝ) + 1) + 1 + f2L a b x := by linarith
  have P := mul_le_mul t0 t1 (mul_nonneg G1 m1) ((mul_nonneg G0 m0).trans t0)
  have q := mul_le_mul_of_nonneg_left key (mul_nonneg (mul_nonneg L0 G0) (show (0 : ℝ) ≤ N + 1 by linarith))
  have r : f2L a b x * (N + 1) * 4 ≤ (2 * (N : ℝ) + 1 + f2L a b x) * (2 * ((N : ℝ) + 1) + 1 + f2L a b x) := by
    have := mul_nonneg (show (0 : ℝ) ≤ N by linarith) (show (0 : ℝ) ≤ N by linarith)
    have := mul_nonneg L0 L0
    linarith
  have r' := mul_le_mul_of_nonneg_left r (mul_nonneg G0 G1)
  refine le_trans (le_of_eq ?_) (q.trans (le_trans ?_ (mul_le_mul_of_nonneg_left P (show (0 : ℝ) ≤ 1 / 4 by norm_num))))
  · ring
  · linarith

/-- `n·x + (a - L)`, scaled. -/
private theorem mxs (β : Bool) (h : F2D c a b x w s σ) {k : Binary64} {N : ℕ} (hN : N ≤ 27) (fk : Fin64 k) (vk : val k = N) :
    Fin64 (pFm β k c.Xe c.rx) ∧ Re (304 / 100) (102 / 100 / 2 ^ 53 * (f2L a b x * s) + 1 / 2 ^ 1060) (val (pFm β k c.Xe c.rx)) ((a + b + N) * x * s) := by
  obtain ⟨sp, -⟩ := h.sp
  have a8 := h.H.a8
  have b8 := h.H.b8
  have x0 := h.H.x0
  have L0 := h.H.L0
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have n27 : (N : ℝ) ≤ 27 := by exact_mod_cast hN
  have xs : 0 < x * s := mul_pos x0 sp
  have xs1 : x * s ≤ 1 := (mul_le_of_le_one_left sp.le h.H.x1.le).trans h.hs.pos.2
  have eX : |val c.Xe - x * s| ≤ 101 / 100 / 2 ^ 53 * |x * s| + 1 / 2 ^ 1074 := h.eXe
  rw [abs_of_pos xs] at eX
  have er := h.erx
  have R0 : 0 ≤ (a + b) * x * s := mul_nonneg (mul_nonneg (by linarith) x0.le) sp.le
  have Ls : 0 ≤ f2L a b x * s := mul_nonneg L0 sp.le
  have RL : f2L a b x * s + (a + b) * x * s ≤ 2 ^ 624 := by have := h.a1; unfold f2L; linarith
  have P0 : 0 ≤ N * (x * s) := mul_nonneg n0 xs.le
  have P1 : N * (x * s) ≤ 27 := (mul_le_mul n27 xs1 xs.le (by norm_num)).trans (by norm_num)
  have e1 : |N * val c.Xe - N * (x * s)| ≤ 101 / 100 / 2 ^ 53 * (N * (x * s)) + 1 / 2 ^ 1069 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg n0]
    refine (mul_le_mul_of_nonneg_left eX n0).trans ?_
    have : (N : ℝ) * (1 / 2 ^ 1074) ≤ 27 * (1 / 2 ^ 1074) := mul_le_mul_of_nonneg_right n27 (by positivity)
    have : (27 : ℝ) * (1 / 2 ^ 1074) ≤ 1 / 2 ^ 1069 := by norm_num
    linarith
  have a1 := abs_add_le (N * val c.Xe - N * (x * s)) (N * (x * s))
  rw [sub_add_cancel, abs_of_nonneg P0] at a1
  have a2 := abs_add_le (val c.rx - (a + b) * x * s) ((a + b) * x * s)
  rw [sub_add_cancel, abs_of_nonneg R0] at a2
  have tη : (1 : ℝ) / 2 ^ 1069 ≤ 1 := by norm_num
  have big : (2 : ℝ) ^ 624 * 4 + 100 ≤ 2 ^ 990 := by norm_num
  have pB : (0 : ℝ) ≤ 2 ^ 624 := by positivity
  obtain ⟨f, e⟩ := pFm_any β fk h.fXe h.frx (by
      rw [vk]
      generalize (2 : ℝ) ^ 990 = B at *
      generalize (2 : ℝ) ^ 624 = B' at *
      norm_num at e1 tη; linarith) (by
      generalize (2 : ℝ) ^ 990 = B at *
      generalize (2 : ℝ) ^ 624 = B' at *
      norm_num at er; linarith)
  refine ⟨f, ?_⟩
  rw [vk] at e
  have t1 := abs_add_le (N * val c.Xe - N * (x * s)) (val c.rx - (a + b) * x * s)
  have t2 := abs_add_le (N * val c.Xe - N * (x * s) + (val c.rx - (a + b) * x * s)) (N * (x * s) + (a + b) * x * s)
  rw [show N * val c.Xe - N * (x * s) + (val c.rx - (a + b) * x * s) + (N * (x * s) + (a + b) * x * s) = N * val c.Xe + val c.rx by ring,
    abs_of_nonneg (add_nonneg P0 R0)] at t2
  have t3 := abs_add_le (val (pFm β k c.Xe c.rx) - (N * val c.Xe + val c.rx)) (N * val c.Xe - N * (x * s) + (val c.rx - (a + b) * x * s))
  rw [show val (pFm β k c.Xe c.rx) - (N * val c.Xe + val c.rx) + (N * val c.Xe - N * (x * s) + (val c.rx - (a + b) * x * s)) =
    val (pFm β k c.Xe c.rx) - (a + b + N) * x * s by ring] at t3
  unfold Re
  rw [show (a + b + N) * x * s = N * (x * s) + (a + b) * x * s by ring] at t3 ⊢
  rw [abs_of_nonneg (add_nonneg P0 R0)]
  have q1 : (1 : ℝ) / 2 ^ 1069 = 1 / 512 * (1 / 2 ^ 1060) := by norm_num
  have q2 : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 512 * (1 / 2 ^ 1060) := by norm_num
  have q3 : (0 : ℝ) < 1 / 2 ^ 1060 := by positivity
  rw [q1] at e1
  generalize (1 : ℝ) / 2 ^ 1060 = τ at *
  generalize (1 : ℝ) / 2 ^ 1073 = τ' at *
  generalize N * val c.Xe = Y at *
  generalize N * (x * s) = P at *
  generalize (a + b) * x * s = R at *
  generalize f2L a b x * s = L at *
  norm_num at e e1 er ⊢; linarith

/-- `n·(b - n)·x·σ²`. -/
private theorem wn (β : Bool) (h : F2D c a b x w s σ) {k : Binary64} {n : ℕ} (hn : n ≤ 27) (fk : Fin64 k) (vk : val k = n) :
    Fin64 (k * (pFm β (-k) c.e c.bs * c.X * c.is * c.isf)) ∧
      Re (606 / 100) (1 / 2 ^ 660) (val (k * (pFm β (-k) c.e c.bs * c.X * c.is * c.isf))) (n * (b - n) * x * σ ^ 2) ∧ |n * (b - n) * x * σ ^ 2| ≤ 800 := by
  obtain ⟨sp, σp⟩ := h.sp
  have b8 := h.H.b8
  have x0 := h.H.x0
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have n27 : (n : ℝ) ≤ 27 := by exact_mod_cast hn
  obtain ⟨f1, e1⟩ := h.bX β (n := n) (by omega) (neg_fin fk) (by rw [val_neg fk, vk])
  have as : |σ| ≤ 1 := by rw [abs_of_pos σp]; exact h.s1
  have ab : |b - n| ≤ b + 27 := abs_le.2 ⟨by linarith, by linarith⟩
  have m1 : |(b - n) * s * x * σ| ≤ 2 ^ 625 := by
    have q : |(b - n) * s| ≤ 2 ^ 625 := by
      rw [abs_mul, abs_of_pos sp]
      refine (mul_le_mul_of_nonneg_right ab sp.le).trans ?_
      have t1 := mul_le_mul_of_nonneg_left h.hs.pos.2 (show (0 : ℝ) ≤ 27 by norm_num)
      have t : (2 : ℝ) ^ 624 + 27 ≤ 2 ^ 625 := by norm_num
      have := h.b1
      rw [add_mul]; linarith
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) as).trans ((mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_pos x0]; exact h.H.x1.le)).trans q)
  have s1 := mul_le_mul_of_nonneg_left as (show (0 : ℝ) ≤ 1 / 2 ^ 1073 by positivity)
  obtain ⟨f2, e2⟩ := Re.pr f1 h.fis e1 (by rw [h.vis]; exact Re.ex σ) (by norm_num) (by norm_num) le_rfl (by norm_num) (by positivity) le_rfl
    (by simp only [zero_mul, mul_zero, add_zero]; exact s1.trans (by norm_num)) (m1.trans (by norm_num))
  have e2' := e2.mono (show _ ≤ (403 : ℝ) / 100 by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ 1071 by
    simp only [zero_mul, mul_zero, add_zero]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left s1 (by positivity)) _).trans (by norm_num))
  have ev : (b - n) * s * x * σ * (σ / s) = (b - n) * x * σ ^ 2 := by field_simp
  have m2 : |(b - n) * x * σ ^ 2| ≤ 29 := by
    have t1 : n * (x * σ ^ 2) ≤ 27 * 1 := mul_le_mul n27 ((mul_le_of_le_one_left (sq_nonneg _) h.H.x1.le).trans (pow_le_one₀ σp.le h.s1)) (by positivity) (by norm_num)
    have t2 : 0 ≤ n * (x * σ ^ 2) := by positivity
    have t3 : 0 ≤ b * x * σ ^ 2 := by positivity
    have := h.sb
    rw [show (b - n) * x * σ ^ 2 = b * x * σ ^ 2 - n * (x * σ ^ 2) by ring, abs_le]
    constructor <;> linarith
  have is : |σ / s| ≤ 2 ^ 400 := by
    rw [abs_of_pos (div_pos σp sp), div_le_iff₀ sp]
    have := mul_le_mul_of_nonneg_left h.hs.pos.1 (show (0 : ℝ) ≤ 2 ^ 400 by positivity)
    rw [show (2 : ℝ) ^ 400 * (1 / 2 ^ 400) = 1 by norm_num] at this
    exact h.s1.trans this
  have s2 := mul_le_mul_of_nonneg_left is (show (0 : ℝ) ≤ 1 / 2 ^ 1071 by positivity)
  have k1 : (1 : ℝ) / 2 ^ 1071 * 2 ^ 400 = 1 / 2 ^ 671 := by norm_num
  rw [k1] at s2
  obtain ⟨f3, e3⟩ := Re.pr f2 h.fisf e2' (by rw [h.visf]; exact Re.ex _) (by norm_num) (by norm_num) le_rfl (by norm_num) (by positivity) le_rfl
    (by simp only [zero_mul, mul_zero, add_zero]; exact s2.trans (by norm_num)) (by rw [ev]; exact m2.trans (by norm_num))
  rw [ev] at e3
  have e3' := e3.mono (show _ ≤ (504 : ℝ) / 100 by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ 669 by
    simp only [zero_mul, mul_zero, add_zero]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left s2 (by positivity)) _).trans (by norm_num))
  have aN : |(n : ℝ)| ≤ 27 := by rw [abs_of_nonneg n0]; exact n27
  have m3 : |(n : ℝ) * ((b - n) * x * σ ^ 2)| ≤ 800 := by rw [abs_mul]; exact (mul_le_mul aN m2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have s3 := mul_le_mul_of_nonneg_left aN (show (0 : ℝ) ≤ 1 / 2 ^ 669 by positivity)
  obtain ⟨f4, e4⟩ := Re.pr fk f3 (by rw [vk]; exact Re.ex _) e3' le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl (by positivity)
    (by simp only [zero_mul, zero_add, add_zero]; exact s3.trans (by norm_num)) (m3.trans (by norm_num))
  have e : (n : ℝ) * ((b - n) * x * σ ^ 2) = n * (b - n) * x * σ ^ 2 := by ring
  rw [e] at e4 m3
  refine ⟨f4, e4.mono (by norm_num) ?_, m3⟩
  simp only [zero_mul, zero_add, add_zero]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left s3 (by positivity)) _).trans (by norm_num)

/-- **`α_n·σ²` in doubles.** -/
theorem f2A_re (β : Bool) (h : F2D c a b x w s σ) {k iv : Binary64} {N : ℕ} (h1 : 1 ≤ N) (hN : N ≤ 26) (fk : Fin64 k) (vk : val k = (N + 1 : ℕ))
    (fi : Fin64 iv) (ei : Re (201 / 100) 0 (val iv) (((a + (2 * N + 1 : ℕ)) * s)⁻¹)) :
    Fin64 (f2A β c k iv) ∧ |val (f2A β c k iv) - σ ^ 2 * al a b x (N + 1 : ℕ)| ≤
      1 / 2 ^ 53 * (182 / 10 * |σ ^ 2 * al a b x (N + 1 : ℕ)| + 27 / 100 * ((σ * bt a b x N) * (σ * bt a b x (N + 1 : ℕ)))) := by
  obtain ⟨sp, σp⟩ := h.sp
  have a8 := h.H.a8
  have b8 := h.H.b8
  have x0 := h.H.x0
  have L0 := h.H.L0
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have d0 : 0 < a + 2 * N + 1 := by linarith
  obtain ⟨⟨fK, vK⟩, -⟩ := f2ints (by omega) h1 fk vk
  obtain ⟨g1, eq, G0, G1⟩ := h.q β (n := N) (by omega) fK vK fi ei
  obtain ⟨g2, em⟩ := mxs β h (N := N) (by omega) fK vK
  obtain ⟨g3, ew, mw⟩ := wn β h (n := N + 1) (by omega) fk vk
  have ec : (a + (2 * N + 1 : ℕ)) * s = (a + 2 * N + 1) * s := by push_cast; ring
  rw [ec] at ei
  have p0 : 0 < (a + 2 * N + 1) * s := mul_pos d0 sp
  have iu : ((a + 2 * N + 1) * s)⁻¹ ≤ 2 ^ 400 := by
    have p : 1 / 2 ^ 400 ≤ (a + 2 * N + 1) * s := h.hs.pos.1.trans (le_mul_of_one_le_left sp.le (by linarith))
    have := inv_anti₀ (by positivity) p
    rwa [one_div, inv_inv] at this
  -- `m = (a + b + n)·x/(a + 2n + 1)`, `l = L/(a + 2n + 1)`
  obtain ⟨m, hm⟩ : ∃ m, m = (a + b + N) * x / (a + 2 * N + 1) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = f2L a b x / (a + 2 * N + 1) := ⟨_, rfl⟩
  have e1 : (a + b + N) * x * s * ((a + 2 * N + 1) * s)⁻¹ = m := by rw [hm]; field_simp
  have e2 : f2L a b x * s * ((a + 2 * N + 1) * s)⁻¹ = l := by rw [hl]; field_simp
  have m0 : 0 ≤ m := by rw [hm]; exact div_nonneg (mul_nonneg (by linarith) x0.le) d0.le
  have m1 : m ≤ 1 := by
    rw [hm, div_le_one d0]
    have := mul_le_mul_of_nonneg_left h.H.x1.le n0
    unfold f2L at L0; linarith
  have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg L0 d0.le
  have l1 : l ≤ 1 := by
    rw [hl, div_le_one d0]
    have := mul_nonneg (show 0 ≤ a + b by linarith) x0.le
    unfold f2L; linarith
  have am : |m| ≤ 1 := by rw [abs_of_nonneg m0]; exact m1
  have s1 : (102 / 100 / 2 ^ 53 * (f2L a b x * s) + 1 / 2 ^ 1060) * |((a + 2 * N + 1) * s)⁻¹| ≤ 102 / 100 / 2 ^ 53 * l + 1 / 2 ^ 660 := by
    rw [abs_of_pos (inv_pos.2 p0), add_mul, mul_assoc, e2]
    refine add_le_add_right ((mul_le_mul_of_nonneg_left iu (by positivity)).trans (by norm_num)) _
  obtain ⟨g4, e3⟩ := Re.pr g2 fi em ei (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by have := mul_nonneg L0 sp.le; positivity) le_rfl
    (by simp only [zero_mul, mul_zero, add_zero]; refine s1.trans ?_; norm_num; linarith) (by rw [e1]; exact am.trans (by norm_num))
  rw [e1] at e3
  have e3' := e3.mono (show _ ≤ (606 : ℝ) / 100 by norm_num) (show _ ≤ (103 : ℝ) / 100 / 2 ^ 53 * l + 1 / 2 ^ 658 by
    simp only [zero_mul, mul_zero, add_zero]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left s1 (by positivity)) _).trans ?_
    have q1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 660 := by norm_num
    have q2 : (1 : ℝ) / 2 ^ 658 = 4 * (1 / 2 ^ 660) := by norm_num
    have q3 : (0 : ℝ) < 1 / 2 ^ 660 := by positivity
    rw [q2]
    generalize (1 : ℝ) / 2 ^ 660 = τ at *
    generalize (1 : ℝ) / 2 ^ 1075 = η at *
    norm_num at l0 ⊢; linarith)
  obtain ⟨G, hG⟩ : ∃ G, G = (a + N) / (a + 2 * N + 1) := ⟨_, rfl⟩
  rw [← hG] at eq G0 G1
  have aG : |G| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; exact G1
  have mG : |G * m| ≤ 1 := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) aG).trans am
  have u0 : (0 : ℝ) ≤ 103 / 100 / 2 ^ 53 * l + 1 / 2 ^ 658 := by positivity
  have s2 : (103 / 100 / 2 ^ 53 * l + 1 / 2 ^ 658) * |G| ≤ 103 / 100 / 2 ^ 53 * (l * G) + 1 / 2 ^ 658 := by
    rw [abs_of_nonneg (by linarith), add_mul, mul_assoc]
    exact add_le_add_right (mul_le_of_le_one_right (by positivity) G1) _
  have lG0 : 0 ≤ l * G := mul_nonneg l0 (by linarith)
  have lG1 : l * G ≤ 1 := (mul_le_of_le_one_left (by linarith) l1).trans G1
  obtain ⟨g5, e4⟩ := Re.pr g1 g4 eq e3' (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl u0
    (by simp only [zero_mul, zero_add, add_zero]; refine s2.trans ?_; norm_num; linarith) (mG.trans (by norm_num))
  have e4' := e4.mono (show _ ≤ (1109 : ℝ) / 100 by norm_num) (show _ ≤ (104 : ℝ) / 100 / 2 ^ 53 * (l * G) + 1 / 2 ^ 656 by
    simp only [zero_mul, zero_add, add_zero]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left s2 (by positivity)) _).trans ?_
    have q1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 658 := by norm_num
    have q2 : (1 : ℝ) / 2 ^ 656 = 4 * (1 / 2 ^ 658) := by norm_num
    have q3 : (0 : ℝ) < 1 / 2 ^ 658 := by positivity
    rw [q2]
    generalize (1 : ℝ) / 2 ^ 658 = τ at *
    generalize (1 : ℝ) / 2 ^ 1075 = η at *
    generalize l * G = Q at *
    norm_num at lG0 ⊢; linarith)
  obtain ⟨W, hW⟩ : ∃ W, W = ((N + 1 : ℕ) : ℝ) * (b - (N + 1 : ℕ)) * x * σ ^ 2 := ⟨_, rfl⟩
  rw [← hW] at ew mw
  have v0 : (0 : ℝ) ≤ 104 / 100 / 2 ^ 53 * (l * G) + 1 / 2 ^ 656 := by positivity
  have s3 : (104 / 100 / 2 ^ 53 * (l * G) + 1 / 2 ^ 656) * |W| + 1 / 2 ^ 660 * |G * m| + (104 / 100 / 2 ^ 53 * (l * G) + 1 / 2 ^ 656) * (1 / 2 ^ 660) ≤
      104 / 100 / 2 ^ 53 * (l * G * |W|) + 1 / 2 ^ 640 := by
    have r1 : (1 : ℝ) / 2 ^ 656 * |W| ≤ 1 / 2 ^ 656 * 800 := mul_le_mul_of_nonneg_left mw (by positivity)
    have r2 : (1 : ℝ) / 2 ^ 660 * |G * m| ≤ 1 / 2 ^ 660 * 1 := mul_le_mul_of_nonneg_left mG (by positivity)
    have r3 : (104 / 100 / 2 ^ 53 * (l * G) + 1 / 2 ^ 656) * (1 / 2 ^ 660) ≤ 2 * (1 / 2 ^ 660) := mul_le_mul_of_nonneg_right (by norm_num; linarith) (by positivity)
    have r4 : (1 : ℝ) / 2 ^ 656 * 800 + 1 / 2 ^ 660 * 1 + 2 * (1 / 2 ^ 660) ≤ 1 / 2 ^ 640 := by norm_num
    rw [add_mul, mul_assoc]; linarith
  have lW : l * G * |W| ≤ 800 := (mul_le_of_le_one_left (abs_nonneg _) lG1).trans mw
  have lW0 : 0 ≤ l * G * |W| := mul_nonneg lG0 (abs_nonneg _)
  obtain ⟨g6, e5⟩ := Re.pr g5 g3 e4' ew (by norm_num) (by norm_num) (by norm_num) (by norm_num) v0 (by positivity)
    (s3.trans (by norm_num; linarith)) (by rw [abs_mul]; exact (mul_le_mul mG mw (abs_nonneg _) zero_le_one).trans (by norm_num))
  have ea : G * m * W = σ ^ 2 * al a b x (N + 1 : ℕ) := by
    have : a + 2 * ((N : ℝ) + 1) - 1 = a + 2 * N + 1 := by ring
    rw [hG, hm, hW]; unfold al; push_cast; rw [this]; field_simp; ring
  rw [ea] at e5
  refine ⟨g6, e5.trans ?_⟩
  have key : l * G * |W| ≤ 1 / 4 * ((σ * bt a b x N) * (σ * bt a b x (N + 1 : ℕ))) := by
    have := mul_le_mul_of_nonneg_right (f2LG h.H h1) (sq_nonneg σ)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    rw [hl, hG, hW, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos x0, abs_of_nonneg (sq_nonneg σ)]
    push_cast; ring
  have low : 1 / 256 ≤ (σ * bt a b x N) * (σ * bt a b x (N + 1 : ℕ)) := le_trans (by norm_num) (mul_le_mul (h.lo N) (h.lo (N + 1)) (by norm_num)
      ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (h.lo N)))
  have s4 := mul_le_mul_of_nonneg_left s3 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 40 by positivity)
  refine (add_le_add_right (add_le_add_left s4 _) _).trans ?_
  have q1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 := by norm_num
  have q2 : (1 : ℝ) / 2 ^ 640 ≤ 1 / 2 ^ 100 := by norm_num
  have A0 := abs_nonneg (σ ^ 2 * al a b x (N + 1 : ℕ))
  generalize (1 : ℝ) / 2 ^ 640 = τ at *
  generalize (1 : ℝ) / 2 ^ 1075 = η at *
  generalize |σ ^ 2 * al a b x (N + 1 : ℕ)| = A at *
  generalize (σ * bt a b x N) * (σ * bt a b x (N + 1 : ℕ)) = B at *
  generalize l * G * |W| = Q at *
  norm_num at key low q1 q2 ⊢; linarith

end Mathri.Special.BetaincReg.F64
