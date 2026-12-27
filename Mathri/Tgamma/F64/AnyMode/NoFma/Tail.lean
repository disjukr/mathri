/-
Estrin's scheme on the upper coefficients of a cell of the quick kernel of `tgamma`, in any rounding
mode (`tail`).
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.Steps

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Lgamma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)

set_option exponentiation.threshold 2000

/-! ## The cell -/

/-- `Σ_j B_{4+j} / 64^j`. -/
noncomputable def cellS (B4 B5 B6 B7 B8 B9 B10 B11 B12 : ℝ) : ℝ :=
  B4 + B5 / 64 + B6 / 64 ^ 2 + B7 / 64 ^ 3 + B8 / 64 ^ 4 + B9 / 64 ^ 5 + B10 / 64 ^ 6 + B11 / 64 ^ 7 +
    B12 / 64 ^ 8

/-- Estrin's scheme on the upper coefficients. -/
theorem tail (m : Mode) {z c4 c5 c6 c7 c8 c9 c10 c11 c12 : Binary64}
    {B4 B5 B6 B7 B8 B9 B10 B11 B12 : ℝ} (fz : Fin64 z) (hz : |val z| ≤ 1 / 64)
    (f4 : Fin64 c4 ∧ |val c4| ≤ B4) (f5 : Fin64 c5 ∧ |val c5| ≤ B5) (f6 : Fin64 c6 ∧ |val c6| ≤ B6)
    (f7 : Fin64 c7 ∧ |val c7| ≤ B7) (f8 : Fin64 c8 ∧ |val c8| ≤ B8) (f9 : Fin64 c9 ∧ |val c9| ≤ B9)
    (f10 : Fin64 c10 ∧ |val c10| ≤ B10) (f11 : Fin64 c11 ∧ |val c11| ≤ B11)
    (f12 : Fin64 c12 ∧ |val c12| ≤ B12)
    (hS : B4 + B5 + B6 + B7 + B8 + B9 + B10 + B11 + B12 ≤ 2 ^ 20) :
    let z2 := ExecFloat.Binary.mul z z m
    let z4 := ExecFloat.Binary.mul z2 z2 m
    let q := maM m false
      (maM m false c12 z4 (maM m false (maM m false c11 z c10) z2 (maM m false c9 z c8))) z4
      (maM m false (maM m false c7 z c6) z2 (maM m false c5 z c4))
    let Q := val c4 + val z * (val c5 + val z * (val c6 + val z * (val c7 + val z * (val c8 +
      val z * (val c9 + val z * (val c10 + val z * (val c11 + val z * val c12)))))))
    Fin64 q ∧ |val q - Q| ≤ (13 / 2 * cellS B4 B5 B6 B7 B8 B9 B10 B11 B12 +
      6 * cellS 0 0 0 0 B8 B9 B10 B11 B12) / 2 ^ 52 + 1 / 2 ^ 700 ∧
      |Q| ≤ cellS B4 B5 B6 B7 B8 B9 B10 B11 B12 := by
  intro z2 z4 q Q
  have b4 : 0 ≤ B4 := (abs_nonneg _).trans f4.2
  have b5 : 0 ≤ B5 := (abs_nonneg _).trans f5.2
  have b6 : 0 ≤ B6 := (abs_nonneg _).trans f6.2
  have b7 : 0 ≤ B7 := (abs_nonneg _).trans f7.2
  have b8 : 0 ≤ B8 := (abs_nonneg _).trans f8.2
  have b9 : 0 ≤ B9 := (abs_nonneg _).trans f9.2
  have b10 : 0 ≤ B10 := (abs_nonneg _).trans f10.2
  have b11 : 0 ≤ B11 := (abs_nonneg _).trans f11.2
  have b12 : 0 ≤ B12 := (abs_nonneg _).trans f12.2
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have e0 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have big : (1 : ℝ) ≤ 2 ^ 64 := by norm_num
  -- the powers
  have zz : |val z * val z| ≤ 1 / 4096 := by
    rw [abs_mul]; exact (mul_le_mul hz hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨g2, e2, -⟩ := rm_mul m fz fz hz hz (by norm_num)
  have w2 : |val z2 - val z * val z| ≤ 1 / 4096 / 2 ^ 52 + 1 / 2 ^ 1000 := by
    rw [u0] at e2
    refine e2.trans (add_le_add ?_ e0)
    have := mul_le_mul_of_nonneg_left zz (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    exact this.trans (le_of_eq (by ring))
  have v2 : |val z2| ≤ 1 / 4000 := by
    have := abs_le_of_sub w2
    have n : (1 : ℝ) / 4096 / 2 ^ 52 + 1 / 2 ^ 1000 + 1 / 4096 ≤ 1 / 4000 := by norm_num
    linarith only [this, zz, n]
  obtain ⟨g4, e4, -⟩ := rm_mul m g2 g2 v2 v2 (by norm_num)
  have z40 : |val z * val z * (val z * val z)| ≤ 1 / 4096 / 4096 := by
    rw [abs_mul]; exact (mul_le_mul zz zz (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  have w4 : |val z4 - val z * val z * (val z * val z)| ≤ 31 / 10 * (1 / 4096 / 4096) / 2 ^ 52 + 1 / 2 ^ 900 := by
    rw [u0] at e4
    have d : |val z2 * val z2 - val z * val z * (val z * val z)| ≤
        (1 / 4096 / 2 ^ 52 + 1 / 2 ^ 1000) * (1 / 4000 + 1 / 4096) := by
      rw [show val z2 * val z2 - val z * val z * (val z * val z) =
        (val z2 - val z * val z) * (val z2 + val z * val z) by ring, abs_mul]
      exact mul_le_mul w2 ((abs_add_le _ _).trans (add_le_add v2 zz)) (abs_nonneg _) (by positivity)
    have h1 : |val z2 * val z2| ≤ 1 / 4096 / 4096 + (1 / 4096 / 2 ^ 52 + 1 / 2 ^ 1000) * (1 / 4000 + 1 / 4096) := by
      have := abs_le_of_sub d; linarith only [this, z40]
    have h2 := e4.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)) e0)
    have t := abs_sub_le (val z4) (val z2 * val z2) (val z * val z * (val z * val z))
    refine t.trans ((add_le_add h2 d).trans ?_)
    norm_num
  -- level 1
  have l1 : ∀ {hi lo : Binary64} {H L : ℝ}, (Fin64 hi ∧ |val hi| ≤ H) → (Fin64 lo ∧ |val lo| ≤ L) →
      H ≤ 2 ^ 20 → L ≤ 2 ^ 20 → Fin64 (maM m false hi z lo) ∧
      |val (maM m false hi z lo) - (val hi * val z + val lo)| ≤
        (2001 / 1000 * (H * (1 / 64)) + L) / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val hi * val z + val lo| ≤ H * (1 / 64) + L := by
    intro hi lo H L fh fl hH hL
    have zero : ∀ x : ℝ, |x - x| ≤ 0 := fun x => by rw [sub_self, abs_zero]
    obtain ⟨f, e, k⟩ := node m (Ma := H) (Mw := 1 / 64) (Mb := L) (ea := 0) (ew := 0) (eb := 0)
      fh.1 fz fl.1 fh.2 hz fl.2 (zero _) (zero _) (zero _) (by norm_num) (by norm_num)
      (by norm_num) (hH.trans (by norm_num)) (by norm_num) (hL.trans (by norm_num))
    refine ⟨f, e.trans (le_of_eq (by ring)), k⟩
  have le20 : ∀ x : ℝ, x ≤ B4 + B5 + B6 + B7 + B8 + B9 + B10 + B11 + B12 → x ≤ 2 ^ 20 :=
    fun x h => h.trans hS
  obtain ⟨g54, e54, k54⟩ := l1 f5 f4 (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
    (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
  obtain ⟨g76, e76, k76⟩ := l1 f7 f6 (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
    (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
  obtain ⟨g98, e98, k98⟩ := l1 f9 f8 (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
    (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
  obtain ⟨gba, eba, kba⟩ := l1 f11 f10 (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
    (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
  have S20 : ∀ x : ℝ, x ≤ B4 + B5 + B6 + B7 + B8 + B9 + B10 + B11 + B12 → x ≤ 2 ^ 29 :=
    fun x h => (le20 x h).trans (by norm_num)
  have tiny : ∀ x : ℝ, x ≤ 2 ^ 22 → x / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 := by
    intro x h
    have := div_le_div_of_nonneg_right h (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
    exact (add_le_add this le_rfl).trans (by norm_num)
  have bnd : ∀ H L : ℝ, 0 ≤ H → 0 ≤ L → H ≤ 2 ^ 20 → L ≤ 2 ^ 20 →
      (2001 / 1000 * (H * (1 / 64)) + L) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 := by
    intro H L H0 L0 h1 h2
    refine tiny _ ?_
    have : (2001 : ℝ) / 1000 * (2 ^ 20 * (1 / 64)) + 2 ^ 20 ≤ 2 ^ 22 := by norm_num
    linarith only [this, h1, h2]
  -- level 2
  obtain ⟨gm, em, km⟩ := node m (A := val c11 * val z + val c10) (W := val z * val z)
    (B := val c9 * val z + val c8) gba g2 g98 kba zz k98 eba w2 e98
    (bnd _ _ b11 b10 (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
      (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12])))
    (by norm_num)
    (bnd _ _ b9 b8 (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
      (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12])))
    (S20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12])) (by norm_num)
    (S20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
  obtain ⟨gl, el, kl⟩ := node m (A := val c7 * val z + val c6) (W := val z * val z)
    (B := val c5 * val z + val c4) g76 g2 g54 k76 zz k54 e76 w2 e54
    (bnd _ _ b7 b6 (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
      (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12])))
    (by norm_num)
    (bnd _ _ b5 b4 (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
      (le20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12])))
    (S20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12])) (by norm_num)
    (S20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]))
  -- the upper half
  have c12u : B12 ≤ 2 ^ 29 := S20 _ (by linarith only [b4, b5, b6, b7, b8, b9, b10, b11])
  have zero : ∀ x : ℝ, |x - x| ≤ 0 := fun x => by rw [sub_self, abs_zero]
  have em1 := em.trans (show _ ≤ (51 / 10 * (B11 / 64 + B10) / 64 ^ 2 + 31 / 10 * (B9 / 64 + B8)) / 2 ^ 52 +
      1 / 2 ^ 900 by
    ring_nf; linarith only [b8, b9, b10, b11])
  have el1 := el.trans (show _ ≤ (51 / 10 * (B7 / 64 + B6) / 64 ^ 2 + 31 / 10 * (B5 / 64 + B4)) / 2 ^ 52 +
      1 / 2 ^ 900 by
    ring_nf; linarith only [b4, b5, b6, b7])
  set Pm := (val c11 * val z + val c10) * (val z * val z) + (val c9 * val z + val c8) with hPm
  set Pl := (val c7 * val z + val c6) * (val z * val z) + (val c5 * val z + val c4) with hPl
  have km1 : |Pm| ≤ (B11 / 64 + B10) / 64 ^ 2 + (B9 / 64 + B8) := km.trans (le_of_eq (by ring))
  have kl1 : |Pl| ≤ (B7 / 64 + B6) / 64 ^ 2 + (B5 / 64 + B4) := kl.trans (le_of_eq (by ring))
  have small : ∀ x : ℝ, x ≤ 2 ^ 24 → x / 2 ^ 52 + 1 / 2 ^ 900 ≤ 1 := by
    intro x h
    have := div_le_div_of_nonneg_right h (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
    exact (add_le_add this le_rfl).trans (by norm_num)
  have e81 : (81 : ℝ) / 10 * (2 ^ 20 / 64 + 2 ^ 20) / 64 ^ 2 + 5 * (2 ^ 20 / 64 + 2 ^ 20) ≤ 2 ^ 24 := by
    norm_num
  have h20 : ∀ x : ℝ, x ∈ [B4, B5, B6, B7, B8, B9, B10, B11, B12] → x ≤ 2 ^ 20 := by
    intro x hx
    refine le20 x ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h | h <;>
      linarith only [h, b4, b5, b6, b7, b8, b9, b10, b11, b12]
  have emu : (51 / 10 * (B11 / 64 + B10) / 64 ^ 2 + 31 / 10 * (B9 / 64 + B8)) / 2 ^ 52 + 1 / 2 ^ 900 ≤ 1 :=
    small _ (by linarith only [e81, h20 B11 (by simp), h20 B10 (by simp), h20 B9 (by simp), h20 B8 (by simp)])
  have elu : (51 / 10 * (B7 / 64 + B6) / 64 ^ 2 + 31 / 10 * (B5 / 64 + B4)) / 2 ^ 52 + 1 / 2 ^ 900 ≤ 1 :=
    small _ (by linarith only [e81, h20 B7 (by simp), h20 B6 (by simp), h20 B5 (by simp), h20 B4 (by simp)])
  have z40' : |val z * val z * (val z * val z)| ≤ 1 / 64 ^ 4 := z40.trans (le_of_eq (by norm_num))
  have w41 : 31 / 10 * (1 / 4096 / 4096) / 2 ^ 52 + 1 / 2 ^ 900 ≤ (1 : ℝ) := by norm_num
  obtain ⟨gu, eu, ku⟩ := node m (A := val c12) (W := val z * val z * (val z * val z)) (B := Pm)
    (Ma := B12) (ea := 0) f12.1 g4 gm f12.2 z40' km1 (zero _) w4 em1 (by norm_num) w41 emu c12u (by norm_num)
    (le_trans (by linarith only [h20 B11 (by simp), h20 B10 (by simp), h20 B9 (by simp), h20 B8 (by simp)])
      (show ((2 : ℝ) ^ 20 / 64 + 2 ^ 20) / 64 ^ 2 + (2 ^ 20 / 64 + 2 ^ 20) ≤ 2 ^ 29 by norm_num))
  have eu1 := eu.trans (show _ ≤ (62 / 10 * (B12 / 64 ^ 4) + 63 / 10 * ((B11 / 64 + B10) / 64 ^ 2) +
      43 / 10 * (B9 / 64 + B8)) / 2 ^ 52 + 1 / 2 ^ 800 by
    ring_nf; linarith only [b8, b9, b10, b11, b12])
  set Pu := val c12 * (val z * val z * (val z * val z)) + Pm with hPu
  have ku1 : |Pu| ≤ B12 / 64 ^ 4 + ((B11 / 64 + B10) / 64 ^ 2 + (B9 / 64 + B8)) :=
    ku.trans (le_of_eq (by ring))
  have euu : (62 / 10 * (B12 / 64 ^ 4) + 63 / 10 * ((B11 / 64 + B10) / 64 ^ 2) +
      43 / 10 * (B9 / 64 + B8)) / 2 ^ 52 + 1 / 2 ^ 800 ≤ 1 := by
    have h := div_le_div_of_nonneg_right (show 62 / 10 * (B12 / 64 ^ 4) + 63 / 10 * ((B11 / 64 + B10) / 64 ^ 2) +
        43 / 10 * (B9 / 64 + B8) ≤ 2 ^ 24 by
      have n : 62 / 10 * ((2 : ℝ) ^ 20 / 64 ^ 4) + 63 / 10 * ((2 ^ 20 / 64 + 2 ^ 20) / 64 ^ 2) +
          43 / 10 * (2 ^ 20 / 64 + 2 ^ 20) ≤ 2 ^ 24 := by norm_num
      linarith only [n, h20 B12 (by simp), h20 B11 (by simp), h20 B10 (by simp), h20 B9 (by simp),
        h20 B8 (by simp)]) (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
    exact (add_le_add h le_rfl).trans (by norm_num)
  have big1 : B12 / 64 ^ 4 + ((B11 / 64 + B10) / 64 ^ 2 + (B9 / 64 + B8)) ≤ 2 ^ 29 := by
    have n : (2 : ℝ) ^ 20 / 64 ^ 4 + ((2 ^ 20 / 64 + 2 ^ 20) / 64 ^ 2 + (2 ^ 20 / 64 + 2 ^ 20)) ≤
      2 ^ 29 := by norm_num
    linarith only [n, h20 B12 (by simp), h20 B11 (by simp), h20 B10 (by simp), h20 B9 (by simp),
      h20 B8 (by simp)]
  have big2 : (B7 / 64 + B6) / 64 ^ 2 + (B5 / 64 + B4) ≤ 2 ^ 29 := by
    have n : ((2 : ℝ) ^ 20 / 64 + 2 ^ 20) / 64 ^ 2 + (2 ^ 20 / 64 + 2 ^ 20) ≤ 2 ^ 29 := by norm_num
    linarith only [n, h20 B7 (by simp), h20 B6 (by simp), h20 B5 (by simp), h20 B4 (by simp)]
  obtain ⟨gq, eqq, kq⟩ := node m (A := Pu) (W := val z * val z * (val z * val z)) (B := Pl)
    gu g4 gl ku1 z40' kl1 eu1 w4 el1 euu w41 elu big1 (by norm_num) big2
  have eQ : Pu * (val z * val z * (val z * val z)) + Pl = Q := by
    rw [hPu, hPm, hPl]; simp only [Q]; ring
  rw [eQ] at eqq kq
  refine ⟨gq, eqq.trans ?_, kq.trans ?_⟩
  · unfold cellS
    ring_nf; linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]
  · unfold cellS
    ring_nf; linarith only [b4, b5, b6, b7, b8, b9, b10, b11, b12]

end Mathri.Tgamma.F64.AnyMode.NoFma
