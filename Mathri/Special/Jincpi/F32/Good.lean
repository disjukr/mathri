/-
The data of `j1f` are good for the binary32 `jincpi` (`Good`): the certificates together.
-/
module

public import Mathri.Special.Jincpi.F32.Spec
public import Mathri.Special.BesselJ.F32.Data
import Mathri.Special.BesselJ.F32.CData
import Mathri.Special.BesselJ.F32.Cert.Asy1
import Mathri.Special.Jincpi.F32.Cert.Row
import Mathri.Special.Jincpi.F32.Cert.Dist
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Jincpi.F32

open Mathri.Special.BesselJ Mathri.Special.BesselJ.F32 FloatLib.Floats

private theorem A_ok : |2 ^ 140 * Real.pi - (Cert.Dist.A : ℕ)| ≤ 1 := by
  have l := (Rat.cast_le (K := ℝ)).2 (show (Cert.Dist.A : ℚ) - 1 ≤ 2 ^ 140 * Mathri.Real.piLo270 by decide +kernel)
  have u := (Rat.cast_le (K := ℝ)).2 (show 2 ^ 140 * Mathri.Real.piHi270 ≤ (Cert.Dist.A : ℚ) + 1 by decide +kernel)
  push_cast at l u
  have l1 := mul_le_mul_of_nonneg_left Mathri.Real.piLo270_lt.le (by positivity : (0 : ℝ) ≤ 2 ^ 140)
  have l2 := mul_le_mul_of_nonneg_left Mathri.Real.lt_piHi270.le (by positivity : (0 : ℝ) ≤ 2 ^ 140)
  rw [abs_le]; constructor <;> linarith only [l, u, l1, l2]

private theorem c_eq : ∃ c p, CData.Z1.c = c :: p ∧ phOK CData.Z1.K (c :: p) = true ∧
    (37 / 100 + 1 / 2 ^ 10 : ℚ) * 2 ^ CData.Z1.K ≤ c ∧ (c : ℚ) ≤ (38 / 100 - 1 / 2 ^ 10) * 2 ^ CData.Z1.K ∧ (bnd p).1 ≤ 2 ^ CData.Z1.K :=
  ⟨_, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The distance at `a`, by the piece of the domain. -/
private theorem dist {x : Binary32} (hx : F32.Fin32 x) {a : ℝ} (ha : a = |F32.val x|) (h0 : 31 / 4 ≤ a) {η : ℚ} (h28 : η ≤ 1 / 2 ^ 28 ∨ a < 1024)
    (hη : ∀ m : ℕ, (m : ℝ) ≤ a → η ≤ hD m / 2 ^ 140) (n : ℤ) :
    (η : ℝ) ≤ |Real.pi * a + ph CData.Z1.K CData.Z1.c (Real.pi * a) - (4 * n + 1) * (Real.pi / 4)| := by
  obtain ⟨c, p, e, hp, h1, h2, h3⟩ := c_eq
  have all := Cert.Dist.all
  rw [e] at all ⊢
  rcases lt_or_ge a 1024 with h | h
  · refine le_trans ?_ (dist_lt hp A_ok all hx ha h0 h n)
    have := (Rat.cast_le (K := ℝ)).2 (hη ⌊a⌋₊ (Nat.floor_le (by linarith only [h0])))
    push_cast at this; exact this
  · refine le_trans ?_ (dist_ge h1 h2 h3 hx ha h n)
    rcases h28 with h' | h'
    · have := (Rat.cast_le (K := ℝ)).2 h'
      push_cast at this; exact this
    · linarith only [h, h']

private theorem hD_ge (m : ℕ) : (1 / 2 ^ 28 : ℚ) ≤ hD m / 2 ^ 140 := by
  unfold hD; split_ifs <;> norm_num

theorem fars : FarsOK Data.J1.W := by
  refine ⟨by decide +kernel, fun {x} hx {a} ha h0 => ?_⟩
  have p3 := Real.pi_gt_d2
  have a0 : 0 ≤ a := by linarith only [h0]
  have x3 := mul_le_mul_of_nonneg_right p3.le a0
  have go : ∀ (R : Rng) (η : ℚ), rgOK CData.Z1 1 R = true → (R.H : ℚ) / 2 ^ R.Q ≤ η → (R.lo : ℝ) ≤ Real.pi * a →
      (η ≤ 1 / 2 ^ 28 ∨ a < 1024) → (∀ m : ℕ, (m : ℝ) ≤ a → η ≤ hD m / 2 ^ 140) → ∃ Z R, wOK Data.J1.W Z = true ∧ rgOK Z 1 R = true ∧
        (R.lo : ℝ) ≤ Real.pi * a ∧
        ∀ n : ℤ, (R.H : ℝ) / 2 ^ R.Q ≤ |Real.pi * a + ph Z.K Z.c (Real.pi * a) - (4 * n + 1) * (Real.pi / 4)| :=
    fun R η h1 h2 h3 h4 h5 => ⟨CData.Z1, R, BesselJ.F32.Cert.Asy1.w_ok, h1, h3, fun n => by
      have := (Rat.cast_le (K := ℝ)).2 h2
      push_cast at this
      exact this.trans (dist hx ha h0 h4 h5 n)⟩
  rcases le_or_gt (Real.pi * a) 64 with h1 | h1
  · refine go CData.R10 (1 / 2 ^ 24) BesselJ.F32.Cert.Asy1.r0 (by decide +kernel) ?_ (.inr (by norm_num at x3 ⊢; linarith only [x3, h1])) fun m hm => ?_
    · rw [show CData.R10.lo = 24 from rfl]; norm_num at x3 ⊢; linarith only [x3, h0]
    · have : (m : ℝ) < 21 := by norm_num at x3; linarith only [x3, h1, hm]
      have : m < 21 := by exact_mod_cast this
      rw [hD, ite_eq_left (by omega)]; norm_num
  rcases le_or_gt (Real.pi * a) 256 with h2 | h2
  · refine go CData.R11 (1 / 2 ^ 26) BesselJ.F32.Cert.Asy1.r1 (by decide +kernel) ?_ (.inr (by norm_num at x3 ⊢; linarith only [x3, h2])) fun m hm => ?_
    · rw [show CData.R11.lo = 64 from rfl]; norm_num; exact h1.le
    · have : (m : ℝ) < 82 := by norm_num at x3; linarith only [x3, h2, hm]
      have : m < 82 := by exact_mod_cast this
      unfold hD; split_ifs <;> first | omega | norm_num
  rcases le_or_gt (Real.pi * a) 131072 with h3 | h3
  · refine go CData.R12 (1 / 2 ^ 28) BesselJ.F32.Cert.Asy1.r2 (by decide +kernel) ?_ (.inl le_rfl) fun m _ => hD_ge m
    rw [show CData.R12.lo = 256 from rfl]; norm_num; exact h2.le
  · refine go CData.R13 (1 / 2 ^ 28) BesselJ.F32.Cert.Asy1.r3 (by decide +kernel) ?_ (.inl le_rfl) fun m _ => hD_ge m
    rw [show CData.R13.lo = 131072 from rfl]; norm_num; exact h3.le

theorem good : Good Data.J1 := ⟨Cert.Row.ok, fars⟩

end Mathri.Special.Jincpi.F32
