/-
`kvV` against `K_a` (`kvV_ok`), and `K_v` rounded once (`kv_pos`).
-/
module

public import Mathri.Special.BesselV.F32.Prog
public import Mathri.Special.BesselV.F32.Bd
public import Mathri.Special.BesselV.F32.SmallKV
public import Mathri.Special.BesselV.Lim
import Mathri.Special.BesselV.F32.FarSpec
import Mathri.Special.BesselV.SmallLow
import Mathri.Special.F32.RndCond
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselV Mathri.Special.BesselN.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {a x : Binary64}

private theorem c4 : Fin64 (f64w 0x4010000000000000) ∧ val (f64w 0x4010000000000000) = 4 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4010000000000000) (q := 4) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem c2 : Fin64 (f64w 0x4000000000000000) ∧ val (f64w 0x4000000000000000) = 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

theorem SmF_iff (h : Ar a x) : SmF a x ↔ val x ≤ 2 ∧ val a < 4 := by
  unfold SmF
  split_ifs with c
  · rw [lt_iff c2.1 h.fx, c2.2] at c
    rw [lt_iff c4.1 c4.1]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h.1 (not_le.2 c)⟩
  · rw [lt_iff c2.1 h.fx, c2.2, not_lt] at c
    rw [lt_iff h.fa c4.1, c4.2]
    exact ⟨fun h => ⟨c, h⟩, fun h => h.2⟩

/-- **`K_a`**: near it by `κ`; or both are large; or both are small, and `e^E` is large. -/
theorem kvV_ok (fma : Bool) (h : Ar a x) (hg : Gr (val a)) :
    let K := kvV fma a x
    Fin64 K ∧ 0 < val K ∧ val K ≤ 2 ^ 510 ∧
      ((∃ κ, |val K - kV (val a) (val x)| ≤ κ * kV (val a) (val x) ∧ 0 ≤ κ ∧ κ ≤ 1 / 2 ^ 26 + 1 / 2 ^ 25 * √(val x ^ 2 + val a ^ 2) ∧
          (val a ≤ 2 ^ 23 → aR (val a) (val x) ≤ 158 / 100 * 2 ^ 23 → κ ≤ 1 / 2 ^ 26 - 1 / 2 ^ 32) ∧
          (157 / 100 * 2 ^ 23 ≤ aR (val a) (val x) → κ ≤ 1 / 2 ^ 26 + 1 / 2 ^ 29 * aR (val a) (val x))) ∨
        (2 ^ 300 ≤ val K ∧ 2 ^ 300 ≤ kV (val a) (val x)) ∨
        (300 ≤ aE (val a) (val x) ∧ val K ≤ 1 / 2 ^ 300 ∧ kV (val a) (val x) ≤ 1 / 2 ^ 300)) := by
  intro K
  have a0 := h.a0
  have xp := h.xp
  have hK : K = kvV fma a x := rfl
  unfold kvV at hK
  by_cases c : SmF a x
  · rw [ite_eq_left c] at hK
    obtain ⟨x2, a4⟩ := (SmF_iff h).1 c
    obtain ⟨f, p0, p1, hr⟩ := ksV_ok fma h x2 a4 hg
    rw [← hK] at f p0 p1 hr
    refine ⟨f, p0, p1, hr.imp (fun hr => ⟨_, hr, by norm_num, ?_, fun _ _ => by norm_num, fun h => ?_⟩) fun hr => .inl hr.2⟩
    · exact le_trans (by norm_num) (le_add_of_nonneg_right (by positivity))
    · linarith only [h]
  · rw [ite_eq_right c] at hK
    have hd : 2 ≤ val x ∨ 4 ≤ val a := by
      by_contra hd
      rw [not_or, not_le, not_le] at hd
      exact c ((SmF_iff h).2 ⟨hd.1.le, hd.2⟩)
    obtain ⟨f, p0, p1, hr, -⟩ := kfV_ok fma h hd
    rw [← hK] at f p0 p1 hr
    obtain ⟨k0, k1⟩ := kK_pos a0 xp hd
    exact ⟨f, p0, p1, hr.imp (fun hr => ⟨kK (val a) (val x), hr, k0, k1, fun a1 h => (kK_le a0 a1 xp hd h).2, fun h => (kK_big a0 xp h).2⟩)
      fun hr => hr.imp (fun h => h.2) fun h => ⟨by linarith only [h.1], h.2⟩⟩

/-- **`K_v` for finite arguments**, `x > 0`. -/
theorem kv_pos (fma : Bool) (h : Ar a x) (hg : Gr (val a)) :
    F32.CondClose (rndF (kvV fma a x)) (kV (val a) (val x)) |kD (val a) (val x)| 0 := by
  obtain ⟨f, p0, -, hr⟩ := kvV_ok fma h hg
  have V0 := kV_pos (val a) h.xp
  rcases hr with ⟨κ, e, -, k1, -⟩ | ⟨h1, h2⟩ | ⟨-, h1, h2⟩
  · refine rnd_cond f (abs_nonneg _) (e.trans ?_)
    have kd := kD_le h.a0 h.xp
    have m := mul_le_mul_of_nonneg_right k1 V0.le
    rw [abs_of_pos V0]
    linarith only [m, kd, neg_le_abs (kD (val a) (val x))]
  · have : (2 : ℝ) ^ 130 ≤ 2 ^ 300 := p2_le (by norm_num)
    exact cond_big f (abs_nonneg _) (.inl ⟨this.trans h1, this.trans h2⟩)
  · have : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 := i2_le (by norm_num)
    exact cond_tiny f (abs_nonneg _) (by rw [abs_of_pos p0]; exact h1.trans this) (by rw [abs_of_pos V0]; exact h2.trans this)

end Mathri.Special.BesselV.F32
