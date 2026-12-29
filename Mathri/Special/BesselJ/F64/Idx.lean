/-
The rows of the binary64 Bessel functions (`ixJ`, `ixY`, `Fn.lean`): for `0 ≤ a < 44` the row that they name holds `a`
(`bJ`, `bY`, `Rows.lean`).
-/
module

public import Mathri.Special.BesselJ.F64.Fn
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.EndsZ
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw)
open FloatLib.Floats.Formats.BinaryInterchange

/-- A number rounded at `2^52` leaves the nearest integer in the low half of its word. -/
theorem nr52 {k : Binary64} (fk : Fin64 k) {X : ℝ} (vk : val k = Model.roundAt fmt (4503599627370496 + X)) (h0 : 0 ≤ X) {N : ℕ} (hN : N ≤ 1000)
    (h1 : X < N + 1 / 2) : ∃ j ≤ N, (BitVec.setWidth 32 (bw k)).toNat = j ∧ (j : ℝ) - 1 / 2 ≤ X ∧ X ≤ j + 1 / 2 := by
  have hNR : (N : ℝ) ≤ 1000 := by exact_mod_cast hN
  have g1 : ∀ z : ℤ, 0 ≤ z → z ≤ 2000 → OnGrid (4503599627370496 + (z : ℝ)) := fun z z0 z1 => by
    have := onGrid_int (4503599627370496 + z) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this; exact this
  have k0 : 4503599627370496 ≤ val k := by
    rw [vk]; exact rn_ge (by simpa using g1 0 le_rfl (by norm_num)) (by linarith only [h0])
  have k1 : val k ≤ 4503599627370496 + (N + 1 : ℕ) := by
    rw [vk]; exact rn_le (by simpa using g1 (N + 1 : ℕ) (by omega) (by omega)) (by push_cast; linarith only [h1])
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fk) 52 (by rw [abs_of_nonneg (by linarith only [k0])]; norm_num; exact k0)
  norm_num at hn
  have n0 : (4503599627370496 : ℤ) ≤ n := by rw [hn] at k0; exact_mod_cast k0
  have n1 : n ≤ 4503599627370496 + (N + 1 : ℕ) := by rw [hn] at k1; exact_mod_cast k1
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = 4503599627370496 + j := ⟨(n - 4503599627370496).toNat, by omega⟩
  have hw := toNatBits_int k fk n hn n0 (by omega)
  have near : |val k - (4503599627370496 + X)| ≤ 1 / 2 := by
    have r1 := abs_sub_round X
    have r2 : (0 : ℤ) ≤ round X := by
      have : (-1 : ℝ) < round X := by linarith only [(abs_le.1 r1).2, h0]
      have : (-1 : ℤ) < round X := by exact_mod_cast this
      omega
    have r3 : round X ≤ 2000 := by
      have : (round X : ℝ) ≤ 2000 := by linarith only [(abs_le.1 r1).1, h1, hNR]
      exact_mod_cast this
    rw [vk]
    refine (round_nearest (g1 _ r2 r3) _).trans (le_trans (le_of_eq ?_) r1)
    rw [abs_sub_comm]; congr 1; ring
  rw [hn, hj] at near
  push_cast at near
  obtain ⟨n2, n3⟩ := abs_le.1 near
  refine ⟨j, ?_, ?_, by linarith only [n3], by linarith only [n2]⟩
  · have : (j : ℝ) < N + 1 := by linarith only [n3, h1]
    have : j < N + 1 := by exact_mod_cast this
    omega
  · unfold bw
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

private theorem kE : Fin64 (d64 wEOP) ∧ val (d64 wEOP) = 5734161139222659 / 2 ^ 51 ∧ Fin64 (d64 wK52) ∧ val (d64 wK52) = 4503599627370496 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wEOP) (q := 5734161139222659 / 2 ^ 51) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wK52) (q := 4503599627370496) (by decide +kernel)
  push_cast at v1 v2
  exact ⟨f1, v1, f2, v2⟩

/-- **The row of `J`.** -/
theorem ixJ_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 44) :
    ∃ i < 113, (ixJ b a).toNat = i ∧ ((bJ i).1 : ℝ) ≤ val a ∧ val a ≤ (bJ i).2 := by
  obtain ⟨fE, vE, fK, vK⟩ := kE
  have p0 : 0 ≤ val a * val (d64 wEOP) := mul_nonneg h0 (by rw [vE]; positivity)
  have p1 : val a * val (d64 wEOP) ≤ 1121 / 10 := by
    rw [vE]; refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_; norm_num
  -- what is rounded at `2^52`
  obtain ⟨X, fk, vk, e⟩ : ∃ X, Fin64 (ma b a (d64 wEOP) (d64 wK52)) ∧ val (ma b a (d64 wEOP) (d64 wK52)) = Model.roundAt fmt (4503599627370496 + X) ∧
      0 ≤ X ∧ |X - val a * val (d64 wEOP)| ≤ 1 / 2 ^ 40 := by
    cases b
    · obtain ⟨f1, v1⟩ := mul_ok fa fE (by rw [abs_of_nonneg p0]; linarith only [p1])
      have r := round_err (val a * val (d64 wEOP))
      rw [← v1, abs_of_nonneg p0] at r
      have r' : |val (a * d64 wEOP) - val a * val (d64 wEOP)| ≤ 1 / 2 ^ 40 := by
        refine r.trans ?_
        have : u * (val a * val (d64 wEOP)) ≤ u * (1121 / 10) := mul_le_mul_of_nonneg_left p1 (by unfold u; positivity)
        have h2 : η ≤ 1 / 2 ^ 50 := by
          unfold η; refine (zpow_le_zpow_right₀ (by norm_num) (show (-1075 : ℤ) ≤ -50 by norm_num)).trans (le_of_eq ?_)
          rw [zpow_neg, one_div]; norm_cast
        have h3 : u * (1121 / 10) ≤ 1 / 2 ^ 45 := by unfold u; norm_num
        have h4 : (1 : ℝ) / 2 ^ 45 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 40 := by norm_num
        linarith only [this, h2, h3, h4]
      have n0 : 0 ≤ val (a * d64 wEOP) := by rw [v1]; exact rn_ge onGrid_zero p0
      have n1 : val (a * d64 wEOP) ≤ 200 := by
        have : (1 : ℝ) / 2 ^ 40 ≤ 1 := by norm_num
        linarith only [(abs_le.1 r').2, p1, this]
      obtain ⟨f2, v2⟩ := add_ok f1 fK (by rw [vK, abs_of_nonneg (by linarith only [n0])]; norm_num; linarith only [n1])
      exact ⟨_, f2, by rw [show ma false a (d64 wEOP) (d64 wK52) = a * d64 wEOP + d64 wK52 from rfl, v2, vK, add_comm], n0, r'⟩
    · have f2 := fma_fin fa fE fK (big64 (by rw [vK, abs_of_nonneg (by linarith only [p0])]; norm_num; linarith only [p1]))
      exact ⟨_, f2, by rw [show ma true a (d64 wEOP) (d64 wK52) = ExecFloat.Binary.fma a (d64 wEOP) (d64 wK52) from rfl, fma_val f2, vK, add_comm], p0,
        by rw [sub_self, abs_zero]; positivity⟩
  obtain ⟨X0, eX⟩ := e
  have s40 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 1000000000000 := by norm_num
  obtain ⟨e1, e2⟩ := abs_le.1 (eX.trans s40)
  obtain ⟨j, hj, ej, l, r⟩ := nr52 fk vk X0 (N := 112) (by norm_num) (by push_cast; linarith only [e2, p1])
  refine ⟨j, by omega, ej, ?_, ?_⟩
  · unfold bJ piQ
    rw [vE] at e1 e2
    push_cast
    norm_num at e1 e2 ⊢
    have : (j : ℝ) ≤ 112 := by exact_mod_cast hj
    linarith only [l, e2, this]
  · unfold bJ piQ
    rw [vE] at e1 e2
    push_cast
    norm_num at e1 e2 ⊢
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith only [r, e1, this]

private theorem ends24 : ∀ i < 24, wordAbs ((0x1ff0 + i) * 2 ^ 49) = ((bY i).1 : ℝ) ∧ wordAbs ((0x1ff0 + i + 1) * 2 ^ 49) = ((bY i).2 : ℝ) := by
  intro i hi
  unfold wordAbs bY
  interval_cases i <;> norm_num

private theorem word4 : wordAbs w4.toNat = 4 := by unfold wordAbs w4; norm_num
private theorem wordH : wordAbs wHf.toNat = 1 / 2 := by unfold wordAbs wHf; norm_num

/-- **The row of `Y`.** -/
theorem ixY_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ≤ val x) (h1 : val x ≤ 44) :
    ∃ i < 127, (ixY b (bw x) x).toNat = i ∧ ((bY i).1 : ℝ) ≤ val x ∧ val x ≤ (bY i).2 := by
  have x0 : 0 < val x := by linarith only [h0]
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := not_le.1 fun h' => by
    have := (val_word_sign x fx).2.1 h'
    linarith only [this, x0]
  have hu : (bw x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have wc := fun c hc => word_cmp fx (c := c) hc
  simp only [Nat.mod_eq_of_lt hs, abs_of_pos x0] at wc
  have le : ∀ c, 2 ^ 52 ≤ c → c ≤ ExecFloat.Binary.toNatBits x → wordAbs c ≤ val x := fun c hc h => by
    rcases h.eq_or_lt with h | h
    · exact ((wc c hc).2.1 h.symm).ge
    · exact ((wc c hc).2.2 h).le
  have hw : wHf.toNat ≤ ExecFloat.Binary.toNatBits x := by
    by_contra h
    have := (wc _ (by decide)).1 (not_le.1 h); rw [wordH] at this; linarith only [this, h0]
  unfold ixY
  rw [hu]
  generalize ExecFloat.Binary.toNatBits x = w at *
  rw [show wHf.toNat = 0x3fe0000000000000 from rfl] at hw
  by_cases h4 : w < w4.toNat
  · rw [ite_eq_left h4]
    rw [show w4.toNat = 0x4010000000000000 from rfl] at h4
    refine ⟨w / 2 ^ 49 - 0x1ff0, by omega, ?_, ?_⟩
    · rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow, show (0x1ff0#32).toNat = 0x1ff0 from rfl]; omega
    · obtain ⟨e1, e2⟩ := ends24 (w / 2 ^ 49 - 0x1ff0) (by omega)
      rw [← e1, ← e2]
      exact ⟨le _ (by omega) (by omega), ((wc _ (by omega)).1 (by omega)).le⟩
  · rw [ite_eq_right h4]
    have x4 : 4 ≤ val x := by rw [← word4]; exact le _ (by decide) (not_lt.1 h4)
    obtain ⟨j, hj, e, l, r⟩ := ixJ_spec b fx x0.le h1
    have j10 : 10 ≤ j := by
      have h2 := x4.trans r
      unfold bJ piQ at h2
      push_cast at h2
      norm_num at h2
      have : (9 : ℝ) < j := by linarith only [h2]
      have : 9 < j := by exact_mod_cast this
      omega
    refine ⟨j + 14, by omega, ?_, ?_⟩
    · rw [BitVec.toNat_add, e, show (14#32).toNat = 14 from rfl]; omega
    · unfold bY
      rw [ite_eq_right (by omega)]
      by_cases h : j = 10
      · subst h
        rw [ite_eq_left rfl]
        exact ⟨by push_cast; exact x4, r⟩
      · rw [ite_eq_right (by omega), Nat.add_sub_cancel]
        exact ⟨l, r⟩

end Mathri.Special.BesselJ.F64
