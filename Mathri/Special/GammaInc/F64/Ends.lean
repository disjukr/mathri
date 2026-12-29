/-
The special inputs of the binary64 `gamma_p` and `gamma_q` (`pqF_ends`), and their promise (`pqF_spec`).
-/
module

public import Mathri.Special.GammaInc.F64.Cold
import Mathri.F64.Interval
import Mathri.F64.Word
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Beta (Pos64 Zero64 Neg64)

private theorem bw (x : Binary64) : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x

private theorem mag_w (x : Binary64) :
    (magW (bits64 x)).toNat = if ExecFloat.Binary.toNatBits x = 2 ^ 63 then 0 else ExecFloat.Binary.toNatBits x := by
  unfold magW
  have e : bits64 x = 0x8000000000000000#64 ↔ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by rw [← BitVec.toNat_inj, bw]; rfl
  by_cases h : bits64 x = 0x8000000000000000#64
  · rw [ite_eq_left h, ite_eq_left (e.1 h)]; rfl
  · rw [ite_eq_right h, ite_eq_right fun k => h (e.2 k), bw]

private theorem zero_w {x : Binary64} (h : Zero64 x) : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by
  have h1 := sp64_zero h.1 h.2
  have h2 := toNatBits_lt64 x
  omega

private theorem bad_w {x : Binary64} (h : ExecFloat.Binary.isNaN x = true ∨ Neg64 x) :
    ExecFloat.Binary.toNatBits x ≠ 2 ^ 63 ∧ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x := by
  rcases h with h | rfl | ⟨f, h⟩
  · have := sp64_nan_word h; omega
  · rw [show ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 from sp64_ninf_val]; norm_num
  · obtain ⟨h1, -, -, h4⟩ := val_word_sign x f
    have a : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := fun j => absurd (h1 j) (not_le.2 h)
    have b : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := fun j => absurd (h4 j) h.ne
    omega

/-- What `magW` gives: `0`, a word below that of `+∞`, that word, or above. -/
private theorem m_zero {x : Binary64} (h : Zero64 x) : (magW (bits64 x)).toNat = 0 := by
  rw [mag_w]; have := zero_w h; split_ifs <;> omega
private theorem m_pos {x : Binary64} (h : Pos64 x) : 0 < (magW (bits64 x)).toNat ∧ (magW (bits64 x)).toNat < 0x7ff0000000000000 := by
  rw [mag_w]; have : 0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := word_pos h.1 h.2
  split_ifs <;> omega
private theorem m_inf : (magW (bits64 inf64)).toNat = 0x7ff0000000000000 := by
  rw [mag_w, show ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 from sp64_inf_val]; norm_num
private theorem m_bad {x : Binary64} (h : ExecFloat.Binary.isNaN x = true ∨ Neg64 x) : 0x7ff0000000000000 < (magW (bits64 x)).toNat := by
  rw [mag_w, ite_eq_right (bad_w h).1]; exact (bad_w h).2

private theorem nan_ok : ExecFloat.Binary.isNaN (d64 0x7ff8000000000000 : Binary64) = true := by decide

/-- The ends of `coldF` by the values of the words. -/
private theorem cold_cases (b : Bool) (K : Ker64) (R : Rows) (c : Bool) {a x : Binary64} {u v : ℕ} (hu : (magW (bits64 a)).toNat = u) (hv : (magW (bits64 x)).toNat = v) :
    ((0x7ff0000000000000 < u ∨ 0x7ff0000000000000 < v ∨ u = v ∧ (u = 0 ∨ u = 0x7ff0000000000000)) → coldF b K R c a x = d64 0x7ff8000000000000) ∧
    (u = 0 → 0 < v → v ≤ 0x7ff0000000000000 → coldF b K R c a x = if c then d64 0 else one) ∧
    (0 < u → u < 0x7ff0000000000000 → v = 0x7ff0000000000000 → coldF b K R c a x = if c then d64 0 else one) ∧
    (u = 0x7ff0000000000000 → v < 0x7ff0000000000000 → coldF b K R c a x = if c then one else d64 0) ∧
    (0 < u → u < 0x7ff0000000000000 → v = 0 → coldF b K R c a x = if c then one else d64 0) := by
  unfold coldF
  generalize magW (bits64 a) = m at hu
  generalize magW (bits64 x) = n at hv
  dsimp only
  have I : wInf.toNat = 0x7ff0000000000000 := by decide
  have J : w2p498.toNat = 0x5f10000000000000 := by decide
  have e1 : m = n ↔ u = v := by rw [← BitVec.toNat_inj, hu, hv]
  have e2 : m = 0#64 ↔ u = 0 := by rw [← BitVec.toNat_inj, hu]; rfl
  have e3 : n = 0#64 ↔ v = 0 := by rw [← BitVec.toNat_inj, hv]; rfl
  have e4 : m = wInf ↔ u = 0x7ff0000000000000 := by rw [← BitVec.toNat_inj, hu, I]
  simp only [I, J, hu, hv, e1, e2, e3, e4]
  refine ⟨fun h => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_⟩
  · refine ite_eq_left ?_
    by_cases h5 : 0x7ff0000000000000 < u
    · rw [ite_eq_left h5]
    rw [ite_eq_right h5]
    by_cases h6 : 0x7ff0000000000000 < v
    · rw [ite_eq_left h6]
    rw [ite_eq_right h6]
    have h7 := (h.resolve_left h5).resolve_left h6
    rw [ite_eq_left h7.1]
    by_cases h8 : u = 0
    · rw [ite_eq_left h8]
    · rw [ite_eq_right h8]; exact decide_eq_true (h7.2.resolve_left h8)
  · rw [ite_eq_right (c := _ = true) (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact Bool.false_ne_true), ite_eq_left h1]
  · have nb : ¬ (if 0x7ff0000000000000 < u then true else if 0x7ff0000000000000 < v then true else if u = v then (if u = 0 then true else decide (u = 0x7ff0000000000000)) else false) = true := by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact Bool.false_ne_true
    rw [ite_eq_right nb, ite_eq_right (by omega), ite_eq_left (by split_ifs; · rfl
                                                                  · exact decide_eq_true (by omega)), ite_eq_right (by omega), decide_eq_false (by omega)]
    cases c <;> rfl
  · have nb : ¬ (if 0x7ff0000000000000 < u then true else if 0x7ff0000000000000 < v then true else if u = v then (if u = 0 then true else decide (u = 0x7ff0000000000000)) else false) = true := by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact Bool.false_ne_true
    rw [ite_eq_right nb, ite_eq_right (by omega), ite_eq_left (by rw [ite_eq_left (by omega)]), ite_eq_right (by omega), decide_eq_true (by omega)]
    cases c <;> rfl
  · have nb : ¬ (if 0x7ff0000000000000 < u then true else if 0x7ff0000000000000 < v then true else if u = v then (if u = 0 then true else decide (u = 0x7ff0000000000000)) else false) = true := by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact Bool.false_ne_true
    rw [ite_eq_right nb, ite_eq_right (by omega)]
    by_cases h5 : 0x5f10000000000000 < u
    · rw [ite_eq_left (by rw [ite_eq_left h5]), ite_eq_right (by omega), decide_eq_true (by omega)]
      cases c <;> rfl
    · rw [ite_eq_right (by rw [ite_eq_right h5, decide_eq_false (by omega)]; exact Bool.false_ne_true), ite_eq_left h3]

/-- Outside the range, `coldF`. -/
private theorem go (b : Bool) (K : Ker64) (R : Rows) (c : Bool) {a x : Binary64}
    (h : (magW (bits64 a)).toNat = 0 ∨ (magW (bits64 x)).toNat = 0 ∨ 0x7ff0000000000000 ≤ (magW (bits64 a)).toNat ∨ 0x7ff0000000000000 ≤ (magW (bits64 x)).toNat) :
    pqF b K R c a x = coldF b K R c a x := by
  unfold pqF
  refine ite_eq_right fun k => ?_
  rw [okW_iff, bw, bw, show w2m460.toNat = 0x2330000000000000 from rfl, show w2p498.toNat = 0x5f10000000000000 from rfl] at k
  rw [mag_w, mag_w] at h
  split_ifs at h <;> omega

theorem pqF_ends (b : Bool) (K : Ker64) (R : Rows) (c : Bool) : Ends64 c (pqF b K R c) := by
  have q0 : (if c then d64 0 else one) = atP1D c := by cases c <;> rfl
  have q1 : (if c then one else d64 0) = atP0D c := by cases c <;> rfl
  refine ⟨fun a x h => ?_, fun a x h => ?_, fun a x h => ?_, fun a x h => ?_⟩
  · have h' : 0x7ff0000000000000 < (magW (bits64 a)).toNat ∨ 0x7ff0000000000000 < (magW (bits64 x)).toNat := by
      rcases h with h | h | h | h
      exacts [.inl (m_bad (.inl h)), .inr (m_bad (.inl h)), .inl (m_bad (.inr h)), .inr (m_bad (.inr h))]
    rw [go b K R c (by omega), (cold_cases b K R c rfl rfl).1 (by omega)]; exact nan_ok
  · rcases h with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
    · rw [go b K R c (.inl (m_zero h1)), (cold_cases b K R c rfl rfl).1 (by rw [m_zero h1, m_zero h2]; omega)]; exact nan_ok
    · rw [go b K R c (by rw [m_inf]; omega), (cold_cases b K R c rfl rfl).1 (by rw [m_inf]; omega)]; exact nan_ok
  · rw [← q1]
    rcases h with ⟨h1 | rfl, h2⟩ | ⟨rfl, h2⟩
    · rw [go b K R c (.inr (.inl (m_zero h2)))]; exact (cold_cases b K R c rfl rfl).2.2.2.2 (m_pos h1).1 (m_pos h1).2 (m_zero h2)
    · rw [go b K R c (.inr (.inl (m_zero h2)))]; exact (cold_cases b K R c rfl rfl).2.2.2.1 m_inf (by rw [m_zero h2]; norm_num)
    · rw [go b K R c (by rw [m_inf]; omega)]; exact (cold_cases b K R c rfl rfl).2.2.2.1 m_inf (m_pos h2).2
  · rw [← q0]
    rcases h with ⟨h1, h2 | rfl⟩ | ⟨h1, rfl⟩
    · rw [go b K R c (.inl (m_zero h1))]; exact (cold_cases b K R c rfl rfl).2.1 (m_zero h1) (m_pos h2).1 (m_pos h2).2.le
    · rw [go b K R c (.inl (m_zero h1))]; exact (cold_cases b K R c rfl rfl).2.1 (m_zero h1) (by rw [m_inf]; norm_num) m_inf.le
    · rw [go b K R c (by rw [m_inf]; omega)]; exact (cold_cases b K R c rfl rfl).2.2.1 (m_pos h1).1 (m_pos h1).2 m_inf

/-- **The promise**, 8 ulp. -/
theorem pqF_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) {D : SC} {R : Rows} (HB : R.Big b K) (HR : R.Small b D) (c : Bool) : Spec64 c (pqF b K R c) 3 :=
  ⟨fun _ _ ha hx => pqF_pos b hK HB HR c ha hx, pqF_ends b K R c⟩

end Mathri.Special.GammaInc.F64
