/-
The binary32 `k0`, `k1`, `k2`, `k0e` and `k1e` (`kFn`) keep their promises at one ulp, with FMA and without: the binary64
value that is rounded is within `2^-26` relatively (`Mathri.Special.BesselK.F32.val_spec`).
-/
module

public import Mathri.Special.BesselK.F32.Ker
import Mathri.Special.F32.RndClose26
import Mathri.F64.Cvt
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.BesselK.F32

open Mathri.F64 Mathri.Special.BesselI.F32 FloatLib.Floats

set_option exponentiation.threshold 2000
set_option maxRecDepth 2000

theorem wh : F32.wordAbs32 (0x3f000000#32).toNat = 1 / 2 := by
  rw [show (0x3f000000#32).toNat = 0x3f000000 from rfl]; unfold F32.wordAbs32; norm_num
theorem w32 : F32.wordAbs32 (0x42000000#32).toNat = 32 := by
  rw [show (0x42000000#32).toNat = 0x42000000 from rfl]; unfold F32.wordAbs32; norm_num
theorem w128 : F32.wordAbs32 (0x43000000#32).toNat = 128 := by
  rw [show (0x43000000#32).toNat = 0x43000000 from rfl]; unfold F32.wordAbs32; norm_num

/-- The word of a finite `x > 0`. -/
theorem pos_word {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
    (ux - 1#32).toNat < (0x7f7fffff#32).toNat ∧
      ∀ c : ℕ, 2 ^ 23 ≤ c → (ux.toNat < c → F32.val x < F32.wordAbs32 c) ∧ (¬ ux.toNat < c → F32.wordAbs32 c ≤ F32.val x) := by
  intro ux
  have hw := F32.bits32_lt x
  obtain ⟨-, s2, -, s4⟩ := F32.val_word_sign x hx
  have hsg : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; linarith only [s2 (by omega), hp]
  have hn0 : ExecFloat.Binary.toNatBits x ≠ 0 := fun h => hp.ne' (s4 (by rw [h, Nat.zero_mod]))
  have hU : ux.toNat = ExecFloat.Binary.toNatBits x := by rw [BitVec.toNat_ofNat]; omega
  have hf := F32.fin_ax hx
  rw [F32.ax_toNat, Nat.mod_eq_of_lt hsg, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hf
  refine ⟨?_, fun c hc => ?_⟩
  · rw [BitVec.toNat_sub, hU, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]; omega
  · have h := F32.word_cmp32 hx hc
    rw [Nat.mod_eq_of_lt hsg, abs_of_pos hp] at h
    rw [hU]
    refine ⟨h.1, fun h' => ?_⟩
    rcases (not_lt.1 h').eq_or_lt with e | e
    · exact (h.2.1 e.symm).ge
    · exact (h.2.2 e).le

theorem least {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) : 1 / 2 ^ 149 ≤ F32.val x := by
  obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hx
  have e0 : (0 : ℝ) < 2 ^ e := by positivity
  have hm : 0 < (m : ℝ) := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) e0.le; linarith only [this, hv, hp]
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (Int.cast_pos.1 hm : 0 < m)
  have h2 : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
  rw [hv, h2]
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left e0.le h1)

theorem kF_near (fma sc : Bool) {n : ℕ} (hn : n ≤ 2) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    Pow.Close32 (kF fma sc n x) ((if sc then keR n else kR n) (F32.val x)) 0 := by
  obtain ⟨hc, hw⟩ := pos_word hx hp
  obtain ⟨fa, va⟩ := ext_spec hx
  have w1 := hw (0x3f000000#32).toNat (by decide +kernel)
  have w2 := hw (0x42000000#32).toNat (by decide +kernel)
  have w3 := hw (0x43000000#32).toNat (by decide +kernel)
  rw [wh] at w1
  rw [w32] at w2
  rw [w128] at w3
  have h128 : F32.val x ≤ 2 ^ 128 := by
    have := F32.abs_val_lt x hx
    rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) from rfl, zpow_natCast] at this
    exact (le_abs_self _).trans this.le
  unfold kF
  dsimp only
  rw [ite_eq_left hc]
  have h := val_spec fma sc hn fa (by rw [va]; exact least hx hp) (by rw [va]; exact h128) (by rw [va]; exact w2.1)
    (by rw [va]; exact w2.2) (by rw [va]; exact w1.1) (by rw [va]; exact w1.2) (by rw [va]; exact w3.1) (by rw [va]; exact w3.2)
  rw [va] at h
  obtain ⟨h0, h | ⟨h, ht⟩⟩ := h
  · exact h.rnd h0 (by norm_num)
  · rw [h]
    obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine rnd_close26 f0 ?_
    rw [show val (d64 0) = 0 by rw [d64, v0, Rat.cast_zero], zero_sub, abs_neg, abs_of_nonneg h0]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 26) h0
    linarith only [this, ht]

/-- The ends of any function that gives `coldK` outside the finite `x > 0`. -/
theorem cold_ends {f : Binary32 → Binary32}
    (go : ∀ x : Binary32, ¬ ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) - 1#32).toNat < (0x7f7fffff#32).toNat →
      f x = ExecFloat.Binary.ofNatBits (coldK (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).toNat) : Ends32 f := by
  have e1 : (1#32).toNat = 1 := rfl
  have e2 : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
  have nan : ∀ x : Binary32, (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat ≠ 0 →
      0x7f800000 < ExecFloat.Binary.toNatBits x → ExecFloat.Binary.isNaN (f x) = true := by
    intro x h0 h
    have hw := F32.bits32_lt x
    have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat]; omega
    rw [go x (by rw [BitVec.toNat_sub, hU, e1, e2]; omega), coldK, ite_eq_right (fun e => h0 (by rw [e]; rfl)),
      ite_eq_right (fun e => by
        have := congrArg BitVec.toNat e
        rw [hU, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
    decide
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_, fun x hx h0 => ?_⟩
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    refine nan x (fun e => h (by rw [show F32.wordOf x &&& 0x7fffffff#32 = _ from rfl, e]; norm_num)) ?_
    rw [F32.ax_toNat] at h
    omega
  · rw [go _ (by decide +kernel)]; decide +kernel
  · exact nan _ (by decide +kernel) (by decide +kernel)
  · have h := F32.word_zero hx h0
    have hw := F32.bits32_lt x
    have hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [F32.word_abs_toNat _ hw, h]; rfl)
    have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat]; omega
    rw [go x (by rw [BitVec.toNat_sub, hU, e1, e2]; omega), coldK, ite_eq_left hz]; rfl
  · have hw := F32.bits32_lt x
    obtain ⟨s1, -, -, s4⟩ := F32.val_word_sign x hx
    have hsg : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [s1 (by omega), h0]
    refine nan x (fun e => ?_) (by omega)
    rw [F32.word_abs_toNat _ hw] at e
    exact h0.ne (s4 e)

theorem kF_ends (fma sc : Bool) (n : ℕ) : Ends32 (kF fma sc n) :=
  cold_ends fun x h => by unfold kF; dsimp only; rw [ite_eq_right h]

/-- **The plain functions.** -/
theorem k_spec (fma : Bool) {n : ℕ} (hn : n ≤ 2) (name : String) : Spec32 (kR n) (kFn fma false n name).run 0 := by
  rw [show (kFn fma false n name).run = kF fma false n from funext (kFn_run fma false n name)]
  exact ⟨fun x hx hp => by simpa only [Bool.false_eq_true, ite_false] using kF_near fma false hn hx hp, kF_ends fma false n⟩

/-- **The scaled functions.** -/
theorem ke_spec (fma : Bool) {n : ℕ} (hn : n ≤ 2) (name : String) : Spec32 (keR n) (kFn fma true n name).run 0 := by
  rw [show (kFn fma true n name).run = kF fma true n from funext (kFn_run fma true n name)]
  exact ⟨fun x hx hp => by simpa only [ite_true] using kF_near fma true hn hx hp, kF_ends fma true n⟩

end Mathri.Special.BesselK.F32
