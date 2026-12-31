/-
`mathri_rgamma_p2` outside round-to-nearest (`anyFn`), without FMA and with no change of the mode:
on `-1.59 < x < 2.4` the reciprocal of the double-double of the quick kernel of `tgamma`
(`Mathri.Tgamma.F64.AnyMode.NoFma.kerIR`), `x` itself below `2^-60`, `+0` from `256` on, and NaN
elsewhere, where `mathri_rgamma_p2` goes on in round-to-nearest (`Mathri.TryMode`).

From `Γ ≈ q + o`: `y = 1/q`, `t = (1 - y·q) - y·o` with `y·q` exact (Dekker), and `y + y·t`, whose
exact value is within `2^-54` of `1/Γ` relatively.
-/
module

public import Mathri.Special.Rgamma.F64.P2.AnyFn
public import Mathri.Special.Rgamma.F64.P2.AnyTiny
public import Mathri.Special.Rgamma.F64.P2.AnyVal
public import Mathri.Special.Rgamma.F64.P2.Gen
public import Mathri.Special.Rgamma.Promise
public import Mathri.Tgamma.F64.AnyMode.NoFma.Ker
public import Mathri.Tgamma.F64.AnyMode.NoFma.Fn
public import Mathri.Promise.Try
public import Mathri.Promise.AltDir64
import Mathri.Tgamma.F64.AnyMode.NoFma.Spec
import Mathri.F64.Mode
import Mathri.F64.ModeEnds
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.F64.Special
import Mathri.F64.EFT

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Rgamma.F64.P2.Any

open Mathri.IR Mathri.F64 Mathri.Special.Rgamma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Tgamma.F64.AnyMode.NoFma (ECtx kerIR overIR nanIR domM kM EM kerIR_evalM kM_spec')

theorem rinvIR_evalM (m : Mode) (pool : Nat → Binary32) (E o q : Binary64) (ρ) :
    rinvIR.evalM m pool (.cons E (.cons o (.cons q ρ))) = rinvM m q o := by
  unfold rinvIR rinvM
  simp only [Exp.evalM, Env.get, dkPCall_evalM]

private theorem smallIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (smallIR.evalM m pool (.cons x .nil) : Bool) = true ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000 := by
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  simp only [smallIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rw [e]
  rfl

private theorem overIR_val (m : Mode) (pool : Nat → Binary32) {x : Binary64}
    (h : (overIR.evalM m pool (.cons x .nil) : Bool) = true) : Fin64 x ∧ 256 ≤ val x := by
  have l := toNatBits_lt64 x
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l]
  simp only [overIR, Exp.evalM, Env.get] at h
  change BitVec.ult (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 0x4070000000000000#64)
    0x3f80000000000000#64 = true at h
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_sub, e,
    show (0x4070000000000000#64).toNat = 0x4070000000000000 from rfl,
    show (0x3f80000000000000#64).toNat = 0x3f80000000000000 from rfl] at h
  have r : 0x4070000000000000 ≤ ExecFloat.Binary.toNatBits x ∧
      ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by omega
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨fx, ?_⟩
  have s0 := (val_word_sign x fx).1 (by omega)
  have g := word_ge fx (c := 0x4070000000000000) (by norm_num) (by rw [Nat.mod_eq_of_lt (by omega)]; exact not_lt.2 r.1)
  rw [abs_of_nonneg s0] at g
  have w : wordAbs 0x4070000000000000 = 256 := by unfold wordAbs; norm_num
  rwa [w] at g

/-- What `anyFn` returns, where it is not NaN. -/
theorem any_spec (m : Mode) (x : Binary64) :
    anyFn.runM m x = altNaN64 ∨
      (Fin64 x ∧ (∀ n : ℕ, 0 < n → val x ≠ -(n : ℝ)) ∧ (val x = 0 → anyFn.runM m x = x) ∧
        Close64 (anyFn.runM m x) (rgammaR (val x)) 2) := by
  set pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w with hpool
  have run : anyFn.runM m x = if (smallIR.evalM m pool (.cons x .nil) : Bool) = true then x
      else if (overIR.evalM m pool (.cons x .nil) : Bool) = true then d64 0
      else (kerIR rinvIR nanIR).evalM m pool (.cons x .nil) := rfl
  rw [run]
  split_ifs with h1 h2
  · right
    rw [smallIR_evalM] at h1
    have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have a : |val x| ≤ 1 / 2 ^ 60 := by
      have h := (word_cmp fx (c := 0x3c30000000000000) (by norm_num)).1 h1
      have w : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
      rw [w] at h; exact h.le
    refine ⟨fx, fun n hn e => ?_, fun _ => rfl, .inl ⟨fx, ?_⟩⟩
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [e, abs_neg, Nat.abs_cast] at a
      have n1 : (1 : ℝ) / 2 ^ 60 < 1 := by norm_num
      linarith only [a, this, n1]
    · have h := small_near a
      have u0 : 0 ≤ ulp (rgammaR (val x)) := (two_zpow_pos _).le.trans (ulp64_ge_min _)
      exact h.trans (le_mul_of_one_le_left u0 (by norm_num))
  · right
    obtain ⟨fx, big⟩ := overIR_val m pool h2
    obtain ⟨f0, v0⟩ : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
      obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      refine ⟨f, ?_⟩
      change val (ExecFloat.Binary.ofNatBits 0) = 0
      rw [v, Rat.cast_zero]
    refine ⟨fx, fun n hn e => ?_, fun z => by rw [z] at big; norm_num at big, .inl ⟨f0, ?_⟩⟩
    · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [big, e, this]
    have hG : (2 : ℝ) ^ 1080 ≤ Real.Gamma (val x) := by
      refine le_trans ?_ (Real.Gamma_strictMonoOn_Ici.monotoneOn (show (2 : ℝ) ≤ 256 by norm_num)
        (show val x ∈ Set.Ici (2 : ℝ) from le_trans (by norm_num) big) big)
      rw [show (256 : ℝ) = (255 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      have : 2 ^ 1080 ≤ Nat.factorial 255 := by decide +kernel
      exact_mod_cast this
    have G0 : 0 < Real.Gamma (val x) := lt_of_lt_of_le (by positivity) hG
    have iv : rgammaR (val x) ≤ 1 / 2 ^ 1080 := by
      unfold rgammaR; rw [one_div]; exact inv_anti₀ (by positivity) hG
    rw [v0, zero_sub, abs_neg, abs_of_pos (show 0 < rgammaR (val x) from inv_pos.2 G0)]
    have u0 := ulp64_ge_min (rgammaR (val x))
    have n : (1 : ℝ) / 2 ^ 1080 ≤ 2 ^ (2 : ℤ) * 2 ^ (-1074 : ℤ) := by
      rw [show (1 : ℝ) / 2 ^ 1080 = 2 ^ (-1080 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact iv.trans (n.trans (mul_le_mul_of_nonneg_left u0 (by positivity)))
  · rcases kerIR_evalM rinvIR nanIR m pool x altNaN64 (fun Γ ρ => by
      simp only [nanIR, Exp.evalM]; rfl) with h | ⟨d, ρ, h⟩
    · exact .inl h
    right
    rw [h, rinvIR_evalM]
    obtain ⟨fx, hreg, ⟨e, B, hB, H⟩, ho, G0, G1, -⟩ := kM_spec' m d
    have hv : |val (kM m x).1 + val (kM m x).2 - Real.Gamma (val x)| ≤
        1 / 2 ^ 55 * |Real.Gamma (val x)| :=
      H.hv.trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _))
    obtain ⟨f, b⟩ := rinvM_spec m H.fh H.fl hv ho G0 G1
    refine ⟨fx, fun n _ => hreg n, fun z => absurd (hreg 0) (by simp [z]), .inl ⟨f, ?_⟩⟩
    rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
    exact b

/-- **The two together** keep the promise of `p2`: a program `f` that does in round-to-nearest, and `anyFn`. -/
theorem try_spec {f : Fn1D} (hs : RgammaSpec64 f.run 2) (m : Mode) :
    RgammaSpec64 (Kind.runTry .f64 f anyFn m) 2 := by
  have key : ∀ x, Kind.runTry .f64 f anyFn m x = f.run x ∨
      (Fin64 x ∧ (∀ n : ℕ, 0 < n → val x ≠ -(n : ℝ)) ∧
        (val x = 0 → Kind.runTry .f64 f anyFn m x = x) ∧
        Close64 (Kind.runTry .f64 f anyFn m x) (rgammaR (val x)) 2) := by
    intro x
    have e : Kind.runTry .f64 f anyFn m x =
        if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anyFn.runM m x) = false
        then anyFn.runM m x else f.run x := rfl
    rw [e]
    split_ifs with h
    swap
    · exact .inl rfl
    rcases any_spec m x with c | c
    · rw [c] at h
      exact absurd h.2 (by decide +kernel)
    · exact .inr c
  obtain ⟨h1, z0, nz0, hi, hni, hpole, hnan⟩ := hs
  -- the special arguments: the fallback, or `x` itself at the zeros
  have zero : ∀ x : Binary64, Fin64 x → val x = 0 → f.run x = x →
      Kind.runTry .f64 f anyFn m x = x := fun x _ h0 hx =>
    (key x).elim (fun e => e.trans hx) fun c => c.2.2.1 h0
  have nonfin : ∀ x : Binary64, ¬ Fin64 x → Kind.runTry .f64 f anyFn m x = f.run x := fun x h =>
    (key x).resolve_right fun c => h c.1
  obtain ⟨fz, vz⟩ : Fin64 zero64 ∧ val zero64 = 0 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨f, by unfold zero64; rw [v, Rat.cast_zero]⟩
  obtain ⟨fnz, vnz⟩ : Fin64 nzero64 ∧ val nzero64 = 0 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
    exact ⟨f, by unfold nzero64; rw [v, Rat.cast_zero]⟩
  refine ⟨fun x hx => ?_, zero _ fz vz z0, zero _ fnz vnz nz0, ?_, ?_, fun x hx n hn e => ?_,
    fun x hx => ?_⟩
  · rcases key x with e | c
    · rw [e]; exact h1 x hx
    · exact c.2.2.2
  · rw [nonfin _ (by decide)]; exact hi
  · rw [nonfin _ (by decide)]; exact hni
  · rcases key x with e' | c
    · rw [e']; exact hpole x hx n hn e
    · exact absurd e (c.2.1 n hn)
  · rw [nonfin x (Mathri.F64.nan_not_fin hx)]
    exact hnan x hx

theorem try_impl {c : CertifiedRgamma64} (h : c.p = 2) (m : Mode) :
    RgammaSpec64 (Kind.runTry .f64 c.fn anyFn m) c.p := by
  have s := c.sound
  rw [h] at s ⊢
  exact try_spec s m

/-- What `mathri_rgamma_p2`, the program `c`, runs outside round-to-nearest. -/
def altOf (c : CertifiedRgamma64) (h : c.p = 2) : TryMode :=
  ⟨rgamma, fun g _ => fun
      | .cr => False
      | .p n => RgammaSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofRgamma c, anyFn,
    fun m _ => try_impl h m, "Mathri.Special.Rgamma.F64.P2.Any.try_spec"⟩

def alt : TryMode := altOf F64.P2.Gen.certified rfl

def altNoFma : TryMode := altOf F64.P2.Gen.noFma rfl

end Mathri.Special.Rgamma.F64.P2.Any
