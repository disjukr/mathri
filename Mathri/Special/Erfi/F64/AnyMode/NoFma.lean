/-
`mathri_erfi_p5` outside round-to-nearest (`anyFn`), without FMA and with no change of the mode:
the program of `mathri_erfi_p5` with NaN on `26.5 ≤ |x| < 26.75`, where a directed rounding of the
last product can give the largest finite value for one far beyond it, and on `±∞` and NaN; there
`mathri_erfi_p5` goes on in round-to-nearest (`Mathri.TryMode`). No axiom.
-/
module

public import Mathri.Special.Erfi.F64.P5.Gen
public import Mathri.Promise.Try
public import Mathri.Promise.AltDir64
import Mathri.Special.Gelu.F64.P5.Spec
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Class
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.Special.Erfi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Erfi Mathri.Special.Erfi.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erfc (ErfcWords w716)
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Special.Erfi.F64.Data (words)
open Mathri.Special.Erfi.F32.Data (smallQ)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `26.5` as a word: `erfi` is below `2^1021` under it. -/
def wHi : Nat := 0x403a800000000000

/-- The program. -/
def anyIR (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords) : Exp [.f64] .f64 :=
  .note (.rem "NaN: mathri_erfi_p5 goes on in round-to-nearest (+-inf, NaN, 26.5 <= |x| < 26.75).") <|
  -- ux: [ux, x], ax: [ax, ux, x]
  .let_ "" (.bits64 (v# 0)) <|
  .let_ "" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 w716)))
    (.let_ "" (.mul64 (v# 2) (v# 2)) (.mul64 (v# 3) (hornerIR (v# 0) Q))) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 wHi)))
    (.let_ "" (bigKIR false TE W) <| .let_ "" (.neg64 (v# 0)) <|
      .ite (.ult (v# 3) (.word 0x8000000000000000#64)) (v# 1) (v# 0)) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTop64))) (.ofBits64 (.word 0x7ff8000000000000#64)) <|
  .ite (.ult (.word 0x7fefffffffffffff#64) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64)) <|
  .ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
    (.ofBits64 (.word 0xfff0000000000000#64))

def anyFn : Fn1D := ⟨"mathri_erfi_p5_any", anyIR T512 smallQ words⟩

/-- The model in the mode `m`. -/
noncomputable def anyD (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords) (m : Mode)
    (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < (BitVec.ofNat 64 w716).toNat then mul64M m x (hornerM m (mul64M m x x) Q)
  else if ax.toNat < (BitVec.ofNat 64 wHi).toNat then
    if ux.toNat < (0x8000000000000000#64).toNat then bigK false TE W m ax else -bigK false TE W m ax
  else if ax.toNat < (BitVec.ofNat 64 wTop64).toNat then altNaN64
  else if (0x7fefffffffffffff#64).toNat < ax.toNat then altNaN64
  else if ux.toNat < (0x8000000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat

theorem anyFn_runM (m : Mode) (x : Binary64) : anyFn.runM m x = anyD T512 smallQ words m x := by
  unfold Fn1D.runM anyFn anyIR anyD altNaN64
  simp only [bigKIR, idx64IR, Exp.evalM, Env.get, decide_eq_true_eq, Exp.expCIR_evalM,
    hornerTCIR_evalM, hornerIR_evalM, bigK, idx64, Mathri.Erfc.c64Sq]
  rfl

private theorem exp703 {t : ℝ} (h : t ≤ 703) : Real.exp t ≤ 2 ^ 1015 := by
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 703 = Real.exp 1 ^ 703 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 703 ≤ (2.7182818286 : ℝ) ^ 703 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) 703
  refine (Real.exp_le_exp.2 h).trans ?_
  rw [e]
  exact h2.trans (by norm_num)

/-- **The big path** in the mode `m`, for `7/16 ≤ x < 26.5`. -/
private theorem big_spec (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hlo : w716 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wHi)
    (h1 : 7 / 16 ≤ val x) (h2 : val x < 53 / 2) :
    Fin64 (bigK false T512 words m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧
      |val (bigK false T512 words m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) - erfi (val x)| ≤
        62 / 2 ^ 54 * |erfi (val x)| + 2 * η := by
  have hhi' : ExecFloat.Binary.toNatBits x < wTop64 := lt_trans hhi (by decide)
  obtain ⟨p, e, A, V, hk, f2, Ef, hA0, hV0, hval, e2, Ee⟩ :=
    bigK_pre false m hx hlo hhi' h1 (by linarith only [h2])
  have hF0 : 0 < erfi (val x) := by rw [← hval]; exact mul_pos hA0 hV0
  have hp : 0 < val x := by linarith only [h1]
  have hF : erfi (val x) ≤ 2 ^ 1021 := by
    have hG : g (val x) ≤ 53 := (g_le hp.le).trans (by linarith only [h2])
    have hsq : val x ^ 2 ≤ 703 := by
      have := pow_le_pow_left₀ hp.le h2.le 2
      linarith only [this]
    rw [erfi_eq]
    have hG0 : 0 ≤ g (val x) := mul_nonneg (Real.exp_pos _).le (erfi_pos hp).le
    refine (mul_le_mul (exp703 hsq) hG hG0 (by positivity)).trans ?_
    norm_num
  have hpa : |val p| ≤ 2 * A := by
    have := abs_sub_abs_le_abs_sub (val p) A
    rw [abs_of_pos hA0] at this
    linarith only [this, e2, hA0]
  have hea : |val e| ≤ 2 * V := by
    have := abs_sub_abs_le_abs_sub (val e) V
    rw [abs_of_pos hV0] at this
    linarith only [this, Ee, hV0]
  have hpe : |val p * val e| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul hpa hea (abs_nonneg _) (by linarith only [hA0])).trans ?_
    have e4 : (2 : ℝ) ^ (1023 : ℤ) = 4 * 2 ^ 1021 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← zpow_natCast]; norm_num
    rw [e4]
    have e5 : 2 * A * (2 * V) = 4 * erfi (val x) := by rw [← hval]; ring
    rw [e5]
    exact mul_le_mul_of_nonneg_left hF (by norm_num)
  obtain ⟨yf, ye⟩ := mulM_err (m := m) f2 Ef hpe
  rw [hk]
  refine ⟨yf, ?_⟩
  have h := Mathri.Special.Gelu.F64.mul_real (k1 := 16 + 6 + 9 / 2 + 5 + 9 / 2) (k2 := 5)
    (A := A) (B := V) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos hA0]; exact e2) (by rw [abs_of_pos hV0]; exact Ee) ye
  rw [hval] at h
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_right (by norm_num :
    ((16 + 6 + 9 / 2 + 5 + 9 / 2 + 5 + 17 / 4) / 2 ^ 54 : ℝ) ≤ 62 / 2 ^ 54)
    (abs_nonneg (erfi (val x)))
  linarith only [this]

/-- `±0` give `±0`, in every mode. -/
private theorem zeros (m : Mode) :
    mul64M m (ExecFloat.Binary.ofNatBits 0) (hornerM m (mul64M m
      (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 0)) smallQ) =
        ExecFloat.Binary.ofNatBits 0 ∧
    mul64M m (ExecFloat.Binary.ofNatBits 0x8000000000000000) (hornerM m (mul64M m
      (ExecFloat.Binary.ofNatBits 0x8000000000000000)
      (ExecFloat.Binary.ofNatBits 0x8000000000000000)) smallQ) =
        ExecFloat.Binary.ofNatBits 0x8000000000000000 := by
  constructor <;> apply Configured.Family.toModel_injective <;> cases m <;> decide +kernel

/-- What `anyFn` returns, where it is not NaN. -/
theorem any_spec (m : Mode) (x : Binary64) :
    anyFn.runM m x = altNaN64 ∨
      (Fin64 x ∧ (val x = 0 → anyFn.runM m x = x) ∧
        (val x ≠ 0 → Close64 (anyFn.runM m x) (erfi (val x)) 5)) := by
  rw [anyFn_runM]
  have hw := toNatBits_lt64 x
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    sp64_bits x
  have haw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNatBits_abs64, BitVec.toNat_ofNat]
    refine hax.trans ?_
    omega
  have k1 : (BitVec.ofNat 64 w716).toNat = w716 := by decide
  have k2 : (BitVec.ofNat 64 wHi).toNat = wHi := by decide
  have k3 : (BitVec.ofNat 64 wTop64).toNat = wTop64 := by decide
  have k4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have k5 : (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff := rfl
  by_cases hfin : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000
  swap
  · refine .inl ?_
    unfold anyD
    dsimp only
    rw [hax, k1, k2, k3, k5]
    rw [ite_eq_right (by unfold w716; omega), ite_eq_right (by unfold wHi; omega),
      ite_eq_right (by unfold wTop64; omega), ite_eq_left (by omega)]
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  have w1 : wordAbs w716 = 7 / 16 := by unfold wordAbs w716; norm_num
  have w2 : wordAbs wHi = 53 / 2 := by unfold wordAbs wHi; norm_num
  have w3 : wordAbs wTop64 = 107 / 4 := by unfold wordAbs wTop64; norm_num
  have c1 := word_cmp hx (c := w716) (by unfold w716; norm_num)
  have c2 := word_cmp hx (c := wHi) (by unfold wHi; norm_num)
  have c3 := word_cmp hx (c := wTop64) (by unfold wTop64; norm_num)
  rw [w1] at c1; rw [w2] at c2; rw [w3] at c3
  have ge_of : ∀ {c : ℕ} {v : ℝ}, (ExecFloat.Binary.toNatBits x % 2 ^ 63 = c → |val x| = v) →
      (c < ExecFloat.Binary.toNatBits x % 2 ^ 63 → v < |val x|) →
      c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → v ≤ |val x| := by
    intro c v h1 h2 h
    rcases h.lt_or_eq with h | h
    · exact (h2 h).le
    · exact (h1 h.symm).ge
  have hFp : 0 < val x → 0 < erfi (val x) := fun h => erfi_zero ▸ erfi_mono h
  have hFn : val x < 0 → erfi (val x) < 0 := fun h => erfi_zero ▸ erfi_mono h
  have hη : 0 ≤ 2 * η := by norm_num [η]
  have nz : w716 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → val x ≠ 0 := by
    intro h e
    have g1 := ge_of c1.2.1 c1.2.2 h
    rw [e, abs_zero] at g1; exact absurd g1 (not_le.2 (by positivity))
  unfold anyD
  dsimp only
  rw [hax, hux, k1, k2, k3, k4, k5]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < w716
  · rw [ite_eq_left h1]
    refine .inr ⟨hx, fun h0 => ?_, fun h0 => ?_⟩
    · have hz := sp64_zero hx h0
      have : ExecFloat.Binary.toNatBits x = 0 ∨
          ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by omega
      rcases this with h | h
      · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact (zeros m).1
      · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact (zeros m).2
    · obtain ⟨f, e⟩ := small_spec false m hx h0 (c1.1 h1)
      exact Or.inl ⟨f, Mathri.Special.Gelu.F64.to_ulp e⟩
  rw [ite_eq_right h1]
  have x0 := nz (not_lt.1 h1)
  have g1 := ge_of c1.2.1 c1.2.2 (not_lt.1 h1)
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wHi
  · rw [ite_eq_left h2, haw]
    have g2 := c2.1 h2
    have hb := big_spec m (abs_fin hx) (by rw [toNatBits_abs64]; exact not_lt.1 h1)
      (by rw [toNatBits_abs64]; exact h2) (by rw [val_abs hx]; exact g1) (by rw [val_abs hx]; exact g2)
    rw [val_abs hx, ← erfi_odd_abs] at hb
    set K := bigK false T512 words m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))
    obtain ⟨f, e⟩ := hb
    rw [abs_abs] at e
    refine .inr ⟨hx, fun h => absurd h x0, fun _ => ?_⟩
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left hs]
      have hp := hFp (lt_of_le_of_ne (s1 hs) (Ne.symm x0))
      refine Or.inl ⟨f, Mathri.Special.Gelu.F64.to_ulp ?_⟩
      rw [abs_of_pos hp] at e ⊢; exact e
    · rw [ite_eq_right hs]
      have hn := hFn (lt_of_le_of_ne (s2 (not_lt.1 hs)) x0)
      refine Or.inl ⟨neg_fin f, Mathri.Special.Gelu.F64.to_ulp ?_⟩
      rw [val_neg f, abs_sub_comm]
      rw [abs_of_neg hn] at e ⊢
      rw [show erfi (val x) - -val K = val K - -erfi (val x) by ring]; exact e
  rw [ite_eq_right h2]
  by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTop64
  · exact .inl (ite_eq_left h3)
  rw [ite_eq_right h3, ite_eq_right (by omega)]
  have g2 := erfi_top64 (ge_of c3.2.1 c3.2.2 (not_lt.1 h3))
  rw [← erfi_odd_abs] at g2
  have hinf : max64 < |erfi (val x)| + (62 / 2 ^ 54 * |erfi (val x)| + 2 * η) := by
    have : max64 < 2 ^ 1024 := by
      rw [max64_def]; exact sub_lt_self _ (by positivity)
    have h3 : 0 ≤ 62 / 2 ^ 54 * |erfi (val x)| := by positivity
    linarith only [this, g2, hη, h3]
  refine .inr ⟨hx, fun h => absurd h x0, fun _ => ?_⟩
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs]
    exact Or.inr ⟨(infOf_pos (hFp (lt_of_le_of_ne (s1 hs) (Ne.symm x0)))).symm, close_inf hinf⟩
  · rw [ite_eq_right hs]
    exact Or.inr ⟨(infOf_neg (hFn (lt_of_le_of_ne (s2 (not_lt.1 hs)) x0))).symm, close_inf hinf⟩

/-- **The two together** keep the promise of `p5`. -/
theorem try_spec (fm : Bool) (thm : String) (m : Mode) :
    ErfiSpec64 (Kind.runTry .f64 (F64.P5.Gen.gen fm thm).fn anyFn m) 5 := by
  set f := (F64.P5.Gen.gen fm thm).fn with hf
  have key : ∀ x, Kind.runTry .f64 f anyFn m x = f.run x ∨
      (Fin64 x ∧ (val x = 0 → Kind.runTry .f64 f anyFn m x = x) ∧
        (val x ≠ 0 → Close64 (Kind.runTry .f64 f anyFn m x) (erfi (val x)) 5)) := by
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
  have hs : ErfiSpec64 f.run 5 := (F64.P5.Gen.gen fm thm).sound
  obtain ⟨h1, hnan, hi, hni, hz⟩ := hs
  have nonfin : ∀ x : Binary64, ¬ Fin64 x → Kind.runTry .f64 f anyFn m x = f.run x := fun x h =>
    (key x).resolve_right fun c => h c.1
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases key x with e | c
    · rw [e]; exact h1 x hx h0
    · exact c.2.2 h0
  · rw [nonfin x (Mathri.F64.nan_not_fin hx)]; exact hnan x hx
  · rw [nonfin _ (by decide)]; exact hi
  · rw [nonfin _ (by decide)]; exact hni
  · rcases key x with e | c
    · rw [e]; exact hz x hx h0
    · exact c.2.1 h0

/-- What `mathri_erfi_p5` runs outside round-to-nearest. -/
def altOf (fm : Bool) (thm : String) : TryMode :=
  ⟨erfi64, fun g _ => fun
      | .cr => ErfiSpec64CR g
      | .p n => ErfiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofErfi (F64.P5.Gen.gen fm thm), anyFn,
    fun m _ => try_spec fm thm m, "Mathri.Special.Erfi.F64.AnyMode.try_spec"⟩

def alt : TryMode := altOf true "p5"

def altNoFma : TryMode := altOf false "p5NoFma"

end Mathri.Special.Erfi.F64.AnyMode
