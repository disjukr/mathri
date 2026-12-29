/-
The main path of the binary64 `cotpi`, with FMA (`b`) or without: for `2^-60 ≤ |x| < 2^43`, `x = K/128 + t`
exactly, as in `tanpi`, and

    cot(πx) = -tan(πx + π/2),

minus `tanpi`'s kernel at the row `K + 64` (`Mathri.Pi.tauKer` with FMA, `Mathri.Pi.tanKerN` without), rounded once;
where `2x` is an integer the pole or the zero (`exV`). The sign of a pole is that of the word `ux`, which the caller
gives, and of the parity of the integer.
-/
module

public import Mathri.Special.Cotpi.Spec
public import Mathri.Pi.F64.TauFn
public import Mathri.Pi.F64.NoFma.TauRow
import Mathri.Pi.F64.FastRed
import Mathri.Pi.F64.Spec
import Mathri.Pi.F32.Red
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Tight

@[expose] public section

namespace Mathri.Special.Cotpi.F64

open Mathri.IR Mathri.F64 Mathri.Pi Mathri.Sin Mathri.Tan FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Minus the tangent at the row `i + 64`. -/
def cK (b : Bool) (T W : List (BitVec 64)) (i : BitVec 32) (t : Binary64) : Binary64 :=
  -(if b then ExecFloat.Binary.fma (tauKer T (i + 64#32) t).2.1 (tauKer T (i + 64#32) t).2.2 (tauKer T (i + 64#32) t).1
    else (tanKerN W (i + 64#32) t).1 + (tanKerN W (i + 64#32) t).2)

/-- `cK`, in the context `[i, t, …]`. -/
def cKIR (b : Bool) (T W : List (BitVec 64)) {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  if b then .unpack (names := ["q0", "rr", "inv"])
    (.call (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_tan" .hot (tauKerIR T)
      (.tcons (.iadd (v# 0) (.word 64#32)) (.tcons (v# 1) .tnil)))
    (.neg64 (.fma64 (v# 1) (v# 0) (v# 2)))
  else .unpack (names := ["q", "ql"])
    (.call (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_tan_nf" .hot (tanKerNIR W)
      (.tcons (.iadd (v# 0) (.word 64#32)) (.tcons (v# 1) .tnil)))
    (.neg64 (.add64 (v# 1) (v# 0)))

theorem cKIR_eval (b : Bool) (T W : List (BitVec 64)) {Γ : List Ty} (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (cKIR b T W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons t ρ)) = cK b T W i t := by
  cases b
  · have h := tanKerNIR_eval W (i + 64#32) t
    show Exp.evalP _ (.neg64 (.add64 (v# 1) (v# 0)))
      (Env.pushT ((tanKerNIR W).evalP _ (.cons t (.cons (i + 64#32) .nil))) _) = _
    rw [h]; rfl
  · have h := tauKerIR_eval T (i + 64#32) t
    show Exp.evalP _ (.neg64 (.fma64 (v# 1) (v# 0) (v# 2)))
      (Env.pushT ((tauKerIR T).evalP _ (.cons t (.cons (i + 64#32) .nil))) _) = _
    rw [h]; rfl

/-- The last rounding. -/
private theorem last {w : Binary64} {z v : ℝ} (fw : Fin64 w) (hw : val w = Model.roundAt fmt z)
    (h : |z - v| ≤ 219 / 2 ^ 69 * |v|) : Fin64 (-w) ∧ |val (-w) - -v| ≤ ulp (-v) := by
  refine ⟨neg_fin fw, ?_⟩
  have := ulp_ge (-v)
  rw [abs_neg, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have r : Model.roundAt fmt (-z) = -Model.roundAt fmt z := Model.roundAt_neg fmt z
  rw [val_neg fw, hw, ← r]
  refine faithful ?_
  rw [← neg_sub', abs_neg]
  linarith only [this, h, abs_nonneg v]

/-- **The kernel.** -/
theorem cK_spec (b : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hr : tabRot T.ws = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true)
    {i : BitVec 32} {K : ℤ} {t : Binary64} {A : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256) (ft : Fin64 t)
    (vt : val t = A - (K : ℝ) / 128) (ht : |val t| ≤ 1 / 256) (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ))
    (h0 : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * A)|) (h1 : 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * A)|) :
    Fin64 (cK b T.ws W i t) ∧ |val (cK b T.ws W i t) - cotpiR A| ≤ ulp (cotpiR A) := by
  have hi' := Mathri.Cos.idx_add64 hi
  have ea : ((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t * Real.pi = Real.pi * A + Real.pi / 2 := by
    rw [vt]; push_cast; ring
  have es : Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t * Real.pi) = Real.cos (Real.pi * A) := by
    rw [ea, Real.sin_add_pi_div_two]
  have ec : Real.cos (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t * Real.pi) = -Real.sin (Real.pi * A) := by
    rw [ea, Real.cos_add_pi_div_two]
  have et : Real.tan (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t * Real.pi) = -cotpiR A := by
    unfold cotpiR
    rw [Real.tan_eq_sin_div_cos, es, ec, Real.cot_eq_cos_div_sin, div_neg]
  have h0' : 1 / 2 ^ 61 ≤ |Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t * Real.pi)| := by rw [es]; exact h1
  have h1' : 1 / 2 ^ 61 ≤ |Real.cos (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t * Real.pi)| := by
    rw [ec, abs_neg]; exact h0
  have top : |cotpiR A| ≤ 2 ^ 61 := by
    unfold cotpiR
    rw [Real.cot_eq_cos_div_sin, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h0)]
    have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 ^ 61)
    rw [mul_one_div_cancel (by positivity)] at this
    exact (Real.abs_cos_le_one _).trans this
  rw [show cotpiR A = - -cotpiR A by ring]
  have top' : |-cotpiR A| ≤ 2 ^ 61 := by rw [abs_neg]; exact top
  unfold cK
  cases b
  · have H := tanKerN_spec hok hcr hW hi' ft ht hz et.symm h0' h1'
    obtain ⟨f, e⟩ := add_ok H.fq H.fl (by
      have := abs_le_of_sub H.h1
      norm_num at top' this ⊢; linarith only [this, top'])
    simp only [Bool.false_eq_true, ite_false]
    exact last f e H.h1
  · obtain ⟨a1, a2, a3, a4, -⟩ := tauKer_spec hok hcr hr hi' ft ht hz h0' h1'
    rw [et] at a4
    have a4' := a4.trans (mul_le_mul_of_nonneg_right (by norm_num : (47 : ℝ) / 2 ^ 69 ≤ 219 / 2 ^ 69) (abs_nonneg _))
    rw [add_comm] at a4'
    have f := fma_fin a2 a3 a1 (big64 (by
      have := abs_le_of_sub a4'
      norm_num at top' this ⊢; linarith only [this, top']))
    simp only [ite_true]
    exact last f (fma_val f) a4'

/-! ## The poles and the zeros -/

/-- The result where `2x` is an integer, from the index and the word giving the sign of a pole. -/
def exV (ux : BitVec 64) (i : BitVec 32) : Binary64 :=
  if ((i >>> 6) &&& 1#32) = 0#32 then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64 + (((ux >>> 63) + ppTanPar i) <<< 63)).toNat
  else ExecFloat.Binary.ofNatBits (ppTanPar i <<< 63).toNat

/-- `exV`, in the context `[i, t, kf, x, ux]`. -/
def exIR : Exp [.u32, .f64, .f64, .f64, .u64] .f64 :=
  .note (.rem "cotpi at x = n/2 (i = 64*n mod 256).") <|
  .ite (.eq (.and (.shr (v# 0) 6) (.word 1#32)) (.word 0#32))
    (.note (.rem "n even: a pole, the infinity of the sign of x, flipped when n/2 is odd.") <|
    .flag .divByZero (.f64 0)
      (.ofBits64 (.iadd (.word 0x7ff0000000000000#64)
        (.shl (.iadd (.shr (v# 4) 63) (.zext (.and (.shr (v# 0) 7) (.word 1#32)))) 63))))
    (.note (.rem "n odd: the zero of sign bit (i >> 7) & 1.") <|
    .ofBits64 (.shl (.zext (.and (.shr (v# 0) 7) (.word 1#32))) 63))

theorem exIR_eval (i : BitVec 32) (t kf x : Binary64) (ux : BitVec 64) :
    exIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons t (.cons kf (.cons x (.cons ux .nil))))) =
      exV ux i := by
  simp only [exIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

private theorem natAbs2 (n : ℤ) : ((n.natAbs % 2 : ℕ) : ℤ) = n % 2 := by
  rcases Int.natAbs_eq n with h | h <;> omega

/-- The result at `n` and at `n + 1/2`. -/
theorem exV_spec (ux : BitVec 64) {i : BitVec 32} {N : ℤ} (hi : (i.toNat : ℤ) % 256 = 64 * N % 256) :
    (∀ n : ℤ, N = 2 * n → ExecFloat.Binary.toNatBits (exV ux i) =
      0x7ff0000000000000 + (ux.toNat / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
    (∀ n : ℤ, N = 2 * n + 1 → ExecFloat.Binary.toNatBits (exV ux i) = n.natAbs % 2 * 2 ^ 63) := by
  have hu := ux.isLt
  have hi32 := i.isLt
  have h6 : ((i >>> 6) &&& 1#32).toNat = i.toNat / 64 % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hpar : (ppTanPar i).toNat = i.toNat / 128 % 2 := by
    unfold ppTanPar
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hux : (ux >>> 63).toNat = ux.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  constructor
  · intro n hn
    have he : ((i >>> 6) &&& 1#32) = 0#32 := by
      rw [← BitVec.toNat_inj, h6, show (0#32).toNat = 0 from rfl]; omega
    have hn2 := natAbs2 n
    unfold exV
    rw [ite_eq_left_of_eq_true _ _ (eq_true he), BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, hux, hpar,
      Nat.shiftLeft_eq, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl,
      toNatBits_ofNatBits64 _ (Nat.mod_lt _ (by norm_num))]
    omega
  · intro n hn
    have he : ¬ ((i >>> 6) &&& 1#32) = 0#32 := by
      rw [← BitVec.toNat_inj, h6, show (0#32).toNat = 0 from rfl]; omega
    have hn2 := natAbs2 n
    unfold exV
    rw [ite_eq_right_of_eq_false _ _ (eq_false he), BitVec.toNat_shiftLeft, hpar, Nat.shiftLeft_eq,
      toNatBits_ofNatBits64 _ (Nat.mod_lt _ (by norm_num))]
    omega

/-! ## The path -/

/-- The path at `x`, the sign of a pole from `ux`. -/
def core (b : Bool) (T W : List (BitVec 64)) (ux : BitVec 64) (x : Binary64) : Binary64 :=
  if ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) then exV ux (ppIdx (ppRed45 x).2)
  else cK b T W (ppIdx (ppRed45 x).2) (ppRed45 x).1

/-- `core`, on `[x, ux]`. -/
def coreIR (b : Bool) (T W : List (BitVec 64)) : Exp [.f64, .u64] .f64 :=
  .note (.rem "x = K/128 + t with |t| <= 1/256, computed exactly (i = K mod 2^32).") <|
  .let_ "kf" (.add64 (v# 0) (.f64 wC45)) <|
  .let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wC45))) <|
  .let_ "i" (.trunc (.bits64 (v# 1))) <|
  .note (.rem "\nt = 0 and i a multiple of 64: 2*x is an integer, a pole or a zero.") <|
  .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
      (.zext (.and (v# 0) (.word 63#32)))) (.word 1#64)) exIR
    (.note (.rem "\ncot(pi*x) = -tan(pi*x + pi/2): the kernel of tanpi, 64 rows on.") (cKIR b T W))

theorem coreIR_eval (b : Bool) (T W : List (BitVec 64)) (ux : BitVec 64) (x : Binary64) :
    (coreIR b T W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons ux .nil)) = core b T W ux x := by
  unfold coreIR core
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl (exIR_eval _ _ _ _ _) (cKIR_eval b T W _ _ _)

/-- **The path**, on `2^-60 ≤ |x| < 2^43`. -/
theorem core_spec (b : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hr : tabRot T.ws = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (ux : BitVec 64)
    {x : Binary64} (fx : Fin64 x) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|) (hhi : |val x| < 2 ^ 43) :
    ((∀ n : ℤ, 2 * val x ≠ n) → Fin64 (core b T.ws W ux x) ∧
      |val (core b T.ws W ux x) - cotpiR (val x)| ≤ ulp (cotpiR (val x))) ∧
    (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (core b T.ws W ux x) =
      0x7ff0000000000000 + (ux.toNat / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
    (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (core b T.ws W ux x) = n.natAbs % 2 * 2 ^ 63) := by
  obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec fx hlo hhi
  have hex := ppExact45_iff ft vt hidx htb
  have hK : ∀ N : ℤ, 2 * val x = N → K = 64 * N := by
    intro N hN
    have h1 : |(64 * (N : ℝ) - (K : ℝ)) / 128| ≤ 1 / 256 := by
      rw [show (64 * (N : ℝ) - (K : ℝ)) / 128 = val (ppRed45 x).1 by rw [vt]; linarith only [hN]]; exact htb
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at h1
    have h2 : |((64 * N - K : ℤ) : ℝ)| < 1 := by push_cast; linarith only [h1]
    have h3 : |64 * N - K| < 1 := by exact_mod_cast h2
    rw [abs_lt] at h3; omega
  unfold core
  refine ⟨fun hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [ite_eq_right (fun h => by obtain ⟨n, h'⟩ := hex.1 h; exact hn n h')]
    have g := onGrid_val fx
    exact cK_spec b hok hcr hr hW hidx ft vt htb hz
      (sin_pi_lower64_signed g hlo fun n h => hn (2 * n) (by push_cast; linarith only [h]))
      (cos_pi_lower64_signed g fun n h => hn (2 * n + 1) (by push_cast; linarith only [h]))
  · have e : 2 * val x = ((2 * n : ℤ) : ℝ) := by push_cast; linarith only [hn]
    rw [ite_eq_left (hex.2 ⟨_, e⟩)]
    exact (exV_spec ux (N := 2 * n) (by rw [hidx, hK _ e])).1 n rfl
  · have e : 2 * val x = ((2 * n + 1 : ℤ) : ℝ) := by push_cast; linarith only [hn]
    rw [ite_eq_left (hex.2 ⟨_, e⟩)]
    exact (exV_spec ux (N := 2 * n + 1) (by rw [hidx, hK _ e])).2 n rfl

/-- The path at a zero: the pole of the sign of `ux`. -/
theorem core_zero (b : Bool) (T W : List (BitVec 64)) (ux : BitVec 64) {x : Binary64} (fx : Fin64 x)
    (h0 : val x = 0) : ExecFloat.Binary.toNatBits (core b T W ux x) =
      0x7ff0000000000000 + ux.toNat / 2 ^ 63 * 2 ^ 63 := by
  have k : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) ∧ (ppIdx (ppRed45 x).2) = 0#32 := by
    rcases eq_zero_word fx h0 with e | e <;> rw [e] <;> decide +kernel
  unfold core
  rw [ite_eq_left k.1, k.2, (exV_spec ux (i := 0#32) (N := 0) (by decide)).1 0 rfl]
  have := ux.isLt
  simp only [Int.natAbs_zero, add_zero]
  omega

end Mathri.Special.Cotpi.F64
