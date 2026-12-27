/-
The accurate path of `mathri_tan_in` and `mathri_tanpi_in` without FMA outside round-to-nearest:
the word of `Mathri.Tan.accTInCall` (the exact reduction, both integer kernels, their quotient
truncated), computed faster.

* The two kernels read the same series of the reduced argument (`gSer`), and differ only in the
  addition formula (`gTail`).
* There is no long division: the upper end `ub` of the rounding test is within `2^-50` of `tan x`,
  so its word is at most 31 from that of the truncation. Six steps of restoring division from 32
  below it give the truncation, by exact comparisons (`gCand`).

`gTanQC_spec` proves that the program computes the truncated core of `Mathri.Tan.gTanQG` for any
such `ub`; `accTSCall_eval` that the call is a strict truncation of `tan x`. As the C function
`c64_tan_any_accurate`.
-/
module

import Mathri.IR.LinInline
public import Mathri.Tan.F64.AnyMode.NoFma.Cand
public import Mathri.Tan.F64.IN.Acc
public import Mathri.Tan.F64.CR.LinAcc
public import Mathri.Sin.F64.IN.LinAcc
public import Mathri.F64.Scale
public import Mathri.F64.Interval
public import Mathri.Tan.F64.AnyMode.NoFma.Exc
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.SignBit
import all Mathri.Sin.F64.CR.LinKernel
import all Mathri.Tan.F64.CR.AccDiv
import all Mathri.Tan.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Sin.F64.CR.AccTableData Mathri.Cos Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

variable {Γ₀ : List Ty}

/-! ## The core -/

/-- The core of the accurate path, the quotient truncated, with the candidate `hx`. -/
def gTanQC (Bn ax sx hx : ℕ) : Gen ℕ := do
  let o ⇐ Gen.noted
      "\nReduction of |x|: table index, sign and fraction of the reduced argument."
    (gRedB Bn ax)
  let p ⇐ gSer o.2.2
  let ks ⇐ gTail o.1 o.2.1 p.1 p.2
  let c64 ⇐ Gen.noted "\ncos is the sine 64 table entries further (a quarter turn)."
    (Gen.emit (.const 64))
  let j1 ⇐ Gen.emit (.add o.1 c64)
  let c255 ⇐ Gen.emit (.const 255)
  let j ⇐ Gen.emit (.and j1 c255)
  let kc ⇐ gTail j o.2.1 p.1 p.2
  let mask ⇐ Gen.noted "\nNormalize both to 161 bits: S = ns*2^e_s, C = nc*2^e_c."
    (Gen.emit (.const 0xffffffff))
  let zr ⇐ Gen.emit (.const 0)
  let one ⇐ Gen.emit (.const 1)
  let ns ⇐ gNorm mask zr ks.1
  let nc ⇐ gNorm mask zr kc.1
  let q ⇐ Gen.noted
      "\nThe magnitude of the result from the candidate hx, with e_s - e_c from the normalizations."
    (gCand mask one zr ns.1 nc.1 ns.2 nc.2 hx)
  let s1 ⇐ Gen.noted
      "\nThe sign: that of sin, xor that of cos, xor that of x."
    (Gen.emit (.xor ks.2 kc.2))
  let sg ⇐ Gen.emit (.xor s1 sx)
  let s63 ⇐ Gen.emit (.shl sg 63)
  Gen.emit (.add q s63)

set_option maxHeartbeats 2000000 in
/-- **The truncating core as a word program**: under the hypotheses of `gTanQG_spec` and with a
word `hx` whose magnitude is within 31 of that of the truncation, `gTanQC Bn` computes what
`gTanQG gOutZ Bn` does. -/
theorem gTanQC_spec (ρ₀ : Env Γ₀)
    (Bn : ℕ) {ax sx hx E F : ℕ} {A X H : BitVec 64}
    (hAw : A.toNat = E * 2 ^ 52 + F) (hF : F < 2 ^ 52) (he : 844 ≤ E) (he' : E ≤ 2046)
    (hS1 : 2 ^ 162 ≤ (tanKers Bn E (F + 2 ^ 52)).1.1) (hS2 : (tanKers Bn E (F + 2 ^ 52)).1.1 < 2 ^ 225)
    (hC1 : 2 ^ 162 ≤ (tanKers Bn E (F + 2 ^ 52)).2.1) (hC2 : (tanKers Bn E (F + 2 ^ 52)).2.1 < 2 ^ 225)
    (hlo : tanCoreG c64BitsZ (tanKers Bn E (F + 2 ^ 52)).1 (tanKers Bn E (F + 2 ^ 52)).2 false % 2 ^ 63 ≤
      H.toNat % 2 ^ 63 + 31)
    (hhi : H.toNat % 2 ^ 63 ≤
      tanCoreG c64BitsZ (tanKers Bn E (F + 2 ^ 52)).1 (tanKers Bn E (F + 2 ^ 52)).2 false % 2 ^ 63 + 31) :
    Spec ρ₀ (gTanQC Bn ax sx hx) (fun vs => Has vs ax A ∧ Has vs sx (X >>> 63) ∧ Has vs hx H)
      (fun o vs => Has vs o (BitVec.ofNat 64 (tanCoreG c64BitsZ (tanKers Bn E (F + 2 ^ 52)).1
        (tanKers Bn E (F + 2 ^ 52)).2 (decide (X.toNat / 2 ^ 63 = 1))))) := by
  unfold tanKers at hS1 hS2 hC1 hC2 hlo hhi ⊢
  obtain ⟨hR1, hR2⟩ : (c64RedB Bn E (F + 2 ^ 52)).1 < 256 ∧ (c64RedB Bn E (F + 2 ^ 52)).2.2 < 2 ^ 224 :=
    red_bounds_aux _ (Nat.mod_lt _ (by positivity))
  obtain ⟨R, hR⟩ : ∃ R, c64RedB Bn E (F + 2 ^ 52) = R := ⟨_, rfl⟩
  simp only [hR] at hS1 hS2 hC1 hC2 hlo hhi hR1 hR2 ⊢
  generalize hSd : c64Ker R.1 R.2.1 R.2.2 = S at hS1 hS2 hlo hhi ⊢
  generalize hCd : c64Ker ((R.1 + 64) % 256) R.2.1 R.2.2 = C at hC1 hC2 hlo hhi ⊢
  unfold gTanQC
  refine Spec.start fun vs0 ⟨hax, hsx, hhx⟩ => ?_
  refine Spec.gen_step (gRedB_spec ρ₀ Bn (xb := ax) (e := E) (mant := F) hAw hF he he')
    (fun vs hv => hax.mono hv) fun o vs4 e4 ⟨hj, hbit, hf, hf7, hfv⟩ => ?_
  simp only [hR] at hj hbit hfv
  have hJ : (BitVec.ofNat 64 R.1).toNat = R.1 :=
    by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- the series
  refine Spec.gen_step (gSer_spec ρ₀ (f := o.2.2) hf7)
    (fun vs hv => ⟨hf.mono hv, by rw [lval_mono hf hv, hfv]; exact hR2⟩)
    fun p vs4' e4' ⟨hu1, hu8, huv, hub, hsr1, hsr8, hsrv, hsrb⟩ => ?_
  rw [lval_mono hf e4', hfv] at huv hsrv
  -- the kernel of `sin`
  refine Spec.gen_step (gTail_spec ρ₀ (J := BitVec.ofNat 64 R.1) (neg := R.2.1) (by omega) hu8 hsr8
      (huv ▸ hub) (hsrv ▸ hsrb))
    (fun vs hv => ⟨hj.mono (by ext_tac), hbit.mono (by ext_tac), hu1.mono hv,
      by rw [lval_mono hu1 hv, huv], hsr1.mono hv, by rw [lval_mono hsr1 hv, hsrv]⟩)
    fun ks vs5 e5 ⟨hk, hk8, hkv, hks⟩ => ?_
  rw [hJ, ← c64Ker_eq, hSd] at hkv hks
  -- the kernel of `cos`
  refine Spec.emit_step (w := 64) (fun _ _ => rfl) fun c64 vs6 e6 hc64 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 R.1 + 64)
    (fun vs hv => sem_add (hj.mono (by ext_tac)) (hc64.mono hv)) fun j1 vs7 e7 hj1 => ?_
  refine Spec.emit_step (w := 255) (fun _ _ => rfl) fun c255 vs8 e8 hc255 => ?_
  refine Spec.emit_step (w := (BitVec.ofNat 64 R.1 + 64) &&& 255)
    (fun vs hv => sem_and (hj1.mono (by ext_tac)) (hc255.mono hv)) fun jw vs9 e9 hjw => ?_
  have hJC : ((BitVec.ofNat 64 R.1 + 64) &&& 255 : BitVec 64).toNat = (R.1 + 64) % 256 := by
    rw [show (255 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, bv_and_mask _ _ (by norm_num),
      BitVec.toNat_add, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 from rfl]
    omega
  refine Spec.gen_step (gTail_spec ρ₀ (J := (BitVec.ofNat 64 R.1 + 64) &&& 255) (neg := R.2.1)
      (by rw [hJC]; omega) hu8 hsr8 (huv ▸ hub) (hsrv ▸ hsrb))
    (fun vs hv => ⟨hjw.mono hv, hbit.mono (by ext_tac), hu1.mono (by ext_tac),
      by rw [lval_mono hu1 (by ext_tac), huv], hsr1.mono (by ext_tac),
      by rw [lval_mono hsr1 (by ext_tac), hsrv]⟩)
    fun kc vs10 e10 ⟨hkc, hkc8, hkcv, hkcs⟩ => ?_
  rw [hJC, ← c64Ker_eq, hCd] at hkcv hkcs
  -- normalization
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs11 e11 hmask => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs12 e12 hzr => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs12' e12' hone => ?_
  refine Spec.gen_step (gNorm_spec ρ₀ (mask := mask) (zr := zr) (Nl := ks.1) hk8 hS1 hS2)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hzr.mono (by ext_tac), hk.mono (by ext_tac),
      by rw [lval_mono hk (by ext_tac), hkv]⟩)
    fun ns vs13 e13 ⟨hns1, hns2, hns3, hns4⟩ => ?_
  refine Spec.gen_step (gNorm_spec ρ₀ (mask := mask) (zr := zr) (Nl := kc.1) hkc8 hC1 hC2)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hzr.mono (by ext_tac), hkc.mono (by ext_tac),
      by rw [lval_mono hkc (by ext_tac), hkcv]⟩)
    fun nc vs14 e14 ⟨hnc1, hnc2, hnc3, hnc4⟩ => ?_
  obtain ⟨hA1, hA2, hsS, -, -⟩ := tNm_spec hS1 hS2
  obtain ⟨hD1, hD2, hsC, -, -⟩ := tNm_spec hC1 hC2
  -- the quotient
  obtain ⟨hQ1, hQ2, hbits⟩ := tQuo56 hA1 hA2 hD1 hD2
  have htS : tSh S.1 ≤ 64 := hsS
  have htC : tSh C.1 ≤ 64 := hsC
  obtain ⟨sv, hsv⟩ : ∃ sv, sv = if tNm C.1 ≤ tNm S.1 then 3 else 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (sv + 1019 + tSh S.1 - tSh C.1) * 2 ^ 52 + 2 ^ (55 - sv) * tNm S.1 / tNm C.1 :=
    ⟨_, rfl⟩
  have hcore : ∀ sb, tanCoreG c64BitsZ S C sb = (if S.2 ^^ C.2 ^^ sb then 2 ^ 63 else 0) + W := by
    intro sb
    unfold tanCoreG
    rw [hbits, hW, hsv]
    exact c64BitsZ_quo hA1 hA2 hD1 hD2 hsS hsC _
  have hW0 : tanCoreG c64BitsZ S C false = (if S.2 ^^ C.2 then 2 ^ 63 else 0) + W := by
    rw [hcore, Bool.xor_false]
  have hWlt : W < 2 ^ 63 := by
    have h1 : 2 ^ (55 - sv) * tNm S.1 / tNm C.1 < 2 ^ 56 := by
      rw [Nat.div_lt_iff_lt_mul (lt_of_lt_of_le (by positivity) hD1)]
      calc 2 ^ (55 - sv) * tNm S.1 ≤ 2 ^ 53 * tNm S.1 := Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by norm_num) (by rw [hsv]; split_ifs <;> omega))
        _ < 2 ^ 53 * 2 ^ 161 := Nat.mul_lt_mul_of_pos_left hA2 (by positivity)
        _ ≤ 2 ^ 56 * 2 ^ 160 := by norm_num
        _ ≤ 2 ^ 56 * tNm C.1 := Nat.mul_le_mul_left _ hD1
    have h2 : (sv + 1019 + tSh S.1 - tSh C.1) * 2 ^ 52 ≤ 1086 * 2 ^ 52 :=
      Nat.mul_le_mul_right _ (by have : sv ≤ 3 := (by rw [hsv]; split_ifs <;> omega); omega)
    omega
  have hlo' : W ≤ H.toNat % 2 ^ 63 + 31 := by
    rw [hW0, show ((if S.2 ^^ C.2 then 2 ^ 63 else 0) + W) % 2 ^ 63 = W by split_ifs <;> omega] at hlo; exact hlo
  have hhi' : H.toNat % 2 ^ 63 ≤ W + 31 := by
    rw [hW0, show ((if S.2 ^^ C.2 then 2 ^ 63 else 0) + W) % 2 ^ 63 = W by split_ifs <;> omega] at hhi; exact hhi
  refine Spec.gen_step (gCand_spec ρ₀ (mask := mask) (one := one) (zr := zr) (es := ns.2) (ec := nc.2)
      (hx := hx) (A := ns.1) (D := nc.1) (H := H) hns2 hnc2 hA1 hA2 hD1 hD2 htS htC hsv hW hlo' hhi')
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), hzr.mono (by ext_tac),
      hns1.mono (by ext_tac), by rw [lval_mono hns1 (by ext_tac), hns3],
      hnc1.mono hv, by rw [lval_mono hnc1 hv, hnc3], hns4.mono (by ext_tac), hnc4.mono hv,
      hhx.mono (by ext_tac)⟩)
    fun q vs15 e15 hq => ?_
  -- the sign
  refine Spec.emit_step (w := if (S.2 ^^ C.2) then 1 else 0)
    (fun vs hv => by rw [sem_xor (hks.mono (by ext_tac)) (hkcs.mono (by ext_tac)), sgn_word_xor])
    fun s1 vs16 e16 hs1 => ?_
  refine Spec.emit_step (w := if ((S.2 ^^ C.2) ^^ decide (X.toNat / 2 ^ 63 = 1)) then 1 else 0)
    (fun vs hv => by rw [sem_xor (hs1.mono hv) (hsx.mono (by ext_tac)), sign_xor])
    fun sg vs17 e17 hsg => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64
      (if (S.2 ^^ C.2 ^^ decide (X.toNat / 2 ^ 63 = 1)) then 2 ^ 63 else 0))
    (fun vs hv => by
      rw [sem_shl (hsg.mono hv)]
      cases (S.2 ^^ C.2 ^^ decide (X.toNat / 2 ^ 63 = 1)) <;> rfl) fun s63 vs18 e18 h63 => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (w := BitVec.ofNat 64
      (tanCoreG c64BitsZ S C (decide (X.toNat / 2 ^ 63 = 1)))) (fun _ _ _ => trivial))
    (fun vs hv => ⟨?_, trivial⟩) fun o vs hv h => h.1
  rw [sem_add (hq.mono (by ext_tac)) (h63.mono hv), ← BitVec.ofNat_add, hcore, Nat.add_comm]

/-! ## Words and values -/

theorem wordAbs_succ (n : ℕ) : wordAbs n * (1 + 1 / 2 ^ 53) ≤ wordAbs (n + 1) ∧
    wordAbs (n + 1) ≤ wordAbs n * (1 + 1 / 2 ^ 52) := by
  unfold wordAbs
  have hf : n % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hM1 : (2 : ℝ) ^ 52 ≤ M := by rw [hM]; exact_mod_cast Nat.le_add_right _ _
  have hM2 : M + 1 ≤ 2 ^ 53 := by
    rw [hM]; exact_mod_cast (show 2 ^ 52 + n % 2 ^ 52 + 1 ≤ 2 ^ 53 by omega)
  have key : ((2 ^ 52 + (n + 1) % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((((n + 1) / 2 ^ 52 : ℕ) : ℤ) - 1075) =
      (M + 1) * 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
    rcases (by omega : n % 2 ^ 52 + 1 < 2 ^ 52 ∨ n % 2 ^ 52 + 1 = 2 ^ 52) with h | h
    · have e1 : (n + 1) % 2 ^ 52 = n % 2 ^ 52 + 1 := by omega
      have e2 : (n + 1) / 2 ^ 52 = n / 2 ^ 52 := by omega
      rw [e1, e2, hM]; push_cast; ring
    · have e1 : (n + 1) % 2 ^ 52 = 0 := by omega
      have e2 : (n + 1) / 2 ^ 52 = n / 2 ^ 52 + 1 := by omega
      have e3 : M + 1 = 2 ^ 53 := by
        rw [hM]; exact_mod_cast (show 2 ^ 52 + n % 2 ^ 52 + 1 = 2 ^ 53 by omega)
      rw [e1, e2, e3, show ((((n / 2 ^ 52 + 1 : ℕ)) : ℤ) - 1075) = (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) + 1 by
        push_cast; ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast; ring
  rw [key, ← hM]
  have hp : (0 : ℝ) ≤ 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) := (two_zpow_pos _).le
  constructor
  · rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hp
    linarith only [hM2]
  · rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hp
    linarith only [hM1]

theorem wordAbs_add_ge (n : ℕ) : ∀ k : ℕ, wordAbs n * (1 + k / 2 ^ 53) ≤ wordAbs (n + k)
  | 0 => by simp
  | k + 1 => by
      have ih := wordAbs_add_ge n k
      refine le_trans ?_ (wordAbs_succ (n + k)).1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
      have h0 := wordAbs_pos n
      have : (1 + ((k + 1 : ℕ) : ℝ) / 2 ^ 53) ≤ (1 + (k : ℝ) / 2 ^ 53) * (1 + 1 / 2 ^ 53) := by
        have : (0 : ℝ) ≤ (k : ℝ) / 2 ^ 53 * (1 / 2 ^ 53) := by positivity
        push_cast; linear_combination this
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this h0.le

/-- The word of a double within `2^-50` of `v` is within 31 of that of the truncation of `|v|`. -/
theorem word_near {z : ℕ} {v : ℝ} {u : Binary64} (hu : Fin64 u) (hz1 : 957 * 2 ^ 52 ≤ z)
    (h1 : wordAbs z < |v|) (h2 : |v| < wordAbs (z + 1)) (hun : |val u - v| ≤ 1 / 2 ^ 50 * |v|) :
    z ≤ ExecFloat.Binary.toNatBits u % 2 ^ 63 + 31 ∧
      ExecFloat.Binary.toNatBits u % 2 ^ 63 ≤ z + 31 := by
  obtain ⟨H, hH⟩ : ∃ H, H = ExecFloat.Binary.toNatBits u % 2 ^ 63 := ⟨_, rfl⟩
  rw [← hH]
  have hz0 := wordAbs_pos z
  have hv0 : 0 < |v| := hz0.trans h1
  have hu1 : |val u| ≤ |v| * (1 + 1 / 2 ^ 50) := by
    have := abs_sub_abs_le_abs_sub (val u) v; linarith only [this, hun]
  have hu2 : |v| * (1 - 1 / 2 ^ 50) ≤ |val u| := by
    have := abs_sub_abs_le_abs_sub v (val u)
    rw [abs_sub_comm] at this; linarith only [this, hun]
  have hHn : 2 ^ 52 ≤ H := by
    by_contra hc
    have a := abs_val_lt_of_word (x := u) (by omega)
    have b : (2 : ℝ) ^ (-66 : ℤ) ≤ wordAbs z := by
      refine le_trans ?_ (wordAbs_bounds z).1
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have c : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-66 : ℤ) * (1 - 1 / 2 ^ 50) := by norm_num
    have d := mul_le_mul_of_nonneg_right (b.trans h1.le) (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50)
    exact absurd (lt_of_lt_of_le a (c.trans (d.trans hu2))) (lt_irrefl _)
  have hw : |val u| = wordAbs H := by
    rw [val_word hu (by omega), ← hH, abs_mul, abs_of_pos (wordAbs_pos H)]
    split_ifs <;> simp
  have hU := wordAbs_pos H
  constructor
  · by_contra hc
    have a := wordAbs_add_ge H 32
    have b : wordAbs (H + 32) ≤ wordAbs z := by
      rcases (by omega : H + 32 = z ∨ H + 32 < z) with h | h
      · rw [h]
      · exact (wordAbs_lt (by omega) h).le
    have c := mul_le_mul_of_nonneg_right (show |v| * (1 - 1 / 2 ^ 50) ≤ wordAbs H by rw [← hw]; exact hu2)
      (by norm_num : (0 : ℝ) ≤ 1 + 32 / 2 ^ 53)
    have d : |v| ≤ |v| * (1 - 1 / 2 ^ 50) * (1 + 32 / 2 ^ 53) := by
      rw [mul_assoc]; exact le_mul_of_one_le_right hv0.le (by norm_num)
    push_cast at a
    linarith only [a, b, c, d, h1]
  · by_contra hc
    have a := wordAbs_add_ge z 32
    have b : wordAbs (z + 32) ≤ wordAbs H := by
      rcases (by omega : z + 32 = H ∨ z + 32 < H) with h | h
      · rw [h]
      · exact (wordAbs_lt (by omega) h).le
    have c : |v| < wordAbs z * (1 + 1 / 2 ^ 52) := h2.trans_le (wordAbs_succ z).2
    have d := mul_le_mul_of_nonneg_right c.le (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 50)
    have e : wordAbs z * (1 + 1 / 2 ^ 52) * (1 + 1 / 2 ^ 50) < wordAbs z * (1 + 32 / 2 ^ 53) := by
      rw [mul_assoc]; exact mul_lt_mul_of_pos_left (by norm_num) hz0
    push_cast at a
    rw [hw] at hu1
    linarith only [a, b, d, e, hu1]

/-- The magnitude of the truncated core, from its strict truncation of `v`. -/
theorem tanCore_mag {S C : ℕ × Bool} {sx : Bool} {v : ℝ} (hS1 : 2 ^ 162 ≤ S.1) (hS2 : S.1 < 2 ^ 225)
    (hC1 : 2 ^ 162 ≤ C.1) (hC2 : C.1 < 2 ^ 225) (hlt : tanCoreG c64BitsZ S C sx < 2 ^ 64)
    (htr : TruncOK (ExecFloat.Binary.ofNatBits (tanCoreG c64BitsZ S C sx) : Binary64) v) :
    957 * 2 ^ 52 ≤ tanCoreG c64BitsZ S C false % 2 ^ 63 ∧
      wordAbs (tanCoreG c64BitsZ S C false % 2 ^ 63) < |v| ∧
      |v| < wordAbs (tanCoreG c64BitsZ S C false % 2 ^ 63 + 1) := by
  obtain ⟨hA1, hA2, hsS, -, -⟩ := tNm_spec hS1 hS2
  obtain ⟨hD1, hD2, hsC, -, -⟩ := tNm_spec hC1 hC2
  obtain ⟨-, -, hbits⟩ := tQuo56 hA1 hA2 hD1 hD2
  obtain ⟨sv, hsv⟩ : ∃ sv, sv = if tNm C.1 ≤ tNm S.1 then 3 else 2 := ⟨_, rfl⟩
  have hsv23 : 2 ≤ sv ∧ sv ≤ 3 := by rw [hsv]; split_ifs <;> omega
  obtain ⟨W, hW⟩ : ∃ W, W = (sv + 1019 + tSh S.1 - tSh C.1) * 2 ^ 52 + 2 ^ (55 - sv) * tNm S.1 / tNm C.1 :=
    ⟨_, rfl⟩
  have hcore : ∀ sb, tanCoreG c64BitsZ S C sb = (if S.2 ^^ C.2 ^^ sb then 2 ^ 63 else 0) + W := by
    intro sb
    unfold tanCoreG
    rw [hbits, hW, hsv]
    exact c64BitsZ_quo hA1 hA2 hD1 hD2 hsS hsC _
  have hM : 2 ^ (55 - sv) * tNm S.1 / tNm C.1 < 2 ^ 56 := by
    rw [Nat.div_lt_iff_lt_mul (lt_of_lt_of_le (by positivity) hD1)]
    calc 2 ^ (55 - sv) * tNm S.1 ≤ 2 ^ 53 * tNm S.1 := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 2 ^ 53 * 2 ^ 161 := Nat.mul_lt_mul_of_pos_left hA2 (by positivity)
      _ ≤ 2 ^ 56 * 2 ^ 160 := by norm_num
      _ ≤ 2 ^ 56 * tNm C.1 := Nat.mul_le_mul_left _ hD1
  have hW1 : 957 * 2 ^ 52 ≤ W := by
    have h1 : 957 * 2 ^ 52 ≤ (sv + 1019 + tSh S.1 - tSh C.1) * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    rw [hW]; exact le_trans h1 (Nat.le_add_right _ _)
  have hW2 : W < 1200 * 2 ^ 52 := by
    have h1 : (sv + 1019 + tSh S.1 - tSh C.1) * 2 ^ 52 ≤ 1086 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hz : tanCoreG c64BitsZ S C false % 2 ^ 63 = W := by
    rw [hcore]; split_ifs <;> omega
  have hZ : tanCoreG c64BitsZ S C sx % 2 ^ 63 = W := by
    rw [hcore]; split_ifs <;> omega
  rw [hz]
  obtain ⟨fc, -, hcv, hup, -⟩ := htr
  have eb := toNatBits_ofNatBits64 _ hlt
  have ec : |val (ExecFloat.Binary.ofNatBits (tanCoreG c64BitsZ S C sx) : Binary64)| = wordAbs W := by
    rw [val_word fc (by rw [eb, hZ]; omega), eb, hZ, abs_mul, abs_of_pos (wordAbs_pos W)]
    split_ifs <;> simp
  have hn : W + 1 < 2 ^ 64 := by omega
  have en := toNatBits_ofNatBits64 _ hn
  have fn := fin_ofNatBits (W + 1) hn (by omega)
  have vn : |val (ExecFloat.Binary.ofNatBits (W + 1) : Binary64)| = wordAbs (W + 1) := by
    rw [val_word fn (by rw [en]; omega), en, Nat.mod_eq_of_lt (by omega : W + 1 < 2 ^ 63), abs_mul,
      abs_of_pos (wordAbs_pos _)]
    split_ifs <;> simp
  refine ⟨hW1, ec ▸ hcv, vn ▸ hup _ fn ?_⟩
  rw [ec, vn]; exact wordAbs_lt (by omega) (Nat.lt_succ_self _)

/-! ## The accurate path -/

/-- The accurate path of `tan_in`, from the word `xb` of `x` and the word `hx` of a double near
`tan x`. -/
def gAccTS (xb hx : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of the interval tan: split x into ax and the sign sx,"
    (Gen.noted "then truncate the quotient sin/cos toward zero." <|
      Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xb c)
  let sx ⇐ Gen.emit (.shr xb 63)
  gTanQC c64Bn ax sx hx

/-- The accurate path of `tan_in` on the input words `inp 0` (of `x`) and `inp 1` (of the
candidate). -/
def gAccTSX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  let h ⇐ Gen.emit (.inp 1)
  gAccTS x h

/-- The accurate path of `tan_in` as MathriIR, on the two words on top of the context. -/
def accTSIR (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccTSX 0).1 (gAccTSX 0).2

/-- **The accurate path from a candidate** (axiom `Mathri.TMD.tan_in_tmd`): as `accTZIR_eval`, for
the word of a double `u` within `2^-50` of `tan x`. -/
theorem accTSIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {x u : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hw1 : ρ.word 1 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.tanInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) (hu : Fin64 u)
    (hun : |val u - Real.tan (val x)| ≤ 1 / 2 ^ 50 * |Real.tan (val x)|) :
    TruncOK ((accTSIR Γ).evalP pool ρ) (Real.tan (val x)) := by
  obtain ⟨H, hHd⟩ : ∃ H, H = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) := ⟨_, rfl⟩
  rw [← hHd] at hw1
  have hHt : H.toNat % 2 ^ 63 = ExecFloat.Binary.toNatBits u % 2 ^ 63 := by
    rw [hHd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 u)]
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hS1, hS2, hC1, hC2⟩ := tanAcc_bounds hx hlo
  obtain ⟨hlt, htr⟩ := tanAccZ_word hx hlo hne
  rw [← hX] at he he' hS1 hS2 hC1 hC2 hlt htr
  have hK : tanKers c64Bn (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52) =
      (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52),
        c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)) := rfl
  obtain ⟨mz, ml, mu⟩ := tanCore_mag (sx := decide (X.toNat / 2 ^ 63 = 1)) hS1 hS2 hC1 hC2 hlt htr
  obtain ⟨mlo, mhi⟩ := word_near hu mz ml mu hun
  rw [← hHt] at mlo mhi
  have hS : Spec ρ gAccTSX (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64 (tanCoreG c64BitsZ
        (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52))
        (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52))
        (decide (X.toNat / 2 ^ 63 = 1))))) := by
    unfold gAccTSX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := H) (fun _ _ => by rw [← hw1]; rfl) fun hb vs1' e1' hhb => ?_
    refine Spec.last ?_ (fun vs hv => (⟨hxb.mono (by ext_tac), hhb.mono hv⟩ :
      Has vs xb X ∧ Has vs hb H)) fun _ _ _ h => h
    unfold gAccTS
    refine Spec.start fun vs2 ⟨hx2, hh2⟩ => ?_
    refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs3 e3 hc => ?_
    refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
      (fun vs hv => sem_and (hx2.mono (by ext_tac)) (hc.mono hv)) fun ax vs4 e4 hax => ?_
    refine Spec.emit_step (w := X >>> 63) (fun vs hv => sem_shr (hx2.mono (by ext_tac)) 63)
      fun sx vs5 e5 hsx => ?_
    have h := gTanQC_spec ρ c64Bn (ax := ax) (sx := sx) (hx := hb) (X := X) (H := H)
      (E := X.toNat / 2 ^ 52 % 2048) (F := X.toNat % 2 ^ 52)
      (abs_word X) (Nat.mod_lt _ (by positivity)) (by omega) he'
      (by rw [hK]; exact hS1) (by rw [hK]; exact hS2) (by rw [hK]; exact hC1) (by rw [hK]; exact hC2)
      (by rw [hK]; exact mlo) (by rw [hK]; exact mhi)
    rw [hK] at h
    exact Spec.last h (fun vs hv => ⟨hax.mono (by ext_tac), hsx.mono hv, hh2.mono (by ext_tac)⟩)
      fun _ _ _ h => h
  unfold accTSIR
  generalize hG : gAccTSX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (fun r => TruncOK r (Real.tan (val x)))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact htr

set_option compiler.extract_closed false in
/-- The accurate path of `tan_in` without FMA outside round-to-nearest, as the C function
`c64_tan_any_accurate`, on the words of the candidate and of `x` on top of the context. -/
def accTSCall (Γ : List Ty) : Exp (.u64 :: .u64 :: Γ) .f64 :=
  .call (ps := [.u64, .u64]) (params := ["hb", "ux"]) "c64_tan_any_accurate" .cold (accTSIRG (accTSIR _))
    (.tcons (v# 0) (.tcons (v# 1) .tnil))

attribute [local irreducible] accTSIR in
set_option exponentiation.threshold 256 in
private theorem call_top2 {Γ : List Ty} {t : Ty} {prm : List String} (pool : ℕ → FloatLib.Floats.Binary32)
    (name : String) (h : Inline) (body : Exp [.u64, .u64] t) (a b : BitVec 64) (ρ : Env Γ) :
    (Exp.call (ps := [.u64, .u64]) (params := prm) name h body (.tcons (v# 0) (.tcons (v# 1) .tnil))).evalP
        pool (.cons b (.cons a ρ)) = body.evalP pool (.cons a (.cons b .nil)) := rfl

attribute [local irreducible] accTSIR in
theorem accTSCall_top (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (a b : BitVec 64) (ρ : Env Γ) :
    (accTSCall Γ).evalP pool (.cons b (.cons a ρ)) = (accTSCall []).evalP pool (.cons b (.cons a .nil)) := by
  rw [accTSCall, accTSCall, call_top2, call_top2]

/-- **It is a strict truncation of `tan x`** (axiom `Mathri.TMD.tan_in_tmd`), on the word of a
finite `x` with `|x| ≥ 2^-27` and that of a double within `2^-50` of `tan x`. -/
theorem accTSCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty}
    (ρ : Env (.u64 :: .u64 :: Γ)) {x u : Binary64}
    (hw : ρ.word 1 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hw0 : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) (hu : Fin64 u)
    (hun : |val u - Real.tan (val x)| ≤ 1 / 2 ^ 50 * |Real.tan (val x)|) :
    TruncOK ((accTSCall Γ).evalP pool ρ) (Real.tan (val x)) := by
  cases ρ with
  | cons b ρ =>
  cases ρ with
  | cons w ρ =>
  have eb : b = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) := (word_cons_zero _ _).symm.trans hw0
  have ew : w = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) := by
    refine Eq.trans ?_ hw
    exact (word_cons_zero ρ w).symm
  subst eb ew
  rw [accTSCall, call_top2]
  exact accTSIRG_eval pool (fun ρ hw hw1 hne => accTSIR_eval pool ρ hw hw1 hx hlo hne hu hun) hx

end Mathri.Tan
