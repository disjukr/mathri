/-
`sin` as an unevaluated sum of two, with FMA or without, as `Mathri.F64.FmaChoice` says.

With FMA the pair kernel is that of the first stage of the correctly rounded `sin` (`Mathri.Sin.qkKer`,
`qkP_ok`), and the reductions are those of `mathri_sin_p0`: Cody–Waite below `2^30`, Payne–Hanek from
there on (`sinAPf`). Without FMA they are those of `Mathri.Special.Sin.F64.NoFma.AbsPair`. `sinKerC` is
the kernel and `sinAPC` the whole of `sin a`, `a ≥ 2^-27`, of the build the choice names; both builds
keep the same bounds (`sinKerC_ok`, `sinAPC_spec`).
-/
module

public import Mathri.F64.ProdE
public import Mathri.Special.Sin.F64.NoFma.AbsPair
public import Mathri.Sin.F64.CR.QuickFn
public import Mathri.Sin.F64.FnIR
import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
import Mathri.F64.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Sin

open Mathri.IR Mathri.Sin Mathri.F64 Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **A pair kernel's promise**: on a reduction within `2^-69·|r| + 2^-128`, `h + l` within
`41·2^-64` relative of `sin X` and `|l| ≤ 2^-10·|sin X|`. -/
def SinKerOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 128 → 1 / 2 ^ 61 ≤ |Real.sin X| →
    Fin64 (ker i rh rl).1 ∧ Fin64 (ker i rh rl).2 ∧
      |val (ker i rh rl).1 + val (ker i rh rl).2 - Real.sin X| ≤ 41 / 2 ^ 64 * |Real.sin X| ∧
      |val (ker i rh rl).2| ≤ 1 / 2 ^ 10 * |Real.sin X|

/-! ## With FMA -/

/-- The kernel of the first stage of the correctly rounded `sin`, on `rh + rl`. -/
def sinKerF (i : BitVec 32) (rh rl : Binary64) : Binary64 × Binary64 :=
  qkKer Mathri.Sin.F64.TableData.T.ws i rh rl (rh + rl)

/-- The sizes of the parts: `v` the sum, `l` its low part, `ρ` and `L` the reduced argument and its
low part. -/
private theorem qk_size {k : ℤ} {X r ρ L v l : ℝ}
    (hv : |v - (Real.sin (k * Real.pi / 128) * Real.cos ρ + Real.cos (k * Real.pi / 128) * Real.sin ρ)| ≤
      1 / 9007199254740992 * (563 / 100 * (|Real.sin (k * Real.pi / 128)| * (ρ * ρ)) +
        221 / 100 * (|ρ| * (ρ * ρ)) + 41 / 10 * |L|) +
        1 / 2 ^ 97 * (|Real.sin (k * Real.pi / 128)| + |ρ|) + 1 / 2 ^ 170)
    (hl : |l| ≤ 502 / 1000 * (|Real.sin (k * Real.pi / 128)| * (ρ * ρ)) +
      168 / 1000 * (|ρ| * (ρ * ρ)) + 101 / 100 * |L| +
        1 / 2 ^ 47 * (|Real.sin (k * Real.pi / 128)| + |ρ|) + 1 / 2 ^ 170)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) (hρ1 : |ρ| ≤ 1 / 81)
    (hred : |ρ - r| ≤ 8 / 2 ^ 69 * |Real.sin X|) (hL : |L| ≤ 1 / 2 ^ 14 * |Real.sin X|)
    (hlow : 1 / 2 ^ 70 ≤ |Real.sin X|) :
    |v - Real.sin X| ≤ 168 / 2 ^ 69 * |Real.sin X| ∧ |l| ≤ 1 / 4000 * |Real.sin X| := by
  have hge := qk_sin_ge k hr
  rw [← hX] at hge
  set a := k * Real.pi / 128 with ha
  set s := Real.sin X with hs
  have hs0 := abs_nonneg s
  have hS : |Real.sin a| ≤ 2011 / 1000 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le a (a + r)
    rw [show a - (a + r) = -r by ring, abs_neg, ← hX] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin a) s
    linarith only [h1, h2, hge, hs0]
  have hρb : |ρ| ≤ 1011 / 1000 * |s| := by
    have := abs_le_of_sub hred; linarith only [this, hge, hs0]
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hX0 := mul_self_nonneg ρ
  have q1 : |Real.sin a| * (ρ * ρ) ≤ 2011 / 1000 * |s| * (1 / 6561) :=
    mul_le_mul hS h1 hX0 (by positivity)
  have q2 : |ρ| * (ρ * ρ) ≤ 1011 / 1000 * |s| * (1 / 6561) :=
    mul_le_mul hρb h1 hX0 (by positivity)
  have hsr : |Real.sin (a + ρ) - s| ≤ 8 / 2 ^ 69 * |s| := by
    have h := Real.abs_sin_sub_sin_le (a + ρ) (a + r)
    rw [← hX, show a + ρ - (a + r) = ρ - r by ring] at h
    exact h.trans hred
  constructor
  · rw [← Real.sin_add] at hv
    have e : v - s = (v - Real.sin (a + ρ)) + (Real.sin (a + ρ) - s) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [hv, hsr, q1, q2, hS, hρb, hL, hlow, hs0]
  · linarith only [hl, q1, q2, hS, hρb, hL, hlow, hs0]

set_option maxRecDepth 10000 in
/-- **The kernel with FMA** keeps the pair kernel's promise. -/
theorem sinKerF_ok : SinKerOK sinKerF := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  have hr1 : |r| ≤ 12285 / 1000000 := by
    have := Real.pi_lt_d4
    refine hr.trans ?_
    norm_num at this ⊢
    linarith only [this]
  have hsr : 99 / 100 * |r| ≤ |Real.sin X| := by rw [hX]; exact qk_sin_ge K hr
  have hr0 := abs_nonneg r
  have hρ : |val rh + val rl| ≤ 1 / 81 := by
    have := abs_le_of_sub hred
    norm_num at this hr1 ⊢
    linarith only [this, hr1, hr0]
  have hl2 : |val rl| ≤ 1 / 2 := by
    have : |val rl| ≤ 1 / 2 ^ 51 * (1 / 80) + 1 / 2 ^ 76 :=
      hl.trans (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl)
    exact this.trans (by norm_num)
  have rn := round_err (val rh + val rl)
  have hu : u = 1 / 9007199254740992 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 1000 := by
    show (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 1000; norm_num
  rw [hu] at rn
  have fr : Fin64 (rh + rl) := add_fin frh frl (by
    refine hρ.trans (le_trans (show (1 : ℝ) / 81 ≤ 2 ^ (0 : ℤ) by norm_num) ?_)
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hrv : |val (rh + rl) - (val rh + val rl)| ≤
      3 / 2 * (1 / 9007199254740992) * |val rh + val rl| + 1 / 2 ^ 190 := by
    rw [add_val fr]
    have h0 := abs_nonneg (val rh + val rl)
    have k : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 190 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [rn, hη, k, h0]
  obtain ⟨fh, fl, hv, hlo⟩ := qkKer_spec Mathri.Sin.F64.TableData.T_ok d1TabCR_ok (K := K) hi frh frl fr
    hh hrh0 hρ hl2 hrv
  -- the sizes, against `sin X`
  have hred8 : |val rh + val rl - r| ≤ 8 / 2 ^ 69 * |Real.sin X| := by
    have h1 : (1 : ℝ) / 2 ^ 128 ≤ 4 / 2 ^ 69 * |Real.sin X| :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left hlow (by positivity))
    have h2 : |r| ≤ 2 * |Real.sin X| := by linarith only [hsr, hr0]
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ 69 by positivity)
    have h4 := abs_nonneg (Real.sin X)
    linarith only [hred, h1, h3, h4]
  have hL : |val rl| ≤ 1 / 2 ^ 14 * |Real.sin X| := by
    have h1 : (1 : ℝ) / 2 ^ 76 ≤ 1 / 2 ^ 15 * |Real.sin X| :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left hlow (by positivity))
    have h2 : |val rh| ≤ |val rh + val rl| + |val rl| := by
      have := abs_sub (val rh + val rl) (val rl); rwa [add_sub_cancel_right] at this
    have h3 : |val rh + val rl| ≤ 3 * |Real.sin X| := by
      have := abs_le_of_sub hred8
      have h4 := abs_nonneg (Real.sin X)
      norm_num at this
      linarith only [this, hsr, h4]
    have h4 : |val rl| ≤ 1 / 80 := hl.trans (by
      have : |val rl| ≤ 1 / 2 ^ 51 * (1 / 80) + 1 / 2 ^ 76 :=
        hl.trans (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl)
      have := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
      exact (add_le_add this le_rfl).trans (by norm_num))
    have h0 := abs_nonneg (val rl)
    have h5 := abs_nonneg (Real.sin X)
    norm_num at hl h1 ⊢
    linarith only [hl, h1, h2, h3, h0, h5]
  obtain ⟨e1, e2⟩ := qk_size (k := K) hv hlo hX hr hρ hred8 hL (le_trans (by norm_num) hlow)
  have h0 := abs_nonneg (Real.sin X)
  refine ⟨fh, fl, e1.trans (mul_le_mul_of_nonneg_right (by norm_num) h0),
    e2.trans (mul_le_mul_of_nonneg_right (by norm_num) h0)⟩

/-- The kernel as a program, the call of `trig64_quick`. In the context `[rl, rh, i, …]`. -/
def sinPairKerF {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  qkCall Mathri.Sin.F64.TableData.T.ws (v# 2) (v# 1) (v# 0) (.add64 (v# 1) (v# 0))

theorem sinPairKerF_eval : PairIR sinPairKerF sinKerF := by
  intro Γ i rh rl ρ
  unfold sinPairKerF sinKerF
  rw [qkCall_eval]
  rfl

/-- Cody–Waite (`d1CWF`), then the kernel, in the context `[aw, a]`. -/
def sinAPfCW : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "\nCody-Waite reduction: a = k*pi/128 + rh + rl, k the integer nearest to a*128/pi.") <|
  .let_ "kf0" (.fma64 (v# 2) (.f64 wMK) (.f64 Mathri.Sin.wC))
  (.let_ "kf" (.sub64 (v# 0) (.f64 Mathri.Sin.wC))
  (.let_ "r1" (.fma64 (v# 0) (.f64 wNP1) (v# 4))
  (.let_ "w" (.mul64 (v# 1) (.f64 wP2))
  (.let_ "we" (.fma64 (v# 2) (.f64 wP2) (.neg64 (v# 0)))
  (.let_ "i" (.trunc (.bits64 (v# 4)))
  (.let_ "rh" (.sub64 (v# 3) (v# 2))
  (.let_ "rl" (.sub64 (.sub64 (.sub64 (v# 4) (v# 0)) (v# 3)) (.fma64 (v# 5) (.f64 wP3) (v# 2)))
    sinPairKerF)))))))

theorem sinAPfCW_eval (aw uw : BitVec 64) (a : Binary64) :
    sinAPfCW.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons aw (.cons uw (.cons a .nil))) =
      ((sinKerF ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d1CWF a).1)).setWidth 32) (d1CWF a).2.1
          (d1CWF a).2.2).1,
        (sinKerF ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d1CWF a).1)).setWidth 32) (d1CWF a).2.1
          (d1CWF a).2.2).2, ()) := by
  simp only [sinAPfCW, Exp.evalP, Env.get]
  rw [sinPairKerF_eval]
  rfl

/-- Payne–Hanek (`d1PHR`), then the kernel, in the context `[aw, uw, a]`. -/
def sinAPfPH : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (names := ["i", "rh", "rl"]) d1PHRIR sinPairKerF

theorem sinAPfPH_eval (a : Binary64) :
    sinAPfPH.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) (.cons a .nil))) =
      ((sinKerF (d1PHR a).1 (d1PHR a).2.1 (d1PHR a).2.2).1,
        (sinKerF (d1PHR a).1 (d1PHR a).2.1 (d1PHR a).2.2).2, ()) := by
  simp only [sinAPfPH, Exp.evalP, d1PHRIR_eval, Env.pushT, List.reverseAux]
  exact sinPairKerF_eval _ _ _ _

/-- `sin a ≈ h + l`, `a ≥ 2^-27`, with FMA. -/
def sinAPf (a : Binary64) : Binary64 × Binary64 :=
  if (bits64 a &&& 0x7fffffffffffffff#64).toNat < (0x41d0000000000000#64).toNat then
    sinKerF ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d1CWF a).1)).setWidth 32) (d1CWF a).2.1
      (d1CWF a).2.2
  else sinKerF (d1PHR a).1 (d1PHR a).2.1 (d1PHR a).2.2

/-- The program of `sinAPf`, on its argument. -/
def sinAPfBody : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ "" (.bits64 (v# 0))
  (.let_ "" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.ult (v# 0) (.word (0x41d0000000000000#64))) sinAPfCW sinAPfPH))

/-- The program of `sinAPf` as a C function. -/
def sinAPfIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) "sin_abs_pair" .dontCare sinAPfBody (.tcons a .tnil)

theorem sinAPfBody_eval (a : Binary64) :
    sinAPfBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a .nil) =
      ((sinAPf a).1, (sinAPf a).2, ()) := by
  unfold sinAPfBody sinAPf
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [sinAPfCW_eval, sinAPfPH_eval]
  split_ifs <;> rfl

/-- **`sin a` as a pair**, for a finite `a ≥ 2^-27`, with FMA. -/
theorem sinAPf_spec {a : Binary64} (ha : Fin64 a) (hlo : 1 / 2 ^ 27 ≤ val a) :
    Fin64 (sinAPf a).1 ∧ Fin64 (sinAPf a).2 ∧
      |val (sinAPf a).1 + val (sinAPf a).2 - Real.sin (val a)| ≤ 41 / 2 ^ 64 * |Real.sin (val a)| ∧
      |val (sinAPf a).2| ≤ 1 / 2 ^ 10 * |Real.sin (val a)| ∧ 1 / 2 ^ 61 ≤ |Real.sin (val a)| := by
  have habs : |val a| = val a := abs_of_pos (lt_of_lt_of_le (by positivity) hlo)
  have hlo' : 1 / 2 ^ 27 ≤ |val a| := by rw [habs]; exact hlo
  have hlow : 1 / 2 ^ 61 ≤ |Real.sin (val a)| := by
    obtain ⟨-, -, -, -, h⟩ := sinAP_spec ha hlo
    exact h
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  unfold sinAPf
  rw [F64.word64_abs_toNat, c3]
  split_ifs with hc
  · have hhi := abs_lt_of_word ha (T := 1053) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 by norm_num] at hhi
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred, -⟩ := d1CW_spec ha hlo' hhi
    obtain ⟨h1, h2, h3, h4⟩ := sinKerF_ok (cw_idx hidx) frh frl hh hl hrh0 (X := val a)
      (r := val a - K * Real.pi / 128) (by congr 1; ring) hr
      (hred.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) le_rfl)) hlow
    exact ⟨h1, h2, h3, h4, hlow⟩
  · have h30 := (le_abs_of_word ha (T := 1053) (by norm_num) (by omega)).1
    rw [show (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 by norm_num] at h30
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_spec ha h30
    rw [habs] at hr hred
    obtain ⟨h1, h2, h3, h4⟩ := sinKerF_ok hidx frh frl hh hl hrh0 (X := val a)
      (r := val a - K * Real.pi / 128) (by congr 1; ring) hr
      (hred.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) le_rfl)) hlow
    exact ⟨h1, h2, h3, h4, hlow⟩

/-! ## The choice -/

set_option linter.concreteInstances false

variable [FmaChoice]

/-- The pair kernel of the build. -/
def sinKerC (i : BitVec 32) (rh rl : Binary64) : Binary64 × Binary64 :=
  if FmaChoice.fma then sinKerF i rh rl else nfCRKP Mathri.Sin.F64.TableData.T.ws i rh rl

/-- Its program. -/
def sinPairKerC {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  if FmaChoice.fma then sinPairKerF else sinPairKer

theorem sinPairKerC_eval : PairIR sinPairKerC sinKerC := by
  intro Γ i rh rl ρ
  unfold sinPairKerC sinKerC
  split_ifs
  · exact sinPairKerF_eval i rh rl ρ
  · exact sinPairKer_eval i rh rl ρ

theorem sinKerC_ok : SinKerOK sinKerC := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  unfold sinKerC
  split_ifs
  · exact sinKerF_ok hi frh frl hh hl hrh0 hX hr hred hlow
  · have hk : NfKerPOK (nfCRKP Mathri.Sin.F64.TableData.T.ws) :=
      nfCRKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok
    exact hk hi frh frl hh hl hrh0 hX hr
      (hred.trans (add_le_add le_rfl (by norm_num))) hlow

/-- `sin a ≈ h + l`, `a ≥ 2^-27`. -/
def sinAPC (a : Binary64) : Binary64 × Binary64 := if FmaChoice.fma then sinAPf a else sinAP a

/-- The call of its C function, `sin_abs_pair` or `sin_nf_abs_pair`. -/
def sinAPCIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  if FmaChoice.fma then sinAPfIR a else sinAPIR a

theorem sinAPCIR_eval {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (sinAPCIR a).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((sinAPC (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (sinAPC (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := by
  unfold sinAPCIR sinAPC
  split_ifs
  · exact sinAPfBody_eval _
  · exact sinAPIR_eval a ρ

/-- **`sin a` as a pair**, for a finite `a ≥ 2^-27`. -/
theorem sinAPC_spec {a : Binary64} (ha : Fin64 a) (hlo : 1 / 2 ^ 27 ≤ val a) :
    Fin64 (sinAPC a).1 ∧ Fin64 (sinAPC a).2 ∧
      |val (sinAPC a).1 + val (sinAPC a).2 - Real.sin (val a)| ≤ 41 / 2 ^ 64 * |Real.sin (val a)| ∧
      |val (sinAPC a).2| ≤ 1 / 2 ^ 10 * |Real.sin (val a)| ∧ 1 / 2 ^ 61 ≤ |Real.sin (val a)| := by
  unfold sinAPC
  split_ifs
  · exact sinAPf_spec ha hlo
  · exact sinAP_spec ha hlo

end Mathri.Special.Sin
