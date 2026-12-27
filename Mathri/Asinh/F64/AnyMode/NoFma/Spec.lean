/-
`(h, l, w)` of the FMA-free `asinh`, `acosh` and `atanh` in any rounding mode: on the domain of the
kernel, `h + l` is close to the value of the function, within the width `w` (`Mathri.Asinh.NF.NK`).
-/
module

public import Mathri.Asinh.F64.AnyMode.NoFma.Kernel
public import Mathri.Asinh.F64.AnyMode.NoFma.Args
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.MagExact
import Mathri.F64.Mode
import Mathri.F64.EndsZ
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.Asinh.F64.RedSpec

@[expose] public section

namespace Mathri.Asinh.NF

open Mathri.IR Mathri.F64 Mathri.Asinh Mathri.Log Mathri.Log.LFN Mathri.Log2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The arguments of the kernel -/

/-- `t` cut at `2^40`, squared: the denominator of `tl/th` past `2^25`. -/
noncomputable def nfSq (m : Mode) (t : Binary64) : Binary64 :=
  let c := if t < d64 w40 then t else d64 w40
  ExecFloat.Binary.mul c c m

/-- `(th, n, q, sx)` of `asinh`. -/
noncomputable def asnA (m : Mode) (ux ax : BitVec 64) (x : Binary64) :
    Binary64 × Binary64 × Binary64 × BitVec 64 :=
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  let big := BitVec.ult 0x417fffffffffffff#64 ax
  let b := if BitVec.ult (ax - w26i) (w25 - w26i) then a else d64 wOne64
  let th := (nsT m b).1
  let t := if big then ExecFloat.Binary.add a a m else th
  let _ := x
  (t, if big then d64 wOne64 else (nsT m b).2, if big then nfSq m t else t,
    ux &&& 0x8000000000000000#64)

/-- `(th, n, q, sx)` of `acosh`. -/
noncomputable def acnA (m : Mode) (ux : BitVec 64) (x : Binary64) :
    Binary64 × Binary64 × Binary64 × BitVec 64 :=
  let big := BitVec.ult (ux - w25) 0x3e70000000000000#64
  let b := if BitVec.ult (ux - wOneUp) (w25 - wOneUp) then x else d64 0x4000000000000000
  let th := (ncT m b).1
  let t := if big then ExecFloat.Binary.add x x m else th
  (t, if big then d64 wMOne64 else (ncT m b).2, if big then nfSq m t else t, 0#64)

/-- `(q, ql, q, sx)` of `atanh`. -/
noncomputable def atnA (m : Mode) (ux ax : BitVec 64) :
    Binary64 × Binary64 × Binary64 × BitVec 64 :=
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  let b := if BitVec.ult (ax - w27i) (wOneW - w27i) then a else d64 0x3fe0000000000000
  ((naT m b).1, (naT m b).2, (naT m b).1, ux &&& 0x8000000000000000#64)

/-- `(h, l, w)` from `(th, n, q, sx)`. -/
noncomputable def hlOf (m : Mode) (half : Bool) (p : Binary64 × Binary64 × Binary64 × BitVec 64) :
    Binary64 × Binary64 × Binary64 :=
  (kHalf m half (kSgn p.2.2.2 (kH m p.1)), kHalf m half (kSgn p.2.2.2 (kL m p.1 p.2.1 p.2.2.1)),
    kHalf m half (kW m p.1))

theorem asnArgIR_evalM (m : Mode) (pool : Nat → Binary32) (ux ax : BitVec 64) (x : Binary64) :
    asnArgIR.evalM m pool (.cons ax (.cons ux (.cons x .nil))) =
      ((asnA m ux ax x).1, (asnA m ux ax x).2.1, (asnA m ux ax x).2.2.1, (asnA m ux ax x).2.2.2,
        ()) := by
  unfold asnArgIR asnA nfSq
  simp only [Exp.evalM, Env.get, asnNfTIR_evalM, Env.pushT, List.reverseAux, decide_eq_true_eq, BitVec.ult_eq_decide, d64]

theorem acnArgIR_evalM (m : Mode) (pool : Nat → Binary32) (ux ax : BitVec 64) (x : Binary64) :
    acnArgIR.evalM m pool (.cons ax (.cons ux (.cons x .nil))) =
      ((acnA m ux x).1, (acnA m ux x).2.1, (acnA m ux x).2.2.1, (acnA m ux x).2.2.2, ()) := by
  unfold acnArgIR acnA nfSq
  simp only [Exp.evalM, Env.get, acnNfTIR_evalM, Env.pushT, List.reverseAux, decide_eq_true_eq, BitVec.ult_eq_decide, d64]

theorem atnArgIR_evalM (m : Mode) (pool : Nat → Binary32) (ux ax : BitVec 64) (x : Binary64) :
    atnArgIR.evalM m pool (.cons ax (.cons ux (.cons x .nil))) =
      ((atnA m ux ax).1, (atnA m ux ax).2.1, (atnA m ux ax).2.2.1, (atnA m ux ax).2.2.2, ()) := by
  unfold atnArgIR atnA
  simp only [Exp.evalM, Env.get, atnNfTIR_evalM, Env.pushT, List.reverseAux, decide_eq_true_eq, BitVec.ult_eq_decide, d64]

theorem nfHLIR_evalM (m : Mode) (pool : Nat → Binary32) (half : Bool) (name : String)
    (arg : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64, .u64])) (ρ : Env [.u64, .u64, .f64])
    (p : Binary64 × Binary64 × Binary64 × BitVec 64)
    (h : arg.evalM m pool ρ = (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) :
    (nfHLIR KP half name arg).evalM m pool ρ =
      ((hlOf m half p).1, (hlOf m half p).2.1, (hlOf m half p).2.2, ()) := by
  unfold nfHLIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, h]
  exact nfKerIR_evalM half m pool _ _ _ _

/-! ## Signs and halves -/

theorem sp_xor (h : Binary64) (fh : Fin64 h) :
    Fin64 (kSgn 0x8000000000000000#64 h) ∧ val (kSgn 0x8000000000000000#64 h) = -val h := by
  have hw := toNatBits_lt64 h
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h)).toNat = ExecFloat.Binary.toNatBits h := by
    rw [BitVec.toNat_ofNat]; omega
  have hh : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h)).toNat :
      Binary64) = h := by rw [e, ExecFloat.Binary.ofNatBits_toNatBits]
  have := val_xor_sign (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h)) (by rw [hh]; exact fh)
  rwa [hh] at this

theorem sp_xor0 (h : Binary64) : kSgn 0#64 h = h := by
  have hw := toNatBits_lt64 h
  unfold kSgn
  rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    ExecFloat.Binary.ofNatBits_toNatBits]

/-- The negation of both parts, for the negated value. -/
theorem NK.neg {h l w : Binary64} {T : ℝ} (H : NK h l w T) :
    NK (kSgn 0x8000000000000000#64 h) (kSgn 0x8000000000000000#64 l) w (-T) := by
  obtain ⟨fh, vh⟩ := sp_xor h H.fh
  obtain ⟨fl, vl⟩ := sp_xor l H.fl
  have e : |-val h + -val l - -T| = |val h + val l - T| := by
    rw [show -val h + -val l - -T = -(val h + val l - T) by ring, abs_neg]
  constructor
  · exact fh
  · exact fl
  · exact H.fw
  · exact H.w0
  · exact H.w1
  · rw [vh, vl, e, abs_neg]; exact H.hm
  · rw [vh, abs_neg]; exact H.hw
  · rw [vh, vl, abs_neg, abs_neg]; exact H.hl
  · rw [vh, abs_neg]; exact H.hH
  · rw [vl, abs_neg]; exact H.l1
  · rw [abs_neg]; exact H.hY1
  · rw [abs_neg]; exact H.hY2
  · rw [vh, vl, e, abs_neg]; exact H.hf

theorem NKS.neg {h l w : Binary64} {T : ℝ} (H : NKS h l w T) (fh : Fin64 h) (fl : Fin64 l) :
    NKS (kSgn 0x8000000000000000#64 h) (kSgn 0x8000000000000000#64 l) w (-T) := by
  have vh := (sp_xor h fh).2
  have vl := (sp_xor l fl).2
  have e : |-val h + -val l - -T| = |val h + val l - T| := by
    rw [show -val h + -val l - -T = -(val h + val l - T) by ring, abs_neg]
  constructor
  · rw [vh, vl, abs_neg, abs_neg]; exact H.hl
  · rw [vh, vl, e, abs_neg]; exact H.hm
  · rw [vh, vl, e, abs_neg, abs_neg]; exact H.hf

/-- A product by `1/2` in the mode `m`. -/
private theorem sp_half (m : Mode) {a : Binary64} (fa : Fin64 a) (ha : |val a| ≤ 2 ^ 20) :
    Fin64 (kHalf m true a) ∧ |val (kHalf m true a) - val a / 2| ≤ |val a| / 2 ^ 53 + 1 / 2 ^ 1000 := by
  obtain ⟨f2, v2⟩ := of_decodes (w := wHalfAt) (q := 1 / 2) (by decide +kernel)
  push_cast at v2
  have e : val a * val (d64 wHalfAt) = val a / 2 := by rw [v2]; ring
  obtain ⟨f, er⟩ := mulM_err m fa f2 (by
    rw [e, abs_div, abs_two]
    exact le_trans (by linarith only [ha, abs_nonneg (val a)] : |val a| / 2 ≤ 2 ^ 20)
      (by norm_num))
  rw [e, abs_div, abs_two, u_eq] at er
  refine ⟨f, er.trans ?_⟩
  have h2 : 2 * η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  have h3 := abs_nonneg (val a)
  linarith only [h2, h3]

private theorem sp_half_exact (m : Mode) {a : Binary64} (fa : Fin64 a) (ha : |val a| ≤ 2 ^ 20)
    (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val a|) :
    Fin64 (kHalf m true a) ∧ val (kHalf m true a) = val a / 2 := by
  obtain ⟨f2, v2⟩ := of_decodes (w := wHalfAt) (q := 1 / 2) (by decide +kernel)
  push_cast at v2
  have e : val a * val (d64 wHalfAt) = val a / 2 := by rw [v2]; ring
  obtain ⟨f, v⟩ := mulM_exact m fa f2 (by
    rw [e, abs_div, abs_two]
    exact le_trans (by linarith only [ha, abs_nonneg (val a)] : |val a| / 2 ≤ 2 ^ 20)
      (by norm_num)) (by rw [e]; exact onGrid_half (onGrid_val fa) h)
  exact ⟨f, v.trans e⟩

/-- **Half**, for `atanh`. -/
theorem NK.half (m : Mode) {h l w : Binary64} {T : ℝ} (H : NK h l w T)
    (hT : (2 : ℝ) ^ (-70 : ℤ) ≤ |T|)
    (hS : NKS h l w T) :
    NK (kHalf m true h) (kHalf m true l) (kHalf m true w) (T / 2) := by
  have bh : |val h| ≤ 2 ^ 20 := H.hH.trans (by norm_num)
  have bl : |val l| ≤ 2 ^ 20 := H.hl.trans (by linarith only [bh, abs_nonneg (val h)])
  have bw : |val w| ≤ 2 ^ 20 := by rw [abs_of_nonneg H.w0]; exact H.w1.trans (by norm_num)
  have q197 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 197 := by
    rw [show (1 : ℝ) / 2 ^ 197 = 2 ^ (-197 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h70 : (2 : ℝ) ^ (-70 : ℤ) = 1 / 2 ^ 70 := by norm_num
  have hTt := hT
  rw [h70] at hTt
  have hf0 := H.hf
  have h900 : (0 : ℝ) ≤ 1 / 2 ^ 900 := by positivity
  have hlh := H.hl
  have l0 := abs_nonneg (val l)
  have a3 : (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T| ≤ 1 / 2 ^ 50 * |T| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have hsum : |T| * (1 - 1 / 2 ^ 50) ≤ |val h| + |val l| := by
    have a1 := abs_sub_abs_le_abs_sub T (val h + val l)
    rw [abs_sub_comm] at a1
    have a2 := abs_add_le (val h) (val l)
    linarith only [a1, a2, a3, hf0, h900]
  have hlo : 1 / 2 ^ 72 ≤ |val h| := by linarith only [hsum, hlh, hTt]
  have hw0 := H.w0
  have s0 := abs_nonneg (val h + val l - T)
  have hwlo : 1 / 2 ^ 197 ≤ val w := by
    have := H.hm
    have a2 : 0 ≤ (|val l| + val w) / 2 ^ 52 := div_nonneg (add_nonneg l0 H.w0) (by positivity)
    linarith only [this, s0, a2]
  have q72 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 72 := by
    rw [show (1 : ℝ) / 2 ^ 72 = 2 ^ (-72 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fh, eh⟩ := sp_half_exact m H.fh bh (q72.trans hlo)
  obtain ⟨fw, ew⟩ := sp_half_exact m H.fw bw (by
    rw [abs_of_nonneg H.w0]; exact q197.trans hwlo)
  obtain ⟨fl, el⟩ := sp_half m H.fl bl
  set h' := kHalf m true h
  set l' := kHalf m true l
  set w' := kHalf m true w
  have hsmall : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have q500 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 250 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hl' : |val l'| ≤ |val l| / 2 * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 500 := by
    have a1 := abs_sub_abs_le_abs_sub (val l') (val l / 2)
    rw [abs_div, abs_two] at a1
    linarith only [a1, el, hsmall, l0]
  have hsum' : |val h' + val l' - T / 2| ≤ |val h + val l - T| / 2 + |val l| / 2 ^ 53 +
      1 / 2 ^ 500 := by
    have e : val h' + val l' - T / 2 = (val h + val l - T) / 2 + (val l' - val l / 2) := by
      rw [eh]; ring
    rw [e]
    have a2 := abs_add_le ((val h + val l - T) / 2) (val l' - val l / 2)
    rw [abs_div (val h + val l - T), abs_two] at a2
    linarith only [a2, el, hsmall]
  have hfT : |val h + val l - T| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T| - 1 / 2 ^ 900 := by
    linarith only [hf0]
  have vh : |val h'| = |val h| / 2 := by rw [eh, abs_div, abs_two]
  constructor
  · exact fh
  · exact fl
  · exact fw
  · rw [ew]; linarith only [hw0]
  · rw [ew]; linarith only [hw0, H.w1]
  · rw [ew]
    have hlw : |val l| / 2 ^ 103 ≤ val w / 2 ^ 52 := by
      have h1 := hS.hm
      have h2 : (0 : ℝ) ≤ 1 / 2 ^ 196 := by positivity
      linarith only [h1, h2, s0, l0, hw0]
    linarith only [hsum', hS.hm, hl', hwlo, q500, l0, hw0, hlw]
  · rw [ew, vh]; linarith only [H.hw]
  · rw [vh]
    have h1 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 100 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [hl', hS.hl, hlo, h1, l0]
  · rw [vh]; linarith only [H.hH, abs_nonneg (val h)]
  · have h1 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 100 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [hl', H.l1, h1, l0]
  · rw [abs_div, abs_two]
    have h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 71 := by
      rw [show (1 : ℝ) / 2 ^ 71 = 2 ^ (-71 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, hTt]
  · rw [abs_div, abs_two]; linarith only [H.hY2, abs_nonneg T]
  · rw [abs_div, abs_two]
    -- the error of the old sum is far below the bound
    have h1 : (1 : ℝ) / 2 ^ 500 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 401 := by
      have a1 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 402 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have a2 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 402 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have a3 : (1 : ℝ) / 2 ^ 401 = 1 / 2 ^ 402 + 1 / 2 ^ 402 := by
        rw [show (402 : ℕ) = 401 + 1 from rfl, pow_succ _ 401]; ring
      linarith only [a1, a2, a3]
    have h2 : (1 : ℝ) / 2 ^ 400 = 2 * (1 / 2 ^ 401) := by
      rw [show (401 : ℕ) = 400 + 1 from rfl, pow_succ _ 400]; ring
    linarith only [hsum', hS.hf, h1, h2, l0]

end Mathri.Asinh.NF
