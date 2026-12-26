/-
The kernel of `p0` without unpredictable branches: the fast path of `pow_cr` (`Mathri.Pow.F64.CR.FastFns`)
with the short `q`, run for every argument that the gate takes. It computes `(th, tl)` next to `y·log2|x|`
and `T + T·q`; a select on `|th| < 1080` takes that, or `+∞` or `+0`. A flag word is returned beside the value:
it is not `0` for `lim ≤ |th| < 1080`, and for `|th| < lim` with `|tl| ≥ 2^-6`, where the program in front
(`Mathri.Pow.F64.SelP0Fns`) runs the old one.

`p0_spec`: where the flag is `0`, the value is within `2^p` ulp, and exactly `1` for `y = 0` and `|x| = 1`.
-/
module

public import Mathri.Pow.F64.SelKer
public import Mathri.Pow.F64.SelSign
public import Mathri.Pow.F64.CR.FastRed
public import Mathri.Pow.F64.CR.FastPow
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.FastRow
import Mathri.Pow.F64.CR.FastLog
import Mathri.Pow.F64.CR.FastStage
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F64.Far
import Mathri.Pow.F64.Ops
import Mathri.F64.TwoProd
import Mathri.F64.Ovf
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Exp2 (wSH44 p0TabOK)
open Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddTabOK ddTab4OK ddExpOK ddIn rOf)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- Not `0` where the old program has to run, from the words of `|th|` and `|tl|`. -/
def coldW (lim atH atL : BitVec 64) : BitVec 64 :=
  (if decide ((atH - lim).toNat < (w1080 - lim).toNat) then 1#64 else 0#64) |||
    ((if decide (atH.toNat < lim.toNat) then 1#64 else 0#64) &&&
      (if decide (atL.toNat < wTl.toNat) then 0#64 else 1#64))

/-- The select and the flag, on `[q, T, j, b, e2, re, rr, v, tl, th, …]`. -/
def p0EndIR (nf : Bool) (lim : BitVec 64) {Γ : List Ty} : Exp (EndCtx Γ) (.tup [.f64, .u64]) :=
  .note (.rem "\nT + T*q is the value for |th| < 1080, and 2^th is +inf or +0 beyond: a select, not a branch.") <|
  .note (.rem "cold is not 0 for lim <= |th| < 1080, where the result may overflow or be subnormal, and for") <|
  .note (.rem "|th| < lim with |tl| >= 2^-6, too large for q; the old program then runs, after this kernel.") <|
  -- at: [at, q, T, …]; e: [e, at, q, T, …]; sat: [sat, e, at, …]; atl: [atl, sat, e, at, …]
  .let_ "at" (.and (.bits64 (v# 9)) (.word mask))
  (.let_ "e" (maIR nf (v# 2) (v# 1) (v# 2))
  (.let_ "sat" (.ite (.lt64 (v# 11) (.f64 0)) (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
  (.let_ "atl" (.and (.bits64 (v# 11)) (.word mask))
  (.tcons (.ite (.ult (v# 3) (.word w1080)) (v# 2) (v# 1))
    (.tcons (.or (.ite (.ult (.isub (v# 3) (.word lim)) (.word (w1080 - lim))) (.word 1#64) (.word 0#64))
      (.and (.ite (.ult (v# 3) (.word lim)) (.word 1#64) (.word 0#64))
        (.ite (.ult (v# 0) (.word wTl)) (.word 0#64) (.word 1#64)))) .tnil)))))

/-- The kernel on `[ll, s0, r, y, …]`. -/
def p0CoreIR (nf : Bool) (E : List (BitVec 64)) (lim : BitVec 64) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  .unpack (names := ["th", "tl", "v"]) (fkPIR nf) (fkEIR (fsExp E) (fsq0IR nf) (p0EndIR nf lim))

/-- What it gives. -/
def p0Run (nf : Bool) (E : List (BitVec 64)) (lim : BitVec 64) (y r s0 ll : Binary64) :
    Binary64 × BitVec 64 × Unit :=
  let th := y * fsSh r s0
  let tl := fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)
  let v := fsV nf y (fsM nf r s0)
  (if decide ((absW th).toNat < w1080.toNat) then
      ma nf (fsT (fsExp E) v) (fsq0 nf (th - (v - d64 wSH44)) tl (fsTt (fsExp E) v)) (fsT (fsExp E) v)
    else satV th, coldW lim (absW th) (absW tl), ())

private theorem fkP_eval (nf : Bool) {pool : Nat → Binary32} {Γ : List Ty} (y r s0 ll : Binary64) (ρ : Env Γ) :
    (fkPIR nf (Γ := Γ)).evalP pool (.cons ll (.cons s0 (.cons r (.cons y ρ)))) =
      (y * fsSh r s0, fsTl nf y (fsSh r s0) (fsLo nf r s0 ll), fsV nf y (fsM nf r s0), ()) := by
  simp only [fkPIR, fsLoIR, maIR_eval, pdTPIR_eval, Exp.evalP, Env.get]
  rfl

private theorem q0_eval (nf : Bool) {Δ : List Ty} (ρ : Env Δ) (rr re e2 tl Tt : Exp Δ .f64)
    (h1 : re.evalP P0 ρ = rr.evalP P0 ρ + tl.evalP P0 ρ)
    (h2 : e2.evalP P0 ρ = re.evalP P0 ρ * re.evalP P0 ρ) :
    (fsq0IR nf rr re e2 tl Tt).evalP P0 ρ = fsq0 nf (rr.evalP P0 ρ) (tl.evalP P0 ρ) (Tt.evalP P0 ρ) := by
  simp only [fsq0IR, maIR_eval, Exp.evalP, h1, h2]; rfl

private theorem end_eval (nf : Bool) (lim : BitVec 64) (q T : Binary64) (j b : BitVec 64) (e2 re rr v tl th : Binary64)
    {Γ : List Ty} (ρ : Env Γ) :
    (p0EndIR nf lim (Γ := Γ)).evalP P0 (.cons q (.cons T (.cons j (.cons b (.cons e2 (.cons re (.cons rr (.cons v
      (.cons tl (.cons th ρ)))))))))) =
      (if decide ((absW th).toNat < w1080.toNat) then ma nf T q T else satV th, coldW lim (absW th) (absW tl),
        ()) := by
  simp only [p0EndIR, maIR_eval, Exp.evalP, Env.get, decide_eq_true_eq]
  unfold coldW satV
  simp only [decide_eq_true_eq]
  rfl

theorem p0CoreIR_eval (nf : Bool) (E : List (BitVec 64)) (lim : BitVec 64) {Γ : List Ty}
    (y r s0 ll : Binary64) (ρ : Env Γ) :
    (p0CoreIR nf E lim).evalP P0 (.cons ll (.cons s0 (.cons r (.cons y ρ)))) = p0Run nf E lim y r s0 ll := by
  have he : ∀ v tl th : Binary64,
      (fkEIR (Γ := .f64 :: .f64 :: .f64 :: .f64 :: Γ) (fsExp E) (fsq0IR nf) (p0EndIR nf lim)).evalP P0
      (.cons v (.cons tl (.cons th (.cons ll (.cons s0 (.cons r (.cons y ρ))))))) =
        (if decide ((absW th).toNat < w1080.toNat) then
            ma nf (fsT (fsExp E) v) (fsq0 nf (th - (v - d64 wSH44)) tl (fsTt (fsExp E) v)) (fsT (fsExp E) v)
          else satV th, coldW lim (absW th) (absW tl), ()) := fun v tl th => by
    simp only [fkEIR, Exp.evalP, Env.get]
    rw [end_eval]
    rw [q0_eval]
    case h1 => simp only [Exp.evalP, Env.get]
    case h2 => simp only [Exp.evalP, Env.get]
    simp only [Exp.evalP, Env.get]
    rfl
  simp only [p0CoreIR, Exp.evalP, Env.pushT, List.reverseAux, fkP_eval, he]
  rfl

/-! ## With the sign -/

/-- The flag of `pown`: not `0` where `|th| < 1080` and the old program has to run, because `|th| ≥ lim`, or
`|tl| ≥ 2^-6`, or `|n| > 2^53` (`n` as a binary64 number is then rounded). -/
def coldN (lim atH atL n : BitVec 64) : BitVec 64 :=
  (if decide (atH.toNat < w1080.toNat) then 1#64 else 0#64) &&&
    ((if decide (atH.toNat < lim.toNat) then 0#64 else 1#64) |||
      ((if decide (atL.toNat < wTl.toNat) then 0#64 else 1#64) |||
        (if decide ((n + 0x20000000000000#64).toNat < 0x40000000000001) then 0#64 else 1#64)))

/-- `p0EndIR` for `pown`: the sign of `x^n`, `sg`, in `+∞` and `+0` (`T` has it already), and the flag with
`n`. -/
def p0EndSIR (nf : Bool) (lim : BitVec 64) {Γ : List Ty} :
    Exp (EndCtx (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ)) (.tup [.f64, .u64]) :=
  .note (.rem "\nT + T*q is the value for |th| < 1080, and 2^th is +inf or +0 beyond: a select, not a branch.") <|
  .note (.rem "Below 1080 cold is not 0 for |th| >= lim, where the result may overflow or be subnormal, for") <|
  .note (.rem "|tl| >= 2^-6, too large for q, and for |n| > 2^53, where rounding n to binary64 matters; the") <|
  .note (.rem "old program then runs, after this kernel.") <|
  .let_ "at" (.and (.bits64 (v# 9)) (.word mask))
  (.let_ "e" (maIR nf (v# 2) (v# 1) (v# 2))
  (.note (.rem "+inf, or +0 for th < 0, with the sign of x^n") <|
   .let_ "sat" (.ofBits64 (.xor (.and (.isub (.shr (.bits64 (v# 11)) 63) (.word 1#64))
    (.word 0x7ff0000000000000#64)) (v# 16)))
  (.let_ "atl" (.and (.bits64 (v# 11)) (.word mask))
  (.tcons (.ite (.ult (v# 3) (.word w1080)) (v# 2) (v# 1))
    (.tcons (.and (.ite (.ult (v# 3) (.word w1080)) (.word 1#64) (.word 0#64))
      (.or (.ite (.ult (v# 3) (.word lim)) (.word 0#64) (.word 1#64))
        (.or (.ite (.ult (v# 0) (.word wTl)) (.word 0#64) (.word 1#64))
          (.ite (.ult (.iadd (v# 19) (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
            (.word 0#64) (.word 1#64))))) .tnil)))))

/-- `Mathri.Pow.F64.Fs.fkEIR` with `T` taking the sign `sg`, on `[v, tl, th, ll, s0, r, y, sg, n, …]`. -/
def p0ExpSIR (nf : Bool) (E : List (BitVec 64)) (lim : BitVec 64) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .u64]) :=
  .note (.rem "2^(th + tl) = T*(1 + q): T from the table, q a polynomial in the rest re. T has the sign") <|
  .note (.rem "of x^n") <|
  .let_ "rr" (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44)))
  (.let_ "re" (.add64 (v# 0) (v# 2))
  (.let_ "e2" (.mul64 (v# 0) (v# 0))
  (.let_ "b" (.bits64 (v# 3))
  (.let_ "j" (.shl (.and (v# 0) (.word 255#64)) 1)
  (.let_ "T" (.ofBits64 (.xor (.iadd (.shl (v# 1) 44) (.table "" E (.trunc (v# 0)))) (v# 12)))
  (.let_ "q" (fsq0IR nf (v# 5) (v# 4) (v# 3) (v# 7) (.ofBits64 (.table "" E (.trunc (.iadd (v# 1) (.word 1#64))))))
    (p0EndSIR nf lim)))))))

/-- The kernel on `[ll, s0, r, y, sg, n, …]`. -/
def p0CoreSIR (nf : Bool) (E : List (BitVec 64)) (lim : BitVec 64) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .u64]) :=
  .unpack (names := ["th", "tl", "v"]) (fkPIR nf) (p0ExpSIR nf (fsExp E) lim)

/-- `p0Run` with the sign, and the flag of `pown`. -/
def p0RunS (nf : Bool) (E : List (BitVec 64)) (lim sg n : BitVec 64) (y r s0 ll : Binary64) :
    Binary64 × BitVec 64 × Unit :=
  let th := y * fsSh r s0
  let tl := fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)
  let v := fsV nf y (fsM nf r s0)
  (if decide ((absW th).toNat < w1080.toNat) then
      ma nf (fsTs (fsExp E) sg v) (fsq0 nf (th - (v - d64 wSH44)) tl (fsTt (fsExp E) v)) (fsTs (fsExp E) sg v)
    else satS sg th, coldN lim (absW th) (absW tl) n, ())

private theorem endS_eval (nf : Bool) (lim : BitVec 64) (q T : Binary64) (j b : BitVec 64)
    (e2 re rr v tl th ll s0 r y : Binary64) (sg n : BitVec 64) {Γ : List Ty} (ρ : Env Γ) :
    (p0EndSIR nf lim (Γ := Γ)).evalP P0 (.cons q (.cons T (.cons j (.cons b (.cons e2 (.cons re (.cons rr (.cons v
      (.cons tl (.cons th (.cons ll (.cons s0 (.cons r (.cons y (.cons sg (.cons n ρ)))))))))))))))) =
      (if decide ((absW th).toNat < w1080.toNat) then ma nf T q T else satS sg th,
        coldN lim (absW th) (absW tl) n, ()) := by
  simp only [p0EndSIR, maIR_eval, Exp.evalP, Env.get, decide_eq_true_eq]
  unfold coldN satS
  simp only [decide_eq_true_eq]
  rfl

theorem p0CoreSIR_eval (nf : Bool) (E : List (BitVec 64)) (lim sg n : BitVec 64) {Γ : List Ty}
    (y r s0 ll : Binary64) (ρ : Env Γ) :
    (p0CoreSIR nf E lim).evalP P0 (.cons ll (.cons s0 (.cons r (.cons y (.cons sg (.cons n ρ)))))) =
      p0RunS nf E lim sg n y r s0 ll := by
  have he : ∀ v tl th : Binary64, (p0ExpSIR (Γ := Γ) nf (fsExp E) lim).evalP P0
      (.cons v (.cons tl (.cons th (.cons ll (.cons s0 (.cons r (.cons y (.cons sg (.cons n ρ))))))))) =
        (if decide ((absW th).toNat < w1080.toNat) then
            ma nf (fsTs (fsExp E) sg v) (fsq0 nf (th - (v - d64 wSH44)) tl (fsTt (fsExp E) v))
              (fsTs (fsExp E) sg v)
          else satS sg th, coldN lim (absW th) (absW tl) n, ()) := fun v tl th => by
    simp only [p0ExpSIR, Exp.evalP, Env.get]
    rw [endS_eval]
    rw [q0_eval]
    case h1 => simp only [Exp.evalP, Env.get]
    case h2 => simp only [Exp.evalP, Env.get]
    simp only [Exp.evalP, Env.get]
    rfl
  simp only [p0CoreSIR, Exp.evalP, Env.pushT, List.reverseAux, fkP_eval, he]
  rfl

/-- **The signed kernel** gives the unsigned one with the sign, where the latter is finite and not `0`, or is
not used. -/
theorem p0RunS_eq (nf : Bool) (E : List (BitVec 64)) (lim n : BitVec 64) {sg : BitVec 64} (hs : IsSign sg)
    {y r s0 ll : Binary64} (fy : Fin64 y) (fs : Fin64 (fsSh r s0))
    (h : (absW (y * fsSh r s0)).toNat < w1080.toNat →
      Fin64 (p0Run nf E lim y r s0 ll).1 ∧ val (p0Run nf E lim y r s0 ll).1 ≠ 0) :
    p0RunS nf E lim sg n y r s0 ll =
      (xorV sg (p0Run nf E lim y r s0 ll).1,
        coldN lim (absW (y * fsSh r s0)) (absW (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))) n, ()) := by
  unfold p0RunS p0Run at *
  simp only at h ⊢
  by_cases a : (absW (y * fsSh r s0)).toNat < w1080.toNat
  · have d := decide_eq_true a
    rw [ite_eq_left d] at h
    rw [ite_eq_left d, ite_eq_left d]
    obtain ⟨f, n⟩ := h a
    simp only [fsTs_eq]
    exact Prod.ext (ma_xor nf hs f n) rfl
  · have d : ¬ decide ((absW (y * fsSh r s0)).toNat < w1080.toNat) = true := fun c => a (of_decide_eq_true c)
    rw [ite_eq_right d, ite_eq_right d]
    exact Prod.ext (satS_eq sg fy fs a) rfl

theorem coldN_zero {lim atH atL n : BitVec 64} (z : coldN lim atH atL n = 0#64) :
    ¬ atH.toNat < w1080.toNat ∨
      (atH.toNat < lim.toNat ∧ atL.toNat < wTl.toNat ∧ (n + 0x20000000000000#64).toNat < 0x40000000000001) := by
  by_cases a : atH.toNat < w1080.toNat
  swap
  · exact .inl a
  unfold coldN at z
  rw [ite_eq_left (decide_eq_true a)] at z
  have k : ∀ w : BitVec 64, 1#64 &&& w = 0#64 → w = 0#64 ∨ w &&& 1#64 = 0#64 := fun w h =>
    .inr (by rwa [BitVec.and_comm])
  have one : ∀ p q r : Prop, ∀ [Decidable p] [Decidable q] [Decidable r],
      (1#64 &&& ((if decide p then 0#64 else 1#64) ||| ((if decide q then 0#64 else 1#64) |||
        (if decide r then 0#64 else 1#64))) : BitVec 64) = 0#64 → p ∧ q ∧ r := by
    intro p q r _ _ _ h
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp only [hp, hq, hr, decide_true, decide_false,
      ite_true, ite_false, Bool.false_eq_true] at h <;>
      first | exact ⟨hp, hq, hr⟩ | exact absurd h (by decide)
  exact .inr (one _ _ _ z)

/-- Where `pown`'s flag is `0` and `|n| ≤ 2^53` or not, the flag of `p0` is `0` too. -/
theorem coldW_of {lim atH atL : BitVec 64} (hl : lim.toNat ≤ w1080.toNat)
    (h : ¬ atH.toNat < w1080.toNat ∨ (atH.toNat < lim.toNat ∧ atL.toNat < wTl.toNat)) :
    coldW lim atH atL = 0#64 := by
  have range : (atH - lim).toNat < (w1080 - lim).toNat ↔ lim.toNat ≤ atH.toNat ∧ atH.toNat < w1080.toNat := by
    have h1 := atH.isLt
    have h2 := lim.isLt
    have h3 := w1080.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_sub]
    omega
  unfold coldW
  have n1 : ¬ (atH - lim).toNat < (w1080 - lim).toNat := fun c => by
    rw [range] at c
    omega
  rw [ite_eq_right (fun c => n1 (of_decide_eq_true c))]
  rcases h with a | ⟨a, b⟩
  · rw [ite_eq_right (fun c => a (lt_of_lt_of_le (of_decide_eq_true c) hl))]
    rw [BitVec.zero_and]; rfl
  · rw [ite_eq_left (decide_eq_true b), BitVec.and_zero]; rfl

theorem coldW_zero {lim atH atL : BitVec 64} (h : lim.toNat ≤ w1080.toNat) (z : coldW lim atH atL = 0#64) :
    ¬ atH.toNat < w1080.toNat ∨ (atH.toNat < lim.toNat ∧ atL.toNat < wTl.toNat) := by
  have range : (atH - lim).toNat < (w1080 - lim).toNat ↔ lim.toNat ≤ atH.toNat ∧ atH.toNat < w1080.toNat := by
    have h1 := atH.isLt
    have h2 := lim.isLt
    have h3 := w1080.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_sub]
    omega
  unfold coldW at z
  obtain ⟨z1, z2⟩ := Fs.or_zero z
  have n1 : ¬ (atH - lim).toNat < (w1080 - lim).toNat := fun c => by
    rw [ite_eq_left (decide_eq_true c)] at z1
    exact absurd z1 (by decide)
  rw [range] at n1
  by_cases a : atH.toNat < w1080.toNat
  swap
  · exact .inl a
  have b : atH.toNat < lim.toNat := by omega
  rw [ite_eq_left (decide_eq_true b)] at z2
  refine .inr ⟨b, ?_⟩
  by_contra c
  rw [ite_eq_right (fun d => c (of_decide_eq_true d))] at z2
  exact absurd z2 (by decide)

/-! ## Zeros -/

/-- A finite value that is `0`. -/
def Z (x : Binary64) : Prop := Fin64 x ∧ val x = 0

private theorem round0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero

theorem z_mul {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : val a = 0 ∨ val b = 0) : Z (a * b) := by
  have z : val a * val b = 0 := by rcases h with h | h <;> simp [h]
  have f : Fin64 (a * b) := mul_fin fa fb (by rw [z, abs_zero]; positivity)
  exact ⟨f, by rw [mul_val f, z, round0]⟩

private theorem z_add {a b : Binary64} (ha : Z a) (hb : Z b) : Z (a + b) := by
  have f : Fin64 (a + b) := add_fin ha.1 hb.1 (by rw [ha.2, hb.2, add_zero, abs_zero]; positivity)
  exact ⟨f, by rw [add_val f, ha.2, hb.2, add_zero, round0]⟩

private theorem z_sub {a b : Binary64} (ha : Z a) (hb : Z b) : Z (a - b) := by
  have f : Fin64 (a - b) := sub_fin ha.1 hb.1 (by rw [ha.2, hb.2, sub_zero, abs_zero]; positivity)
  exact ⟨f, by rw [sub_val f, ha.2, hb.2, sub_zero, round0]⟩

/-- `ma` with a zero product: the addend, rounded to itself. -/
private theorem ma_z (nf : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : val a = 0 ∨ val b = 0) : Fin64 (ma nf a b c) ∧ val (ma nf a b c) = val c := by
  have z : val a * val b = 0 := by rcases h with h | h <;> simp [h]
  have hc : Model.roundAt fmt (val c) = val c := roundAt_of_onGrid (onGrid_val fc)
  cases nf
  · have f : Fin64 (ExecFloat.Binary.fma a b c) := by
      unfold Fin64 ExecFloat.Binary.isFinite
      rw [ExecFloat.Binary.toModel_fma]
      refine Model.isFinite_fma_of_abs_toReal_fma_le_posMaxFinite _ _ _ fmt_ieee fa fb fc ?_
      change |val a * val b + val c| ≤ _
      rw [z, zero_add]; exact abs_val_le_max fc
    exact ⟨f, (fma_val f).trans (by rw [z, zero_add, hc])⟩
  · have m := z_mul fa fb h
    have f : Fin64 (a * b + c) := by
      have mf := m.1
      unfold Fin64 ExecFloat.Binary.isFinite at mf fc ⊢
      rw [ExecFloat.Binary.toModel_hAdd]
      refine Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite _ _ fmt_ieee mf fc ?_
      change |val (a * b) + val c| ≤ _
      rw [m.2, zero_add]; exact abs_val_le_max ‹Fin64 c›
    exact ⟨f, (add_val f).trans (by rw [m.2, zero_add, hc])⟩

private theorem fin_add {a b : Binary64} (h : Fin64 (a + b)) : Fin64 a ∧ Fin64 b := by
  unfold Fin64 ExecFloat.Binary.isFinite at h ⊢
  rw [ExecFloat.Binary.toModel_hAdd] at h
  exact Model.isFinite_of_isFinite_add fmt_ieee h

private theorem fin_sub {a b : Binary64} (h : Fin64 (a - b)) : Fin64 a ∧ Fin64 b := by
  unfold Fin64 ExecFloat.Binary.isFinite at h ⊢
  rw [ExecFloat.Binary.toModel_hSub] at h
  exact Model.isFinite_of_isFinite_sub fmt_ieee h

private theorem fin_mul {a b : Binary64} (h : Fin64 (a * b)) : Fin64 a ∧ Fin64 b := by
  unfold Fin64 ExecFloat.Binary.isFinite at h ⊢
  rw [ExecFloat.Binary.toModel_hMul] at h
  exact Model.isFinite_of_isFinite_mul fmt_ieee h

theorem z_words {b : Binary64} (h : Z b) :
    b = ExecFloat.Binary.ofNatBits 0 ∨ b = ExecFloat.Binary.ofNatBits 0x8000000000000000 := by
  have hm : ExecFloat.Binary.toNatBits b % 2 ^ 63 = 0 := by
    by_contra c
    exact (val_word_sign b h.1).2.2.1 c h.2
  have := toNatBits_lt64 b
  have e : ExecFloat.Binary.toNatBits b = 0 ∨ ExecFloat.Binary.toNatBits b = 0x8000000000000000 := by omega
  rw [← ExecFloat.Binary.ofNatBits_toNatBits b]
  rcases e with e | e <;> rw [e]
  exacts [.inl rfl, .inr rfl]

private theorem z_dkH {a : Binary64} (h : Z a) : Z (dkH a) := by
  have k : ∀ w : Binary64, w = ExecFloat.Binary.ofNatBits 0 ∨
      w = ExecFloat.Binary.ofNatBits 0x8000000000000000 → dkH w = w := by
    rintro w (e | e) <;> subst e <;> decide +kernel
  rw [k a (z_words h)]; exact h

/-- Dekker's error of a zero product, where it is finite at all. -/
private theorem z_dkP {a b p : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hp : Z p) (h : val a = 0 ∨ val b = 0)
    (f : Fin64 (dkP a b p)) : val (dkP a b p) = 0 := by
  unfold dkP at f ⊢
  obtain ⟨f12, f3⟩ := fin_add f
  obtain ⟨f1, f2⟩ := fin_add f12
  obtain ⟨f1m, -⟩ := fin_sub f1
  obtain ⟨f2a, f2b⟩ := fin_add f2
  obtain ⟨fha, -⟩ := fin_mul f1m
  obtain ⟨-, fbl⟩ := fin_mul f2a
  obtain ⟨fal, fhb⟩ := fin_mul f2b
  have key : ∀ {hi lo hi' lo' : Binary64}, Fin64 hi → Fin64 lo → Fin64 hi' → Fin64 lo' →
      (val hi = 0 ∧ val lo = 0) ∨ (val hi' = 0 ∧ val lo' = 0) →
      val (((hi * hi' - p) + (hi * lo' + lo * hi')) + lo * lo') = 0 := by
    intro hi lo hi' lo' x1 x2 x3 x4 c
    refine (z_add (z_add (z_sub (z_mul x1 x3 ?_) hp) (z_add (z_mul x1 x4 ?_) (z_mul x2 x3 ?_)))
      (z_mul x2 x4 ?_)).2
    all_goals rcases c with c | c <;> simp [c]
  refine key fha fal fhb fbl ?_
  rcases h with h | h
  · have H := z_dkH ⟨fa, h⟩
    exact .inl ⟨H.2, (z_sub ⟨fa, h⟩ H).2⟩
  · have H := z_dkH ⟨fb, h⟩
    exact .inr ⟨H.2, (z_sub ⟨fb, h⟩ H).2⟩

/-- `tl` of a zero `y`, or of a zero logarithm, where it is finite. -/
theorem z_tl (nf : Bool) {y sh lo : Binary64} (fy : Fin64 y) (fs : Fin64 sh) (fl : Fin64 lo)
    (h : val y = 0 ∨ (val sh = 0 ∧ val lo = 0)) (f : Fin64 (fsTl nf y sh lo)) : Z (fsTl nf y sh lo) := by
  have hs : val y = 0 ∨ val sh = 0 := h.imp_right And.left
  have hl : val y = 0 ∨ val lo = 0 := h.imp_right And.right
  have th := z_mul fy fs hs
  refine ⟨f, ?_⟩
  unfold fsTl at f ⊢
  cases nf
  · have z : val y * val sh + val (-(y * sh)) = 0 := by
      rw [val_neg th.1, th.2, neg_zero, add_zero]; rcases hs with c | c <;> simp [c]
    have p : Fin64 (ExecFloat.Binary.fma y sh (-(y * sh))) :=
      fma_fin fy fs (neg_fin th.1) (by rw [z, abs_zero]; positivity)
    have vp : val (ExecFloat.Binary.fma y sh (-(y * sh))) = 0 := by rw [fma_val p, z, round0]
    exact (ma_z false fy fl p hl).2.trans vp
  · change Fin64 (y * lo + dkP y sh (y * sh)) at f
    have fd := (fin_add f).2
    have vd := z_dkP fy fs th hs fd
    exact (ma_z true fy fl fd hl).2.trans vd

/-- At `|x| = 1` the three parts of the logarithm are `0`. -/
theorem z_log (nf : Bool) {r s0 ll : Binary64} (hr : Z r) (hs : Z s0) (hl : Z ll) :
    Z (fsSh r s0) ∧ Z (fsLo nf r s0 ll) ∧ Z (fsM nf r s0) := by
  have c1h : Fin64 (d64 Fs.wC1h) := (of_decodes (w := Fs.wC1h)
    (q := 3248660424278399 / 2251799813685248) (by decide +kernel)).1
  have c1l : Fin64 (d64 Fs.wC1l) := by decide +kernel
  have c2 : Fin64 (d64 Fs.wC2) := by decide +kernel
  have c3 : Fin64 (d64 Fs.wC3) := by decide +kernel
  have c4 : Fin64 (d64 Fs.wC4) := by decide +kernel
  have c5 : Fin64 (d64 Fs.wC5) := by decide +kernel
  have c6 : Fin64 (d64 Fs.wC6) := by decide +kernel
  have c7 : Fin64 (d64 Fs.wC7) := by decide +kernel
  have p := z_mul hr.1 c1h (.inl hr.2)
  have r2 := z_mul hr.1 hr.1 (.inl hr.2)
  have sh : Z (fsSh r s0) := z_add hs p
  have ma1 : ∀ b c : Binary64, Fin64 b → Fin64 c →
      Fin64 (ma nf r b c) ∧ val (ma nf r b c) = val c := fun b c fb fc => ma_z nf hr.1 fb fc (.inl hr.2)
  have ma2 : ∀ b c : Binary64, Fin64 b → Fin64 c →
      Fin64 (ma nf (r * r) b c) ∧ val (ma nf (r * r) b c) = val c := fun b c fb fc => ma_z nf r2.1 fb fc (.inl r2.2)
  have pd : Z (pdTP nf r (d64 Fs.wC1h) (r * d64 Fs.wC1h)) := by
    cases nf
    · change Z (ExecFloat.Binary.fma r (d64 Fs.wC1h) (-(r * d64 Fs.wC1h)))
      have z : val r * val (d64 Fs.wC1h) + val (-(r * d64 Fs.wC1h)) = 0 := by
        rw [val_neg p.1, p.2, hr.2, zero_mul, neg_zero, add_zero]
      have f : Fin64 (ExecFloat.Binary.fma r (d64 Fs.wC1h) (-(r * d64 Fs.wC1h))) :=
        fma_fin hr.1 c1h (neg_fin p.1) (by rw [z, abs_zero]; positivity)
      exact ⟨f, by rw [fma_val f, z, round0]⟩
    · change Z (dkP r (d64 Fs.wC1h) (r * d64 Fs.wC1h))
      have h1 : |val (d64 Fs.wC1h)| < 2 ^ (65 : ℤ) := by
        have := (Fs.fs_lt (x := d64 Fs.wC1h) (a := 0x4000000000000000#64) (by decide) (by decide)
          (by decide +kernel)).2
        refine this.trans_le ?_
        unfold wordAbs; norm_num
      obtain ⟨-, f, v, -⟩ := dkP_zero hr.1 c1h (by rw [hr.2, abs_zero]; positivity) h1 (.inl hr.2)
      exact ⟨f, v⟩
  have w : Z (fsW nf r s0 ll) := by
    unfold fsW
    refine z_add (z_add pd ?_) (z_sub p (z_sub sh hs))
    have := ma1 _ _ c1l hl.1
    exact ⟨this.1, this.2.trans hl.2⟩
  have q : Fin64 (fsQ nf r (r * r)) := by
    unfold fsQ fsQu
    exact (ma2 _ _ (ma2 _ _ (ma1 _ _ c7 c6).1 (ma1 _ _ c5 c4).1).1 (ma1 _ _ c3 c2).1).1
  refine ⟨sh, ?_, ?_⟩
  · have := ma2 _ _ q w.1
    exact ⟨this.1, this.2.trans w.2⟩
  · have := ma2 _ _ c2 sh.1
    exact ⟨this.1, this.2.trans sh.2⟩

theorem z_absW {a : Binary64} (h : Z a) : (absW a).toNat = 0 := by
  rcases z_words h with e | e <;> subst e <;> decide

/-- The table gives `1` and the tail `0` at the index `0`. -/
def TabZ (E : List (BitVec 64)) : Prop :=
  fsT (fsExp E) (d64 wSH44) = d64 0x3ff0000000000000 ∧ fsTt (fsExp E) (d64 wSH44) = d64 0

private theorem sh44 : Fin64 (d64 wSH44) ∧ val (d64 wSH44) = 3 * 2 ^ 43 := by
  have := of_decodes (w := wSH44) (q := 3 * 2 ^ 43) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem z0 : Z (d64 0) := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem same {x w : Binary64} (h : val x = val w) (h0 : val w ≠ 0) : x = w := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel w) h (fun h' => h0 (h.symm.trans h'))
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← ExecFloat.Binary.ofNatBits_toNatBits w]
  change ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel x).bits.toNat = _
  rw [this]; rfl

private theorem ma_q1 (nf : Bool) {one q : Binary64} (h1 : Fin64 one ∧ val one = 1) (hq : Z q)
    (e : one = d64 0x3ff0000000000000) : ma nf one q one = d64 0x3ff0000000000000 := by
  have m := ma_z nf h1.1 hq.1 h1.1 (.inr hq.2)
  rw [← e]
  exact same m.2 (by rw [h1.2]; norm_num)

/-- **The value is `1` exactly** where `y` or the logarithm is `0`, if `tl` is finite. -/
theorem one_exact (nf : Bool) {E : List (BitVec 64)} (h1 : TabZ E) {y sh lo m : Binary64}
    (fy : Fin64 y) (fs : Fin64 sh) (fl : Fin64 lo) (fm : Fin64 m)
    (h : val y = 0 ∨ (val sh = 0 ∧ val lo = 0 ∧ val m = 0)) (ft : Fin64 (fsTl nf y sh lo)) :
    ma nf (fsT (fsExp E) (fsV nf y m))
        (fsq0 nf (y * sh - (fsV nf y m - d64 wSH44)) (fsTl nf y sh lo) (fsTt (fsExp E) (fsV nf y m)))
        (fsT (fsExp E) (fsV nf y m)) = d64 0x3ff0000000000000 := by
  have tl := z_tl nf fy fs fl (h.imp_right fun c => ⟨c.1, c.2.1⟩) ft
  have th := z_mul fy fs (h.imp_right And.left)
  have ev : fsV nf y m = d64 wSH44 := by
    have := ma_z nf fy fm sh44.1 (h.imp_right fun c => c.2.2)
    exact same this.2 (by rw [sh44.2]; positivity)
  rw [ev, h1.1, h1.2]
  generalize fsTl nf y sh lo = t at *
  generalize y * sh = u at *
  have d0 : Z (d64 wSH44 - d64 wSH44) := by
    have f : Fin64 (d64 wSH44 - d64 wSH44) := sub_fin sh44.1 sh44.1 (by rw [sub_self, abs_zero]; positivity)
    exact ⟨f, by rw [sub_val f, sub_self, round0]⟩
  have rr := z_sub th d0
  generalize u - (d64 wSH44 - d64 wSH44) = a at *
  have ln : Fin64 (d64 Fs.wLN) := by decide +kernel
  have e2c : Fin64 (d64 Fs.wE2) := by decide +kernel
  have e3 : Fin64 (d64 Fs.wE3) := by decide +kernel
  have e4 : Fin64 (d64 Fs.wE4) := by decide +kernel
  have e5 : Fin64 (d64 Fs.wE5) := by decide +kernel
  have re := z_add rr tl
  have r2 := z_mul re.1 re.1 (.inl re.2)
  have q : Z (fsq0 nf a t (d64 0)) := by
    unfold fsq0 fsQe
    have x1 := ma_z nf tl.1 ln z0.1 (.inl tl.2)
    have x2 := ma_z nf re.1 e5 e4 (.inl re.2)
    have x3 := ma_z nf re.1 e3 e2c (.inl re.2)
    have x4 := ma_z nf r2.1 x2.1 x3.1 (.inl r2.2)
    have x5 := ma_z nf r2.1 x4.1 x1.1 (.inl r2.2)
    have x6 := ma_z nf rr.1 ln x5.1 (.inl rr.2)
    exact ⟨x6.1, x6.2.trans (x5.2.trans (x1.2.trans z0.2))⟩
  have one : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := one_val64
  exact ma_q1 nf one q rfl

end Mathri.Pow.F64.Sel
