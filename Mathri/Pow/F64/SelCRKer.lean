/-
The correctly rounded kernel of the binary64 powers without unpredictable branches, for the SPMD versions: the
exponential and the rounding test of `Mathri.Pow.F64.CR.FastEnds` on every input, and a select on `|th| < 1080`
between its value and `+∞` or `+0`. The flag beside the value is not `0` where the slow program has to run:
below `1080` with `|th|` or `|tl|` off the range of the test, or a failed test.

`crS…` is the kernel of `pown`: the sign of `x^n` goes into `T`, and `|n| > 2^53` (`n` then rounds) sets the
flag below `1080`.
-/
module

public import Mathri.Pow.F64.SelSign
public import Mathri.Pow.F64.SelP0Ker
public import Mathri.Pow.F64.CR.FastRed

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44)
open Mathri.Pow.F64.Fs

/-- The flag below `1080`: not `0` for `|th| ≥ a`, `|tl| ≥ 2^-6`, or a failed test `z`. -/
def coldC (a atH atL z : BitVec 64) : BitVec 64 :=
  (if decide (atH.toNat < w1080.toNat) then 1#64 else 0#64) &&&
    ((if decide (atH.toNat < a.toNat) then 0#64 else 1#64) |||
      ((if decide (atL.toNat < wTl.toNat) then 0#64 else 1#64) ||| z))

/-- `coldC` for `pown`: `|n| > 2^53` sets it as well. -/
def coldS (a atH atL z n : BitVec 64) : BitVec 64 :=
  coldC a atH atL (z ||| (if decide ((n + 0x20000000000000#64).toNat < 0x40000000000001) then 0#64 else 1#64))

/-- The model of `crCoreIR`. -/
def crRun (nf : Bool) (E : List (BitVec 64)) (y r s0 ll : Binary64) : Binary64 × BitVec 64 × Unit :=
  let th := y * fsSh r s0
  let tl := fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)
  let v := fsV nf y (fsM nf r s0)
  let c := crLast nf (fsT E v) (fsq nf (th - (v - d64 wSH44)) tl (fsTt E v)) tl (th - (v - d64 wSH44) + tl)
  (if decide ((absW th).toNat < w1080.toNat) then c.1 else satV th,
    coldC (Red.bCr nf) (absW th) (absW tl) c.2, ())

/-- The model of `crCoreSIR`. -/
def crRunS (nf : Bool) (E : List (BitVec 64)) (sg n : BitVec 64) (y r s0 ll : Binary64) :
    Binary64 × BitVec 64 × Unit :=
  let th := y * fsSh r s0
  let tl := fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)
  let v := fsV nf y (fsM nf r s0)
  let c := crLast nf (xorV sg (fsT E v)) (fsq nf (th - (v - d64 wSH44)) tl (fsTt E v)) tl
    (th - (v - d64 wSH44) + tl)
  (if decide ((absW th).toNat < w1080.toNat) then c.1 else satS sg th,
    coldS (Red.bCr nf) (absW th) (absW tl) c.2 n, ())

/-- The select and the flag, on the value and the test's word of `crLastIR` and what precedes. -/
def crSelIR (a : BitVec 64) {Γ : List Ty} : Exp (.u64 :: .f64 :: EndCtx Γ) (.tup [.f64, .u64]) :=
  .note (.rem "value for |th| < 1080, and 2^th is +inf or +0 beyond: a select, not a branch. Below 1080") <|
  .note (.rem "cold is not 0 where the slow function has to run: |th| or |tl| off the range of the test,") <|
  .note (.rem "or a failed test.") <|
  .let_ "at" (.and (.bits64 (v# 11)) (.word mask))
  (.let_ "atl" (.and (.bits64 (v# 11)) (.word mask))
  (.let_ "sat" (.ite (.lt64 (v# 13) (.f64 0)) (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
  (.tcons (.ite (.ult (v# 2) (.word w1080)) (v# 4) (v# 0))
    (.tcons (.and (.ite (.ult (v# 2) (.word w1080)) (.word 1#64) (.word 0#64))
      (.or (.ite (.ult (v# 2) (.word a)) (.word 0#64) (.word 1#64))
        (.or (.ite (.ult (v# 1) (.word wTl)) (.word 0#64) (.word 1#64)) (v# 3)))) .tnil))))

/-- The kernel on `[ll, s0, r, y, …]`. -/
def crCoreIR (nf : Bool) (E : List (BitVec 64)) (a : BitVec 64) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  .unpack (names := ["th", "tl", "v"]) (fkPIR nf)
    (fkEIR E (fsqIR nf) (.unpack (names := ["value", "ziv"]) (crLastIR nf) (crSelIR a)))

private theorem fsqIR_eval (nf : Bool) {Δ : List Ty} (ρ : Env Δ) (rr re e2 tl Tt : Exp Δ .f64)
    (h1 : re.evalP P0 ρ = rr.evalP P0 ρ + tl.evalP P0 ρ)
    (h2 : e2.evalP P0 ρ = re.evalP P0 ρ * re.evalP P0 ρ) :
    (fsqIR nf rr re e2 tl Tt).evalP P0 ρ = fsq nf (rr.evalP P0 ρ) (tl.evalP P0 ρ) (Tt.evalP P0 ρ) := by
  simp only [fsqIR, maIR_eval, Exp.evalP, h1, h2]; rfl

private theorem fkPIR_eval (nf : Bool) {Γ : List Ty} (y r s0 ll : Binary64) (ρ : Env Γ) :
    (fkPIR nf (Γ := Γ)).evalP P0 (.cons ll (.cons s0 (.cons r (.cons y ρ)))) =
      (y * fsSh r s0, fsTl nf y (fsSh r s0) (fsLo nf r s0 ll), fsV nf y (fsM nf r s0), ()) := by
  simp only [Fs.fkPIR, Fs.fsLoIR, maIR_eval, pdTPIR_eval, Exp.evalP, Env.get]
  rfl

private theorem crSelIR_eval (a ziv : BitVec 64) (value q T : Binary64) (j b : BitVec 64)
    (e2 re rr v tl th : Binary64) {Γ : List Ty} (ρ : Env Γ) :
    (crSelIR a).evalP P0 (.cons ziv (.cons value (.cons q (.cons T (.cons j (.cons b (.cons e2 (.cons re (.cons rr
      (.cons v (.cons tl (.cons th ρ)))))))))))) =
      (if decide ((absW th).toNat < w1080.toNat) then value else satV th,
        coldC a (absW th) (absW tl) ziv, ()) := by
  unfold crSelIR coldC satV absW
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

theorem crCoreIR_eval (nf : Bool) (E : List (BitVec 64)) (a : BitVec 64) {Γ : List Ty} (y r s0 ll : Binary64)
    (ha : a = Red.bCr nf) (ρ : Env Γ) :
    (crCoreIR nf E a).evalP P0 (.cons ll (.cons s0 (.cons r (.cons y ρ)))) = crRun nf E y r s0 ll := by
  subst ha
  have he : ∀ v tl th : Binary64, (fkEIR E (fsqIR nf) (.unpack (names := ["value", "ziv"]) (crLastIR nf)
      (crSelIR (Red.bCr nf) (Γ := .f64 :: .f64 :: .f64 :: .f64 :: Γ)))).evalP P0
        (.cons v (.cons tl (.cons th (.cons ll (.cons s0 (.cons r (.cons y ρ))))))) =
      (let c := crLast nf (fsT E v) (fsq nf (th - (v - d64 wSH44)) tl (fsTt E v)) tl (th - (v - d64 wSH44) + tl)
       (if decide ((absW th).toNat < w1080.toNat) then c.1 else satV th,
         coldC (Red.bCr nf) (absW th) (absW tl) c.2, ())) := fun v tl th => by
    simp only [Fs.fkEIR, Exp.evalP, Env.get]
    rw [fsqIR_eval]
    case h1 => simp only [Exp.evalP, Env.get]
    case h2 => simp only [Exp.evalP, Env.get]
    simp only [Exp.evalP, Env.get]
    rw [crLastIR_eval]
    exact crSelIR_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp only [crCoreIR, Exp.evalP, Env.pushT, List.reverseAux, fkPIR_eval, he]
  rfl

/-! ## `pown` -/

/-- `crSelIR` for `pown`, on `[ziv, value, …, th, ll, s0, r, y, sg, n, …]`. -/
def crSelSIR (a : BitVec 64) {Γ : List Ty} :
    Exp (.u64 :: .f64 :: EndCtx (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ)) (.tup [.f64, .u64]) :=
  .note (.rem "value for |th| < 1080, and 2^th is +inf or +0 beyond, with the sign of x^n: a select, not a") <|
  .note (.rem "branch. Below 1080 cold is not 0 where the slow function has to run: |th| or |tl| off the range") <|
  .note (.rem "of the test, a failed test, or |n| > 2^53, where rounding n to binary64 matters.") <|
  .let_ "at" (.and (.bits64 (v# 11)) (.word mask))
  (.let_ "atl" (.and (.bits64 (v# 11)) (.word mask))
  (.let_ "sat" (.ofBits64 (.xor (.and (.isub (.shr (.bits64 (v# 13)) 63) (.word 1#64))
    (.word 0x7ff0000000000000#64)) (v# 18)))
  (.tcons (.ite (.ult (v# 2) (.word w1080)) (v# 4) (v# 0))
    (.tcons (.and (.ite (.ult (v# 2) (.word w1080)) (.word 1#64) (.word 0#64))
      (.or (.ite (.ult (v# 2) (.word a)) (.word 0#64) (.word 1#64))
        (.or (.ite (.ult (v# 1) (.word wTl)) (.word 0#64) (.word 1#64))
          (.or (v# 3)
            (.ite (.ult (.iadd (v# 20) (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
              (.word 0#64) (.word 1#64)))))) .tnil))))

/-- `Mathri.Pow.F64.Fs.fkEIR` with `T` taking the sign `sg`, on `[v, tl, th, ll, s0, r, y, sg, n, …]`, then
`last`. -/
def crExpSIR (nf : Bool) (E : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    (last : Exp (EndCtx (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ)) t) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ) t :=
  .note (.rem "2^(th + tl) = T*(1 + q): T from the table, q a polynomial in the rest re. T has the sign") <|
  .note (.rem "of x^n") <|
  .let_ "rr" (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44)))
  (.let_ "re" (.add64 (v# 0) (v# 2))
  (.let_ "e2" (.mul64 (v# 0) (v# 0))
  (.let_ "b" (.bits64 (v# 3))
  (.let_ "j" (.shl (.and (v# 0) (.word 255#64)) 1)
  (.let_ "T" (.ofBits64 (.xor (.iadd (.shl (v# 1) 44) (.table "" E (.trunc (v# 0)))) (v# 12)))
  (.let_ "q" (fsqIR nf (v# 5) (v# 4) (v# 3) (v# 7) (.ofBits64 (.table "" E (.trunc (.iadd (v# 1) (.word 1#64))))))
    last))))))

/-- The kernel of `pown` on `[ll, s0, r, y, sg, n, …]`. -/
def crCoreSIR (nf : Bool) (E : List (BitVec 64)) (a : BitVec 64) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .u64]) :=
  .unpack (names := ["th", "tl", "v"]) (fkPIR nf)
    (crExpSIR nf E (.unpack (names := ["value", "ziv"]) (crLastIR nf) (crSelSIR a)))

private theorem crSelSIR_eval (a ziv : BitVec 64) (value q T : Binary64) (j b : BitVec 64)
    (e2 re rr v tl th ll s0 r y : Binary64) (sg n : BitVec 64) {Γ : List Ty} (ρ : Env Γ) :
    (crSelSIR a).evalP P0 (.cons ziv (.cons value (.cons q (.cons T (.cons j (.cons b (.cons e2 (.cons re (.cons rr
      (.cons v (.cons tl (.cons th (.cons ll (.cons s0 (.cons r (.cons y (.cons sg (.cons n ρ)))))))))))))))))) =
      (if decide ((absW th).toNat < w1080.toNat) then value else satS sg th,
        coldS a (absW th) (absW tl) ziv n, ()) := by
  unfold crSelSIR coldS coldC satS absW
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem crCoreSIR_eval (nf : Bool) (E : List (BitVec 64)) (a sg n : BitVec 64) {Γ : List Ty}
    (y r s0 ll : Binary64) (ha : a = Red.bCr nf) (ρ : Env Γ) :
    (crCoreSIR nf E a).evalP P0 (.cons ll (.cons s0 (.cons r (.cons y (.cons sg (.cons n ρ)))))) =
      crRunS nf E sg n y r s0 ll := by
  subst ha
  have he : ∀ v tl th : Binary64, (crExpSIR nf E (.unpack (names := ["value", "ziv"]) (crLastIR nf)
      (crSelSIR (Red.bCr nf) (Γ := Γ)))).evalP
      P0 (.cons v (.cons tl (.cons th (.cons ll (.cons s0 (.cons r (.cons y (.cons sg (.cons n ρ))))))))) =
      (let c := crLast nf (xorV sg (fsT E v)) (fsq nf (th - (v - d64 wSH44)) tl (fsTt E v)) tl
          (th - (v - d64 wSH44) + tl)
       (if decide ((absW th).toNat < w1080.toNat) then c.1 else satS sg th,
         coldS (Red.bCr nf) (absW th) (absW tl) c.2 n, ())) := fun v tl th => by
    rw [← fsTs_eq]
    simp only [crExpSIR, Exp.evalP, Env.get]
    rw [fsqIR_eval]
    case h1 => simp only [Exp.evalP, Env.get]
    case h2 => simp only [Exp.evalP, Env.get]
    simp only [Exp.evalP, Env.get]
    rw [crLastIR_eval]
    exact crSelSIR_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp only [crCoreSIR, Exp.evalP, Env.pushT, List.reverseAux, fkPIR_eval, he]
  rfl

end Mathri.Pow.F64.Sel
