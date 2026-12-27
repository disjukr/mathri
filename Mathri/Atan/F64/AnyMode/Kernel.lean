/-
The kernel of the binary64 arctangent family in every rounding mode: `(h, l)` with `h + l` within
`2^-63` of `arctan (qh + ql)`, relatively, for a double-double `qh + ql` with
`2^-500 ≤ qh < 255` and `|ql| ≤ 2^-48·qh` (`Mathri.Atan.amK_spec` in
`Mathri.Atan.F64.AnyMode.KernelSpec`). This module has the Lean model `amK` and the program `amKIR`.

    qh < 2^-8 (1 + 2^-7):  h = qh,  l = qh·S·P(S) + ql (1 - S),  S = qh·qh
    otherwise:             t = qh rounded to 7 significant bits, n = qh - t (exact),
                           dh + dl = 1 + (qh + ql)·t,  zh = n·(1/dh),  S = zh·zh
                           (h, e) = Fast2Sum(Th[j], zh),  l = zh·S·P(S) + res/dh + Tl[j] + e

`Th + Tl` is `arctan t` (`Mathri.Atan.F64.XData`), `P` the Taylor series to the ninth power.
-/
module

public import Mathri.Atan.F64.Kernel
public import Mathri.Atan.F64.XData
public import Mathri.Atan.F64.CR.FastData
public import Mathri.F64.Mode
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The model -/

/-- `P(S) ≈ (arctan h - h)/h³` for `S = h²`, in the mode `m`. -/
noncomputable def amP (m : Mode) (S : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul S S m)
    (ExecFloat.Binary.fma S (d64 F64.CR.FastData.W.wC9) (d64 F64.CR.FastData.W.wC7) m)
    (ExecFloat.Binary.fma S (d64 F64.CR.FastData.W.wC5) (d64 F64.CR.FastData.W.wC3) m) m

/-- The Taylor branch. -/
noncomputable def amKT (m : Mode) (qh ql : Binary64) : Binary64 × Binary64 :=
  let S := ExecFloat.Binary.mul qh qh m
  (qh, ExecFloat.Binary.fma (ExecFloat.Binary.mul qh S m) (amP m S)
    (ExecFloat.Binary.fma (-S) ql ql m) m)

/-- The table branch on the point `t` and the entry `th + tl` of `arctan t`. -/
noncomputable def amKB (m : Mode) (qh ql t th tl : Binary64) : Binary64 × Binary64 :=
  let n := ExecFloat.Binary.sub qh t m
  let dh := ExecFloat.Binary.fma qh t (d64 wOne64) m
  let dl := ExecFloat.Binary.fma ql t
    (ExecFloat.Binary.fma qh t (ExecFloat.Binary.sub (d64 wOne64) dh m) m) m
  let R := ExecFloat.Binary.div (d64 wOne64) dh m
  let zh := ExecFloat.Binary.mul n R m
  let res := ExecFloat.Binary.fma (-zh) dl
    (ExecFloat.Binary.add (ExecFloat.Binary.fma (-zh) dh n m) ql m) m
  let S := ExecFloat.Binary.mul zh zh m
  let T := ExecFloat.Binary.mul zh S m
  let s := ExecFloat.Binary.add th zh m
  let e := ExecFloat.Binary.add (ExecFloat.Binary.sub th s m) zh m
  (s, ExecFloat.Binary.add (ExecFloat.Binary.fma T (amP m S) (ExecFloat.Binary.fma R res tl m) m)
    e m)

/-- **The kernel**: `(h, l) ≈ arctan (qh + ql)`. -/
noncomputable def amK (m : Mode) (qh ql : Binary64) : Binary64 × Binary64 :=
  if (bits64 qh).toNat < wTay2 then amKT m qh ql
  else
    let tw := a64TW qh
    let j := (tw - BitVec.ofNat 64 wT02) >>> 46
    amKB m qh ql (d64 tw.toNat) (a64Tab F64.XData.Th j) (a64Tab F64.XData.Tl j)

/-! ## The program -/

/-- `amP` on `[S, …]`. -/
def amPIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .fma64 (.mul64 (v# 0) (v# 0))
    (.fma64 (v# 0) (.f64 F64.CR.FastData.W.wC9) (.f64 F64.CR.FastData.W.wC7))
    (.fma64 (v# 0) (.f64 F64.CR.FastData.W.wC5) (.f64 F64.CR.FastData.W.wC3))

/-- The kernel, on `[ql, qh]`. -/
def amKIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode: h + l ~ arctan(qh + ql) within 2^-63 of it, for \
      2^-500 <= qh < 255 and |ql| <= 2^-48 qh.") <|
  .ite (.ult (.bits64 (v# 1)) (.word 0x3f70200000000000#64))
    -- [S, ql, qh]
    (.note (.rem "qh < 2^-8 (1 + 2^-7): Taylor series, l = qh S P(S) + ql (1 - S), S = qh^2.") <|
      .let_ "S" (.mul64 (v# 1) (v# 1))
      (.tcons (v# 2) (.tcons (.fma64 (.mul64 (v# 2) (v# 0)) amPIR
        (.fma64 (.neg64 (v# 0)) (v# 1) (v# 1))) .tnil)))
    -- [tw, ql, qh]
    (.note (.rem "t = qh rounded to 7 significant bits, j its index.") <|
      .let_ "tw" (.and (.iadd (.bits64 (v# 1)) (.word 0x200000000000#64))
        (.word 0xffffc00000000000#64))
    -- [t, tw, ql, qh]
    (.let_ "t" (.ofBits64 (v# 0))
    -- [j, t, tw, ql, qh]
    (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
    -- [n, j, t, tw, ql, qh]
    (.note (.rem "arctan q = arctan t + arctan h, h = (q - t)/(1 + q t): n = qh - t is exact, \
        dh + dl = 1 + (qh + ql) t.") <|
      .let_ "n" (.sub64 (v# 4) (v# 1))
    -- [dh, n, j, t, tw, ql, qh]
    (.let_ "dh" (.fma64 (v# 5) (v# 2) (.f64 wOne64))
    -- [dl, dh, n, j, t, tw, ql, qh]
    (.let_ "dl" (.fma64 (v# 5) (v# 3) (.fma64 (v# 6) (v# 3) (.sub64 (.f64 wOne64) (v# 0))))
    -- [R, dl, dh, n, j, t, tw, ql, qh]
    (.let_ "R" (.div64 (.f64 wOne64) (v# 1))
    -- [zh, R, dl, dh, n, j, t, tw, ql, qh]
    (.note (.rem "zh = n/dh, and h = zh + res/dh up to a negligible term.") <|
      .let_ "zh" (.mul64 (v# 3) (v# 0))
    -- [res, zh, R, dl, dh, n, j, t, tw, ql, qh]
    (.let_ "res" (.fma64 (.neg64 (v# 0)) (v# 2)
      (.add64 (.fma64 (.neg64 (v# 0)) (v# 3) (v# 4)) (v# 8)))
    -- [S, res, zh, R, dl, dh, n, j, t, tw, ql, qh]
    (.let_ "S" (.mul64 (v# 1) (v# 1))
    -- [T, S, res, zh, R, dl, dh, n, j, t, tw, ql, qh]
    (.let_ "T" (.mul64 (v# 2) (v# 0))
    -- [th, T, S, res, zh, R, dl, dh, n, j, t, tw, ql, qh]
    (.note (.rem "arctan t = Th[j] + Tl[j]; h = Th[j] + zh, e its rounding error.") <|
      .let_ "th" (.ofBits64 (.table "" F64.XData.Th (v# 8)))
    -- [s, th, T, S, res, zh, R, …]
    (.let_ "s" (.add64 (v# 0) (v# 4))
    -- [e, s, th, T, S, res, zh, R, dl, dh, n, j, …]
    (.let_ "e" (.add64 (.sub64 (v# 1) (v# 0)) (v# 5))
    (.tcons (v# 1) (.tcons (.add64 (.fma64 (v# 3) (.let_ "S" (v# 4) amPIR)
      (.fma64 (v# 7) (v# 5) (.ofBits64 (.table "" F64.XData.Tl (v# 11))))) (v# 0))
      .tnil))))))))))))))))

theorem amKIR_evalM (m : Mode) (pool : Nat → Binary32) (qh ql : Binary64) :
    amKIR.evalM m pool (.cons ql (.cons qh .nil)) = ((amK m qh ql).1, (amK m qh ql).2, ()) := by
  unfold amKIR amK
  by_cases h : (bits64 qh).toNat < wTay2
  · have h' : decide ((bits64 qh).toNat < (0x3f70200000000000#64).toNat) = true := decide_eq_true h
    simp only [Exp.evalM, Env.get, amPIR, h, h', amKT, amP, ↓reduceIte]
  · have h' : decide ((bits64 qh).toNat < (0x3f70200000000000#64).toNat) = false :=
      decide_eq_false h
    simp only [Exp.evalM, Env.get, amPIR, h, h', amKB, amP, ↓reduceIte, a64Tab, a64TW,
      wT02, Bool.false_eq_true]

/-- `(h, l)` by a call of `atan64_any` on `qh` and `ql`, then `body` on `[l, h, …]`. -/
def amCall {Γ : List Ty} {t : Ty} (qh ql : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) :
    Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64, .f64]) (params := ["qh", "ql"]) "atan64_any" .hot amKIR
      (.tcons qh (.tcons ql .tnil))) body

theorem amCall_evalM {Γ : List Ty} {t : Ty} (qh ql : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (amCall qh ql body).evalM m pool ρ =
      body.evalM m pool (.cons (amK m (qh.evalM m pool ρ) (ql.evalM m pool ρ)).2
        (.cons (amK m (qh.evalM m pool ρ) (ql.evalM m pool ρ)).1 ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ)))
    (amKIR_evalM m pool (qh.evalM m pool ρ) (ql.evalM m pool ρ))

end Mathri.Atan
