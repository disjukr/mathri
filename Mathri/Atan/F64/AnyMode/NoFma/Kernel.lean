/-
The kernel of `Mathri.Atan.F64.AnyMode.Kernel` without FMA, in every rounding mode: the same table, the same
points and polynomial. The exact error of `qh·t + 1` comes from the short point `t` (`t·t` and `(qh - t)·t`
are exact), the first residual from Dekker's product; the other FMAs are a product and a sum.
-/
module

public import Mathri.Atan.F64.AnyMode.Kernel
public import Mathri.F64.ProdM

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The model -/

/-- `ab + c` as `p + c` plus Dekker's error of `p = ab`: rounded once if `p + c` is exact. -/
noncomputable def anfE (m : Mode) (a b c : Binary64) : Binary64 :=
  let p := ExecFloat.Binary.mul a b m
  ExecFloat.Binary.add (ExecFloat.Binary.add p c m) (dkPM m a b p) m

/-- `amP` without FMA. -/
noncomputable def anfP (m : Mode) (S : Binary64) : Binary64 :=
  maM m false (ExecFloat.Binary.mul S S m)
    (maM m false S (d64 F64.CR.FastData.W.wC9) (d64 F64.CR.FastData.W.wC7))
    (maM m false S (d64 F64.CR.FastData.W.wC5) (d64 F64.CR.FastData.W.wC3))

/-- The Taylor branch. -/
noncomputable def anfKT (m : Mode) (qh ql : Binary64) : Binary64 × Binary64 :=
  let S := ExecFloat.Binary.mul qh qh m
  (qh, maM m false (ExecFloat.Binary.mul qh S m) (anfP m S) (maM m false (-S) ql ql))

/-- The table branch on the point `t` and the entry `th + tl` of `arctan t`. -/
noncomputable def anfKB (m : Mode) (qh ql t th tl : Binary64) : Binary64 × Binary64 :=
  let n := ExecFloat.Binary.sub qh t m
  let tt := ExecFloat.Binary.mul t t m
  let nt := ExecFloat.Binary.mul n t m
  let dh := ExecFloat.Binary.add (ExecFloat.Binary.add (d64 wOne64) tt m) nt m
  let dhm := ExecFloat.Binary.sub dh (d64 wOne64) m
  let c := ExecFloat.Binary.add (ExecFloat.Binary.sub tt dhm m) nt m
  let dl := maM m false ql t c
  let R := ExecFloat.Binary.div (d64 wOne64) dh m
  let zh := ExecFloat.Binary.mul n R m
  let r1 := anfE m (-zh) dh n
  let res := maM m false (-zh) dl (ExecFloat.Binary.add r1 ql m)
  let S := ExecFloat.Binary.mul zh zh m
  let T := ExecFloat.Binary.mul zh S m
  let s := ExecFloat.Binary.add th zh m
  let e := ExecFloat.Binary.add (ExecFloat.Binary.sub th s m) zh m
  (s, ExecFloat.Binary.add (maM m false T (anfP m S) (maM m false R res tl)) e m)

/-- **The kernel**: `(h, l) ≈ arctan (qh + ql)`. -/
noncomputable def anfK (m : Mode) (qh ql : Binary64) : Binary64 × Binary64 :=
  if (bits64 qh).toNat < wTay2 then anfKT m qh ql
  else
    let tw := a64TW qh
    let j := (tw - BitVec.ofNat 64 wT02) >>> 46
    anfKB m qh ql (d64 tw.toNat) (a64Tab F64.XData.Th j) (a64Tab F64.XData.Tl j)

/-! ## The program -/

/-- `anfP` on `[S, …]`. -/
def anfPIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .add64 (.mul64 (.mul64 (v# 0) (v# 0))
      (.add64 (.mul64 (v# 0) (.f64 F64.CR.FastData.W.wC9)) (.f64 F64.CR.FastData.W.wC7)))
    (.add64 (.mul64 (v# 0) (.f64 F64.CR.FastData.W.wC5)) (.f64 F64.CR.FastData.W.wC3))

/-- The kernel, on `[ql, qh]`. -/
def anfKIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode, without FMA: h + l ~ arctan(qh + ql) within 2^-63 of it, for \
      2^-500 <= qh < 255 and |ql| <= 2^-48 qh.") <|
  .ite (.ult (.bits64 (v# 1)) (.word 0x3f70200000000000#64))
    -- [S, ql, qh]
    (.note (.rem "qh < 2^-8 (1 + 2^-7): Taylor series, l = qh S P(S) + ql (1 - S), S = qh^2.") <|
      .let_ "S" (.mul64 (v# 1) (v# 1))
      (.tcons (v# 2) (.tcons (.add64 (.mul64 (.mul64 (v# 2) (v# 0)) anfPIR)
        (.add64 (.mul64 (.neg64 (v# 0)) (v# 1)) (v# 1))) .tnil)))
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
        dh + dl = 1 + (qh + ql) t. t t and n t are exact, t being short.") <|
      .let_ "n" (.sub64 (v# 4) (v# 1))
    -- [tt, n, j, t, tw, ql, qh]
    (.let_ "tt" (.mul64 (v# 2) (v# 2))
    -- [nt, tt, n, j, t, tw, ql, qh]
    (.let_ "nt" (.mul64 (v# 1) (v# 3))
    -- [dh, nt, tt, n, j, t, tw, ql, qh]
    (.let_ "dh" (.add64 (.add64 (.f64 wOne64) (v# 1)) (v# 0))
    -- [dhm, dh, nt, tt, n, j, t, tw, ql, qh]
    (.let_ "dhm" (.sub64 (v# 0) (.f64 wOne64))
    -- [c, dhm, dh, nt, tt, n, j, t, tw, ql, qh]
    (.let_ "c" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2))
    -- [dl, c, dhm, dh, nt, tt, n, j, t, tw, ql, qh]
    (.let_ "dl" (.add64 (.mul64 (v# 9) (v# 7)) (v# 0))
    -- [R, dl, c, dhm, dh, nt, tt, n, j, t, tw, ql, qh]
    (.let_ "R" (.div64 (.f64 wOne64) (v# 3))
    -- [zh, R, dl, c, dhm, dh, nt, tt, n, j, t, tw, ql, qh]
    (.note (.rem "zh = n/dh, and h = zh + res/dh up to a negligible term.") <|
      .let_ "zh" (.mul64 (v# 7) (v# 0))
    -- [mz, zh, R, dl, c, dhm, dh, nt, tt, n, j, t, tw, ql, qh]
    (.let_ "mz" (.neg64 (v# 0))
    -- [p, mz, zh, R, dl, c, dhm, dh, nt, tt, n, j, t, tw, ql, qh]
    (.let_ "p" (.mul64 (v# 0) (v# 6))
    -- [r1, p, mz, zh, R, dl, c, dhm, dh, nt, tt, n, j, t, tw, ql, qh]
    (.note (.rem "r1 = n - zh dh, rounded once: n + p is exact.") <|
      .let_ "r1" (.add64 (.add64 (v# 0) (v# 10)) (dkPCall (v# 1) (v# 7) (v# 0)))
    -- [res, r1, p, mz, zh, R, dl, c, dhm, dh, nt, tt, n, j, t, tw, ql, qh]
    (.let_ "res" (.add64 (.mul64 (v# 2) (v# 5)) (.add64 (v# 0) (v# 15)))
    -- [S, res, r1, p, mz, zh, R, …]
    (.let_ "S" (.mul64 (v# 4) (v# 4))
    -- [T, S, res, r1, p, mz, zh, R, …]
    (.let_ "T" (.mul64 (v# 5) (v# 0))
    -- [th, T, S, res, r1, p, mz, zh, R, …]
    (.note (.rem "arctan t = Th[j] + Tl[j]; h = Th[j] + zh, e its rounding error.") <|
      .let_ "th" (.ofBits64 (.table "" F64.XData.Th (v# 15)))
    -- [s, th, T, S, res, r1, p, mz, zh, R, …]
    (.let_ "s" (.add64 (v# 0) (v# 7))
    -- [e, s, th, T, S, res, r1, p, mz, zh, R, dl, c, dhm, dh, nt, tt, n, j, …]
    (.let_ "e" (.add64 (.sub64 (v# 1) (v# 0)) (v# 8))
    (.tcons (v# 1) (.tcons (.add64 (.add64 (.mul64 (v# 3) (.let_ "S" (v# 4) anfPIR))
      (.add64 (.mul64 (v# 10) (v# 5)) (.ofBits64 (.table "" F64.XData.Tl (v# 18))))) (v# 0))
      .tnil)))))))))))))))))))))))

theorem anfKIR_evalM (m : Mode) (pool : Nat → Binary32) (qh ql : Binary64) :
    anfKIR.evalM m pool (.cons ql (.cons qh .nil)) = ((anfK m qh ql).1, (anfK m qh ql).2, ()) := by
  unfold anfKIR anfK
  by_cases h : (bits64 qh).toNat < wTay2
  · have h' : decide ((bits64 qh).toNat < (0x3f70200000000000#64).toNat) = true := decide_eq_true h
    simp only [Exp.evalM, Env.get, anfPIR, h, h', anfKT, anfP, maM, ↓reduceIte, Bool.false_eq_true]
  · have h' : decide ((bits64 qh).toNat < (0x3f70200000000000#64).toNat) = false :=
      decide_eq_false h
    simp only [Exp.evalM, Env.get, anfPIR, h, h', anfKB, anfP, anfE, maM, dkPCall_evalM, ↓reduceIte,
      a64Tab, a64TW, wT02, Bool.false_eq_true]

/-- `(h, l)` by a call of `atan64_any_nf` on `qh` and `ql`, then `body` on `[l, h, …]`. -/
def anfCall {Γ : List Ty} {t : Ty} (qh ql : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) :
    Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64, .f64]) (params := ["qh", "ql"]) "atan64_any_nf" .hot anfKIR
      (.tcons qh (.tcons ql .tnil))) body

theorem anfCall_evalM {Γ : List Ty} {t : Ty} (qh ql : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (anfCall qh ql body).evalM m pool ρ =
      body.evalM m pool (.cons (anfK m (qh.evalM m pool ρ) (ql.evalM m pool ρ)).2
        (.cons (anfK m (qh.evalM m pool ρ) (ql.evalM m pool ρ)).1 ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ)))
    (anfKIR_evalM m pool (qh.evalM m pool ρ) (ql.evalM m pool ρ))

end Mathri.Atan
