/-
The binary64 `atan2` of every rounding mode, as MathriIR programs and their Lean models. With
`n <= d` the smaller and larger of `|y|`, `|x|`, the quotient `n/d` is a double-double `q + ql`, the
kernel `Mathri.Atan.amK` gives `T = arctan (n/d)`, and `atan2(y, x)` is `sgn y · (C ± T)` with `C`
one of `0`, `π/2`, `π`. `aoFn` ends with `Mathri.F64.fixDD`, faithful (the directed modes of every
`_pN`, `Mathri.TryMode`), `aoCRFn` with `Mathri.F64.zivDD`, rounded in the mode or NaN (those of
`_cr`, `Mathri.TryDir`). Both are NaN for a zero, an infinity or a NaN, and for `x > 0` with
`|y/x|` below `2^-890`.
-/
module

public import Mathri.Atan.F64.AnyMode.ArcFn
public import Mathri.Atan.F64.AnyMode.Fn
public import Mathri.Promise.Try

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- `2^-890`, the least quotient the program takes. -/
def aoWlo : Nat := 0x0850000000000000

/-- `2^-500`, the least quotient the kernel takes. -/
def aoWker : Nat := 0x20b0000000000000

/-- `2^600`, the scale of operands below `1`. -/
def aoWsc : Nat := 0x6570000000000000

/-- `(q, ql)`: the quotient `n/d` as a double-double. -/
noncomputable def aoQ (m : Mode) (n d : Binary64) : Binary64 × Binary64 :=
  let q := ExecFloat.Binary.div n d m
  (q, ExecFloat.Binary.div (ExecFloat.Binary.fma (-q) d n m) d m)

/-- The word that tells whether the quotient is taken: that of `|q|`, or `0` if `n` is too
small. -/
noncomputable def aoQW (m : Mode) (n d : Binary64) : BitVec 64 :=
  if (bits64 n).toNat < aoWlo then 0#64 else bits64 (aoQ m n d).1 &&& 0x7fffffffffffffff#64

/-- `(h, l)` close to `arctan (n/d)`, or zeros where the quotient is not taken. -/
noncomputable def aoT (m : Mode) (n d : Binary64) : Binary64 × Binary64 :=
  if (aoQW m n d).toNat < aoWlo then (d64 wZero64, d64 wZero64)
  else if (aoQW m n d).toNat < aoWker then aoQ m n d else amK m (aoQ m n d).1 (aoQ m n d).2

/-- Whether `|x| < |y|`. -/
noncomputable def aoSw (y x : Binary64) : Bool := decide ((absW x).toNat < (absW y).toNat)

/-- Whether the sign bit of `x` is set. -/
noncomputable def aoNeg (x : Binary64) : Bool :=
  decide ((0x7fffffffffffffff#64).toNat < (bits64 x).toNat)

/-- The word of the smaller of `|y|`, `|x|`. -/
noncomputable def aoWn (y x : Binary64) : BitVec 64 := if aoSw y x = true then absW x else absW y

/-- The word of the larger. -/
noncomputable def aoWd (y x : Binary64) : BitVec 64 := if aoSw y x = true then absW y else absW x

/-- The word `w`, scaled up by `2^600` if the larger word `wd` is below `1`. -/
noncomputable def aoScale (m : Mode) (wd w : BitVec 64) : Binary64 :=
  if wd.toNat < (0x3ff0000000000000#64).toNat then
    ExecFloat.Binary.mul (d64 w.toNat) (d64 aoWsc) m
  else d64 w.toNat

/-- The scaled smaller operand. -/
noncomputable def aoN (m : Mode) (y x : Binary64) : Binary64 := aoScale m (aoWd y x) (aoWn y x)

/-- The scaled larger operand. -/
noncomputable def aoD (m : Mode) (y x : Binary64) : Binary64 := aoScale m (aoWd y x) (aoWd y x)

/-- `T` with the sign it has in `C ± T`. -/
noncomputable def aoSg (sw neg : Bool) (h : Binary64) : Binary64 :=
  if sw = true then (if neg = true then h else -h) else (if neg = true then -h else h)

/-- The high word of `C`. -/
noncomputable def aoCh (sw neg : Bool) : Binary64 :=
  if sw = true then d64 wPI2h else if neg = true then d64 wPIh else d64 wZero64

/-- The low word of `C`. -/
noncomputable def aoCl (sw neg : Bool) : Binary64 :=
  if sw = true then d64 wPI2l else if neg = true then d64 wPIl else d64 wZero64

/-- `(s, l)` close to `C ± T`, `T = h + l`. -/
noncomputable def aoComb (m : Mode) (sw neg : Bool) (h l : Binary64) : Binary64 × Binary64 :=
  arComb m (aoCh sw neg) (aoCl sw neg) (aoSg sw neg h) (aoSg sw neg l)

/-- `(s, l)` close to `|atan2(y, x)|`. -/
noncomputable def aoK2 (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  let t := aoT m (aoN m y x) (aoD m y x)
  aoComb m (aoSw y x) (aoNeg x) t.1 t.2

/-- `1` where the result is not known: `x > |y|`, both signs of `y`, and no quotient. -/
noncomputable def aoBad (m : Mode) (y x : Binary64) : BitVec 64 :=
  if (aoQW m (aoN m y x) (aoD m y x)).toNat < aoWlo then
    (if aoSw y x = true then 0#64 else if aoNeg x = true then 0#64 else 1#64)
  else 0#64

/-- `(h, l)` close to `atan2(y, x)`. -/
noncomputable def aoHL (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  (a64Sgn (aoK2 m y x).1 y, a64Sgn (aoK2 m y x).2 y)

/-- Whether `x` is finite and nonzero. -/
noncomputable def aoOk (x : Binary64) : Bool :=
  decide ((absW x - 1#64).toNat < (0x7fefffffffffffff#64).toNat)

/-- The function with the ending `e` of the double-double. -/
noncomputable def aoG (e : Mode → Binary64 → Binary64 → Binary64) (m : Mode) (y x : Binary64) :
    Binary64 :=
  if aoOk x = true then
    if aoOk y = true then
      if (aoBad m y x).toNat < (1#64).toNat then e m (aoHL m y x).1 (aoHL m y x).2
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The width of the rounding test, `2^-62`. -/
def wAoE : Nat := 0x3c10000000000000

/-- The faithful function, or NaN. -/
noncomputable def aoF : Mode → Binary64 → Binary64 → Binary64 := aoG fixDD

/-- The rounded function, or NaN. -/
noncomputable def aoCR : Mode → Binary64 → Binary64 → Binary64 :=
  aoG fun m => zivDD m (ExecFloat.Binary.ofNatBits wAoE)

/-! ## The programs -/

/-- `aoT`, on `[qm, ql, q, …]`. -/
def aoTIR {Γ : List Ty} : Exp (.u64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x0850000000000000#64))
    (.tcons (.f64 wZero64) (.tcons (.f64 wZero64) .tnil))
    (.ite (.ult (v# 0) (.word 0x20b0000000000000#64))
      (.tcons (v# 2) (.tcons (v# 1) .tnil))
      (amCall (v# 2) (v# 1) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

theorem aoTIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (qm : BitVec 64)
    (ql q : Binary64) (ρ : Env Γ) :
    aoTIR.evalM m pool (.cons qm (.cons ql (.cons q ρ))) =
      (let t := if qm.toNat < aoWlo then (d64 wZero64, d64 wZero64)
        else if qm.toNat < aoWker then (q, ql) else amK m q ql
       (t.1, t.2, ())) := by
  have e0 : (0x0850000000000000#64).toNat = aoWlo := rfl
  have e1 : (0x20b0000000000000#64).toNat = aoWker := rfl
  simp only [aoTIR, Exp.evalM, Env.get, amCall_evalM, e0, e1, decide_eq_true_eq]
  split_ifs <;> rfl

/-- `(qm, th, tl)`, on `[d, n]`. -/
def aoRedIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.u64, .f64, .f64]) :=
  .note (.rem "n/d = q + ql, and th + tl ~ arctan(n/d).") <|
    .let_ "q" (.div64 (v# 1) (v# 0))
  (.let_ "ql" (.div64 (.fma64 (.neg64 (v# 0)) (v# 1) (v# 2)) (v# 1))
  (.let_ "qm" (.ite (.ult (.bits64 (v# 3)) (.word 0x0850000000000000#64)) (.word 0#64)
      (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  (.unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) aoTIR
    -- [tl, th, qm, …]
    (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))

theorem aoRedIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (n d : Binary64)
    (ρ : Env Γ) :
    aoRedIR.evalM m pool (.cons d (.cons n ρ)) =
      (aoQW m n d, (aoT m n d).1, (aoT m n d).2, ()) := by
  have e0 : (0x0850000000000000#64).toNat = aoWlo := rfl
  have h : (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits n)).toNat < aoWlo then 0#64
      else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.div n d m)) &&&
        0x7fffffffffffffff#64) =
        aoQW m n d := rfl
  simp only [aoRedIR, Exp.evalM, Env.get, aoTIR_evalM, e0, decide_eq_true_eq]
  rw [h]
  rfl

/-- `(s, l)`, on `[tl, th, neg, sw]`. -/
def aoCombIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .bool :: .bool :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "|atan2(y, x)| = C +- T, T = arctan(n/d), C one of 0, pi/2, pi.") <|
    .let_ "h" (.ite (v# 3) (.ite (v# 2) (v# 1) (.neg64 (v# 1)))
      (.ite (v# 2) (.neg64 (v# 1)) (v# 1)))
  (.let_ "l" (.ite (v# 4) (.ite (v# 3) (v# 1) (.neg64 (v# 1)))
      (.ite (v# 3) (.neg64 (v# 1)) (v# 1)))
  (.let_ "Ch" (.ite (v# 5) (.f64 wPI2h) (.ite (v# 4) (.f64 wPIh) (.f64 wZero64)))
  (.let_ "Cl" (.ite (v# 6) (.f64 wPI2l) (.ite (v# 5) (.f64 wPIl) (.f64 wZero64)))
  -- [Cl, Ch, l, h, tl, th, neg, sw]
  (.let_ "s" (.add64 (v# 1) (v# 3))
  (.let_ "e" (.add64 (.sub64 (v# 2) (v# 0)) (v# 4))
  (.let_ "lo" (.add64 (v# 0) (.add64 (v# 2) (v# 4)))
    (.tcons (v# 2) (.tcons (v# 0) .tnil))))))))

theorem aoCombIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (tl th : Binary64)
    (neg sw : Bool) (ρ : Env Γ) :
    aoCombIR.evalM m pool (.cons tl (.cons th (.cons neg (.cons sw ρ)))) =
      ((aoComb m sw neg th tl).1, (aoComb m sw neg th tl).2, ()) := by
  cases sw <;> cases neg <;> rfl

/-- `r` with the sign bit of the word `u` flipped in. -/
def aoSgnIR {Γ : List Ty} (r : Exp Γ .f64) (u : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 r) (.and u (.word 0x8000000000000000#64)))

/-- `(bad, s, l)`, on `[x, y]`. -/
def aoHLIR : Exp [.f64, .f64] (.tup [.u64, .f64, .f64]) :=
  .note (.rem "In any rounding mode: s + l ~ atan2(y, x), for finite nonzero y, x; bad = 1 where\n\
      x > 0 and |y/x| is below 2^-890.") <|
    .let_ "wx" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
  (.let_ "sw" (.ult (v# 1) (v# 0))
  (.let_ "neg" (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 3)))
  (.let_ "wn" (.ite (v# 1) (v# 3) (v# 2))
  (.let_ "wd" (.ite (v# 2) (v# 3) (v# 4))
    (.note (.rem "\nn <= d, scaled up if d < 1.") <|
     .let_ "n" (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
        (.mul64 (.ofBits64 (v# 1)) (.f64 0x6570000000000000)) (.ofBits64 (v# 1)))
    (.let_ "d" (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64))
        (.mul64 (.ofBits64 (v# 1)) (.f64 0x6570000000000000)) (.ofBits64 (v# 1)))
    (.unpack (ts := [.u64, .f64, .f64]) (names := ["qm", "th", "tl"]) aoRedIR
      -- [tl, th, qm, d, n, wd, wn, neg, sw, wy, wx, x, y]
      (.let_ "sw1" (v# 8)
      (.let_ "neg1" (v# 8)
      (.let_ "th1" (v# 3)
      (.let_ "tl1" (v# 3)
    (.unpack (ts := [.f64, .f64]) (names := ["s", "lo"]) aoCombIR
      -- [lo, s, tl1, th1, neg1, sw1, tl, th, qm, d, n, wd, wn, neg, sw, wy, wx, x, y]
      (.note (.rem "The sign of y; bad where T is needed and not taken.") <|
        .tcons (.ite (.ult (v# 8) (.word 0x0850000000000000#64))
            (.ite (v# 14) (.word 0#64) (.ite (v# 13) (.word 0#64) (.word 1#64))) (.word 0#64))
          (.tcons (aoSgnIR (v# 1) (.bits64 (v# 18)))
            (.tcons (aoSgnIR (v# 0) (.bits64 (v# 18))) .tnil))))))))))))))))

theorem aoHLIR_evalM (m : Mode) (pool : Nat → Binary32) (y x : Binary64) :
    aoHLIR.evalM m pool (.cons x (.cons y .nil)) =
      (aoBad m y x, (aoHL m y x).1, (aoHL m y x).2, ()) := by
  simp only [aoHLIR, Exp.evalM, Env.get, aoRedIR_evalM, aoCombIR_evalM, aoSgnIR,
    Env.pushT, List.reverseAux,
    aoHL, aoK2, aoBad, aoN, aoD, aoScale, aoWn, aoWd, aoSw, aoNeg, a64Sgn, wSgn64, bits64, absW,
    decide_eq_true_eq]
  rfl

/-- `(bad, s, l)` by a call of `atan2_hl_any`, then `body` on `[l, s, bad, …]`. -/
def aoCall {Γ : List Ty} {t : Ty} (y x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: .u64 :: Γ) t) :
    Exp Γ t :=
  .unpack (ts := [.u64, .f64, .f64]) (names := ["bad", "s", "l"])
    (.call (ps := [.f64, .f64]) (params := ["y", "x"]) "atan2_hl_any" .hot aoHLIR
      (.tcons y (.tcons x .tnil))) body

/-- `aoCall` for any program `K` in place of `aoHLIR`, so that it need not be unfolded. -/
private theorem aoCall_aux {Γ : List Ty} {t : Ty} (K : Exp [.f64, .f64] (.tup [.u64, .f64, .f64]))
    (y x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: .u64 :: Γ) t) (m : Mode)
    (pool : Nat → Binary32) (ρ : Env Γ) (b : BitVec 64) (s l : Binary64)
    (h : K.evalM m pool (.cons (x.evalM m pool ρ) (.cons (y.evalM m pool ρ) .nil)) =
      (b, s, l, ())) :
    (Exp.unpack (ts := [.u64, .f64, .f64]) (names := ["bad", "s", "l"])
      (.call (ps := [.f64, .f64]) (params := ["y", "x"]) "atan2_hl_any" .hot K
        (.tcons y (.tcons x .tnil))) body).evalM m pool ρ =
      body.evalM m pool (.cons l (.cons s (.cons b ρ))) :=
  congrArg (fun p : BitVec 64 × Binary64 × Binary64 × Unit =>
      body.evalM m pool (.cons p.2.2.1 (.cons p.2.1 (.cons p.1 ρ)))) h

theorem aoCall_evalM {Γ : List Ty} {t : Ty} (y x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .u64 :: Γ) t) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (aoCall y x body).evalM m pool ρ =
      body.evalM m pool (.cons (aoHL m (y.evalM m pool ρ) (x.evalM m pool ρ)).2
        (.cons (aoHL m (y.evalM m pool ρ) (x.evalM m pool ρ)).1
          (.cons (aoBad m (y.evalM m pool ρ) (x.evalM m pool ρ)) ρ))) :=
  aoCall_aux aoHLIR y x body m pool ρ _ _ _ (aoHLIR_evalM m pool _ _)

/-- The program with the ending `e`, on `[x, y]`. -/
def aoIR (e : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "In the caller's rounding mode; NaN, undecided, for a zero, an infinity or a NaN.") <|
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.word 0x7fefffffffffffff#64)) true)
    (.ite (.expect (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
        (.word 0x7fefffffffffffff#64)) true)
      (aoCall (v# 1) (v# 0)
        (.let_ "r" e
          (.ite (.expect (.ult (v# 3) (.word 1#64)) true) (v# 0)
            (.ofBits64 (.word 0x7ff8000000000000#64)))))
      (.ofBits64 (.word 0x7ff8000000000000#64)))
    (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The faithful program. -/
def aoFn : Fn2D := ⟨"mathri_atan2_p0_any", aoIR fixDDIR⟩

theorem aoFn_runM (m : Mode) (y x : Binary64) : aoFn.runM m y x = aoF m y x := by
  unfold aoFn Fn2D.runM aoF aoG aoIR aoOk absW
  simp only [Exp.evalM, Env.get, aoCall_evalM, fixDDIR_evalM, decide_eq_true_eq]

/-- The rounded program. -/
def aoCRFn : Fn2D := ⟨"mathri_atan2_cr_any", aoIR (zivDDIR wAoE)⟩

theorem aoCRFn_runM (m : Mode) (y x : Binary64) : aoCRFn.runM m y x = aoCR m y x := by
  unfold aoCRFn Fn2D.runM aoCR aoG aoIR aoOk absW
  simp only [Exp.evalM, Env.get, aoCall_evalM, zivDDIR_evalM, decide_eq_true_eq]

end Mathri.Atan2.F64.AnyMode
