/-
The program of the binary64 `logaddexp`, `M = max(x, y)`, `m = min(x, y)`, `d = m - M`:

    log(e^x + e^y) = M + g,    g = log(1 + e^d)

`fast`, for |M|, |m| < 2^64 and d > -690:

    (dh, dl) = m - M                          exactly (2Sum)
    (Eh, El) ~= e^d                           `exPair`
    g ~= log(X) + (T + El)/X                  X + T = 1 + Eh exactly, `lnPair`; for d > -24
    g ~= Eh + (El - Eh^2/2)                   for d <= -24
    R = s + (r + g.lo)                        s + r = M + g.hi exactly (2Sum)

where g is known to about 2^-60 of itself, so that R is within an ulp unless it cancels to below 2^-5 of g.
Then `cancel` computes `e^m + e^M - 1` in integers, and its logarithm (`Mathri.Special.Logaddexp.F64.Out`).

`slow`, for the other pairs: a NaN gives NaN; a |M| < 2^-900 with m > -745 is added to `e^m`, at the scale
2^400, with `cancel` again if they cancel; and M is the result everywhere else.
-/
module

public import Mathri.Special.Logaddexp.F64.Out
public import Mathri.Special.F64.ExpPair
public import Mathri.Special.F64.LnPair

@[expose] public section

namespace Mathri.Special.Logaddexp.F64

open Mathri.IR Mathri.IR.Lin Mathri.F64 Mathri.Pow Mathri.Exp2 Mathri.Log2 Mathri.Special.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- `t2s` on two expressions. -/
def t2sIR {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (.tcons a (.tcons b .tnil))
    (.let_ "" (.add64 (v# 1) (v# 0))
    (.let_ "" (.sub64 (v# 0) (v# 2))
      (.tcons (v# 1) (.tcons (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0)))
        .tnil))))

theorem t2sIR_eval {Γ : List Ty} (a b : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (t2sIR a b).evalP pool ρ =
      ((t2s (a.evalP pool ρ) (b.evalP pool ρ)).1, (t2s (a.evalP pool ρ) (b.evalP pool ρ)).2, ()) := by
  simp only [t2sIR, t2s, Exp.evalP, Env.get, Env.pushT, List.reverseAux]

/-! ## The accurate path -/

/-- `|m|·2^54` for `1/4 ≤ |m| < 1024`. -/
def iWord (m : Binary64) : BitVec 64 :=
  ((bits64 m &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<<
    ((((bits64 m >>> 52) &&& 0x7ff#64) - 1021#64).toNat % 64)

/-- The significand of a normal `M`. -/
def aWord (M : Binary64) : BitVec 64 := (bits64 M &&& 0xfffffffffffff#64) + 0x10000000000000#64

/-- Its exponent for the accurate path. -/
def eWord (M : Binary64) (o : BitVec 64) : BitVec 64 := ((bits64 M >>> 52) &&& 0x7ff#64) + o

/-- The accurate path on the words. -/
noncomputable def cancelW (b : Bool) (D : PAccData) (i a e : BitVec 64) : Binary64 :=
  (Exp.unpack (laAccIR D [.u64, .u64, .u64]) (outIR b)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons i (.cons a (.cons e .nil)))

/-- `log(e^m + e^M)` where it cancels; `M` scaled by `2^400` for `o = -336`. -/
noncomputable def cancel (b : Bool) (D : PAccData) (m M : Binary64) (o : BitVec 64) : Binary64 :=
  cancelW b D (iWord m) (aWord M) (eWord M o)

/-- `cancel` on expressions for `m`, `M`, `o`. -/
def cancelIR (b : Bool) (D : PAccData) {Γ : List Ty} (m M : Exp Γ .f64) (o : Exp Γ .u64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .u64]) ("logaddexp_cancel" ++ sfx b) .cold
    -- [o, M, m], then [wM, o, M, m], [wm, wM, o, M, m]
    (.let_ "wM" (.bits64 (v# 1)) (.let_ "wm" (.bits64 (v# 3))
    (.note (.rem "i = |m|*2^54, |M| = a*2^(e - 1139) or that times 2^400.")
    <| .let_ "e" (.iadd (.and (.shr (v# 1) 52) (.word 0x7ff#64)) (v# 2))
    (.let_ "a" (.iadd (.and (v# 2) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
    (.let_ "i" (.shlv (.iadd (.and (v# 2) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
        (.isub (.and (.shr (v# 2) 52) (.word 0x7ff#64)) (.word 1021#64)))
    (.call (ps := [.u64, .u64, .u64]) ("logaddexp_acc" ++ sfx b) .cold
      (.note (.rem "e^m + e^M - 1 = +-(hi*2^32 + lo)*2^(k + e - 1331) in fixed point, then its log1p.")
      <| .unpack (names := ["sg", "lo", "hi", "k"]) (laAccIR D [.u64, .u64, .u64]) (outIR b))
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))) ["e", "a", "i"]))))))
    (.tcons m (.tcons M (.tcons o .tnil))) ["m", "M", "o"]

/-! ## The fast path -/

/-- The words of `-690`, `-24`, `-745`, `2^64`, `2^-900`, `2^400`, `±2^-5`. -/
def wLo : Nat := 0xc085900000000000
def wM24 : Nat := 0xc038000000000000
def wM745 : Nat := 0xc087480000000000
def w64 : BitVec 64 := 0x43f0000000000000#64
def wM900 : BitVec 64 := 0x7b0000000000000#64
def w400 : Nat := 0x58f0000000000000
def wCut : Nat := 0x3fa0000000000000
def wCutN : Nat := 0xbfa0000000000000

/-- `(g.hi, g.lo)` from `dh` and `e^d`. -/
def gPair (b : Bool) (W : L64Words) (dh Eh El : Binary64) : Binary64 × Binary64 :=
  if decide (d64 wM24 < dh) then
    let X := d64 wOne64 + Eh
    let q := lnPair b W X
    (q.1, q.2 + ((Eh - (X - d64 wOne64)) + El) / X)
  else (Eh, El - Eh * d64 0x3fe0000000000000 * Eh)

/-- `s + (r + g.lo)`, `s + r = M + g.hi`. -/
def sumR (M gh gl : Binary64) : Binary64 := (t2s M gh).1 + ((t2s M gh).2 + gl)

/-- Whether `R` is below `2^-5·h` in magnitude. -/
def small (R h : Binary64) : Bool :=
  if decide (R < h * d64 wCut) then decide (h * d64 wCutN < R) else false

/-- `gPair` on `[El, Eh, dl, dh, …]`. -/
def gPairIR (b : Bool) (W : L64Words) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.lt64 (.f64 wM24) (v# 3))
    (.note (.rem "X + T = 1 + Eh exactly; log(1 + e^d) = log(X) + (T + El)/X.")
    <| .let_ "X" (.add64 (.f64 wOne64) (v# 1))
    (.unpack (names := ["lh", "ll"]) (lnPairIR b W)
      -- [ll, lh, X, El, Eh, …]
      (.let_ "T" (.sub64 (v# 4) (.sub64 (v# 2) (.f64 wOne64)))
      (.tcons (v# 2) (.tcons (.add64 (v# 1) (.div64 (.add64 (v# 0) (v# 4)) (v# 3))) .tnil)))))
    (.note (.rem "log(1 + E) = E - E^2/2 + ...")
    <| .tcons (v# 1) (.tcons (.sub64 (v# 0) (.mul64 (.mul64 (v# 1) (.f64 0x3fe0000000000000)) (v# 1))) .tnil))

/-- `small`. -/
def smallIR {Γ : List Ty} (R h : Exp Γ .f64) : Exp Γ .bool :=
  .ite (.lt64 R (.mul64 h (.f64 wCut))) (.lt64 (.mul64 h (.f64 wCutN)) R) (.bconst false)

/-- The fast path from `(dh, dl)`. -/
noncomputable def fast (b : Bool) (K : Ker64) (W : L64Words) (D : PAccData) (m M dh dl : Binary64) : Binary64 :=
  let E := exPair K (d64 wOne64) dh dl
  let g := gPair b W dh E.1 E.2
  let R := sumR M g.1 g.2
  if small R g.1 then cancel b D m M 64#64 else R

/-- `fast` on `[dl, dh, m, M, …]`. -/
def fastIR (b : Bool) (KI : Ker64IR) (W : L64Words) (D : PAccData) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Eh + El = e^d.")
  <| .unpack (names := ["Eh", "El"]) (exPairIR KI wOne64)
  -- [El, Eh, dl, dh, m, M, …], [gl, gh, El, Eh, dl, dh, m, M, …]
  (.note (.rem "gh + gl = log(1 + e^d).")
  <| .unpack (names := ["gh", "gl"]) (gPairIR b W)
  (.note (.rem "M + gh = s + r exactly.")
  <| .unpack (names := ["s", "r"]) (t2sIR (v# 7) (v# 1))
  -- [r, s, gl, gh, El, Eh, dl, dh, m, M, …]
  (.let_ "R" (.add64 (v# 1) (.add64 (v# 0) (v# 2)))
  (.note (.rem "M ~= -g: the error of g shows in what is left.")
  <| .ite (.expect (smallIR (v# 0) (v# 4)) false) (cancelIR b D (v# 9) (v# 10) (.word 64#64)) (v# 0)))))

/-! ## The slow path -/

/-- `M + e^m` for a tiny `M`. -/
noncomputable def tinyM (b : Bool) (K : Ker64) (D : PAccData) (m M : Binary64) : Binary64 :=
  let E := exPair K (d64 w400) m (d64 0)
  let M' := M * d64 w400
  let R := sumR M' E.1 E.2
  if small R E.1 then cancel b D m M' (-336#64) else R * d64 wM400

/-- The other pairs. -/
noncomputable def slow (b : Bool) (K : Ker64) (D : PAccData) (m M : Binary64) : Binary64 :=
  if (0x7ff0000000000000#64).toNat < (absW m).toNat then m + M
  else if (absW M).toNat < wM900.toNat then if decide (d64 wM745 < m) then tinyM b K D m M else M
  else if (0x7ff0000000000000#64).toNat < (absW M).toNat then m + M else M

/-- `tinyM` on `[aM, am, M, m]`. -/
def tinyIR (b : Bool) (KI : Ker64IR) (D : PAccData) : Exp [.u64, .u64, .f64, .f64] .f64 :=
  -- [z, m, aM, am, M, m]
  .let_ "" (v# 3) (.let_ "z" (.f64 0)
  (.note (.rem "M + e^m at the scale 2^400: Ms + (Eh + El).")
  <| .unpack (names := ["Eh", "El"]) (exPairIR KI w400)
  -- [Ms, El, Eh, z, m, aM, am, M, m]
  (.let_ "Ms" (.mul64 (v# 6) (.f64 w400))
  -- [r, s, Ms, El, Eh, z, m, …]
  (.unpack (names := ["s", "r"]) (t2sIR (v# 0) (v# 2))
  (.let_ "R" (.add64 (v# 1) (.add64 (v# 0) (v# 3)))
  (.ite (smallIR (v# 0) (v# 5)) (cancelIR b D (v# 7) (v# 3) (.word (-336#64)))
    (.mul64 (v# 0) (.f64 wM400))))))))

/-- The body of `slow` on `[M, m]`. -/
def slowBody (b : Bool) (KI : Ker64IR) (D : PAccData) : Exp [.f64, .f64] .f64 :=
  .let_ "am" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "aM" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (.word 0x7ff0000000000000#64) (v# 1)) (.add64 (v# 3) (v# 2))
    (.ite (.ult (v# 0) (.word wM900))
      (.ite (.lt64 (.f64 wM745) (v# 3)) (tinyIR b KI D) (v# 2))
      (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.add64 (v# 3) (v# 2)) (v# 2)))))

/-- `slow` on `[m, M, …]`. -/
def slowIR (b : Bool) (KI : Ker64IR) (D : PAccData) {Γ : List Ty} (m M : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) ("logaddexp_slow" ++ sfx b) .cold (slowBody b KI D) (.tcons m (.tcons M .tnil)) ["m", "M"]

/-! ## The program -/

/-- Whether `|m|`, `|M|` are below `2^64`. -/
def inRange (m M : Binary64) : Bool :=
  if (absW M).toNat < w64.toNat then decide ((absW m).toNat < w64.toNat) else false

/-- The value on `m ≤ M`. -/
noncomputable def main (b : Bool) (K : Ker64) (W : L64Words) (D : PAccData) (m M : Binary64) : Binary64 :=
  if inRange m M then
    let d := t2s m (-M)
    if decide (d64 wLo < d.1) then fast b K W D m M d.1 d.2 else slow b K D m M
  else slow b K D m M

/-- `main` on `[m, M, …]`. -/
def mainIR (b : Bool) (KI : Ker64IR) (W : L64Words) (D : PAccData) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) .f64 :=
  .ite (.expect (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word w64))
      (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word w64)) (.bconst false)) true)
    (.note (.rem "dh + dl = m - M = d exactly.")
    <| .unpack (names := ["dh", "dl"]) (t2sIR (v# 0) (.neg64 (v# 1)))
    (.ite (.expect (.lt64 (.f64 wLo) (v# 1)) true) (fastIR b KI W D) (slowIR b KI D (v# 2) (v# 3))))
    (slowIR b KI D (v# 0) (v# 1))

/-- The function. -/
noncomputable def la (b : Bool) (K : Ker64) (W : L64Words) (D : PAccData) (x y : Binary64) : Binary64 :=
  main b K W D (if decide (x < y) then x else y) (if decide (x < y) then y else x)

/-- `mathri_logaddexp_<acc>`: `b` with FMA. -/
def laFn (b : Bool) (KI : Ker64IR) (W : L64Words) (D : PAccData) (name : String) : Fn2D where
  name := name
  body :=
    .note (.rem "log(e^x + e^y) = M + log(1 + e^d), M = max(x, y), m = min(x, y), d = m - M.")
    <| .let_ "c" (.lt64 (v# 1) (v# 0))
    (.let_ "M" (.ite (v# 0) (v# 1) (v# 2)) (.let_ "m" (.ite (v# 1) (v# 3) (v# 2)) (mainIR b KI W D)))

/-! ## The program computes the model -/

theorem cancelIR_eval (b : Bool) (D : PAccData) {Γ : List Ty} (m M : Exp Γ .f64) (o : Exp Γ .u64) (ρ : Env Γ) :
    (cancelIR b D m M o).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      cancel b D (m.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (M.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (o.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold cancelIR cancel cancelW iWord aWord eWord bits64
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux]

theorem gPairIR_eval (b : Bool) (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (dh dl Eh El : Binary64)
    (ρ : Env Γ) : (gPairIR b W).evalP pool (.cons El (.cons Eh (.cons dl (.cons dh ρ)))) =
      ((gPair b W dh Eh El).1, (gPair b W dh Eh El).2, ()) := by
  unfold gPairIR gPair
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, lnPairIR_eval]
  split <;> rfl

theorem smallIR_eval {Γ : List Ty} (R h : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (smallIR R h).evalP pool ρ = small (R.evalP pool ρ) (h.evalP pool ρ) := by
  unfold smallIR small
  simp only [Exp.evalP]
  rfl

variable {KI : Ker64IR} {K : Ker64}

theorem fastIR_eval (b : Bool) (hK : Ker64IR.Eval KI K) (W : L64Words) (D : PAccData) {Γ : List Ty}
    (m M dh dl : Binary64) (ρ : Env Γ) :
    (fastIR b KI W D).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons dl (.cons dh (.cons m (.cons M ρ)))) =
      fast b K W D m M dh dl := by
  unfold fastIR fast sumR
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, exPairIR_eval hK, gPairIR_eval, t2sIR_eval,
    smallIR_eval, cancelIR_eval]

theorem slowIR_eval (b : Bool) (hK : Ker64IR.Eval KI K) (D : PAccData) {Γ : List Ty} (m M : Exp Γ .f64)
    (ρ : Env Γ) : (slowIR b KI D m M).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      slow b K D (m.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (M.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold slowIR slowBody tinyIR slow tinyM sumR absW bits64
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, exPairIR_eval hK, t2sIR_eval,
    smallIR_eval, cancelIR_eval, decide_eq_true_eq]

theorem laFn_run (b : Bool) (hK : Ker64IR.Eval KI K) (W : L64Words) (D : PAccData) (name : String)
    (x y : Binary64) : (laFn b KI W D name).run x y = la b K W D x y := by
  unfold Fn2D.run laFn mainIR la main inRange Exp.eval absW bits64
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, t2sIR_eval, fastIR_eval b hK, slowIR_eval b hK,
    decide_eq_true_eq]

end Mathri.Special.Logaddexp.F64
