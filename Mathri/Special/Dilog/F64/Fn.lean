/-
`dilog` in binary64 as a MathriIR program, in round-to-nearest, with FMA (`b`) or without; `y = 1 - x`, rounded:

    |x| < 1/16          x + x·r, r = x/4 + x²/9 + …; x itself below 2^-60
    1/8 ≤ |y| < 16      the row of y: Li₂(c + z), z = x - c exact
    |y| < 1/8           π²/6 + y·(L·(1 + y·A(y)) - (1 + y·B(y))), L = log|y|
    16 ≤ |y|            C - L²/2 - q·(1 + q·S(q)), L = log|x|, q = 1/x, C = π²/3 (x > 0) or -π²/6 (x < 0)
    otherwise           out of line: x = 1, ±∞, NaN
-/
module

public import Mathri.Special.Dilog.F64.Cells
public import Mathri.Special.Dilog.F64.Ops
public import Mathri.Special.F64.LnPair
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Special.Dilog.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Erf Mathri.Special.F64 FloatLib.Floats

/-- The words of `1/16` and a little, `2^-60`, `1/8`, `∞`, `1`. -/
def wSm : BitVec 64 := 0x3fb0000010000000#64
def wTi : BitVec 64 := 0x3c30000000000000#64
def wNr : BitVec 64 := 0x3fc0000000000000#64
def wIn : BitVec 64 := 0x7ff0000000000000#64
def wO : BitVec 64 := 0x3ff0000000000000#64

/-! ## The model -/

/-- `Li₂(x)` for `|x| < 1/16`. -/
def smF (b : Bool) (x : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma x ((SL.run smallOps [x]).getD 0 (SL.word 0)) x
  else x + x * (SL.run smallOpsN [x]).getD 0 (SL.word 0)

/-- `Li₂(1 - t)`, `log|t| = rh + d`. -/
def nearF (b : Bool) (t rh d : Binary64) : Binary64 :=
  (SL.run (if b then nearOps else nearOpsN) [t, rh, d]).getD 3 (SL.word 0) +
    (SL.run (if b then nearOps else nearOpsN) [t, rh, d]).getD 0 (SL.word 0)

/-- The two parts of `C`. -/
def cW (pos : Bool) : ℕ × ℕ := if pos then (wP3h, wP3l) else (wM6h, wM6l)

/-- The inputs of the far range. -/
def farIn (pos : Bool) (x rh d : Binary64) : List Binary64 :=
  [d64 wO.toNat / x, rh, rh * d64 0xbfe0000000000000, d, d64 (cW pos).1, d64 (cW pos).2]

/-- `Li₂(x)` for `|1 - x| ≥ 16`, `log|x| = rh + d`. -/
def farF (b : Bool) (pos : Bool) (x rh d : Binary64) : Binary64 :=
  (SL.run (if b then farOps else farOpsN) (farIn pos x rh d)).getD 4 (SL.word 0) +
    (SL.run (if b then farOps else farOpsN) (farIn pos x rh d)).getD 0 (SL.word 0)

/-- `x = 1`, `±∞`, NaN. -/
def slowF (x : Binary64) : Binary64 :=
  if absW x = wO then d64 wP6h
  else if absW x = wIn then ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The word whose logarithm is taken. -/
def logW (x y : Binary64) : BitVec 64 := if (absW y).toNat < wNr.toNat then absW y else absW x

/-- The model. -/
def dlF (b : Bool) (T : List (BitVec 64)) (W : L64Words) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wSm.toNat then (if (absW x).toNat < wTi.toNat then x else smF b x)
  else
    let y := d64 wO.toNat - x
    if (rowI y).toNat < (112#32).toNat then (rowF b T x y).1 + (rowF b T x y).2
    else if (logW x y - 1#64).toNat < (wIn - 1#64).toNat then
      let r := lnPair b W (f64w (logW x y).toNat)
      if (absW y).toNat < wNr.toNat then nearF b y r.1 r.2
      else farF b (decide ((bits64 x).toNat < (0x8000000000000000#64).toNat)) x r.1 r.2
    else slowF x

/-! ## The program -/

/-- The program for `x = 1`, `±∞`, NaN. -/
def slowFn : Fn1D := ⟨"dilog_slow",
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.eq (v# 0) (.word wO)) (.f64 wP6h) <|
  .ite (.eq (v# 0) (.word wIn)) (.ofBits64 (.word 0xfff0000000000000#64)) <|
  .ofBits64 (.word 0x7ff8000000000000#64)⟩

section
variable {Γ : List Ty}

/-- `smF`, on `[ax, ux, x, …]`. -/
def smIR (b : Bool) : Exp (.u64 :: .u64 :: .f64 :: Γ) .f64 :=
  .let_ "x1" (v# 2) <|
  .let_ "r" (if b then SL.compile (Γ := .u64 :: .u64 :: .f64 :: Γ) smallOps 1 (SL.varIR (SL.after smallOps 1) 0)
    else SL.compile (Γ := .u64 :: .u64 :: .f64 :: Γ) smallOpsN 1 (SL.varIR (SL.after smallOpsN 1) 0)) <|
  .let_ "s" (if b then .fma64 (v# 1) (v# 0) (v# 1) else .add64 (v# 1) (.mul64 (v# 1) (v# 0))) <|
  -- [s, r, x1, ax, ux, x]
  .ite (.ult (v# 3) (.word wTi)) (v# 5) (v# 0)

/-- The sum of the values `i` and `0` of a run. -/
def sumIR (ops : List SL.Op) (n i : ℕ) : Exp (SL.Ctx Γ n) .f64 :=
  SL.compile ops n (.add64 (SL.varIR (SL.after ops n) i) (SL.varIR (SL.after ops n) 0))

theorem sumIR_eval (ops : List SL.Op) (n i : ℕ) (ρ : Env (SL.Ctx Γ n)) :
    (sumIR ops n i).evalP rwPool ρ =
      (SL.run ops (SL.vals n ρ)).getD i (SL.word 0) + (SL.run ops (SL.vals n ρ)).getD 0 (SL.word 0) := by
  unfold sumIR
  rw [SL.compile_eval]
  exact congrArg₂ (fun p q : Binary64 => p + q) (SL.varIR_run rwPool ops n i ρ) (SL.varIR_run rwPool ops n 0 ρ)

/-- `nearF`, on `[d, rh, a, xw, ay, i, uy, y, …]`. -/
def nearIR (b : Bool) : Exp (.f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u32 :: .u64 :: .f64 :: Γ) .f64 :=
  .note (.rem "x near 1, t = 1 - x: pi^2/6 + t*(L*(1 + t*A(t)) - (1 + t*B(t))), L = log|t|.") <|
  .let_ "d1" (v# 0) <| .let_ "rh1" (v# 2) <| .let_ "t" (v# 9) <|
  if b then sumIR nearOps 3 3 else sumIR nearOpsN 3 3

/-- `farF`, on `[d, rh, a, xw, ay, i, uy, y, ax, ux, x]`. -/
def farIR (b : Bool) : Exp [.f64, .f64, .f64, .u64, .u64, .u32, .u64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "|1 - x| >= 16: C - L^2/2 - q*(1 + q*S(q)), L = log|x|, q = 1/x; C is pi^2/3 or, for x < 0, -pi^2/6.") <|
  .let_ "cl" (.ite (.ult (v# 9) (.word 0x8000000000000000#64)) (.f64 wP3l) (.f64 wM6l)) <|
  .let_ "ch" (.ite (.ult (v# 10) (.word 0x8000000000000000#64)) (.f64 wP3h) (.f64 wM6h)) <|
  .let_ "d1" (v# 2) <| .let_ "h" (.mul64 (v# 4) (.f64 0xbfe0000000000000)) <| .let_ "rh1" (v# 5) <|
  .let_ "q" (.div64 (.f64 wO.toNat) (v# 15)) <|
  if b then sumIR farOps 6 4 else sumIR farOpsN 6 4

theorem smIR_eval (b : Bool) (x : Binary64) (ρ : Env Γ) :
    (smIR b).evalP rwPool (.cons (absW x) (.cons (bits64 x) (.cons x ρ))) =
      if (absW x).toNat < wTi.toNat then x else smF b x := by
  unfold smIR smF
  rw [let_eval, let_eval, let_eval]
  refine ite_eval rfl rfl ?_
  cases b
  · have h := (SL.compile_eval rwPool smallOpsN 1 _ (Γ := .u64 :: .u64 :: .f64 :: Γ)
      (.cons x (.cons (absW x) (.cons (bits64 x) (.cons x ρ))))).trans (SL.varIR_run rwPool smallOpsN 1 0 _)
    exact congrArg (fun r => x + x * r) h
  · have h := (SL.compile_eval rwPool smallOps 1 _ (Γ := .u64 :: .u64 :: .f64 :: Γ)
      (.cons x (.cons (absW x) (.cons (bits64 x) (.cons x ρ))))).trans (SL.varIR_run rwPool smallOps 1 0 _)
    exact congrArg (fun r => ExecFloat.Binary.fma x r x) h

theorem nearIR_eval (b : Bool) (d rh a y : Binary64) (xw ay uy : BitVec 64) (i : BitVec 32) (ρ : Env Γ) :
    (nearIR b).evalP rwPool (.cons d (.cons rh (.cons a (.cons xw (.cons ay (.cons i (.cons uy (.cons y ρ)))))))) =
      nearF b y rh d := by
  unfold nearIR nearF
  rw [note_eval, let_eval, let_eval, let_eval]
  cases b
  · exact sumIR_eval nearOpsN 3 3 _
  · exact sumIR_eval nearOps 3 3 _

theorem farIR_eval (b : Bool) (d rh a y x : Binary64) (xw ay uy ax : BitVec 64) (i : BitVec 32) :
    (farIR b).evalP rwPool (.cons d (.cons rh (.cons a (.cons xw (.cons ay (.cons i (.cons uy (.cons y
      (.cons ax (.cons (bits64 x) (.cons x .nil))))))))))) =
      farF b (decide ((bits64 x).toNat < (0x8000000000000000#64).toNat)) x rh d := by
  unfold farIR farF farIn cW
  rw [note_eval, let_eval, let_eval, let_eval, let_eval, let_eval, let_eval]
  by_cases h : (bits64 x).toNat < (0x8000000000000000#64).toNat
  · rw [decide_eq_true h, ite_eval (P := (bits64 x).toNat < (0x8000000000000000#64).toNat) rfl rfl rfl,
      ite_eval (P := (bits64 x).toNat < (0x8000000000000000#64).toNat) rfl rfl rfl, ite_eq_left h, ite_eq_left h]
    cases b
    · exact sumIR_eval farOpsN 6 4 _
    · exact sumIR_eval farOps 6 4 _
  · rw [decide_eq_false h, ite_eval (P := (bits64 x).toNat < (0x8000000000000000#64).toNat) rfl rfl rfl,
      ite_eval (P := (bits64 x).toNat < (0x8000000000000000#64).toNat) rfl rfl rfl, ite_eq_right h, ite_eq_right h]
    cases b
    · exact sumIR_eval farOpsN 6 4 _
    · exact sumIR_eval farOps 6 4 _

end

/-- `rowF`, on `[i, uy, y, ax, ux, x]`. -/
def rowIR (b : Bool) (T : List (BitVec 64)) : Exp [.u32, .u64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "1/8 <= |1 - x| < 16: a table of centers c, 16 to a binade of |1 - x|; Li2(c + z), z = x - c exact.") <|
  .let_ "r" (.imul (.iadd (v# 0) (.imul (.trunc (.shr (v# 1) 63)) (.word 112#32))) (.word 13#32)) <|
  .let_ "z" (.sub64 (v# 6) (rwIR T (v# 0) 12)) <|
  .let_ "r1" (v# 1) <| .let_ "r2" (v# 2) <| .let_ "z1" (v# 2) <| .let_ "z2" (v# 3) <|
  .unpack (names := ["s", "l"]) (rowKerIR b T) <|
  .add64 (v# 1) (v# 0)

/-- `|1 - x|` below `1/8` or from `16` on, on `[i, uy, y, ax, ux, x]`. -/
def logIR (b : Bool) (W : L64Words) : Exp [.u32, .u64, .f64, .u64, .u64, .f64] .f64 :=
  .let_ "ay" (.and (v# 1) (.word 0x7fffffffffffffff#64)) <|
  .let_ "xw" (.ite (.ult (v# 0) (.word wNr)) (v# 0) (v# 4)) <|
  -- [xw, ay, i, uy, y, ax, ux, x]
  .ite (.expect (.ult (.isub (v# 0) (.word 1#64)) (.word (wIn - 1#64))) true)
    (.let_ "a" (.ofBits64 (v# 0)) <|
     .unpack (names := ["rh", "d"]) (lnPairIR b W) <|
     .ite (.ult (v# 4) (.word wNr)) (nearIR b) (farIR b)) <|
  .note (.rem "\nx = 1, infinities, NaN.") (slowFn.cold "dilog_slow" (v# 7))

/-- The program. -/
def dlFn (b : Bool) (T : List (BitVec 64)) (W : L64Words) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word wSm))
    (.note (.rem "|x| < 1/16: x + x*r.") (smIR b)) <|
  .let_ "y" (.sub64 (.f64 wO.toNat) (v# 2)) <|
  .let_ "uy" (.bits64 (v# 0)) <|
  .let_ "i" (.isub (.and (.trunc (.shr (v# 0) 48)) (.word 0x7fff#32)) (.word 0x3fc0#32)) <|
  .ite (.ult (v# 0) (.word 112#32)) (rowIR b T) (logIR b W)⟩

theorem slowFn_run (x : Binary64) : slowFn.run x = slowF x := by
  unfold slowFn Fn1D.run Exp.eval slowF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

theorem rowIR_eval (b : Bool) (T : List (BitVec 64)) (x y : Binary64) :
    (rowIR b T).evalP rwPool (.cons (rowI y) (.cons (bits64 y) (.cons y (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))))) =
      (rowF b T x y).1 + (rowF b T x y).2 := by
  unfold rowIR rowF dK
  rw [note_eval, let_eval, let_eval, let_eval, let_eval, let_eval, let_eval, unpack_eval]
  erw [rowKerIR_eval]
  rfl

private theorem xw_eval {Γ : List Ty} (x y : Binary64) (i : BitVec 32) (uy : BitVec 64) (ρ : Env Γ) :
    (Exp.ite (.ult (v# 0) (.word wNr)) (v# 0) (v# 4) : Exp (.u64 :: .u32 :: .u64 :: .f64 :: .u64 :: Γ) .u64).evalP rwPool
      (.cons (absW y) (.cons i (.cons uy (.cons y (.cons (absW x) ρ))))) = logW x y := by
  unfold logW
  exact ite_eval rfl rfl rfl

theorem logIR_eval (b : Bool) (W : L64Words) (x y : Binary64) :
    (logIR b W).evalP rwPool (.cons (rowI y) (.cons (bits64 y) (.cons y (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))))) =
      if (logW x y - 1#64).toNat < (wIn - 1#64).toNat then
        if (absW y).toNat < wNr.toNat then nearF b y (lnPair b W (f64w (logW x y).toNat)).1 (lnPair b W (f64w (logW x y).toNat)).2
        else farF b (decide ((bits64 x).toNat < (0x8000000000000000#64).toNat)) x (lnPair b W (f64w (logW x y).toNat)).1
          (lnPair b W (f64w (logW x y).toNat)).2
      else slowF x := by
  unfold logIR
  rw [let_eval, let_eval]
  erw [xw_eval]
  refine ite_eval rfl ?_ (slowFn_run x)
  rw [let_eval, unpack_eval]
  erw [lnPairIR_eval]
  exact ite_eval rfl (nearIR_eval b _ _ _ _ _ _ _ _ _) (farIR_eval b _ _ _ _ _ _ _ _ _ _)

theorem dlFn_run (b : Bool) (T : List (BitVec 64)) (W : L64Words) (name : String) (x : Binary64) :
    (dlFn b T W name).run x = dlF b T W x := by
  unfold dlFn dlF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, let_eval]
  refine ite_eval rfl ((note_eval ..).trans (smIR_eval b x _)) ?_
  rw [let_eval, let_eval, let_eval]
  exact ite_eval rfl (rowIR_eval b T x _) (logIR_eval b W x _)

end Mathri.Special.Dilog.F64
