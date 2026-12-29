/-
The binary64 `j0`, `j1` (`jFn`) and `y0`, `y1` (`yFn`) as MathriIR programs, in round-to-nearest, with FMA (`b`) or without
(docs/besselj.md), `a = |x|`:

    Y, x < 1/2    two polynomials in x² and log x (`y0N`, `y1N`)
    a < 44        a row of the table (`rowV`): the function near a multiple of π/8, or below 4 for Y near 1/16 steps of a binade
    a ≥ 44        √(2/(πx)) times the modulus and the sine of the phase (`farR`), out of line
    J₁ below 2^-60: x/2
    out of line   ±∞, NaN; for Y also ±0, x < 0 and x < 2^-1000 (Y₁: 2^-449)
-/
module

public import Mathri.Special.BesselJ.F64.FarFn
public import Mathri.Special.BesselJ.F64.RowIR
public import Mathri.Special.BesselJ.F64.NearIR

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm bw ofW wInf wSgn)
open Mathri.Log2 (L64Words)

/-- The words of `44`, `2^-60`, `1/2`, `4`. -/
def w44 : BitVec 64 := 0x4046000000000000#64
def w60 : BitVec 64 := 0x3c30000000000000#64
def wHf : BitVec 64 := 0x3fe0000000000000#64
def w4 : BitVec 64 := 0x4010000000000000#64

/-- Where the main paths of `Y` start, `2^-1000` or `2^-449`. -/
def wLo (n : ℕ) : BitVec 64 := if n = 0 then 0x0170000000000000#64 else 0x23e0000000000000#64

/-- `8/π` and `2^52`. -/
def wEOP : ℕ := 0x40045f306dc9c883
def wK52 : ℕ := 0x4330000000000000

/-- What a function has of its own: the names, the table, the phase and the modulus, the polynomials next to the zeros, and
the multiple of `π/128` in the phase. -/
structure Dt where
  nm : String
  nT : String
  T : List (BitVec 64)
  fnm : String
  D : FarN
  cs : List (ℕ × ℕ)
  off : ℕ

/-! ## The models -/

/-- The row of `J`: the multiple of `π/8` nearest to `a`. -/
def ixJ (b : Bool) (a : Binary64) : BitVec 32 := BitVec.setWidth 32 (bw (ma b a (d64 wEOP) (d64 wK52)))

/-- The row of `Y`: eight a binade below 4. -/
def ixY (b : Bool) (u : BitVec 64) (a : Binary64) : BitVec 32 :=
  if u.toNat < w4.toNat then BitVec.setWidth 32 (u >>> 49) - 0x1ff0#32 else ixJ b a + 14#32

/-- The value of a row, summed. -/
def rowS (b : Bool) (T : List (BitVec 64)) (r : BitVec 32) (a : Binary64) : Binary64 :=
  (rowV b T (r.toNat % 128) a).1 + (rowV b T (r.toNat % 128) a).2

/-- `J_n(a)`. -/
def jA (b : Bool) (D : Dt) (u : BitVec 64) (a : Binary64) : Binary64 :=
  if u.toNat < w44.toNat then rowS b D.T (ixJ b a) a else farR b D.D.toC D.cs D.off a

/-- `J_n` at `±∞` and NaN. -/
def coldJ (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  if wInf.toNat < u.toNat then ofW 0x7ff8000000000000#64 else ofW (if n = 0 then 0#64 else bw x &&& wSgn)

/-- `j0`, `j1`. -/
def jM (b : Bool) (n : ℕ) (D : Dt) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  if u.toNat < wInf.toNat then
    if n = 0 then jA b D u (ofW u)
    else if u.toNat < w60.toNat then x * d64 0x3fe0000000000000 else ofW (bw (jA b D u (ofW u)) ^^^ (bw x &&& wSgn))
  else coldJ n x

/-- `Y_n(x)`, `x` finite and not tiny. -/
def yA (b : Bool) (W : L64Words) (n : ℕ) (D : Dt) (u : BitVec 64) (x : Binary64) : Binary64 :=
  if u.toNat < wHf.toNat then (if n = 0 then y0N b W x else y1N b W x)
  else if u.toNat < w44.toNat then rowS b D.T (ixY b u x) x else farR b D.D.toC D.cs D.off x

/-- `Y_n` elsewhere. -/
def coldY (b : Bool) (W : L64Words) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x
  if u &&& 0x7fffffffffffffff#64 = 0#64 then ofW 0xfff0000000000000#64
  else if wInf.toNat < u.toNat then ofW 0x7ff8000000000000#64
  else if u = wInf then d64 0
  else if n = 0 then y0T b W x else y1T b x

/-- `y0`, `y1`. -/
def yM (b : Bool) (W : L64Words) (n : ℕ) (D : Dt) (x : Binary64) : Binary64 :=
  let u := bw x
  if (u - wLo n).toNat < (wInf - wLo n).toNat then yA b W n D u x else coldY b W n x

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `ixJ`. -/
def ixJIR (b : Bool) (a : Exp Γ .f64) : Exp Γ .u32 := .trunc (.bits64 (maIR b a (.f64 wEOP) (.f64 wK52)))

/-- `ixY`, on `[x, u, …]`. -/
def ixYIR (b : Bool) : Exp (.f64 :: .u64 :: Γ) .u32 :=
  .let_ "lo" (.isub (.trunc (.shr (v# 1) 49)) (.word 0x1ff0#32)) <|
  .let_ "hi" (.iadd (ixJIR b (v# 1)) (.word 14#32)) <|
  .ite (.ult (v# 3) (.word w4)) (v# 1) (v# 0)

/-- `rowS`. -/
def rowSIR (b : Bool) (D : Dt) (a : Exp Γ .f64) (r : Exp Γ .u32) : Exp Γ .f64 :=
  unpP ["s", "l"] (rowCall D.nm b D.nT D.T a r) (.add64 (v# 1) (v# 0))

/-- `jA`, on `[a, u, …]`. -/
def jAIR (b : Bool) (D : Dt) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word w44))
    (.note (.rem "|x| < 44: the row of the multiple of pi/8 nearest to |x|.") <| .let_ "r" (ixJIR b (v# 0)) (rowSIR b D (v# 1) (v# 0)))
    (farCall D.fnm b D.D D.cs (v# 0) D.off)

/-- The sign of `J₁`, and `x/2` for tiny `x`; on `[v, a, u, x, …]`. -/
def jSIR : Exp (.f64 :: .f64 :: .u64 :: .f64 :: Γ) .f64 :=
  .note (.rem "The sign of x; x/2 for |x| < 2^-60.") <|
  .let_ "s" (.ofBits64 (.xor (.bits64 (v# 0)) (.and (.bits64 (v# 3)) (.word wSgn)))) <|
  .let_ "t" (.mul64 (v# 4) (.f64 0x3fe0000000000000)) <|
  .ite (.ult (v# 4) (.word w60)) (v# 0) (v# 1)

/-- `yA`, on `[x, u, …]`. -/
def yAIR (b : Bool) (W : L64Words) (n : ℕ) (D : Dt) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word wHf)) (if n = 0 then y0NIR b W else y1NIR b W) <|
  .ite (.ult (v# 1) (.word w44))
    (.note (.rem "x < 44: a row, below 4 one of eight a binade, then that of the multiple of pi/8 nearest to x.") <|
     .let_ "r" (ixYIR b) (rowSIR b D (v# 1) (v# 0)))
    (farCall D.fnm b D.D D.cs (v# 0) D.off)

end

/-- `coldJ`. -/
def coldJFn (n : ℕ) (name : String) : Fn1D := ⟨name,
  .note (.rem "+-inf and NaN") <|
  .let_ "u" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.word wInf) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64))
    (.ofBits64 (if n = 0 then .word 0#64 else .and (.bits64 (v# 1)) (.word wSgn)))⟩

/-- `j0`, `j1`. -/
def jFn (b : Bool) (n : ℕ) (D : Dt) (name : String) : Fn1D := ⟨name,
  .let_ "u" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (v# 0) (.word wInf)) true)
    (.let_ "a" (.ofBits64 (v# 0)) (if n = 0 then jAIR b D else .let_ "v" (jAIR b D) jSIR))
    ((coldJFn n (D.nm ++ "_cold")).cold (D.nm ++ "_cold") (v# 1))⟩

/-- `coldY`. -/
def coldYFn (b : Bool) (W : L64Words) (n : ℕ) (name : String) : Fn1D := ⟨name,
  .let_ "u" (.bits64 (v# 0)) <|
  .note (.rem "+-0") <|
  .ite (.eq (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0#64)) (.flag .divByZero (.f64 0) (.ofBits64 (.word 0xfff0000000000000#64))) <|
  .note (.rem "x < 0, where Y is not real, and NaN") <|
  .ite (.ult (.word wInf) (v# 0)) (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))) <|
  .ite (.eq (v# 0) (.word wInf)) (.f64 0) <|
  .let_ "x1" (v# 1) (if n = 0 then y0TIR b W else y1TIR b)⟩

/-- `y0`, `y1`. -/
def yFn (b : Bool) (W : L64Words) (n : ℕ) (D : Dt) (name : String) : Fn1D := ⟨name,
  .let_ "u" (.bits64 (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word (wLo n))) (.word (wInf - wLo n))) true)
    (.let_ "x1" (v# 1) (yAIR b W n D))
    ((coldYFn b W n (nm b (D.nm ++ "_cold"))).cold (nm b (D.nm ++ "_cold")) (v# 1))⟩

/-! ## They are the models -/

section
variable {Γ : List Ty}

theorem ult_ev {t : Ty} (a c : Exp Γ .u64) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.ult a c) p q).evalP rw32 ρ = if (a.evalP rw32 ρ : BitVec 64).toNat < (c.evalP rw32 ρ : BitVec 64).toNat then p.evalP rw32 ρ else q.evalP rw32 ρ := by
  simp only [Exp.evalP, decide_eq_true_eq]

theorem ultx_ev {t : Ty} (a c : Exp Γ .u64) (v : Bool) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.expect (.ult a c) v) p q).evalP rw32 ρ =
      if (a.evalP rw32 ρ : BitVec 64).toNat < (c.evalP rw32 ρ : BitVec 64).toNat then p.evalP rw32 ρ else q.evalP rw32 ρ := by
  simp only [Exp.evalP, decide_eq_true_eq]

theorem eq64_ev {t : Ty} (a c : Exp Γ .u64) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.eq a c) p q).evalP rw32 ρ = if a.evalP rw32 ρ = c.evalP rw32 ρ then p.evalP rw32 ρ else q.evalP rw32 ρ := by
  simp only [Exp.evalP, decide_eq_true_eq]

theorem ixJIR_eval (b : Bool) (a : Exp Γ .f64) (ρ : Env Γ) : (ixJIR b a).evalP rw32 ρ = ixJ b (a.evalP rw32 ρ) := by
  unfold ixJIR ixJ
  rw [← show (maIR b a (.f64 wEOP) (.f64 wK52)).evalP rw32 ρ = ma b (a.evalP rw32 ρ) (d64 wEOP) (d64 wK52) from maIR_ev b _ _ _ ρ]
  rfl

theorem ixYIR_eval (b : Bool) (x : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    (ixYIR b).evalP rw32 (.cons x (.cons (t := .u64) u ρ)) = ixY b u x := by
  unfold ixYIR ixY
  rw [let_ev, let_ev, ult_ev]
  refine if_congr Iff.rfl rfl ?_
  exact congrArg (fun i : BitVec 32 => i + 14#32) (ixJIR_eval b _ _)

theorem rowSIR_eval (b : Bool) (D : Dt) (hT : D.T.length = 2048) (a : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) :
    (rowSIR b D a r).evalP rw32 ρ = rowS b D.T (r.evalP rw32 ρ) (a.evalP rw32 ρ) :=
  (unpP_ev _ _ _ _ (rowCall_eval D.nm b D.nT hT a r ρ)).trans rfl

theorem jAIR_eval (b : Bool) (D : Dt) (hT : D.T.length = 2048) (ho : D.off < 256) (a : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    (jAIR b D).evalP rw32 (.cons a (.cons (t := .u64) u ρ)) = jA b D u a := by
  unfold jAIR jA
  rw [ult_ev, note_ev, let_ev, rowSIR_eval b D hT, farCall_eval _ b _ _ _ ho]
  refine if_congr Iff.rfl ?_ rfl
  exact congrArg (fun r => rowS b D.T r a) (ixJIR_eval b _ _)

theorem yAIR_eval (b : Bool) (W : L64Words) (n : ℕ) (D : Dt) (hT : D.T.length = 2048) (ho : D.off < 256) (x : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    (yAIR b W n D).evalP rw32 (.cons x (.cons (t := .u64) u ρ)) = yA b W n D u x := by
  unfold yAIR yA
  rw [ult_ev, ult_ev, note_ev, let_ev, rowSIR_eval b D hT, farCall_eval _ b _ _ _ ho]
  refine if_congr Iff.rfl ?_ (if_congr Iff.rfl ?_ rfl)
  · split_ifs
    · exact y0NIR_eval b W rw32 x _
    · exact y1NIR_eval b W rw32 x _
  · exact congrArg (fun r => rowS b D.T r x) (ixYIR_eval b _ _ _)

theorem jSIR_eval (v a x : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    jSIR.evalP rw32 (.cons v (.cons a (.cons (t := .u64) u (.cons x ρ)))) =
      if u.toNat < w60.toNat then x * d64 0x3fe0000000000000 else ofW (bw v ^^^ (bw x &&& wSgn)) := by
  unfold jSIR
  rw [note_ev, let_ev, let_ev, ult_ev]
  exact if_congr Iff.rfl rfl rfl

end

private theorem run_mk (nm : String) (e : Exp [.f64] .f64) (x : Binary64) : (⟨nm, e⟩ : Fn1D).run x = e.evalP rw32 (.cons x .nil) := rfl

theorem coldJFn_run (n : ℕ) (name : String) (x : Binary64) : (coldJFn n name).run x = coldJ n x := by
  unfold coldJFn coldJ
  rw [run_mk, note_ev, let_ev, ult_ev]
  refine if_congr Iff.rfl rfl ?_
  split_ifs <;> rfl

theorem jFn_run (b : Bool) (n : ℕ) (D : Dt) (hT : D.T.length = 2048) (ho : D.off < 256) (name : String) (x : Binary64) :
    (jFn b n D name).run x = jM b n D x := by
  unfold jFn jM
  rw [run_mk, let_ev, ultx_ev]
  refine if_congr Iff.rfl ?_ (coldJFn_run n _ x)
  rw [let_ev]
  by_cases h : n = 0
  · rw [ite_eq_left h, ite_eq_left h]
    exact jAIR_eval b D hT ho _ _ _
  · rw [ite_eq_right h, ite_eq_right h, let_ev, jAIR_eval b D hT ho]
    exact jSIR_eval _ _ _ _ _

theorem coldYFn_run (b : Bool) (W : L64Words) (n : ℕ) (name : String) (x : Binary64) : (coldYFn b W n name).run x = coldY b W n x := by
  unfold coldYFn coldY
  rw [run_mk, let_ev, note_ev, eq64_ev, note_ev, ult_ev, eq64_ev, let_ev]
  refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_))
  split_ifs
  · exact y0TIR_eval b W rw32 x _
  · exact y1TIR_eval b rw32 x _

theorem yFn_run (b : Bool) (W : L64Words) (n : ℕ) (D : Dt) (hT : D.T.length = 2048) (ho : D.off < 256) (name : String) (x : Binary64) :
    (yFn b W n D name).run x = yM b W n D x := by
  unfold yFn yM
  rw [run_mk, let_ev, ultx_ev]
  refine if_congr Iff.rfl ?_ (coldYFn_run b W n _ x)
  rw [let_ev]
  exact yAIR_eval b W n D hT ho _ _ _

end Mathri.Special.BesselJ.F64
