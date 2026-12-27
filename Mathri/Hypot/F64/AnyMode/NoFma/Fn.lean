/-
The binary64 `hypot` without FMA of every rounding mode, as MathriIR programs and their Lean models: the
scaling and the far case of `Mathri.Hypot.F64.AnyMode.Fn` around a kernel of products of 26-bit halves.
With `ah` the high half of `A` (its word with the low 27 bits cleared, so that `ah²` is exact) and `al` its
low one:

    s + se = ah² + bh²,  t = al·(A + ah) + bl·(B + bh),     A² + B² = s + se + t
    h = √(s + t),  r = ((s - hh²) - hl·(h + hh)) + (se + t),   r ≈ A² + B² - h²,   l = r/2h

`anFnNf` ends with `Mathri.F64.fixDD`, faithful (the directed modes of `_p0` and `_p1`), `anCRFnNf` with
`Mathri.F64.zivDDN`, rounded in the mode or NaN (those of `_cr`); `quickFn` is `√(A² + B²)` scaled back, for
`_p45` and `_p49`.
-/
module

public import Mathri.F64.ModeEnds
public import Mathri.Hypot.F64.AnyMode.Fn
public import Mathri.F64.Hi26

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean models -/

/-- `(h, l)` from `s + se ≈ ah² + bh²` and the rest `t`. -/
noncomputable def anTail (m : Mode) (s se t : Binary64) : Binary64 × Binary64 :=
  let h := ExecFloat.Binary.sqrt (ExecFloat.Binary.add s t m) m
  let hh := hi26 h
  let hl := ExecFloat.Binary.sub h hh m
  let r := ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.sub s (ExecFloat.Binary.mul hh hh m) m)
      (ExecFloat.Binary.mul hl (ExecFloat.Binary.add h hh m) m) m)
    (ExecFloat.Binary.add se t m) m
  (h, ExecFloat.Binary.div r (ExecFloat.Binary.add h h m) m)

/-- `(h, l)` close to `sqrt(A^2 + B^2)`, for `A >= B` in the kernel's range. -/
noncomputable def anKerNf (m : Mode) (A B : Binary64) : Binary64 × Binary64 :=
  let ah := hi26 A
  let al := ExecFloat.Binary.sub A ah m
  let bh := hi26 B
  let bl := ExecFloat.Binary.sub B bh m
  let p := ExecFloat.Binary.mul ah ah m
  let q := ExecFloat.Binary.mul bh bh m
  let s := ExecFloat.Binary.add p q m
  anTail m s (ExecFloat.Binary.sub q (ExecFloat.Binary.sub s p m) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul al (ExecFloat.Binary.add A ah m) m)
      (ExecFloat.Binary.mul bl (ExecFloat.Binary.add B bh m) m) m)

/-- The faithful function, or NaN. -/
noncomputable def anFNf : Mode → Binary64 → Binary64 → Binary64 := anG anKerNf fixDD

/-- The rounded function, or NaN. -/
noncomputable def anCRNf : Mode → Binary64 → Binary64 → Binary64 :=
  anG anKerNf fun m => zivDDN m (ExecFloat.Binary.ofNatBits wAnE)

/-- `(√(A² + B²), 0)`, for the tiers that need no more. -/
noncomputable def quickKer (m : Mode) (A B : Binary64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.sqrt (ExecFloat.Binary.add (ExecFloat.Binary.mul A A m)
    (ExecFloat.Binary.mul B B m) m) m, ExecFloat.Binary.ofNatBits 0)

/-- `√(A² + B²)` scaled back, or NaN. -/
noncomputable def quickF : Mode → Binary64 → Binary64 → Binary64 := anG quickKer fun _ h _ => h

/-! ## The programs -/

/-- `(h, l)`, on `[B, A]`. -/
def anKerNfIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode: h + l ~ sqrt(A^2 + B^2) within 2^-70 of it.\n\
      ah, al and bh, bl are halves of A and B; s + se = ah^2 + bh^2, t = the rest of A^2 + B^2;\n\
      h = sqrt(A^2 + B^2) roughly, r = A^2 + B^2 - h^2 from the halves hh, hl of h.") <|
    .let_ "ah" (hi26IR (v# 1))
  (.let_ "al" (.sub64 (v# 2) (v# 0))
  (.let_ "bh" (hi26IR (v# 2))
  (.let_ "bl" (.sub64 (v# 3) (v# 0))
  (.let_ "p" (.mul64 (v# 3) (v# 3))
  (.let_ "q" (.mul64 (v# 2) (v# 2))
  (.let_ "s" (.add64 (v# 1) (v# 0))
  (.let_ "se" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  (.let_ "t" (.add64 (.mul64 (v# 6) (.add64 (v# 9) (v# 7))) (.mul64 (v# 4) (.add64 (v# 8) (v# 5))))
  (.let_ "h" (.sqrt64 (.add64 (v# 2) (v# 0)))
  (.let_ "hh" (hi26IR (v# 0))
  (.let_ "hl" (.sub64 (v# 1) (v# 0))
  (.let_ "r" (.add64 (.sub64 (.sub64 (v# 5) (.mul64 (v# 1) (v# 1)))
      (.mul64 (v# 0) (.add64 (v# 2) (v# 1)))) (.add64 (v# 4) (v# 3)))
  (.let_ "l" (.div64 (v# 0) (.add64 (v# 3) (v# 3)))
    (.tcons (v# 4) (.tcons (v# 0) .tnil)))))))))))))))

theorem anKerNfIR_evalM (m : Mode) (pool : Nat → Binary32) (A B : Binary64) :
    anKerNfIR.evalM m pool (.cons B (.cons A .nil)) = ((anKerNf m A B).1, (anKerNf m A B).2, ()) := by
  simp only [anKerNfIR, hi26IR, Exp.evalM, Env.get, anKerNf, anTail, hi26]

/-- `(h, l)` by a call of `hypot_any_nf_ker` on `A` and `B`, then `body` on `[l, h, …]`. -/
def anCallNf : KerCall := fun A B body =>
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64, .f64]) (params := ["A", "B"]) "hypot_any_nf_ker" .hot anKerNfIR
      (.tcons A (.tcons B .tnil))) body

theorem anCallNf_evalM {Γ : List Ty} {t : Ty} (A B : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (anCallNf A B body).evalM m pool ρ =
      body.evalM m pool (.cons (anKerNf m (A.evalM m pool ρ) (B.evalM m pool ρ)).2
        (.cons (anKerNf m (A.evalM m pool ρ) (B.evalM m pool ρ)).1 ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ)))
    (anKerNfIR_evalM m pool (A.evalM m pool ρ) (B.evalM m pool ρ))

/-- The faithful program. -/
def anFnNf : Fn2D := ⟨"mathri_hypot_p0_any", anIR anCallNf fixDDIR⟩

theorem anFnNf_runM (m : Mode) (x y : Binary64) : anFnNf.runM m x y = anFNf m x y := by
  unfold anFnNf Fn2D.runM anFNf anG anIR
  simp only [Exp.evalM, Env.get, anCallNf_evalM, fixDDIR_evalM, anHi, anLo, anW, anC, anK, anKi,
      decide_eq_true_eq]
  rfl

/-- The rounded program. -/
def anCRFnNf : Fn2D := ⟨"mathri_hypot_cr_any", anIR anCallNf (zivDDNIR wAnE)⟩

theorem anCRFnNf_runM (m : Mode) (x y : Binary64) : anCRFnNf.runM m x y = anCRNf m x y := by
  unfold anCRFnNf Fn2D.runM anCRNf anG anIR
  simp only [Exp.evalM, Env.get, anCallNf_evalM, zivDDNIR_evalM, anHi, anLo, anW, anC, anK, anKi,
      decide_eq_true_eq]
  rfl

/-- `quickKer`, on `[B, A]`. -/
def quickKerIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "sqrt(A^2 + B^2), in any rounding mode.") <|
    .tcons (.sqrt64 (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0)))) (.tcons (.f64 0) .tnil)

/-- `(h, l)` by a call of `hypot_any_nf_sqrt`, then `body` on `[l, h, …]`. -/
def quickCall : KerCall := fun A B body =>
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64, .f64]) (params := ["A", "B"]) "hypot_any_nf_sqrt" .hot quickKerIR
      (.tcons A (.tcons B .tnil))) body

theorem quickCall_evalM {Γ : List Ty} {t : Ty} (A B : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (quickCall A B body).evalM m pool ρ =
      body.evalM m pool (.cons (quickKer m (A.evalM m pool ρ) (B.evalM m pool ρ)).2
        (.cons (quickKer m (A.evalM m pool ρ) (B.evalM m pool ρ)).1 ρ)) := rfl

/-- The program of `_p45` and `_p49`. -/
def quickFn : Fn2D := ⟨"mathri_hypot_p45_any", anIR quickCall (v# 1)⟩

theorem quickFn_runM (m : Mode) (x y : Binary64) : quickFn.runM m x y = quickF m x y := by
  unfold quickFn Fn2D.runM quickF anG anIR
  simp only [Exp.evalM, Env.get, quickCall_evalM, anHi, anLo, anW, anC, anK, anKi,
      decide_eq_true_eq]
  rfl

end Mathri.Hypot.F64.AnyMode.NoFma
