/-
The double-double `h + l` of `sinh a` for `2^-26 ≤ a < 3/8` in the caller's rounding mode, without FMA,
as a MathriIR program and its Lean model (`Mathri.Sinh.shaPoly`), for the correctly rounding program of
the directed modes. With `ah` the upper 12 bits of `a`, `al = a - ah` and `s = a²`,

    sinh a = a + ah³·C6h + [ah³·C6l + al·(ah² + a(a + ah))/6 + a·s²·q(s)]

where `C6h` is `1/6` cut to 17 bits, so that `ah³·C6h` is exact, `C6l = 1/6 - C6h`, the middle term makes
up `a³ - ah³`, and `q` holds the Taylor terms from `a⁵` to `a^15`. `h = a + ah³·C6h` rounded, and `l` is its
error plus the rest.
-/
module

public import Mathri.Sinh.F64.AnyMode.SinhFn
public import Mathri.F64.Split

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.NoFma (hi hiIR)

/-- `1/6` cut to 17 bits. -/
def wNfC6h : Nat := 0x3fc5555000000000
/-- `1/6 - C6h`. -/
def wNfC6l : Nat := 0x3ea5555555555555
/-- `1/6`. -/
def wNfC6 : Nat := 0x3fc5555555555555
/-- `1/11!`. -/
def wNfC11 : Nat := 0x3e5ae64567f544e4
/-- `1/13!`. -/
def wNfC13 : Nat := 0x3de6124613a86d09
/-- `1/15!`. -/
def wNfC15 : Nat := 0x3d6ae7f3e733b81f

/-- `q(s) = 1/5! + s/7! + … + s^5/15!`. -/
noncomputable def shaPolyQ (m : Mode) (s : Binary64) : Binary64 :=
  let q := ExecFloat.Binary.add (ExecFloat.Binary.mul s (d64 wNfC15) m) (d64 wNfC13) m
  let q := ExecFloat.Binary.add (ExecFloat.Binary.mul s q m) (d64 wNfC11) m
  let q := ExecFloat.Binary.add (ExecFloat.Binary.mul s q m) (d64 wS9d) m
  let q := ExecFloat.Binary.add (ExecFloat.Binary.mul s q m) (d64 wS7d) m
  ExecFloat.Binary.add (ExecFloat.Binary.mul s q m) (d64 wS5d) m

/-- The part of `sinh a` beyond `a + ah³·C6h`. -/
noncomputable def shaPolyTail (m : Mode) (a : Binary64) : Binary64 :=
  let s := ExecFloat.Binary.mul a a m
  let ah := hi a 41
  let sh := ExecFloat.Binary.mul ah ah m
  let y := ExecFloat.Binary.mul sh ah m
  let al := ExecFloat.Binary.sub a ah m
  let w := ExecFloat.Binary.add sh
    (ExecFloat.Binary.mul a (ExecFloat.Binary.add a ah m) m) m
  let c := ExecFloat.Binary.add (ExecFloat.Binary.mul y (d64 wNfC6l) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul al w m) (d64 wNfC6) m) m
  ExecFloat.Binary.add c
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul (ExecFloat.Binary.mul a s m) s m) (shaPolyQ m s) m) m

/-- `ah³·C6h`. -/
noncomputable def shaPolyP (m : Mode) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.mul (ExecFloat.Binary.mul (hi a 41) (hi a 41) m) (hi a 41) m)
    (d64 wNfC6h) m

/-- **The double-double of `sinh a`**. -/
noncomputable def shaPoly (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let p := shaPolyP m a
  let h := ExecFloat.Binary.add a p m
  (h, ExecFloat.Binary.add (ExecFloat.Binary.sub p (ExecFloat.Binary.sub h a m) m)
    (shaPolyTail m a) m)

/-- `(h, l)` on `a` (variable 0). -/
def shaPolyBodyIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "sinh a as h + l: a + a^3/6 + ... up to a^15/15!. ah: the upper 12 bits of a, so that \
p = ah^3 C6h is exact, C6h being 1/6 cut to 17 bits.") <|
  .let_ "s" (.mul64 (v# 0) (v# 0))
  -- [ah, s, a]
  (.let_ "ah" (hiIR (v# 1) 41)
  -- [sh, ah, s, a]
  (.let_ "sh" (.mul64 (v# 0) (v# 0))
  -- [y, sh, ah, s, a]
  (.let_ "y" (.mul64 (v# 0) (v# 1))
  -- [al, y, sh, ah, s, a]
  (.let_ "al" (.sub64 (v# 4) (v# 2))
  -- [p, al, y, sh, ah, s, a]
  (.let_ "p" (.mul64 (v# 1) (.f64 wNfC6h))
  -- [q, p, al, y, sh, ah, s, a]
  (.note (.rem "q: the Taylor terms from a^5 on") <|
    .let_ "q" (.add64 (.mul64 (v# 5) (.add64 (.mul64 (v# 5) (.add64 (.mul64 (v# 5) (.add64
        (.mul64 (v# 5) (.add64 (.mul64 (v# 5) (.f64 wNfC15)) (.f64 wNfC13))) (.f64 wNfC11)))
        (.f64 wS9d))) (.f64 wS7d))) (.f64 wS5d))
  -- [tail, q, p, al, y, sh, ah, s, a]
  (.note (.rem "tail: y (1/6 - C6h), then a^3 - ah^3 = al (sh + a (a + ah)) over 6, then a^5 q") <|
    .let_ "tail" (.add64 (.add64 (.mul64 (v# 3) (.f64 wNfC6l))
        (.mul64 (.mul64 (v# 2) (.add64 (v# 4) (.mul64 (v# 7) (.add64 (v# 7) (v# 5))))) (.f64 wNfC6)))
      (.mul64 (.mul64 (.mul64 (v# 7) (v# 6)) (v# 6)) (v# 0)))
  -- [h, tail, q, p, al, y, sh, ah, s, a]
  (.note (.rem "h + l: Fast2Sum of a and p") <|
    .let_ "h" (.add64 (v# 8) (v# 2))
  (.let_ "l" (.add64 (.sub64 (v# 3) (.sub64 (v# 0) (v# 9))) (v# 1))
  (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))))

/-- The same, as a call. -/
def shaPolyIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) "sinh_any_nf_poly" .hot shaPolyBodyIR (.tcons (v# 0) .tnil)

theorem shaPolyIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    shaPolyIR.evalM m pool (.cons a ρ) = ((shaPoly m a).1, (shaPoly m a).2, ()) := by
  unfold shaPolyIR shaPolyBodyIR shaPoly shaPolyP shaPolyTail shaPolyQ hiIR
  simp only [Exp.evalM, Env.get]
  rfl

end Mathri.Sinh
