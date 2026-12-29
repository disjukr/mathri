/-
The programs of the binary64 `y0` and `y1` for `x ≤ 1/2`: `y0N`, `y1N` (`NearY0.lean`, `NearY1.lean`) and, for tiny `x`,
`y0T`, `y1T` (`NearCold.lean`), each on `[x, …]`.
-/
module

public import Mathri.Special.BesselJ.F64.NearY0
public import Mathri.Special.BesselJ.F64.NearY1
public import Mathri.Special.BesselJ.F64.NearCold
public import Mathri.Special.BesselJ.F64.NearCold1
public import Mathri.Special.BesselK.F64.Near

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 FloatLib.Floats
open Mathri.Log2 (L64Words)
open Mathri.Special.BesselK.F64 (rcpIR rcpIR_eval rsEIR_eval')

section
variable {Γ : List Ty}

/-- One of its polynomials, on `[z, …]`. -/
def pJIR (b : Bool) (n : ℕ) (cs : List (ℕ × ℚ)) : Exp (.f64 :: Γ) .f64 := kIR (Γ := Γ) (jOps b n) cs 1

theorem pJIR_eval (b : Bool) (n : ℕ) (cs : List (ℕ × ℚ)) (pool : ℕ → Binary32) (s : Binary64) (ρ : Env Γ) :
    (pJIR b n cs).evalP pool (.cons s ρ) = kRun (jOps b n) cs [s] :=
  kIR_eval (Γ := Γ) (jOps b n) cs 1 pool (.cons s ρ)

/-- `polJ`, on `[z, m, …]`. -/
def polJIR (b : Bool) (n : ℕ) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "pa" (pJIR b n (cJA n)) <|
  .let_ "pb" (.let_ "z" (v# 1) (pJIR b n (cJB n))) <|
  maIR b (v# 3) (v# 1) (v# 0)

theorem polJIR_eval (b : Bool) (n : ℕ) (pool : ℕ → Binary32) (z m : Binary64) (ρ : Env Γ) :
    (polJIR b n).evalP pool (.cons z (.cons m ρ)) = polJ b n m z := by
  simp only [polJIR, polJ, Exp.evalP, pJIR_eval, maIR_evalP, Env.get]

/-- `pi2`, on `[l, T, …]`. -/
def pi2IR (b : Bool) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Times -2/pi.") <|
  .let_ "p" (.mul64 (v# 1) (.f64 wTH)) <|
  .add64 (v# 0) (.add64 (mulEIR b (v# 2) (.f64 wTH) (v# 0)) (maIR b (v# 2) (.f64 wTL) (.mul64 (v# 1) (.f64 wTH))))

theorem pi2IR_eval (b : Bool) (pool : ℕ → Binary32) (l T : Binary64) (ρ : Env Γ) :
    (pi2IR b).evalP pool (.cons l (.cons T ρ)) = pi2 b T l := by
  simp only [pi2IR, pi2, Exp.evalP, mulEIR_eval, maIR_evalP, Env.get]

/-- `lgP`, on `[x, …]`. -/
def lgPIR (b : Bool) (W : L64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "S + R = log(2) - gamma - log(x).") <|
  .unpack (names := ["lh", "ll"]) (lnPairIR b W) <|
  .let_ "nh" (.neg64 (v# 1)) <|
  .let_ "S" (.add64 (v# 0) (.f64 BesselK.F64.wGH)) <|
  -- [S, nh, ll, lh, x, …]
  .tcons (v# 0) (.tcons (.add64 (.sub64 (.f64 BesselK.F64.wGH) (.sub64 (v# 0) (v# 1))) (.sub64 (.f64 BesselK.F64.wGL) (v# 2))) .tnil)

theorem lgPIR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (lgPIR b W).evalP pool (.cons x ρ) = ((lgP b W x).1, (lgP b W x).2, ()) := by
  simp only [lgPIR, lgP, Exp.evalP, lnPairIR_eval, Env.pushT, List.reverseAux, Env.get]

/-- `y0N`. -/
def y0NIR (b : Bool) (W : L64Words) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "x < 1/2: Y0(x) = -2/pi*(m + z*(P(z, m) - m)), z = x^2/4, m = S + R.") <|
  .unpack (names := ["S", "R"]) (lgPIR b W) <|
  .let_ "h" (.mul64 (v# 2) (.f64 0x3fe0000000000000)) <|
  .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  .let_ "c" (.add64 (v# 3) (.f64 0x3ff0000000000000)) <|
  .let_ "zc" (.mul64 (v# 1) (v# 0)) <|
  .let_ "q" (.neg64 (v# 0)) <|
  .let_ "T" (.add64 (v# 6) (v# 0)) <|
  -- [T, q, zc, c, z, h, R, S, x, …]
  .let_ "P" (.let_ "m" (.add64 (v# 7) (v# 6)) (.let_ "z1" (v# 5) (polJIR b 0))) <|
  .let_ "w" (maIR b (v# 5) (maIR b (v# 5) (v# 0) (.neg64 (v# 7))) (v# 7)) <|
  -- [w, P, T, q, zc, c, z, h, R, S, x, …]
  .let_ "t" (.add64 (.sub64 (v# 3) (.sub64 (v# 2) (v# 9))) (.sub64 (v# 0) (mulEIR b (v# 6) (v# 5) (v# 4)))) <|
  .let_ "T1" (v# 3) (.let_ "t1" (v# 1) (pi2IR b))

theorem y0NIR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (y0NIR b W).evalP pool (.cons x ρ) = y0N b W x := by
  simp only [y0NIR, y0N, Exp.evalP, lgPIR_eval, polJIR_eval, pi2IR_eval, mulEIR_eval, maIR_evalP, Env.pushT, List.reverseAux, Env.get]

/-- `y1N`. -/
def y1NIR (b : Bool) (W : L64Words) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "x < 1/2: Y1(x) = -2/pi*(1/x + h*(m + 1/2 + z*P(z, m))), h = x/2, z = h^2, m = S + R.") <|
  .unpack (names := ["S", "R"]) (lgPIR b W) <|
  .let_ "h" (.mul64 (v# 2) (.f64 0x3fe0000000000000)) <|
  .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  .unpack (names := ["y", "r"]) (.let_ "x1" (v# 4) (rcpIR b)) <|
  -- [r, y, z, h, R, S, x, …]
  .let_ "g" (.mul64 (v# 3) (.add64 (v# 5) (.f64 0x3fe0000000000000))) <|
  .let_ "T" (.add64 (v# 2) (v# 0)) <|
  -- [T, g, r, y, z, h, R, S, x, …]
  .let_ "P" (.let_ "m" (.add64 (v# 7) (v# 6)) (.let_ "z1" (v# 5) (polJIR b 1))) <|
  .let_ "w" (maIR b (v# 6) (maIR b (v# 5) (v# 0) (v# 7)) (v# 3)) <|
  -- [w, P, T, g, r, y, z, h, R, S, x, …]
  .let_ "t" (.add64 (.sub64 (v# 3) (.sub64 (v# 2) (v# 5))) (v# 0)) <|
  .let_ "T1" (v# 3) (.let_ "t1" (v# 1) (pi2IR b))

theorem y1NIR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (y1NIR b W).evalP pool (.cons x ρ) = y1N b W x := by
  simp only [y1NIR, y1N, Exp.evalP, lgPIR_eval, polJIR_eval, rcpIR_eval, pi2IR_eval, maIR_evalP, Env.pushT, List.reverseAux, Env.get]

/-- `y0T`. -/
def y0TIR (b : Bool) (W : L64Words) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "x <= 2^-1000: Y0(x) = -2/pi*(54*log(2) + log(2) - gamma - log(2^54*x)).") <|
  .unpack (names := ["lh", "ll"]) (.let_ "X" (.mul64 (v# 0) (.f64 0x4350000000000000)) (lnPairIR b W)) <|
  .let_ "nh" (.neg64 (v# 1)) <|
  .let_ "S" (.add64 (v# 0) (.f64 0x4042c5df5f2d4af1)) <|
  -- [S, nh, ll, lh, x, …]
  .let_ "T1" (v# 0) (.let_ "t1" (.sub64 (.sub64 (.f64 0x4042c5df5f2d4af1) (.sub64 (v# 0) (v# 2))) (v# 3)) (pi2IR b))

theorem y0TIR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (y0TIR b W).evalP pool (.cons x ρ) = y0T b W x := by
  simp only [y0TIR, y0T, Exp.evalP, lnPairIR_eval, pi2IR_eval, Env.pushT, List.reverseAux, Env.get]

/-- `y1T`. -/
def y1TIR (b : Bool) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "x < 2^-449: Y1(x) = -(2/pi)/x, from 2^600*x; it may overflow.") <|
  .let_ "X" (.mul64 (v# 0) (.f64 0x6570000000000000)) <|
  .let_ "y" (.div64 (.f64 0x3fe45f306dc9c883) (v# 0)) <|
  .let_ "r" (.div64 (.add64 (rsEIR b (v# 1) (v# 0) (.f64 0x3fe45f306dc9c883)) (.f64 0xbc86b01ec5417056)) (v# 1)) <|
  .neg64 (.mul64 (.add64 (v# 1) (v# 0)) (.f64 0x6570000000000000))

theorem y1TIR_eval (b : Bool) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (y1TIR b).evalP pool (.cons x ρ) = y1T b x := by
  simp only [y1TIR, y1T, Exp.evalP, rsEIR_eval', Env.get]

end

end Mathri.Special.BesselJ.F64
