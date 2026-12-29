/-
The binary32 `jv` and `yv`: the parts for the order `a = |v|` outside the oscillating region (`smV`, `epV`, `trV`, each `J_a` and `Y_a`,
the one not needed being 0), and `jyV`, all regions with the reflection (`Mathri.Special.BesselJV.F32.Fn` has the formulas).
-/
module

public import Mathri.Special.BesselJV.F32.Fn
import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)

set_option maxRecDepth 4000

/-- What is needed: always, or if `nb`. -/
def ndF (al nb : Bool) (e : Binary64) : Binary64 := if al then e else if nb then e else f64w 0
def ndIR (al : Bool) {Γ : List Ty} (nb : Exp Γ .bool) (e : Exp Γ .f64) : Exp Γ .f64 := if al then e else .ite nb e (.f64 0)

theorem ndIR_eval (al : Bool) {Γ : List Ty} (nb : Exp Γ .bool) (e : Exp Γ .f64) (ρ : Env Γ) (rd : ℕ → Binary32) :
    (ndIR al nb e).evalM .nearest rd ρ = ndF al (nb.evalM .nearest rd ρ) (e.evalM .nearest rd ρ) := by
  cases al
  · simp only [ndIR, ndF, Bool.false_eq_true, ite_false, Exp.evalM]
  · rfl

/-! ## `a < 6` -/

/-- The factors of `x²/4` for `H`, by its row, and for `G`, by its half (at 12), and the middles of the halves of the orders (at 14). -/
def SC : List (BitVec 64) :=
  [0x3fcde5d6e3f8868a#64, 0x3fcd41d41d41d41d#64, 0x3fcc3f8f01c3f8f0#64, 0x3fcaf286bca1af28#64, 0x3fc970e4f80cb872#64, 0x3fc7d05f417d05f4#64,
   0x3fc623fa77016240#64, 0x3fc47ae147ae147b#64, 0x3fc2e025c04b8097#64, 0x3fc15b1e5f75270d#64, 0x3fbfe01fe01fe020#64, 0x3fbd41d41d41d41d#64,
   0x3fc7d05f417d05f4#64, 0x3fbd41d41d41d41d#64, 0x3ff8000000000000#64, 0x4012000000000000#64]

/-- The number of the row of `H`, the integer part of `2a` (either one at an integer), and of `G`. -/
def rkW (a : Binary64) : BitVec 32 := ixW (ktF a)
def giW (a : Binary64) : BitVec 32 := (rkW a + 2#32) >>> 3

def smG (fma : Bool) (a y : Binary64) : Binary64 :=
  cxF fma spG sqG 4 4 Data.TS ((giW a <<< 7) + 1536#32) ((giW a <<< 3) + 1888#32) ((a - rwF SC (giW a) 14) * f64w 0x3fe5555555555555)
    (maM .nearest fma y (rwF SC (giW a) 12) (f64w 0xbff0000000000000))
def smH (fma : Bool) (a y : Binary64) : Binary64 :=
  cxF fma spH sqH 4 4 Data.TS (rkW a <<< 7) ((rkW a <<< 3) + 1792#32) (frF (ktF a) + frF (ktF a))
    (maM .nearest fma y (rwF SC (rkW a) 0) (f64w 0xbff0000000000000))

/-- `e^z - 1`. -/
def e1F (fma : Bool) (z : Binary64) : Binary64 := maM .nearest fma (exS z * exR z) (exQ fma (exR z)) (exS z - f64w 0x3ff0000000000000)

/-- `cot(πμ)·(e^(-2μ·l) - 1)`. -/
def ctF (fma : Bool) (mu l : Binary64) : Binary64 :=
  poF fma 3 OscData.coW (mu * mu) * e1F fma (-((mu + mu) * l)) / (mu * poF fma 3 OscData.siW (mu * mu))

noncomputable def smP (fma : Bool) (a x : Binary64) : Binary64 := exV fma (clF (a * slF fma x))
noncomputable def smJ (fma : Bool) (a x : Binary64) : Binary64 := smP fma a x * smG fma a (syF x)
noncomputable def smY (fma : Bool) (a x : Binary64) : Binary64 :=
  smH fma a (syF x) / smP fma a x - smJ fma a x * ctF fma (muF a) (slF fma x)

/-- `e1F`, on `[z, …]`. -/
def e1IR (nE : String) (fma : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "m" exMIR <|
  .let_ "s" (exSIR nE) <|
  .let_ "r" (.let_ "m1" (v# 1) (.let_ "v1" (v# 3) (.let_ "m2" (v# 1) exRIR))) <|
  .let_ "q" (poIR fma 3 exW) <|
  maIR fma (.mul64 (v# 2) (v# 1)) (v# 0) (.sub64 (v# 2) (.f64 0x3ff0000000000000))

theorem e1IR_eval (nE : String) (fma : Bool) {Γ : List Ty} (z : Binary64) (ρ : Env Γ) :
    (e1IR nE fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons z ρ) = e1F fma z := by
  simp only [e1IR, Exp.evalM, Env.get, maIR_evalM, exMIR_eval, exSIR_eval, exRIR_eval, poIR_eval fma (by norm_num : 3 ≤ 4)]; rfl

/-- `ctF`, on `[l, mu, …]`. -/
def ctIR (nE : String) (fma : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "e1" (.let_ "z" (.neg64 (.mul64 (.add64 (v# 1) (v# 1)) (v# 0))) (e1IR nE fma)) <|
  .let_ "co" (.let_ "mm" (.mul64 (v# 2) (v# 2)) (poIR fma 3 OscData.coW)) <|
  .let_ "si" (.let_ "mm" (.mul64 (v# 3) (v# 3)) (poIR fma 3 OscData.siW)) <|
  -- [si, co, e1, l, mu, …]
  .div64 (.mul64 (v# 1) (v# 2)) (.mul64 (v# 4) (v# 0))

theorem ctIR_eval (nE : String) (fma : Bool) {Γ : List Ty} (l mu : Binary64) (ρ : Env Γ) :
    (ctIR nE fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons mu ρ)) = ctF fma mu l := by
  simp only [ctIR, Exp.evalM, Env.get, e1IR_eval, poIR_eval fma (by norm_num : 3 ≤ 4)]; rfl

/-- `smJ` and `smY` (`al`: always), on `[x, a, nb, …]`. -/
def smIR (nT nC nE nS nK : String) (fma al : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .bool :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "a < 6: k the integer part of 2*a, y = x^2/4, J_a = (x/2)^a*G, G a polynomial in a and y for a < 3 and one for a >= 3") <|
  .let_ "l" (.let_ "hx" (.mul64 (v# 0) (.f64 0x3fe0000000000000)) (lnVIR nT nC fma)) <|
  .let_ "y" (.mul64 (.mul64 (v# 1) (v# 1)) (.f64 0x3fd0000000000000)) <|
  .let_ "pw" (.let_ "t" (.mul64 (v# 3) (v# 1)) (.let_ "c" clIR (exVIR nE fma))) <|
  .let_ "kt" (.sub64 (.add64 (v# 4) (v# 4)) (.f64 0x3fe0000000000000)) <|
  .let_ "mk" (mgIR (v# 0)) <|
  .let_ "k" (.trunc (.bits64 (v# 0))) <|
  .let_ "i" (.shr (.iadd (v# 0) (.word 2#32)) 3) <|
  -- [i, k, mk, kt, pw, y, l, x, a, nb, …]
  .let_ "G" (.let_ "r" (.iadd (.shl (v# 0) 7) (.word 1536#32)) <| .let_ "r1" (.iadd (.shl (v# 1) 3) (.word 1888#32)) <|
    .let_ "u" (maIR fma (v# 7) (rwIR nK SC (v# 2) 12) (.f64 0xbff0000000000000)) <|
    .let_ "t" (.mul64 (.sub64 (v# 11) (rwIR nK SC (v# 3) 14)) (.f64 0x3fe5555555555555)) <| pyIR fma spG sqG 4 4 nS Data.TS) <|
  .let_ "J" (.mul64 (v# 5) (v# 0)) <|
  -- [J, G, i, k, mk, kt, pw, y, l, x, a, nb, …]
  .tcons (v# 0) <| .tcons (ndIR al (v# 11) <|
    .note (.rem "Y_a = H/(x/2)^a - J_a*cot(pi*mu)*((x/2)^(-2*mu) - 1), mu = a - n, n the nearest integer") <|
    .let_ "fr" (.sub64 (v# 5) (.sub64 (v# 4) (.f64 wMagic))) <|
    .let_ "H" (.let_ "r" (.shl (v# 4) 7) <| .let_ "r1" (.iadd (.shl (v# 5) 3) (.word 1792#32)) <|
      .let_ "u" (maIR fma (v# 10) (rwIR nK SC (v# 6) 0) (.f64 0xbff0000000000000)) <|
      .let_ "t" (.add64 (v# 3) (v# 3)) <| pyIR fma spH sqH 4 4 nS Data.TS) <|
    -- [H, fr, J, G, i, k, mk, kt, pw, y, l, x, a, nb, …]
    .let_ "n" (.shr (.iadd (v# 5) (.word 1#32)) 1) <|
    .let_ "m0" (.sub64 (v# 13) (.cvt64 (.zext (v# 0)))) <|
    .let_ "mu" (.ite (.eq (.shl (.bits64 (v# 0)) 1) (.word 0#64)) (.f64 0x3370000000000000) (v# 0)) <|
    .let_ "ct" (.let_ "l1" (v# 13) (ctIR nE fma)) <|
    -- [ct, mu, m0, n, H, fr, J, G, i, k, mk, kt, pw, …]
    .sub64 (.div64 (v# 4) (v# 12)) (.mul64 (v# 6) (v# 0))) .tnil

theorem smIR_eval (nT nC nE nS nK : String) (fma al nb : Bool) {Γ : List Ty} (a x : Binary64) (ρ : Env Γ) :
    (smIR nT nC nE nS nK fma al).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons a (.cons nb ρ))) =
      (smJ fma a x, ndF al nb (smY fma a x), ()) := by
  simp only [smIR, mgIR, Exp.evalM, Env.get, maIR_evalM, lnVIR_eval, clIR_eval, exVIR_eval, ndIR_eval, ctIR_eval,
    pyIR_eval fma spG sqG (by norm_num : 4 ≤ 4) (by norm_num : 4 ≤ 5), pyIR_eval fma spH sqH (by norm_num : 4 ≤ 4) (by norm_num : 4 ≤ 5),
    decide_eq_true_eq]
  rfl

/-! ## Below the transition region -/

/-- `r`, `1/r`, `g`, `E ≤ 300`. -/
def epR (d : Binary64) : Binary64 := ExecFloat.Binary.sqrt (-d)
def epU (d : Binary64) : Binary64 := f64w 0x3ff0000000000000 / epR d
def epG (d m : Binary64) : Binary64 := m * epU d * (epU d * epU d)
noncomputable def epE (fma : Bool) (a x d : Binary64) : Binary64 := hiF (maM .nearest fma a (lnV fma ((a + epR d) / x)) (-epR d))
def epT (fma : Bool) (d : Binary64) : Binary64 := maM .nearest fma (epU d) (f64w 0x401ef7bdef7bdef8) (f64w 0xbff0000000000000)
/-- `4g - 1/2`: nearest to the number of the cell. -/
def epB (fma : Bool) (d m : Binary64) : Binary64 := maM .nearest fma (epG d m) (f64w 0x4010000000000000) (f64w 0xbfe0000000000000)

noncomputable def epJ (fma : Bool) (a x d m : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (epU d) * f64w 0x3fd9884533d43651 *
    cxF fma spEJ [] 3 4 Data.TT 896#32 0#32 (epT fma d) (maM .nearest fma (epG d m) (f64w 0x4010000000000000) (f64w 0xbff0000000000000)) * exV fma (-epE fma a x d)
noncomputable def epY (fma : Bool) (a x d m : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (epU d) * f64w 0xbfe9884533d43651 *
    cxF fma spEY [] 4 5 Data.TEY (ixW (epB fma d m) <<< 8) 0#32 (epT fma d) (frF (epB fma d m) + frF (epB fma d m)) * exV fma (epE fma a x d)

/-- `epJ` (`jl`: always) and `epY` (`yl`: always), on `[d, m, x, a, nb, …]`. -/
def epIR (nT nC nE nP nY : String) (fma jl yl : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .bool :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "x below a: r = sqrt(a^2 - x^2), u = 1/r, g = a^2*u^3, E = a*log((a + r)/x) - r") <|
  .let_ "r" (.sqrt64 (.neg64 (v# 0))) <|
  .let_ "u" (.div64 (.f64 0x3ff0000000000000) (v# 0)) <|
  .let_ "g" (.mul64 (.mul64 (v# 3) (v# 0)) (.mul64 (v# 0) (v# 0))) <|
  .let_ "q" (.sqrt64 (v# 1)) <|
  .let_ "l" (.let_ "xr" (.div64 (.add64 (v# 7) (v# 3)) (v# 6)) (lnVIR nT nC fma)) <|
  .let_ "e" (maIR fma (v# 8) (v# 0) (.neg64 (v# 4))) <|
  .let_ "E" (.ite (.lt64 (v# 0) (.f64 0x4072c00000000000)) (v# 0) (.f64 0x4072c00000000000)) <|
  .let_ "t" (maIR fma (v# 5) (.f64 0x401ef7bdef7bdef8) (.f64 0xbff0000000000000)) <|
  -- [t, E, e, l, q, g, u, r, d, m, x, a, nb, …]
  .tcons (ndIR jl (v# 12) <|
    .note (.rem "J_a = sqrt(u/(2*pi))*e^(-E)*P(u, g)") <|
    .let_ "P" (.let_ "i" (.word 896#32) <| .let_ "i1" (.word 0#32) <| .let_ "s" (maIR fma (v# 7) (.f64 0x4010000000000000) (.f64 0xbff0000000000000)) <|
      .let_ "t1" (v# 3) (pyIR fma spEJ [] 3 4 nP Data.TT)) <|
    .mul64 (.mul64 (.mul64 (v# 5) (.f64 0x3fd9884533d43651)) (v# 0)) (.let_ "ne" (.neg64 (v# 2)) (exVIR nE fma))) <|
  .tcons (ndIR yl (v# 12) <|
    .note (.rem "Y_a = -sqrt(2*u/pi)*e^E*P(u, g), P by g < 1/4 or not") <|
    .let_ "b" (maIR fma (v# 5) (.f64 0x4010000000000000) (.f64 0xbfe0000000000000)) <|
    .let_ "mb" (mgIR (v# 0)) <|
    .let_ "fr" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic))) <|
    .let_ "P" (.let_ "i" (.shl (.trunc (.bits64 (v# 1))) 8) <| .let_ "i1" (.word 0#32) <| .let_ "s" (.add64 (v# 2) (v# 2)) <|
      .let_ "t1" (v# 6) (pyIR fma spEY [] 4 5 nY Data.TEY)) <|
    -- [P, fr, mb, b, t, E, e, l, q, …]
    .mul64 (.mul64 (.mul64 (v# 8) (.f64 0xbfe9884533d43651)) (v# 0)) (.let_ "e1" (v# 5) (exVIR nE fma))) .tnil

theorem epIR_eval (nT nC nE nP nY : String) (fma jl yl nb : Bool) {Γ : List Ty} (a x d m : Binary64) (ρ : Env Γ) :
    (epIR nT nC nE nP nY fma jl yl).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons d (.cons m (.cons x (.cons a (.cons nb ρ))))) =
      (ndF jl nb (epJ fma a x d m), ndF yl nb (epY fma a x d m), ()) := by
  simp only [epIR, mgIR, Exp.evalM, Env.get, maIR_evalM, lnVIR_eval, exVIR_eval, ndIR_eval,
    pyIR_eval fma spEJ [] (by norm_num : 3 ≤ 4) (by norm_num : 4 ≤ 5), pyIR_eval fma spEY [] (by norm_num : 4 ≤ 4) (by norm_num : 5 ≤ 5),
    decide_eq_true_eq]
  rfl

/-! ## The transition region -/

/-- `100/157·(S + 27/17) - 1/2`: nearest to the number of the cell; `c = a^(-1/3)`. -/
def trB (fma : Bool) (c d : Binary64) : Binary64 :=
  maM .nearest fma (d * (c * c)) (c * c * f64w 0x3fe461d59ae78a99) (f64w 0x3fe05f26142472b7)

def trV (fma y : Bool) (a d : Binary64) : Binary64 :=
  let c := cbF fma a
  let b := trB fma c d
  c * cxF fma (if y then spTY else spTJ) [] 4 4 Data.TT ((ixW b <<< 7) + (if y then 0#32 else 384#32)) 0#32 (frF b + frF b)
    (maM .nearest fma (c * c) (f64w 0x401a666666666666) (f64w 0xbff0000000000000))

/-- `trV` for `J_a` (`jl`: always) and `Y_a` (`yl`: always), on `[d, a, nb, …]`. -/
def trIR (nB nP : String) (fma jl yl : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .bool :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "x near a: c = a^(-1/3), S = (x^2 - a^2)*c^4, J_a and Y_a are c times polynomials in S and c^2 by three cells of S") <|
  .let_ "c" (.let_ "a1" (v# 1) (cbIR nB fma)) <|
  .let_ "q" (.mul64 (v# 0) (v# 0)) <|
  .let_ "b" (maIR fma (.mul64 (v# 2) (v# 0)) (.mul64 (v# 0) (.f64 0x3fe461d59ae78a99)) (.f64 0x3fe05f26142472b7)) <|
  .let_ "mb" (mgIR (v# 0)) <|
  .let_ "fr" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic))) <|
  .let_ "t" (.add64 (v# 0) (v# 0)) <|
  .let_ "z" (maIR fma (v# 4) (.f64 0x401a666666666666) (.f64 0xbff0000000000000)) <|
  .let_ "i" (.shl (.trunc (.bits64 (v# 3))) 7) <|
  -- [i, z, t, fr, mb, b, q, c, d, a, nb, …]
  .tcons (ndIR jl (v# 10) <| .mul64 (v# 7) (.let_ "r" (.iadd (v# 0) (.word 384#32)) <| .let_ "i1" (.word 0#32) <| .let_ "z1" (v# 3) <|
    .let_ "t1" (v# 5) (pyIR fma spTJ [] 4 4 nP Data.TT))) <|
  .tcons (ndIR yl (v# 10) <| .mul64 (v# 7) (.let_ "r" (.iadd (v# 0) (.word 0#32)) <| .let_ "i1" (.word 0#32) <| .let_ "z1" (v# 3) <|
    .let_ "t1" (v# 5) (pyIR fma spTY [] 4 4 nP Data.TT))) .tnil

theorem trIR_eval (nB nP : String) (fma jl yl nb : Bool) {Γ : List Ty} (a d : Binary64) (ρ : Env Γ) :
    (trIR nB nP fma jl yl).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons d (.cons a (.cons nb ρ))) =
      (ndF jl nb (trV fma false a d), ndF yl nb (trV fma true a d), ()) := by
  simp only [trIR, mgIR, Exp.evalM, Env.get, maIR_evalM, cbIR_eval, ndIR_eval,
    pyIR_eval fma spTJ [] (by norm_num : 4 ≤ 4) (by norm_num : 4 ≤ 5), pyIR_eval fma spTY [] (by norm_num : 4 ≤ 4) (by norm_num : 4 ≤ 5)]
  rfl

end Mathri.Special.BesselJV.F32
