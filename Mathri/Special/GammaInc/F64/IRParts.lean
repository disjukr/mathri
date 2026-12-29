/-
The parts of the binary64 `gamma_p` and `gamma_q` (docs/gammainc.md) as MathriIR programs, each with its value, with FMA (`f`) or without:
the exponent (`expoIR`), the series (`serIR`), the fraction (`fracIR`), Temme's form (`temIR`) and the small `Q` (`qhIR`).
-/
module

public import Mathri.Special.GammaInc.F64.IRLoad
public import Mathri.Special.GammaInc.F64.Fn
public import Mathri.Special.GammaInc.F64.Ops
public import Mathri.Special.F64.PairMul
public import Mathri.Special.Beta.F64.Ops

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 FloatLib.Floats

open Mathri.Special.Beta.F64 (maIR_evalP)

variable {Γ : List Ty}

/-- The tables: `A` the fractions' rows (229 words each) and the first 112 words of the series' rows, `B` their other 79 words and the first
137 of Temme's rows, `C` the other 54, the logarithm's table (64 rows of 3) and that of `erfcx` (8 of 13). `cR` and `fR` give the row. -/
structure Tabs where
  A : List (BitVec 64)
  B : List (BitVec 64)
  C : List (BitVec 64)
  cR : List (BitVec 32)
  fR : List (BitVec 32)

def fSrc (T : Tabs) (oA oB : Var Γ .u32) : List (Src Γ) := (List.range 185).map fun j => if j < 112 then .tab T.A oA j else .tab T.B oB (j - 112)
def fVal (T : Tabs) (oA oB : BitVec 32) : List Binary64 :=
  (List.range 185).map fun j => if j < 112 then rd T.A (oA + BitVec.ofNat 32 j) else rd T.B (oB + BitVec.ofNat 32 (j - 112))
def cSrc (T : Tabs) (oC : Var Γ .u32) : List (Src Γ) := (List.range 223).map fun j => .tab T.A oC j
def cVal (T : Tabs) (oC : BitVec 32) : List Binary64 := (List.range 223).map fun j => rd T.A (oC + BitVec.ofNat 32 j)
def tSrc (T : Tabs) (oB oC : Var Γ .u32) : List (Src Γ) := (List.range 189).map fun j => if j < 137 then .tab T.B oB j else .tab T.C oC (j - 137)
def tVal (T : Tabs) (oB oC : BitVec 32) : List Binary64 :=
  (List.range 189).map fun j => if j < 137 then rd T.B (oB + BitVec.ofNat 32 j) else rd T.C (oC + BitVec.ofNat 32 (j - 137))
def eSrc (T : Tabs) (oE : Var Γ .u32) : List (Src Γ) := (List.range 13).map fun j => .tab T.C oE j
def eVal (T : Tabs) (oE : BitVec 32) : List Binary64 := (List.range 13).map fun j => rd T.C (oE + BitVec.ofNat 32 j)

theorem fSrc_val (T : Tabs) (oA oB : Var Γ .u32) (ρ : Env Γ) : (fSrc T oA oB).map (Src.val ρ) = fVal T (ρ.get oA) (ρ.get oB) := by
  unfold fSrc fVal
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp]; split_ifs <;> rfl
theorem cSrc_val (T : Tabs) (oC : Var Γ .u32) (ρ : Env Γ) : (cSrc T oC).map (Src.val ρ) = cVal T (ρ.get oC) := by
  unfold cSrc cVal; rw [List.map_map]; rfl
theorem tSrc_val (T : Tabs) (oB oC : Var Γ .u32) (ρ : Env Γ) : (tSrc T oB oC).map (Src.val ρ) = tVal T (ρ.get oB) (ρ.get oC) := by
  unfold tSrc tVal
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp]; split_ifs <;> rfl
theorem eSrc_val (T : Tabs) (oE : Var Γ .u32) (ρ : Env Γ) : (eSrc T oE).map (Src.val ρ) = eVal T (ρ.get oE) := by
  unfold eSrc eVal; rw [List.map_map]; rfl

/-- The operations. -/
def foV (f : Bool) : List SL.Op := SL.flat (if f then fosF else fosN)
def coV (f : Bool) : List SL.Op := SL.flat (if f then cosF else cosN)
def toV (f : Bool) : List SL.Op := if f then tosF else tosN

/-! ## Pairs -/

/-- `resid`. -/
def residV (f : Bool) (h a n : Var Γ .f64) : Exp Γ .f64 :=
  if f then .fma64 (.neg64 (.var h)) (.var a) (.var n)
  else .let_ "P" (.mul64 (.var h) (.var a)) (.sub64 (.sub64 (.var n.succ) (v# 0)) (dkPCall (.var h.succ) (.var a.succ) (v# 0)))

theorem residV_eval (f : Bool) (h a n : Var Γ .f64) (ρ : Env Γ) : (residV f h a n).evalP rwPool ρ = resid f (ρ.get h) (ρ.get a) (ρ.get n) := by
  cases f
  · simp only [residV, resid, mulE, Bool.false_eq_true, ite_false, Exp.evalP, dkPCall_eval, Env.get]
  · simp only [residV, resid, ite_true, Exp.evalP]

def pMulP (f : Bool) (x xe y ye : Binary64) : Binary64 × Binary64 × Unit := (x * y, mulE f x y (x * y) + x * ye + xe * y, ())

/-- `(x + xe)*(y + ye)`. -/
def pMulV (f : Bool) (x xe y ye : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "P" (.mul64 (.var x) (.var y)) <|
  .tcons (v# 0) (.tcons (.add64 (.add64 (mulEIR f (.var x.succ) (.var y.succ) (v# 0)) (.mul64 (.var x.succ) (.var ye.succ))) (.mul64 (.var xe.succ) (.var y.succ))) .tnil)

theorem pMulV_eval (f : Bool) (x xe y ye : Var Γ .f64) (ρ : Env Γ) : (pMulV f x xe y ye).evalP rwPool ρ = pMulP f (ρ.get x) (ρ.get xe) (ρ.get y) (ρ.get ye) := by
  simp only [pMulV, pMulP, Exp.evalP, Env.get, mulEIR_eval]

/-- `vT0`. -/
def vT0IR (f : Bool) (v n : Exp Γ .f64) : Exp Γ .f64 :=
  if f then .fma64 (.f64 13841813454723219456) v (.mul64 n (.f64 4598175219545276416))
  else .sub64 (.sub64 (.mul64 n (.f64 4598175219545276416)) (.mul64 (.f64 4616189618054758400) v)) (.mul64 (.f64 4611686018427387904) v)

theorem vT0IR_eval (f : Bool) (v n : Exp Γ .f64) (ρ : Env Γ) : (vT0IR f v n).evalP rwPool ρ = vT0 f (v.evalP rwPool ρ) (n.evalP rwPool ρ) := by
  cases f <;> simp only [vT0IR, vT0, Bool.false_eq_true, ite_false, ite_true, Exp.evalP]

/-! ## The parts -/

/-- `1/√A`, `sa = √A` rounded. -/
def gpairT (f : Bool) (A : Binary64) (ia : Binary64) (sa : Binary64) : Binary64 × Binary64 × Unit :=
  bnd (sa * ia) fun gh =>
  bnd (resid f gh A sa) fun rg =>
  bnd (resid f sa sa A) fun rs =>
  (gh, ((rg * ia) + (gh * ((rs * ia) * (d64 4602678819172646912)))), ())

@[inherit_doc gpairT]
def gpairIR (f : Bool) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_sa : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "gh" ((.mul64 (.var v_sa) (.var v_ia))) <|
  .let_ "rg" ((residV f .zero (.succ (v_A)) (.succ (v_sa)))) <|
  .let_ "rs" ((residV f (.succ (.succ (v_sa))) (.succ (.succ (v_sa))) (.succ (.succ (v_A))))) <|
  (.tcons (.var (.succ (.succ (.zero)))) (.tcons (.add64 (.mul64 (.var (.succ (.zero))) (.var (.succ (.succ (.succ (v_ia)))))) (.mul64 (.var (.succ (.succ (.zero)))) (.mul64 (.mul64 (.var .zero) (.var (.succ (.succ (.succ (v_ia)))))) (.f64 4602678819172646912)))) .tnil))

theorem gpairIR_eval (f : Bool) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_sa : Var Γ .f64) (ρ : Env Γ) :
    (gpairIR f v_A v_ia v_sa).evalP rwPool ρ = gpairT f (ρ.get v_A) (ρ.get v_ia) (ρ.get v_sa) := by
  unfold gpairIR gpairT
  refine letF (by rfl) fun gh => ?_
  refine letF (by simp only [residV_eval, Env.get]) fun rg => ?_
  refine letF (by simp only [residV_eval, Env.get]) fun rs => ?_
  rfl

/-- The exponent (`eF`). -/
def expoT (f : Bool) (T : Tabs) (a : Binary64) (A : Binary64) (ia : Binary64) (x : Binary64) (xN : Binary64) (off : BitVec 64) (sm : Bool) : Binary64 × Binary64 × Unit :=
  bnd (xN * ia) fun q =>
  bnd ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q)) - (0x3fe6900000000000#64)) fun t =>
  bnd (((t + (0x8000000000000000#64)) >>> 52) - (0x800#64)) fun k =>
  bnd (cvt64F (k - off)) fun kd =>
  bnd (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xN)) - (k <<< 52))).toNat : Binary64) fun xs =>
  bnd (((((t >>> 46) &&& (0x3f#64)).setWidth 32) * (3#32)) + (216#32)) fun j =>
  bnd (rd T.C j) fun iv =>
  bnd (rd T.C (j + (1#32))) fun th =>
  bnd (rd T.C (j + (2#32))) fun tl =>
  bnd ((d64 4607182418800017408) - iv) fun ci =>
  bnd (xs - A) fun d =>
  bnd (d * ia) fun dh =>
  bnd (resid f dh A d) fun rd_ =>
  bnd (rd_ * ia) fun dl =>
  bnd ((slF (if f then SL.flat skAF else SL.flat skAN) (if f then 7 else 8) 0 [iv, ci, dh, dl])).1 fun rh =>
  bnd ((slF (if f then SL.flat skAF else SL.flat skAN) (if f then 7 else 8) 0 [iv, ci, dh, dl])).2.1 fun rl =>
  bnd ((slF (if f then gkF else gkN) (if f then 3 else 5) 0 [rh, rl])).1 fun zh =>
  bnd ((slF (if f then gkF else gkN) (if f then 3 else 5) 0 [rh, rl])).2.1 fun zl =>
  bnd (-xs) fun mxs =>
  bnd ((t2sP x mxs)).1 fun eh =>
  bnd ((t2sP x mxs)).2.1 fun el =>
  bnd (eh * ia) fun fh =>
  bnd (resid f fh A eh) fun rf =>
  bnd ((rf + el) * ia) fun fl =>
  bnd (kd * (d64 4604418534313441280)) fun Kh =>
  bnd (kd * (d64 4408728642709317424)) fun Kl =>
  bnd ((slF (if f then SL.flat skCF else SL.flat skCN) 13 0 [fh, fl, Kh, Kl, th, tl, ci, dh, dl, zh, zl])).1 fun s =>
  bnd ((slF (if f then SL.flat skCF else SL.flat skCN) 13 0 [fh, fl, Kh, Kl, th, tl, ci, dh, dl, zh, zl])).2.1 fun o =>
  bnd (A * s) fun h =>
  bnd ((mulE f A s h) + (A * o)) fun m =>
  bnd (h + m) fun E1 =>
  bnd ((h - E1) + m) fun L1 =>
  bnd (d64 13830554455654793216) fun mone =>
  bnd ((t2sP x mone)).1 fun gh =>
  bnd ((t2sP x mone)).2.1 fun gl =>
  bnd (-s) fun ms =>
  bnd ((t2sP gh ms)).1 fun l1 =>
  bnd ((t2sP gh ms)).2.1 fun l0 =>
  bnd (l0 + (gl - o)) fun l2 =>
  bnd (a * l1) fun L =>
  bnd ((mulE f a l1 L) + (a * l2)) fun M =>
  bnd (if (decide ((d64 4607182418800017408) < x)) = true then x else (d64 0)) fun X =>
  bnd (-L) fun mL =>
  bnd ((t2sP X mL)).1 fun d1 =>
  bnd ((t2sP X mL)).2.1 fun d2 =>
  bnd (d2 - M) fun r =>
  bnd (d1 + r) fun E2 =>
  bnd ((d1 - E2) + r) fun L2 =>
  ((if sm = true then E2 else E1), (if sm = true then L2 else L1), ())

@[inherit_doc expoT]
def expoIR (f : Bool) (T : Tabs) (v_a : Var Γ .f64) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_x : Var Γ .f64) (v_xN : Var Γ .f64) (v_off : Var Γ .u64) (v_sm : Var Γ .bool) : Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "The exponent W = x - A - A*log(x/A) as E + El, or x - a*log(x) (-a*log(x) up to x = 1) for a < 1. With x = 2^k*xs, xs near A:") <|
  .note (.rem "log(x/A) = k*log(2) + log(xs/A), and W = A*(s + o).") <|
  .let_ "q" ((.mul64 (.var v_xN) (.var v_ia))) <|
  .let_ "t" ((.isub (.bits64 (.var .zero)) (.word 0x3fe6900000000000#64))) <|
  .let_ "k" ((.isub (.shr (.iadd (.var .zero) (.word 0x8000000000000000#64)) 52) (.word 0x800#64))) <|
  .let_ "kd" ((.cvt64 (.isub (.var .zero) (.var (.succ (.succ (.succ (v_off)))))))) <|
  .let_ "xs" ((.ofBits64 (.isub (.bits64 (.var (.succ (.succ (.succ (.succ (v_xN))))))) (.shl (.var (.succ (.zero))) 52)))) <|
  .let_ "j" ((.iadd (.imul (.trunc (.and (.shr (.var (.succ (.succ (.succ (.zero))))) 46) (.word 0x3f#64))) (.word 3#32)) (.word 216#32))) <|
  .note (.rem "iv is about A/xs and th + tl = -log(iv) or its opposite; r = iv*(xs/A) - 1 with d = xs/A - 1.") <|
  .let_ "iv" ((.ofBits64 (.table "" T.C (.var .zero)))) <|
  .let_ "th" ((.ofBits64 (.table "" T.C (.iadd (.var (.succ (.zero))) (.word 1#32))))) <|
  .let_ "tl" ((.ofBits64 (.table "" T.C (.iadd (.var (.succ (.succ (.zero)))) (.word 2#32))))) <|
  .let_ "ci" ((.sub64 (.f64 4607182418800017408) (.var (.succ (.succ (.zero)))))) <|
  .let_ "d" ((.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A)))))))))))))) <|
  .let_ "dh" ((.mul64 (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia))))))))))))))) <|
  .let_ "rd_" ((residV f .zero (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))))) (.succ (.zero)))) <|
  .let_ "dl" ((.mul64 (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia))))))))))))))))) <|
  unp2 ["rh", "rl"] (slIR (if f then SL.flat skAF else SL.flat skAN) (if f then 7 else 8) 0 [.va (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))), .va (.succ (.succ (.succ (.succ (.zero))))), .va (.succ (.succ (.zero))), .va .zero]) <|
  .note (.rem "r - log(1 + r)") <|
  unp2 ["zh", "zl"] (slIR (if f then gkF else gkN) (if f then 3 else 5) 0 [.va (.succ (.zero)), .va .zero]) <|
  .note (.rem "(x - xs)/A") <|
  .let_ "mxs" ((.neg64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))))) <|
  unp2 ["eh", "el"] ((Beta.F64.t2sV (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x)))))))))))))))))))) .zero)) <|
  .let_ "fh" ((.mul64 (.var (.succ (.zero))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia))))))))))))))))))))))))) <|
  .let_ "rf" ((residV f .zero (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))))))))))))))) (.succ (.succ (.zero))))) <|
  .let_ "fl" ((.mul64 (.add64 (.var .zero) (.var (.succ (.succ (.zero))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia))))))))))))))))))))))))))) <|
  .let_ "Kh" ((.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))))))))))))) (.f64 4604418534313441280))) <|
  .let_ "Kl" ((.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))))))))))) (.f64 4408728642709317424))) <|
  unp2 ["s", "o"] (slIR (if f then SL.flat skCF else SL.flat skCN) 13 0 [.va (.succ (.succ (.succ (.succ (.zero))))), .va (.succ (.succ (.zero))), .va (.succ (.zero)), .va .zero, .va (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))))))), .va (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))))))))), .va (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))))), .va (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))), .va (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))), .va (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))), .va (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))]) <|
  .let_ "h" ((.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A)))))))))))))))))))))))))))))) (.var (.succ (.zero))))) <|
  .let_ "m" ((.add64 (mulEIR f (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))))))))))))))))))))))) (.var (.succ (.succ (.zero)))) (.var .zero)) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))))))))))))))))))))))) (.var (.succ (.zero)))))) <|
  .let_ "E1" ((.add64 (.var (.succ (.zero))) (.var .zero))) <|
  .let_ "L1" ((.add64 (.sub64 (.var (.succ (.succ (.zero)))) (.var .zero)) (.var (.succ (.zero))))) <|
  .note (.rem "a < 1: log(x) = (x - 1) - (s + o).") <|
  .let_ "mone" ((.f64 13830554455654793216)) <|
  unp2 ["gh", "gl"] ((Beta.F64.t2sV (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x)))))))))))))))))))))))))))))))))) .zero)) <|
  .let_ "ms" ((.neg64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))) <|
  unp2 ["l1", "l0"] ((Beta.F64.t2sV (.succ (.succ (.zero))) .zero)) <|
  .let_ "l2" ((.add64 (.var .zero) (.sub64 (.var (.succ (.succ (.succ (.zero))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))) <|
  .let_ "L" ((.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a))))))))))))))))))))))))))))))))))))))))) (.var (.succ (.succ (.zero)))))) <|
  .let_ "M" ((.add64 (mulEIR f (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a)))))))))))))))))))))))))))))))))))))))))) (.var (.succ (.succ (.succ (.zero))))) (.var .zero)) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a)))))))))))))))))))))))))))))))))))))))))) (.var (.succ (.zero)))))) <|
  .let_ "X" ((.ite (.lt64 (.f64 4607182418800017408) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x)))))))))))))))))))))))))))))))))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))))))))))))))))))))))))))))))))))))) (.f64 0))) <|
  .let_ "mL" ((.neg64 (.var (.succ (.succ (.zero)))))) <|
  unp2 ["d1", "d2"] ((Beta.F64.t2sV (.succ (.zero)) .zero)) <|
  .let_ "r" ((.sub64 (.var .zero) (.var (.succ (.succ (.succ (.succ (.zero)))))))) <|
  .let_ "E2" ((.add64 (.var (.succ (.succ (.zero)))) (.var .zero))) <|
  .let_ "L2" ((.add64 (.sub64 (.var (.succ (.succ (.succ (.zero))))) (.var .zero)) (.var (.succ (.zero))))) <|
  (.tcons (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))))))))))))))))))))))))))))))))))))))))))))) (.var (.succ (.zero))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))))))))))) (.tcons (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))))))))))))))))))))))))))))))))))))))))))))) (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))))))) .tnil))

theorem expoIR_eval (f : Bool) (T : Tabs) (v_a : Var Γ .f64) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_x : Var Γ .f64) (v_xN : Var Γ .f64) (v_off : Var Γ .u64) (v_sm : Var Γ .bool) (ρ : Env Γ) :
    (expoIR f T v_a v_A v_ia v_x v_xN v_off v_sm).evalP rwPool ρ = expoT f T (ρ.get v_a) (ρ.get v_A) (ρ.get v_ia) (ρ.get v_x) (ρ.get v_xN) (ρ.get v_off) (ρ.get v_sm) := by
  unfold expoIR expoT
  refine noteF ?_
  refine noteF ?_
  refine letF (by rfl) fun q => ?_
  refine letF (by rfl) fun t => ?_
  refine letF (by rfl) fun k => ?_
  refine letF (by rfl) fun kd => ?_
  refine letF (by rfl) fun xs => ?_
  refine letF (by rfl) fun j => ?_
  refine noteF ?_
  refine letF (by rfl) fun iv => ?_
  refine letF (by rfl) fun th => ?_
  refine letF (by rfl) fun tl => ?_
  refine letF (by rfl) fun ci => ?_
  refine letF (by rfl) fun d => ?_
  refine letF (by rfl) fun dh => ?_
  refine letF (by simp only [residV_eval, Env.get]) fun rd_ => ?_
  refine letF (by rfl) fun dl => ?_
  refine unpF (by simp only [slIR_evalF, List.map_cons, Src.val, List.map_nil, Env.get]) fun rh rl => ?_
  refine noteF ?_
  refine unpF (by simp only [slIR_evalF, List.map_cons, Src.val, List.map_nil, Env.get]) fun zh zl => ?_
  refine noteF ?_
  refine letF (by rfl) fun mxs => ?_
  refine unpF (by simp only [t2sV_evalP, Env.get]) fun eh el => ?_
  refine letF (by rfl) fun fh => ?_
  refine letF (by simp only [residV_eval, Env.get]) fun rf => ?_
  refine letF (by rfl) fun fl => ?_
  refine letF (by rfl) fun Kh => ?_
  refine letF (by rfl) fun Kl => ?_
  refine unpF (by simp only [slIR_evalF, List.map_cons, Src.val, List.map_nil, Env.get]) fun s o => ?_
  refine letF (by rfl) fun h => ?_
  refine letF (by simp only [Exp.evalP, mulEIR_eval, Env.get]) fun m => ?_
  refine letF (by rfl) fun E1 => ?_
  refine letF (by rfl) fun L1 => ?_
  refine noteF ?_
  refine letF (by rfl) fun mone => ?_
  refine unpF (by simp only [t2sV_evalP, Env.get]) fun gh gl => ?_
  refine letF (by rfl) fun ms => ?_
  refine unpF (by simp only [t2sV_evalP, Env.get]) fun l1 l0 => ?_
  refine letF (by rfl) fun l2 => ?_
  refine letF (by rfl) fun L => ?_
  refine letF (by simp only [Exp.evalP, mulEIR_eval, Env.get]) fun M => ?_
  refine letF (by rfl) fun X => ?_
  refine letF (by rfl) fun mL => ?_
  refine unpF (by simp only [t2sV_evalP, Env.get]) fun d1 d2 => ?_
  refine letF (by rfl) fun r => ?_
  refine letF (by rfl) fun E2 => ?_
  refine letF (by rfl) fun L2 => ?_
  rfl

/-- The series (`serF`), and `1 + m` for `a < 1`. -/
def serT (f : Bool) (T : Tabs) (a : Binary64) (A : Binary64) (ia : Binary64) (sa : Binary64) (x : Binary64) (r : BitVec 32) (sm : Bool) : Binary64 × Binary64 × Binary64 × Binary64 × Unit :=
  bnd (T.fR.getD (r.toNat % T.fR.length) 0) fun fr =>
  bnd ((fr * (112#32)) + (1374#32)) fun oA =>
  bnd (fr * (79#32)) fun oB =>
  bnd (rd T.B (oB + (73#32))) fun q0 =>
  bnd (rd T.B (oB + (74#32))) fun q1 =>
  bnd (rd T.B (oB + (75#32))) fun q2 =>
  bnd (rd T.B (oB + (76#32))) fun q3 =>
  bnd (rd T.B (oB + (77#32))) fun sg =>
  bnd (rd T.B (oB + (78#32))) fun ta =>
  bnd ((ma f q0 x (q1 * A)) / (ma f q2 x (q3 * A))) fun y =>
  bnd (if sm = true then a else ia) fun w =>
  bnd (ma f sg w ta) fun s =>
  bnd ((slF (foV f) 10 0 (s :: y :: fVal T oA oB))).1 fun Sh =>
  bnd ((slF (foV f) 10 0 (s :: y :: fVal T oA oB))).2.1 fun Sl =>
  bnd ((gpairT f A ia sa)).1 fun gh =>
  bnd ((gpairT f A ia sa)).2.1 fun gl =>
  bnd (if sm = true then a else gh) fun nh =>
  bnd (if sm = true then (d64 0) else gl) fun nl =>
  bnd ((pMulP f Sh Sl nh nl)).1 fun mh =>
  bnd ((pMulP f Sh Sl nh nl)).2.1 fun ml =>
  bnd ((d64 4607182418800017408) + mh) fun p1 =>
  bnd ((mh - (p1 - (d64 4607182418800017408))) + ml) fun p2 =>
  ((if sm = true then p1 else mh), (if sm = true then p2 else ml), mh, ml, ())

@[inherit_doc serT]
def serIR (f : Bool) (T : Tabs) (v_a : Var Γ .f64) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_sa : Var Γ .f64) (v_x : Var Γ .f64) (v_r : Var Γ .u32) (v_sm : Var Γ .bool) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "P, but for the factor exp(-W): the series by a polynomial in y (of x/A) and s (of 1/A), over sqrt(A); a*H(a, x) for a < 1, x <= 1.") <|
  .let_ "fr" ((.table "" T.fR (.var v_r))) <|
  .let_ "oA" ((.iadd (.imul (.var .zero) (.word 112#32)) (.word 1374#32))) <|
  .let_ "oB" ((.imul (.var (.succ (.zero))) (.word 79#32))) <|
  .let_ "q0" ((.ofBits64 (.table "" T.B (.iadd (.var .zero) (.word 73#32))))) <|
  .let_ "q1" ((.ofBits64 (.table "" T.B (.iadd (.var (.succ (.zero))) (.word 74#32))))) <|
  .let_ "q2" ((.ofBits64 (.table "" T.B (.iadd (.var (.succ (.succ (.zero)))) (.word 75#32))))) <|
  .let_ "q3" ((.ofBits64 (.table "" T.B (.iadd (.var (.succ (.succ (.succ (.zero))))) (.word 76#32))))) <|
  .let_ "sg" ((.ofBits64 (.table "" T.B (.iadd (.var (.succ (.succ (.succ (.succ (.zero)))))) (.word 77#32))))) <|
  .let_ "ta" ((.ofBits64 (.table "" T.B (.iadd (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.word 78#32))))) <|
  .let_ "y" ((.div64 (maIR f (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.zero)))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))))) (maIR f (.var (.succ (.succ (.succ (.zero))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))))) (.mul64 (.var (.succ (.succ (.zero)))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))))))) <|
  .let_ "w" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia)))))))))))))) <|
  .let_ "s" ((maIR f (.var (.succ (.succ (.succ (.zero))))) (.var .zero) (.var (.succ (.succ (.zero)))))) <|
  unp2 ["Sh", "Sl"] (slIR (foV f) 10 0 (.va .zero :: .va (.succ (.succ (.zero))) :: fSrc T (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))) <|
  unp2 ["gh", "gl"] ((gpairIR f (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia))))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sa))))))))))))))))) <|
  .let_ "nh" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a)))))))))))))))))) (.var (.succ (.zero))))) <|
  .let_ "nl" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm))))))))))))))))))) (.f64 0) (.var (.succ (.zero))))) <|
  unp2 ["mh", "ml"] ((pMulV f (.succ (.succ (.succ (.succ (.succ (.zero)))))) (.succ (.succ (.succ (.succ (.zero))))) (.succ (.zero)) .zero)) <|
  .let_ "p1" ((.add64 (.f64 4607182418800017408) (.var (.succ (.zero))))) <|
  .let_ "p2" ((.add64 (.sub64 (.var (.succ (.succ (.zero)))) (.sub64 (.var .zero) (.f64 4607182418800017408))) (.var (.succ (.zero))))) <|
  (.tcons (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))))))))))))))))))) (.var (.succ (.zero))) (.var (.succ (.succ (.succ (.zero)))))) (.tcons (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))))))))))))))))))) (.var .zero) (.var (.succ (.succ (.zero))))) (.tcons (.var (.succ (.succ (.succ (.zero))))) (.tcons (.var (.succ (.succ (.zero)))) .tnil))))

theorem serIR_eval (f : Bool) (T : Tabs) (v_a : Var Γ .f64) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_sa : Var Γ .f64) (v_x : Var Γ .f64) (v_r : Var Γ .u32) (v_sm : Var Γ .bool) (ρ : Env Γ) :
    (serIR f T v_a v_A v_ia v_sa v_x v_r v_sm).evalP rwPool ρ = serT f T (ρ.get v_a) (ρ.get v_A) (ρ.get v_ia) (ρ.get v_sa) (ρ.get v_x) (ρ.get v_r) (ρ.get v_sm) := by
  unfold serIR serT
  refine noteF ?_
  refine letF (by rfl) fun fr => ?_
  refine letF (by rfl) fun oA => ?_
  refine letF (by rfl) fun oB => ?_
  refine letF (by rfl) fun q0 => ?_
  refine letF (by rfl) fun q1 => ?_
  refine letF (by rfl) fun q2 => ?_
  refine letF (by rfl) fun q3 => ?_
  refine letF (by rfl) fun sg => ?_
  refine letF (by rfl) fun ta => ?_
  refine letF (by simp only [Exp.evalP, maIR_evalP, Env.get]) fun y => ?_
  refine letF (by rfl) fun w => ?_
  refine letF (by simp only [Exp.evalP, maIR_evalP, Env.get]) fun s => ?_
  refine unpF (by simp only [slIR_evalF, List.map_cons, Src.val, fSrc_val, Env.get]) fun Sh Sl => ?_
  refine unpF (by simp only [gpairIR_eval, Env.get]) fun gh gl => ?_
  refine letF (by rfl) fun nh => ?_
  refine letF (by rfl) fun nl => ?_
  refine unpF (by simp only [pMulV_eval, Env.get]) fun mh ml => ?_
  refine letF (by rfl) fun p1 => ?_
  refine letF (by rfl) fun p2 => ?_
  rfl

/-- The fraction (`fracF`). -/
def fracT (f : Bool) (T : Tabs) (a : Binary64) (A : Binary64) (ia : Binary64) (sa : Binary64) (x : Binary64) (r : BitVec 32) (sm : Bool) : Binary64 × Binary64 × Binary64 × Binary64 × Unit :=
  bnd ((T.cR.getD (r.toNat % T.cR.length) 0) * (229#32)) fun oC =>
  bnd (rd T.A (oC + (223#32))) fun q0 =>
  bnd (rd T.A (oC + (224#32))) fun q1 =>
  bnd (rd T.A (oC + (225#32))) fun q2 =>
  bnd (rd T.A (oC + (226#32))) fun q3 =>
  bnd (rd T.A (oC + (227#32))) fun sg =>
  bnd (rd T.A (oC + (228#32))) fun ta =>
  bnd ((ma f q0 x (q1 * A)) / (ma f q2 x (q3 * A))) fun y =>
  bnd (if sm = true then a else ia) fun w =>
  bnd (ma f sg w ta) fun s =>
  bnd ((slF (coV f) 6 0 (s :: y :: cVal T oC))).1 fun Sh =>
  bnd ((slF (coV f) 6 0 (s :: y :: cVal T oC))).2.1 fun Sl =>
  bnd ((d64 4607182418800017408) / x) fun ix =>
  bnd (if sm = true then a else sa) fun n =>
  bnd (n * ix) fun h =>
  bnd (resid f h x n) fun rh =>
  bnd (resid f sa sa A) fun rs =>
  bnd (rh + (sa * ((rs * ia) * (d64 4602678819172646912)))) fun l =>
  bnd ((if sm = true then rh else l) * ix) fun ll =>
  bnd ((pMulP f Sh Sl h ll)).1 fun mh =>
  bnd ((pMulP f Sh Sl h ll)).2.1 fun ml =>
  bnd (d64 0) fun z =>
  (mh, ml, z, z, ())

@[inherit_doc fracT]
def fracIR (f : Bool) (T : Tabs) (v_a : Var Γ .f64) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_sa : Var Γ .f64) (v_x : Var Γ .f64) (v_r : Var Γ .u32) (v_sm : Var Γ .bool) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "Q, but for exp(-W): the continued fraction by a polynomial in y (of A/x) and s (of 1/A), times sqrt(A)/x, or a/x for a < 1.") <|
  .let_ "oC" ((.imul (.table "" T.cR (.var v_r)) (.word 229#32))) <|
  .let_ "q0" ((.ofBits64 (.table "" T.A (.iadd (.var .zero) (.word 223#32))))) <|
  .let_ "q1" ((.ofBits64 (.table "" T.A (.iadd (.var (.succ (.zero))) (.word 224#32))))) <|
  .let_ "q2" ((.ofBits64 (.table "" T.A (.iadd (.var (.succ (.succ (.zero)))) (.word 225#32))))) <|
  .let_ "q3" ((.ofBits64 (.table "" T.A (.iadd (.var (.succ (.succ (.succ (.zero))))) (.word 226#32))))) <|
  .let_ "sg" ((.ofBits64 (.table "" T.A (.iadd (.var (.succ (.succ (.succ (.succ (.zero)))))) (.word 227#32))))) <|
  .let_ "ta" ((.ofBits64 (.table "" T.A (.iadd (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.word 228#32))))) <|
  .let_ "y" ((.div64 (maIR f (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.zero)))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))) (maIR f (.var (.succ (.succ (.succ (.zero))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))) (.mul64 (.var (.succ (.succ (.zero)))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))))) <|
  .let_ "w" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia)))))))))))) <|
  .let_ "s" ((maIR f (.var (.succ (.succ (.succ (.zero))))) (.var .zero) (.var (.succ (.succ (.zero)))))) <|
  unp2 ["Sh", "Sl"] (slIR (coV f) 6 0 (.va .zero :: .va (.succ (.succ (.zero))) :: cSrc T (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))) <|
  .let_ "ix" ((.div64 (.f64 4607182418800017408) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x)))))))))))))))) <|
  .let_ "n" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm))))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a))))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sa))))))))))))))))) <|
  .let_ "h" ((.mul64 (.var .zero) (.var (.succ (.zero))))) <|
  .let_ "rh" ((residV f .zero (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x)))))))))))))))) (.succ (.zero)))) <|
  .let_ "rs" ((residV f (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sa))))))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sa))))))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))))))))))) <|
  .let_ "l" ((.add64 (.var (.succ (.zero))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sa))))))))))))))))))) (.mul64 (.mul64 (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia)))))))))))))))))))) (.f64 4602678819172646912))))) <|
  .let_ "ll" ((.mul64 (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))))))))))))))) (.var (.succ (.succ (.zero)))) (.var .zero)) (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))))) <|
  unp2 ["mh", "ml"] ((pMulV f (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.succ (.succ (.succ (.succ (.zero))))) .zero)) <|
  .let_ "z" ((.f64 0)) <|
  (.tcons (.var (.succ (.succ (.zero)))) (.tcons (.var (.succ (.zero))) (.tcons (.var .zero) (.tcons (.var .zero) .tnil))))

theorem fracIR_eval (f : Bool) (T : Tabs) (v_a : Var Γ .f64) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_sa : Var Γ .f64) (v_x : Var Γ .f64) (v_r : Var Γ .u32) (v_sm : Var Γ .bool) (ρ : Env Γ) :
    (fracIR f T v_a v_A v_ia v_sa v_x v_r v_sm).evalP rwPool ρ = fracT f T (ρ.get v_a) (ρ.get v_A) (ρ.get v_ia) (ρ.get v_sa) (ρ.get v_x) (ρ.get v_r) (ρ.get v_sm) := by
  unfold fracIR fracT
  refine noteF ?_
  refine letF (by rfl) fun oC => ?_
  refine letF (by rfl) fun q0 => ?_
  refine letF (by rfl) fun q1 => ?_
  refine letF (by rfl) fun q2 => ?_
  refine letF (by rfl) fun q3 => ?_
  refine letF (by rfl) fun sg => ?_
  refine letF (by rfl) fun ta => ?_
  refine letF (by simp only [Exp.evalP, maIR_evalP, Env.get]) fun y => ?_
  refine letF (by rfl) fun w => ?_
  refine letF (by simp only [Exp.evalP, maIR_evalP, Env.get]) fun s => ?_
  refine unpF (by simp only [slIR_evalF, List.map_cons, Src.val, cSrc_val, Env.get]) fun Sh Sl => ?_
  refine letF (by rfl) fun ix => ?_
  refine letF (by rfl) fun n => ?_
  refine letF (by rfl) fun h => ?_
  refine letF (by simp only [residV_eval, Env.get]) fun rh => ?_
  refine letF (by simp only [residV_eval, Env.get]) fun rs => ?_
  refine letF (by rfl) fun l => ?_
  refine letF (by rfl) fun ll => ?_
  refine unpF (by simp only [pMulV_eval, Env.get]) fun mh ml => ?_
  refine letF (by rfl) fun z => ?_
  rfl

/-- Temme's form (`temF`). -/
def temT (f : Bool) (T : Tabs) (A : Binary64) (ia : Binary64) (sa : Binary64) (x : Binary64) (E : Binary64) (El : Binary64) (r : BitVec 32) (gt : Bool) : Binary64 × Binary64 × Binary64 × Binary64 × Unit :=
  bnd (T.cR.getD (r.toNat % T.cR.length) 0) fun cr =>
  bnd ((cr * (137#32)) + (474#32)) fun oB =>
  bnd (cr * (54#32)) fun oC =>
  bnd (rd T.C (oC + (52#32))) fun sg_ =>
  bnd (rd T.C (oC + (53#32))) fun ta =>
  bnd (ma f sg_ ia ta) fun s =>
  bnd ((if (decide (r.toNat < (4#32).toNat)) = true then (d64 4606056518893174784) else (d64 4607182418800017408)) - ((A + A) / (x + A))) fun y =>
  bnd ((slF (toV f) 4 0 (s :: y :: tVal T oB oC))).1 fun Sh =>
  bnd ((slF (toV f) 4 0 (s :: y :: tVal T oB oC))).2.1 fun Sl =>
  bnd ((gpairT f A ia sa)).1 fun gh =>
  bnd ((gpairT f A ia sa)).2.1 fun gl =>
  bnd (ExecFloat.Binary.sqrt E) fun z =>
  bnd (resid f z z E) fun rz =>
  bnd (((rz + El) * (d64 4602678819172646912)) / z) fun z1 =>
  bnd (if (decide ((d64 0) < E)) = true then z1 else (d64 0)) fun zl =>
  bnd (d64 4613937818241073152) fun c3 =>
  bnd ((t2sP c3 z)).1 fun dn =>
  bnd ((t2sP c3 z)).2.1 fun d0 =>
  bnd (d0 + zl) fun dl =>
  bnd (d64 4607182418800017408) fun one =>
  bnd (one / dn) fun v =>
  bnd (resid f v dn one) fun rv =>
  bnd ((rv - (v * dl)) * v) fun ve =>
  bnd (ma f (d64 4627448617123184639) v (d64 4843621399236968448)) fun kn =>
  bnd (kn - (d64 4843621399236968448)) fun n =>
  bnd ((vT0 f v n) - ((d64 4618441417868443648) * ve)) fun te =>
  bnd (((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kn)) &&& (0x7#64)).setWidth 32) * (13#32)) + (408#32)) fun oE =>
  bnd ((slF (if f then eosF else eosN) 2 0 (te :: eVal T oE))).1 fun qh =>
  bnd ((slF (if f then eosF else eosN) 2 0 (te :: eVal T oE))).2.1 fun ql =>
  bnd ((pMulP f qh ql v ve)).1 fun mh =>
  bnd ((pMulP f qh ql v ve)).2.1 fun ml =>
  bnd ((pMulP f Sh Sl gh gl)).1 fun wh =>
  bnd ((pMulP f Sh Sl gh gl)).2.1 fun wl =>
  bnd (if gt = true then one else (d64 13830554455654793216)) fun sg =>
  bnd (wh * sg) fun ws =>
  bnd ((t2sP mh ws)).1 fun f1 =>
  bnd ((t2sP mh ws)).2.1 fun f2 =>
  bnd (d64 0) fun zz =>
  (f1, ((f2 + ml) + (wl * sg)), zz, zz, ())

@[inherit_doc temT]
def temIR (f : Bool) (T : Tabs) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_sa : Var Γ .f64) (v_x : Var Γ .f64) (v_E : Var Γ .f64) (v_El : Var Γ .f64) (v_r : Var Γ .u32) (v_gt : Var Γ .bool) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "Near x = A, P or Q, but for exp(-W): Temme's form erfcx(z)/2 +- S/sqrt(A), z = sqrt(W); S a polynomial in y and s.") <|
  .let_ "cr" ((.table "" T.cR (.var v_r))) <|
  .let_ "oB" ((.iadd (.imul (.var .zero) (.word 137#32)) (.word 474#32))) <|
  .let_ "oC" ((.imul (.var (.succ (.zero))) (.word 54#32))) <|
  .let_ "sg_" ((.ofBits64 (.table "" T.C (.iadd (.var .zero) (.word 52#32))))) <|
  .let_ "ta" ((.ofBits64 (.table "" T.C (.iadd (.var (.succ (.zero))) (.word 53#32))))) <|
  .let_ "s" ((maIR f (.var (.succ (.zero))) (.var (.succ (.succ (.succ (.succ (.succ (v_ia))))))) (.var .zero))) <|
  .let_ "y" ((.sub64 (.ite (.ult (.var (.succ (.succ (.succ (.succ (.succ (.succ (v_r)))))))) (.word 4#32)) (.f64 4606056518893174784) (.f64 4607182418800017408)) (.div64 (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (v_A)))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))) (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (v_x)))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (v_A)))))))))))) <|
  unp2 ["Sh", "Sl"] (slIR (toV f) 4 0 (.va (.succ (.zero)) :: .va .zero :: tSrc T (.succ (.succ (.succ (.succ (.succ (.zero)))))) (.succ (.succ (.succ (.succ (.zero))))))) <|
  unp2 ["gh", "gl"] ((gpairIR f (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A)))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia)))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sa)))))))))))) <|
  .let_ "z" ((.sqrt64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))))))))) <|
  .let_ "rz" ((residV f .zero .zero (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))))))))) <|
  .let_ "z1" ((.div64 (.mul64 (.add64 (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_El)))))))))))))))) (.f64 4602678819172646912)) (.var (.succ (.zero))))) <|
  .let_ "zl" ((.ite (.lt64 (.f64 0) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))))))))))) (.var .zero) (.f64 0))) <|
  .note (.rem "erfcx(z)/2 = v*(a polynomial in v = 1/(3 + z)), one of 8 rows.") <|
  .let_ "c3" ((.f64 4613937818241073152)) <|
  unp2 ["dn", "d0"] ((Beta.F64.t2sV .zero (.succ (.succ (.succ (.succ (.zero))))))) <|
  .let_ "dl" ((.add64 (.var .zero) (.var (.succ (.succ (.succ (.zero))))))) <|
  .let_ "one" ((.f64 4607182418800017408)) <|
  .let_ "v" ((.div64 (.var .zero) (.var (.succ (.succ (.succ (.zero))))))) <|
  .let_ "rv" ((residV f .zero (.succ (.succ (.succ (.succ (.zero))))) (.succ (.zero)))) <|
  .let_ "ve" ((.mul64 (.sub64 (.var .zero) (.mul64 (.var (.succ (.zero))) (.var (.succ (.succ (.succ (.zero))))))) (.var (.succ (.zero))))) <|
  .let_ "kn" ((maIR f (.f64 4627448617123184639) (.var (.succ (.succ (.zero)))) (.f64 4843621399236968448))) <|
  .let_ "n" ((.sub64 (.var .zero) (.f64 4843621399236968448))) <|
  .let_ "te" ((.sub64 (vT0IR f (.var (.succ (.succ (.succ (.succ (.zero)))))) (.var .zero)) (.mul64 (.f64 4618441417868443648) (.var (.succ (.succ (.zero))))))) <|
  .let_ "oE" ((.iadd (.imul (.trunc (.and (.bits64 (.var (.succ (.succ (.zero))))) (.word 0x7#64))) (.word 13#32)) (.word 408#32))) <|
  unp2 ["qh", "ql"] (slIR (if f then eosF else eosN) 2 0 (.va (.succ .zero) :: eSrc T .zero)) <|
  unp2 ["mh", "ml"] ((pMulV f (.succ (.zero)) .zero (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) <|
  unp2 ["wh", "wl"] ((pMulV f (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))))))))))) <|
  .let_ "sg" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_gt))))))))))))))))))))))))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))) (.f64 13830554455654793216))) <|
  .let_ "ws" ((.mul64 (.var (.succ (.succ (.zero)))) (.var .zero))) <|
  unp2 ["f1", "f2"] ((Beta.F64.t2sV (.succ (.succ (.succ (.succ (.succ (.zero)))))) .zero)) <|
  .let_ "zz" ((.f64 0)) <|
  (.tcons (.var (.succ (.succ (.zero)))) (.tcons (.add64 (.add64 (.var (.succ (.zero))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.var (.succ (.succ (.succ (.succ (.zero)))))))) (.tcons (.var .zero) (.tcons (.var .zero) .tnil))))

theorem temIR_eval (f : Bool) (T : Tabs) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_sa : Var Γ .f64) (v_x : Var Γ .f64) (v_E : Var Γ .f64) (v_El : Var Γ .f64) (v_r : Var Γ .u32) (v_gt : Var Γ .bool) (ρ : Env Γ) :
    (temIR f T v_A v_ia v_sa v_x v_E v_El v_r v_gt).evalP rwPool ρ = temT f T (ρ.get v_A) (ρ.get v_ia) (ρ.get v_sa) (ρ.get v_x) (ρ.get v_E) (ρ.get v_El) (ρ.get v_r) (ρ.get v_gt) := by
  unfold temIR temT
  refine noteF ?_
  refine letF (by rfl) fun cr => ?_
  refine letF (by rfl) fun oB => ?_
  refine letF (by rfl) fun oC => ?_
  refine letF (by rfl) fun sg_ => ?_
  refine letF (by rfl) fun ta => ?_
  refine letF (by simp only [Exp.evalP, maIR_evalP, Env.get]) fun s => ?_
  refine letF (by rfl) fun y => ?_
  refine unpF (by simp only [slIR_evalF, List.map_cons, Src.val, tSrc_val, Env.get]) fun Sh Sl => ?_
  refine unpF (by simp only [gpairIR_eval, Env.get]) fun gh gl => ?_
  refine letF (by rfl) fun z => ?_
  refine letF (by simp only [residV_eval, Env.get]) fun rz => ?_
  refine letF (by rfl) fun z1 => ?_
  refine letF (by rfl) fun zl => ?_
  refine noteF ?_
  refine letF (by rfl) fun c3 => ?_
  refine unpF (by simp only [t2sV_evalP, Env.get]) fun dn d0 => ?_
  refine letF (by rfl) fun dl => ?_
  refine letF (by rfl) fun one => ?_
  refine letF (by rfl) fun v => ?_
  refine letF (by simp only [residV_eval, Env.get]) fun rv => ?_
  refine letF (by rfl) fun ve => ?_
  refine letF (by simp only [Exp.evalP, maIR_evalP, Env.get]) fun kn => ?_
  refine letF (by rfl) fun n => ?_
  refine letF (by simp only [Exp.evalP, vT0IR_eval, Env.get]) fun te => ?_
  refine letF (by rfl) fun oE => ?_
  refine unpF (by simp only [slIR_evalF, List.map_cons, Src.val, eSrc_val, Env.get]) fun qh ql => ?_
  refine unpF (by simp only [pMulV_eval, Env.get]) fun mh ml => ?_
  refine unpF (by simp only [pMulV_eval, Env.get]) fun wh wl => ?_
  refine letF (by rfl) fun sg => ?_
  refine letF (by rfl) fun ws => ?_
  refine unpF (by simp only [t2sV_evalP, Env.get]) fun f1 f2 => ?_
  refine letF (by rfl) fun zz => ?_
  rfl

/-- `Q` for `a < 1`, `x ≤ 1`, `W < 1` (`qH`). -/
def qhT  (E : Binary64) (El : Binary64) (t : Binary64) (fl : Binary64) (sb : BitVec 64) (m1 : Binary64) (m2 : Binary64) : Binary64 :=
  bnd (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 4607182418800017408))) + ((sb >>> 12) <<< 52))).toNat : Binary64) fun q =>
  bnd (t * q) fun T0 =>
  bnd ((fl + (t * (-El))) * q) fun f0 =>
  bnd (d64 4607182418800017408) fun one =>
  bnd (-T0) fun mT =>
  bnd ((t2sP one mT)).1 fun dh =>
  bnd ((t2sP one mT)).2.1 fun dl =>
  bnd (((E * E) * ((d64 4602678819172646912) - (E * ((d64 4595172819793696085) - (E * ((d64 4586165620538955093) - (E * ((d64 4575957461383581969) - (E * (d64 4564047942368979991)))))))))) - El) fun u =>
  bnd (decide (E < (d64 4571153621781053440))) fun sl =>
  bnd (u - E) fun uE =>
  bnd (d64 0) fun zr =>
  bnd (if sl = true then one else T0) fun T =>
  bnd (if sl = true then uE else f0) fun g =>
  bnd (if sl = true then u else f0) fun ff =>
  bnd (if sl = true then E else dh) fun hh =>
  bnd (if sl = true then zr else dl) fun ll =>
  bnd (-(T * m1)) fun mp =>
  bnd ((t2sP hh mp)).1 fun z1 =>
  bnd ((t2sP hh mp)).2.1 fun z2 =>
  (z1 + ((z2 + ll) - (((T * m2) + (g * m1)) + ff)))

@[inherit_doc qhT]
def qhIR  (v_E : Var Γ .f64) (v_El : Var Γ .f64) (v_t : Var Γ .f64) (v_fl : Var Γ .f64) (v_sb : Var Γ .u64) (v_m1 : Var Γ .f64) (v_m2 : Var Γ .f64) : Exp Γ .f64 :=
  .note (.rem "Q = 1 - exp(-W)*(1 + m) for a < 1, x <= 1 and W < 1, with 1 - exp(-W) by its series for W < 2^-8.") <|
  .let_ "q" ((.ofBits64 (.iadd (.bits64 (.f64 4607182418800017408)) (.shl (.shr (.var v_sb) 12) 52)))) <|
  .let_ "T0" ((.mul64 (.var (.succ (v_t))) (.var .zero))) <|
  .let_ "f0" ((.mul64 (.add64 (.var (.succ (.succ (v_fl)))) (.mul64 (.var (.succ (.succ (v_t)))) (.neg64 (.var (.succ (.succ (v_El))))))) (.var (.succ (.zero))))) <|
  .let_ "one" ((.f64 4607182418800017408)) <|
  .let_ "mT" ((.neg64 (.var (.succ (.succ (.zero)))))) <|
  unp2 ["dh", "dl"] ((Beta.F64.t2sV (.succ (.zero)) .zero)) <|
  .let_ "u" ((.sub64 (.mul64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E)))))))))) (.sub64 (.f64 4602678819172646912) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))) (.sub64 (.f64 4595172819793696085) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))) (.sub64 (.f64 4586165620538955093) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))) (.sub64 (.f64 4575957461383581969) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))) (.f64 4564047942368979991)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_El))))))))))) <|
  .let_ "sl" ((.lt64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E)))))))))) (.f64 4571153621781053440))) <|
  .let_ "uE" ((.sub64 (.var (.succ (.zero))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))))))) <|
  .let_ "zr" ((.f64 0)) <|
  .let_ "T" ((.ite (.var (.succ (.succ (.zero)))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))) <|
  .let_ "g" ((.ite (.var (.succ (.succ (.succ (.zero))))) (.var (.succ (.succ (.zero)))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))) <|
  .let_ "ff" ((.ite (.var (.succ (.succ (.succ (.succ (.zero)))))) (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))))) <|
  .let_ "hh" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E)))))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))) <|
  .let_ "ll" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.var (.succ (.succ (.succ (.succ (.zero)))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))) <|
  .let_ "mp" ((.neg64 (.mul64 (.var (.succ (.succ (.succ (.succ (.zero)))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_m1))))))))))))))))))))) <|
  unp2 ["z1", "z2"] ((Beta.F64.t2sV (.succ (.succ (.zero))) .zero)) <|
  (.add64 (.var (.succ (.zero))) (.sub64 (.add64 (.var .zero) (.var (.succ (.succ (.succ (.zero)))))) (.add64 (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_m2)))))))))))))))))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_m1))))))))))))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))))))

theorem qhIR_eval  (v_E : Var Γ .f64) (v_El : Var Γ .f64) (v_t : Var Γ .f64) (v_fl : Var Γ .f64) (v_sb : Var Γ .u64) (v_m1 : Var Γ .f64) (v_m2 : Var Γ .f64) (ρ : Env Γ) :
    (qhIR v_E v_El v_t v_fl v_sb v_m1 v_m2).evalP rwPool ρ = qhT (ρ.get v_E) (ρ.get v_El) (ρ.get v_t) (ρ.get v_fl) (ρ.get v_sb) (ρ.get v_m1) (ρ.get v_m2) := by
  unfold qhIR qhT
  refine noteF ?_
  refine letF (by rfl) fun q => ?_
  refine letF (by rfl) fun T0 => ?_
  refine letF (by rfl) fun f0 => ?_
  refine letF (by rfl) fun one => ?_
  refine letF (by rfl) fun mT => ?_
  refine unpF (by simp only [t2sV_evalP, Env.get]) fun dh dl => ?_
  refine letF (by rfl) fun u => ?_
  refine letF (by rfl) fun sl => ?_
  refine letF (by rfl) fun uE => ?_
  refine letF (by rfl) fun zr => ?_
  refine letF (by rfl) fun T => ?_
  refine letF (by rfl) fun g => ?_
  refine letF (by rfl) fun ff => ?_
  refine letF (by rfl) fun hh => ?_
  refine letF (by rfl) fun ll => ?_
  refine letF (by rfl) fun mp => ?_
  refine unpF (by simp only [t2sV_evalP, Env.get]) fun z1 z2 => ?_
  rfl

end Mathri.Special.GammaInc.F64
