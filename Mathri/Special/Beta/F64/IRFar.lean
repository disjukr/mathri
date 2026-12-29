/-
`farV` of the binary64 `beta` and `lbeta` (docs/beta64.md) as a MathriIR program, with its value, with FMA (`f`) or without.
-/
module

public import Mathri.Special.Beta.F64.IRPart

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.Digamma.F64 Mathri.Pow.F64.Dd FloatLib.Floats

variable {Γ : List Ty}

/-! ## The far pair -/

/-- `quoR`. -/
def quoRV (f : Bool) (q n d : Var Γ .f64) : Exp Γ .f64 := .let_ "q" (.var q) (quoRIR f n d)
theorem quoRV_eval (f : Bool) (q n d : Var Γ .f64) (ρ : Env Γ) :
    (quoRV f q n d).evalP rwPool ρ = quoR f (ρ.get q) (ρ.get n) (ρ.get d) := quoRIR_eval f n d _ _ _

/-- `serF`. -/
def serV (f : Bool) (r : Var Γ .f64) : Exp Γ .f64 := .let_ "rho" (.var r) (serFIR f)
theorem serV_eval (f : Bool) (r : Var Γ .f64) (ρ : Env Γ) : (serV f r).evalP rwPool ρ = serF f (ρ.get r) := serFIR_eval f _ _ _

/-- `muF`. -/
def muBody (f : Bool) : Exp [.f64] .f64 :=
  .note (.rem "Stirling's correction, log Gamma(x) - (x - 1/2)*log x + x - log(2*pi)/2, of q = 1/x.") (muFIR f)
def muCall (f : Bool) (q : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["q"]) (nmB f "beta_stirling") .hot (muBody f) (.tcons q .tnil)
theorem muCall_eval (f : Bool) (q : Exp Γ .f64) (ρ : Env Γ) : (muCall f q).evalP rwPool ρ = muF f (q.evalP rwPool ρ) := muFIR_eval f _ _ _

theorem maV_eval (f : Bool) (x y z : Exp Γ .f64) (ρ : Env Γ) :
    (maIR f x y z).evalP rwPool ρ = ma f (x.evalP rwPool ρ) (y.evalP rwPool ρ) (z.evalP rwPool ρ) := by cases f <;> rfl

attribute [local irreducible] rowCallB t2sV addPV subPV t2s addP rowP g1D negP quoRV serV muCall lnCall kMulV addDV mulDV serF muF quoR lnF kMul addD mulD

/-- `tser`, on `[r, y, x]`. -/
def tserIR (f : Bool) (w : ℕ) : Exp [.f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "b/a <= 5/256: b + (a - h)*log(a/(a + b)) = b*r/2 + r*(1 - r/2 + r^2*F)*h - b*r^2*F, r = b/a, h = 1/2 or 0,\nF the series of log(1 + r) from its third term, divided by r^3.") <|
  .let_ "t" (.mul64 (v# 1) (v# 0)) <|
  -- [t, r, y, x]
  .let_ "rr" (quoRV f (.succ .zero) (.succ (.succ .zero)) (.succ (.succ (.succ .zero)))) <|
  -- [rr, t, r, y, x]
  .let_ "tl" (.add64 (mulEIR f (v# 3) (v# 2) (v# 1)) (.mul64 (v# 3) (.div64 (v# 0) (v# 4)))) <|
  .let_ "F" (serV f (.succ (.succ (.succ .zero)))) <|
  -- [F, tl, rr, t, r, y, x]
  .let_ "G" (maIR f (.mul64 (v# 4) (v# 4)) (v# 0) (maIR f (v# 4) (.f64 wMH) (.f64 w1P))) <|
  -- [G, F, tl, rr, t, r, y, x]
  .let_ "u" (.mul64 (v# 4) (.f64 wH)) <|
  .let_ "v" (.add64 (.mul64 (v# 3) (.f64 wH)) (.sub64 (.mul64 (.mul64 (v# 6) (v# 1)) (.f64 w)) (.mul64 (.mul64 (v# 5) (v# 6)) (v# 2)))) <|
  t2sV (.succ .zero) .zero

theorem tserIR_eval (f : Bool) (w : ℕ) (x y r : Binary64) :
    (tserIR f w).evalP rwPool (.cons r (.cons y (.cons x .nil))) = ((tser f (d64 w) x y r).1, (tser f (d64 w) x y r).2, ()) := by
  unfold tserIR tser normP
  dsimp only
  simp only [Exp.evalP, quoRV_eval, serV_eval, t2sV_eval, maV_eval, mulEIR_eval, Env.get, d64]

/-- `tbig`, on `[e, s, y, x]`. -/
def tbigIR (f : Bool) (T : List (BitVec 64)) (w : ℕ) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "b + (a - h)*log(a/(a + b)): q = a/(a + b) rounded, d what it lacks, relatively.") <|
  .let_ "q" (.div64 (v# 3) (v# 1)) <|
  -- [q, e, s, y, x]
  .let_ "d" (.div64 (.sub64 (quoRV f .zero (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ .zero))) (.mul64 (v# 0) (v# 1))) (v# 4)) <|
  .unpack (names := ["Lh", "Ll"]) (lnCall f T (v# 1)) <|
  .let_ "Ld" (.add64 (v# 0) (v# 2)) <|
  -- [Ld, Ll, Lh, d, q, e, s, y, x]
  .unpack (names := ["Mh", "Ml"]) (kMulV f w (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.succ (.succ .zero)) .zero) <|
  addDV (.succ .zero) .zero (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

theorem tbigIR_eval (f : Bool) (T : List (BitVec 64)) (w : ℕ) (x y s e : Binary64) :
    (tbigIR f T w).evalP rwPool (.cons e (.cons s (.cons y (.cons x .nil)))) =
      ((tbig f T (d64 w) x y s e).1, (tbig f T (d64 w) x y s e).2, ()) := by
  unfold tbigIR tbig addLo
  simp only [Exp.evalP, quoRV_eval, lnCall_eval, kMulV_eval, addDV_eval, Env.get, Env.pushT, List.reverseAux]

/-- `corr`, on `[s, y, x]`. -/
def corrIR (f : Bool) (o : Exp Γ .bool) (x y s : Exp Γ .f64) : Exp Γ .f64 :=
  .add64 (.sub64 (muCall f (.div64 (.f64 w1P) x)) (muCall f (.div64 (.f64 w1P) s))) (.ite o (muCall f (.div64 (.f64 w1P) y)) (.f64 0))

theorem corrIR_eval (f : Bool) (o : Exp Γ .bool) (x y s : Exp Γ .f64) (ρ : Env Γ) :
    (corrIR f o x y s).evalP rwPool ρ = corr f (o.evalP rwPool ρ) (x.evalP rwPool ρ) (y.evalP rwPool ρ) (s.evalP rwPool ρ) := by
  unfold corrIR corr
  simp only [Exp.evalP, muCall_eval, d64]

/-- The words of `halfZ` and of `log(2π)/2` with `z`. -/
def hzW (z : Bool) : ℕ := if z then 0 else wH
def csW (z : Bool) : ℕ × ℕ := if z then (0, 0) else (wCSh, wCSl)

theorem hzW_eq (z : Bool) : halfZ z = d64 (hzW z) := by cases z <;> rfl
theorem csW_eq (z : Bool) : (if z then (d64 0, d64 0) else (d64 wCSh, d64 wCSl)) = (d64 (csW z).1, d64 (csW z).2) := by cases z <;> rfl

/-- `farG` for `b ≥ 16`, on `[y]`. -/
def farGIR (f : Bool) (T Td : List (BitVec 64)) (z : Bool) (y : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .ite (.lt64 (.var y) (.f64 w16))
    (.note (.rem "log Gamma(b), or log Gamma(1 + b) for b < 1.")
    <| .let_ "ob" (.lt64 (.var y) (.f64 w1P)) <|
      .unpack (names := ["h", "l", "d"]) (rowCallB f T .zero y.succ) (.tcons (v# 2) (.tcons (v# 1) .tnil)))
    (.note (.rem "log Gamma(b) but for Stirling's correction: (b - h)*log b - b + log(2*pi)/2.")
    <| .unpack (names := ["Lh", "Ll"]) (lnCall f Td (.var y)) <|
      .unpack (names := ["Mh", "Ml"]) (kMulV f (hzW z) y.succ.succ (.succ .zero) .zero) <|
      .let_ "mb" (.neg64 (.var y.succ.succ.succ.succ)) <|
      .unpack (names := ["Nh", "Nl"]) (addDV (.succ (.succ .zero)) (.succ .zero) .zero) <|
      .let_ "Ch" (.f64 (csW z).1) <| .let_ "Cl" (.f64 (csW z).2) <|
      addPV (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero)

theorem farGIR_eval (f : Bool) (T Td : List (BitVec 64)) (z : Bool) (y : Var Γ .f64) (ρ : Env Γ) :
    (farGIR f T Td z y).evalP rwPool ρ = ((farG f T Td z (ρ.get y)).1, (farG f T Td z (ρ.get y)).2, ()) := by
  unfold farGIR farG
  rw [csW_eq, hzW_eq]
  refine ite2 rfl ?_ ?_
  · simp only [Exp.evalP, rowCallB_eval, Env.get, Env.pushT, List.reverseAux, d64]; rfl
  · simp only [Exp.evalP, lnCall_eval, kMulV_eval, addDV_eval, addPV_eval, Env.get, Env.pushT, List.reverseAux, Prod.mk.eta, d64]

/-- `farT`, on `[e, s, y, x]`. -/
def farTIR (f : Bool) (Td : List (BitVec 64)) (z : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.expect (.lt64 (v# 3) (.f64 wP200)) true)
    (.let_ "r" (.div64 (v# 2) (v# 3)) <|
      .ite (.lt64 (.f64 w5h) (v# 0))
        (.call (ps := [.f64, .f64, .f64, .f64]) (params := ["a", "b", "s", "e"]) (nmB f (if z then "beta_tlog_z" else "beta_tlog")) .dontCare
          (tbigIR f Td (hzW z)) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil)))))
        (.call (ps := [.f64, .f64, .f64]) (params := ["a", "b", "r"]) (nmB f (if z then "beta_tser_z" else "beta_tser")) .dontCare
          (tserIR f (hzW z)) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 0) .tnil)))))
    (.tcons (.f64 0) (.tcons (.f64 0) .tnil))

theorem farTIR_eval (f : Bool) (Td : List (BitVec 64)) (z : Bool) (x y s e : Binary64) :
    (farTIR f Td z).evalP rwPool (.cons e (.cons s (.cons y (.cons x .nil)))) =
      ((farT f Td z x y s e).1, (farT f Td z x y s e).2, ()) := by
  unfold farTIR farT
  rw [hzW_eq]
  refine ite2 (A := if d64 w5h < y / x then tbig f Td (d64 (hzW z)) x y s e else tser f (d64 (hzW z)) x y (y / x))
    (B := (d64 0, d64 0)) rfl ?_ rfl
  refine (let1 (x := y / x) rfl).trans (ite2 (P := d64 w5h < y / x) (by simp only [Exp.evalP, Env.get, d64]) ?_ ?_)
  · exact tbigIR_eval f Td _ x y s e
  · exact tserIR_eval f _ x y _

/-- `farT` in any context. -/
def farTC (f : Bool) (Td : List (BitVec 64)) (z : Bool) (x y s e : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["a", "b", "s", "e"]) (nmB f (if z then "beta_t_z" else "beta_t")) .hot
    (farTIR f Td z) (.tcons (.var x) (.tcons (.var y) (.tcons (.var s) (.tcons (.var e) .tnil))))

theorem farTC_eval (f : Bool) (Td : List (BitVec 64)) (z : Bool) (x y s e : Var Γ .f64) (ρ : Env Γ) :
    (farTC f Td z x y s e).evalP rwPool ρ = ((farT f Td z (ρ.get x) (ρ.get y) (ρ.get s) (ρ.get e)).1,
      (farT f Td z (ρ.get x) (ρ.get y) (ρ.get s) (ρ.get e)).2, ()) := farTIR_eval f Td z _ _ _ _

/-- `sumS`. -/
def sumSIR (x y : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .ite (.expect (.lt64 (.var x) (.f64 wP200)) true) (t2sV x y) (.tcons (.var x) (.tcons (.f64 0) .tnil))

theorem sumSIR_eval (x y : Var Γ .f64) (ρ : Env Γ) :
    (sumSIR x y).evalP rwPool ρ = ((sumS (ρ.get x) (ρ.get y)).1, (sumS (ρ.get x) (ρ.get y)).2, ()) := by
  exact ite2 rfl (t2sV_eval _ _ _) rfl

attribute [local irreducible] sumSIR farGIR farTC farT farG sumS corr

/-- `farV`, on `[y, x]`. -/
def farVIR (f : Bool) (T Td : List (BitVec 64)) (z : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "a >= 16: s + e = a + b, V = log Gamma(b) - b*log(s + e) + (b + (a - h)*log(a/(a + b))) and Stirling's corrections.") <|
  .unpack (names := ["s", "e"]) (sumSIR (.succ .zero) .zero) <|
  -- [e, s, y, x]
  .unpack (names := ["Gh", "Gl"]) (farGIR f T Td z (.succ (.succ .zero))) <|
  .unpack (names := ["Lh", "L0"]) (lnCall f Td (v# 3)) <|
  .let_ "Ll" (.add64 (v# 0) (.div64 (v# 4) (v# 5))) <|
  -- [Ll, L0, Lh, Gl, Gh, e, s, y, x]
  .unpack (names := ["Mh", "Ml"]) (mulDV f (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.succ (.succ .zero)) .zero) <|
  -- [Ml, Mh, Ll, L0, Lh, Gl, Gh, e, s, y, x]
  .unpack (names := ["Ph", "Pl"]) (subPV (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) (.succ (.succ (.succ (.succ (.succ .zero))))) (.succ .zero) .zero) <|
  -- [Pl, Ph, Ml, Mh, Ll, L0, Lh, Gl, Gh, e, s, y, x]
  .unpack (names := ["Th", "Tl"]) (farTC f Td z (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) <|
  .unpack (names := ["Vh", "Vl"]) (addPV (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero) <|
  -- [Vl, Vh, Tl, Th, Pl, Ph, Ml, Mh, Ll, L0, Lh, Gl, Gh, e, s, y, x]
  if z then .tcons (v# 1) (.tcons (v# 0) .tnil)
  else .let_ "C" (corrIR f (.ite (.lt64 (v# 15) (.f64 w16)) (.bconst false) (.bconst true)) (v# 16) (v# 15) (v# 14)) <|
    addDV (.succ (.succ .zero)) (.succ .zero) .zero

theorem farVIR_eval (f : Bool) (T Td : List (BitVec 64)) (z : Bool) (x y : Binary64) :
    (farVIR f T Td z).evalP rwPool (.cons y (.cons x .nil)) = ((farV f T Td z x y).1, (farV f T Td z x y).2, ()) := by
  unfold farVIR farV addLo
  have o : (if decide (y < d64 w16) = true then false else true) = decide (¬ y < d64 w16) := by
    by_cases h : y < d64 w16 <;> simp [h]
  cases z
  · simp only [Exp.evalP, sumSIR_eval, farGIR_eval, lnCall_eval, mulDV_eval, subPV_eval, farTC_eval, addPV_eval, corrIR_eval, addDV_eval, Env.get,
      Env.pushT, List.reverseAux, Prod.mk.eta, Bool.false_eq_true, ite_false]
    erw [o]
  · simp only [Exp.evalP, sumSIR_eval, farGIR_eval, lnCall_eval, mulDV_eval, subPV_eval, farTC_eval, addPV_eval, Env.get,
      Env.pushT, List.reverseAux, Prod.mk.eta, ite_true]

end Mathri.Special.Beta.F64
