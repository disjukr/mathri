/-
The binary64 `K₀`, `K₁` below 1/4 and `K₂` below 1 as pairs, with FMA (`b`) or without (docs/besselk.md), with `s = x²` and
`m = log x - gK`, `gK = log 2 - γ`:

    K₀(x) = -m + s·(-m·A(s) + B(s))              (`near0`)
    K₁(x) = 1/x + x·(m·A(s) + B(s))              (`near1`)
    K₂(x) = 2/x² - 1/2 + s·(m·A(s) + B(s))       (`near2`)

`rcp` is `1/x` as a pair, `sq2` is `2/x²`. The models and their programs; `Mathri.Special.BesselK.F64.NearSpec` has the errors.
-/
module

public import Mathri.Special.BesselK.F64.Ser
public import Mathri.Special.BesselI.F64.Root
public import Mathri.Special.F64.SLK
public import Mathri.Special.F64.LnPair
public import Mathri.Special.Beta.F64.Ops
public import Mathri.Special.Expint.F64.Far

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (wOne)

/-! ## The polynomials -/

/-- The words of the coefficients, with what they stand for. -/
def cA0 : List (ℕ × ℚ) := [(0x3fd0000000000000, a0 1), (0x3f90000000000000, a0 2), (0x3f3c71c71c71c71c, a0 3), (0x3edc71c71c71c71c, a0 4),
  (0x3e723456789abcdf, a0 5), (0x3e002e85c0898b71, a0 6)]
def cB0 : List (ℕ × ℚ) := [(0x3fd0000000000000, b0 1), (0x3f98000000000000, b0 2), (0x3f4a12f684bda12f, b0 3), (0x3eeda12f684bda13, b0 4),
  (0x3e84c88d634a424b, b0 5), (0x3e13d2970bdbb137, b0 6)]
def cA1 : List (ℕ × ℚ) := [(0x3fe0000000000000, a1 0), (0x3fb0000000000000, a1 1), (0x3f65555555555555, a1 2), (0x3f0c71c71c71c71c, a1 3),
  (0x3ea6c16c16c16c17, a1 4), (0x3e3845c8a0ce5129, a1 5)]
def cB1 : List (ℕ × ℚ) := [(0xbfd0000000000000, b1 0), (0xbfb4000000000000, b1 1), (0xbf71c71c71c71c72, b1 2), (0xbf1bda12f684bda1, b1 3),
  (0xbeb8d76b54932710, b1 4), (0xbe4cb8fa35c0f11c, b1 5)]
def cA2 : List (ℕ × ℚ) := [(0xbfc0000000000000, a2 1), (0xbf85555555555555, a2 2), (0xbf35555555555555, a2 3), (0xbed6c16c16c16c17, a2 4),
  (0xbe6e573ac901e574, a2 5), (0xbdfbbd779334ef0b, a2 6), (0xbd827e4fb7789f5c, a2 7), (0xbd02c9758daf5cd0, a2 8), (0xbc7e0f227c4bc7b3, a2 9)]
def cB2 : List (ℕ × ℚ) := [(0x3fb8000000000000, b2 1), (0x3f8e38e38e38e38e, b2 2), (0x3f431c71c71c71c7, b2 3), (0x3ee76b549327104f, b2 4),
  (0x3e81316e1c922428, b2 5), (0x3e10e88365eaa055, b2 6), (0x3d97e48fad444c0f, b2 7), (0x3d1977031268e572, b2 8), (0x3c9537a2a09fa5f9, b2 9)]

/-- Six coefficients. -/
def e6Ops : List SL.Op := sl% [s, c0, c1, c2, c3, c4, c5] {
  s2 := s * s;
  s4 := s2 * s2;
  p0 := fma(c1, s, c0);
  p1 := fma(c3, s, c2);
  p2 := fma(c5, s, c4);
  q := fma(p1, s2, p0);
  r := fma(p2, s4, q); }

def e6OpsN : List SL.Op := sl% [s, c0, c1, c2, c3, c4, c5] {
  s2 := s * s;
  s4 := s2 * s2;
  m0 := c1 * s;
  p0 := m0 + c0;
  m1 := c3 * s;
  p1 := m1 + c2;
  m2 := c5 * s;
  p2 := m2 + c4;
  m3 := p1 * s2;
  q := m3 + p0;
  m4 := p2 * s4;
  r := m4 + q; }

/-- Six, the first apart, as it is far larger than the rest. -/
def e6hOps : List SL.Op := sl% [s, c0, c1, c2, c3, c4, c5] {
  s2 := s * s;
  m0 := c1 * s;
  p1 := fma(c3, s, c2);
  p2 := fma(c5, s, c4);
  t := fma(p2, s2, p1);
  u := fma(t, s2, m0);
  r := u + c0; }

def e6hOpsN : List SL.Op := sl% [s, c0, c1, c2, c3, c4, c5] {
  s2 := s * s;
  m0 := c1 * s;
  m1 := c3 * s;
  p1 := m1 + c2;
  m2 := c5 * s;
  p2 := m2 + c4;
  m3 := p2 * s2;
  t := m3 + p1;
  m4 := t * s2;
  u := m4 + m0;
  r := u + c0; }

/-- Nine. -/
def e9Ops : List SL.Op := sl% [s, c0, c1, c2, c3, c4, c5, c6, c7, c8] {
  s2 := s * s;
  s4 := s2 * s2;
  s8 := s4 * s4;
  p0 := fma(c1, s, c0);
  p1 := fma(c3, s, c2);
  p2 := fma(c5, s, c4);
  p3 := fma(c7, s, c6);
  q0 := fma(p1, s2, p0);
  q1 := fma(p3, s2, p2);
  t := fma(q1, s4, q0);
  r := fma(c8, s8, t); }

def e9OpsN : List SL.Op := sl% [s, c0, c1, c2, c3, c4, c5, c6, c7, c8] {
  s2 := s * s;
  s4 := s2 * s2;
  s8 := s4 * s4;
  m0 := c1 * s;
  p0 := m0 + c0;
  m1 := c3 * s;
  p1 := m1 + c2;
  m2 := c5 * s;
  p2 := m2 + c4;
  m3 := c7 * s;
  p3 := m3 + c6;
  m4 := p1 * s2;
  q0 := m4 + p0;
  m5 := p3 * s2;
  q1 := m5 + p2;
  m6 := q1 * s4;
  t := m6 + q0;
  m7 := c8 * s8;
  r := m7 + t; }

/-- Their operations. -/
def eOps (b : Bool) : ℕ → List SL.Op
  | 0 => if b then e6Ops else e6OpsN
  | 1 => if b then e6hOps else e6hOpsN
  | _ => if b then e9Ops else e9OpsN

/-- `A` and `B`. -/
def cA : ℕ → List (ℕ × ℚ)
  | 0 => cA0
  | 1 => cA1
  | _ => cA2
def cB : ℕ → List (ℕ × ℚ)
  | 0 => cB0
  | 1 => cB1
  | _ => cB2

def polA (b : Bool) (n : ℕ) (s : Binary64) : Binary64 := kRun (eOps b n) (cA n) [s]
def polB (b : Bool) (n : ℕ) (s : Binary64) : Binary64 := kRun (eOps b n) (cB n) [s]

/-! ## The models -/

/-- `gK` as `gH + gL`; `-1/2`. -/
def wGH : ℕ := 0x3fbdadb014541eb2
def wGL : ℕ := 0x3c1be095d05c0a81
def wmH : ℕ := 0xbfe0000000000000

/-- `1/x` as a pair. -/
def rcp (b : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let q := d64 wOne / x
  (q, rsE b x q (d64 wOne) * q)

/-- `2/x²` as a pair. -/
def sq2 (b : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let P := rcp b x
  let Q := P.1 + P.1
  (Q * P.1, ma b (Q + Q) P.2 (mulE b Q P.1 (Q * P.1)))

/-- `m·A(s) + B(s)`. -/
def polM (b : Bool) (n : ℕ) (m s : Binary64) : Binary64 := ma b m (polA b n s) (polB b n s)

/-- `log x - gH`, rounded. -/
def lgM (b : Bool) (W : L64Words) (x : Binary64) : Binary64 := (lnPair b W x).1 + ((lnPair b W x).2 - d64 wGH)

/-- `K₀`. -/
def near0 (b : Bool) (W : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  let L := lnPair b W x
  let S := t2s (d64 wGH) (-L.1)
  let R := S.2 + (d64 wGL - L.2)
  (S.1, ma b (x * x) (polM b 0 (S.1 + R) (x * x)) R)

/-- `K₁`. -/
def near1 (b : Bool) (W : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  let P := rcp b x
  (P.1, ma b x (polM b 1 (lgM b W x) (x * x)) P.2)

/-- `K₂`. -/
def near2 (b : Bool) (W : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  let P := sq2 b x
  (P.1, ma b (x * x) (polM b 2 (lgM b W x) (x * x)) P.2 + d64 wmH)

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `A(s)` or `B(s)`, on `[s, …]`. -/
def polIR (b : Bool) (n : ℕ) (cs : List (ℕ × ℚ)) : Exp (.f64 :: Γ) .f64 := kIR (Γ := Γ) (eOps b n) cs 1

theorem polIR_eval (b : Bool) (n : ℕ) (cs : List (ℕ × ℚ)) (pool : ℕ → Binary32) (s : Binary64) (ρ : Env Γ) :
    (polIR b n cs).evalP pool (.cons s ρ) = kRun (eOps b n) cs [s] :=
  kIR_eval (Γ := Γ) (eOps b n) cs 1 pool (.cons s ρ)

/-- `polM`, on `[s, m, …]`. -/
def polMIR (b : Bool) (n : ℕ) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "pa" (polIR b n (cA n)) <|
  .let_ "pb" (.let_ "z" (v# 1) (polIR b n (cB n))) <|
  maIR b (v# 3) (v# 1) (v# 0)

theorem polMIR_eval (b : Bool) (n : ℕ) (pool : ℕ → Binary32) (s m : Binary64) (ρ : Env Γ) :
    (polMIR b n).evalP pool (.cons s (.cons m ρ)) = polM b n m s := by
  simp only [polMIR, polM, polA, polB, Exp.evalP, polIR_eval, maIR_evalP, Env.get]

/-- `rsE`. -/
theorem rsEIR_eval' (b : Bool) (pool : ℕ → Binary32) (x y c : Exp Γ .f64) (ρ : Env Γ) :
    (rsEIR b x y c).evalP pool ρ = rsE b (x.evalP pool ρ) (y.evalP pool ρ) (c.evalP pool ρ) := by
  cases b <;> simp only [rsEIR, rsE, Exp.evalP, maIR_evalP, mulEIR_eval, Bool.false_eq_true, ite_true, ite_false]

/-- `rcp`, on `[x, …]`. -/
def rcpIR (b : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "q" (.div64 (.f64 wOne) (v# 0)) <|
  .tcons (v# 0) (.tcons (.mul64 (rsEIR b (v# 1) (v# 0) (.f64 wOne)) (v# 0)) .tnil)

theorem rcpIR_eval (b : Bool) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (rcpIR b).evalP pool (.cons x ρ) = ((rcp b x).1, (rcp b x).2, ()) := by
  simp only [rcpIR, rcp, Exp.evalP, rsEIR_eval', Env.get]

/-- `sq2`, on `[x, …]`. -/
def sq2IR (b : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "2/x^2 = p + u, from 1/x = q + r.") <|
  .unpack (names := ["q", "r"]) (rcpIR b) <|
  .let_ "q2" (.add64 (v# 1) (v# 1)) <|
  .let_ "p" (.mul64 (v# 0) (v# 2)) <|
  -- [p, q2, r, q, x, …]
  .tcons (v# 0) (.tcons (maIR b (.add64 (v# 1) (v# 1)) (v# 2) (mulEIR b (v# 1) (v# 3) (v# 0))) .tnil)

theorem sq2IR_eval (b : Bool) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (sq2IR b).evalP pool (.cons x ρ) = ((sq2 b x).1, (sq2 b x).2, ()) := by
  simp only [sq2IR, sq2, Exp.evalP, rcpIR_eval, maIR_evalP, mulEIR_eval, Env.pushT, List.reverseAux, Env.get]

/-- `lgM`, on `[x, …]`. -/
def lgMIR (b : Bool) (W : L64Words) : Exp (.f64 :: Γ) .f64 :=
  .unpack (names := ["lh", "ll"]) (lnPairIR b W) <|
  .add64 (v# 1) (.sub64 (v# 0) (.f64 wGH))

theorem lgMIR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (lgMIR b W).evalP pool (.cons x ρ) = lgM b W x := by
  simp only [lgMIR, lgM, Exp.evalP, lnPairIR_eval, Env.pushT, List.reverseAux, Env.get]

/-- `near0`, on `[x, …]`. -/
def near0IR (b : Bool) (W : L64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "K0(x) = -m + s*(B(s) - m*A(s)), s = x^2, -m = log(2) - gamma - log(x) = S + R, S + E = G - lh exactly (2Sum).") <|
  .unpack (names := ["lh", "ll"]) (lnPairIR b W) <|
  .let_ "g" (.f64 wGH) <|
  .let_ "nh" (.neg64 (v# 2)) <|
  .let_ "S" (.add64 (v# 1) (v# 0)) <|
  .let_ "V" (.sub64 (v# 0) (v# 2)) <|
  .let_ "E" (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0))) <|
  -- [E, V, S, nh, g, ll, lh, x, …]
  .let_ "R" (.add64 (v# 0) (.sub64 (.f64 wGL) (v# 5))) <|
  .let_ "s" (.mul64 (v# 8) (v# 8)) <|
  -- [s, R, E, V, S, nh, g, ll, lh, x, …]
  .let_ "w" (.let_ "M" (.add64 (v# 4) (v# 1)) (.let_ "z" (v# 1) (polMIR b 0))) <|
  .tcons (v# 5) (.tcons (maIR b (v# 1) (v# 0) (v# 2)) .tnil)

theorem near0IR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (near0IR b W).evalP pool (.cons x ρ) = ((near0 b W x).1, (near0 b W x).2, ()) := by
  simp only [near0IR, near0, t2s, Exp.evalP, lnPairIR_eval, polMIR_eval, maIR_evalP, Env.pushT, List.reverseAux, Env.get]

/-- `near1`, on `[x, …]`. -/
def near1IR (b : Bool) (W : L64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "K1(x) = 1/x + x*(m*A(s) + B(s)), s = x^2, m = log(x) - log(2) + gamma, 1/x = q + r.") <|
  .let_ "m" (lgMIR b W) <|
  .let_ "w" (.let_ "s" (.mul64 (v# 1) (v# 1)) (polMIR b 1)) <|
  .unpack (names := ["q", "r"]) (.let_ "z" (v# 2) (rcpIR b)) <|
  -- [r, q, w, m, x, …]
  .tcons (v# 1) (.tcons (maIR b (v# 4) (v# 2) (v# 0)) .tnil)

theorem near1IR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (near1IR b W).evalP pool (.cons x ρ) = ((near1 b W x).1, (near1 b W x).2, ()) := by
  simp only [near1IR, near1, Exp.evalP, lgMIR_eval, polMIR_eval, rcpIR_eval, maIR_evalP, Env.pushT, List.reverseAux, Env.get]

/-- `near2`, on `[x, …]`. -/
def near2IR (b : Bool) (W : L64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "K2(x) = 2/x^2 - 1/2 + s*(m*A(s) + B(s)), s = x^2, m = log(x) - log(2) + gamma.") <|
  .let_ "m" (lgMIR b W) <|
  .let_ "s" (.mul64 (v# 1) (v# 1)) <|
  .let_ "w" (polMIR b 2) <|
  .unpack (names := ["p", "u"]) (.let_ "z" (v# 3) (sq2IR b)) <|
  -- [u, p, w, s, m, x, …]
  .tcons (v# 1) (.tcons (.add64 (maIR b (v# 3) (v# 2) (v# 0)) (.f64 wmH)) .tnil)

theorem near2IR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (near2IR b W).evalP pool (.cons x ρ) = ((near2 b W x).1, (near2 b W x).2, ()) := by
  simp only [near2IR, near2, Exp.evalP, lgMIR_eval, polMIR_eval, sq2IR_eval, maIR_evalP, Env.pushT, List.reverseAux, Env.get]

end

end Mathri.Special.BesselK.F64
