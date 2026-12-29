/-
The binary64 `j0`, `j1`, `y0`, `y1` for `x ≥ 44` as programs (`farR`): `farX`, and next to the zeros `coldX` out of line. One
function of `x` and the offset of the phase for the order 0, one for the order 1.
-/
module

public import Mathri.Special.BesselJ.F64.FarIR
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64
  Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselJ.F32 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)

/-- `farX`, or `coldX` next to a zero. -/
def farR (b : Bool) (D : FarC) (cs : List (ℕ × ℕ)) (off : ℕ) (x : Binary64) : Binary64 :=
  if farI off x % 128 = 0 then coldX b D cs off x else farX b D off x

section
variable {Γ : List Ty}

/-- `coldX` from the scaling of `x` and `T = Y²`, `y' = Y·e`, on `[y', T, Y, e, y, B, K, u, off, x]`. -/
def coldU (b : Bool) (D : FarN) (cs : List (ℕ × ℕ)) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64] .f64 :=
  unpC (phCV Var.zero.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ) <|
  -- [n0, n1, n2, i, ye, T, Y, e, y, B, K, u, off, x]
  unpP ["s", "t"] (coldCIR b cs Var.zero.succ.succ.succ Var.zero.succ.succ Var.zero.succ Var.zero
    Var.zero.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ) <|
  -- [t, s, n0, n1, n2, i, ye, T, Y, e, y, B, K, …]
  ampIR b D Var.zero.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ Var.zero

theorem coldU_eval (b : Bool) (D : FarN) (cs : List (ℕ × ℕ)) (z T Y e y B x : Binary64) (K u : BitVec 64) (off : BitVec 32) :
    (coldU b D cs).evalP rw32 (.cons z (.cons T (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u
      (.cons (t := .u32) off (.cons x .nil)))))))))) =
      outX b D.toC T y B K (coldC b cs (phC ((BitVec.setWidth 64 off) <<< 56) (u &&& 0x7fffffffffffffff#64)) (Y, z)) := by
  have h1 := phCV_eval (Γ := [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) Var.zero.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ (.cons z (.cons T (.cons Y (.cons e (.cons y (.cons B
      (.cons (t := .u64) K (.cons (t := .u64) u (.cons (t := .u32) off (.cons x .nil)))))))))) (w := u) (k := off) rfl rfl
  generalize phC _ _ = c at *
  obtain ⟨i, n2, n1, n0⟩ := c
  refine (unpC_ev _ _ _ (c := (i, n2, n1, n0)) h1).trans ?_
  have h2 := coldCIR_eval (Γ := [.u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) b cs Var.zero.succ.succ.succ
    Var.zero.succ.succ Var.zero.succ Var.zero Var.zero.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ
    (.cons (t := .u64) n0 (.cons (t := .u64) n1 (.cons (t := .u64) n2 (.cons (t := .u32) i (.cons z (.cons T (.cons Y (.cons e
      (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u (.cons (t := .u32) off (.cons x .nil))))))))))))))
    (i' := i) (a2 := n2) (a1 := n1) (a0 := n0) (y := Y) (y' := z) rfl rfl rfl rfl rfl rfl
  generalize coldC b cs (i, n2, n1, n0) (Y, z) = W at *
  have h3 := ampIR_eval (Γ := [.f64, .f64, .u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) b D
    Var.zero.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ Var.zero
    (.cons W.2 (.cons W.1 (.cons (t := .u64) n0 (.cons (t := .u64) n1 (.cons (t := .u64) n2 (.cons (t := .u32) i (.cons z (.cons T
      (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u (.cons (t := .u32) off (.cons x .nil))))))))))))))))
    (T' := T) (y' := y) (B' := B) (K' := K) (W := W) rfl rfl rfl rfl rfl rfl
  have h4 := unpP_ev (Γ := [.u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) ["s", "t"] _ (ampIR b D
    Var.zero.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ Var.zero) _ (p := W) h2
  exact h4.trans h3

/-- `coldX` from the scaling of `x`, on `[Y, e, y, B, K, u, off, x]`. -/
def coldT (b : Bool) (D : FarN) (cs : List (ℕ × ℕ)) : Exp [.f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64] .f64 :=
  .let_ "T" (.mul64 (v# 0) (v# 0)) <| .let_ "ye" (.mul64 (v# 1) (v# 2)) (coldU b D cs)

theorem coldT_eval (b : Bool) (D : FarN) (cs : List (ℕ × ℕ)) (Y e y B x : Binary64) (K u : BitVec 64) (off : BitVec 32) :
    (coldT b D cs).evalP rw32 (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u (.cons (t := .u32) off (.cons x .nil)))))))) =
      outX b D.toC (Y * Y) y B K (coldC b cs (phC ((BitVec.setWidth 64 off) <<< 56) (u &&& 0x7fffffffffffffff#64)) (Y, Y * e)) :=
  coldU_eval b D cs (Y * e) (Y * Y) Y e y B x K u off

/-- `coldX`, on `[off, x]`. -/
def coldBody (b : Bool) (D : FarN) (cs : List (ℕ × ℕ)) : Exp [.u32, .f64] .f64 := scIR b 5 (v# 1) (coldT b D cs)

theorem coldBody_eval (b : Bool) (D : FarN) (cs : List (ℕ × ℕ)) (off : BitVec 32) (x : Binary64) :
    (coldBody b D cs).evalP rw32 (.cons (t := .u32) off (.cons x .nil)) = coldX b D.toC cs off.toNat x := by
  have hA : (BitVec.setWidth 64 off) <<< 56 = BitVec.ofNat 64 (off.toNat * 2 ^ 56) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  unfold coldBody
  rw [scIR_eval b 5 _ _ _ (X := x) rfl, coldT_eval, hA]
  delta coldX coldW cRed outX
  with_reducible rfl

theorem iteq_ev {t : Ty} (a c : Exp Γ .u32) (v : Bool) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.expect (.eq a c) v) p q).evalP rw32 ρ = if a.evalP rw32 ρ = c.evalP rw32 ρ then p.evalP rw32 ρ else q.evalP rw32 ρ := by
  simp only [Exp.evalP, decide_eq_true_eq]

/-- `phIR` on variables. -/
def phV (b : Bool) (c0 cl : ℕ) (ws : List ℕ) (T Y e : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "e1" (.var e) <| .let_ "Y1" (.var Y.succ) <| .let_ "T1" (.var T.succ.succ) <| phIR b c0 cl ws

theorem phV_eval (b : Bool) (c0 cl : ℕ) (ws : List ℕ) (T Y e : Var Γ .f64) (ρ : Env Γ) {Y' e' : Binary64} (h1 : ρ.get T = Y' * Y') (h2 : ρ.get Y = Y')
    (h3 : ρ.get e = e') : (phV b c0 cl ws T Y e).evalP rw32 ρ = tP (phF b (d64 c0) (d64 cl) ws Y' e') := by
  subst h2 h3
  refine Eq.trans ?_ (phIR_eval b c0 cl ws (ρ.get Y) (ρ.get e) ρ)
  unfold phV
  rw [let_ev, let_ev, let_ev, ← h1]
  rfl

theorem wavV_eval (b : Bool) (i : Var Γ .u32) (h l f g : Var Γ .f64) (ρ : Env Γ) {i' : BitVec 32} {h' l' : Binary64} {W : Binary64 × Binary64}
    (hi : i'.toNat < 256) (h0 : ρ.get i = i') (h1 : ρ.get h = h') (h2 : ρ.get l = l') (h3 : ρ.get f = W.1) (h4 : ρ.get g = W.2) :
    (wavC b (.var i) (.var h) (.var l) (.var f) (.var g)).evalP rw32 ρ = tP (wavF b i'.toNat h' l' W.1 W.2) := by
  subst h0 h1 h2
  rw [← h3, ← h4]
  exact wavC_eval b (.var i) (.var h) (.var l) (.var f) (.var g) ρ hi

/-- `farX` from the reduction, on `[i, rl, rh, n, T, Y, e, y, B, K, u, off, x]`, `T = Y²`. -/
def farU (b : Bool) (D : FarN) : Exp [.u32, .f64, .f64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64] .f64 :=
  unpP ["f", "g"] (phV b D.p0 D.pl D.ph Var.zero.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ) <|
  -- [g, f, i, rl, rh, n, T, Y, e, y, B, K, u, off, x]
  unpP ["s", "t"] (wavC b (v# 2) (v# 4) (v# 3) (v# 1) (v# 0)) <|
  -- [t, s, g, f, i, rl, rh, n, T, Y, e, y, B, K, u, off, x]
  ampIR b D Var.zero.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ Var.zero

theorem farU_eval (b : Bool) (D : FarN) (l h T Y e y B x : Binary64) (K u : BitVec 64) (i n off : BitVec 32) (hi : i.toNat < 256) (hT : T = Y * Y) :
    (farU b D).evalP rw32 (.cons (t := .u32) i (.cons l (.cons h (.cons (t := .u32) n (.cons T (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u
      (.cons (t := .u32) off (.cons x .nil))))))))))))) =
      outX b D.toC T y B K (wavF b i.toNat h l (phF b (d64 D.p0) (d64 D.pl) D.ph Y e).1 (phF b (d64 D.p0) (d64 D.pl) D.ph Y e).2) := by
  have h1 := phV_eval (Γ := [.u32, .f64, .f64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) b D.p0 D.pl D.ph
    Var.zero.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ
    (.cons (t := .u32) i (.cons l (.cons h (.cons (t := .u32) n (.cons T (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u
      (.cons (t := .u32) off (.cons x .nil))))))))))))) (Y' := Y) (e' := e) hT rfl rfl
  generalize phF b (d64 D.p0) (d64 D.pl) D.ph Y e = F at *
  obtain ⟨f, g⟩ := F
  have h2 := wavV_eval (Γ := [.f64, .f64, .u32, .f64, .f64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) b Var.zero.succ.succ Var.zero.succ.succ.succ.succ Var.zero.succ.succ.succ Var.zero.succ Var.zero
    (.cons g (.cons f (.cons (t := .u32) i (.cons l (.cons h (.cons (t := .u32) n (.cons T (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u
      (.cons (t := .u32) off (.cons x .nil))))))))))))))) (i' := i) (h' := h) (l' := l) (W := (f, g)) hi rfl rfl rfl rfl rfl
  generalize wavF b i.toNat h l (f, g).1 (f, g).2 = W at *
  obtain ⟨s, t⟩ := W
  have h3 := ampIR_eval (Γ := [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) b D
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ Var.zero
    (.cons t (.cons s (.cons g (.cons f (.cons (t := .u32) i (.cons l (.cons h (.cons (t := .u32) n (.cons T (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u
      (.cons (t := .u32) off (.cons x .nil)))))))))))))))))
    (T' := T) (y' := y) (B' := B) (K' := K) (W := (s, t)) rfl rfl rfl rfl rfl rfl
  have h4 := unpP_ev (Γ := [.f64, .f64, .u32, .f64, .f64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) ["s", "t"] _ (ampIR b D
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ Var.zero) _ (p := (s, t)) h2
  exact (unpP_ev _ _ _ _ (p := (f, g)) h1).trans (h4.trans h3)

/-- `farX` from the scaling, on `[Y, e, y, B, K, u, off, x]`; `cold` is the call next to the zeros. -/
def farT (b : Bool) (D : FarN) (cold : {Γ : List Ty} → Exp Γ .f64 → Exp Γ .u32 → Exp Γ .f64) :
    Exp [.f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64] .f64 :=
  .let_ "T" (.mul64 (v# 0) (v# 0)) <|
  unpR (nfV Var.zero.succ.succ.succ.succ.succ.succ) <|
  -- [rl, rh, n, T, Y, e, y, B, K, u, off, x]
  .note (.rem "\nThe phase adds a multiple of pi/128; next to the multiples of pi another function goes on.") <|
  .let_ "i" (.and (.iadd (v# 2) (v# 10)) (.word 255#32)) <|
  .ite (.expect (.eq (.and (v# 0) (.word 127#32)) (.word 0#32)) false) (cold (v# 12) (v# 11)) (farU b D)

theorem farT_eval (b : Bool) (D : FarN) (cold : {Γ : List Ty} → Exp Γ .f64 → Exp Γ .u32 → Exp Γ .f64) (F : BitVec 32 → Binary64 → Binary64)
    (hc : ∀ {Γ : List Ty} (x : Exp Γ .f64) (o : Exp Γ .u32) (ρ : Env Γ), (cold x o).evalP rw32 ρ = F (o.evalP rw32 ρ) (x.evalP rw32 ρ))
    (Y e y B x : Binary64) (K : BitVec 64) (off : BitVec 32) :
    (farT b D cold).evalP rw32 (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) (wd x) (.cons (t := .u32) off (.cons x .nil)))))))) =
      if farI off.toNat x % 128 = 0 then F off x else
        outX b D.toC (Y * Y) y B K (wavF b (farI off.toNat x) (nfPHR x).2.1 (nfPHR x).2.2 (phF b D.toC.p0 D.toC.pl D.toC.ph Y e).1
          (phF b D.toC.p0 D.toC.pl D.toC.ph Y e).2) := by
  have hi : (((nfPHR x).1 + off) &&& 255#32).toNat = farI off.toNat x := by
    have := (nfPHR x).1.isLt
    rw [BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
    unfold farI; omega
  have h7 : ((((nfPHR x).1 + off) &&& 255#32) &&& 127#32 = 0#32) = (farI off.toNat x % 128 = 0) := by
    rw [← hi, BitVec.toNat_eq, BitVec.toNat_and _ 127#32, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hl : (((nfPHR x).1 + off) &&& 255#32).toNat < 256 := by rw [hi]; exact Nat.mod_lt _ (by norm_num)
  generalize hT : Y * Y = T
  have h1 := nfV_eval (Γ := [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) Var.zero.succ.succ.succ.succ.succ.succ
    (.cons T (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) (wd x) (.cons (t := .u32) off (.cons x .nil))))))))) (x := x) rfl
  rw [← hi] at h7 ⊢
  generalize wd x = u at *
  generalize nfPHR x = c at *
  obtain ⟨n, h, l⟩ := c
  dsimp only at *
  have hU := farU_eval b D l h T Y e y B x K u ((n + off) &&& 255#32) n off hl hT.symm
  have hC := hc (Γ := [.u32, .f64, .f64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) (v# 12) (v# 11) (.cons (t := .u32) ((n + off) &&& 255#32) (.cons l (.cons h (.cons (t := .u32) n (.cons T (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u
      (.cons (t := .u32) off (.cons x .nil)))))))))))))
  have h2 := unpR_ev (Γ := [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .u32, .f64]) (nfV Var.zero.succ.succ.succ.succ.succ.succ)
    (.note (.rem "\nThe phase adds a multiple of pi/128; next to the multiples of pi another function goes on.") <|
      .let_ "i" (.and (.iadd (v# 2) (v# 10)) (.word 255#32)) <|
      .ite (.expect (.eq (.and (v# 0) (.word 127#32)) (.word 0#32)) false) (cold (v# 12) (v# 11)) (farU b D)) _ (c := (n, h, l)) h1
  subst hT
  refine Eq.trans h2 ?_
  refine (note_ev _ _).trans ((let_ev _ _ _).trans ((iteq_ev _ _ _ _ _ _).trans ?_))
  exact if_congr (iff_of_eq h7) hC hU

/-- A function of `x` and the offset as a call. -/
def callX (name : String) (h : Inline) (e : Exp [.u32, .f64] .f64) {Γ : List Ty} (x : Exp Γ .f64) (o : Exp Γ .u32) : Exp Γ .f64 :=
  .call (ps := [.f64, .u32]) (params := ["x", "off"]) name h e (.tcons x (.tcons o .tnil))

theorem callX_eval (name : String) (h : Inline) (e : Exp [.u32, .f64] .f64) {Γ : List Ty} (x : Exp Γ .f64) (o : Exp Γ .u32) (ρ : Env Γ) :
    (callX name h e x o).evalP rw32 ρ = e.evalP rw32 (.cons (t := .u32) (o.evalP rw32 ρ) (.cons (x.evalP rw32 ρ) .nil)) := rfl

/-- `farR`, on `[off, x]`. -/
def farBody (b : Bool) (D : FarN) (cs : List (ℕ × ℕ)) (cold : String) : Exp [.u32, .f64] .f64 :=
  .note (.rem "x >= 44: sqrt(2/(pi*x))*M(x)*sin(x + P(x) + off*pi/128), M the modulus and P the phase.") <|
  scIR b 5 (v# 1) (farT b D (callX cold .cold (coldBody b D cs)))

theorem farBody_eval (b : Bool) (D : FarN) (cs : List (ℕ × ℕ)) (cold : String) (off : BitVec 32) (x : Binary64) :
    (farBody b D cs cold).evalP rw32 (.cons (t := .u32) off (.cons x .nil)) = farR b D.toC cs off.toNat x := by
  unfold farBody
  rw [note_ev, scIR_eval b 5 _ _ _ (X := x) rfl]
  refine (farT_eval b D (callX cold .cold (coldBody b D cs)) (fun o x => coldX b D.toC cs o.toNat x)
    (fun x o ρ => (callX_eval _ _ _ x o ρ).trans (coldBody_eval b D cs _ _)) _ _ _ _ _ _ _).trans ?_
  delta farR farX outX
  with_reducible rfl

/-- The function for `x ≥ 44` as a call. -/
def farCall (pre : String) (b : Bool) (D : FarN) (cs : List (ℕ × ℕ)) (x : Exp Γ .f64) (off : ℕ) : Exp Γ .f64 :=
  callX (nm b (pre ++ "_far")) .dontCare (farBody b D cs (nm b (pre ++ "_far_zero"))) x (.word (BitVec.ofNat 32 off))

theorem farCall_eval (pre : String) (b : Bool) (D : FarN) (cs : List (ℕ × ℕ)) (x : Exp Γ .f64) {off : ℕ} (ho : off < 256) (ρ : Env Γ) :
    (farCall pre b D cs x off).evalP rw32 ρ = farR b D.toC cs off (x.evalP rw32 ρ) := by
  have e : (BitVec.ofNat 32 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  refine (callX_eval _ _ _ _ _ ρ).trans ((farBody_eval b D cs _ (BitVec.ofNat 32 off) (x.evalP rw32 ρ)).trans ?_)
  rw [e]

end
end Mathri.Special.BesselJ.F64
