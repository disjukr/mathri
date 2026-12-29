/-
The parts of the programs of the binary64 Bessel functions of large arguments: the scaling of `x` (`scIR`), the two reductions
(`nfV`, `phCV`), the sine (`wavC`, and next to its zeros `coldCIR`), the phase (`phIR`) and the modulus (`ampIR`).
-/
module

public import Mathri.Special.BesselJ.F64.IRKit
public import Mathri.Special.BesselJ.F64.FarX
public import Mathri.Special.BesselJ.F64.ColdX
public import Mathri.Sin.F64.NoFma.Red
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64
  Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselJ.F32 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)

/-- The constants as words. -/
structure FarN where
  c : ℕ
  cl : ℕ
  p0 : ℕ
  pl : ℕ
  ph : List ℕ
  bt : List ℕ

def FarN.toC (D : FarN) : FarC := ⟨d64 D.c, d64 D.cl, d64 D.p0, d64 D.pl, D.ph, D.bt⟩

/-- The last steps: the pair `W` of the sine. -/
def outX (b : Bool) (D : FarC) (T y B : Binary64) (K : BitVec 64) (W : Binary64 × Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (farV b (ampF b B y D.c (ampC b D.c D.cl D.bt T)) W)) - K >>> 1).toNat

section
variable {Γ : List Ty}

/-! ## The scaling of `x` -/

/-- `[Y, e, y, B, K, u]` in front of `[off, x]`: `x = B·4^k`, `K = k·2^53`, `y ≈ 1/B`, `e = 1 - B·y`, `Y = 2^s·y·4^-k`. -/
def scIR (b : Bool) (s : ℕ) {t : Ty} (x : Exp Γ .f64) (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ) t) : Exp Γ t :=
  .let_ "ux" (.bits64 x) <|
  .note (.rem "x = B*4^k, 1 <= B < 4, K = k << 53; y = 1/B rounded and e = 1 - B*y; Y is the rounded inverse of x, scaled.") <|
  .let_ "K" (.and (.isub (v# 0) (.word 0x3ff0000000000000#64)) (.word 0x7fe0000000000000#64)) <|
  .let_ "B" (.ofBits64 (.isub (v# 1) (v# 0))) <|
  .let_ "y" (.div64 (.f64 0x3ff0000000000000) (v# 0)) <|
  .let_ "e" (rsEIR b (v# 1) (v# 0) (.f64 0x3ff0000000000000)) <|
  .let_ "Y" (.mul64 (v# 1) (.ofBits64 (.isub (.word (BitVec.ofNat 64 ((1023 + s) * 2 ^ 52))) (v# 3)))) k

theorem scIR_eval (b : Bool) (s : ℕ) {t : Ty} (x : Exp Γ .f64) (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ) t) (ρ : Env Γ)
    {X : Binary64} (hx : x.evalP rw32 ρ = X) :
    (scIR b s x k).evalP rw32 ρ = k.evalP rw32 (.cons (d64 0x3ff0000000000000 / bF (wd X) * pF s (kW (wd X)))
      (.cons (rsE b (bF (wd X)) (d64 0x3ff0000000000000 / bF (wd X)) (d64 0x3ff0000000000000)) (.cons (d64 0x3ff0000000000000 / bF (wd X))
        (.cons (bF (wd X)) (.cons (t := .u64) (kW (wd X)) (.cons (t := .u64) (wd X) ρ)))))) := by
  unfold scIR
  rw [let_ev, note_ev, let_ev, let_ev, let_ev, let_ev, rsEIR_ev, let_ev]
  subst hx
  rfl

/-! ## The sine -/

/-- A pair of the table of `sin(i·π/128)` and `cos(i·π/128)`. -/
def tbIR (i : Exp Γ .u32) (c : ℕ) : Exp Γ .f64 :=
  .ofBits64 (.table "" Mathri.Sin.F64.TableData.T.ws (.iadd (.shl i 2) (.word (BitVec.ofNat 32 c))))

theorem tbIR_eval (i : Exp Γ .u32) (ρ : Env Γ) {c : ℕ} (hc : c < 4) (hi : (i.evalP rw32 ρ : BitVec 32).toNat < 256) :
    (tbIR i c).evalP rw32 ρ = scF (i.evalP rw32 ρ : BitVec 32).toNat c := by
  show ExecFloat.Binary.ofNatBits (Mathri.Sin.F64.TableData.T.ws.getD (((i.evalP rw32 ρ : BitVec 32) <<< 2 + BitVec.ofNat 32 c).toNat %
    Mathri.Sin.F64.TableData.T.ws.length) 0).toNat = _
  generalize (i.evalP rw32 ρ : BitVec 32) = j at *
  have hl : Mathri.Sin.F64.TableData.T.ws.length = 1024 := by decide +kernel
  rw [hl, scF]
  congr 4
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- `wavF`, on `[f', f, l, h, i]`. -/
def wavB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .u32] (.tup [.f64, .f64]) :=
  .note (.rem "sin(i*pi/128 + (h + l) + (f + g)) as a pair.") <|
  .let_ "s" (.add64 (v# 3) (v# 1)) <| .let_ "v" (.sub64 (v# 0) (v# 4)) <|
  .let_ "w" (.add64 (.add64 (.sub64 (v# 5) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 3) (v# 0))) (.add64 (v# 4) (v# 2))) <|
  -- [w, v, s, f', f, l, h, i]
  slC (nm b "bessel_sin") (if b then kOps else kOpsN) (kIx b) 0 ["sh", "sl", "ch", "cl", "l", "z"]
    (tbIR (v# 7) 0) (tbIR (v# 7) 1) (tbIR (v# 7) 2) (tbIR (v# 7) 3) (v# 0) (v# 2)

def wavC (b : Bool) (i : Exp Γ .u32) (h l f g : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.u32, .f64, .f64, .f64, .f64]) (params := ["i", "h", "l", "f", "g"]) (nm b "bessel_wave") .hot (wavB b)
    (.tcons i (.tcons h (.tcons l (.tcons f (.tcons g .tnil)))))

theorem wavC_eval (b : Bool) (i : Exp Γ .u32) (h l f g : Exp Γ .f64) (ρ : Env Γ) (hi : (i.evalP rw32 ρ : BitVec 32).toNat < 256) :
    (wavC b i h l f g).evalP rw32 ρ = tP (wavF b (i.evalP rw32 ρ : BitVec 32).toNat (h.evalP rw32 ρ) (l.evalP rw32 ρ) (f.evalP rw32 ρ) (g.evalP rw32 ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  show (wavB b).evalP rw32 (.cons (g.evalP rw32 ρ) (.cons (f.evalP rw32 ρ) (.cons (l.evalP rw32 ρ) (.cons (h.evalP rw32 ρ)
    (.cons (t := .u32) (i.evalP rw32 ρ) .nil))))) = _
  generalize (i.evalP rw32 ρ : BitVec 32) = i at *
  generalize h.evalP rw32 ρ = h
  generalize l.evalP rw32 ρ = l
  generalize f.evalP rw32 ρ = f
  generalize g.evalP rw32 ρ = g
  unfold wavB
  have ht : ∀ (w v s : Binary64) {c : ℕ}, c < 4 → (tbIR (v# 7) c : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32] .f64).evalP rw32
      (.cons w (.cons v (.cons s (.cons g (.cons f (.cons l (.cons h (.cons (t := .u32) i .nil)))))))) = scF (i : BitVec 32).toNat c :=
    fun w v s c hc => tbIR_eval (v# 7) _ hc hi
  rw [note_ev, let_ev, let_ev, let_ev, slC_eval, ht _ _ _ (by norm_num), ht _ _ _ (by norm_num), ht _ _ _ (by norm_num), ht _ _ _ (by norm_num)]
  rfl

/-- `phF`, on `[T, Y, e, …]`, `T = Y²`. -/
def phIR (b : Bool) (c0 cl : ℕ) (ws : List ℕ) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "u" (.mul64 (v# 1) (v# 0)) <|
  .let_ "q" (.let_ "t" (v# 1) (estT b ws)) <|
  slC (nm b "bessel_phase") (if b then phOps else phOpsN) 1 0 ["cl", "c0", "e", "q", "u", "y"] (.f64 cl) (.f64 c0) (v# 4) (v# 0) (v# 1) (v# 3)

theorem phIR_eval (b : Bool) (c0 cl : ℕ) (ws : List ℕ) (Y e : Binary64) (ρ : Env Γ) :
    (phIR b c0 cl ws).evalP rw32 (.cons (Y * Y) (.cons Y (.cons e ρ))) = tP (phF b (d64 c0) (d64 cl) ws Y e) := by
  unfold phIR
  rw [let_ev, let_ev, slC_eval, let_ev, estT_eval]
  rfl

/-- The scaled value for the pair `(h, k)` of the sine. -/
def ampIR (b : Bool) (D : FarN) (T y B : Var Γ .f64) (K : Var Γ .u64) (h k : Var Γ .f64) : Exp Γ .f64 :=
  .note (.rem "The modulus sqrt(2/pi)*(1 + T*b(T)) over sqrt(B), times the sine, times 2^-k.") <|
  .let_ "b" (.let_ "t" (.var T) (estT b D.bt)) <|
  .let_ "al" (maIR b (.f64 D.c) (.mul64 (.var T.succ) (v# 0)) (.f64 D.cl)) <|
  unpP ["p", "l"] (rootIR b (.var B.succ.succ) (.var y.succ.succ) (.f64 D.c) (v# 0)) <|
  .let_ "v" (farVC b (v# 1) (v# 0) (.var h.succ.succ.succ.succ) (.var k.succ.succ.succ.succ)) <|
  .ofBits64 (.isub (.bits64 (v# 0)) (.shr (.var K.succ.succ.succ.succ.succ) 1))

theorem ampIR_eval (b : Bool) (D : FarN) (T y B : Var Γ .f64) (K : Var Γ .u64) (h k : Var Γ .f64) (ρ : Env Γ) {T' y' B' : Binary64} {K' : BitVec 64}
    {W : Binary64 × Binary64} (h1 : ρ.get T = T') (h2 : ρ.get y = y') (h3 : ρ.get B = B') (h4 : ρ.get K = K') (h5 : ρ.get h = W.1) (h6 : ρ.get k = W.2) :
    (ampIR b D T y B K h k).evalP rw32 ρ = outX b D.toC T' y' B' K' W := by
  subst h1 h2 h3 h4
  obtain ⟨w1, w2⟩ := W
  dsimp only at h5 h6
  subst h5 h6
  unfold ampIR
  rw [note_ev, let_ev, let_ev, let_ev, estT_eval, maIR_ev, unpP_ev _ _ _ _ (rootIR_eval b _ _ _ _ _), let_ev, farVC_eval]
  rfl

/-! ## Next to the zeros -/

/-- `phC`, on `[ax, A, …]`: Payne–Hanek with `A/2^64` turns added, as the index and the three chunks of the fraction. -/
def phCIR : Exp (.u64 :: .u64 :: Γ) (.tup [.u32, .u64, .u64, .u64]) :=
  .note (.rem "Payne-Hanek reduction. |x| = m*2^(e - 1075), and only a 192-bit window W of B = 2^1162/pi matters for x*128/pi mod 256: B shifted right by sft = 2046 - e.") <|
  .let_ "sft" (.isub (.word (0x7fe#64)) (.shr (v# 0) 52))
  (.let_ "q" (.trunc (.shr (v# 0) 5))
  (.let_ "r" (.and (v# 1) (.word (0x1f#64)))
  (.note (.rem "Seven 32-bit limbs of B from limb q = sft >> 5.") <|
  .let_ "b0" (.table "" d1PB (v# 1))
  (.let_ "b1" (.table "" d1PB (.iadd (v# 2) (.word (1#32))))
  (.let_ "b2" (.table "" d1PB (.iadd (v# 3) (.word (2#32))))
  (.let_ "b3" (.table "" d1PB (.iadd (v# 4) (.word (3#32))))
  (.let_ "b4" (.table "" d1PB (.iadd (v# 5) (.word (4#32))))
  (.let_ "b5" (.table "" d1PB (.iadd (v# 6) (.word (5#32))))
  (.let_ "b6" (.table "" d1PB (.iadd (v# 7) (.word (6#32))))
  (.note (.rem "The 32-bit limbs of W: two limbs of B shifted right by r = sft & 31.") <|
  .let_ "w0" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 7)) (.word (0xffffffff#64)))
  (.let_ "w1" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 8)) (.word (0xffffffff#64)))
  (.let_ "w2" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 9)) (.word (0xffffffff#64)))
  (.let_ "w3" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 10)) (.word (0xffffffff#64)))
  (.let_ "w4" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 11)) (.word (0xffffffff#64)))
  (.let_ "w5" (.and (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 12)) (.word (0xffffffff#64)))
  (.note (.rem "\nF = m*W mod 2^192, m the 53-bit significand, in exact 64-bit products of 32-bit halves.") <|
  .let_ "m" (.iadd (.and (v# 16) (.word (0xfffffffffffff#64))) (.word (0x10000000000000#64)))
  (.let_ "mh" (.shr (v# 0) 32)
  (.let_ "ml" (.and (v# 1) (.word (0xffffffff#64)))
  (.note (.rem "The carry chain of ml*W.") <|
  .let_ "t0" (.imul (v# 0) (v# 8))
  (.let_ "t1" (.iadd (.imul (v# 1) (v# 8)) (.shr (v# 0) 32))
  (.let_ "t2" (.iadd (.imul (v# 2) (v# 8)) (.shr (v# 0) 32))
  (.let_ "t3" (.iadd (.imul (v# 3) (v# 8)) (.shr (v# 0) 32))
  (.let_ "t4" (.iadd (.imul (v# 4) (v# 8)) (.shr (v# 0) 32))
  (.let_ "t5" (.iadd (.imul (v# 5) (v# 8)) (.shr (v# 0) 32))
  (.note (.rem "The carry chain of mh*W, which is 32 bits higher.") <|
  .let_ "u0" (.imul (v# 7) (v# 14))
  (.let_ "u1" (.iadd (.imul (v# 8) (v# 14)) (.shr (v# 0) 32))
  (.let_ "u2" (.iadd (.imul (v# 9) (v# 14)) (.shr (v# 0) 32))
  (.let_ "u3" (.iadd (.imul (v# 10) (v# 14)) (.shr (v# 0) 32))
  (.let_ "u4" (.iadd (.imul (v# 11) (v# 14)) (.shr (v# 0) 32))
  (.note (.rem "Add the two chains column by column, with carries.") <|
  .let_ "c1" (.iadd (.and (v# 9) (.word (0xffffffff#64))) (.and (v# 4) (.word (0xffffffff#64))))
  (.let_ "c2" (.iadd (.iadd (.and (v# 9) (.word (0xffffffff#64))) (.and (v# 4) (.word (0xffffffff#64)))) (.shr (v# 0) 32))
  (.let_ "c3" (.iadd (.iadd (.and (v# 9) (.word (0xffffffff#64))) (.and (v# 4) (.word (0xffffffff#64)))) (.shr (v# 0) 32))
  (.let_ "c4" (.iadd (.iadd (.and (v# 9) (.word (0xffffffff#64))) (.and (v# 4) (.word (0xffffffff#64)))) (.shr (v# 0) 32))
  (.let_ "c5" (.iadd (.iadd (.and (v# 9) (.word (0xffffffff#64))) (.and (v# 4) (.word (0xffffffff#64)))) (.shr (v# 0) 32))
  (.let_ "P0" (.iadd (.and (v# 15) (.word (0xffffffff#64))) (.shl (.and (v# 4) (.word (0xffffffff#64))) 32))
  (.let_ "P1" (.iadd (.and (v# 4) (.word (0xffffffff#64))) (.shl (.and (v# 3) (.word (0xffffffff#64))) 32))
  (.let_ "P2" (.iadd (.iadd (.and (v# 3) (.word (0xffffffff#64))) (.shl (v# 2) 32)) (v# 38))
  (.note (.rem "\nG = F + A + 2^183 rounds to the nearest multiple of pi/128: the index is G >> 184, and G mod 2^184, cut into n2, n1, n0 of 53, 52 and 52 bits, is the fraction.") <|
  .let_ "G2" (.iadd (v# 0) (.word (0x80000000000000#64)))
  (.let_ "n2" (.shr (.shl (v# 0) 8) 11)
  (.let_ "n1" (.iadd (.shl (.and (v# 1) (.word (0x7#64))) 49) (.shr (v# 3) 15))
  (.let_ "n0" (.iadd (.shl (.and (v# 4) (.word (0x7fff#64))) 37) (.shr (v# 5) 27))
    (.tcons (.trunc (.shr (v# 3) 56)) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem phCIR_eval (A ax : BitVec 64) (ρ : Env Γ) :
    (phCIR (Γ := Γ)).evalP rw32 (.cons (t := .u64) ax (.cons (t := .u64) A ρ)) =
      ((phC A ax).1, (phC A ax).2.1, (phC A ax).2.2.1, (phC A ax).2.2.2, ()) := by
  simp only [phCIR, Exp.evalP, Env.get]
  rfl

/-- The same from the word and the offset of the phase, in units of `π/128`. -/
def phCV (u : Var Γ .u64) (o : Var Γ .u32) : Exp Γ (.tup [.u32, .u64, .u64, .u64]) :=
  .let_ "A" (.shl (.zext (.var o)) 56) (.let_ "ax" (.and (.var u.succ) (.word 0x7fffffffffffffff#64)) phCIR)

theorem phCV_eval (u : Var Γ .u64) (o : Var Γ .u32) (ρ : Env Γ) {w : BitVec 64} {k : BitVec 32} (hu : ρ.get u = w) (ho : ρ.get o = k) :
    (phCV u o).evalP rw32 ρ = ((phC ((BitVec.setWidth 64 k) <<< 56) (w &&& 0x7fffffffffffffff#64)).1,
      (phC ((BitVec.setWidth 64 k) <<< 56) (w &&& 0x7fffffffffffffff#64)).2.1, (phC ((BitVec.setWidth 64 k) <<< 56) (w &&& 0x7fffffffffffffff#64)).2.2.1,
      (phC ((BitVec.setWidth 64 k) <<< 56) (w &&& 0x7fffffffffffffff#64)).2.2.2, ()) := by
  subst hu ho
  exact phCIR_eval ((BitVec.setWidth 64 (ρ.get o)) <<< 56) (ρ.get u &&& 0x7fffffffffffffff#64) _

/-- `nfPHR` from the word. -/
def nfV (u : Var Γ .u64) : Exp Γ (.tup [.u32, .f64, .f64]) := .let_ "ax" (.and (.var u) (.word 0x7fffffffffffffff#64)) nfPHRIR

theorem nfV_eval (u : Var Γ .u64) (ρ : Env Γ) {x : Binary64} (hu : ρ.get u = wd x) :
    (nfV u).evalP rw32 ρ = ((nfPHR x).1, (nfPHR x).2.1, (nfPHR x).2.2, ()) := by
  refine Eq.trans ?_ (nfPHRIR_eval x ρ)
  unfold nfV
  rw [let_ev]
  show nfPHRIR.evalP rw32 (.cons (t := .u64) ((ρ.get u : BitVec 64) &&& 0x7fffffffffffffff#64) ρ) = _
  rw [hu]; rfl

/-- `unpack` of an index and chunks. -/
def unpC {t : Ty} (a : Exp Γ (.tup [.u32, .u64, .u64, .u64])) (B : Exp (.u64 :: .u64 :: .u64 :: .u32 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.u32, .u64, .u64, .u64]) a B ["i", "n2", "n1", "n0"]

theorem unpC_ev {t : Ty} (a : Exp Γ (.tup [.u32, .u64, .u64, .u64])) (B : Exp (.u64 :: .u64 :: .u64 :: .u32 :: Γ) t) (ρ : Env Γ)
    {c : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64} (h : a.evalP rw32 ρ = (c.1, c.2.1, c.2.2.1, c.2.2.2, ())) :
    (unpC a B).evalP rw32 ρ = B.evalP rw32 (.cons (t := .u64) c.2.2.2 (.cons (t := .u64) c.2.2.1 (.cons (t := .u64) c.2.1 (.cons (t := .u32) c.1 ρ)))) := by
  show B.evalP rw32 (Env.pushT (a.evalP rw32 ρ) ρ) = _
  rw [h]; rfl

/-- `unpack` of an index and a pair. -/
def unpR {t : Ty} (a : Exp Γ (.tup [.u32, .f64, .f64])) (B : Exp (.f64 :: .f64 :: .u32 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.u32, .f64, .f64]) a B ["n", "rh", "rl"]

theorem unpR_ev {t : Ty} (a : Exp Γ (.tup [.u32, .f64, .f64])) (B : Exp (.f64 :: .f64 :: .u32 :: Γ) t) (ρ : Env Γ)
    {c : BitVec 32 × Binary64 × Binary64} (h : a.evalP rw32 ρ = (c.1, c.2.1, c.2.2, ())) :
    (unpR a B).evalP rw32 ρ = B.evalP rw32 (.cons c.2.2 (.cons c.2.1 (.cons (t := .u32) c.1 ρ))) := by
  show B.evalP rw32 (Env.pushT (a.evalP rw32 ρ) ρ) = _
  rw [h]; rfl

/-- `svP`, of the chunks. -/
def svIR (n2 n1 n0 : Var Γ .u64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "v2" (.add64 (.mul64 (.cvt64 (.var n2)) (.f64 wT53)) (.f64 wNH)) <|
  .let_ "v1" (.mul64 (.cvt64 (.var n1.succ)) (.f64 wT105)) <|
  .let_ "v0" (.mul64 (.cvt64 (.var n0.succ.succ)) (.f64 wT157)) <|
  .let_ "sv" (.add64 (v# 2) (v# 1)) <|
  .tcons (v# 0) (.tcons (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1)) .tnil)

theorem svIR_eval (n2 n1 n0 : Var Γ .u64) (ρ : Env Γ) :
    (svIR n2 n1 n0).evalP rw32 ρ = tP (svP (cvt64F (ρ.get n2)) (cvt64F (ρ.get n1)) (cvt64F (ρ.get n0))) := rfl

/-- `coldS`, on `[l, h]`. -/
def coldSB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "r" (.add64 (v# 1) (v# 0)) <| .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  .let_ "p" (maIR b (v# 0) (maIR b (v# 0) (.f64 0xbf2a01a01a01a01a) (.f64 0x3f81111111111111)) (.f64 0xbfc5555555555555)) <|
  .tcons (v# 2) (.tcons (.add64 (.mul64 (.mul64 (v# 2) (v# 1)) (v# 0)) (.add64 (.sub64 (v# 4) (v# 2)) (v# 3))) .tnil)

def coldSC (b : Bool) (h l : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["h", "l"]) (nm b "bessel_sin_small") .hot (coldSB b) (.tcons h (.tcons l .tnil))

theorem coldSC_eval (b : Bool) (h l : Exp Γ .f64) (ρ : Env Γ) :
    (coldSC b h l).evalP rw32 ρ = tP (coldS b (h.evalP rw32 ρ, l.evalP rw32 ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  show (coldSB b).evalP rw32 (.cons (l.evalP rw32 ρ) (.cons (h.evalP rw32 ρ) .nil)) = _
  simp only [coldSB, coldS, Exp.evalP, maIR_ev, Env.get]

/-- `coldS` of the pair at the place `e`. -/
def coldAt (b : Bool) (m : ℕ) (e : ℕ × ℕ) : Exp (SL.Ctx Γ m) (.tup [.f64, .f64]) := coldSC b (lvX m e.1) (lvX m e.2)

theorem coldAt_eval (b : Bool) (m : ℕ) {e : ℕ × ℕ} (ρ : Env (SL.Ctx Γ m)) (h1 : e.1 < m) (h2 : e.2 < m) :
    (coldAt b m e).evalP rw32 ρ = tP (coldS b (atP (lvs m ρ) e)) := by
  rw [coldAt, coldSC_eval, lvX_eval h1, lvX_eval h2, atP]

/-- The pair program of the argument and `coldS`. -/
def argIR (b : Bool) (cs : List (ℕ × ℕ)) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  peIR (Γ := Γ) b (cProg cs) 4 [(0, 1), (2, 3)] (coldAt b)

theorem argIR_eval (b : Bool) (cs : List (ℕ × ℕ)) (V Y : Binary64 × Binary64) (ρ : Env Γ) :
    (argIR b cs).evalP rw32 (.cons Y.2 (.cons Y.1 (.cons V.2 (.cons V.1 ρ)))) = tP (coldS b ((cProg cs).run b [V, Y])) := by
  refine peIR_eval (Γ := Γ) b (cProg cs) 4 [(0, 1), (2, 3)] (coldAt b) _ _ (by decide) fun m' ρ' e h a1 a2 ev => ?_
  rw [coldAt_eval b m' ρ' a1 a2, ev]
  rfl

/-- The pair with the sign of the index. -/
def sgIR (i : Var Γ .u32) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "sg" (.ult (.var i.succ.succ) (.word 128#32)) <|
  .tcons (.ite (v# 0) (v# 2) (.neg64 (v# 2))) (.tcons (.ite (v# 0) (v# 1) (.neg64 (v# 1))) .tnil)

theorem sgIR_eval (i : Var Γ .u32) (s : Binary64 × Binary64) (ρ : Env Γ) :
    (sgIR i).evalP rw32 (.cons s.2 (.cons s.1 ρ)) = tP (if 128 ≤ (ρ.get i : BitVec 32).toNat then (-s.1, -s.2) else s) := by
  show (if decide ((ρ.get i : BitVec 32).toNat < 128) then s.1 else -s.1, if decide ((ρ.get i : BitVec 32).toNat < 128) then s.2 else -s.2, ()) = _
  by_cases h : 128 ≤ (ρ.get i : BitVec 32).toNat
  · simp only [h, not_lt.2 h, decide_false, Bool.false_eq_true, ite_true, ite_false]
  · simp only [h, not_le.1 h, decide_true, ite_true, ite_false]

/-- The arguments of `argIR`. -/
def argV (b : Bool) (cs : List (ℕ × ℕ)) (Y ye : Var Γ .f64) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "Yh" (.var Y.succ.succ) <| .let_ "Yl" (.var ye.succ.succ.succ) <| argIR b cs

theorem argV_eval (b : Bool) (cs : List (ℕ × ℕ)) (Y ye : Var Γ .f64) (V : Binary64 × Binary64) (ρ : Env Γ) :
    (argV b cs Y ye).evalP rw32 (.cons V.2 (.cons V.1 ρ)) = tP (coldS b ((cProg cs).run b [V, (ρ.get Y, ρ.get ye)])) := by
  unfold argV
  rw [let_ev, let_ev]
  exact argIR_eval b cs V (ρ.get Y, ρ.get ye) ρ

/-- `coldC`. -/
def coldCIR (b : Bool) (cs : List (ℕ × ℕ)) (i : Var Γ .u32) (n2 n1 n0 : Var Γ .u64) (Y ye : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "The argument as a pair: the fraction of the reduction times pi/128, and the phase from Y = Y + y'.") <|
  unpP ["s", "t"] (unpP ["V", "vl"] (svIR n2 n1 n0) (argV b cs Y ye)) (sgIR i)

theorem coldCIR_eval (b : Bool) (cs : List (ℕ × ℕ)) (i : Var Γ .u32) (n2 n1 n0 : Var Γ .u64) (Y ye : Var Γ .f64) (ρ : Env Γ)
    {i' : BitVec 32} {a2 a1 a0 : BitVec 64} {y y' : Binary64} (hi : ρ.get i = i') (h2 : ρ.get n2 = a2) (h1 : ρ.get n1 = a1) (h0 : ρ.get n0 = a0)
    (hy : ρ.get Y = y) (hy' : ρ.get ye = y') :
    (coldCIR b cs i n2 n1 n0 Y ye).evalP rw32 ρ = tP (coldC b cs (i', a2, a1, a0) (y, y')) := by
  subst hi h2 h1 h0 hy hy'
  unfold coldCIR
  have h1 := svIR_eval n2 n1 n0 ρ
  rw [coldC_eq]
  dsimp only
  generalize svP _ _ _ = V at *
  have h2 := (unpP_ev ["V", "vl"] (svIR n2 n1 n0) (argV b cs Y ye) ρ h1).trans (argV_eval b cs Y ye V ρ)
  generalize coldS b ((cProg cs).run b [V, (ρ.get Y, ρ.get ye)]) = s at *
  have h3 := unpP_ev ["s", "t"] _ (sgIR i) ρ (p := s) h2
  rw [sgIR_eval] at h3
  exact h3

end
end Mathri.Special.BesselJ.F64
