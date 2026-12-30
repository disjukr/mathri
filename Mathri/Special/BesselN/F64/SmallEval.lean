/-
The value of `powB` (`powJ_eval`, `powY_eval`): its lines before and after the kernels.
-/
module

public import Mathri.Special.BesselN.F64.SmallSum
public import Mathri.Special.BesselN.F64.SmallSplit
public import Mathri.Special.BesselN.F64.SmallKer

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Special.BesselJ.F64
open Mathri.IR.SL (word Ctx)
open Mathri.Special.Expint.F64 (bw)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- `n·e + 2000`, at least 0. -/
def kdV (N : BitVec 64) : BitVec 64 := (if decide (N.toNat < (0xff830#64).toNat) = true then 0xff830#64 else N) - 0xff830#64

/-- `k`, at most `a`. -/
def capV (a k : BitVec 64) : BitVec 64 := if decide (a.toNat < k.toNat) = true then a else k

/-- `2000 - n·e`, at most 4000. -/
def kuV (N : BitVec 64) : BitVec 64 := capV 4000#64 (0x1007d0#64 - N)

/-- `max(2·n·e, -1000)` as an exponent field. -/
def e3V (N : BitVec 64) : BitVec 64 := (if decide ((N <<< 1).toNat < (0x1ffc18#64).toNat) = true then 0x1ffc18#64 else N <<< 1) - 0x1ffc01#64

/-- The call of a kernel of the rows. -/
private theorem call_row {Γ : List Ty} {t : Ty} (nm : String) (hh : Inline) (p : List String) (K : Exp (Ctx [.u32] 3) t) (i : Exp Γ .u32) (x h l : Exp Γ .f64) (ρ : Env Γ)
    {n : ℕ} {X : Binary64} {P : Binary64 × Binary64} {z : t.denote} (hi : i.evalP rw32 ρ = BitVec.ofNat 32 n - 2#32) (hx : x.evalP rw32 ρ = X) (h1 : h.evalP rw32 ρ = P.1)
    (h2 : l.evalP rw32 ρ = P.2) (hz : K.evalP rw32 (renv n X P) = z) :
    (Exp.call (ps := [.u32, .f64, .f64, .f64]) nm hh K (.tcons i (.tcons x (.tcons h (.tcons l .tnil)))) p).evalP rw32 ρ = z := by
  refine (call_ev (ps := [.u32, .f64, .f64, .f64]) _ _ _ _ _ _).trans (Eq.trans (congrArg (fun ρ : Env (Ctx [.u32] 3) => K.evalP rw32 ρ) ?_) hz)
  show (Env.cons (t := .f64) (l.evalP rw32 ρ) (.cons (t := .f64) (h.evalP rw32 ρ) (.cons (t := .f64) (x.evalP rw32 ρ) (.cons (t := .u32) (i.evalP rw32 ρ) .nil))) : Env (Ctx [.u32] 3)) = _
  rw [hi, hx, h1, h2]

private theorem sc2E_eval {Γ : List Ty} (k : BitVec 64) (a : Binary64) (ρ : Env Γ) : (sc2E (Γ := Γ)).evalP rw32 (.cons (t := .u64) k (.cons a ρ)) = sc2V k a := by
  unfold sc2E sc2V pw
  rw [let_ev]
  rfl

private theorem jEnd_eval {Γ : List Ty} (l h : Binary64) (N : BitVec 64) (ρ : Env Γ) : (jEnd (Γ := Γ)).evalP rw32 (.cons l (.cons h (.cons (t := .u64) N ρ))) = sc2V (kdV N) (h + l) := by
  unfold jEnd kdV
  rw [let_ev, let_ev, note_ev, sc2E_eval]
  rfl

/-- What follows the powers, for `J_n`. -/
private theorem restJ (b : Bool) {n : ℕ} (h : n ≤ 15) (h2 : 2 ≤ n) (t x : Binary64) (P : Binary64 × Binary64) (N e u : BitVec 64) (s : Bool) (nm : String) (hh : Inline) (p : List String) :
    (Exp.let_ "ne1" (v# 3) (.unpack (ts := f64s 2) (names := ["Jh", "Jl"])
      (.call (ps := [.u32, .f64, .f64, .f64]) (params := p) nm hh (kerE 3 2 pjLd (pjK b)) (.tcons (v# 3) (.tcons (v# 9) (.tcons (v# 2) (.tcons (v# 1) .tnil))))) jEnd) :
      Exp [.f64, .f64, .u32, .u64, .f64, .u64, .u64, .bool, .f64, .u32] .f64).evalP rw32
      (.cons P.2 (.cons P.1 (.cons (t := .u32) (BitVec.ofNat 32 n - 2#32) (.cons (t := .u64) N (.cons t (.cons (t := .u64) e (.cons (t := .u64) u (.cons (t := .bool) s
        (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil)))))))))) = sc2V (kdV N) ((jkV b n x P).1 + (jkV b n x P).2) := by
  refine (let_ev _ _ _).trans ?_
  refine (unp_ev (p := jkV b n x P) _ _ _ _ ?_).trans ?_
  · exact call_row _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl (kj_eval b h h2 x P)
  · exact jEnd_eval _ _ _ _

theorem powJ_eval (b : Bool) (W : Log2.L64Words) {n : ℕ} (h : n ≤ 15) (h2 : 2 ≤ n) (x : Binary64) :
    (powB b false W).evalP rw32 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil)) =
      sc2V (kdV (neV x (BitVec.ofNat 32 n))) ((jkV b n x (ptV b n (tmV x))).1 + (jkV b n x (ptV b n (tmV x))).2) := by
  unfold powB
  rw [note_ev, let_ev, let_ev, let_ev, let_ev, let_ev, let_ev]
  refine (unp_ev (p := ptV b n (tmV x)) _ _ _ _ (call_pow b n (tmV x) x _ _ _ _ _ _ _ _)).trans ?_
  rw [ite_eq_right Bool.false_ne_true]
  exact restJ b h h2 (tmV x) x (ptV b n (tmV x)) (neV x (BitVec.ofNat 32 n)) (eV x) (uV x) (subV x) _ _ _

theorem lt_ite {x w : Binary64} {α : Type} {a c : α} : (if decide (x < w) = true then a else c) = if x < w then a else c := by
  by_cases h : x < w
  · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]

private theorem lv {Γ : List Ty} {nm : String} {t r : Ty} {v : t.denote} (e : Exp Γ t) (B : Exp (t :: Γ) r) (ρ : Env Γ) (h : e.evalP rw32 ρ = v) :
    (Exp.let_ nm e B).evalP rw32 ρ = B.evalP rw32 (.cons v ρ) := by rw [let_ev, h]

private theorem cap_ev {Γ : List Ty} (a : BitVec 64) (e : Exp Γ .u64) (ρ : Env Γ) {k : BitVec 64} (h : e.evalP rw32 ρ = k) :
    (Exp.ite (.ult (.word a) e) (.word a) e).evalP rw32 ρ = capV a k := by rw [← h]; rfl

private theorem sub_ev {Γ : List Ty} (a : BitVec 64) (e : Exp Γ .u64) (ρ : Env Γ) {k : BitVec 64} (h : e.evalP rw32 ρ = k) :
    (Exp.isub (.word a) e).evalP rw32 ρ = a - k := by rw [← h]; rfl

private theorem tail_ev {Γ : List Ty} (m : Note) (k K : BitVec 64) (a : Binary64) (ρ : Env Γ) :
    (Exp.let_ "a1" (v# 2) (.let_ "k1" (v# 1) (.note m sc2E)) : Exp (.u64 :: .u64 :: .f64 :: Γ) .f64).evalP rw32 (.cons (t := .u64) k (.cons (t := .u64) K (.cons a ρ))) = sc2V k a := by
  rw [let_ev, let_ev, note_ev]
  exact sc2E_eval k a _

/-- `yEnd` on `[Y.l, Y.h, J.l, J.h, ne, x, …]`. -/
private theorem yEnd_eval {Γ : List Ty} (b : Bool) (W : Log2.L64Words) (Y J : Binary64 × Binary64) (N : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (yEnd (Γ := Γ) b W).evalP rw32 (.cons Y.2 (.cons Y.1 (.cons J.2 (.cons J.1 (.cons (t := .u64) N (.cons x ρ)))))) = sc2V (kuV N) (Y.1 + (Y.2 + clV b W x J * pV2 (e3V N))) := by
  unfold yEnd kuV
  refine (note_ev _ _).trans ((unp_ev (p := lnPair b W (xhV x)) _ _ _ _ ?_).trans ?_)
  · refine (let_ev _ _ _).trans ((lnPairIR_eval b W rw32 _ _).trans ?_)
    refine congrArg (fun z : Binary64 => ((lnPair b W z).1, (lnPair b W z).2, ())) ?_
    unfold xhV
    exact lt_ite
  · refine (lv (v := clV b W x J) _ _ _ rfl).trans ?_
    refine (lv (t := .u64) (v := N <<< 1) _ _ _ rfl).trans ?_
    refine (lv (t := .u64) (v := e3V N) _ _ _ rfl).trans ?_
    refine (lv (v := Y.1 + (Y.2 + clV b W x J * pV2 (e3V N))) _ _ _ rfl).trans ?_
    generalize Y.1 + (Y.2 + clV b W x J * pV2 (e3V N)) = A
    refine (lv (t := .u64) (v := 0x1007d0#64 - N) _ _ _ (sub_ev _ _ _ rfl)).trans ?_
    generalize 0x1007d0#64 - N = K
    refine (lv (t := .u64) (v := capV 4000#64 K) _ _ _ (cap_ev (k := K) _ _ _ rfl)).trans ?_
    generalize capV 4000#64 K = k
    exact tail_ev _ k K A _

/-- What follows the powers, for `Y_n`. -/
private theorem restY (b : Bool) (W : Log2.L64Words) {n : ℕ} (h : n ≤ 15) (h2 : 2 ≤ n) (t x : Binary64) (P : Binary64 × Binary64) (N e u : BitVec 64) (s : Bool) (nm nm' : String)
    (hh hh' : Inline) (p p' : List String) :
    (Exp.let_ "x1" (v# 8) <| .let_ "ne1" (v# 4) <| (.unpack (ts := f64s 2) (names := ["Jh", "Jl"])
      (.call (ps := [.u32, .f64, .f64, .f64]) (params := p) nm hh (kerE 3 2 pjLd (pjK b)) (.tcons (v# 4) (.tcons (v# 1) (.tcons (v# 3) (.tcons (v# 2) .tnil))))) <|
      .unpack (ts := f64s 2) (names := ["Yh", "Yl"])
      (.call (ps := [.u32, .f64, .f64, .f64]) (params := p') nm' hh' (kerE 3 2 pyLd (pyK b)) (.tcons (v# 6) (.tcons (v# 3) (.tcons (v# 5) (.tcons (v# 4) .tnil))))) (yEnd b W)) :
      Exp [.f64, .f64, .u32, .u64, .f64, .u64, .u64, .bool, .f64, .u32] .f64).evalP rw32
      (.cons P.2 (.cons P.1 (.cons (t := .u32) (BitVec.ofNat 32 n - 2#32) (.cons (t := .u64) N (.cons t (.cons (t := .u64) e (.cons (t := .u64) u (.cons (t := .bool) s
        (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil)))))))))) =
      sc2V (kuV N) ((ykV b n x P).1 + ((ykV b n x P).2 + clV b W x (jkV b n x P) * pV2 (e3V N))) := by
  refine (let_ev _ _ _).trans ((let_ev _ _ _).trans ?_)
  refine (unp_ev (p := jkV b n x P) _ _ _ _ ?_).trans ?_
  · exact call_row _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl (kj_eval b h h2 x P)
  refine (unp_ev (p := ykV b n x P) _ _ _ _ ?_).trans ?_
  · exact call_row _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl (ky_eval b h h2 x P)
  · exact yEnd_eval b W (ykV b n x P) (jkV b n x P) N x _

theorem powY_eval (b : Bool) (W : Log2.L64Words) {n : ℕ} (h : n ≤ 15) (h2 : 2 ≤ n) (x : Binary64) :
    (powB b true W).evalP rw32 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil)) =
      sc2V (kuV (neV x (BitVec.ofNat 32 n))) ((ykV b n x (ptV b n (tmV x))).1 +
        ((ykV b n x (ptV b n (tmV x))).2 + clV b W x (jkV b n x (ptV b n (tmV x))) * pV2 (e3V (neV x (BitVec.ofNat 32 n))))) := by
  unfold powB
  rw [note_ev, let_ev, let_ev, let_ev, let_ev, let_ev, let_ev]
  refine (unp_ev (p := ptV b n (tmV x)) _ _ _ _ (call_pow b n (tmV x) x _ _ _ _ _ _ _ _)).trans ?_
  rw [ite_eq_left rfl]
  exact restY b W h h2 (tmV x) x (ptV b n (tmV x)) (neV x (BitVec.ofNat 32 n)) (eV x) (uV x) (subV x) _ _ _ _ _ _

end Mathri.Special.BesselN.F64
