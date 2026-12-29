/-
The program of a table row of the binary64 Bessel functions: `rowV` (`Rows.lean`), for any table of 128 rows of 16 words.
`rowCall pre b T a r` is the pair of the row `r mod 128` at `a`, as a C function `<pre>_row`; the polynomial is a function
that the tables share.
-/
module

public import Mathri.Special.BesselJ.F64.IRKit
public import Mathri.Special.BesselJ.F64.Rows
public import Mathri.Special.Logaddexp.F64.Fn

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)
open Mathri.Special.Logaddexp.F64 (t2sIR t2sIR_eval)

section
variable {Γ : List Ty}

/-- The sixteen arguments of `lV`. -/
abbrev p16 : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]

/-- `lOps` as a function. -/
def lBody (b : Bool) : Exp (SL.Ctx [] 16) .f64 := SL.compile (if b then lOps else lOpsN) 16 (SL.varIR _ 0)

theorem lBody_eval (b : Bool) (ρ : Env (SL.Ctx [] 16)) :
    (lBody b).evalP rw32 ρ = (SL.run (if b then lOps else lOpsN) (SL.vals 16 ρ)).getD 0 (SL.word 0) := by
  unfold lBody
  rw [SL.compile_eval, SL.varIR_run]

/-- The word `k` of the row that starts at `j`. -/
def wdIR (nT : String) (T : List (BitVec 64)) (j : Exp Γ .u32) (k : ℕ) : Exp Γ .f64 :=
  .ofBits64 (.table nT T (.iadd j (.word (BitVec.ofNat 32 k))))

theorem wdIR_eval (nT : String) {T : List (BitVec 64)} (hT : T.length = 2048) (j : Exp Γ .u32) {k : ℕ} (hk : k < 16) (ρ : Env Γ) (r : BitVec 32)
    (hj : j.evalP rw32 ρ = r <<< 4) : (wdIR nT T j k).evalP rw32 ρ = SL.word ((rowT16 T (r.toNat % 128)).getD k 0) := by
  have e : (r <<< 4 + BitVec.ofNat 32 k).toNat % T.length = 16 * (r.toNat % 128) + k := by
    rw [hT, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have l : 16 * (r.toNat % 128) + k < T.length := by omega
  have g : (rowT16 T (r.toNat % 128)).getD k 0 = (T.getD (16 * (r.toNat % 128) + k) 0).toNat := by
    unfold rowT16
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_eq_getElem l]
    rfl
  rw [g, ← e, ← hj]
  rfl

/-- `lV` from the words of the row that starts at `j`. -/
def lCall (b : Bool) (nT : String) (T : List (BitVec 64)) (j : Exp Γ .u32) (z pe e : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := p16) (params := ["h1", "c1l", "k2", "k3", "k4", "k5", "k6", "k7", "k8", "k9", "k10", "k11", "k12", "z", "pe", "e"])
    (nm b "bessel_row_low") .hot (lBody b)
    (.tcons (wdIR nT T j 2) <| .tcons (wdIR nT T j 4) <| .tcons (wdIR nT T j 5) <| .tcons (wdIR nT T j 6) <| .tcons (wdIR nT T j 7) <|
      .tcons (wdIR nT T j 8) <| .tcons (wdIR nT T j 9) <| .tcons (wdIR nT T j 10) <| .tcons (wdIR nT T j 11) <| .tcons (wdIR nT T j 12) <|
      .tcons (wdIR nT T j 13) <| .tcons (wdIR nT T j 14) <| .tcons (wdIR nT T j 15) <| .tcons z <| .tcons pe <| .tcons e .tnil)

theorem lCall_eval (b : Bool) (nT : String) (T : List (BitVec 64)) (j : Exp Γ .u32) (z pe e : Exp Γ .f64) (ρ : Env Γ) (w : ℕ → Binary64)
    (hw : ∀ k < 15, (wdIR nT T j (k + 1)).evalP rw32 ρ = w k) :
    (lCall b nT T j z pe e).evalP rw32 ρ = lV b w (z.evalP rw32 ρ) (pe.evalP rw32 ρ) (e.evalP rw32 ρ) := by
  unfold lV lIn
  rw [← hw 14 (by decide), ← hw 13 (by decide), ← hw 12 (by decide), ← hw 11 (by decide), ← hw 10 (by decide), ← hw 9 (by decide), ← hw 8 (by decide),
    ← hw 7 (by decide), ← hw 6 (by decide), ← hw 5 (by decide), ← hw 4 (by decide), ← hw 3 (by decide), ← hw 1 (by decide)]
  exact (call_ev (ps := p16) _ _ _ _ _ ρ).trans (lBody_eval b _)

end

/-- The pair, on `[e, s, p, c1h, z, j, r, a]`. -/
def rowEnd (b : Bool) (nT : String) (T : List (BitVec 64)) : Exp [.f64, .f64, .f64, .f64, .f64, .u32, .u32, .f64] (.tup [.f64, .f64]) :=
  .tcons (v# 1) (.tcons (lCall b nT T (v# 5) (v# 4) (mulEIR b (v# 4) (v# 3) (v# 2)) (v# 0)) .tnil)

theorem rowEnd_eval (b : Bool) (nT : String) (T : List (BitVec 64)) (e s p c z a : Binary64) (j r : BitVec 32) (w : ℕ → Binary64)
    (hw : ∀ k < 15, (wdIR nT T (Γ := [.f64, .f64, .f64, .f64, .f64, .u32, .u32, .f64]) (v# 5) (k + 1)).evalP rw32
      (.cons e (.cons s (.cons p (.cons c (.cons z (.cons (t := .u32) j (.cons (t := .u32) r (.cons a .nil)))))))) = w k) :
    (rowEnd b nT T).evalP rw32 (.cons e (.cons s (.cons p (.cons c (.cons z (.cons (t := .u32) j (.cons (t := .u32) r (.cons a .nil)))))))) =
      tP (s, lV b w z (mulE b z c p) e) := by
  have h := lCall_eval b nT T (Γ := [.f64, .f64, .f64, .f64, .f64, .u32, .u32, .f64]) (v# 5) (v# 4) (mulEIR b (v# 4) (v# 3) (v# 2)) (v# 0) _ w hw
  rw [mulEIR_eval] at h
  exact congrArg (fun l => ((s, l, ()) : (Ty.tup [.f64, .f64]).denote)) h

/-- `rowV`, on `[r, a]`. -/
def rowBody (b : Bool) (nT : String) (T : List (BitVec 64)) : Exp [.u32, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The function near the center c of the row r: h0 + h1 + z*(c1h + c1l) + z^2*(k2 + z*(k3 + ...)), z = a - c.") <|
  .let_ "j" (.shl (v# 0) 4) <|
  .let_ "z" (.sub64 (v# 2) (wdIR nT T (v# 0) 0)) <|
  .let_ "c1h" (wdIR nT T (v# 1) 3) <|
  .let_ "p" (.mul64 (v# 1) (v# 0)) <|
  unpP ["s", "e"] (t2sIR (wdIR nT T (v# 3) 1) (v# 0)) <|
  -- [e, s, p, c1h, z, j, r, a]
  rowEnd b nT T

theorem rowBody_eval (b : Bool) (nT : String) {T : List (BitVec 64)} (hT : T.length = 2048) (r : BitVec 32) (a : Binary64) :
    (rowBody b nT T).evalP rw32 (.cons (t := .u32) r (.cons a .nil)) = tP (rowV b T (r.toNat % 128) a) := by
  have W : ∀ {Γ : List Ty} (j : Exp Γ .u32) (ρ : Env Γ), j.evalP rw32 ρ = r <<< 4 → ∀ k < 15,
      (wdIR nT T j (k + 1)).evalP rw32 ρ = wf (rowT16 T (r.toNat % 128)).tail k := fun j ρ h k hk => by
    rw [wdIR_eval nT hT j (by omega) ρ r h]
    unfold wf
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_tail]
  have W0 : ∀ {Γ : List Ty} (j : Exp Γ .u32) (ρ : Env Γ), j.evalP rw32 ρ = r <<< 4 →
      (wdIR nT T j 0).evalP rw32 ρ = SL.word ((rowT16 T (r.toNat % 128)).headD 0) := fun j ρ h => by
    rw [wdIR_eval nT hT j (by omega) ρ r h]
    cases rowT16 T (r.toNat % 128) <;> rfl
  unfold rowV kerV
  generalize wf (rowT16 T (r.toNat % 128)).tail = w at *
  generalize SL.word ((rowT16 T (r.toNat % 128)).headD 0) = c at *
  unfold rowBody
  rw [note_ev, let_ev, let_ev]
  have z1 : (Exp.sub64 (v# 2) (wdIR nT T (Γ := [.u32, .u32, .f64]) (v# 0) 0)).evalP rw32
      (.cons (t := .u32) (r <<< 4) (.cons (t := .u32) r (.cons a .nil))) = a - c :=
    congrArg (fun t => a - t) (W0 (Γ := [.u32, .u32, .f64]) (v# 0) (.cons (t := .u32) (r <<< 4) (.cons (t := .u32) r (.cons a .nil))) rfl)
  refine (congrArg (fun z => Exp.evalP rw32 _ (Env.cons (t := .f64) z _)) z1).trans ?_
  generalize a - c = z
  rw [let_ev, W _ _ rfl 2 (by decide), let_ev]
  refine (unpP_ev _ _ _ _ (p := t2s (w 0) (z * w 2)) ((t2sIR_eval _ _ rw32 _).trans ?_)).trans ?_
  · rw [W _ _ rfl 0 (by decide)]; rfl
  · exact rowEnd_eval b nT T _ _ _ _ _ _ _ _ w fun k hk => W _ _ rfl k hk

section
variable {Γ : List Ty}

/-- The row `r mod 128` of `T` at `a`. -/
def rowCall (pre : String) (b : Bool) (nT : String) (T : List (BitVec 64)) (a : Exp Γ .f64) (r : Exp Γ .u32) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .u32]) (params := ["a", "r"]) (nm b (pre ++ "_row")) .hot (rowBody b nT T) (.tcons a (.tcons r .tnil))

theorem rowCall_eval (pre : String) (b : Bool) (nT : String) {T : List (BitVec 64)} (hT : T.length = 2048) (a : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) :
    (rowCall pre b nT T a r).evalP rw32 ρ = tP (rowV b T ((r.evalP rw32 ρ).toNat % 128) (a.evalP rw32 ρ)) :=
  (call_ev (ps := [.f64, .u32]) _ _ _ _ _ ρ).trans (rowBody_eval b nT hT _ _)

end

end Mathri.Special.BesselJ.F64
