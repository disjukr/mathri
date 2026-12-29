/-
**The programs of `gamma_p` and `gamma_q` in binary64** (`gammaFn`) compute `pqF` (`gammaFn_run`), with the rows of the tables `T`.
-/
module

public import Mathri.Special.GammaInc.F64.IRCore
public import Mathri.Special.GammaInc.F64.Ties
public import Mathri.Special.GammaInc.F64.Cold

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 FloatLib.Floats

/-- `P` (`c = false`) or `Q` as a word. -/
def cw32 (c : Bool) : BitVec 32 := if c then 1#32 else 0#32

/-- The row, as the program selects it. -/
private theorem row_eq (a x : Binary64) :
    (if decide (a < one) = true then (if decide (d64 4616189618054758400 < x) = true then 6#32 else 5#32)
      else if decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) >>> 52).setWidth 32 - 1023#32).toNat < (4#32).toNat) = true
        then (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) >>> 52).setWidth 32 - 1023#32 else 4#32) = rowR a x := by
  unfold rowR; simp only [decide_eq_true_eq]

private theorem far_eq (a A x : Binary64) :
    decide (d64 4616189618054758400 * A < if decide ((if decide (a < one) = true then d64 13830554455654793216 else
      x * if decide (A < d64 4625196817309499392) = true then d64 4611686018427387904 else d64 4616189618054758400) < A) = true then d64 9110782046170513408 else x) =
      !midF a A x := by
  unfold midF; simp only [decide_eq_true_eq, Bool.not_not]

/-- What `restT` makes of the two words and the exponential. -/
private def endT (f : Bool) (K : Ker64) (E El : Binary64) (sm gt same : Bool) (m : Binary64 × Binary64 × Binary64 × Binary64 × Unit) : Binary64 :=
  if decide (((if sm = true then 1#32 else 0#32) + (if gt = true then 0#32 else 1#32)) + ((if same = true then 0#32 else 1#32) + (if decide (E < one) = true then 1#32 else 0#32)) = 4#32) = true then
    qhT E El (K (-E)).1 (K (-E)).2.1 (K (-E)).2.2 m.2.2.1 m.2.2.2.1
  else if same = true then tailE f K E El m.1 m.2.1 else comp (tailE f K E El m.1 m.2.1)

/-- The choice of the small `Q`, made of selects. -/
private theorem sw_eq : ∀ sm gt same l : Bool, decide (((if sm = true then 1#32 else 0#32) + (if gt = true then 0#32 else 1#32)) + ((if same = true then 0#32 else 1#32) + (if l = true then 1#32 else 0#32)) = 4#32) =
    if same = true then false else if sm = true then (if gt = true then false else l) else false := by decide

private theorem restT_eq (f : Bool) (K : Ker64) (T : Tabs) (a A ia x E El : Binary64) (sm gt same : Bool) (r : BitVec 32) (far : Bool)
    (hr : (if sm = true then (if decide (d64 4616189618054758400 < x) = true then 6#32 else 5#32)
      else if decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) >>> 52).setWidth 32 - 1023#32).toNat < (4#32).toNat) = true
        then (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) >>> 52).setWidth 32 - 1023#32 else 4#32) = r)
    (hf : decide (d64 4616189618054758400 * A < if decide ((if sm = true then d64 13830554455654793216 else
      x * if decide (A < d64 4625196817309499392) = true then d64 4611686018427387904 else d64 4616189618054758400) < A) = true then d64 9110782046170513408 else x) = far) :
    restT f K T a A ia x E El sm gt same = endT f K E El sm gt same (if far = true then (if gt = true then fracT f T a A ia (ExecFloat.Binary.sqrt A) x r sm
      else serT f T a A ia (ExecFloat.Binary.sqrt A) x r sm) else temT f T A ia (ExecFloat.Binary.sqrt A) x E El r gt) := by
  subst hr; subst hf; rfl

private theorem endT_eq (f : Bool) (K : Ker64) (E El : Binary64) (sm gt same : Bool) (m : Binary64 × Binary64 × Binary64 × Binary64 × Unit) :
    endT f K E El sm gt same m = if (if same = true then false else if sm = true then (if gt = true then false else decide (E < one)) else false) = true then
      qhT E El (K (-E)).1 (K (-E)).2.1 (K (-E)).2.2 m.2.2.1 m.2.2.2.1
      else if same = true then tailE f K E El m.1 m.2.1 else comp (tailE f K E El m.1 m.2.1) := by
  unfold endT; rw [sw_eq]

/-- **The core.** -/
theorem coreT_eq (f : Bool) (K : Ker64) {T : Tabs} (hE : T.ErOk) (hL : T.LogOk) (c : Bool) (a x xN : Binary64) (off : BitVec 64) :
    coreT f K T a x xN off (cw32 c) = kerF f K (rowsOf T) c a x xN off := by
  have hA : (if decide (a < one) = true then one else a) = if a < one then one else a := if_congr decide_eq_true_iff rfl rfl
  have hc : ∀ g : Bool, decide ((if g = true then 1#32 else 0#32) = cw32 c) = decide (g = c) := by revert c; decide
  have h1 : coreT f K T a x xN off (cw32 c) = (let A := if a < one then one else a
      let e := expoT f T a A (one / A) x xN off (decide (a < one))
      if decide (d64 4649764305120526336 < e.1) = true then (if decide (decide (A < x) = c) = true then d64 0 else one)
      else restT f K T a A (one / A) x e.1 e.2.1 (decide (a < one)) (decide (A < x)) (decide (decide (A < x) = c))) := by
    rw [← hA]
    dsimp only
    rw [← hc]; rfl
  rw [h1]
  unfold kerF
  dsimp only
  generalize hAd : (if a < one then one else a) = A
  rw [expoT_eq f hL]
  dsimp only
  generalize eF f a A (one / A) x xN off = e
  simp only [decide_eq_true_eq]
  refine if_congr Iff.rfl rfl ?_
  rw [restT_eq f K T a A (one / A) x e.1 e.2 (decide (a < one)) (decide (A < x)) (decide (decide (A < x) = c)) (rowR a x) (!midF a A x) (row_eq a x) (far_eq a A x)]
  rw [fracT_eq, serT_eq, temT_eq f hE]
  dsimp only
  by_cases hs : a < one
  · rw [ite_eq_left hs] at hAd
    subst hAd
    rw [mid_small hs]
    by_cases hg : one < x <;> cases c <;>
      simp only [endT_eq, hs, hg, decide_true, decide_false, ite_true, ite_false, Bool.not_false, Bool.false_eq_true, reduceCtorEq, decide_eq_true_eq]
    rw [qhT_eq f]
  · cases hm : midF a A x <;> by_cases hg : A < x <;> cases c <;>
      simp only [endT_eq, hs, hg, decide_true, decide_false, ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, reduceCtorEq]

/-! ## The other arguments -/

private theorem cw_eq (c : Bool) : decide (cw32 c = 1#32) = c := by revert c; decide
private theorem cw_eq' (g : Prop) [Decidable g] (c : Bool) : decide ((if g then 1#32 else 0#32) = cw32 c) = decide (decide g = c) := by
  by_cases h : g <;> cases c <;> simp [h, cw32]

private def coldG (f : Bool) (K : Ker64) (T : Tabs) (a x : Binary64) (w : BitVec 32) (u v : BitVec 64) : Binary64 :=
  if (if decide (wInf.toNat < u.toNat) = true then true else if decide (wInf.toNat < v.toNat) = true then true
      else if decide (u = v) = true then (if decide (u = 0#64) = true then true else decide (u = wInf)) else false) = true then d64 0x7ff8000000000000
  else if decide (u = 0#64) = true then (if decide (w = 1#32) = true then d64 0 else one)
  else if (if decide (w2p498.toNat < u.toNat) = true then true else decide (w2p498.toNat < v.toNat)) = true then
    (if decide (u = v) = true then d64 4602678819172646912 else if decide ((if decide (v.toNat < u.toNat) = true then 1#32 else 0#32) = w) = true then one else d64 0)
  else if decide (v = 0#64) = true then (if decide (w = 1#32) = true then one else d64 0)
  else cold2T f K T a x u v w

private theorem cold2_eq (f : Bool) (K : Ker64) {T : Tabs} (hE : T.ErOk) (hL : T.LogOk) (c : Bool) (a x : Binary64) (u v : BitVec 64) :
    cold2T f K T a x u v (cw32 c) =
    (let t := decide (v.toNat < w2m460.toNat)
    if (if t then decide ((0x4008000000000000#64).toNat ≤ u.toNat) else false) = true then (if c then one else d64 0)
    else
      let xN := if t then x * d64 0x6570000000000000 else x
      let off := if t then 600#64 else 0#64
      if u.toNat < w2m460.toNat then
        (let p := decide (u.toNat < (0x0fd0000000000000#64).toNat)
        if c then kerF f K (rowsOf T) c (a * if p then d64 0x66b0000000000000 else d64 0x5350000000000000) x xN off * (if p then d64 0x1930000000000000 else d64 0x2c90000000000000)
          else one)
      else kerF f K (rowsOf T) c a x xN off) := by
  unfold cold2T bnd
  beta_reduce
  rw [coreT_eq f K hE hL, cw_eq]
  dsimp only
  have e : (if decide (v.toNat < (0x2330000000000000#64).toNat) = true then (if decide (u.toNat < (0x4008000000000000#64).toNat) = true then false else true) else false) =
      if decide (v.toNat < w2m460.toNat) = true then decide ((0x4008000000000000#64).toNat ≤ u.toNat) else false := by
    refine if_congr Iff.rfl ?_ rfl
    by_cases h : u.toNat < (0x4008000000000000#64).toNat
    · rw [ite_eq_left (decide_eq_true h), decide_eq_false (not_le.2 h)]
    · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact h), decide_eq_true (not_lt.1 h)]
  rw [e]
  refine if_congr Iff.rfl rfl ?_
  by_cases h : u.toNat < w2m460.toNat
  · have h' : u.toNat < (0x2330000000000000#64).toNat := h
    simp only [h, h', decide_true, ite_true]; rfl
  · have h' : ¬ u.toNat < (0x2330000000000000#64).toNat := h
    simp only [h, h', decide_false, ite_false, Bool.false_eq_true]; rfl

theorem coldT_eq (f : Bool) (K : Ker64) {T : Tabs} (hE : T.ErOk) (hL : T.LogOk) (c : Bool) (a x : Binary64) : coldT f K T a x (cw32 c) = coldF f K (rowsOf T) c a x := by
  have hm : ∀ w : BitVec 64, (if decide (w = 0x8000000000000000#64) = true then 0x0#64 else w) = magW w := fun w => if_congr decide_eq_true_iff rfl rfl
  have h : coldT f K T a x (cw32 c) = coldG f K T a x (cw32 c) (magW (bits64 a)) (magW (bits64 x)) := by rw [← hm, ← hm]; rfl
  rw [h]
  unfold coldF coldG
  generalize magW (bits64 a) = u
  generalize magW (bits64 x) = v
  dsimp only
  rw [cold2_eq f K hE hL, cw_eq]
  simp only [decide_eq_true_eq, cw_eq']

/-- **`pqF`.** -/
theorem pqT_eq (f : Bool) (K : Ker64) {T : Tabs} (hE : T.ErOk) (hL : T.LogOk) (c : Bool) (a x : Binary64) : pqT f K T a x (cw32 c) = pqF f K (rowsOf T) c a x := by
  have h : pqT f K T a x (cw32 c) = if okW (bits64 a) (bits64 x) = true then coreT f K T a x x 0#64 (cw32 c) else coldT f K T a x (cw32 c) := by
    unfold pqT bnd okW
    simp only [decide_eq_true_eq]; rfl
  rw [h, coreT_eq f K hE hL, coldT_eq f K hE hL]; rfl

/-- **The program**: `gamma_p` (`c = false`) or `gamma_q`. -/
def gammaFn (f : Bool) (KI : Ker64IR) (T : Tabs) (c : Bool) (name : String) : Fn2D :=
  ⟨name, .let_ "wq" (.word (cw32 c)) (pqIR f KI T (.succ (.succ .zero)) (.succ .zero) .zero)⟩

theorem gammaFn_run (f : Bool) {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) {T : Tabs} (hE : T.ErOk) (hL : T.LogOk) (c : Bool) (name : String) (a x : Binary64) :
    (gammaFn f KI T c name).run a x = pqF f K (rowsOf T) c a x :=
  (pqIR_eval he _ _ _ _).trans (pqT_eq f K hE hL c a x)

end Mathri.Special.GammaInc.F64
