/-
A binary64 program of the caller's mode made of two (`Fn1D.hot`): `g` where the word of `|x|` is below `b`,
which most inputs are, and `far` elsewhere. `far` is a function of its own in the C, so that `g` runs as
fast as it does alone.
-/
module

public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- `g` on the `x` with the word of `|x|` below `b`, `far` on the others; `farName` is the C name of `far`'s
function. -/
def Fn1D.hot (g : Fn1D) (b : BitVec 64) (far : Fn1D) (farName name : String) : Fn1D :=
  ⟨name, .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word b)) true) g.body
    (.call (ps := [.f64]) (params := ["x"]) farName .dontCare far.body (.tcons (v# 0) .tnil))⟩

theorem Fn1D.hot_runM (g : Fn1D) (b : BitVec 64) (far : Fn1D) (farName name : String) (m : Mode) (x : Binary64) :
    (g.hot b far farName name).runM m x = if alt64Cond b x then g.runM m x else far.runM m x := by
  unfold Fn1D.hot Fn1D.runM
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  rfl

/-- Behind the rounding-mode guard it does on every `x` what `g` or what `far` does there. -/
theorem Fn1D.runAlt64_hot (f g : Fn1D) {b c : BitVec 64} (far : Fn1D) (farName name : String) (m : Mode)
    (h : b.toNat ≤ c.toNat) (x : Binary64) :
    f.runAlt64 (g.hot b far farName name) c m x = f.runAlt64 g b m x ∨
      f.runAlt64 (g.hot b far farName name) c m x = f.runAlt64 far c m x := by
  unfold Fn1D.runAlt64
  rw [Fn1D.hot_runM]
  by_cases hb : alt64Cond b x
  · have hc : alt64Cond c x := lt_of_lt_of_le hb h
    simp only [hb, hc, and_true, ↓reduceIte, true_or]
  · simp only [hb, ↓reduceIte, or_true]

end Mathri.IR
