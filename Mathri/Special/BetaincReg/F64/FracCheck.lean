/-
`monoOK` and `cmpOK` (`Mathri.Special.BetaincReg.Check`) with the sign check of `Mathri.Special.BetaincReg.F64.Big`, for fractions of
20 to 30 steps.
-/
module

public import Mathri.Special.BetaincReg.F64.Big
public import Mathri.Special.BetaincReg.Check

@[expose] public section

namespace Mathri.Special.BetaincReg

/-- `monoOK`. -/
def monoS (B D E : ℕ) (b : Box) (n m : ℕ) : Bool := forceB b fun b =>
  forceP (addP b.A b.B) fun R => forceP (addP (cP 1) (sP B D E)) fun w =>
    boxG b R w n n fun _ _ g g0 =>
      nnS B D E (D * E * (n + 1)) (addP g0 (cP (-1))) && nnS B D E (D * E * (n + 1)) (addP g (smulP (-1) (mulP (powP w m) g0)))

/-- `cmpOK` without the factor `1/a`. -/
def cmpS (B D E : ℕ) (b : Box) (n e : ℕ) : Bool := forceB b fun b =>
  forceP (addP b.A b.B) fun R => forceP (mulP b.X b.X) fun X2 =>
    boxG b R (cP 1) n n fun _ _ _ g0 =>
      forceP (mulP (mulP g0 g0) (prP b.A b.K 0 n)) fun L =>
        forceP (smulP (2 ^ e : ℕ) (mulP (nrP b R X2 n n) (powP b.K n))) fun N =>
          nnS B D E (D * E) (addP L N) && nnS B D E (D * E) (addP L (smulP (-1) N))

theorem monoS_eq : monoS = monoOK := by
  funext B D E b n m
  simp only [monoS, monoOK, nnS_eq]

theorem cmpS_eq (B D E : ℕ) (b : Box) (n e : ℕ) : cmpS B D E b n e = cmpOK B D E b n e false := by
  simp only [cmpS, cmpOK, nnS_eq, Bool.cond_false]

end Mathri.Special.BetaincReg
