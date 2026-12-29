/-
The checks by the kernel for `Mathri.Special.BetaincReg.UniG`: the table of `G` against the polynomials of `1/G(z)`, and the fraction
of 8 terms.
-/
module

public import Mathri.Special.BetaincReg.UniCheck
public import Mathri.Special.BetaincReg.Boxes

@[expose] public section

namespace Mathri.Special.BetaincReg

/-- `75246796800` times the coefficients of `1/G` in `1/z`, times `2^(6-k)` and `4^(6-k)`. -/
def gA : List ℤ := [4815794995200, -200658124800, 4180377600, 1614090240, -69068160, -117992880, 5246819]
def gB : List ℤ := [308210879692800, -6421059993600, 66886041600, 12912721920, -276272640, -235985760, 5246819]

section
variable {α : Type} (A : Alg α)

/-- `d^k`. -/
def pwA (d : α) : ℕ → α
  | 0 => A.c 1
  | n + 1 => A.mul (pwA d n) d

/-- `d^(n-1)` times the table of `n` rows at `x/d`. -/
def tabH {β : Type} (x d : α) (F : β → α) : List β → α
  | [] => A.c 0
  | [a] => F a
  | a :: l => A.fo (tabH x d F l) fun q => A.add (A.mul (F a) (pwA A d l.length)) (A.mul x q)

/-- `d^6·(1/2^30 ± (gR·γ(1/r) - γ(1/a)·γ(1/b)))` times `L²·2^62`, for `C = c·d`, `d = 1 + τ·m`: `2/a = C` and `2/b = C·(1-τ·m)/d`, or
the other way round. -/
def gChk (σ τ : ℤ) (C m : α) : α :=
  A.add (A.mul (A.c (75246796800 ^ 2 * 2 ^ 32 : ℕ)) (pwA A (A.add (A.c 1) (A.sm τ m)) 6)) (A.sm σ (A.add
    (A.sm (75246796800 : ℕ) (A.mul (tabH A C (A.add (A.c 1) (A.sm τ m)) (t1 A m) gT) (t1 A (A.mul C (A.add (A.c 1) (A.sm (-τ) m))) gB)))
    (A.sm (-1) (A.sm (2 ^ 50 : ℕ) (A.mul (t1 A C gA) (tabH A (A.mul C (A.add (A.c 1) (A.sm (-τ) m))) (A.add (A.c 1) (A.sm τ m)) A.c gA))))))
end

def gb1 : Bx := ⟨400, 40, 80, ⟨1, 0, 4, 1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 0, 1, 0⟩⟩
def gb2 : Bx := ⟨400, 40, 80, ⟨1, 0, 4, 1⟩, ⟨0, -1, 1, 1⟩, ⟨0, 0, 1, 0⟩⟩
def gk (b : Bx) (τ : ℤ) : Bool :=
  hnn b 3200 (gChk (Alg.du b) 1 τ (dx b) (dy b)).v && hnn b 3200 (gChk (Alg.du b) (-1) τ (dx b) (dy b)).v
theorem kg1 : gk gb1 1 = true := by decide +kernel
theorem kg2 : gk gb2 (-1) = true := by decide +kernel

theorem k8 : (monoOK 420 32 32 ((uu bA 8 8).box 420 32) 8 0 && cmpOK 1000 80 80 ((uu bA 8 8).box 1000 80) 8 30 false) = true := by
  decide +kernel

end Mathri.Special.BetaincReg
