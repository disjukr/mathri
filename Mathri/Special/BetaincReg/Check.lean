/-
The check of the fraction cut after `n` terms on a box, by packed integer polynomials in `u, v, s ≥ 0` (`Box`): `a = A/K`,
`b = B/K`, `x0 = X/Z`, `r = a + b`. With `T(n, k)` of `Mathri.Special.BetaincReg.Closed`, `gr` is

    D·Σ_k T(n, k)·x0^k·w^(n-k),

`D^-1·x0^n·T`-form of `q_n(x0/w)`, and `boxOK` checks, for `w = 1 + s`, that it is at least `(1+s)^m` times its value at
`s = 0`, that this is positive, and that `2^e·|c_n(x0)| ≤ q_n(x0)²`, or `2^e·a·|c_n(x0)| ≤ q_n(x0)²` (`wa`).
-/
module

public import Mathri.Special.BetaincReg.Pack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg

/-! The numbers. -/

noncomputable def dr (A K Z : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => dr A K Z n i * ((n - i) * (A + (n + i) * K) * Z)

noncomputable def gr (A K R X Z w : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => w ^ (i + 1) * dr A K Z n (i + 1) + -(i + 1) * (R + i * K) * X * gr A K R X Z w n i

/-- `(p + j0·K)·…·(p + (j0+n-1)·K)`. -/
noncomputable def pr (p K : ℝ) (j0 : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => pr p K j0 n * (p + (j0 + n) * K)

/-- `Π_(k<n) (R + k·K)·(B - (k+1)·K)·(k+1)·X²·(n-k)²`. -/
noncomputable def nr (B K R X : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => nr B K R X n k * ((R + k * K) * (B - (k + 1) * K) * ((k + 1) * (n - k) ^ 2) * X ^ 2)

/-! The packed polynomials. -/

structure Box where
  A : Pk
  B : Pk
  K : Pk
  X : Pk
  Z : Pk

def forceB {α : Type} (b : Box) (k : Box → α) : α :=
  forceP b.A fun A => forceP b.B fun B => forceP b.K fun K => forceP b.X fun X => forceP b.Z fun Z => k ⟨A, B, K, X, Z⟩

@[simp] theorem forceB_eq {α : Type} (b : Box) (k : Box → α) : forceB b k = k b := by simp [forceB]

/-- `p + c·K`. -/
def lk (p K : Pk) (c : ℤ) : Pk := addP p (smulP c K)

def prP (p K : Pk) (j0 : ℕ) : ℕ → Pk
  | 0 => cP 1
  | n + 1 => forceP (prP p K j0 n) fun q => mulP q (lk p K (j0 + n))

def nrP (b : Box) (R X2 : Pk) (n : ℕ) : ℕ → Pk
  | 0 => cP 1
  | k + 1 => forceP (nrP b R X2 n k) fun q =>
    mulP q (mulP (smulP ((k + 1) * (n - k) ^ 2) (mulP (lk R b.K k) (lk b.B b.K (-(k + 1))))) X2)

def powP (p : Pk) : ℕ → Pk
  | 0 => cP 1
  | n + 1 => forceP (powP p n) fun q => mulP q p

/-- `D`, `w^i`, `gr` for `w` and for `1`, after `i` steps. -/
def boxG {α : Type} (b : Box) (R w : Pk) (n : ℕ) : ℕ → (Pk → Pk → Pk → Pk → α) → α
  | 0, k => k (cP 1) (cP 1) (cP 1) (cP 1)
  | i + 1, k => boxG b R w n i fun D wi g g0 =>
    forceP (mulP D (mulP (smulP (n - i) (lk b.A b.K (n + i))) b.Z)) fun D' => forceP (mulP wi w) fun wi' =>
      forceP (mulP (smulP (-(i + 1)) (lk R b.K i)) b.X) fun T =>
        forceP (addP (mulP wi' D') (mulP T g)) fun g' => forceP (addP D' (mulP T g0)) fun g0' => k D' wi' g' g0'

def monoOK (B D E : ℕ) (b : Box) (n m : ℕ) : Bool := forceB b fun b =>
  forceP (addP b.A b.B) fun R => forceP (addP (cP 1) (sP B D E)) fun w =>
    boxG b R w n n fun _ _ g g0 =>
      nnP B D E (D * E * (n + 1)) (addP g0 (cP (-1))) && nnP B D E (D * E * (n + 1)) (addP g (smulP (-1) (mulP (powP w m) g0)))

def cmpOK (B D E : ℕ) (b : Box) (n e : ℕ) (wa : Bool) : Bool := forceB b fun b =>
  forceP (addP b.A b.B) fun R => forceP (mulP b.X b.X) fun X2 =>
    boxG b R (cP 1) n n fun _ _ _ g0 =>
      forceP (mulP (mulP g0 g0) (prP b.A b.K (bif wa then 1 else 0) (bif wa then n - 1 else n))) fun L =>
        forceP (smulP (2 ^ e : ℕ) (mulP (nrP b R X2 n n) (powP b.K (bif wa then n - 1 else n)))) fun N =>
          nnP B D E (D * E) (addP L N) && nnP B D E (D * E) (addP L (smulP (-1) N))

end Mathri.Special.BetaincReg
