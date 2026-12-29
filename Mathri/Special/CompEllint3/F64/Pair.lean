/-
The complete elliptic integral of the third kind in binary64 before its last rounding (`compS`): a pair `v` and two signed powers of
two with `Π(n, k²) = V s₁ s₂` exactly and `v` near `V` (`PairOk`).

For `|n| ≤ max(k, 2^-90)` it is `cJ(1, b, P, 1, 1/P)` with `P² = 1 - n`, elsewhere it comes from `J = cJ(1, b, P, 0, 1/P)` with
`P² = 1 - k²/n`: `-(k²/n) J` past the pole, and before it `(π/2)/√((1 - n) P²) - (k²/n) J` (`Mathri.Real.compPi_lt`, `compPi_gt`,
`compPi_far`). `A` and `W` are taken times `P²`, which leaves them of the size of 1, and `n` times a power of four, which leaves
`|n| ≥ 1` in `[2, 8)`.
-/
module

public import Mathri.Special.CompEllint3.F64.Step
public import Mathri.Special.F64.EllAccS
public import Mathri.Special.F64.EllMain
public import Mathri.Special.Real.EllP

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wSgn)

/-- One of two pairs. -/
def cSel (c : Bool) (p q : Pair) : Pair := (if c then p.1 else q.1, if c then p.2 else q.2)

/-- `|n|`; a power of four that brings `|n| ≥ 1` into `[2, 8)`, its root, the former with the sign of `n`, the latter with the
opposite sign, and `|n|` scaled. -/
structure CSc where
  an : Binary64
  r4 : Binary64
  r : Binary64
  sr : Binary64
  j : Binary64
  h : Binary64

@[inherit_doc CSc]
def cSc (n : Binary64) : CSc :=
  let w := aw n
  let e := 0x7ff0000000000000#64 - w >>> 53 <<< 53
  let low := decide (w.toNat < wUnit.toNat)
  let r4 := if low then d64 0x3ff0000000000000 else ofW e
  let r := if low then d64 0x3ff0000000000000 else ofW ((e + wUnit) >>> 1)
  let g := ofW (bw n &&& wSgn ||| wUnit)
  ⟨ofW w, r4, r, g * r4, -(g * r), ofW w * r4⟩

/-- `m = k²` and `h - m s`. -/
def cNm (b : Bool) (k s h : Binary64) : Pair × Pair :=
  (pSqD b k, pAd2 (h, d64 0) (-((pSqD b k).1 * s), -((pSqD b k).2 * s)))

/-- The state after the first step from `a = 1`, `b = √(1 - k²)`, `P = √p`, with `A` and `W` times `p`: `A = 0` or `p`, `W = P`. -/
def cInit (b : Bool) (far : Bool) (k : Binary64) (p : Pair) : CVars :=
  let c := pSqrt b (pOneSub b k)
  let P := pSqrt b p
  let d := pAd2 (d64 0x3ff0000000000000, d64 0) c
  ⟨pHalf d, pSqrt b c, gMeanA P (pDiv b c P),
    pHalf (cSel far (d64 0x3ff0000000000000, d64 0) (pAd2 (d64 0x3ff0000000000000, d64 0) p)), pHalf (cSel far P (pMul b d P))⟩

/-- The integral from the first state; `six`: by six steps for every `k`. -/
def cJY (b six : Bool) (k : Binary64) (s : CVars) : Pair :=
  if six then cjSix b s else if decide (d64 0x3feb000000000000 < k) then cjSix b s else cjTail b s

/-- A pair times two powers of two. -/
structure Scaled where
  v : Pair
  s1 : Binary64
  s2 : Binary64

/-- The last operations: `m = k²`, `p = P²`, `N = p` or `p |n|`, `n₁ = 1 - n`, both scaled as `h`, and the integral `Y`. -/
def cEnd (b : Bool) (far pole : Bool) (k r j h : Binary64) (m p N n₁ Y : Pair) : Scaled :=
  let x := ofW (bw k &&& 0x000fffffffffffff#64 ||| wUnit)
  let z := ofW (bw k >>> 52 <<< 52) * r
  let V := pDiv b (cSel far (pMul b Y (cSel pole (pSqD b x) m)) Y) N
  let c := pDiv b pPio2 (pSqrt b (pMul b (cSel pole (h, d64 0) n₁) p))
  ⟨cSel pole V (cSel far (pAd2 c (V.1 * j, V.2 * j)) V), if pole then -z else if far then r else d64 0x3ff0000000000000,
    if pole then z else d64 0x3ff0000000000000⟩

/-- **`Π(n, k²)`** for `0 ≤ k < 1` and finite `n ≠ 1`, `k ≥ 2^-537` for `n > 1`: a pair and two powers of two. -/
def compS (b six : Bool) (k n : Binary64) : Scaled :=
  let c := cSc n
  let f := decide (d64 0x3a50000000000000 < k)
  let pole := decide (d64 0x3ff0000000000000 < n)
  let far := decide ((if f then k else d64 0x3a50000000000000) < c.an)
  let q := cNm b (if f then k else d64 0) c.sr c.h
  let n₁ := t2s c.r4 (-(n * c.r4))
  let N := cSel far q.2 n₁
  let p := pDiv b N (if far then c.h else d64 0x3ff0000000000000, d64 0)
  cEnd b far pole k c.r c.j c.h q.1 p N n₁ (cJY b six k (cInit b far k p))

/-- What `compS` satisfies: `Π(n, k²) = V s₁ s₂`, with `v` within `ε` of `V`, relatively. -/
def PairOk (ε : ℝ) (f : Binary64 → Binary64 → Scaled) : Prop :=
  ∀ k n : Binary64, Fin64 k → 0 ≤ val k → val k < 1 → Fin64 n → val n ≠ 1 → (1 < val n → 1 / 2 ^ 537 ≤ val k) →
    ∃ (V : ℝ) (i j : ℤ), Fin64 (f k n).v.1 ∧ Fin64 (f k n).v.2 ∧ Fin64 (f k n).s1 ∧ Fin64 (f k n).s2 ∧
      -1074 ≤ i ∧ i ≤ 1 ∧ -1074 ≤ j ∧ j ≤ 0 ∧ |val (f k n).s1| = 2 ^ i ∧ val (f k n).s2 = 2 ^ j ∧
      1 / 2 ^ 8 ≤ V ∧ V ≤ 2 ^ 70 ∧ |val (f k n).v.2| ≤ 1 / 2 ^ 48 * V ∧
      |val (f k n).v.1 + val (f k n).v.2 - V| ≤ ε * V ∧
      Mathri.Real.incP (val n) (val k ^ 2) (Real.pi / 2) = V * val (f k n).s1 * val (f k n).s2

end Mathri.Special.CompEllint3.F64
