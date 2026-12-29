/-
The rows of the tables of the binary64 `lambertw0` (`T0OK`) and `lambertwm1` (`T1OK`): what is checked of the row `j`,
which starts at the word `16·j`: `c, h0, c1, …, c12`, and a word that only the rows of `p` use, `1/(2c)`.

* The rows of the logarithm `L` (`gapOK`): those of the numbers `u = L + off` whose words start with the 15 bits `n`.
  `L` is a pair `lh + ll`, `|ll| ≤ 2^-11·|L|`, whence the slack `s`.
* The rows of `x` itself: by the same bits.
* The rows of `p = √(2(ex + 1))` (`pOK`): `|p - i/16| ≤ 1/32`.
-/
module

public import Mathri.Special.Lambertw0.F64.Row

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.IR Mathri.Erf Mathri.Atan

/-- The word `n` of the row `j`. -/
def wAt (T : List (BitVec 64)) (j n : ℕ) : ℕ := rwAt T (BitVec.ofNat 32 j <<< 4) n

/-- The least number whose word starts with `n`. -/
def topQ (n : ℕ) : ℚ := dq (n * 2 ^ 49)

/-- The bound of `|L|` in the row, with `lo ≤ u ≤ hi`, and the slack. -/
def gapA (lo hi : ℚ) : ℚ := (max |lo| |hi| + 1 / 2 ^ 40) * (1 + 1 / 2 ^ 9)
def gapS (lo hi : ℚ) : ℚ := gapA lo hi / 2 ^ 11 + 1 / 2 ^ 38

/-- The row of a logarithm. -/
def gapOK (lo hi c : ℚ) (C : RowCert) : Bool :=
  decide (hi - c + gapS lo hi ≤ C.r) && decide (c - lo + gapS lo hi ≤ C.r) && decide (C.r + gapS lo hi ≤ 2 ^ 20) &&
    decide ((C.r + gapS lo hi) / 2 ^ 53 * ((if C.r + gapS lo hi ≤ |c| / 2 then 1 else 2) + 1 / 2 ^ 10) + gapA lo hi / 2 ^ 61 +
      1 / 2 ^ 100 ≤ C.ez / 2 ^ 256)

/-- The row of `x ∈ [-hi, -lo]`. -/
def xOK (lo hi c : ℚ) (C : RowCert) : Bool :=
  decide (hi + c ≤ C.r) && decide (-c - lo ≤ C.r) && decide (-c ≤ 2 * lo) && decide (hi ≤ -2 * c)

/-- The row `i ≥ 1` of `p`, `v` its `1/(2c)`. -/
def pOK (i : ℕ) (c v : ℚ) (C : RowCert) : Bool :=
  decide (1 / 20 ≤ c ∧ c ≤ 2) && decide (|(i : ℚ) / 16 - c| + 1 / 32 + 1 / 2 ^ 40 ≤ C.r) &&
    decide (|v * (2 * c) - 1| ≤ 1 / 2 ^ 52) && decide (C.r ≤ c) &&
    decide (2 / 2 ^ 53 * C.r * (1 + 1 / 2 ^ 9) + 5 / 2 / 2 ^ 53 * C.r * (c + C.r) / c + 1 / 2 ^ 80 ≤ C.ez / 2 ^ 256)

/-- The row `0` of `p`. -/
def p0OK (v : ℚ) (C : RowCert) : Bool :=
  decide (1 / 32 + 1 / 2 ^ 40 ≤ C.r) && decide (3 / 2 ^ 53 * C.r ≤ C.ez / 2 ^ 256) && decide (v = 0)

def rwOK (T : List (BitVec 64)) (j k : ℕ) (C : RowCert) : Bool :=
  rowOK (wAt T j 0) (wkW T (BitVec.ofNat 32 j <<< 4)) C && Nat.beq C.k k

/-- The row `j` of `lambertw0`: 75 of `log x + 4`, 16 of `x`, 14 of `p`. -/
def T0OK (T : List (BitVec 64)) (j : ℕ) (C : RowCert) : Bool :=
  if j < 75 then rwOK T j 0 C && gapOK (topQ (0x1ff9 + j) - 4) (topQ (0x1ffa + j) - 4) (dq (wAt T j 0)) C
  else if j < 91 then rwOK T j 2 C && xOK (topQ (0x1fd8 + (j - 75))) (topQ (0x1fd9 + (j - 75))) (dq (wAt T j 0)) C
  else if j = 91 then
    row0OK (wAt T j 0) (wkW T (BitVec.ofNat 32 j <<< 4)) C && Nat.beq C.k 3 && isFinW (wAt T j 14) && p0OK (dq (wAt T j 14)) C
  else rwOK T j 3 C && isFinW (wAt T j 14) && pOK (j - 91) (dq (wAt T j 0)) (dq (wAt T j 14)) C

/-- The row `j` of `lambertwm1`: 71 of `-log(-x)`, 17 of `p`. -/
def T1OK (T : List (BitVec 64)) (j : ℕ) (C : RowCert) : Bool :=
  if j < 71 then rwOK T j 1 C && gapOK (topQ (0x1ffd + j)) (topQ (0x1ffe + j)) (dq (wAt T j 0)) C
  else if j = 71 then
    row0OK (wAt T j 0) (wkW T (BitVec.ofNat 32 j <<< 4)) C && Nat.beq C.k 4 && isFinW (wAt T j 14) && p0OK (dq (wAt T j 14)) C
  else rwOK T j 4 C && isFinW (wAt T j 14) && pOK (j - 71) (dq (wAt T j 0)) (dq (wAt T j 14)) C

end Mathri.Special.Lambertw0.F64
