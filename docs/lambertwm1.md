# `mathri_lambertwm1_*`: the lower branch of Lambert's `W`

`lambertwm1(x) = W₋₁(x)`, the `y ≤ -1` with `y·e^y = x`, for binary64 `-1/e ≤ x < 0` (`Mathri/Special/Lambertwm1/Spec64.lean`): `-0` gives `-∞` (division by zero), and `+0`, `x < -1/e`, `x > 0`, `±∞` and NaN give NaN (invalid, but for NaN). The binary32 version is on [its own page](lambertwm1f.md).

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_lambertwm1_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Lambertwm1.F64.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#lambertwm1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/lambertwm1.ryzen-9700x.svg" alt="lambertwm1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#lambertwm1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/lambertwm1.apple-m4.svg" alt="lambertwm1 on Apple M4" width="49%"></a>
</p>

## The program

`wm1F` in `Mathri/Special/Lambertw0/F64/Fn.lean`:

    -1/(2e) < x < 0          the row of -log(-x)
    -1/e < x ≤ -1/(2e)       the row of p = √(2(e·x + 1))

The rows, the pair of the logarithm and `p` are those of [`lambertw0`](lambertw0.md), with a table of its own. A subnormal `x` is multiplied by `2^52` first, by a select.

## The proof

As for [`lambertw0`](lambertw0.md#the-proof), with `w = -W₋₁(x) ≥ 1`, the other zero of `log w - w - log(-x)`.

## Tests

`tests/ext_lambertw64.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.
