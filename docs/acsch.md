# `mathri_acschf_*` and `mathri_acsch_*`

`acsch(x) = asinh(1/x)` for `x ≠ 0`: `±0` give `±∞` (division by zero), `±∞` give `±0`, NaN gives NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_acschf_p0` | within 1 ulp | `Mathri.Special.Acsch.F32.P0.Gen.certified` |
| `mathri_acsch_p0` | within 1 ulp | `Mathri.Special.Acsch.F64.P0.Gen.certified` |
| `mathri_acsch_p2` (work version) | within 4 ulp | `Mathri.Special.Acsch.F64.P2.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#acsch"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acsch.ryzen-9700x.svg" alt="acsch on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#acsch"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acsch.apple-m4.svg" alt="acsch on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#acschf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acschf.ryzen-9700x.svg" alt="acschf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#acschf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acschf.apple-m4.svg" alt="acschf on Apple M4" width="49%"></a>
</p>

## `mathri_acsch_p0`

`Mathri/Special/Acsch/F64/P0/Fn.lean`, with `a = |x|`, on the FMA-free double-double logarithm of `asinh_p0` (`log X + c`,
rounded once):

    0 < a < 2^-1000:     log X + C          X = 1/(2^56·a), C = 57·log 2
    2^-1000 ≤ a < 2^26:  log X + (c + e)    (X, c) the arguments of asinh t, t = 1/a rounded
    2^26 ≤ a:            1/a

The rounding of `t` alone would cost an ulp. Its residual `1 - t·a` is exact (Dekker's product), and
`e = (1 - t·a)/√(1 + a²)` is the first-order term of `asinh(1/a) - asinh t`, right to about `2^-101`
(`Mathri.Real.arsinh_recip`), so that only the last rounding counts.

## `mathri_acsch_p2`

With `a = |x|`, the binary64 program (`Mathri/Special/Acsch/F64/Fn.lean`) is

    0 < a < 2^-1000:     asinh(1/(2^100·a)) + 100·log 2
    2^-1000 ≤ a < 2^27:  asinh(1/a)
    2^27 ≤ a:            1/a

on the FMA-free `asinh_p0`. `asinh` is concave on `[0, ∞)` and `0` at `0`, so the relative error of the rounded
`1/a` is no larger in the result (`Mathri.Real.SubHom.err`). The first branch, where `1/a` can overflow, uses
`asinh t = log(2t)` to `1/(2t)` (`Mathri/Special/Acsch/F64/Big.lean`).

## `mathri_acschf_p0`

`log(t + √(t² + 1))`, `t = 1/|x|`, with the sign of `x`, in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Gen.lean`](../Mathri/Special/Acsch/F32/P0/Gen.lean)). One program, without FMA, serves every mode and every target.
