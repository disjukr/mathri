# `mathri_expint_e1_*`: `expint_e1` in binary64

`expint_e1 x = E₁(x) = ∫ₓ^∞ e^(-t)/t dt` for `x > 0` (`Mathri.Special.ExpintE1.expintE1R`), about `-γ - ln x` near `0` and
`e^(-x)/x` for large `x`. The binary32 functions are in [expint_e1f.md](expint_e1f.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#expint_e1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/expint_e1.ryzen-9700x.svg" alt="expint_e1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#expint_e1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/expint_e1.apple-m4.svg" alt="expint_e1 on Apple M4" width="49%"></a>
</p>

## What it promises

`mathri_expint_e1_p0` is within an ulp for every finite binary64 `x > 0`, subnormal `x` and results included
(`Mathri.Special.ExpintE1.F64.P0.Gen.p0`). `±0` give `+∞`, `+∞` gives `+0`, `x < 0`, where `E₁` is not real, and NaN give
NaN. Every name `mathri_expint_e1_p0`, `_p1`, … runs it. The proof is for round-to-nearest, and uses no axiom but Lean's
three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The program

`E₁(x) = -Ei(-x)`: the program is that of `mathri_expint_p0` for a negative argument, with the same table
([expint.md](expint.md)):

    2^-1022 ≤ x < 1/4    -(γ + log x - x + x²·q(-x))
    1/4 ≤ x < 4          the row of x, 16 to a binade
    4 ≤ x < 740          h(1/x)/x·e^(-x)
    otherwise            out of line: subnormal x, 0, x ≥ 740, where E₁(x) < 2^-1074, x < 0, infinities, NaN

The proof is that of [expint.md](expint.md).

## Tests

`tests/ext_expint_e164.c` compares the function and its SPMD versions with MPFR on random inputs and at the ends of the
program's ranges (`tools/check_ext.py`).
