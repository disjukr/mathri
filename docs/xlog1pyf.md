# `mathri_xlog1pyf_*`: binary32 `xlog1py`

`xlog1py(x, y) = x·log(1 + y)`, with `xlog1py(±0, y) = +0` for every `y` but a NaN, those at and below -1 and
`±∞` included. For `x ≠ 0` it is the limit at `y = -1`, at `y = +∞` and at `x = ±∞`: the infinity of the sign of
`x·log(1 + y)`. `y < -1`, a NaN, and `±∞·log(1)` give NaN.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#xlog1pyf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/xlog1pyf.ryzen-9700x.svg" alt="xlog1pyf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#xlog1pyf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/xlog1pyf.apple-m4.svg" alt="xlog1pyf on Apple M4" width="49%"></a>
</p>

## `mathri_xlog1pyf_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or
passed. `xlogyf` and `xlog1pyf` share their promise and their program (`Mathri/Special/F32/XLog.lean`,
`XLogFn.lean`, proof `XLogSpec.lean`; the logarithm in `Mathri/Special/Xlog1py/F32/P0/Spec.lean`). In binary64,

    P = x·log1p(y)

rounded once to binary32, by its magnitude so that an overflow of either sign gives its infinity. The
logarithm is the body of `mathri_log1p_p0`, within one ulp, or without FMA that of its FMA-free variant. It is
within `2^-50` relative, on the binary32 `y` near `0` too, where `log(1 + y)` is small; the product adds `2^-53`.
The one test in front lets through the finite `x ≠ 0` with a finite `y > -1`; every other input goes to
a cold function (`cold`).

That is the program of the SPMD versions in round-to-nearest. The scalar function, in every mode, and the SPMD
versions outside round-to-nearest run a program of the caller's mode, within an ulp too, with no change of the mode
(`Mathri/Special/Xlog1py/F32/P0/Any.lean`), rounded to nearest on the words as that of [`xlogyf`](xlogyf.md).
There is no `log1p` for every mode: it is `log(1 + y)` of the FMA-free binary64 `log` of any mode, and
`y - y²/2` for `|y| < 2^-20`.
Its logarithm is less accurate, and in scalar code that is up to three times faster; over lanes the first program is
the faster one.
