# `mathri_xlogyf_*`: binary32 `xlogy`

`xlogy(x, y) = x·log(y)`, with `xlogy(±0, y) = +0` for every `y` but a NaN, `±0`, `±∞` and negative ones
included. For `x ≠ 0` it is the limit at `y = ±0`, at `y = +∞` and at `x = ±∞`: the infinity of the sign of
`x·log(y)`. `y < 0`, a NaN, and `±∞·log(1)` give NaN.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#xlogyf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/xlogyf.ryzen-9700x.svg" alt="xlogyf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#xlogyf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/xlogyf.apple-m4.svg" alt="xlogyf on Apple M4" width="49%"></a>
</p>

## `mathri_xlogyf_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or
passed. `xlogyf` and `xlog1pyf` share their promise and their program (`Mathri/Special/F32/XLog.lean`,
`XLogFn.lean`, proof `XLogSpec.lean`; the logarithm in `Mathri/Special/Xlogy/F32/P0/Spec.lean`). In binary64,

    P = x·log(y)

rounded once to binary32, by its magnitude so that an overflow of either sign gives its infinity. The
logarithm is the body of `mathri_log_p0`, within one ulp, or without FMA that of its FMA-free variant. It is
within `2^-50` relative, on the binary32 `y` near `1` too, where `log(y)` is small; the product adds `2^-53`.
The one test in front lets through the finite `x ≠ 0` with a finite `y > 0`; every other input goes to
a cold function (`cold`).

That is the program of the SPMD versions in round-to-nearest. The scalar function, in every mode, and the SPMD
versions outside round-to-nearest run a program of the caller's mode, within an ulp too, with no change of the mode
(`Mathri/Special/Xlogy/F32/P0/Any.lean`): the same product in binary64 in that mode, the logarithm that of the
FMA-free binary64 `log` of any mode, rounded to nearest on its words (`Mathri/Special/F32/XLogAny32.lean`).
Its logarithm is less accurate, and in scalar code that is up to three times faster; over lanes the first program is
the faster one.
