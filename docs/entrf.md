# `mathri_entrf_*`: binary32 `entr`

`entr(x) = -x·log(x)` for `x > 0`, and `+0` at `±0`. It is `-∞` for `x < 0`, `-∞` included, and at `+∞`; a
NaN gives NaN.

There is no `_cr` and no `_in` yet: a correctly rounded program needs more than binary64 where `-x·log(x)` is
near a rounding boundary, and a search of those cases over every input.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#entrf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/entrf.ryzen-9700x.svg" alt="entrf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#entrf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/entrf.apple-m4.svg" alt="entrf on Apple M4" width="49%"></a>
</p>

## `mathri_entrf_p0`

Within one ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Special/Entr/F32/P0/Fn.lean`,
proof `Spec.lean`): `-(x·log(x))` in binary64, rounded once to binary32 as in [`xlogyf`](xlogyf.md), around
the body of `mathri_log_p0`, or without FMA of its FMA-free variant.

That is the program of the SPMD versions in round-to-nearest. The scalar function, in every mode, and the SPMD
versions outside round-to-nearest run a program of the caller's mode, within an ulp too, with no change of the mode
(`Mathri/Special/Entr/F32/P0/Any.lean`): `-(x·log(x))` in binary64 in that mode, rounded to nearest on its words
as that of [`xlogyf`](xlogyf.md).
Its logarithm is less accurate, and in scalar code that is up to three times faster; over lanes the first program is
the faster one.
