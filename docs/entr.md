# `mathri_entr_*`: binary64 `entr`

`entr(x) = -x·log(x)`, with the special inputs of [`entrf`](entrf.md). There is no `_cr` and no `_in`, for
want of a search of the hard cases.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#entr"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/entr.ryzen-9700x.svg" alt="entr on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#entr"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/entr.apple-m4.svg" alt="entr on Apple M4" width="49%"></a>
</p>

## `mathri_entr_p0`

Within one ulp, with no axiom, or `-∞` where the largest finite value is within one ulp or passed
(`Mathri/Special/Entr/F64/P0/Gen.lean`): the kernel of [`mathri_xlogy_p0`](xlogy.md) at `(-x, x)`. It is
built with FMA or without, as that is.

## `mathri_entr_p2`

Within 4 ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Special/Entr/F64/P2/Fn.lean`, proof
`Spec.lean`, the special inputs `Mathri/Special/Entr/F64/Shell.lean`): the logarithm and the signed product of [`mathri_xlogy_p2`](xlogy.md), at `(-x, x)`.

Outside round-to-nearest a program of the caller's mode runs on `|x| < 2^1000`, within 4 ulp too
(`Mathri/Special/Entr/F64/AnyMode.lean`): the same steps, with a `log` of that mode within one ulp.
