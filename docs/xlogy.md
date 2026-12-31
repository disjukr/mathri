# `mathri_xlogy_*`: binary64 `xlogy`

`xlogy(x, y) = x·log(y)`, with the special inputs of [`xlogyf`](xlogyf.md). There is no `_cr` and no `_in`, for want
of a search of the hard cases.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#xlogy"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/xlogy.ryzen-9700x.svg" alt="xlogy on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#xlogy"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/xlogy.apple-m4.svg" alt="xlogy on Apple M4" width="49%"></a>
</p>

## `mathri_xlogy_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or passed
(`Mathri/Special/Xlogy/F64/P0/Gen.lean`; the kernel is shared, `Mathri/Special/F64/XLogDd.lean`, `XLogDdArg.lean`,
`XLogDdFn.lean`, proofs there and in `XLogDdSpec.lean`, `XLogDdLog.lean`). It writes the logarithm as
`log(1 + t)`, `t = y - 1`, which is exact near 1:

    |t| < 2^-58:           x·t, rounded once
    2^-58 ≤ |t| < 2^-30:   (h, l) = (t, t²·(t/3 - 1/2))
    else:                  (h, l) = log 2·log2, by the double-double kernel of the binary64 log2
    x' = x·2^∓600 for |x| ≥ 2^400 or |x| < 2^-400
    P + e = x'·h exactly;  R = P + (e + x'·l)
    the result is R·2^±600

`(h, l)` is the logarithm within `2^-61` relative, so `R` rounds a value within `2^-59` relative of the
result: within one ulp. The scaling back is exact, or rounds once more in the subnormal range, where
one ulp still holds (`round_scaled`); its overflow is the infinity asked for. A subnormal `y` is
scaled by `2^52` first.

With FMA and without, the program is the same but for the kernel of `log2` and the exact products, by an
FMA or Dekker's (`Mathri.F64.FmaChoice`).

## `mathri_xlogy_p2`

Within 4 ulp, with no axiom, or an infinity where the largest finite value is within 4 ulp or passed
(`Mathri/Special/Xlogy/F64/P2/Spec.lean`; the program and its shell are shared, `Mathri/Special/F64/XLogFn.lean`, proof
`XLogSpec.lean`):

    L = log(y)                             the body of `mathri_log_p0`, within one ulp
    P = |x|·|L|, with the sign of x·L

The error is at most 2 ulp of the result from `L`, one from the product, and half of one in the
subnormal range. An overflow of the product is the infinity asked for. Without FMA it runs the FMA-free
variant of `mathri_log_p0`.

Outside round-to-nearest a program of the caller's mode runs, within 4 ulp too (`Mathri/Special/Xlogy/F64/AnyMode.lean`,
`Mathri/Special/F64/XLogAny.lean`): the same two steps, with a `log` of that mode within one ulp. From `|x| = 2^1000`
up it gives way to the program of round-to-nearest, which the guard runs with the mode set.

`L` is exactly 0 at `y = 1`, where one ulp of 0 times a large `x` would be too much. Elsewhere
`|log(y)| ≥ 2^-60` on binary64, so the ulp of `L` is at most `2^-52` of it (`log_ge`).
