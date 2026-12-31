# `mathri_softmax2_*`: binary64 `softmax2`

`softmax2(x, y) = e^x/(e^x + e^y)`, for every pair of finite inputs; the special inputs are those of
[`softmax2f`](softmax2f.md). There is no `_cr` and no `_in`, for want of a search of the hard cases.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#softmax2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/softmax2.ryzen-9700x.svg" alt="softmax2 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#softmax2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/softmax2.apple-m4.svg" alt="softmax2 on Apple M4" width="49%"></a>
</p>

## `mathri_softmax2_p0`

Within one ulp, with no axiom (`Mathri/Special/Softmax2/F64/P0/Fn.lean`, proof `Spec.lean`). With FMA and without,
the program is the same but for the kernel of `exp2` and the exact products (`Mathri.F64.FmaChoice`). With `M = max(x, y)`, `m = min(x, y)`, `D = m - M ≤ 0` and `E = e^D`, the
result is `1/(1 + E)` for `x ≥ y` and `E/(1 + E)` for `x < y`:

1. For `D` around `-750` and below the result is `1` or `+0`. The test is on `m/4 - M/4`, as `m - M` can
   overflow.
2. `D` is the exact sum `dh + dl` of a 2Sum; beyond `±2^60` the difference is exact by itself
   (`diff_spec`).
3. `X = D/log 2` as a double-double, within `2^-90` (`xpart_spec`); for `D ≥ -2^-70`, `X = 0`.
4. `2^X = (Rh + Rl)·2^K` within `2^-93` relative, by the double-double kernel of the binary64
   `exp2` (`Mathri.Exp2.ddExp2C`, with FMA or without). The kernel takes `X > -1021`, so below `-1000` the program adds 128 to
   `X`, exactly, and takes it back at the end.
5. `1 + E` as a double-double (`fin_spec`), and the quotient with one correction by its remainder,
   which an FMA or Dekker's product gives exactly: one rounding of a value within `2^-58` of the exact one
   (`quo_spec`).
6. For `x < y` the quotient is of `Rh + Rl`, which is not small, and the power of two comes last. Where the
   result is subnormal that product rounds a second time, and the two roundings together still stay
   within one ulp (`scale_round`).
