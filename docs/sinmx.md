# `mathri_sinmxf_*` and `mathri_sinmx_*`: `sinmx(x) = sin(x) - x`

`sin x - x` is `-x³/6` near `0`, where the subtraction of a computed `sin x` would lose every bit, and about `-x` for a
large `|x|`. It is accurate relatively however small the result is. The function is odd: `±0` give `∓0`, the sign of
every other result, and so does an `x` whose value rounds to zero; `±∞` give `∓∞`, the limits; NaN gives NaN.

## Timings

Not measured yet.

## The binary32 program

`mathri_sinmxf_p0` (`Mathri/Special/Sinmx/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sinmx.F32.sFn_spec`). In binary64, with or without FMA:

    |x| < 2^24   round(-2πk + r³·U(r²))    r = x - 2πk, k = round(x/(2π)), U of degree 5 near (sin r - r)/r³
    otherwise    -x                        |sin x| is at most an ulp

`sin x - x = (sin r - r) - 2πk`. For `|x| ≤ 3`, `k` is `0` and `r` is `x`, exactly, so that nothing cancels and the value
before its one rounding is within `2^-26` relatively, subnormal results included. Beyond, the result is above `2`, and
the errors of the reduction and of the polynomial are small against it. Both are `uV_err` in
[`Mathri/Special/Sinmx/F32/Ker.lean`](../Mathri/Special/Sinmx/F32/Ker.lean). The two rows are computed side by side and
one is selected: there is no branch.

## The binary64 program

`mathri_sinmx_p0` (`Mathri/Special/Sinmx/F64/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sinmx.F64.sFn_spec`):

    2^-330 ≤ |x| < 2       x³·S(x²)            S of degree 9 near (sin x - x)/x³, its first coefficients in two parts
    2 ≤ |x| < 2^53         sin x - x           sin x by `mathri_sin_p0`
    2^-360 ≤ |x| < 2^-330  the first at x·2^290, scaled back
    |x| < 2^-360           ∓0                  the value is below half the least subnormal
    otherwise              -x                  |sin x| is at most an ulp

* The kernel splits `S(x²)` into a head `s` and a tail and gets `x³·s` exactly in two parts, so that only the last
  addition rounds by much. With FMA the two parts come from the rounding errors of `x²` and of `x²·s`; without it from
  the 14 leading bits of `x`, whose cube times `s` is exact
  ([`Mathri/Special/Sinmx/F64/Ker.lean`](../Mathri/Special/Sinmx/F64/Ker.lean)).
* From `2` on `|sin x - x|` is above `1`, and the error of a faithful `sin x`, below `1`, is at most half an ulp of the
  difference; the subtraction adds half an ulp.

The polynomials of both programs are in [`Mathri/Special/Sinmx/Data.lean`](../Mathri/Special/Sinmx/Data.lean), written by
`tools/gen_sinmx.py`; the kernel of Lean checks their distance to the Taylor polynomials.

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_sinmx.c` compares with MPFR (`sin x - x` with the cancelled bits added to the precision) in the four
rounding modes, scalar and SPMD, on random inputs of every magnitude (`tools/check_ext.py`).
