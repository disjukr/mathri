# `mathri_lbetaf_*`, `mathri_lbeta_*`: the logarithm of the beta function

`lbeta(a, b) = log B(a, b) = log(Γ(a)Γ(b)/Γ(a + b))`, for finite positive `a` and `b`. SciPy calls it `betaln`, GSL `gsl_sf_lnbeta`, R `lbeta`. A zero of either sign gives `+∞` with a zero or a finite positive argument, `+∞` gives `-∞` with `+∞` or a finite positive argument. A negative argument, `-∞`, a zero with `+∞`, and NaN give NaN; other libraries continue `log |B(a, b)|` to negative arguments.

`log B(a, b)` is `0` on a curve through `(1, 1)`. No lower bound of its magnitude at the pairs of floating-point numbers next to that curve is known, so a bound in ulps alone cannot be proved. The promise has a fixed error instead near it:

| Function | Within an ulp or, if larger, | An ulp is the larger one from |
|---|---|---|
| `mathri_lbetaf_p0` | `2^-51` | `|log B| ≥ 2^-28` |
| `mathri_lbeta_p0` | `2^-53` | `|log B| ≥ 1/2` |

for all finite positive `a` and `b`, with no axiom. The result is `-∞` only where a value within an ulp is beyond the largest finite number.

## Timings

Not measured yet.

## The program

The binary64 program (`Mathri/Special/Lbeta/F64/Fn.lean`), one text with FMA or without, uses the parts of the binary64 `beta` ([beta64.md](beta64.md)). The arguments are exchanged so that `a ≥ b`:

    2^-70 ≤ b < 2^64     h + l, the pair log B(a, b) of beta
    b < 2^-70            log(1/a + 1/b)                              out of line
    2^64 ≤ b             b·log(b/(a + b)) + a·log(a/(a + b))         out of line

* For `b < 2^-70` the sum is computed as a pair, scaled by `2^-610` for `b < 2^-200`; its logarithm is that of a multiple by `2^488`, plus `122·log 2`.
* For `b ≥ 2^64` the other terms, of the order of `log b`, are below `2^-58` of the result. The rest is homogeneous in `(a, b)`, so it is computed on both arguments times `2^(4-e)`, `2^e ≤ b < 2^(e+1)`, and scaled back.

The binary32 program (`Mathri/Special/Lbeta/F32/Fn.lean`) computes in binary64 and rounds the result once. It is the binary64 one except for a small `b`, where one plain logarithm replaces two regions:

    b < 2^-30            log((a + b)/(a·b))
    2^-30 ≤ b < 2^64     h + l
    2^64 ≤ b             as in binary64

## The proof

There is no axiom.

* The pair is within `0.74·2^-54·max(1, |log B|/746)` of `log B(a, b)`. Its rounded sum is then within an ulp or `2^-53` (`lbMid_spec` in `Mathri/Special/Beta/F64/Mid.lean`).
* `lB_huge` (`F64/Bounds.lean`) bounds what the program leaves out for `b ≥ 2^64`, `lB_tiny` for `b < 2^-70`.
* In binary32, for `b < 2^-30` and `a < 2^128`, `log B(a, b)` is within `92·2^-30` of `log(1/a + 1/b)` (`lB_small`) and at least 20, so the logarithm is within `2^-26·|log B|` (`lSmall_spec` in `Mathri/Special/Lbeta/F32/Small.lean`).
* Elsewhere in binary32, `2^-53` is at most `2^-25·|log B|` where `|log B| ≥ 2^-28`, so the rounded result is within an ulp there. Below that the two errors together are under `2^-51` (`lbfFn_spec`).

## Tests

`tests/ext_lbeta.c` compares with the difference of MPFR's `log Γ`, in the four rounding modes and in either order of the arguments, on random pairs of every magnitude, around the bounds of the program's parts, on the pairs next to the curve of zeros and at growing distances from it, and at the ends. The reference is checked by `B(a + 1, b) = B(a, b)·a/(a + b)`.
