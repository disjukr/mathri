# `mathri_lbetaf_*`, `mathri_lbeta_*`: the logarithm of the beta function

`lbeta(a, b) = log B(a, b) = log(Γ(a)Γ(b)/Γ(a + b))`, for finite positive `a` and `b`. SciPy calls it `betaln`, GSL `gsl_sf_lnbeta`, R `lbeta`. A zero of either sign gives `+∞` with a zero or a finite positive argument, `+∞` gives `-∞` with `+∞` or a finite positive argument. A negative argument, `-∞`, a zero with `+∞`, and NaN give NaN; other libraries continue `log |B(a, b)|` to negative arguments.

`log B(a, b)` is `0` on a curve through `(1, 1)`. No lower bound of its magnitude at the pairs of floating-point numbers next to that curve is known, so a bound in ulps alone cannot be proved. The promise has a fixed error instead near it:

| Function | Within an ulp or, if larger, | An ulp is the larger one from |
|---|---|---|
| `mathri_lbetaf_p0` | `2^-51` | `|log B| ≥ 2^-28` |
| `mathri_lbeta_p0` | `2^-53` | `|log B| ≥ 1/2` |

for all finite positive `a` and `b`, with no axiom. The result is `-∞` only where a value within an ulp is beyond the largest finite number.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lnbeta` | (0, π/2]² | 765 / 686 | 765 / 685 | 765 / 685 | 764 / 685 |
| | All (log-uniform) | 265 / 145 | 264 / 145 | 265 / 145 | 265 / 145 |
| pxfm `f_lnbetaf` | (0, π/2]² | 86.1 / 63.8 | 86.1 / 63.3 | 86.3 / 63.4 | 86.2 / 63.4 |
| | All (log-uniform) | 96.9 / 57.4 | 96.9 / 57.5 | 96.8 / 57.5 | 96.8 / 57.6 |
| `mathri_lbetaf_p0` | (0, π/2]² | 106 / 61.4<br>(149 / 85.0) | 199 / 201<br>(251 / 253) | 199 / 201<br>(250 / 253) | 199 / 200<br>(250 / 252) |
| | All (log-uniform) | 119 / 48.4<br>(155 / 68.8) | 197 / 199<br>(238 / 238) | 197 / 199<br>(239 / 238) | 197 / 199<br>(238 / 238) |
| `mathri_lbetaf_p0_x4` | (0, π/2]² | 278 / 56.7<br>(355 / 76.3) | 363 / 91.2<br>(439 / 110) | 362 / 91.2<br>(439 / 110) | 363 / 91.2<br>(439 / 110) |
| | All (log-uniform) | 309 / 68.2<br>(411 / 93.3) | 399 / 100<br>(503 / 126) | 399 / 100<br>(504 / 126) | 398 / 99.9<br>(503 / 126) |
| `mathri_lbetaf_p0_x8` | (0, π/2]² | 504 / 58.0<br>(688 / 82.0) | 610 / 75.4<br>(795 / 98.5) | 611 / 75.3<br>(795 / 98.6) | 615 / 75.9<br>(795 / 98.5) |
| | All (log-uniform) | 700 / 84.6<br>(967 / 116) | 815 / 101<br>(1076 / 133) | 813 / 101<br>(1074 / 133) | 826 / 102<br>(1074 / 133) |
| `mathri_lbetaf_p0_x16` | (0, π/2]² | 982 / 60.8<br>(1532 / 95.2) | 1103 / 68.7<br>(1643 / 102) | 1102 / 68.5<br>(1648 / 102) | 1104 / 68.5<br>(1646 / 102) |
| | All (log-uniform) | 1631 / 102<br>(2447 / 153) | 1763 / 110<br>(2551 / 159) | 1761 / 110<br>(2552 / 159) | 1763 / 110<br>(2555 / 160) |
| GSL `gsl_sf_lnbeta` | (0, π/2]² | 846 / 731 | 847 / 732 | 846 / 732 | 847 / 733 |
| | All (log-uniform) | 246 / 122 | 219 / 110 | 246 / 123 | 246 / 123 |
| Cephes `lbeta` | (0, π/2]² | 216 / 184 | 215 / 182 | 215 / 183 | 214 / 184 |
| | All (log-uniform) | 182 / 140 | 182 / 134 | 182 / 143 | 182 / 137 |
| pxfm `f_lnbeta` | (0, π/2]² | 196 / 110 | 196 / 110 | 196 / 110 | 196 / 111 |
| | All (log-uniform) | 269 / 157 | 269 / 157 | 268 / 157 | 268 / 157 |
| `mathri_lbeta_p0` | (0, π/2]² | 99.6 / 61.1<br>(143 / 84.5) | 194 / 196<br>(252 / 251) | 196 / 198<br>(249 / 250) | 194 / 196<br>(249 / 250) |
| | All (log-uniform) | 111 / 42.3<br>(151 / 66.8) | 193 / 193<br>(237 / 240) | 195 / 196<br>(236 / 238) | 193 / 193<br>(236 / 238) |
| `mathri_lbeta_p0_x2` | (0, π/2]² | 183 / 63.0<br>(218 / 80.6) | 277 / 141<br>(315 / 159) | 279 / 142<br>(312 / 159) | 277 / 141<br>(312 / 158) |
| | All (log-uniform) | 159 / 48.6<br>(215 / 71.1) | 246 / 124<br>(309 / 155) | 248 / 125<br>(308 / 155) | 248 / 125<br>(307 / 155) |
| `mathri_lbeta_p0_x4` | (0, π/2]² | 284 / 56.2<br>(361 / 76.2) | 380 / 92.7<br>(456 / 113) | 381 / 93.6<br>(457 / 113) | 380 / 92.7<br>(456 / 112) |
| | All (log-uniform) | 282 / 58.4<br>(370 / 80.4) | 393 / 95.6<br>(499 / 124) | 393 / 96.8<br>(499 / 123) | 396 / 97.0<br>(499 / 123) |
| `mathri_lbeta_p0_x8` | (0, π/2]² | 497 / 58.4<br>(680 / 81.8) | 610 / 75.5<br>(797 / 99.1) | 612 / 75.6<br>(797 / 98.8) | 615 / 76.1<br>(797 / 98.7) |
| | All (log-uniform) | 555 / 67.0<br>(750 / 91.7) | 692 / 86.0<br>(911 / 113) | 692 / 86.2<br>(911 / 113) | 693 / 86.2<br>(911 / 113) |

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
