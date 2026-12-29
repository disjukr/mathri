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
| `mathri_lbetaf_p0` | (0, π/2]² | 104 / 58.5<br>(148 / 84.3) | 192 / 195<br>(247 / 249) | 192 / 195<br>(247 / 249) | 192 / 195<br>(247 / 249) |
| | All (log-uniform) | 120 / 48.4<br>(155 / 68.3) | 199 / 199<br>(237 / 237) | 199 / 199<br>(238 / 237) | 198 / 198<br>(238 / 237) |
| `mathri_lbetaf_p0_x4` | (0, π/2]² | 233 / 45.6<br>(301 / 63.1) | 324 / 81.9<br>(385 / 97.7) | 322 / 81.8<br>(384 / 97.6) | 322 / 81.9<br>(388 / 97.9) |
| | All (log-uniform) | 288 / 63.4<br>(392 / 88.7) | 377 / 94.3<br>(484 / 122) | 376 / 94.7<br>(485 / 122) | 376 / 94.8<br>(484 / 122) |
| `mathri_lbetaf_p0_x8` | (0, π/2]² | 415 / 46.4<br>(525 / 59.4) | 518 / 63.3<br>(623 / 76.6) | 516 / 63.2<br>(622 / 76.8) | 517 / 63.3<br>(623 / 76.7) |
| | All (log-uniform) | 642 / 77.2<br>(898 / 108) | 758 / 94.1<br>(1009 / 126) | 758 / 94.0<br>(1012 / 125) | 759 / 94.0<br>(1010 / 125) |
| `mathri_lbetaf_p0_x16` | (0, π/2]² | 810 / 49.8<br>(1073 / 66.2) | 936 / 58.1<br>(1196 / 74.6) | 936 / 58.0<br>(1196 / 74.6) | 934 / 58.1<br>(1199 / 74.7) |
| | All (log-uniform) | 1501 / 93.2<br>(2158 / 134) | 1635 / 102<br>(2287 / 143) | 1633 / 102<br>(2291 / 143) | 1633 / 102<br>(2289 / 143) |
| GSL `gsl_sf_lnbeta` | (0, π/2]² | 846 / 731 | 847 / 732 | 846 / 732 | 847 / 733 |
| | All (log-uniform) | 246 / 122 | 219 / 110 | 246 / 123 | 246 / 123 |
| Cephes `lbeta` | (0, π/2]² | 216 / 184 | 215 / 182 | 215 / 183 | 214 / 184 |
| | All (log-uniform) | 182 / 140 | 182 / 134 | 182 / 143 | 182 / 137 |
| pxfm `f_lnbeta` | (0, π/2]² | 196 / 110 | 196 / 110 | 196 / 110 | 196 / 111 |
| | All (log-uniform) | 269 / 157 | 269 / 157 | 268 / 157 | 268 / 157 |
| `mathri_lbeta_p0` | (0, π/2]² | 97.5 / 57.0<br>(142 / 83.2) | 191 / 193<br>(245 / 246) | 190 / 192<br>(244 / 246) | 190 / 192<br>(244 / 246) |
| | All (log-uniform) | 111 / 41.9<br>(150 / 63.8) | 194 / 195<br>(233 / 236) | 194 / 194<br>(232 / 236) | 193 / 194<br>(232 / 235) |
| `mathri_lbeta_p0_x2` | (0, π/2]² | 162 / 50.8<br>(196 / 67.7) | 250 / 128<br>(285 / 145) | 249 / 128<br>(285 / 146) | 248 / 127<br>(285 / 145) |
| | All (log-uniform) | 159 / 48.0<br>(213 / 70.1) | 247 / 124<br>(306 / 154) | 249 / 125<br>(306 / 154) | 245 / 124<br>(306 / 155) |
| `mathri_lbeta_p0_x4` | (0, π/2]² | 238 / 45.2<br>(307 / 61.9) | 336 / 82.3<br>(402 / 98.7) | 336 / 82.2<br>(403 / 98.3) | 336 / 81.8<br>(402 / 98.4) |
| | All (log-uniform) | 278 / 57.7<br>(364 / 78.6) | 390 / 95.7<br>(493 / 121) | 390 / 95.4<br>(494 / 121) | 390 / 94.8<br>(493 / 121) |
| `mathri_lbeta_p0_x8` | (0, π/2]² | 413 / 46.3<br>(520 / 59.8) | 515 / 63.7<br>(630 / 77.7) | 516 / 63.9<br>(629 / 77.7) | 516 / 63.5<br>(631 / 77.8) |
| | All (log-uniform) | 532 / 64.6<br>(734 / 89.2) | 674 / 83.8<br>(893 / 111) | 673 / 83.9<br>(894 / 111) | 673 / 83.9<br>(893 / 111) |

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
