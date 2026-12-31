# `mathri_lbetaf_*`, `mathri_lbeta_*`: the logarithm of the beta function

`lbeta(a, b) = log B(a, b) = log(Γ(a)Γ(b)/Γ(a + b))`, for finite positive `a` and `b`. SciPy calls it `betaln`, GSL `gsl_sf_lnbeta`, R `lbeta`. A zero of either sign gives `+∞` with a zero or a finite positive argument, `+∞` gives `-∞` with `+∞` or a finite positive argument. A negative argument, `-∞`, a zero with `+∞`, and NaN give NaN; other libraries continue `log |B(a, b)|` to negative arguments.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lnbeta` | (0, π/2]² | 765 / 686 | 765 / 685 | 765 / 685 | 764 / 685 |
| | All (log-uniform) | 265 / 145 | 264 / 145 | 265 / 145 | 265 / 145 |
| pxfm `f_lnbetaf` | (0, π/2]² | 86.1 / 63.8 | 86.1 / 63.3 | 86.3 / 63.4 | 86.2 / 63.4 |
| | All (log-uniform) | 96.9 / 57.4 | 96.9 / 57.5 | 96.8 / 57.5 | 96.8 / 57.6 |
| `mathri_lbetaf_p0k` | (0, π/2]² | 103 / 57.2<br>(147 / 84.1) | 192 / 194<br>(247 / 249) | 193 / 194<br>(247 / 249) | 193 / 194<br>(247 / 248) |
| | All (log-uniform) | 120 / 47.2<br>(155 / 68.0) | 198 / 198<br>(238 / 238) | 198 / 198<br>(238 / 238) | 198 / 198<br>(238 / 238) |
| `mathri_lbetaf_p0k_x4` | (0, π/2]² | 233 / 45.1<br>(298 / 62.1) | 322 / 81.7<br>(389 / 97.8) | 322 / 81.7<br>(389 / 97.9) | 322 / 81.6<br>(389 / 97.8) |
| | All (log-uniform) | 285 / 62.1<br>(389 / 87.1) | 373 / 94.1<br>(481 / 121) | 373 / 94.0<br>(481 / 122) | 374 / 94.0<br>(481 / 121) |
| `mathri_lbetaf_p0k_x8` | (0, π/2]² | 420 / 46.2<br>(525 / 58.6) | 521 / 64.3<br>(621 / 76.7) | 521 / 64.2<br>(622 / 76.7) | 520 / 64.1<br>(621 / 76.7) |
| | All (log-uniform) | 624 / 73.7<br>(868 / 104) | 738 / 91.4<br>(977 / 121) | 737 / 91.3<br>(978 / 122) | 738 / 91.5<br>(977 / 122) |
| `mathri_lbetaf_p0k_x16` | (0, π/2]² | 763 / 46.9<br>(1035 / 63.5) | 895 / 55.3<br>(1162 / 72.1) | 894 / 55.4<br>(1163 / 72.3) | 892 / 55.4<br>(1162 / 72.4) |
| | All (log-uniform) | 1365 / 84.8<br>(1972 / 123) | 1494 / 93.2<br>(2112 / 131) | 1494 / 93.3<br>(2109 / 131) | 1495 / 93.1<br>(2111 / 132) |
| GSL `gsl_sf_lnbeta` | (0, π/2]² | 846 / 731 | 847 / 732 | 846 / 732 | 847 / 733 |
| | All (log-uniform) | 246 / 122 | 219 / 110 | 246 / 123 | 246 / 123 |
| Cephes `lbeta` | (0, π/2]² | 216 / 184 | 215 / 182 | 215 / 183 | 214 / 184 |
| | All (log-uniform) | 182 / 140 | 182 / 134 | 182 / 143 | 182 / 137 |
| pxfm `f_lnbeta` | (0, π/2]² | 196 / 110 | 196 / 110 | 196 / 110 | 196 / 111 |
| | All (log-uniform) | 269 / 157 | 269 / 157 | 268 / 157 | 268 / 157 |
| `mathri_lbeta_p0k` | (0, π/2]² | 97.3 / 56.4<br>(141 / 82.8) | 191 / 193<br>(245 / 245) | 189 / 192<br>(245 / 245) | 189 / 191<br>(245 / 245) |
| | All (log-uniform) | 110 / 41.1<br>(150 / 63.2) | 195 / 194<br>(232 / 234) | 194 / 193<br>(232 / 233) | 193 / 193<br>(233 / 234) |
| `mathri_lbeta_p0k_x2` | (0, π/2]² | 162 / 51.4<br>(195 / 68.7) | 252 / 130<br>(284 / 146) | 249 / 129<br>(284 / 145) | 247 / 128<br>(284 / 146) |
| | All (log-uniform) | 158 / 48.7<br>(212 / 71.2) | 248 / 126<br>(305 / 155) | 245 / 125<br>(304 / 155) | 245 / 125<br>(305 / 154) |
| `mathri_lbeta_p0k_x4` | (0, π/2]² | 238 / 44.9<br>(304 / 61.2) | 332 / 81.0<br>(403 / 97.9) | 333 / 80.7<br>(403 / 98.0) | 333 / 80.5<br>(403 / 97.9) |
| | All (log-uniform) | 301 / 54.9<br>(386 / 77.0) | 391 / 95.9<br>(496 / 122) | 391 / 95.6<br>(496 / 122) | 390 / 95.3<br>(496 / 122) |
| `mathri_lbeta_p0k_x8` | (0, π/2]² | 410 / 46.4<br>(515 / 58.3) | 531 / 65.9<br>(631 / 78.0) | 530 / 65.5<br>(630 / 77.7) | 529 / 65.4<br>(632 / 77.9) |
| | All (log-uniform) | 538 / 64.3<br>(739 / 88.9) | 677 / 84.3<br>(894 / 111) | 678 / 84.1<br>(893 / 111) | 677 / 83.9<br>(893 / 111) |

## What they promise

`mathri_lbetaf_pNk(a, b)` and `mathri_lbeta_pNk(a, b)` are within `2^N·(1 + κ)` ulp of `f = log B(a, b)`, `κ = (|a·∂f/∂a| + |b·∂f/∂b|)/|f|`, for all finite positive `a` and `b`, with no axiom ([the accuracy `_pNk`](special.md#the-accuracy-_pnk)). The result is `-∞` only where a value that near is beyond the largest finite number.

`log B(a, b)` is `0` on a curve through `(1, 1)`, and no lower bound of its magnitude at the pairs of floating-point numbers next to that curve is known, so a bound in ulps alone cannot be proved. More is proved than the promise, with a fixed error in the place of `κ` (`p0_strong` in the modules of the programs):

| Function | Within an ulp or, if larger, | An ulp is the larger one from |
|---|---|---|
| `mathri_lbetaf_p0k` | `2^-51` | `|log B| ≥ 2^-28` |
| `mathri_lbeta_p0k` | `2^-53` | `|log B| ≥ 1/2` |

It implies the promise because `κ·|f| ≥ 1` (`one_le_sens` in `Mathri/Special/Lbeta/Sens.lean`): `ψ` grows by at least `1/a - 1/(a + b)` from `a` to `a + b`, so that `|a·∂f/∂a| ≥ b/(a + b)`, and likewise for `b`.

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
