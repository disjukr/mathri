# `mathri_dilogf_*`: binary32 dilogarithm

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_dilog` | [-π/2, π/2] | 346 / 273 | 346 / 270 | 345 / 270 | 345 / 270 |
| | All (log-uniform) | 162 / 96.1 | 162 / 93.7 | 162 / 94.0 | 162 / 93.7 |
| `mathri_dilogf_p0` | [-π/2, π/2] | 224 / 69.6<br>(224 / 69.6) | 308 / 308<br>(308 / 308) | 308 / 308<br>(308 / 308) | 309 / 308<br>(309 / 308) |
| | All (log-uniform) | 207 / 54.1<br>(207 / 54.2) | 288 / 287<br>(288 / 287) | 288 / 287<br>(288 / 287) | 288 / 287<br>(288 / 287) |
| `mathri_dilogf_p0_x4` | [-π/2, π/2] | 588 / 132<br>(588 / 132) | 670 / 169<br>(670 / 169) | 670 / 169<br>(671 / 169) | 670 / 169<br>(670 / 169) |
| | All (log-uniform) | 426 / 92.9<br>(426 / 92.9) | 517 / 130<br>(518 / 130) | 518 / 130<br>(518 / 130) | 517 / 130<br>(519 / 131) |
| `mathri_dilogf_p0_x8` | [-π/2, π/2] | 1172 / 140<br>(1176 / 139) | 1284 / 159<br>(1284 / 160) | 1285 / 159<br>(1286 / 160) | 1284 / 159<br>(1285 / 159) |
| | All (log-uniform) | 791 / 94.6<br>(795 / 94.6) | 909 / 113<br>(909 / 113) | 910 / 113<br>(909 / 112) | 909 / 113<br>(908 / 113) |
| `mathri_dilogf_p0_x16` | [-π/2, π/2] | 2529 / 157<br>(2519 / 157) | 2660 / 166<br>(2644 / 165) | 2658 / 166<br>(2645 / 165) | 2662 / 166<br>(2645 / 165) |
| | All (log-uniform) | 1587 / 98.3<br>(1581 / 98.0) | 1707 / 106<br>(1699 / 106) | 1707 / 106<br>(1698 / 106) | 1708 / 106<br>(1698 / 106) |

## What is promised

The real dilogarithm `Re Li₂(x) = -∫₀ˣ log|1-t|/t dt`, which is `Σ xᵏ/k²` on `[-1, 1]`, for every finite `x`, faithful (`p0`: within 1 ulp), with no axiom. `±0` give `±0`, both infinities give `-∞` (the limits), and NaN gives NaN. The statement is `Mathri.Special.Dilog.DilogSpec32` in [`Mathri/Special/Dilog/Spec.lean`](../Mathri/Special/Dilog/Spec.lean); the function is defined there by the integral.

There is no `cr` and no `in` yet: they need a search of the hard cases, which has not been made.

## Program

In binary64, without FMA, so one program serves both kinds of targets. `S(z)` is the sum of the first 30 terms of the series, by Horner's scheme, for `|z| ≤ 1/2`. Elsewhere the result is `c + L·(h·L - K) + s·S(z)`, one function (`core`) with two logarithms (the faithful binary64 [`log`](log.md)) and one division:

| `x` | `c` | `L` | `K` | `h` | `s` | `z` | equation |
|---|---|---|---|---|---|---|---|
| `x < -2` | `-π²/6` | `log(-x)` | 0 | -1/2 | -1 | `1/x` | inversion |
| `[-2, -1)` | `-π²/6` | `log(1-x)` | `log(-x)` | 1/2 | 1 | `1/(1-x)` | inversion, Landen |
| `[-1, -1/2)` | 0 | `log(1-x)` | 0 | -1/2 | -1 | `x/(x-1)` | Landen |
| `[-1/2, 1/2]` | | | | | | | `S(x)` |
| `(1/2, 1)` | `π²/6` | `log x` | `log(1-x)` | 0 | -1 | `1-x` | reflection |
| 1 | `π²/6` | | | | | | |
| `(1, 2)` | `π²/6` | `log x` | `log(x-1)` | 1/2 | 1 | `(x-1)/x` | inversion, reflection |
| `x ≥ 2` | `π²/3` | `log x` | 0 | -1/2 | -1 | `1/x` | inversion |

## Proof

- [`Mathri/Special/Dilog/Real.lean`](../Mathri/Special/Dilog/Real.lean): the integral exists; its derivative and continuity; the error of the partial sums, from that of the series of `log(1-t)` by the mean value theorem; `Li₂(1) = π²/6`, from `Σ 1/k²`; and each functional equation, by a zero derivative and a limit or a value at a point.
- `Li₂` has a zero at `12.5951703698…`. No binary32 number brings it below `2^-24` there ([`Mathri/Special/Dilog/Bounds.lean`](../Mathri/Special/Dilog/Bounds.lean): the values at the two nearest ones, `6.8·10^-8` and `-1.2·10^-7`, and monotonicity). The error of the program on `[8, 16]` is below `2^-48`, half an ulp of `2^-24`, so the zero needs no path of its own.
- [`Mathri/Special/Dilog/F32/P0/Fn.lean`](../Mathri/Special/Dilog/F32/P0/Fn.lean) has the program and the error of `S` and `core`, [`Spec.lean`](../Mathri/Special/Dilog/F32/P0/Spec.lean) that of each range against the size of `Li₂` there.

## Tests

[`tests/ext_dilog.c`](../tests/ext_dilog.c) compares every name and its SPMD versions with MPFR's `mpfr_li2`, in the four rounding modes, with more inputs around the ends of the ranges, `1` and the zero.
