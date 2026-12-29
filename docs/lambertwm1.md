# `mathri_lambertwm1_*`: the lower branch of Lambert's `W`

`lambertwm1(x) = W₋₁(x)`, the `y ≤ -1` with `y·e^y = x`, for binary64 `-1/e ≤ x < 0` (`Mathri/Special/Lambertwm1/Spec64.lean`): `-0` gives `-∞` (division by zero), and `+0`, `x < -1/e`, `x > 0`, `±∞` and NaN give NaN (invalid, but for NaN). The binary32 version is on [its own page](lambertwm1f.md).

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_lambertwm1_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Lambertwm1.F64.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lambert_Wm1` | [-1/e, 0) | 318 / 197 | 318 / 197 | 318 / 197 | 318 / 197 |
| | All (log-uniform) | 191 / 62.2 | 191 / 62.1 | 191 / 62.0 | 191 / 62.0 |
| `mathri_lambertwm1_p0` | [-1/e, 0) | 93.6 / 27.7<br>(114 / 36.4) | 176 / 176<br>(197 / 197) | 176 / 176<br>(197 / 197) | 176 / 176<br>(197 / 197) |
| | All (log-uniform) | 88.3 / 20.9<br>(112 / 34.8) | 169 / 171<br>(191 / 192) | 169 / 171<br>(191 / 192) | 169 / 171<br>(191 / 192) |
| `mathri_lambertwm1_p0_x2` | [-1/e, 0) | 128 / 37.2<br>(139 / 43.8) | 217 / 109<br>(234 / 118) | 217 / 109<br>(234 / 118) | 217 / 109<br>(234 / 118) |
| | All (log-uniform) | 119 / 28.0<br>(129 / 33.4) | 202 / 103<br>(212 / 109) | 201 / 103<br>(212 / 109) | 202 / 103<br>(212 / 109) |
| `mathri_lambertwm1_p0_x4` | [-1/e, 0) | 212 / 40.4<br>(247 / 48.5) | 304 / 72.8<br>(338 / 82.1) | 304 / 72.7<br>(339 / 82.2) | 304 / 72.8<br>(339 / 82.1) |
| | All (log-uniform) | 164 / 25.3<br>(182 / 31.3) | 248 / 58.6<br>(274 / 65.7) | 249 / 58.6<br>(274 / 65.6) | 249 / 58.7<br>(274 / 65.5) |
| `mathri_lambertwm1_p0_x8` | [-1/e, 0) | 318 / 35.7<br>(396 / 45.6) | 427 / 52.2<br>(500 / 61.0) | 428 / 52.0<br>(499 / 61.0) | 426 / 51.9<br>(499 / 61.0) |
| | All (log-uniform) | 199 / 20.6<br>(250 / 27.4) | 308 / 37.1<br>(353 / 42.8) | 307 / 37.0<br>(353 / 42.8) | 306 / 36.9<br>(353 / 42.7) |

## The program

`wm1F` in `Mathri/Special/Lambertw0/F64/Fn.lean`:

    -1/(2e) < x < 0          the row of -log(-x)
    -1/e < x ≤ -1/(2e)       the row of p = √(2(e·x + 1))

The rows, the pair of the logarithm and `p` are those of [`lambertw0`](lambertw0.md), with a table of its own. A subnormal `x` is multiplied by `2^52` first, by a select.

## The proof

As for [`lambertw0`](lambertw0.md#the-proof), with `w = -W₋₁(x) ≥ 1`, the other zero of `log w - w - log(-x)`.

## Tests

`tests/ext_lambertw64.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.
