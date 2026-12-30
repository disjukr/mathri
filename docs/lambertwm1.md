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
| `mathri_lambertwm1_p0` | [-1/e, 0) | 93.5 / 27.2<br>(114 / 35.7) | 176 / 175<br>(197 / 197) | 176 / 175<br>(197 / 197) | 176 / 176<br>(196 / 197) |
| | All (log-uniform) | 87.9 / 21.1<br>(112 / 34.6) | 169 / 172<br>(190 / 193) | 169 / 172<br>(190 / 193) | 169 / 172<br>(190 / 193) |
| `mathri_lambertwm1_p0_x2` | [-1/e, 0) | 127 / 37.2<br>(139 / 43.9) | 216 / 109<br>(233 / 118) | 216 / 109<br>(233 / 118) | 217 / 109<br>(233 / 118) |
| | All (log-uniform) | 119 / 28.0<br>(129 / 33.4) | 203 / 103<br>(211 / 108) | 201 / 103<br>(211 / 108) | 201 / 103<br>(211 / 108) |
| `mathri_lambertwm1_p0_x4` | [-1/e, 0) | 212 / 40.0<br>(245 / 48.2) | 303 / 72.7<br>(335 / 81.3) | 303 / 72.7<br>(335 / 81.3) | 303 / 72.7<br>(335 / 81.3) |
| | All (log-uniform) | 164 / 25.4<br>(180 / 30.7) | 252 / 59.5<br>(269 / 64.7) | 252 / 59.6<br>(269 / 64.5) | 252 / 59.6<br>(270 / 64.6) |
| `mathri_lambertwm1_p0_x8` | [-1/e, 0) | 320 / 35.4<br>(388 / 43.7) | 424 / 51.8<br>(491 / 60.2) | 424 / 51.8<br>(491 / 60.2) | 424 / 51.8<br>(490 / 60.2) |
| | All (log-uniform) | 201 / 20.3<br>(248 / 26.1) | 306 / 36.9<br>(352 / 42.8) | 304 / 36.8<br>(353 / 42.8) | 303 / 36.9<br>(352 / 42.7) |

## The program

`wm1F` in `Mathri/Special/Lambertw0/F64/Fn.lean`:

    -1/(2e) < x < 0          the row of -log(-x)
    -1/e < x ≤ -1/(2e)       the row of p = √(2(e·x + 1))

The rows, the pair of the logarithm and `p` are those of [`lambertw0`](lambertw0.md), with a table of its own. A subnormal `x` is multiplied by `2^52` first, by a select.

## The proof

As for [`lambertw0`](lambertw0.md#the-proof), with `w = -W₋₁(x) ≥ 1`, the other zero of `log w - w - log(-x)`.

## Tests

`tests/ext_lambertw64.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.
