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
| `mathri_lambertwm1_p0` | [-1/e, 0) | 92.8 / 27.8<br>(114 / 36.0) | 175 / 175<br>(197 / 197) | 175 / 175<br>(197 / 197) | 173 / 175<br>(197 / 198) |
| | All (log-uniform) | 88.2 / 20.9<br>(112 / 34.5) | 169 / 171<br>(191 / 192) | 169 / 171<br>(190 / 192) | 169 / 171<br>(191 / 192) |
| `mathri_lambertwm1_p0_x2` | [-1/e, 0) | 130 / 37.2<br>(139 / 43.9) | 218 / 110<br>(225 / 113) | 218 / 110<br>(225 / 114) | 218 / 110<br>(225 / 114) |
| | All (log-uniform) | 121 / 27.9<br>(129 / 32.9) | 199 / 102<br>(207 / 106) | 199 / 102<br>(207 / 106) | 199 / 102<br>(207 / 106) |
| `mathri_lambertwm1_p0_x4` | [-1/e, 0) | 217 / 41.3<br>(251 / 49.6) | 303 / 73.0<br>(340 / 82.4) | 304 / 73.0<br>(341 / 82.5) | 304 / 72.8<br>(341 / 82.4) |
| | All (log-uniform) | 165 / 25.9<br>(182 / 31.5) | 255 / 60.3<br>(273 / 65.5) | 255 / 60.4<br>(273 / 64.9) | 255 / 60.4<br>(272 / 65.4) |
| `mathri_lambertwm1_p0_x8` | [-1/e, 0) | 321 / 36.6<br>(405 / 46.3) | 433 / 52.9<br>(513 / 62.6) | 431 / 52.6<br>(512 / 62.7) | 431 / 52.2<br>(513 / 62.7) |
| | All (log-uniform) | 200 / 21.3<br>(250 / 26.8) | 305 / 36.8<br>(358 / 43.5) | 305 / 36.8<br>(359 / 43.5) | 306 / 36.8<br>(358 / 43.5) |

## The program

`wm1F` in `Mathri/Special/Lambertw0/F64/Fn.lean`:

    -1/(2e) < x < 0          the row of -log(-x)
    -1/e < x ≤ -1/(2e)       the row of p = √(2(e·x + 1))

The rows, the pair of the logarithm and `p` are those of [`lambertw0`](lambertw0.md), with a table of its own. A subnormal `x` is multiplied by `2^52` first, by a select.

## The proof

As for [`lambertw0`](lambertw0.md#the-proof), with `w = -W₋₁(x) ≥ 1`, the other zero of `log w - w - log(-x)`.

## Tests

`tests/ext_lambertw64.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.
