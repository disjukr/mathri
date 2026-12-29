# `mathri_lambertw0_*`: the principal branch of Lambert's `W`

`lambertw0(x) = W₀(x)`, the `y ≥ -1` with `y·e^y = x`, for binary64 `x ≥ -1/e` (`Mathri/Special/Lambertw0/Spec64.lean`): `±0` give `±0`, `+∞` gives `+∞`, and `x < -1/e`, `-∞` and NaN give NaN (invalid, but for NaN). No binary64 is `-1/e`. The binary32 version is on [its own page](lambertw0f.md).

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_lambertw0_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Lambertw0.F64.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lambert_W0` | [-1/e, π/2] | 580 / 405 | 580 / 406 | 580 / 407 | 580 / 407 |
| | All (log-uniform) | 142 / 64.3 | 142 / 63.8 | 142 / 63.9 | 141 / 64.2 |
| `mathri_lambertw0_p0` | [-1/e, π/2] | 86.8 / 25.6<br>(108 / 35.6) | 168 / 169<br>(187 / 190) | 168 / 170<br>(187 / 190) | 168 / 170<br>(187 / 190) |
| | All (log-uniform) | 33.8 / 18.3<br>(39.0 / 20.8) | 119 / 119<br>(125 / 125) | 119 / 119<br>(125 / 125) | 119 / 119<br>(125 / 125) |
| `mathri_lambertw0_p0_x2` | [-1/e, π/2] | 127 / 34.4<br>(138 / 41.1) | 215 / 109<br>(221 / 113) | 215 / 109<br>(221 / 113) | 215 / 109<br>(221 / 113) |
| | All (log-uniform) | 97.9 / 29.7<br>(104 / 32.8) | 177 / 89.7<br>(184 / 93.1) | 177 / 89.9<br>(184 / 92.7) | 177 / 90.1<br>(184 / 92.8) |
| `mathri_lambertw0_p0_x4` | [-1/e, π/2] | 206 / 39.4<br>(238 / 47.9) | 299 / 71.6<br>(326 / 79.2) | 300 / 72.0<br>(325 / 79.2) | 300 / 71.8<br>(326 / 79.2) |
| | All (log-uniform) | 181 / 38.5<br>(202 / 43.6) | 275 / 65.4<br>(290 / 70.5) | 274 / 65.3<br>(290 / 70.0) | 274 / 65.5<br>(291 / 70.3) |
| `mathri_lambertw0_p0_x8` | [-1/e, π/2] | 357 / 41.2<br>(432 / 50.5) | 461 / 56.3<br>(539 / 66.0) | 461 / 56.2<br>(537 / 66.0) | 461 / 56.2<br>(539 / 66.2) |
| | All (log-uniform) | 336 / 39.8<br>(395 / 47.4) | 438 / 54.2<br>(496 / 61.1) | 439 / 53.8<br>(497 / 61.0) | 437 / 53.7<br>(497 / 61.1) |

## The program

`Mathri/Special/Lambertw0/F64/Fn.lean`, with FMA or without:

    1/16 ≤ x                 the row of log x
    2^-60 ≤ |x| < 1/16       x + l,  l = x³·q(x) - x²
    -1/4 < x ≤ -1/16         the row of x
    -1/e < x ≤ -1/4          the row of p = √(2(e·x + 1))
    |x| < 2^-60              x

A row holds the centre `c` of a cell, `h0 ≈ |W(c)|` and the coefficients of a polynomial of degree 12 in `z`, the argument less `c`. The result is `h0 + l` with one rounding that matters: `l` is far smaller than `h0`, so its own errors hardly count. The leading bits of the argument choose the row: eight per binade for `log x` and `x`, steps of 1/16 for `p`.

* `log x` is a pair, from the reduction and the tables of `mathri_log2` (`lnA`), so that `z` is good to far more than 53 bits.
* `W₀` has a square-root singularity at `-1/e`, which `p` removes. `e·x + 1` is computed with `e` in two parts, and `p` as `ph + r/(2p)`, `r` the remainder of the square root. The reciprocal `1/(2c)` is a word of the row: no division (`pq`, `pz`).

[`lambertwm1`](lambertwm1.md) shares everything but the table.

## The proof

`w = |W(x)|` is the zero of `log w + w - log x` for `x > 0`, and of `log w - w - log(-x)` for `x < 0`; in `p` the known side is `log(1 - p²/2) - 1`. For the polynomial `P` of a row, `S = log P ± P + A` has the derivative `D/(P·M)` with a polynomial `D`, which is bounded over the cell in Chebyshev's basis; with the value of `S` at the centre that bounds `S`, and a small `S` puts `P` near the branch (`Mathri/Special/Lambertw0/F64/Near.lean`). The rounding errors of the kernel are bounded by a computation on the row's words (`Ker.lean`, `Row.lean`). All of it is rational arithmetic checked by the kernel, one theorem for a few rows (`Cert/`), written with the tables by `tools/gen_lambertw64.py`.

## Tests

`tests/ext_lambertw64.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.
