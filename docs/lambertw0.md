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
| `mathri_lambertw0_p0` | [-1/e, π/2] | 86.8 / 26.1<br>(109 / 35.9) | 168 / 170<br>(187 / 190) | 168 / 170<br>(187 / 190) | 168 / 170<br>(187 / 190) |
| | All (log-uniform) | 33.8 / 18.4<br>(38.9 / 20.3) | 119 / 119<br>(125 / 124) | 119 / 119<br>(127 / 124) | 119 / 119<br>(125 / 124) |
| `mathri_lambertw0_p0_x2` | [-1/e, π/2] | 125 / 34.6<br>(135 / 41.3) | 210 / 107<br>(222 / 114) | 210 / 107<br>(222 / 114) | 210 / 107<br>(221 / 114) |
| | All (log-uniform) | 98.3 / 30.1<br>(101 / 32.7) | 180 / 90.8<br>(184 / 92.1) | 180 / 90.7<br>(184 / 93.7) | 180 / 90.7<br>(184 / 93.5) |
| `mathri_lambertw0_p0_x4` | [-1/e, π/2] | 203 / 38.5<br>(229 / 46.5) | 297 / 71.2<br>(320 / 77.8) | 297 / 71.0<br>(322 / 77.8) | 297 / 71.2<br>(321 / 77.7) |
| | All (log-uniform) | 179 / 37.0<br>(196 / 42.4) | 272 / 64.7<br>(289 / 69.9) | 270 / 64.3<br>(290 / 69.8) | 272 / 64.7<br>(289 / 69.7) |
| `mathri_lambertw0_p0_x8` | [-1/e, π/2] | 355 / 41.4<br>(418 / 49.5) | 460 / 56.1<br>(522 / 64.1) | 460 / 56.2<br>(521 / 64.1) | 460 / 56.1<br>(523 / 64.2) |
| | All (log-uniform) | 342 / 40.3<br>(391 / 46.9) | 444 / 54.5<br>(496 / 61.0) | 444 / 54.5<br>(496 / 60.9) | 445 / 54.5<br>(495 / 61.1) |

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
