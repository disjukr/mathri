# `mathri_ndtri_*` and `mathri_ndtrif_*`: the quantile function of the normal law

`ndtri(x) = Φ⁻¹(x)` for `0 < x < 1`, with `Φ` the distribution function of the standard normal law (`Mathri/Special/Ndtri/Spec.lean`; Mathlib's `cdf (gaussianReal 0 1)`): `±0` give `-∞` and `1` gives `+∞` (division by zero), `1/2` gives `+0`, `x < 0`, `x > 1`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: the result at the least binary32 is about -14.1, at the least binary64 about -38.5.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_ndtrif_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Ndtri.F32.CR.Gen.cr`, `certifiedIn` | `Mathri.TMD.ndtrif_cell` |
| `mathri_ndtrif_in` | strict enclosure | `Mathri.Special.Ndtri.F32.CR.Gen.certifiedIn` | `Mathri.TMD.ndtrif_cell` |
| `mathri_ndtrif_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | as `_cr`, whose program they run | as `_cr` |
| the work version `mathri_ndtrif_p0` | within one ulp | `Mathri.Special.Ndtri.F32.P0.Gen.p0` | none |
| `mathri_ndtri_pN`, `N ≥ 3` | within 2<sup>N</sup> ulp | `Mathri.Special.Ndtri.F64.P3.Gen.p3` | none |

The binary64 family has no `_cr` and no `_in`: no search has decided its hard cases. Not timed yet.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_cdf_ugaussian_Pinv` | (0, 1) | 70.5 / 14.8 | 70.6 / 15.5 | 70.6 / 15.5 | 70.6 / 15.5 |
| | All (log-uniform) | 111 / 19.6 | 111 / 19.6 | 111 / 19.6 | 111 / 19.6 |
| Cephes `ndtri` | (0, 1) | 112 / 49.6 | 112 / 50.5 | 112 / 50.4 | 112 / 50.4 |
| | All (log-uniform) | 215 / 126 | 214 / 125 | 214 / 125 | 214 / 126 |
| `mathri_ndtri_p3` | (0, 1) | 162 / 30.6<br>(162 / 30.5) | 161 / 34.5<br>(161 / 34.5) | 161 / 34.5<br>(161 / 34.5) | 161 / 34.5<br>(161 / 34.3) |
| | All (log-uniform) | 161 / 34.5<br>(161 / 34.4) | 146 / 29.0<br>(146 / 29.0) | 146 / 29.0<br>(146 / 29.0) | 146 / 29.1<br>(146 / 29.0) |
| `mathri_ndtri_p3_x2` | (0, 1) | 203 / 44.9<br>(203 / 44.8) | 187 / 37.6<br>(187 / 37.7) | 187 / 37.7<br>(187 / 37.7) | 187 / 37.6<br>(187 / 37.7) |
| | All (log-uniform) | 179 / 32.5<br>(179 / 32.4) | 184 / 30.9<br>(183 / 30.9) | 183 / 30.9<br>(183 / 30.9) | 183 / 30.9<br>(183 / 30.9) |
| `mathri_ndtri_p3_x4` | (0, 1) | 333 / 62.8<br>(332 / 62.8) | 254 / 44.4<br>(254 / 44.4) | 254 / 44.5<br>(254 / 44.4) | 254 / 44.5<br>(254 / 44.5) |
| | All (log-uniform) | 235 / 36.8<br>(235 / 36.8) | 241 / 39.1<br>(240 / 39.2) | 240 / 39.1<br>(241 / 39.1) | 241 / 39.1<br>(241 / 39.1) |
| `mathri_ndtri_p3_x8` | (0, 1) | 502 / 56.9<br>(502 / 57.0) | 336 / 36.4<br>(335 / 36.4) | 336 / 36.4<br>(336 / 36.4) | 336 / 36.4<br>(336 / 36.4) |
| | All (log-uniform) | 258 / 25.7<br>(257 / 25.8) | 258 / 25.4<br>(258 / 25.4) | 258 / 25.4<br>(258 / 25.4) | 259 / 25.4<br>(258 / 25.4) |
| GSL `gsl_cdf_ugaussian_Pinv` | (0, 1) | 77.7 / 16.9 | 77.5 / 17.6 | 77.5 / 17.6 | 77.6 / 17.0 |
| | All (log-uniform) | 129 / 41.6 | 129 / 41.5 | 128 / 41.5 | 129 / 41.4 |
| Cephes `ndtrif` | (0, 1) | 119 / 41.7 | 120 / 42.0 | 120 / 42.1 | 120 / 42.5 |
| | All (log-uniform) | 228 / 71.6 | 228 / 71.6 | 228 / 71.6 | 228 / 71.6 |
| `mathri_ndtrif_cr` | (0, 1) | 169 / 34.4<br>(169 / 34.5) | 280 / 278<br>(280 / 278) | 279 / 277<br>(280 / 278) | 285 / 285<br>(285 / 285) |
| | All (log-uniform) | 168 / 36.8<br>(168 / 37.1) | 282 / 284<br>(283 / 284) | 282 / 283<br>(282 / 283) | 284 / 284<br>(284 / 284) |
| `mathri_ndtrif_cr_x4` | (0, 1) | 332 / 64.4<br>(332 / 64.5) | 435 / 111<br>(437 / 111) | 435 / 111<br>(437 / 112) | 438 / 111<br>(439 / 111) |
| | All (log-uniform) | 233 / 37.5<br>(234 / 37.7) | 340 / 88.8<br>(339 / 89.1) | 339 / 88.4<br>(340 / 89.1) | 342 / 88.6<br>(342 / 88.8) |
| `mathri_ndtrif_cr_x8` | (0, 1) | 526 / 58.5<br>(527 / 58.8) | 659 / 81.3<br>(664 / 81.8) | 660 / 81.4<br>(665 / 82.1) | 671 / 82.6<br>(675 / 83.4) |
| | All (log-uniform) | 298 / 30.2<br>(299 / 30.2) | 436 / 53.3<br>(438 / 53.8) | 437 / 53.5<br>(440 / 53.9) | 448 / 54.7<br>(450 / 55.3) |
| `mathri_ndtrif_cr_x16` | (0, 1) | 901 / 54.2<br>(904 / 54.3) | 1051 / 65.0<br>(1048 / 64.9) | 1053 / 65.0<br>(1049 / 64.9) | 1058 / 65.6<br>(1053 / 65.4) |
| | All (log-uniform) | 483 / 27.8<br>(484 / 27.7) | 624 / 38.2<br>(622 / 38.3) | 624 / 38.4<br>(626 / 38.4) | 631 / 38.9<br>(630 / 38.8) |

## The program

`Φ⁻¹(x) = -√2·erfc⁻¹(2x)` on the kernels of `erfinv` ([erfinv.md](erfinv.md)):

    0 < x < 1/4:         -√2·tail(2x)
    1/4 ≤ x ≤ 3/4:       √2·center(2x - 1)
    3/4 < x < 1:         √2·tail(2 - 2x)

The arguments are exact. The kernels are within 3.95 · 2<sup>-53</sup> relatively, `√2` and the product add one rounding each: more than the 4 ulp of `erfinv` at worst, so the promise is 8 ulp. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

Outside round-to-nearest, `_p3` runs `±√2` times the kernels of `erfc⁻¹` of every mode ([erfcinv.md](erfcinv.md)), within 8 ulp with no axiom ([`AnyMode/NoFma.lean`](../Mathri/Special/Ndtri/F64/AnyMode/NoFma.lean)).

## Tests

`tests/ext_ndtri.c`, as for `erfinv`.
