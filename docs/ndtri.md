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
| `mathri_ndtri_p3` | (0, 1) | 162 / 30.1<br>(162 / 30.2) | 161 / 34.1<br>(161 / 34.5) | 161 / 34.1<br>(161 / 34.4) | 161 / 34.1<br>(161 / 34.4) |
| | All (log-uniform) | 161 / 35.4<br>(161 / 34.7) | 146 / 30.0<br>(146 / 28.8) | 146 / 30.0<br>(146 / 28.8) | 146 / 30.0<br>(146 / 28.8) |
| `mathri_ndtri_p3_x2` | (0, 1) | 203 / 44.3<br>(203 / 44.4) | 187 / 37.7<br>(187 / 37.7) | 187 / 37.8<br>(187 / 37.7) | 187 / 37.8<br>(187 / 37.8) |
| | All (log-uniform) | 179 / 32.2<br>(179 / 32.2) | 184 / 31.0<br>(183 / 31.0) | 184 / 31.0<br>(183 / 31.0) | 183 / 31.0<br>(183 / 31.0) |
| `mathri_ndtri_p3_x4` | (0, 1) | 330 / 61.2<br>(330 / 61.5) | 247 / 42.5<br>(247 / 42.5) | 247 / 42.5<br>(246 / 42.5) | 248 / 42.5<br>(246 / 42.5) |
| | All (log-uniform) | 230 / 36.6<br>(224 / 36.7) | 227 / 35.4<br>(225 / 35.4) | 227 / 35.4<br>(225 / 35.4) | 226 / 35.4<br>(225 / 35.4) |
| `mathri_ndtri_p3_x8` | (0, 1) | 490 / 54.5<br>(484 / 53.9) | 315 / 33.2<br>(315 / 33.2) | 315 / 33.1<br>(315 / 33.2) | 315 / 33.2<br>(315 / 33.1) |
| | All (log-uniform) | 255 / 25.2<br>(253 / 25.2) | 259 / 25.3<br>(259 / 25.3) | 260 / 25.4<br>(259 / 25.3) | 259 / 25.3<br>(259 / 25.3) |
| GSL `gsl_cdf_ugaussian_Pinv` | (0, 1) | 77.7 / 16.9 | 77.5 / 17.6 | 77.5 / 17.6 | 77.6 / 17.0 |
| | All (log-uniform) | 129 / 41.6 | 129 / 41.5 | 128 / 41.5 | 129 / 41.4 |
| Cephes `ndtrif` | (0, 1) | 119 / 41.7 | 120 / 42.0 | 120 / 42.1 | 120 / 42.5 |
| | All (log-uniform) | 228 / 71.6 | 228 / 71.6 | 228 / 71.6 | 228 / 71.6 |
| `mathri_ndtrif_cr` | (0, 1) | 169 / 33.9<br>(169 / 33.9) | 279 / 279<br>(279 / 279) | 280 / 279<br>(280 / 279) | 285 / 285<br>(285 / 285) |
| | All (log-uniform) | 168 / 36.9<br>(168 / 37.0) | 282 / 283<br>(282 / 284) | 283 / 284<br>(282 / 283) | 283 / 283<br>(283 / 284) |
| `mathri_ndtrif_cr_x4` | (0, 1) | 330 / 63.0<br>(328 / 63.1) | 433 / 110<br>(435 / 111) | 433 / 111<br>(434 / 111) | 435 / 110<br>(435 / 110) |
| | All (log-uniform) | 222 / 36.8<br>(220 / 36.8) | 324 / 83.9<br>(326 / 84.6) | 324 / 83.8<br>(325 / 84.2) | 326 / 83.9<br>(327 / 84.1) |
| `mathri_ndtrif_cr_x8` | (0, 1) | 510 / 55.9<br>(506 / 55.7) | 639 / 79.5<br>(635 / 79.7) | 638 / 80.0<br>(636 / 80.0) | 649 / 80.9<br>(647 / 80.8) |
| | All (log-uniform) | 295 / 28.8<br>(293 / 28.8) | 431 / 53.4<br>(425 / 53.0) | 430 / 53.7<br>(427 / 53.3) | 443 / 54.8<br>(438 / 54.3) |
| `mathri_ndtrif_cr_x16` | (0, 1) | 902 / 53.5<br>(902 / 53.7) | 1039 / 64.3<br>(1045 / 64.5) | 1040 / 64.4<br>(1045 / 64.6) | 1049 / 64.8<br>(1051 / 65.0) |
| | All (log-uniform) | 485 / 27.0<br>(487 / 27.2) | 627 / 38.6<br>(626 / 38.5) | 629 / 38.6<br>(627 / 38.6) | 637 / 39.1<br>(635 / 39.0) |

## The program

`Φ⁻¹(x) = -√2·erfc⁻¹(2x)` on the kernels of `erfinv` ([erfinv.md](erfinv.md)):

    0 < x < 1/4:         -√2·tail(2x)
    1/4 ≤ x ≤ 3/4:       √2·center(2x - 1)
    3/4 < x < 1:         √2·tail(2 - 2x)

The arguments are exact. The kernels are within 3.95 · 2<sup>-53</sup> relatively, `√2` and the product add one rounding each: more than the 4 ulp of `erfinv` at worst, so the promise is 8 ulp. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

Outside round-to-nearest, `_p3` runs `±√2` times the kernels of `erfc⁻¹` of every mode ([erfcinv.md](erfcinv.md)), within 8 ulp with no axiom ([`AnyMode/NoFma.lean`](../Mathri/Special/Ndtri/F64/AnyMode/NoFma.lean)).

## Tests

`tests/ext_ndtri.c`, as for `erfinv`.
