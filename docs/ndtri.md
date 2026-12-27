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
| `mathri_ndtri_p3` | (0, 1) | 160 / 31.9<br>(160 / 32.1) | 238 / 237<br>(239 / 237) | 239 / 237<br>(239 / 237) | 239 / 237<br>(239 / 237) |
| | All (log-uniform) | 161 / 36.8<br>(161 / 36.8) | 242 / 243<br>(242 / 243) | 242 / 243<br>(242 / 243) | 242 / 243<br>(242 / 243) |
| `mathri_ndtri_p3_x2` | (0, 1) | 214 / 49.7<br>(213 / 49.6) | 299 / 150<br>(298 / 150) | 299 / 150<br>(298 / 150) | 299 / 150<br>(298 / 150) |
| | All (log-uniform) | 194 / 37.7<br>(194 / 37.7) | 276 / 139<br>(276 / 140) | 275 / 140<br>(275 / 139) | 275 / 139<br>(275 / 139) |
| `mathri_ndtri_p3_x4` | (0, 1) | 352 / 66.0<br>(353 / 66.1) | 444 / 110<br>(445 / 110) | 445 / 110<br>(444 / 110) | 445 / 110<br>(445 / 110) |
| | All (log-uniform) | 251 / 38.6<br>(251 / 38.7) | 341 / 82.9<br>(341 / 82.9) | 341 / 82.8<br>(341 / 82.9) | 342 / 83.1<br>(341 / 83.0) |
| `mathri_ndtri_p3_x8` | (0, 1) | 572 / 65.4<br>(574 / 65.3) | 676 / 83.2<br>(675 / 83.6) | 676 / 83.3<br>(675 / 83.3) | 674 / 83.3<br>(674 / 83.5) |
| | All (log-uniform) | 299 / 30.5<br>(299 / 30.6) | 405 / 49.6<br>(406 / 49.8) | 406 / 49.7<br>(405 / 49.8) | 405 / 49.7<br>(406 / 49.8) |
| GSL `gsl_cdf_ugaussian_Pinv` | (0, 1) | 77.7 / 16.9 | 77.5 / 17.6 | 77.5 / 17.6 | 77.6 / 17.0 |
| | All (log-uniform) | 129 / 41.6 | 129 / 41.5 | 128 / 41.5 | 129 / 41.4 |
| Cephes `ndtrif` | (0, 1) | 119 / 41.7 | 120 / 42.0 | 120 / 42.1 | 120 / 42.5 |
| | All (log-uniform) | 228 / 71.6 | 228 / 71.6 | 228 / 71.6 | 228 / 71.6 |
| `mathri_ndtrif_cr` | (0, 1) | 167 / 35.7<br>(167 / 35.8) | 277 / 277<br>(277 / 276) | 276 / 276<br>(278 / 276) | 282 / 282<br>(282 / 282) |
| | All (log-uniform) | 167 / 40.6<br>(167 / 40.5) | 277 / 278<br>(277 / 279) | 278 / 280<br>(278 / 280) | 278 / 279<br>(278 / 279) |
| `mathri_ndtrif_cr_x4` | (0, 1) | 354 / 68.5<br>(352 / 68.1) | 454 / 116<br>(454 / 116) | 454 / 116<br>(454 / 116) | 456 / 116<br>(457 / 116) |
| | All (log-uniform) | 246 / 40.9<br>(245 / 40.6) | 353 / 91.3<br>(353 / 91.6) | 354 / 91.7<br>(354 / 92.0) | 354 / 91.6<br>(357 / 91.7) |
| `mathri_ndtrif_cr_x8` | (0, 1) | 597 / 66.9<br>(595 / 66.8) | 720 / 89.0<br>(718 / 89.0) | 721 / 89.1<br>(720 / 89.0) | 731 / 90.2<br>(730 / 90.1) |
| | All (log-uniform) | 340 / 35.2<br>(341 / 35.1) | 472 / 57.7<br>(471 / 57.4) | 473 / 57.8<br>(469 / 58.0) | 482 / 59.3<br>(482 / 59.0) |
| `mathri_ndtrif_cr_x16` | (0, 1) | 1081 / 65.6<br>(1081 / 65.8) | 1234 / 76.3<br>(1234 / 76.2) | 1235 / 76.4<br>(1237 / 76.4) | 1236 / 76.8<br>(1243 / 76.9) |
| | All (log-uniform) | 576 / 34.0<br>(577 / 33.8) | 723 / 44.4<br>(724 / 44.4) | 723 / 44.5<br>(725 / 44.5) | 731 / 45.2<br>(732 / 45.1) |

## The program

`Φ⁻¹(x) = -√2·erfc⁻¹(2x)` on the kernels of `erfinv` ([erfinv.md](erfinv.md)):

    0 < x < 1/4:         -√2·tail(2x)
    1/4 ≤ x ≤ 3/4:       √2·center(2x - 1)
    3/4 < x < 1:         √2·tail(2 - 2x)

The arguments are exact. The kernels are within 3.95 · 2<sup>-53</sup> relatively, `√2` and the product add one rounding each: more than the 4 ulp of `erfinv` at worst, so the promise is 8 ulp. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

## Tests

`tests/ext_ndtri.c`, as for `erfinv`.
