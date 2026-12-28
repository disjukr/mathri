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
| `mathri_ndtri_p3` | (0, 1) | 160 / 32.0<br>(160 / 32.1) | 162 / 36.3<br>(162 / 36.3) | 162 / 36.2<br>(162 / 36.3) | 162 / 36.3<br>(162 / 36.4) |
| | All (log-uniform) | 161 / 36.8<br>(161 / 36.9) | 146 / 31.9<br>(146 / 31.8) | 146 / 31.9<br>(146 / 31.9) | 146 / 31.9<br>(146 / 31.9) |
| `mathri_ndtri_p3_x2` | (0, 1) | 214 / 49.2<br>(214 / 49.3) | 194 / 41.9<br>(195 / 41.8) | 194 / 41.8<br>(194 / 41.8) | 194 / 41.8<br>(194 / 41.8) |
| | All (log-uniform) | 194 / 38.9<br>(194 / 38.9) | 196 / 35.6<br>(197 / 35.6) | 196 / 35.6<br>(197 / 35.6) | 196 / 35.6<br>(197 / 35.6) |
| `mathri_ndtri_p3_x4` | (0, 1) | 353 / 66.3<br>(353 / 66.2) | 271 / 46.4<br>(271 / 46.4) | 271 / 46.3<br>(271 / 46.4) | 271 / 46.5<br>(271 / 46.3) |
| | All (log-uniform) | 251 / 38.6<br>(251 / 38.8) | 264 / 41.3<br>(264 / 41.4) | 264 / 41.3<br>(264 / 41.3) | 264 / 41.3<br>(264 / 41.4) |
| `mathri_ndtri_p3_x8` | (0, 1) | 573 / 65.3<br>(573 / 65.3) | 376 / 41.1<br>(376 / 41.0) | 376 / 41.0<br>(376 / 41.0) | 375 / 41.1<br>(376 / 41.0) |
| | All (log-uniform) | 299 / 30.4<br>(299 / 30.5) | 298 / 29.7<br>(297 / 29.6) | 298 / 29.7<br>(298 / 29.7) | 297 / 29.6<br>(298 / 29.7) |
| GSL `gsl_cdf_ugaussian_Pinv` | (0, 1) | 77.7 / 16.9 | 77.5 / 17.6 | 77.5 / 17.6 | 77.6 / 17.0 |
| | All (log-uniform) | 129 / 41.6 | 129 / 41.5 | 128 / 41.5 | 129 / 41.4 |
| Cephes `ndtrif` | (0, 1) | 119 / 41.7 | 120 / 42.0 | 120 / 42.1 | 120 / 42.5 |
| | All (log-uniform) | 228 / 71.6 | 228 / 71.6 | 228 / 71.6 | 228 / 71.6 |
| `mathri_ndtrif_cr` | (0, 1) | 167 / 35.7<br>(167 / 35.9) | 278 / 276<br>(279 / 277) | 277 / 276<br>(278 / 276) | 282 / 282<br>(281 / 283) |
| | All (log-uniform) | 167 / 40.5<br>(167 / 40.5) | 279 / 280<br>(278 / 279) | 278 / 280<br>(278 / 280) | 279 / 280<br>(279 / 280) |
| `mathri_ndtrif_cr_x4` | (0, 1) | 353 / 68.2<br>(353 / 68.0) | 455 / 116<br>(454 / 116) | 454 / 116<br>(454 / 116) | 458 / 116<br>(457 / 116) |
| | All (log-uniform) | 245 / 40.5<br>(245 / 40.5) | 353 / 91.6<br>(354 / 91.8) | 354 / 92.0<br>(354 / 91.9) | 355 / 91.7<br>(355 / 91.5) |
| `mathri_ndtrif_cr_x8` | (0, 1) | 596 / 66.9<br>(596 / 66.8) | 718 / 88.8<br>(717 / 88.8) | 721 / 88.8<br>(721 / 89.0) | 729 / 90.3<br>(729 / 90.4) |
| | All (log-uniform) | 340 / 35.3<br>(339 / 35.2) | 469 / 57.7<br>(471 / 57.6) | 472 / 57.7<br>(471 / 57.8) | 482 / 59.1<br>(484 / 59.3) |
| `mathri_ndtrif_cr_x16` | (0, 1) | 1083 / 65.9<br>(1078 / 66.0) | 1239 / 76.7<br>(1238 / 76.7) | 1240 / 76.8<br>(1239 / 76.7) | 1245 / 77.2<br>(1245 / 77.3) |
| | All (log-uniform) | 577 / 34.0<br>(578 / 34.0) | 728 / 44.7<br>(727 / 44.7) | 729 / 44.7<br>(729 / 44.8) | 736 / 45.5<br>(735 / 45.4) |

## The program

`Φ⁻¹(x) = -√2·erfc⁻¹(2x)` on the kernels of `erfinv` ([erfinv.md](erfinv.md)):

    0 < x < 1/4:         -√2·tail(2x)
    1/4 ≤ x ≤ 3/4:       √2·center(2x - 1)
    3/4 < x < 1:         √2·tail(2 - 2x)

The arguments are exact. The kernels are within 3.95 · 2<sup>-53</sup> relatively, `√2` and the product add one rounding each: more than the 4 ulp of `erfinv` at worst, so the promise is 8 ulp. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

Outside round-to-nearest, `_p3` runs `±√2` times the kernels of `erfc⁻¹` of every mode ([erfcinv.md](erfcinv.md)), within 8 ulp with no axiom ([`AnyMode/NoFma.lean`](../Mathri/Special/Ndtri/F64/AnyMode/NoFma.lean)).

## Tests

`tests/ext_ndtri.c`, as for `erfinv`.
