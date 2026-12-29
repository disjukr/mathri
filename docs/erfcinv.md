# `mathri_erfcinv_*` and `mathri_erfcinvf_*`: the inverse of `erfc`

`erfcinv(x) = erfc⁻¹(x)` for `0 < x < 2` (`Mathri/Special/Erfcinv/Spec.lean`): `±0` give `+∞` and `2` gives `-∞` (division by zero), `1` gives `+0`, `x < 0`, `x > 2`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: the result at the least binary32 is about 10.0, at the least binary64 about 27.2.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_erfcinvf_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Erfcinv.F32.CR.Gen.cr`, `certifiedIn` | `Mathri.TMD.erfcinvf_cell` |
| `mathri_erfcinvf_in` | strict enclosure | `Mathri.Special.Erfcinv.F32.CR.Gen.certifiedIn` | `Mathri.TMD.erfcinvf_cell` |
| `mathri_erfcinvf_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | as `_cr`, whose program they run | as `_cr` |
| the work version `mathri_erfcinvf_p0` | within one ulp | `Mathri.Special.Erfcinv.F32.P0.Gen.p0` | none |
| `mathri_erfcinv_pN`, `N ≥ 2` | within 2<sup>N</sup> ulp | `Mathri.Special.Erfcinv.F64.P2.Gen.p2` | none |

The binary64 family has no `_cr` and no `_in`: no search has decided its hard cases. Not timed yet.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_erfcinv` | (0, 2) | 184 / 81.2 | 184 / 81.0 | 185 / 81.0 | 184 / 81.0 |
| | All (log-uniform) | 639 / 524 | 640 / 525 | 639 / 524 | 639 / 524 |
| `mathri_erfcinv_p2` | (0, 2) | 150 / 27.5<br>(150 / 27.5) | 150 / 27.8<br>(149 / 27.6) | 150 / 27.7<br>(149 / 27.6) | 150 / 27.8<br>(149 / 27.7) |
| | All (log-uniform) | 140 / 23.3<br>(140 / 22.9) | 140 / 23.5<br>(140 / 23.5) | 140 / 23.5<br>(140 / 23.5) | 140 / 23.5<br>(140 / 23.5) |
| `mathri_erfcinv_p2_x2` | (0, 2) | 196 / 41.9<br>(196 / 41.8) | 197 / 40.9<br>(198 / 40.6) | 198 / 41.0<br>(198 / 40.8) | 198 / 40.9<br>(199 / 40.8) |
| | All (log-uniform) | 171 / 27.2<br>(171 / 27.3) | 176 / 27.6<br>(176 / 27.6) | 176 / 27.6<br>(176 / 27.6) | 176 / 27.6<br>(176 / 27.6) |
| `mathri_erfcinv_p2_x4` | (0, 2) | 304 / 55.5<br>(305 / 55.5) | 320 / 56.9<br>(320 / 56.9) | 320 / 56.9<br>(320 / 57.0) | 320 / 57.0<br>(320 / 57.0) |
| | All (log-uniform) | 223 / 32.5<br>(223 / 32.5) | 238 / 34.2<br>(237 / 34.3) | 238 / 34.3<br>(238 / 34.2) | 238 / 34.3<br>(238 / 34.2) |
| `mathri_erfcinv_p2_x8` | (0, 2) | 444 / 49.8<br>(446 / 49.8) | 463 / 50.5<br>(462 / 50.5) | 462 / 50.4<br>(461 / 50.2) | 463 / 50.5<br>(462 / 50.5) |
| | All (log-uniform) | 232 / 21.7<br>(232 / 21.7) | 248 / 22.3<br>(248 / 22.3) | 248 / 22.4<br>(246 / 22.2) | 247 / 22.3<br>(247 / 22.3) |
| pxfm `f_erfcinvf` | (0, 2) | 73.0 / 25.1 | 72.9 / 25.1 | 73.0 / 25.1 | 73.0 / 25.1 |
| | All (log-uniform) | 523 / 417 | 523 / 418 | 523 / 417 | 523 / 418 |
| `mathri_erfcinvf_cr` | (0, 2) | 162 / 32.8<br>(161 / 32.7) | 271 / 272<br>(273 / 272) | 274 / 272<br>(271 / 271) | 278 / 278<br>(276 / 278) |
| | All (log-uniform) | 161 / 34.3<br>(161 / 34.4) | 273 / 274<br>(273 / 274) | 274 / 275<br>(274 / 274) | 274 / 275<br>(274 / 275) |
| `mathri_erfcinvf_cr_x4` | (0, 2) | 328 / 63.5<br>(328 / 63.4) | 431 / 110<br>(432 / 110) | 432 / 110<br>(431 / 110) | 433 / 110<br>(434 / 110) |
| | All (log-uniform) | 217 / 37.1<br>(217 / 37.1) | 323 / 83.7<br>(323 / 83.8) | 323 / 83.8<br>(323 / 83.7) | 324 / 83.8<br>(323 / 83.7) |
| `mathri_erfcinvf_cr_x8` | (0, 2) | 515 / 57.1<br>(514 / 57.0) | 655 / 80.9<br>(648 / 79.9) | 657 / 81.0<br>(649 / 80.1) | 666 / 82.4<br>(659 / 81.3) |
| | All (log-uniform) | 287 / 28.8<br>(287 / 28.8) | 427 / 52.4<br>(422 / 51.5) | 428 / 52.4<br>(424 / 51.6) | 439 / 53.6<br>(434 / 52.9) |
| `mathri_erfcinvf_cr_x16` | (0, 2) | 889 / 53.4<br>(889 / 53.2) | 1031 / 63.9<br>(1034 / 63.9) | 1034 / 63.9<br>(1032 / 64.2) | 1041 / 64.6<br>(1043 / 64.7) |
| | All (log-uniform) | 475 / 27.1<br>(473 / 27.0) | 614 / 37.8<br>(615 / 37.8) | 615 / 37.8<br>(617 / 37.9) | 622 / 38.4<br>(624 / 38.4) |

## The program

The kernels are those of `erfinv` ([erfinv.md](erfinv.md)), `center(t) = erf⁻¹ t` for `|t| ≤ 1/2` and `tail(u) = erfc⁻¹ u` for `0 < u ≤ 1/2`:

    0 < x < 1/2:         tail(x)
    1/2 ≤ x ≤ 3/2:       center(1 - x)
    3/2 < x < 2:         -tail(2 - x)

Both differences are exact, so that the error is the kernels': within 4 ulp. The result near `x = 1`, where it vanishes, is as accurate as elsewhere. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

`_p2` is proved in every rounding mode: outside round-to-nearest a copy of it runs in the caller's mode, with no mode set ([`Mathri/Special/Erfinv/F64/AnyMode/Prog.lean`](../Mathri/Special/Erfinv/F64/AnyMode/Prog.lean)).

## Tests

`tests/ext_erfcinv.c`, as for `erfinv`.
