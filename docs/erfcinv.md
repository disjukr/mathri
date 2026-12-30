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
| `mathri_erfcinv_p2` | (0, 2) | 149 / 27.1<br>(150 / 27.1) | 150 / 27.5<br>(149 / 27.4) | 149 / 27.5<br>(150 / 27.4) | 150 / 27.4<br>(149 / 27.4) |
| | All (log-uniform) | 140 / 24.8<br>(140 / 23.6) | 140 / 24.9<br>(140 / 23.7) | 140 / 24.9<br>(140 / 23.7) | 140 / 24.9<br>(140 / 23.7) |
| `mathri_erfcinv_p2_x2` | (0, 2) | 196 / 40.9<br>(196 / 40.9) | 198 / 40.9<br>(199 / 40.9) | 198 / 41.0<br>(198 / 40.9) | 198 / 40.8<br>(198 / 40.9) |
| | All (log-uniform) | 171 / 27.1<br>(171 / 27.1) | 174 / 27.6<br>(176 / 27.6) | 176 / 27.6<br>(176 / 27.6) | 176 / 27.6<br>(176 / 27.6) |
| `mathri_erfcinv_p2_x4` | (0, 2) | 301 / 54.2<br>(300 / 54.2) | 315 / 56.5<br>(314 / 56.4) | 315 / 56.6<br>(314 / 56.4) | 315 / 56.5<br>(314 / 56.5) |
| | All (log-uniform) | 217 / 32.0<br>(217 / 31.9) | 232 / 34.2<br>(231 / 34.3) | 232 / 34.4<br>(231 / 34.4) | 232 / 34.3<br>(231 / 34.3) |
| `mathri_erfcinv_p2_x8` | (0, 2) | 426 / 46.5<br>(426 / 46.4) | 444 / 47.6<br>(442 / 47.2) | 444 / 47.6<br>(442 / 47.3) | 444 / 47.6<br>(442 / 47.3) |
| | All (log-uniform) | 232 / 21.4<br>(233 / 21.5) | 247 / 22.4<br>(246 / 22.2) | 247 / 22.4<br>(246 / 22.2) | 247 / 22.4<br>(246 / 22.2) |
| pxfm `f_erfcinvf` | (0, 2) | 73.0 / 25.1 | 72.9 / 25.1 | 73.0 / 25.1 | 73.0 / 25.1 |
| | All (log-uniform) | 523 / 417 | 523 / 418 | 523 / 417 | 523 / 418 |
| `mathri_erfcinvf_cr` | (0, 2) | 161 / 32.3<br>(162 / 32.2) | 274 / 273<br>(274 / 273) | 274 / 273<br>(274 / 273) | 279 / 279<br>(279 / 278) |
| | All (log-uniform) | 162 / 34.5<br>(161 / 34.4) | 273 / 275<br>(273 / 274) | 274 / 275<br>(274 / 275) | 275 / 276<br>(275 / 276) |
| `mathri_erfcinvf_cr_x4` | (0, 2) | 324 / 61.9<br>(322 / 62.1) | 428 / 109<br>(429 / 110) | 428 / 109<br>(428 / 110) | 429 / 109<br>(430 / 110) |
| | All (log-uniform) | 215 / 36.6<br>(215 / 36.8) | 320 / 83.2<br>(321 / 83.2) | 320 / 83.2<br>(322 / 83.5) | 320 / 83.1<br>(323 / 83.2) |
| `mathri_erfcinvf_cr_x8` | (0, 2) | 500 / 54.9<br>(497 / 54.8) | 638 / 79.7<br>(637 / 79.2) | 639 / 79.9<br>(637 / 79.5) | 651 / 81.1<br>(648 / 80.5) |
| | All (log-uniform) | 290 / 28.4<br>(286 / 28.4) | 429 / 53.4<br>(422 / 52.4) | 427 / 53.3<br>(423 / 52.4) | 442 / 54.5<br>(435 / 53.7) |
| `mathri_erfcinvf_cr_x16` | (0, 2) | 883 / 52.5<br>(885 / 52.6) | 1025 / 63.3<br>(1027 / 63.4) | 1025 / 63.4<br>(1028 / 63.6) | 1032 / 63.8<br>(1034 / 63.9) |
| | All (log-uniform) | 478 / 26.7<br>(477 / 26.7) | 613 / 37.7<br>(615 / 37.8) | 615 / 37.9<br>(617 / 38.0) | 621 / 38.2<br>(622 / 38.4) |

## The program

The kernels are those of `erfinv` ([erfinv.md](erfinv.md)), `center(t) = erf⁻¹ t` for `|t| ≤ 1/2` and `tail(u) = erfc⁻¹ u` for `0 < u ≤ 1/2`:

    0 < x < 1/2:         tail(x)
    1/2 ≤ x ≤ 3/2:       center(1 - x)
    3/2 < x < 2:         -tail(2 - x)

Both differences are exact, so that the error is the kernels': within 4 ulp. The result near `x = 1`, where it vanishes, is as accurate as elsewhere. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

`_p2` is proved in every rounding mode: outside round-to-nearest a copy of it runs in the caller's mode, with no mode set ([`Mathri/Special/Erfinv/F64/AnyMode/Prog.lean`](../Mathri/Special/Erfinv/F64/AnyMode/Prog.lean)).

## Tests

`tests/ext_erfcinv.c`, as for `erfinv`.
