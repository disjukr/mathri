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
| `mathri_erfcinv_p2` | (0, 2) | 148 / 29.2<br>(148 / 29.2) | 148 / 29.6<br>(149 / 29.6) | 148 / 29.5<br>(148 / 29.6) | 148 / 29.6<br>(149 / 29.7) |
| | All (log-uniform) | 139 / 26.6<br>(139 / 26.7) | 139 / 26.7<br>(139 / 26.7) | 139 / 26.8<br>(139 / 26.7) | 139 / 26.7<br>(139 / 26.7) |
| `mathri_erfcinv_p2_x2` | (0, 2) | 204 / 46.1<br>(204 / 46.1) | 206 / 45.3<br>(206 / 45.2) | 205 / 45.2<br>(205 / 45.2) | 205 / 45.2<br>(205 / 45.1) |
| | All (log-uniform) | 187 / 32.6<br>(187 / 32.6) | 190 / 32.2<br>(190 / 32.1) | 190 / 32.2<br>(190 / 32.1) | 190 / 32.2<br>(190 / 32.1) |
| `mathri_erfcinv_p2_x4` | (0, 2) | 325 / 58.7<br>(325 / 58.4) | 340 / 60.2<br>(340 / 60.2) | 340 / 60.1<br>(340 / 60.1) | 340 / 60.2<br>(340 / 60.1) |
| | All (log-uniform) | 241 / 34.5<br>(241 / 34.5) | 257 / 36.4<br>(257 / 36.5) | 257 / 36.5<br>(257 / 36.5) | 257 / 36.5<br>(257 / 36.5) |
| `mathri_erfcinv_p2_x8` | (0, 2) | 516 / 58.2<br>(516 / 58.2) | 532 / 58.5<br>(532 / 58.4) | 532 / 58.3<br>(533 / 58.4) | 533 / 58.4<br>(532 / 58.3) |
| | All (log-uniform) | 273 / 26.2<br>(273 / 26.2) | 288 / 26.6<br>(289 / 26.7) | 288 / 26.6<br>(288 / 26.7) | 286 / 26.7<br>(288 / 26.7) |
| pxfm `f_erfcinvf` | (0, 2) | 73.0 / 25.1 | 72.9 / 25.1 | 73.0 / 25.1 | 73.0 / 25.1 |
| | All (log-uniform) | 523 / 417 | 523 / 418 | 523 / 417 | 523 / 418 |
| `mathri_erfcinvf_cr` | (0, 2) | 160 / 34.2<br>(160 / 34.2) | 272 / 271<br>(272 / 270) | 272 / 270<br>(272 / 270) | 277 / 277<br>(278 / 277) |
| | All (log-uniform) | 160 / 36.7<br>(160 / 36.6) | 271 / 272<br>(272 / 273) | 272 / 272<br>(273 / 273) | 272 / 273<br>(273 / 273) |
| `mathri_erfcinvf_cr_x4` | (0, 2) | 346 / 66.5<br>(346 / 66.5) | 448 / 114<br>(448 / 114) | 447 / 114<br>(447 / 114) | 450 / 114<br>(450 / 114) |
| | All (log-uniform) | 237 / 39.8<br>(237 / 39.8) | 343 / 87.9<br>(342 / 88.1) | 342 / 87.8<br>(343 / 87.5) | 346 / 87.6<br>(344 / 87.5) |
| `mathri_erfcinvf_cr_x8` | (0, 2) | 584 / 65.5<br>(586 / 65.5) | 710 / 87.7<br>(711 / 87.5) | 712 / 87.6<br>(711 / 87.8) | 721 / 89.2<br>(721 / 89.2) |
| | All (log-uniform) | 330 / 33.5<br>(330 / 33.6) | 456 / 55.8<br>(456 / 56.0) | 458 / 56.1<br>(457 / 56.0) | 468 / 57.3<br>(468 / 57.3) |
| `mathri_erfcinvf_cr_x16` | (0, 2) | 1068 / 65.0<br>(1067 / 64.9) | 1218 / 75.5<br>(1216 / 75.4) | 1221 / 75.5<br>(1218 / 75.3) | 1223 / 76.1<br>(1224 / 75.9) |
| | All (log-uniform) | 571 / 33.5<br>(568 / 33.4) | 716 / 44.0<br>(712 / 43.8) | 717 / 44.0<br>(713 / 43.9) | 722 / 44.6<br>(722 / 44.5) |

## The program

The kernels are those of `erfinv` ([erfinv.md](erfinv.md)), `center(t) = erf⁻¹ t` for `|t| ≤ 1/2` and `tail(u) = erfc⁻¹ u` for `0 < u ≤ 1/2`:

    0 < x < 1/2:         tail(x)
    1/2 ≤ x ≤ 3/2:       center(1 - x)
    3/2 < x < 2:         -tail(2 - x)

Both differences are exact, so that the error is the kernels': within 4 ulp. The result near `x = 1`, where it vanishes, is as accurate as elsewhere. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

`_p2` is proved in every rounding mode: outside round-to-nearest a copy of it runs in the caller's mode, with no mode set ([`Mathri/Special/Erfinv/F64/AnyMode/Prog.lean`](../Mathri/Special/Erfinv/F64/AnyMode/Prog.lean)).

## Tests

`tests/ext_erfcinv.c`, as for `erfinv`.
