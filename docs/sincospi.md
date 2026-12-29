# `mathri_sincospif_*` and `mathri_sincospi_*`: `sin(πx)` and `cos(πx)` at once

The result is a struct with the members `sin` and `cos`, as for [`sincos`](sincos.md). Each keeps the promise of the function
alone ([`sinpi`, `cospi`](pi.md), [`sinpif`, `cospif`](pif.md)): at an integer `sin` is a zero with the sign of `x`, at
`n + 1/2` `cos` is `+0`; `±∞` and NaN give NaN in both.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `__sincospif_stret` | [-π/2, π/2] | 43.8 / 19.6 | 43.8 / 19.6 | 43.8 / 19.6 | 43.8 / 19.6 |
| | All (log-uniform) | 40.0 / 17.5 | 40.1 / 17.4 | 40.1 / 17.4 | 40.1 / 17.4 |
| pxfm `f_sincospif` | [-π/2, π/2] | 41.5 / 7.2 | 41.5 / 7.2 | 41.6 / 7.2 | 41.5 / 7.2 |
| | All (log-uniform) | 33.8 / 21.0 | 33.8 / 20.8 | 33.8 / 20.8 | 33.8 / 20.8 |
| `mathri_sincospif_p0` | [-π/2, π/2] | 30.7 / 9.1<br>(63.3 / 12.5) | 117 / 117<br>(152 / 151) | 117 / 117<br>(152 / 151) | 117 / 117<br>(151 / 151) |
| | All (log-uniform) | 59.8 / 20.9<br>(63.2 / 12.5) | 145 / 144<br>(152 / 151) | 145 / 145<br>(152 / 151) | 146 / 144<br>(152 / 151) |
| `mathri_sincospif_p0_x4` | [-π/2, π/2] | 58.2 / 7.0<br>(59.2 / 8.0) | 150 / 37.6<br>(163 / 41.3) | 150 / 37.7<br>(163 / 41.4) | 150 / 37.5<br>(163 / 41.4) |
| | All (log-uniform) | 131 / 23.3<br>(59.1 / 8.0) | 234 / 59.3<br>(163 / 41.4) | 234 / 59.4<br>(163 / 41.4) | 234 / 59.3<br>(163 / 41.3) |
| `mathri_sincospif_p0_x8` | [-π/2, π/2] | 89.7 / 8.1<br>(84.2 / 7.8) | 183 / 22.7<br>(192 / 24.0) | 183 / 22.9<br>(192 / 24.5) | 183 / 22.8<br>(192 / 24.3) |
| | All (log-uniform) | 224 / 26.1<br>(84.3 / 7.9) | 362 / 45.6<br>(192 / 24.2) | 362 / 45.6<br>(192 / 24.4) | 361 / 45.6<br>(192 / 24.5) |
| `mathri_sincospif_p0_x16` | [-π/2, π/2] | 125 / 7.0<br>(124 / 7.3) | 242 / 15.0<br>(238 / 14.7) | 241 / 15.1<br>(239 / 14.6) | 241 / 15.1<br>(238 / 14.7) |
| | All (log-uniform) | 526 / 32.7<br>(124 / 7.3) | 660 / 41.7<br>(238 / 14.7) | 661 / 41.7<br>(238 / 14.7) | 660 / 41.8<br>(239 / 14.7) |
| Apple `__sincospi_stret` | [-π/2, π/2] | 50.1 / 19.6 | 50.1 / 19.7 | 50.1 / 19.7 | 50.1 / 19.7 |
| | All (log-uniform) | 42.2 / 17.9 | 42.3 / 17.9 | 42.3 / 17.9 | 42.3 / 17.8 |
| pxfm `f_sincospi` | [-π/2, π/2] | 53.3 / 14.9 | 55.0 / 16.4 | 55.0 / 16.4 | 55.0 / 16.4 |
| | All (log-uniform) | 36.5 / 19.8 | 36.5 / 19.8 | 36.5 / 19.9 | 36.4 / 19.8 |
| `mathri_sincospi_p0` | [-π/2, π/2] | 40.5 / 10.0<br>(46.1 / 14.4) | 127 / 128<br>(135 / 136) | 127 / 128<br>(134 / 134) | 127 / 128<br>(134 / 136) |
| | All (log-uniform) | 29.1 / 25.1<br>(32.6 / 29.6) | 119 / 119<br>(124 / 121) | 119 / 119<br>(124 / 121) | 119 / 119<br>(124 / 121) |
| `mathri_sincospi_p0_x2` | [-π/2, π/2] | 54.1 / 11.9<br>(55.1 / 14.7) | 148 / 75.2<br>(151 / 76.8) | 147 / 75.3<br>(150 / 76.8) | 147 / 75.1<br>(151 / 76.8) |
| | All (log-uniform) | 63.4 / 27.5<br>(66.9 / 32.3) | 154 / 77.9<br>(166 / 84.1) | 153 / 78.5<br>(165 / 83.8) | 153 / 78.1<br>(167 / 83.9) |
| `mathri_sincospi_p0_x4` | [-π/2, π/2] | 88.4 / 11.7<br>(89.7 / 14.1) | 176 / 44.2<br>(184 / 46.7) | 175 / 44.0<br>(184 / 46.7) | 177 / 44.1<br>(185 / 46.5) |
| | All (log-uniform) | 137 / 30.2<br>(150 / 34.1) | 224 / 55.2<br>(241 / 59.1) | 225 / 55.1<br>(242 / 59.2) | 225 / 55.1<br>(241 / 59.1) |
| `mathri_sincospi_p0_x8` | [-π/2, π/2] | 113 / 11.2<br>(126 / 13.8) | 212 / 26.3<br>(234 / 29.1) | 213 / 26.3<br>(234 / 29.1) | 212 / 26.3<br>(235 / 29.1) |
| | All (log-uniform) | 290 / 35.1<br>(309 / 37.6) | 380 / 47.8<br>(404 / 50.9) | 381 / 47.9<br>(404 / 51.0) | 380 / 48.0<br>(404 / 51.2) |

## The binary64 program

`mathri_sincospi_p0` (`Mathri/Special/Sincospi/F64/P0/Gen.lean`) makes the exact reduction `x = K/128 + t` of
`mathri_sinpi_p0` once and runs its kernel on the rows `K` and `K + 64`. Its results are, bit for bit, those of
`mathri_sinpi_p0` and `mathri_cospi_p0` (`Mathri.Special.Sincospi.scpFn_run`), so that it has their theorems: within an ulp on
every finite input, with no axiom.

## The binary32 program

`mathri_sincospif_p0` (`Mathri/Special/Sincospi/F32/Fn.lean`), within an ulp in both with no axiom, reduces `x = K/64 + r`
exactly for `|x| < 2^16` and sums the cubic of `mathri_sinpif_p0` on the rows `K` and `K + 32` modulo 128. Where `r = 0`, and for
larger `|x|`, it runs `sinpif` and `cospif` on the whole range; without FMA always.

There is no `_cr` and no `_in`: call the functions one by one.

## Tests

`tests/ext_sincospi.c` compares both results with MPFR in the four rounding modes, scalar and SPMD, and the exact results at
integers and half-integers bit for bit (`tools/check_ext.py`).
