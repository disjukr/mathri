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
| `mathri_sincospif_p0` | [-π/2, π/2] | 31.9 / 9.7<br>(63.6 / 12.4) | 118 / 118<br>(151 / 151) | 118 / 117<br>(151 / 151) | 118 / 117<br>(151 / 151) |
| | All (log-uniform) | 62.2 / 19.7<br>(63.6 / 12.4) | 147 / 145<br>(151 / 151) | 147 / 145<br>(151 / 151) | 147 / 145<br>(151 / 151) |
| `mathri_sincospif_p0_x4` | [-π/2, π/2] | 44.5 / 5.1<br>(58.1 / 7.7) | 137 / 34.4<br>(157 / 41.5) | 136 / 34.4<br>(157 / 41.4) | 137 / 34.4<br>(157 / 41.6) |
| | All (log-uniform) | 122 / 22.0<br>(58.2 / 7.7) | 234 / 58.5<br>(157 / 41.5) | 230 / 58.5<br>(157 / 41.5) | 233 / 58.2<br>(157 / 41.6) |
| `mathri_sincospif_p0_x8` | [-π/2, π/2] | 71.5 / 7.2<br>(84.0 / 7.1) | 162 / 19.3<br>(189 / 23.6) | 162 / 19.3<br>(188 / 23.5) | 162 / 19.4<br>(188 / 23.8) |
| | All (log-uniform) | 225 / 26.3<br>(84.3 / 7.1) | 359 / 44.3<br>(188 / 23.5) | 358 / 44.2<br>(189 / 23.6) | 358 / 44.3<br>(187 / 23.5) |
| `mathri_sincospif_p0_x16` | [-π/2, π/2] | 93.1 / 5.3<br>(122 / 6.6) | 194 / 12.1<br>(235 / 14.7) | 193 / 12.1<br>(234 / 14.7) | 194 / 12.0<br>(235 / 14.7) |
| | All (log-uniform) | 577 / 36.1<br>(122 / 6.6) | 710 / 44.6<br>(235 / 14.7) | 710 / 44.4<br>(234 / 14.7) | 709 / 44.4<br>(234 / 14.7) |
| Apple `__sincospi_stret` | [-π/2, π/2] | 50.1 / 19.6 | 50.1 / 19.7 | 50.1 / 19.7 | 50.1 / 19.7 |
| | All (log-uniform) | 42.2 / 17.9 | 42.3 / 17.9 | 42.3 / 17.9 | 42.3 / 17.8 |
| pxfm `f_sincospi` | [-π/2, π/2] | 53.3 / 14.9 | 55.0 / 16.4 | 55.0 / 16.4 | 55.0 / 16.4 |
| | All (log-uniform) | 36.5 / 19.8 | 36.5 / 19.8 | 36.5 / 19.9 | 36.4 / 19.8 |
| `mathri_sincospi_p0` | [-π/2, π/2] | 39.8 / 9.2<br>(45.0 / 14.4) | 128 / 130<br>(133 / 136) | 128 / 130<br>(133 / 136) | 128 / 130<br>(133 / 136) |
| | All (log-uniform) | 29.5 / 24.9<br>(33.2 / 29.9) | 118 / 119<br>(122 / 120) | 118 / 119<br>(122 / 121) | 118 / 119<br>(120 / 120) |
| `mathri_sincospi_p0_x2` | [-π/2, π/2] | 51.0 / 9.8<br>(51.4 / 12.3) | 144 / 75.2<br>(142 / 72.8) | 144 / 75.3<br>(142 / 72.9) | 144 / 75.0<br>(142 / 72.7) |
| | All (log-uniform) | 63.6 / 27.1<br>(67.2 / 31.7) | 151 / 77.5<br>(158 / 80.7) | 152 / 77.5<br>(158 / 80.8) | 152 / 77.6<br>(158 / 80.6) |
| `mathri_sincospi_p0_x4` | [-π/2, π/2] | 83.0 / 10.1<br>(81.2 / 12.2) | 168 / 40.5<br>(170 / 41.5) | 168 / 40.5<br>(170 / 41.6) | 168 / 40.4<br>(170 / 41.6) |
| | All (log-uniform) | 134 / 30.7<br>(147 / 34.8) | 224 / 54.7<br>(240 / 58.8) | 224 / 54.7<br>(241 / 58.6) | 225 / 54.6<br>(241 / 58.5) |
| `mathri_sincospi_p0_x8` | [-π/2, π/2] | 101 / 9.2<br>(114 / 12.1) | 195 / 24.6<br>(227 / 27.8) | 196 / 24.6<br>(227 / 27.9) | 196 / 24.6<br>(227 / 27.9) |
| | All (log-uniform) | 273 / 33.3<br>(314 / 37.9) | 372 / 47.0<br>(412 / 51.5) | 372 / 46.9<br>(413 / 51.5) | 373 / 47.0<br>(414 / 51.5) |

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
