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
| `mathri_sincospif_p0` | [-π/2, π/2] | 31.8 / 9.0<br>(63.5 / 12.5) | 117 / 116<br>(152 / 151) | 117 / 118<br>(152 / 151) | 117 / 118<br>(152 / 151) |
| | All (log-uniform) | 62.2 / 20.4<br>(63.6 / 12.4) | 146 / 145<br>(152 / 151) | 146 / 145<br>(152 / 151) | 146 / 145<br>(152 / 151) |
| `mathri_sincospif_p0_x4` | [-π/2, π/2] | 45.1 / 5.4<br>(59.1 / 8.0) | 141 / 35.3<br>(163 / 41.5) | 141 / 35.3<br>(163 / 41.4) | 141 / 35.3<br>(163 / 41.5) |
| | All (log-uniform) | 124 / 21.0<br>(59.1 / 8.0) | 231 / 57.3<br>(163 / 41.4) | 227 / 57.3<br>(163 / 41.3) | 231 / 57.2<br>(163 / 41.4) |
| `mathri_sincospif_p0_x8` | [-π/2, π/2] | 70.5 / 6.8<br>(84.9 / 7.8) | 162 / 19.6<br>(190 / 23.8) | 163 / 19.7<br>(191 / 23.8) | 162 / 19.7<br>(192 / 23.9) |
| | All (log-uniform) | 213 / 23.2<br>(84.3 / 8.0) | 339 / 42.4<br>(191 / 24.2) | 340 / 42.2<br>(193 / 24.2) | 340 / 42.4<br>(193 / 24.1) |
| `mathri_sincospif_p0_x16` | [-π/2, π/2] | 93.9 / 5.5<br>(125 / 7.4) | 209 / 13.0<br>(239 / 14.7) | 209 / 13.0<br>(238 / 14.7) | 208 / 13.0<br>(239 / 14.7) |
| | All (log-uniform) | 495 / 30.9<br>(126 / 7.6) | 631 / 39.8<br>(239 / 14.6) | 632 / 39.8<br>(238 / 14.6) | 630 / 39.7<br>(239 / 14.7) |
| Apple `__sincospi_stret` | [-π/2, π/2] | 50.1 / 19.6 | 50.1 / 19.7 | 50.1 / 19.7 | 50.1 / 19.7 |
| | All (log-uniform) | 42.2 / 17.9 | 42.3 / 17.9 | 42.3 / 17.9 | 42.3 / 17.8 |
| pxfm `f_sincospi` | [-π/2, π/2] | 53.3 / 14.9 | 55.0 / 16.4 | 55.0 / 16.4 | 55.0 / 16.4 |
| | All (log-uniform) | 36.5 / 19.8 | 36.5 / 19.8 | 36.5 / 19.9 | 36.4 / 19.8 |
| `mathri_sincospi_p0` | [-π/2, π/2] | 40.2 / 9.5<br>(45.2 / 14.4) | 130 / 130<br>(133 / 133) | 129 / 131<br>(133 / 133) | 129 / 130<br>(133 / 133) |
| | All (log-uniform) | 29.2 / 25.1<br>(32.5 / 29.6) | 118 / 120<br>(123 / 120) | 118 / 119<br>(123 / 120) | 118 / 120<br>(123 / 120) |
| `mathri_sincospi_p0_x2` | [-π/2, π/2] | 51.1 / 9.8<br>(52.6 / 12.4) | 144 / 73.9<br>(144 / 73.4) | 144 / 73.7<br>(143 / 73.4) | 144 / 75.0<br>(143 / 72.6) |
| | All (log-uniform) | 63.0 / 27.2<br>(65.5 / 31.2) | 151 / 77.5<br>(159 / 80.2) | 151 / 77.3<br>(159 / 80.1) | 151 / 77.5<br>(159 / 80.2) |
| `mathri_sincospi_p0_x4` | [-π/2, π/2] | 82.7 / 10.2<br>(82.1 / 12.5) | 169 / 40.8<br>(173 / 42.7) | 169 / 40.9<br>(172 / 42.7) | 168 / 40.6<br>(173 / 42.7) |
| | All (log-uniform) | 138 / 30.1<br>(146 / 33.3) | 224 / 55.0<br>(234 / 57.5) | 224 / 54.9<br>(235 / 57.3) | 224 / 55.1<br>(234 / 57.4) |
| `mathri_sincospi_p0_x8` | [-π/2, π/2] | 101 / 9.5<br>(120 / 12.9) | 196 / 24.2<br>(235 / 28.6) | 196 / 24.4<br>(235 / 28.6) | 196 / 24.2<br>(235 / 28.6) |
| | All (log-uniform) | 283 / 34.3<br>(318 / 38.9) | 374 / 46.9<br>(420 / 52.1) | 375 / 46.9<br>(419 / 52.1) | 373 / 47.0<br>(420 / 52.2) |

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
