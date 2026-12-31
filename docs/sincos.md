# `mathri_sincosf_*` and `mathri_sincos_*`: `sin(x)` and `cos(x)` at once

    mathri_f64_sincos r = mathri_sincos_p0(x);      /* r.sin, r.cos */

The result is a struct, `mathri_f32_sincos` or `mathri_f64_sincos` with the members `sin` and `cos`, returned in registers;
the SPMD versions return one of two vectors (`mathri_f64x4_sincos`). Each member keeps the promise of the function alone:
[`sin`](sin.md), [`cos`](cos.md), [`sinf`](sinf.md), [`cosf`](cosf.md). `±0` give `(±0, 1)`; `±∞` and NaN give NaN in both.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `__sincosf_stret` | [-π/2, π/2] | 41.5 / 21.8 | 41.5 / 21.8 | 41.4 / 21.9 | 41.4 / 21.8 |
| | All (log-uniform) | 46.5 / 34.6 | 46.4 / 34.5 | 46.3 / 34.5 | 46.2 / 34.6 |
| glibc `sincosf` | [-π/2, π/2] | 64.8 / 20.3 | 64.2 / 20.4 | 64.6 / 20.3 | 64.7 / 20.3 |
| | All (log-uniform) | 59.3 / 23.2 | 59.3 / 23.1 | 59.2 / 23.1 | 59.1 / 22.8 |
| musl `sincosf` | [-π/2, π/2] | 65.5 / 34.6 | 65.4 / 32.8 | 65.2 / 32.8 | 65.2 / 32.8 |
| | All (log-uniform) | 158 / 113 | 160 / 114 | 159 / 114 | 160 / 114 |
| LLVM-libc `sincosf` | [-π/2, π/2] | 60.2 / 14.0 | 60.1 / 14.0 | 60.1 / 14.0 | 60.1 / 14.0 |
| | All (log-uniform) | 76.8 / 32.2 | 76.9 / 32.3 | 76.8 / 32.2 | 76.8 / 32.3 |
| CORE-MATH `sincosf` | [-π/2, π/2] | 57.6 / 13.0 | 57.6 / 12.0 | 57.6 / 12.0 | 57.7 / 12.0 |
| | All (log-uniform) | 66.7 / 31.0 | 66.8 / 31.1 | 66.8 / 31.1 | 66.9 / 31.1 |
| pxfm `f_sincosf` | [-π/2, π/2] | 44.9 / 10.7 | 44.9 / 10.7 | 44.9 / 10.7 | 44.9 / 10.7 |
| | All (log-uniform) | 47.0 / 21.3 | 47.0 / 21.4 | 46.9 / 21.4 | 46.9 / 21.4 |
| `mathri_sincosf_p0` | [-π/2, π/2] | 34.8 / 8.8<br>(39.9 / 9.3) | 122 / 119<br>(128 / 127) | 122 / 119<br>(128 / 126) | 122 / 119<br>(128 / 127) |
| | All (log-uniform) | 52.9 / 30.5<br>(53.6 / 29.5) | 145 / 143<br>(145 / 143) | 145 / 143<br>(146 / 143) | 145 / 143<br>(145 / 143) |
| `mathri_sincosf_p0_x4` | [-π/2, π/2] | 51.9 / 5.6<br>(58.8 / 6.5) | 140 / 35.9<br>(145 / 37.5) | 140 / 35.9<br>(145 / 37.5) | 140 / 35.9<br>(145 / 37.6) |
| | All (log-uniform) | 136 / 24.6<br>(136 / 24.7) | 238 / 60.4<br>(238 / 60.1) | 239 / 60.4<br>(237 / 60.0) | 239 / 60.5<br>(236 / 60.0) |
| `mathri_sincosf_p0_x8` | [-π/2, π/2] | 76.8 / 7.8<br>(83.9 / 8.0) | 168 / 20.3<br>(175 / 21.2) | 168 / 20.3<br>(174 / 21.2) | 168 / 20.3<br>(175 / 21.3) |
| | All (log-uniform) | 219 / 23.1<br>(219 / 23.6) | 324 / 40.8<br>(328 / 41.2) | 324 / 40.7<br>(329 / 41.2) | 324 / 40.8<br>(328 / 41.2) |
| `mathri_sincosf_p0_x16` | [-π/2, π/2] | 97.9 / 5.6<br>(106 / 6.0) | 200 / 12.5<br>(216 / 13.5) | 201 / 12.5<br>(217 / 13.5) | 201 / 12.5<br>(216 / 13.5) |
| | All (log-uniform) | 379 / 22.9<br>(387 / 23.4) | 500 / 31.2<br>(505 / 31.7) | 501 / 31.3<br>(505 / 31.6) | 501 / 31.3<br>(506 / 31.7) |
| Apple `__sincos_stret` | [-π/2, π/2] | 67.9 / 26.3 | 67.8 / 26.1 | 68.0 / 26.0 | 67.8 / 26.3 |
| | All (log-uniform) | 84.0 / 37.9 | 84.0 / 37.9 | 83.9 / 37.8 | 84.0 / 37.8 |
| glibc `sincos` | [-π/2, π/2] | 83.9 / 30.3 | 138 / 141 | 138 / 141 | 138 / 141 |
| | All (log-uniform) | 154 / 115 | 208 / 214 | 216 / 217 | 216 / 213 |
| musl `sincos` | [-π/2, π/2] | 91.8 / 41.2 | 92.4 / 39.2 | 89.3 / 39.2 | 92.5 / 39.1 |
| | All (log-uniform) | 244 / 175 | 242 / 172 | 243 / 172 | 247 / 173 |
| LLVM-libc `sincos` | [-π/2, π/2] | 81.6 / 25.6 | 81.5 / 25.1 | 81.5 / 25.0 | 81.5 / 25.0 |
| | All (log-uniform) | 81.0 / 31.6 | 81.0 / 31.6 | 80.9 / 31.7 | 80.9 / 31.6 |
| CORE-MATH `sincos` | [-π/2, π/2] | 74.8 / 21.1 | 74.8 / 21.1 | 74.8 / 21.1 | 74.8 / 21.1 |
| | All (log-uniform) | 74.7 / 30.4 | 74.8 / 29.3 | 74.8 / 29.1 | 74.8 / 29.2 |
| pxfm `f_sincos` | [-π/2, π/2] | 63.2 / 21.1 | 63.2 / 21.0 | 63.1 / 21.0 | 63.2 / 21.1 |
| | All (log-uniform) | 60.4 / 25.3 | 60.3 / 25.4 | 60.4 / 25.4 | 60.3 / 25.4 |
| `mathri_sincos_p0` | [-π/2, π/2] | 38.5 / 9.9<br>(47.3 / 15.8) | 125 / 125<br>(133 / 134) | 125 / 125<br>(133 / 134) | 125 / 125<br>(133 / 134) |
| | All (log-uniform) | 55.6 / 31.2<br>(70.3 / 35.1) | 150 / 149<br>(164 / 163) | 150 / 148<br>(164 / 163) | 151 / 148<br>(164 / 163) |
| `mathri_sincos_p0_x2` | [-π/2, π/2] | 44.1 / 6.1<br>(54.2 / 9.8) | 130 / 65.1<br>(143 / 72.1) | 130 / 65.1<br>(142 / 72.1) | 130 / 65.1<br>(142 / 72.1) |
| | All (log-uniform) | 123 / 55.2<br>(134 / 60.8) | 256 / 127<br>(267 / 132) | 257 / 127<br>(267 / 133) | 256 / 127<br>(267 / 133) |
| `mathri_sincos_p0_x4` | [-π/2, π/2] | 73.1 / 6.2<br>(81.9 / 9.7) | 149 / 36.7<br>(168 / 42.0) | 149 / 36.8<br>(168 / 42.2) | 149 / 36.9<br>(168 / 42.1) |
| | All (log-uniform) | 245 / 58.8<br>(267 / 64.8) | 379 / 94.4<br>(395 / 98.6) | 381 / 94.2<br>(395 / 98.6) | 381 / 94.3<br>(395 / 98.4) |
| `mathri_sincos_p0_x8` | [-π/2, π/2] | 81.7 / 6.2<br>(103 / 9.1) | 166 / 20.6<br>(194 / 24.7) | 166 / 20.5<br>(194 / 24.6) | 166 / 20.6<br>(194 / 24.5) |
| | All (log-uniform) | 462 / 56.1<br>(501 / 60.4) | 577 / 72.6<br>(625 / 78.6) | 578 / 72.5<br>(625 / 78.5) | 578 / 72.6<br>(626 / 78.5) |

## The binary64 program

`mathri_sincos_p0` (`Mathri/Sin/F64/P0/SinCos`, registered in `Mathri/Special/Sincos`) is within an ulp in both results on every finite input, with no axiom. For
`2^-26 ≤ |x| < 2^20` (`2^11` without FMA) it is `mathri_sin_p0` up to its last sum: one reduction `x = kπ/128 + r`, one row
`(s, c) = (sin, cos)(kπ/128)` of the table in double-double, one polynomial for `sin r - r` and one for `cos r - 1`. Then

    sin x = s + (c·r + small terms)
    cos x = c + (-s·r + small terms)

The second is the first a quarter turn on, where `(s, c)` becomes `(c, -s)`, and so is its proof
(`Mathri.Special.Sincos.row_turn`): the theorem on a row says nothing of which row it is. Any other input goes to the whole
programs behind `mathri_sin_p0` and `mathri_cos_p0`, one after the other.

## The binary32 program

`mathri_sincosf_p0` (`Mathri/Special/Sincos/F32`) is within an ulp in both, with no axiom. For `2^-12 ≤ |x| < 2^20` it makes
the reduction of `mathri_sinf_p0` once, in binary64, and sums its cubic on two rows of the table: `j` for the sine and
`j + 32` modulo 128, a quarter turn on, for the cosine. Any other input goes to the programs that `mathri_sinf_p0` and
`mathri_cosf_p0` run there.

There is no `_cr` and no `_in`: call the functions one by one.

## Tests

`tests/ext_sincos.c` compares both results with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`).
