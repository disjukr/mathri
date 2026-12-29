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
| `mathri_sincosf_p0` | [-π/2, π/2] | 34.7 / 9.7<br>(40.0 / 9.8) | 121 / 121<br>(127 / 128) | 119 / 119<br>(127 / 128) | 121 / 121<br>(127 / 125) |
| | All (log-uniform) | 52.8 / 29.9<br>(53.1 / 30.1) | 145 / 144<br>(144 / 144) | 143 / 143<br>(144 / 143) | 145 / 144<br>(144 / 143) |
| `mathri_sincosf_p0_x4` | [-π/2, π/2] | 51.2 / 5.7<br>(58.4 / 6.6) | 142 / 36.2<br>(146 / 37.7) | 142 / 36.2<br>(146 / 37.8) | 141 / 36.0<br>(146 / 37.8) |
| | All (log-uniform) | 137 / 24.8<br>(138 / 25.2) | 247 / 60.7<br>(243 / 61.1) | 246 / 61.9<br>(239 / 60.3) | 240 / 60.5<br>(243 / 61.2) |
| `mathri_sincosf_p0_x8` | [-π/2, π/2] | 77.0 / 7.9<br>(83.4 / 8.2) | 167 / 20.3<br>(175 / 21.1) | 167 / 20.3<br>(174 / 21.1) | 168 / 20.3<br>(174 / 21.1) |
| | All (log-uniform) | 222 / 25.0<br>(222 / 25.6) | 330 / 41.0<br>(337 / 42.1) | 330 / 41.1<br>(338 / 42.2) | 330 / 41.1<br>(337 / 42.1) |
| `mathri_sincosf_p0_x16` | [-π/2, π/2] | 99.5 / 5.9<br>(112 / 6.5) | 208 / 12.9<br>(229 / 14.0) | 209 / 13.0<br>(229 / 14.0) | 209 / 13.0<br>(230 / 14.0) |
| | All (log-uniform) | 383 / 23.3<br>(403 / 24.2) | 501 / 31.2<br>(516 / 31.8) | 500 / 31.2<br>(516 / 31.9) | 499 / 31.2<br>(515 / 31.8) |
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
| `mathri_sincos_p0` | [-π/2, π/2] | 38.6 / 9.5<br>(47.5 / 15.8) | 125 / 125<br>(131 / 134) | 124 / 125<br>(131 / 134) | 123 / 125<br>(131 / 134) |
| | All (log-uniform) | 60.4 / 38.5<br>(74.2 / 43.2) | 160 / 158<br>(177 / 176) | 160 / 158<br>(178 / 176) | 160 / 158<br>(177 / 176) |
| `mathri_sincos_p0_x2` | [-π/2, π/2] | 44.1 / 6.1<br>(54.2 / 9.9) | 130 / 65.2<br>(142 / 72.2) | 130 / 65.2<br>(141 / 72.2) | 129 / 65.1<br>(141 / 72.2) |
| | All (log-uniform) | 126 / 55.6<br>(134 / 60.8) | 257 / 127<br>(267 / 133) | 257 / 128<br>(267 / 133) | 257 / 127<br>(268 / 133) |
| `mathri_sincos_p0_x4` | [-π/2, π/2] | 73.0 / 6.6<br>(81.9 / 9.7) | 150 / 36.5<br>(164 / 41.1) | 150 / 36.5<br>(164 / 41.1) | 150 / 36.5<br>(164 / 41.1) |
| | All (log-uniform) | 252 / 60.2<br>(275 / 66.0) | 378 / 93.8<br>(391 / 96.9) | 377 / 93.8<br>(391 / 96.9) | 378 / 93.8<br>(391 / 97.0) |
| `mathri_sincos_p0_x8` | [-π/2, π/2] | 78.6 / 6.3<br>(108 / 9.5) | 170 / 20.6<br>(199 / 24.2) | 169 / 20.6<br>(196 / 24.2) | 169 / 20.7<br>(197 / 24.2) |
| | All (log-uniform) | 474 / 57.2<br>(501 / 60.7) | 586 / 73.1<br>(628 / 78.5) | 586 / 73.1<br>(628 / 78.4) | 586 / 73.3<br>(628 / 78.5) |

## The binary64 program

`mathri_sincos_p0` (`Mathri/Special/Sincos/F64`) is within an ulp in both results on every finite input, with no axiom. For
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
