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
| `mathri_sincosf_p0` | [-π/2, π/2] | 35.1 / 8.8<br>(41.1 / 8.7) | 122 / 119<br>(125 / 125) | 122 / 122<br>(123 / 124) | 122 / 122<br>(125 / 129) |
| | All (log-uniform) | 52.7 / 30.0<br>(53.4 / 30.2) | 141 / 142<br>(144 / 144) | 143 / 142<br>(144 / 144) | 143 / 142<br>(143 / 143) |
| `mathri_sincosf_p0_x4` | [-π/2, π/2] | 65.1 / 7.0<br>(68.5 / 8.2) | 148 / 37.6<br>(150 / 38.6) | 148 / 37.6<br>(152 / 39.5) | 148 / 37.6<br>(151 / 39.2) |
| | All (log-uniform) | 139 / 25.5<br>(141 / 25.8) | 240 / 60.9<br>(240 / 60.8) | 240 / 60.9<br>(240 / 61.1) | 240 / 60.8<br>(240 / 60.9) |
| `mathri_sincosf_p0_x8` | [-π/2, π/2] | 93.2 / 8.3<br>(100 / 9.2) | 189 / 23.2<br>(193 / 23.8) | 188 / 23.2<br>(193 / 23.7) | 188 / 23.2<br>(193 / 23.8) |
| | All (log-uniform) | 230 / 26.0<br>(237 / 27.0) | 345 / 43.0<br>(352 / 43.8) | 345 / 43.0<br>(352 / 43.9) | 345 / 43.0<br>(352 / 43.8) |
| `mathri_sincosf_p0_x16` | [-π/2, π/2] | 135 / 7.5<br>(157 / 8.9) | 243 / 15.2<br>(268 / 16.7) | 243 / 15.1<br>(268 / 16.6) | 243 / 15.1<br>(267 / 16.7) |
| | All (log-uniform) | 414 / 25.0<br>(433 / 26.3) | 523 / 32.8<br>(549 / 34.3) | 524 / 32.7<br>(548 / 34.3) | 524 / 32.7<br>(549 / 34.3) |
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
| `mathri_sincos_p0` | [-π/2, π/2] | 37.6 / 8.8<br>(48.5 / 15.9) | 124 / 124<br>(130 / 134) | 124 / 124<br>(132 / 135) | 124 / 124<br>(132 / 135) |
| | All (log-uniform) | 59.8 / 38.9<br>(74.0 / 43.4) | 159 / 157<br>(174 / 173) | 155 / 157<br>(174 / 172) | 157 / 157<br>(174 / 173) |
| `mathri_sincos_p0_x2` | [-π/2, π/2] | 47.8 / 6.8<br>(56.2 / 10.9) | 143 / 67.5<br>(144 / 72.9) | 143 / 68.4<br>(144 / 73.3) | 143 / 67.9<br>(144 / 72.7) |
| | All (log-uniform) | 127 / 57.4<br>(137 / 62.4) | 269 / 130<br>(272 / 135) | 270 / 130<br>(272 / 134) | 271 / 130<br>(273 / 135) |
| `mathri_sincos_p0_x4` | [-π/2, π/2] | 78.5 / 7.1<br>(84.8 / 10.5) | 155 / 38.8<br>(164 / 40.9) | 156 / 38.6<br>(165 / 40.3) | 155 / 38.8<br>(165 / 40.5) |
| | All (log-uniform) | 262 / 61.2<br>(282 / 66.8) | 371 / 92.2<br>(396 / 98.7) | 372 / 92.2<br>(396 / 98.5) | 372 / 92.4<br>(396 / 98.5) |
| `mathri_sincos_p0_x8` | [-π/2, π/2] | 86.6 / 7.0<br>(110 / 10.3) | 182 / 22.1<br>(202 / 25.1) | 180 / 22.2<br>(203 / 25.0) | 180 / 22.2<br>(202 / 25.0) |
| | All (log-uniform) | 487 / 58.9<br>(516 / 62.7) | 613 / 76.2<br>(640 / 80.0) | 613 / 76.0<br>(640 / 80.0) | 615 / 76.8<br>(640 / 80.0) |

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
