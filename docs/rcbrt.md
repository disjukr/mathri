# `mathri_rcbrtf_*` and `mathri_rcbrt_*`: `rcbrt(x) = 1/∛x`

The reciprocal of the cube root (pxfm's `rcbrt`), of any sign: `rcbrt(-x) = -rcbrt(x)`. `±0` give `±∞`, `±∞` give
`±0`, NaN gives NaN. No result of a finite nonzero input is subnormal or overflows.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_rcbrtf` | [-π/2, π/2] | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 |
| | All (log-uniform) | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 |
| `mathri_rcbrtf_p0` | [-π/2, π/2] | 43.7 / 6.0<br>(45.7 / 6.0) | 126 / 126<br>(127 / 126) | 126 / 126<br>(129 / 129) | 126 / 126<br>(129 / 127) |
| | All (log-uniform) | 43.7 / 6.0<br>(45.7 / 6.0) | 123 / 126<br>(129 / 126) | 126 / 123<br>(129 / 129) | 126 / 126<br>(129 / 129) |
| `mathri_rcbrtf_p0_x4` | [-π/2, π/2] | 59.6 / 5.2<br>(63.0 / 5.7) | 141 / 35.3<br>(146 / 36.9) | 141 / 35.3<br>(144 / 37.0) | 141 / 35.4<br>(144 / 36.9) |
| | All (log-uniform) | 59.5 / 5.2<br>(62.9 / 5.7) | 141 / 35.3<br>(144 / 36.8) | 141 / 35.4<br>(144 / 36.7) | 141 / 35.3<br>(144 / 37.0) |
| `mathri_rcbrtf_p0_x8` | [-π/2, π/2] | 86.7 / 5.2<br>(91.4 / 6.0) | 182 / 21.4<br>(189 / 22.7) | 181 / 21.2<br>(189 / 22.8) | 179 / 21.5<br>(190 / 22.7) |
| | All (log-uniform) | 86.7 / 5.4<br>(91.4 / 6.0) | 182 / 21.7<br>(190 / 22.8) | 182 / 21.6<br>(187 / 22.6) | 182 / 21.4<br>(189 / 22.9) |
| `mathri_rcbrtf_p0_x16` | [-π/2, π/2] | 111 / 5.2<br>(116 / 5.8) | 213 / 12.9<br>(229 / 13.9) | 212 / 12.9<br>(229 / 13.7) | 212 / 12.8<br>(229 / 13.8) |
| | All (log-uniform) | 111 / 5.2<br>(115 / 6.0) | 212 / 12.8<br>(230 / 13.9) | 213 / 12.8<br>(228 / 13.7) | 213 / 12.8<br>(229 / 13.9) |
| pxfm `f_rcbrt` | [-π/2, π/2] | 76.0 / 9.4 | 76.0 / 9.5 | 76.0 / 9.4 | 76.0 / 9.4 |
| | All (log-uniform) | 76.1 / 9.4 | 76.0 / 9.4 | 76.1 / 9.5 | 76.0 / 9.5 |
| `mathri_rcbrt_p0` | [-π/2, π/2] | 41.6 / 7.0<br>(43.5 / 8.1) | 121 / 119<br>(123 / 126) | 119 / 119<br>(123 / 123) | 123 / 123<br>(123 / 124) |
| | All (log-uniform) | 41.6 / 7.0<br>(43.8 / 8.1) | 123 / 123<br>(123 / 124) | 123 / 123<br>(123 / 125) | 123 / 123<br>(123 / 126) |
| `mathri_rcbrt_p0_x2` | [-π/2, π/2] | 54.5 / 6.1<br>(53.6 / 7.3) | 135 / 67.3<br>(134 / 67.2) | 134 / 67.5<br>(134 / 67.3) | 135 / 67.3<br>(134 / 67.7) |
| | All (log-uniform) | 54.6 / 6.1<br>(54.0 / 7.3) | 135 / 67.6<br>(134 / 67.7) | 135 / 67.5<br>(134 / 67.6) | 135 / 67.5<br>(134 / 67.5) |
| `mathri_rcbrt_p0_x4` | [-π/2, π/2] | 75.7 / 6.6<br>(76.7 / 7.7) | 166 / 39.5<br>(171 / 40.7) | 166 / 39.5<br>(171 / 40.7) | 166 / 39.3<br>(171 / 40.9) |
| | All (log-uniform) | 75.8 / 6.6<br>(76.9 / 7.8) | 166 / 39.6<br>(171 / 40.6) | 166 / 39.6<br>(171 / 40.8) | 166 / 39.6<br>(171 / 40.9) |
| `mathri_rcbrt_p0_x8` | [-π/2, π/2] | 80.3 / 6.4<br>(93.3 / 7.7) | 181 / 21.4<br>(190 / 22.5) | 181 / 21.4<br>(189 / 22.7) | 180 / 21.4<br>(190 / 22.8) |
| | All (log-uniform) | 80.3 / 6.5<br>(93.5 / 7.7) | 181 / 21.5<br>(190 / 22.4) | 182 / 21.5<br>(190 / 22.8) | 181 / 21.4<br>(190 / 22.7) |

## The programs

Each is within an ulp on every finite nonzero input, with no axiom (`Mathri/Special/Rcbrt`). With `|x| = 2^e·m`,
`1 ≤ m < 2`, the leading bits of `m` and `e mod 3` choose a row of a table of pairs `(h, λ)`: `h` is close to
`1/∛(2^(e mod 3)·m)` and `t = λm - 1` is small, so that

    1/∛x = 2^(-⌊e/3⌋) · h · (1 + t)^(-1/3)

up to the row's own rounding, which the generator (`tools/gen_rcbrt.py`) folds into the row.

* **binary32** sums a polynomial of degree 2 in binary64 and rounds once. It has no subnormal case of its own: they are
  normal in binary64.
* **binary64** sums a polynomial of degree 6 by Estrin's scheme and adds `h` last, the one rounding at the size of the result.
  A subnormal input is multiplied by `2^54`, and its result by `2^18`, in a cold path that also has the zeros, the infinities
  and NaN.

Both have an FMA-free variant with the same tables. No correctly rounded program has been written; since `x·y³ = 1` can be
decided in integers, it would need no search of hard cases.

## Tests

`tests/ext_rcbrt.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every magnitude
(`tools/check_ext.py`).
