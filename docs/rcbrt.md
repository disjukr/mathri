# `mathri_rcbrtf_*` and `mathri_rcbrt_*`: `rcbrt(x) = 1/∛x`

The reciprocal of the cube root (pxfm's `rcbrt`), of any sign: `rcbrt(-x) = -rcbrt(x)`. `±0` give `±∞`, `±∞` give
`±0`, NaN gives NaN. No result of a finite nonzero input is subnormal or overflows.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_rcbrtf` | [-π/2, π/2] | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 |
| | All (log-uniform) | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 |
| `mathri_rcbrtf_p0` | [-π/2, π/2] | 40.7 / 6.0<br>(42.8 / 6.0) | 120 / 120<br>(125 / 125) | 120 / 120<br>(125 / 125) | 120 / 120<br>(125 / 125) |
| | All (log-uniform) | 40.7 / 6.0<br>(42.9 / 6.0) | 120 / 121<br>(125 / 125) | 120 / 120<br>(125 / 125) | 120 / 120<br>(125 / 125) |
| `mathri_rcbrtf_p0_x4` | [-π/2, π/2] | 59.6 / 5.2<br>(63.0 / 5.7) | 141 / 35.3<br>(144 / 36.8) | 141 / 35.3<br>(144 / 36.8) | 141 / 35.3<br>(143 / 36.9) |
| | All (log-uniform) | 59.5 / 5.2<br>(63.0 / 5.7) | 141 / 35.3<br>(144 / 36.8) | 141 / 35.3<br>(143 / 36.9) | 141 / 35.3<br>(144 / 37.0) |
| `mathri_rcbrtf_p0_x8` | [-π/2, π/2] | 87.2 / 5.3<br>(91.3 / 6.0) | 182 / 21.7<br>(189 / 22.7) | 182 / 21.2<br>(189 / 22.6) | 180 / 21.2<br>(188 / 21.9) |
| | All (log-uniform) | 86.4 / 5.2<br>(91.3 / 6.1) | 178 / 21.5<br>(189 / 22.9) | 182 / 21.6<br>(189 / 22.9) | 182 / 21.4<br>(189 / 22.9) |
| `mathri_rcbrtf_p0_x16` | [-π/2, π/2] | 110 / 5.1<br>(116 / 5.8) | 213 / 12.8<br>(229 / 13.8) | 212 / 12.9<br>(227 / 13.7) | 213 / 12.9<br>(231 / 13.7) |
| | All (log-uniform) | 110 / 5.2<br>(115 / 6.0) | 213 / 12.8<br>(228 / 13.7) | 213 / 12.8<br>(228 / 13.7) | 214 / 12.8<br>(229 / 13.7) |
| pxfm `f_rcbrt` | [-π/2, π/2] | 76.0 / 9.4 | 76.0 / 9.5 | 76.0 / 9.4 | 76.0 / 9.4 |
| | All (log-uniform) | 76.1 / 9.4 | 76.0 / 9.4 | 76.1 / 9.5 | 76.0 / 9.5 |
| `mathri_rcbrt_p0` | [-π/2, π/2] | 38.9 / 6.3<br>(43.5 / 7.0) | 117 / 117<br>(126 / 126) | 117 / 117<br>(126 / 126) | 117 / 117<br>(126 / 126) |
| | All (log-uniform) | 38.9 / 6.4<br>(43.5 / 7.0) | 117 / 118<br>(123 / 124) | 117 / 117<br>(126 / 125) | 117 / 117<br>(126 / 124) |
| `mathri_rcbrt_p0_x2` | [-π/2, π/2] | 55.9 / 6.5<br>(55.3 / 7.8) | 135 / 68.1<br>(137 / 68.6) | 135 / 68.2<br>(137 / 68.6) | 135 / 68.1<br>(137 / 68.6) |
| | All (log-uniform) | 55.9 / 6.5<br>(55.3 / 7.8) | 135 / 68.1<br>(137 / 68.6) | 135 / 68.2<br>(137 / 68.7) | 135 / 68.2<br>(137 / 68.7) |
| `mathri_rcbrt_p0_x4` | [-π/2, π/2] | 78.0 / 7.0<br>(79.2 / 8.2) | 169 / 40.2<br>(172 / 41.1) | 169 / 40.2<br>(172 / 40.8) | 168 / 40.2<br>(172 / 41.2) |
| | All (log-uniform) | 78.1 / 7.0<br>(79.6 / 8.2) | 169 / 40.1<br>(172 / 41.3) | 169 / 40.3<br>(172 / 41.0) | 169 / 40.0<br>(172 / 41.3) |
| `mathri_rcbrt_p0_x8` | [-π/2, π/2] | 86.3 / 7.0<br>(97.9 / 8.0) | 190 / 22.3<br>(196 / 23.7) | 190 / 22.4<br>(195 / 23.5) | 189 / 22.5<br>(197 / 23.6) |
| | All (log-uniform) | 86.8 / 7.1<br>(97.9 / 8.0) | 190 / 22.4<br>(196 / 23.5) | 189 / 22.6<br>(196 / 23.7) | 190 / 22.4<br>(197 / 23.6) |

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
