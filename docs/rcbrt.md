# `mathri_rcbrtf_*` and `mathri_rcbrt_*`: `rcbrt(x) = 1/∛x`

The reciprocal of the cube root (pxfm's `rcbrt`), of any sign: `rcbrt(-x) = -rcbrt(x)`. `±0` give `±∞`, `±∞` give
`±0`, NaN gives NaN. No result of a finite nonzero input is subnormal or overflows.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_rcbrtf` | [-π/2, π/2] | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 |
| | All (log-uniform) | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 | 52.3 / 7.7 |
| `mathri_rcbrtf_p0` | [-π/2, π/2] | 43.7 / 6.0<br>(45.7 / 6.0) | 124 / 124<br>(129 / 130) | 124 / 124<br>(129 / 130) | 124 / 124<br>(129 / 130) |
| | All (log-uniform) | 43.7 / 6.0<br>(45.7 / 6.0) | 124 / 124<br>(129 / 130) | 124 / 124<br>(129 / 130) | 124 / 124<br>(129 / 130) |
| `mathri_rcbrtf_p0_x4` | [-π/2, π/2] | 59.9 / 4.9<br>(62.9 / 5.4) | 141 / 35.6<br>(143 / 36.3) | 141 / 35.6<br>(143 / 36.4) | 141 / 35.5<br>(143 / 36.4) |
| | All (log-uniform) | 60.0 / 4.9<br>(62.9 / 5.4) | 141 / 35.6<br>(143 / 36.4) | 141 / 35.6<br>(143 / 36.4) | 141 / 35.6<br>(143 / 36.4) |
| `mathri_rcbrtf_p0_x8` | [-π/2, π/2] | 90.8 / 5.0<br>(93.8 / 5.4) | 186 / 22.8<br>(193 / 23.9) | 186 / 22.7<br>(193 / 24.0) | 186 / 22.8<br>(193 / 23.8) |
| | All (log-uniform) | 90.4 / 5.0<br>(93.5 / 5.4) | 186 / 22.9<br>(193 / 24.0) | 186 / 22.8<br>(193 / 23.9) | 186 / 22.8<br>(193 / 23.9) |
| `mathri_rcbrtf_p0_x16` | [-π/2, π/2] | 110 / 4.7<br>(121 / 5.1) | 208 / 12.6<br>(217 / 13.4) | 208 / 12.6<br>(217 / 13.4) | 209 / 12.6<br>(217 / 13.4) |
| | All (log-uniform) | 110 / 4.7<br>(121 / 5.2) | 208 / 12.7<br>(217 / 13.4) | 209 / 12.7<br>(218 / 13.4) | 208 / 12.6<br>(216 / 13.4) |
| pxfm `f_rcbrt` | [-π/2, π/2] | 76.0 / 9.4 | 76.0 / 9.5 | 76.0 / 9.4 | 76.0 / 9.4 |
| | All (log-uniform) | 76.1 / 9.4 | 76.0 / 9.4 | 76.1 / 9.5 | 76.0 / 9.5 |
| `mathri_rcbrt_p0` | [-π/2, π/2] | 41.6 / 7.0<br>(43.9 / 7.6) | 123 / 123<br>(123 / 126) | 123 / 123<br>(124 / 126) | 123 / 123<br>(124 / 126) |
| | All (log-uniform) | 41.6 / 7.0<br>(43.9 / 7.6) | 123 / 123<br>(124 / 126) | 123 / 123<br>(124 / 126) | 123 / 123<br>(124 / 126) |
| `mathri_rcbrt_p0_x2` | [-π/2, π/2] | 54.6 / 6.1<br>(53.5 / 7.3) | 134 / 67.3<br>(134 / 67.9) | 134 / 67.3<br>(134 / 67.9) | 135 / 67.4<br>(134 / 67.9) |
| | All (log-uniform) | 54.6 / 6.2<br>(54.0 / 7.3) | 135 / 67.3<br>(134 / 67.9) | 134 / 67.3<br>(134 / 68.0) | 134 / 67.3<br>(134 / 67.9) |
| `mathri_rcbrt_p0_x4` | [-π/2, π/2] | 75.3 / 6.2<br>(78.0 / 7.2) | 166 / 39.8<br>(168 / 40.4) | 166 / 39.8<br>(168 / 40.4) | 166 / 39.8<br>(168 / 40.5) |
| | All (log-uniform) | 75.3 / 6.2<br>(78.0 / 7.3) | 166 / 39.9<br>(169 / 40.4) | 166 / 39.9<br>(169 / 40.4) | 166 / 39.9<br>(169 / 40.5) |
| `mathri_rcbrt_p0_x8` | [-π/2, π/2] | 81.3 / 5.6<br>(95.1 / 7.3) | 174 / 20.5<br>(198 / 24.3) | 174 / 20.5<br>(198 / 24.2) | 174 / 20.5<br>(198 / 24.3) |
| | All (log-uniform) | 81.4 / 5.7<br>(95.1 / 7.3) | 174 / 20.6<br>(198 / 24.4) | 175 / 20.5<br>(198 / 24.3) | 174 / 20.6<br>(199 / 24.4) |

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
