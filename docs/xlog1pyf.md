# `mathri_xlog1pyf_*`: binary32 `xlog1py`

`xlog1py(x, y) = x·log(1 + y)`, with `xlog1py(±0, y) = +0` for every `y` but a NaN, those at and below -1 and
`±∞` included. For `x ≠ 0` it is the limit at `y = -1`, at `y = +∞` and at `x = ±∞`: the infinity of the sign of
`x·log(1 + y)`. `y < -1`, a NaN, and `±∞·log(1)` give NaN.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlog1pyf_p0` | [-π/2, π/2] × (-1, π/2] | 71.1 / 70.5<br>(90.3 / 89.6) | 176 / 177<br>(206 / 209) | 176 / 177<br>(207 / 209) | 176 / 176<br>(207 / 209) |
| | All (log-uniform) | 62.9 / 59.3<br>(77.3 / 71.9) | 159 / 159<br>(177 / 177) | 160 / 159<br>(177 / 177) | 160 / 159<br>(177 / 177) |
| `mathri_xlog1pyf_p0_x4` | [-π/2, π/2] × (-1, π/2] | 65.2 / 13.3<br>(93.5 / 20.6) | 176 / 44.2<br>(209 / 52.0) | 179 / 44.2<br>(209 / 51.9) | 178 / 44.2<br>(209 / 51.9) |
| | All (log-uniform) | 74.1 / 14.9<br>(103 / 22.1) | 181 / 45.4<br>(217 / 53.7) | 182 / 45.4<br>(214 / 53.9) | 183 / 45.5<br>(217 / 53.8) |
| `mathri_xlog1pyf_p0_x8` | [-π/2, π/2] × (-1, π/2] | 115 / 12.5<br>(168 / 19.4) | 240 / 28.2<br>(293 / 35.2) | 238 / 28.3<br>(293 / 35.2) | 237 / 28.3<br>(293 / 35.3) |
| | All (log-uniform) | 119 / 13.1<br>(170 / 20.0) | 243 / 28.9<br>(299 / 35.9) | 245 / 29.0<br>(299 / 35.9) | 245 / 28.8<br>(299 / 35.9) |
| `mathri_xlog1pyf_p0_x16` | [-π/2, π/2] × (-1, π/2] | 232 / 14.1<br>(355 / 21.9) | 350 / 21.3<br>(476 / 29.2) | 350 / 21.3<br>(475 / 29.2) | 350 / 21.3<br>(476 / 29.2) |
| | All (log-uniform) | 236 / 14.6<br>(360 / 22.3) | 355 / 21.6<br>(482 / 29.5) | 353 / 21.5<br>(481 / 29.6) | 354 / 21.5<br>(481 / 29.5) |

## `mathri_xlog1pyf_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or
passed. `xlogyf` and `xlog1pyf` share their promise and their program (`Mathri/Special/F32/XLog.lean`,
`XLogFn.lean`, proof `XLogSpec.lean`; the logarithm in `Mathri/Special/Xlog1py/F32/P0/Spec.lean`). In binary64,

    P = x·log1p(y)

rounded once to binary32, by its magnitude so that an overflow of either sign gives its infinity. The
logarithm is the body of `mathri_log1p_p0`, within one ulp, or without FMA that of its FMA-free variant. It is
within `2^-50` relative, on the binary32 `y` near `0` too, where `log(1 + y)` is small; the product adds `2^-53`.
The one test in front lets through the finite `x ≠ 0` with a finite `y > -1`; every other input goes to
a cold function (`cold`).
