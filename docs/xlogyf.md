# `mathri_xlogyf_*`: binary32 `xlogy`

`xlogy(x, y) = x·log(y)`, with `xlogy(±0, y) = +0` for every `y` but a NaN, `±0`, `±∞` and negative ones
included. For `x ≠ 0` it is the limit at `y = ±0`, at `y = +∞` and at `x = ±∞`: the infinity of the sign of
`x·log(y)`. `y < 0`, a NaN, and `±∞·log(1)` give NaN.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlogyf_p0` | [-π/2, π/2] × (0, π/2] | 59.5 / 56.1<br>(68.3 / 67.1) | 159 / 159<br>(178 / 178) | 159 / 159<br>(178 / 178) | 159 / 159<br>(178 / 178) |
| | All (log-uniform) | 59.5 / 56.2<br>(68.2 / 67.2) | 159 / 159<br>(176 / 178) | 159 / 159<br>(178 / 178) | 159 / 159<br>(178 / 178) |
| `mathri_xlogyf_p0_x4` | [-π/2, π/2] × (0, π/2] | 49.8 / 10.7<br>(62.1 / 13.8) | 176 / 43.7<br>(187 / 47.2) | 176 / 43.5<br>(188 / 47.0) | 174 / 43.9<br>(187 / 46.8) |
| | All (log-uniform) | 49.9 / 10.7<br>(62.0 / 13.8) | 176 / 43.8<br>(188 / 46.8) | 175 / 43.5<br>(188 / 47.1) | 174 / 42.9<br>(188 / 47.1) |
| `mathri_xlogyf_p0_x8` | [-π/2, π/2] × (0, π/2] | 95.2 / 10.1<br>(118 / 12.6) | 223 / 26.4<br>(237 / 28.1) | 223 / 26.3<br>(237 / 28.2) | 222 / 26.4<br>(237 / 28.1) |
| | All (log-uniform) | 95.0 / 10.1<br>(117 / 12.6) | 223 / 26.4<br>(237 / 28.1) | 223 / 26.4<br>(236 / 28.2) | 223 / 26.4<br>(237 / 28.0) |
| `mathri_xlogyf_p0_x16` | [-π/2, π/2] × (0, π/2] | 165 / 9.6<br>(206 / 12.0) | 290 / 17.5<br>(334 / 20.4) | 289 / 17.5<br>(336 / 20.3) | 290 / 17.5<br>(334 / 20.1) |
| | All (log-uniform) | 165 / 9.6<br>(207 / 12.0) | 290 / 17.5<br>(333 / 20.2) | 290 / 17.5<br>(336 / 20.3) | 290 / 17.5<br>(334 / 20.3) |

## `mathri_xlogyf_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or
passed. `xlogyf` and `xlog1pyf` share their promise and their program (`Mathri/Special/F32/XLog.lean`,
`XLogFn.lean`, proof `XLogSpec.lean`; the logarithm in `Mathri/Special/Xlogy/F32/P0/Spec.lean`). In binary64,

    P = x·log(y)

rounded once to binary32, by its magnitude so that an overflow of either sign gives its infinity. The
logarithm is the body of `mathri_log_p0`, within one ulp, or without FMA that of its FMA-free variant. It is
within `2^-50` relative, on the binary32 `y` near `1` too, where `log(y)` is small; the product adds `2^-53`.
The one test in front lets through the finite `x ≠ 0` with a finite `y > 0`; every other input goes to
a cold function (`cold`).
