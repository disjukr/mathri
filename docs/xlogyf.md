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
| `mathri_xlogyf_p0` | [-π/2, π/2] × (0, π/2] | 58.9 / 56.1<br>(68.7 / 68.7) | 160 / 161<br>(174 / 175) | 160 / 161<br>(174 / 175) | 160 / 161<br>(174 / 175) |
| | All (log-uniform) | 58.9 / 56.1<br>(68.8 / 68.8) | 160 / 161<br>(174 / 175) | 160 / 161<br>(174 / 175) | 160 / 161<br>(174 / 175) |
| `mathri_xlogyf_p0_x4` | [-π/2, π/2] × (0, π/2] | 47.8 / 10.6<br>(62.0 / 14.0) | 180 / 44.8<br>(186 / 47.2) | 178 / 44.8<br>(186 / 47.3) | 179 / 45.0<br>(186 / 47.3) |
| | All (log-uniform) | 47.8 / 10.6<br>(62.0 / 13.6) | 177 / 44.9<br>(186 / 47.4) | 178 / 44.8<br>(186 / 47.2) | 179 / 45.0<br>(186 / 47.2) |
| `mathri_xlogyf_p0_x8` | [-π/2, π/2] × (0, π/2] | 89.3 / 10.0<br>(110 / 12.3) | 226 / 27.4<br>(234 / 27.8) | 226 / 27.4<br>(234 / 27.7) | 225 / 27.4<br>(234 / 27.8) |
| | All (log-uniform) | 89.3 / 10.0<br>(111 / 12.3) | 227 / 27.4<br>(233 / 27.8) | 226 / 27.4<br>(234 / 27.8) | 226 / 27.4<br>(234 / 27.8) |
| `mathri_xlogyf_p0_x16` | [-π/2, π/2] × (0, π/2] | 159 / 9.6<br>(198 / 12.0) | 290 / 17.8<br>(323 / 19.7) | 289 / 17.8<br>(323 / 19.7) | 290 / 17.8<br>(324 / 19.7) |
| | All (log-uniform) | 159 / 9.6<br>(198 / 11.9) | 290 / 17.8<br>(324 / 19.8) | 290 / 17.8<br>(324 / 19.7) | 290 / 17.8<br>(324 / 19.8) |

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

That is the program of the SPMD versions in round-to-nearest. The scalar function, in every mode, and the SPMD
versions outside round-to-nearest run a program of the caller's mode, within an ulp too, with no change of the mode
(`Mathri/Special/Xlogy/F32/P0/Any.lean`): the same product in binary64 in that mode, the logarithm that of the
FMA-free binary64 `log` of any mode, rounded to nearest on its words (`Mathri/Special/F32/XLogAny32.lean`).
Its logarithm is less accurate, and in scalar code that is up to three times faster; over lanes the first program is
the faster one.
