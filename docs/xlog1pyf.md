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
| `mathri_xlog1pyf_p0` | [-π/2, π/2] × (-1, π/2] | 69.3 / 68.1<br>(89.9 / 91.4) | 174 / 176<br>(203 / 207) | 174 / 176<br>(203 / 207) | 174 / 176<br>(203 / 207) |
| | All (log-uniform) | 61.4 / 57.6<br>(75.9 / 70.7) | 160 / 159<br>(176 / 178) | 160 / 159<br>(176 / 178) | 160 / 159<br>(177 / 178) |
| `mathri_xlog1pyf_p0_x4` | [-π/2, π/2] × (-1, π/2] | 62.9 / 13.0<br>(91.2 / 20.3) | 181 / 45.5<br>(208 / 52.0) | 181 / 45.4<br>(209 / 52.1) | 181 / 45.5<br>(208 / 52.0) |
| | All (log-uniform) | 73.0 / 14.6<br>(102 / 21.8) | 184 / 46.0<br>(212 / 53.1) | 184 / 46.0<br>(212 / 53.1) | 184 / 46.1<br>(212 / 53.1) |
| `mathri_xlog1pyf_p0_x8` | [-π/2, π/2] × (-1, π/2] | 113 / 12.3<br>(173 / 19.9) | 244 / 29.0<br>(303 / 36.4) | 243 / 29.0<br>(303 / 36.4) | 243 / 28.9<br>(304 / 36.4) |
| | All (log-uniform) | 116 / 12.9<br>(176 / 20.5) | 248 / 29.6<br>(307 / 36.9) | 248 / 29.6<br>(307 / 37.0) | 247 / 29.7<br>(308 / 36.9) |
| `mathri_xlog1pyf_p0_x16` | [-π/2, π/2] × (-1, π/2] | 232 / 13.8<br>(323 / 19.8) | 351 / 21.6<br>(443 / 27.4) | 350 / 21.6<br>(444 / 27.4) | 350 / 21.6<br>(444 / 27.5) |
| | All (log-uniform) | 234 / 14.2<br>(331 / 20.5) | 356 / 22.0<br>(455 / 28.1) | 357 / 22.1<br>(455 / 28.1) | 357 / 22.0<br>(455 / 28.1) |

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

That is the program of the SPMD versions in round-to-nearest. The scalar function, in every mode, and the SPMD
versions outside round-to-nearest run a program of the caller's mode, within an ulp too, with no change of the mode
(`Mathri/Special/Xlog1py/F32/P0/Any.lean`), rounded to nearest on the words as that of [`xlogyf`](xlogyf.md).
There is no `log1p` for every mode: it is `log(1 + y)` of the FMA-free binary64 `log` of any mode, and
`y - y²/2` for `|y| < 2^-20`.
Its logarithm is less accurate, and in scalar code that is up to three times faster; over lanes the first program is
the faster one.
