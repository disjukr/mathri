# `mathri_softmax2_*`: binary64 `softmax2`

`softmax2(x, y) = e^x/(e^x + e^y)`, for every pair of finite inputs; the special inputs are those of
[`softmax2f`](softmax2f.md). There is no `_cr` and no `_in`, for want of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_softmax2_p0` | [-π/2, π/2]² | 158 / 67.9<br>(158 / 68.0) | 240 / 243<br>(239 / 241) | 240 / 241<br>(239 / 241) | 239 / 241<br>(239 / 241) |
| | All (log-uniform) | 56.0 / 27.6<br>(56.0 / 27.6) | 141 / 139<br>(139 / 138) | 139 / 138<br>(139 / 138) | 139 / 138<br>(139 / 138) |
| `mathri_softmax2_p0_x2` | [-π/2, π/2]² | 164 / 42.3<br>(164 / 42.3) | 254 / 129<br>(252 / 127) | 252 / 127<br>(251 / 127) | 251 / 127<br>(251 / 127) |
| | All (log-uniform) | 95.7 / 27.0<br>(96.0 / 27.1) | 187 / 92.2<br>(183 / 90.9) | 183 / 90.8<br>(182 / 90.8) | 182 / 90.3<br>(182 / 90.8) |
| `mathri_softmax2_p0_x4` | [-π/2, π/2]² | 211 / 37.5<br>(211 / 37.6) | 312 / 75.2<br>(304 / 74.2) | 311 / 74.3<br>(305 / 74.0) | 310 / 74.0<br>(304 / 74.3) |
| | All (log-uniform) | 166 / 29.6<br>(165 / 29.7) | 264 / 65.1<br>(264 / 64.0) | 264 / 64.3<br>(264 / 63.8) | 264 / 64.0<br>(264 / 64.0) |
| `mathri_softmax2_p0_x8` | [-π/2, π/2]² | 314 / 33.4<br>(314 / 33.4) | 420 / 51.9<br>(422 / 51.7) | 419 / 51.7<br>(422 / 51.6) | 419 / 51.6<br>(422 / 51.7) |
| | All (log-uniform) | 284 / 30.2<br>(285 / 30.1) | 395 / 49.0<br>(396 / 48.5) | 395 / 48.8<br>(396 / 48.5) | 394 / 48.5<br>(396 / 48.5) |

## `mathri_softmax2_p0`

Within one ulp, with no axiom (`Mathri/Special/Softmax2/F64/P0/Fn.lean`, proof `Spec.lean`). With FMA and without,
the program is the same but for the kernel of `exp2` and the exact products (`Mathri.F64.FmaChoice`). With `M = max(x, y)`, `m = min(x, y)`, `D = m - M ≤ 0` and `E = e^D`, the
result is `1/(1 + E)` for `x ≥ y` and `E/(1 + E)` for `x < y`:

1. For `D` around `-750` and below the result is `1` or `+0`. The test is on `m/4 - M/4`, as `m - M` can
   overflow.
2. `D` is the exact sum `dh + dl` of a 2Sum; beyond `±2^60` the difference is exact by itself
   (`diff_spec`).
3. `X = D/log 2` as a double-double, within `2^-90` (`xpart_spec`); for `D ≥ -2^-70`, `X = 0`.
4. `2^X = (Rh + Rl)·2^K` within `2^-93` relative, by the double-double kernel of the binary64
   `exp2` (`Mathri.Exp2.ddExp2C`, with FMA or without). The kernel takes `X > -1021`, so below `-1000` the program adds 128 to
   `X`, exactly, and takes it back at the end.
5. `1 + E` as a double-double (`fin_spec`), and the quotient with one correction by its remainder,
   which an FMA or Dekker's product gives exactly: one rounding of a value within `2^-58` of the exact one
   (`quo_spec`).
6. For `x < y` the quotient is of `Rh + Rl`, which is not small, and the power of two comes last. Where the
   result is subnormal that product rounds a second time, and the two roundings together still stay
   within one ulp (`scale_round`).
