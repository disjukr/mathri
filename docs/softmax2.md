# `mathri_softmax2_*`: binary64 `softmax2`

`softmax2(x, y) = e^x/(e^x + e^y)`, for every pair of finite inputs; the special inputs are those of
[`softmax2f`](softmax2f.md). There is no `_cr` and no `_in`, for want of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_softmax2_p0` | [-π/2, π/2]² | 159 / 67.4<br>(159 / 68.0) | 242 / 248<br>(240 / 243) | 240 / 244<br>(240 / 244) | 240 / 245<br>(240 / 245) |
| | All (log-uniform) | 55.6 / 27.2<br>(55.5 / 27.4) | 142 / 142<br>(140 / 139) | 139 / 138<br>(140 / 139) | 139 / 138<br>(140 / 139) |
| `mathri_softmax2_p0_x2` | [-π/2, π/2]² | 162 / 42.5<br>(162 / 42.5) | 253 / 127<br>(251 / 126) | 251 / 126<br>(248 / 126) | 250 / 126<br>(250 / 126) |
| | All (log-uniform) | 96.5 / 27.1<br>(96.4 / 26.9) | 186 / 91.5<br>(183 / 90.8) | 180 / 90.4<br>(182 / 90.8) | 183 / 90.6<br>(181 / 90.7) |
| `mathri_softmax2_p0_x4` | [-π/2, π/2]² | 211 / 37.9<br>(211 / 37.9) | 308 / 76.9<br>(308 / 75.5) | 307 / 75.2<br>(307 / 75.5) | 307 / 75.4<br>(308 / 75.5) |
| | All (log-uniform) | 165 / 29.7<br>(165 / 29.8) | 262 / 64.3<br>(261 / 63.2) | 261 / 63.1<br>(262 / 63.7) | 261 / 63.3<br>(261 / 63.3) |
| `mathri_softmax2_p0_x8` | [-π/2, π/2]² | 314 / 34.0<br>(314 / 34.1) | 423 / 52.3<br>(422 / 51.8) | 423 / 51.9<br>(423 / 51.8) | 422 / 51.7<br>(422 / 51.8) |
| | All (log-uniform) | 286 / 30.6<br>(286 / 30.5) | 396 / 48.9<br>(395 / 48.5) | 396 / 48.3<br>(395 / 48.6) | 396 / 48.4<br>(395 / 48.5) |

## `mathri_softmax2_p0`

Within one ulp, with no axiom (`Mathri/Special/Softmax2/F64/P0/Fn.lean`, proof `Spec.lean`). It uses no FMA, so both
builds run the same program. With `M = max(x, y)`, `m = min(x, y)`, `D = m - M ≤ 0` and `E = e^D`, the
result is `1/(1 + E)` for `x ≥ y` and `E/(1 + E)` for `x < y`:

1. For `D` around `-750` and below the result is `1` or `+0`. The test is on `m/4 - M/4`, as `m - M` can
   overflow.
2. `D` is the exact sum `dh + dl` of a 2Sum; beyond `±2^60` the difference is exact by itself
   (`diff_spec`).
3. `X = D/log 2` as a double-double, within `2^-90` (`xpart_spec`); for `D ≥ -2^-70`, `X = 0`.
4. `2^X = (Rh + Rl)·2^K` within `2^-93` relative, by the FMA-free double-double kernel of the binary64
   `exp2` (`Mathri.Exp2.ddExp2N`). The kernel takes `X > -1021`, so below `-1000` the program adds 128 to
   `X`, exactly, and takes it back at the end.
5. `1 + E` as a double-double (`fin_spec`), and the quotient with one correction by its remainder,
   which Dekker's product gives exactly: one rounding of a value within `2^-58` of the exact one
   (`quo_spec`).
6. For `x < y` the quotient is of `Rh + Rl`, which is not small, and the power of two comes last. Where the
   result is subnormal that product rounds a second time, and the two roundings together still stay
   within one ulp (`scale_round`).
