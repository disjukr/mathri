# `mathri_xlogy_*`: binary64 `xlogy`

`xlogy(x, y) = x·log(y)`, with the special inputs of [`xlogyf`](xlogyf.md). There is no `_cr` and no `_in`, for want
of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlogy_p0` | [-π/2, π/2] × (0, π/2] | 118 / 96.8<br>(117 / 96.4) | 304 / 304<br>(300 / 300) | 302 / 302<br>(297 / 297) | 300 / 301<br>(299 / 300) |
| | All (log-uniform) | 146 / 124<br>(146 / 124) | 308 / 308<br>(306 / 307) | 307 / 308<br>(306 / 307) | 306 / 306<br>(306 / 307) |
| `mathri_xlogy_p0_x2` | [-π/2, π/2] × (0, π/2] | 131 / 61.9<br>(131 / 61.9) | 306 / 153<br>(305 / 152) | 304 / 152<br>(304 / 152) | 303 / 152<br>(304 / 152) |
| | All (log-uniform) | 154 / 70.5<br>(155 / 70.6) | 314 / 156<br>(310 / 154) | 311 / 155<br>(309 / 154) | 310 / 154<br>(310 / 154) |
| `mathri_xlogy_p0_x4` | [-π/2, π/2] × (0, π/2] | 201 / 50.1<br>(201 / 50.0) | 349 / 86.0<br>(351 / 85.0) | 348 / 85.1<br>(351 / 85.0) | 348 / 84.7<br>(351 / 85.0) |
| | All (log-uniform) | 233 / 57.9<br>(234 / 58.0) | 368 / 90.4<br>(370 / 89.7) | 368 / 89.4<br>(370 / 89.5) | 367 / 89.3<br>(370 / 89.5) |
| `mathri_xlogy_p0_x8` | [-π/2, π/2] × (0, π/2] | 347 / 42.4<br>(347 / 42.3) | 475 / 58.6<br>(474 / 58.2) | 475 / 58.3<br>(475 / 58.1) | 476 / 58.2<br>(475 / 58.0) |
| | All (log-uniform) | 391 / 48.0<br>(391 / 48.0) | 518 / 64.1<br>(518 / 63.9) | 518 / 64.1<br>(518 / 63.9) | 518 / 63.7<br>(518 / 63.7) |
| `mathri_xlogy_p2` | [-π/2, π/2] × (0, π/2] | 44.5 / 26.0<br>(51.1 / 31.4) | 155 / 153<br>(172 / 171) | 154 / 153<br>(171 / 171) | 152 / 153<br>(171 / 171) |
| | All (log-uniform) | 44.5 / 25.9<br>(51.1 / 31.5) | 155 / 153<br>(172 / 171) | 154 / 153<br>(171 / 171) | 153 / 153<br>(171 / 171) |
| `mathri_xlogy_p2_x2` | [-π/2, π/2] × (0, π/2] | 52.2 / 18.2<br>(57.5 / 22.0) | 184 / 91.7<br>(186 / 94.9) | 180 / 90.2<br>(186 / 94.6) | 178 / 89.8<br>(186 / 94.7) |
| | All (log-uniform) | 52.1 / 18.1<br>(57.5 / 22.0) | 184 / 91.9<br>(187 / 94.8) | 180 / 90.2<br>(186 / 94.6) | 178 / 89.5<br>(186 / 94.6) |
| `mathri_xlogy_p2_x4` | [-π/2, π/2] × (0, π/2] | 75.0 / 15.3<br>(86.5 / 18.9) | 207 / 50.6<br>(228 / 54.5) | 206 / 49.7<br>(228 / 54.5) | 206 / 49.4<br>(228 / 54.5) |
| | All (log-uniform) | 74.7 / 15.2<br>(86.5 / 18.9) | 206 / 50.6<br>(228 / 54.5) | 206 / 49.7<br>(228 / 54.4) | 206 / 49.4<br>(228 / 54.4) |
| `mathri_xlogy_p2_x8` | [-π/2, π/2] × (0, π/2] | 118 / 13.0<br>(136 / 15.4) | 246 / 30.3<br>(257 / 31.4) | 244 / 30.0<br>(257 / 31.2) | 245 / 29.9<br>(257 / 31.3) |
| | All (log-uniform) | 117 / 13.0<br>(135 / 15.4) | 245 / 30.3<br>(258 / 31.3) | 245 / 30.1<br>(258 / 31.2) | 245 / 30.0<br>(257 / 31.3) |

## `mathri_xlogy_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or passed
(`Mathri/Special/Xlogy/F64/P0/Gen.lean`; the kernel is shared, `Mathri/Special/F64/XLogDd.lean`, `XLogDdArg.lean`,
`XLogDdFn.lean`, proofs there and in `XLogDdSpec.lean`, `XLogDdLog.lean`). It writes the logarithm as
`log(1 + t)`, `t = y - 1`, which is exact near 1:

    |t| < 2^-58:           x·t, rounded once
    2^-58 ≤ |t| < 2^-30:   (h, l) = (t, t²·(t/3 - 1/2))
    else:                  (h, l) = log 2·log2, by the double-double kernel of the binary64 log2
    x' = x·2^∓600 for |x| ≥ 2^400 or |x| < 2^-400
    P + e = x'·h exactly;  R = P + (e + x'·l)
    the result is R·2^±600

`(h, l)` is the logarithm within `2^-61` relative, so `R` rounds a value within `2^-59` relative of the
result: within one ulp. The scaling back is exact, or rounds once more in the subnormal range, where
one ulp still holds (`round_scaled`); its overflow is the infinity asked for. A subnormal `y` is
scaled by `2^52` first.

With FMA and without, the program is the same but for the kernel of `log2` and the exact products, by an
FMA or Dekker's (`Mathri.F64.FmaChoice`).

## `mathri_xlogy_p2`

Within 4 ulp, with no axiom, or an infinity where the largest finite value is within 4 ulp or passed
(`Mathri/Special/Xlogy/F64/P2/Spec.lean`; the program and its shell are shared, `Mathri/Special/F64/XLogFn.lean`, proof
`XLogSpec.lean`):

    L = log(y)                             the body of `mathri_log_p0`, within one ulp
    P = |x|·|L|, with the sign of x·L

The error is at most 2 ulp of the result from `L`, one from the product, and half of one in the
subnormal range. An overflow of the product is the infinity asked for. Without FMA it runs the FMA-free
variant of `mathri_log_p0`.

Outside round-to-nearest a program of the caller's mode runs, within 4 ulp too (`Mathri/Special/Xlogy/F64/AnyMode.lean`,
`Mathri/Special/F64/XLogAny.lean`): the same two steps, with a `log` of that mode within one ulp. From `|x| = 2^1000`
up it gives way to the program of round-to-nearest, which the guard runs with the mode set.

`L` is exactly 0 at `y = 1`, where one ulp of 0 times a large `x` would be too much. Elsewhere
`|log(y)| ≥ 2^-60` on binary64, so the ulp of `L` is at most `2^-52` of it (`log_ge`).
