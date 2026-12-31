# `mathri_xlog1py_*`: binary64 `xlog1py`

`xlog1py(x, y) = x·log(1 + y)`, with the special inputs of [`xlog1pyf`](xlog1pyf.md). There is no `_cr` and no `_in`, for want
of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlog1py_p0` | [-π/2, π/2] × (-1, π/2] | 118 / 97.3<br>(118 / 97.3) | 303 / 303<br>(302 / 303) | 302 / 302<br>(302 / 303) | 302 / 302<br>(302 / 303) |
| | All (log-uniform) | 75.0 / 51.5<br>(74.9 / 51.7) | 172 / 172<br>(170 / 171) | 171 / 171<br>(170 / 171) | 170 / 171<br>(170 / 171) |
| `mathri_xlog1py_p0_x2` | [-π/2, π/2] × (-1, π/2] | 135 / 62.3<br>(135 / 62.4) | 301 / 150<br>(299 / 149) | 299 / 149<br>(298 / 149) | 300 / 149<br>(298 / 149) |
| | All (log-uniform) | 153 / 48.5<br>(152 / 48.6) | 239 / 119<br>(236 / 118) | 236 / 117<br>(236 / 118) | 235 / 117<br>(236 / 118) |
| `mathri_xlog1py_p0_x4` | [-π/2, π/2] × (-1, π/2] | 205 / 50.0<br>(205 / 50.0) | 362 / 89.0<br>(361 / 87.7) | 361 / 88.0<br>(361 / 87.6) | 359 / 87.2<br>(361 / 87.6) |
| | All (log-uniform) | 239 / 53.4<br>(239 / 53.6) | 343 / 84.4<br>(343 / 83.3) | 343 / 83.5<br>(343 / 83.1) | 344 / 83.2<br>(343 / 83.1) |
| `mathri_xlog1py_p0_x8` | [-π/2, π/2] × (-1, π/2] | 351 / 43.0<br>(358 / 43.9) | 476 / 58.8<br>(489 / 60.1) | 475 / 58.5<br>(489 / 59.9) | 474 / 58.5<br>(490 / 60.0) |
| | All (log-uniform) | 423 / 51.5<br>(427 / 52.1) | 549 / 68.3<br>(550 / 68.2) | 549 / 68.1<br>(550 / 68.1) | 549 / 68.1<br>(550 / 68.1) |
| `mathri_xlog1py_p2` | [-π/2, π/2] × (-1, π/2] | 55.9 / 40.0<br>(70.9 / 51.6) | 179 / 179<br>(210 / 210) | 177 / 178<br>(209 / 210) | 176 / 178<br>(209 / 210) |
| | All (log-uniform) | 42.3 / 29.8<br>(50.0 / 33.6) | 135 / 134<br>(144 / 144) | 133 / 134<br>(144 / 144) | 133 / 134<br>(144 / 144) |
| `mathri_xlog1py_p2_x2` | [-π/2, π/2] × (-1, π/2] | 107 / 35.1<br>(134 / 47.6) | 214 / 109<br>(246 / 124) | 212 / 107<br>(246 / 124) | 210 / 107<br>(246 / 123) |
| | All (log-uniform) | 87.7 / 26.1<br>(101 / 30.8) | 177 / 87.9<br>(185 / 92.5) | 174 / 87.0<br>(185 / 92.0) | 173 / 86.3<br>(185 / 92.4) |
| `mathri_xlog1py_p2_x4` | [-π/2, π/2] × (-1, π/2] | 139 / 29.3<br>(194 / 42.7) | 260 / 64.0<br>(319 / 77.1) | 260 / 63.0<br>(319 / 77.1) | 260 / 62.5<br>(319 / 77.0) |
| | All (log-uniform) | 110 / 20.1<br>(131 / 26.2) | 217 / 53.1<br>(244 / 58.5) | 216 / 52.2<br>(244 / 58.1) | 216 / 51.7<br>(244 / 58.2) |
| `mathri_xlog1py_p2_x8` | [-π/2, π/2] × (-1, π/2] | 223 / 26.3<br>(329 / 39.9) | 355 / 43.8<br>(458 / 56.6) | 355 / 43.5<br>(458 / 56.5) | 354 / 43.4<br>(458 / 56.5) |
| | All (log-uniform) | 169 / 18.9<br>(226 / 26.2) | 296 / 36.4<br>(352 / 43.4) | 296 / 36.0<br>(353 / 43.4) | 295 / 36.0<br>(353 / 43.4) |

## `mathri_xlog1py_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or passed
(`Mathri/Special/Xlog1py/F64/P0/Gen.lean`; the kernel is shared, `Mathri/Special/F64/XLogDd.lean`, `XLogDdArg.lean`,
`XLogDdFn.lean`, proofs there and in `XLogDdSpec.lean`, `XLogDdLog.lean`). It writes the logarithm as
`log(1 + t)`, `t = y`:

    |t| < 2^-58:           x·t, rounded once
    2^-58 ≤ |t| < 2^-30:   (h, l) = (t, t²·(t/3 - 1/2))
    else:                  (h, l) = log 2·log2, by the double-double kernel of the binary64 log2
    x' = x·2^∓600 for |x| ≥ 2^400 or |x| < 2^-400
    P + e = x'·h exactly;  R = P + (e + x'·l)
    the result is R·2^±600

`(h, l)` is the logarithm within `2^-61` relative, so `R` rounds a value within `2^-59` relative of the
result: within one ulp. The scaling back is exact, or rounds once more in the subnormal range, where
one ulp still holds (`round_scaled`); its overflow is the infinity asked for. `1 + y` is taken as an
exact sum of two binary64, and as `y` from `2^100` on.

With FMA and without, the program is the same but for the kernel of `log2` and the exact products, by an
FMA or Dekker's (`Mathri.F64.FmaChoice`).

## `mathri_xlog1py_p2`

Within 4 ulp, with no axiom, or an infinity where the largest finite value is within 4 ulp or passed
(`Mathri/Special/Xlog1py/F64/P2/Spec.lean`; the program and its shell are shared, `Mathri/Special/F64/XLogFn.lean`, proof
`XLogSpec.lean`):

    L = log1p(y)                             the body of `mathri_log1p_p0`, within one ulp
    P = |x|·|L|, with the sign of x·L

The error is at most 2 ulp of the result from `L`, one from the product, and half of one in the
subnormal range. An overflow of the product is the infinity asked for. Without FMA it runs the FMA-free
variant of `mathri_log1p_p0`.

Outside round-to-nearest a program of the caller's mode runs, within 4 ulp too (`Mathri/Special/Xlog1py/F64/AnyMode.lean`,
`Mathri/Special/F64/XLogAny.lean`): the same two steps, with a `log1p` of that mode within one ulp. From `|x| = 2^1000`
up it gives way to the program of round-to-nearest, which the guard runs with the mode set.

`L` is `y` itself for `|y| < 2^-54`, within `2^-53` relative: one ulp of a subnormal `log1p(y)` times a large
`x` would be too much. Elsewhere the ulp of `L` is at most `2^-52` of it (`log1p_ge`).
