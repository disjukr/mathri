# `mathri_xlog1py_*`: binary64 `xlog1py`

`xlog1py(x, y) = x·log(1 + y)`, with the special inputs of [`xlog1pyf`](xlog1pyf.md). There is no `_cr` and no `_in`, for want
of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlog1py_p0` | [-π/2, π/2] × (-1, π/2] | 118 / 97.6<br>(118 / 97.6) | 304 / 307<br>(302 / 305) | 300 / 303<br>(303 / 306) | 301 / 304<br>(300 / 304) |
| | All (log-uniform) | 75.7 / 52.2<br>(75.8 / 52.7) | 174 / 176<br>(172 / 174) | 171 / 174<br>(173 / 175) | 171 / 174<br>(172 / 174) |
| `mathri_xlog1py_p0_x2` | [-π/2, π/2] × (-1, π/2] | 135 / 62.7<br>(135 / 62.8) | 306 / 152<br>(301 / 151) | 303 / 150<br>(301 / 151) | 304 / 150<br>(304 / 150) |
| | All (log-uniform) | 152 / 47.9<br>(151 / 48.4) | 237 / 117<br>(231 / 116) | 232 / 116<br>(232 / 116) | 230 / 116<br>(231 / 116) |
| `mathri_xlog1py_p0_x4` | [-π/2, π/2] × (-1, π/2] | 207 / 51.4<br>(208 / 51.5) | 364 / 89.8<br>(364 / 89.1) | 364 / 88.9<br>(364 / 89.5) | 364 / 88.6<br>(364 / 88.9) |
| | All (log-uniform) | 241 / 54.1<br>(242 / 54.2) | 344 / 84.6<br>(344 / 83.8) | 344 / 83.2<br>(344 / 83.8) | 344 / 83.3<br>(344 / 83.6) |
| `mathri_xlog1py_p0_x8` | [-π/2, π/2] × (-1, π/2] | 359 / 43.7<br>(360 / 43.7) | 488 / 60.3<br>(488 / 60.0) | 490 / 60.0<br>(487 / 60.1) | 489 / 60.2<br>(490 / 60.2) |
| | All (log-uniform) | 435 / 53.2<br>(435 / 53.3) | 560 / 69.7<br>(559 / 69.4) | 559 / 69.2<br>(559 / 69.6) | 559 / 69.5<br>(559 / 69.3) |
| `mathri_xlog1py_p2` | [-π/2, π/2] × (-1, π/2] | 55.2 / 40.0<br>(70.6 / 52.1) | 179 / 180<br>(209 / 211) | 176 / 176<br>(208 / 210) | 177 / 176<br>(208 / 209) |
| | All (log-uniform) | 42.4 / 29.3<br>(49.1 / 33.6) | 136 / 137<br>(144 / 145) | 133 / 134<br>(144 / 145) | 134 / 134<br>(144 / 145) |
| `mathri_xlog1py_p2_x2` | [-π/2, π/2] × (-1, π/2] | 104 / 34.1<br>(130 / 46.6) | 211 / 104<br>(240 / 119) | 205 / 102<br>(240 / 119) | 209 / 104<br>(240 / 119) |
| | All (log-uniform) | 86.9 / 25.1<br>(96.8 / 30.2) | 175 / 86.2<br>(180 / 90.1) | 168 / 84.0<br>(181 / 90.0) | 171 / 85.7<br>(180 / 89.9) |
| `mathri_xlog1py_p2_x4` | [-π/2, π/2] × (-1, π/2] | 143 / 29.9<br>(199 / 44.0) | 261 / 64.2<br>(318 / 77.3) | 260 / 62.7<br>(318 / 77.5) | 261 / 63.2<br>(318 / 77.1) |
| | All (log-uniform) | 110 / 20.2<br>(132 / 26.6) | 216 / 53.0<br>(243 / 58.3) | 216 / 51.9<br>(243 / 58.6) | 216 / 52.1<br>(242 / 58.2) |
| `mathri_xlog1py_p2_x8` | [-π/2, π/2] × (-1, π/2] | 234 / 27.2<br>(347 / 41.0) | 362 / 44.8<br>(478 / 59.1) | 361 / 44.4<br>(479 / 59.1) | 362 / 44.5<br>(478 / 59.2) |
| | All (log-uniform) | 176 / 19.8<br>(243 / 28.0) | 302 / 37.2<br>(365 / 44.9) | 301 / 36.8<br>(365 / 45.0) | 300 / 36.9<br>(365 / 45.1) |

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

There is no FMA in it (the exact products are Dekker's), so both builds run the same program.

## `mathri_xlog1py_p2`

Within 4 ulp, with no axiom, or an infinity where the largest finite value is within 4 ulp or passed
(`Mathri/Special/Xlog1py/F64/P2/Spec.lean`; the program and its shell are shared, `Mathri/Special/F64/XLogFn.lean`, proof
`XLogSpec.lean`):

    L = log1p(y)                             the body of `mathri_log1p_p0`, within one ulp
    P = |x|·|L|, with the sign of x·L

The error is at most 2 ulp of the result from `L`, one from the product, and half of one in the
subnormal range. An overflow of the product is the infinity asked for. Without FMA it runs the FMA-free
variant of `mathri_log1p_p0`.

`L` is `y` itself for `|y| < 2^-54`, within `2^-53` relative: one ulp of a subnormal `log1p(y)` times a large
`x` would be too much. Elsewhere the ulp of `L` is at most `2^-52` of it (`log1p_ge`).
