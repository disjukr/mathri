# `mathri_xlog1py_*`: binary64 `xlog1py`

`xlog1py(x, y) = x·log(1 + y)`, with the special inputs of [`xlog1pyf`](xlog1pyf.md). There is no `_cr` and no `_in`, for want
of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlog1py_p0` | [-π/2, π/2] × (-1, π/2] | 119 / 97.9<br>(118 / 97.6) | 303 / 305<br>(302 / 305) | 302 / 304<br>(302 / 305) | 306 / 308<br>(303 / 306) |
| | All (log-uniform) | 76.3 / 53.2<br>(75.8 / 52.7) | 174 / 176<br>(172 / 175) | 172 / 175<br>(172 / 175) | 176 / 177<br>(173 / 176) |
| `mathri_xlog1py_p0_x2` | [-π/2, π/2] × (-1, π/2] | 135 / 62.8<br>(135 / 62.8) | 304 / 150<br>(305 / 151) | 302 / 150<br>(305 / 151) | 307 / 152<br>(306 / 151) |
| | All (log-uniform) | 151 / 48.2<br>(152 / 48.3) | 234 / 116<br>(234 / 116) | 230 / 115<br>(232 / 116) | 234 / 116<br>(236 / 117) |
| `mathri_xlog1py_p0_x4` | [-π/2, π/2] × (-1, π/2] | 208 / 51.5<br>(207 / 51.3) | 364 / 89.3<br>(364 / 89.0) | 364 / 88.8<br>(364 / 89.2) | 364 / 89.6<br>(364 / 89.4) |
| | All (log-uniform) | 242 / 54.4<br>(242 / 54.3) | 344 / 83.7<br>(344 / 83.7) | 344 / 83.4<br>(344 / 83.6) | 344 / 84.6<br>(344 / 84.0) |
| `mathri_xlog1py_p0_x8` | [-π/2, π/2] × (-1, π/2] | 359 / 43.7<br>(357 / 43.6) | 490 / 60.4<br>(489 / 60.3) | 489 / 59.9<br>(490 / 60.2) | 488 / 60.4<br>(489 / 60.4) |
| | All (log-uniform) | 435 / 53.4<br>(435 / 53.2) | 559 / 69.4<br>(557 / 69.5) | 558 / 69.4<br>(559 / 69.3) | 560 / 69.7<br>(559 / 69.5) |
| `mathri_xlog1py_p2` | [-π/2, π/2] × (-1, π/2] | 56.0 / 41.0<br>(70.6 / 52.0) | 178 / 178<br>(208 / 210) | 176 / 176<br>(208 / 210) | 179 / 180<br>(209 / 211) |
| | All (log-uniform) | 42.7 / 30.4<br>(49.1 / 33.7) | 135 / 135<br>(144 / 145) | 133 / 134<br>(144 / 145) | 137 / 137<br>(145 / 146) |
| `mathri_xlog1py_p2_x2` | [-π/2, π/2] × (-1, π/2] | 104 / 34.4<br>(130 / 46.6) | 208 / 103<br>(241 / 119) | 204 / 102<br>(240 / 119) | 210 / 103<br>(241 / 119) |
| | All (log-uniform) | 86.6 / 25.9<br>(96.7 / 30.5) | 170 / 84.7<br>(180 / 90.0) | 169 / 84.4<br>(180 / 90.0) | 172 / 85.2<br>(181 / 90.3) |
| `mathri_xlog1py_p2_x4` | [-π/2, π/2] × (-1, π/2] | 144 / 29.9<br>(198 / 44.0) | 261 / 63.6<br>(318 / 77.0) | 261 / 62.8<br>(318 / 76.9) | 261 / 64.4<br>(319 / 77.5) |
| | All (log-uniform) | 110 / 20.5<br>(132 / 26.7) | 216 / 52.5<br>(243 / 58.5) | 216 / 52.1<br>(244 / 58.4) | 216 / 53.2<br>(243 / 58.9) |
| `mathri_xlog1py_p2_x8` | [-π/2, π/2] × (-1, π/2] | 234 / 27.2<br>(346 / 40.9) | 362 / 44.6<br>(477 / 59.1) | 360 / 44.1<br>(478 / 59.0) | 364 / 45.0<br>(478 / 59.2) |
| | All (log-uniform) | 176 / 19.8<br>(242 / 27.9) | 301 / 36.8<br>(365 / 45.0) | 300 / 36.7<br>(365 / 45.1) | 303 / 37.0<br>(365 / 45.1) |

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
