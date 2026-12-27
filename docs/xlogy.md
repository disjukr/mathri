# `mathri_xlogy_*`: binary64 `xlogy`

`xlogy(x, y) = x·log(y)`, with the special inputs of [`xlogyf`](xlogyf.md). There is no `_cr` and no `_in`, for want
of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlogy_p0` | [-π/2, π/2] × (0, π/2] | 117 / 96.7<br>(117 / 96.9) | 301 / 302<br>(299 / 301) | 298 / 299<br>(300 / 302) | 298 / 299<br>(299 / 300) |
| | All (log-uniform) | 144 / 123<br>(144 / 123) | 309 / 309<br>(304 / 306) | 304 / 306<br>(304 / 306) | 305 / 307<br>(305 / 306) |
| `mathri_xlogy_p0_x2` | [-π/2, π/2] × (0, π/2] | 133 / 61.7<br>(133 / 61.7) | 297 / 148<br>(296 / 147) | 295 / 146<br>(295 / 147) | 297 / 147<br>(295 / 146) |
| | All (log-uniform) | 153 / 69.5<br>(153 / 69.6) | 304 / 150<br>(301 / 149) | 300 / 149<br>(301 / 149) | 300 / 149<br>(302 / 150) |
| `mathri_xlogy_p0_x4` | [-π/2, π/2] × (0, π/2] | 203 / 50.4<br>(203 / 50.5) | 351 / 86.4<br>(352 / 85.9) | 350 / 85.9<br>(352 / 85.6) | 352 / 86.0<br>(352 / 85.7) |
| | All (log-uniform) | 234 / 58.3<br>(234 / 58.3) | 372 / 91.4<br>(372 / 90.4) | 370 / 90.0<br>(371 / 90.5) | 371 / 90.4<br>(371 / 90.4) |
| `mathri_xlogy_p0_x8` | [-π/2, π/2] × (0, π/2] | 356 / 43.1<br>(356 / 43.1) | 489 / 60.2<br>(484 / 59.7) | 487 / 60.0<br>(485 / 60.0) | 487 / 60.1<br>(484 / 59.6) |
| | All (log-uniform) | 403 / 49.4<br>(404 / 49.4) | 538 / 66.9<br>(536 / 66.5) | 536 / 66.5<br>(536 / 66.6) | 536 / 66.6<br>(536 / 66.5) |
| `mathri_xlogy_p2` | [-π/2, π/2] × (0, π/2] | 45.0 / 25.8<br>(50.2 / 30.8) | 155 / 158<br>(169 / 169) | 153 / 154<br>(170 / 170) | 154 / 155<br>(169 / 169) |
| | All (log-uniform) | 44.8 / 25.7<br>(50.4 / 30.8) | 155 / 158<br>(169 / 170) | 154 / 154<br>(169 / 170) | 153 / 155<br>(169 / 169) |
| `mathri_xlogy_p2_x2` | [-π/2, π/2] × (0, π/2] | 51.8 / 17.9<br>(57.2 / 21.7) | 182 / 89.7<br>(189 / 93.5) | 177 / 88.8<br>(189 / 93.4) | 177 / 88.8<br>(188 / 93.2) |
| | All (log-uniform) | 51.6 / 17.8<br>(56.9 / 21.5) | 183 / 90.1<br>(188 / 93.3) | 178 / 88.4<br>(188 / 93.4) | 178 / 88.8<br>(188 / 93.2) |
| `mathri_xlogy_p2_x4` | [-π/2, π/2] × (0, π/2] | 75.0 / 15.6<br>(86.0 / 18.6) | 210 / 51.0<br>(220 / 52.9) | 209 / 50.0<br>(222 / 52.9) | 209 / 50.0<br>(222 / 52.7) |
| | All (log-uniform) | 75.0 / 15.6<br>(86.0 / 18.6) | 211 / 51.4<br>(221 / 53.0) | 210 / 49.8<br>(221 / 53.0) | 210 / 50.0<br>(221 / 52.8) |
| `mathri_xlogy_p2_x8` | [-π/2, π/2] × (0, π/2] | 125 / 13.5<br>(146 / 16.2) | 252 / 30.5<br>(275 / 33.3) | 253 / 30.4<br>(274 / 33.3) | 252 / 30.3<br>(274 / 33.2) |
| | All (log-uniform) | 124 / 13.5<br>(147 / 16.2) | 252 / 30.5<br>(274 / 33.2) | 252 / 30.4<br>(274 / 33.4) | 252 / 30.3<br>(274 / 33.3) |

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

There is no FMA in it (the exact products are Dekker's), so both builds run the same program.

## `mathri_xlogy_p2`

Within 4 ulp, with no axiom, or an infinity where the largest finite value is within 4 ulp or passed
(`Mathri/Special/Xlogy/F64/P2/Spec.lean`; the program and its shell are shared, `Mathri/Special/F64/XLogFn.lean`, proof
`XLogSpec.lean`):

    L = log(y)                             the body of `mathri_log_p0`, within one ulp
    P = |x|·|L|, with the sign of x·L

The error is at most 2 ulp of the result from `L`, one from the product, and half of one in the
subnormal range. An overflow of the product is the infinity asked for. Without FMA it runs the FMA-free
variant of `mathri_log_p0`.

`L` is exactly 0 at `y = 1`, where one ulp of 0 times a large `x` would be too much. Elsewhere
`|log(y)| ≥ 2^-60` on binary64, so the ulp of `L` is at most `2^-52` of it (`log_ge`).
