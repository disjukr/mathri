# `mathri_xlogy_*`: binary64 `xlogy`

`xlogy(x, y) = x·log(y)`, with the special inputs of [`xlogyf`](xlogyf.md). There is no `_cr` and no `_in`, for want
of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlogy_p0` | [-π/2, π/2] × (0, π/2] | 117 / 97.2<br>(117 / 96.9) | 299 / 300<br>(300 / 302) | 298 / 299<br>(299 / 300) | 302 / 303<br>(301 / 303) |
| | All (log-uniform) | 145 / 124<br>(145 / 124) | 305 / 307<br>(305 / 306) | 303 / 305<br>(305 / 306) | 307 / 309<br>(306 / 307) |
| `mathri_xlogy_p0_x2` | [-π/2, π/2] × (0, π/2] | 133 / 62.2<br>(133 / 61.7) | 296 / 147<br>(296 / 147) | 295 / 146<br>(295 / 147) | 298 / 148<br>(296 / 147) |
| | All (log-uniform) | 153 / 70.0<br>(153 / 69.8) | 302 / 150<br>(304 / 150) | 299 / 149<br>(302 / 149) | 302 / 150<br>(302 / 150) |
| `mathri_xlogy_p0_x4` | [-π/2, π/2] × (0, π/2] | 203 / 50.5<br>(203 / 50.5) | 353 / 86.2<br>(354 / 86.3) | 353 / 85.8<br>(354 / 86.2) | 355 / 86.5<br>(354 / 86.5) |
| | All (log-uniform) | 234 / 58.4<br>(234 / 58.2) | 371 / 90.9<br>(372 / 90.9) | 372 / 90.4<br>(370 / 90.7) | 371 / 91.5<br>(371 / 90.9) |
| `mathri_xlogy_p0_x8` | [-π/2, π/2] × (0, π/2] | 356 / 43.1<br>(355 / 42.8) | 488 / 60.4<br>(486 / 60.0) | 488 / 60.1<br>(488 / 60.2) | 488 / 60.3<br>(488 / 60.1) |
| | All (log-uniform) | 404 / 49.1<br>(404 / 49.2) | 536 / 66.6<br>(539 / 66.8) | 536 / 66.5<br>(538 / 66.8) | 537 / 66.8<br>(537 / 66.9) |
| `mathri_xlogy_p2` | [-π/2, π/2] × (0, π/2] | 45.4 / 26.1<br>(50.3 / 30.8) | 154 / 156<br>(169 / 170) | 153 / 155<br>(169 / 170) | 154 / 158<br>(171 / 171) |
| | All (log-uniform) | 45.4 / 26.1<br>(50.4 / 30.8) | 154 / 156<br>(170 / 170) | 153 / 155<br>(169 / 170) | 155 / 158<br>(170 / 171) |
| `mathri_xlogy_p2_x2` | [-π/2, π/2] × (0, π/2] | 51.9 / 17.9<br>(57.3 / 21.7) | 180 / 89.1<br>(189 / 93.4) | 177 / 88.6<br>(189 / 93.3) | 184 / 90.0<br>(189 / 93.2) |
| | All (log-uniform) | 52.2 / 17.9<br>(57.2 / 21.7) | 180 / 89.2<br>(188 / 93.4) | 178 / 88.6<br>(187 / 93.2) | 183 / 89.8<br>(190 / 93.6) |
| `mathri_xlogy_p2_x4` | [-π/2, π/2] × (0, π/2] | 75.2 / 15.7<br>(86.0 / 18.6) | 210 / 50.6<br>(221 / 53.1) | 208 / 50.0<br>(221 / 53.0) | 210 / 50.9<br>(221 / 53.4) |
| | All (log-uniform) | 75.2 / 15.7<br>(86.2 / 18.6) | 211 / 50.5<br>(221 / 53.2) | 211 / 50.0<br>(221 / 53.0) | 211 / 50.9<br>(222 / 53.4) |
| `mathri_xlogy_p2_x8` | [-π/2, π/2] × (0, π/2] | 125 / 13.5<br>(147 / 16.3) | 252 / 30.4<br>(274 / 33.2) | 251 / 30.2<br>(273 / 33.2) | 254 / 30.6<br>(274 / 33.3) |
| | All (log-uniform) | 124 / 13.5<br>(147 / 16.1) | 253 / 30.4<br>(274 / 33.3) | 253 / 30.3<br>(274 / 33.1) | 252 / 30.5<br>(274 / 33.2) |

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
