# `mathri_csc_*`: binary64 `csc`

`csc` shares its program and proof with `cot`: see [cot.md](cot.md). Outside round-to-nearest, `mathri_csc_p0` runs a program of the caller's mode, within an ulp with no axiom: `1/(h + l)` for the double-double of `sin`, `1/x` for tiny `x` ([`Mathri/Special/Csc/F64/AnyMode/`](../Mathri/Special/Csc/F64/AnyMode/)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_csc` | [-π/2, π/2] | 83.8 / 18.3 | 84.0 / 18.4 | 84.4 / 18.4 | 83.9 / 18.4 |
| | All (log-uniform) | 75.3 / 24.2 | 75.3 / 24.3 | 75.3 / 24.3 | 75.3 / 24.2 |
| `mathri_csc_p0` | [-π/2, π/2] | 85.3 / 17.6<br>(85.3 / 17.6) | 120 / 24.1<br>(119 / 24.1) | 120 / 24.1<br>(119 / 24.1) | 120 / 24.1<br>(119 / 24.1) |
| | All (log-uniform) | 90.1 / 25.3<br>(90.1 / 25.3) | 129 / 28.4<br>(129 / 28.4) | 129 / 28.3<br>(129 / 28.4) | 129 / 28.4<br>(128 / 28.5) |
| `mathri_csc_p0_x2` | [-π/2, π/2] | 82.2 / 13.0<br>(82.4 / 13.1) | 110 / 17.2<br>(110 / 17.2) | 110 / 17.2<br>(110 / 17.2) | 110 / 17.2<br>(110 / 17.2) |
| | All (log-uniform) | 145 / 36.4<br>(146 / 36.6) | 175 / 41.2<br>(175 / 41.1) | 175 / 41.1<br>(175 / 41.1) | 175 / 41.1<br>(175 / 41.1) |
| `mathri_csc_p0_x4` | [-π/2, π/2] | 112 / 12.6<br>(112 / 12.5) | 158 / 17.9<br>(158 / 18.0) | 158 / 18.0<br>(158 / 17.9) | 158 / 18.0<br>(158 / 18.0) |
| | All (log-uniform) | 222 / 37.7<br>(222 / 37.7) | 262 / 44.9<br>(262 / 44.8) | 262 / 45.0<br>(262 / 44.8) | 262 / 45.0<br>(262 / 44.7) |
| `mathri_csc_p0_x8` | [-π/2, π/2] | 135 / 11.4<br>(136 / 11.4) | 196 / 16.3<br>(197 / 16.2) | 196 / 16.2<br>(196 / 16.2) | 196 / 16.2<br>(197 / 16.2) |
| | All (log-uniform) | 317 / 33.3<br>(317 / 33.2) | 397 / 39.9<br>(388 / 39.1) | 397 / 40.0<br>(388 / 39.2) | 397 / 39.9<br>(388 / 39.2) |
