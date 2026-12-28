# `mathri_csc_*`: binary64 `csc`

`csc` shares its program and proof with `cot`: see [cot.md](cot.md). Outside round-to-nearest, `mathri_csc_p0` runs a program of the caller's mode, within an ulp with no axiom: `1/(h + l)` for the double-double of `sin`, `1/x` for tiny `x` ([`Mathri/Special/Csc/F64/AnyMode/`](../Mathri/Special/Csc/F64/AnyMode/)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_csc` | [-π/2, π/2] | 83.8 / 18.3 | 84.0 / 18.4 | 84.4 / 18.4 | 83.9 / 18.4 |
| | All (log-uniform) | 75.3 / 24.2 | 75.3 / 24.3 | 75.3 / 24.3 | 75.3 / 24.2 |
| `mathri_csc_p0` | [-π/2, π/2] | 84.5 / 17.7<br>(85.1 / 17.6) | 119 / 23.8<br>(119 / 23.8) | 119 / 23.8<br>(119 / 23.8) | 119 / 23.8<br>(119 / 23.9) |
| | All (log-uniform) | 94.9 / 29.1<br>(95.0 / 29.1) | 131 / 31.9<br>(131 / 32.0) | 132 / 31.9<br>(131 / 32.0) | 131 / 31.9<br>(131 / 31.9) |
| `mathri_csc_p0_x2` | [-π/2, π/2] | 85.2 / 13.7<br>(85.1 / 13.8) | 111 / 18.0<br>(111 / 17.9) | 111 / 18.0<br>(111 / 18.0) | 111 / 17.9<br>(111 / 17.9) |
| | All (log-uniform) | 144 / 36.8<br>(145 / 36.8) | 174 / 41.6<br>(175 / 41.7) | 174 / 41.6<br>(175 / 41.6) | 174 / 41.5<br>(175 / 41.7) |
| `mathri_csc_p0_x4` | [-π/2, π/2] | 116 / 13.8<br>(116 / 13.8) | 162 / 19.1<br>(162 / 19.1) | 162 / 19.1<br>(162 / 19.1) | 162 / 19.1<br>(162 / 19.1) |
| | All (log-uniform) | 216 / 37.9<br>(214 / 38.1) | 264 / 46.1<br>(264 / 46.0) | 264 / 45.9<br>(264 / 46.3) | 264 / 45.8<br>(264 / 46.4) |
| `mathri_csc_p0_x8` | [-π/2, π/2] | 142 / 13.5<br>(142 / 13.5) | 199 / 17.9<br>(199 / 17.7) | 199 / 17.9<br>(199 / 17.8) | 199 / 18.0<br>(199 / 17.8) |
| | All (log-uniform) | 329 / 35.2<br>(329 / 35.1) | 400 / 41.4<br>(399 / 41.2) | 399 / 41.4<br>(399 / 41.2) | 399 / 41.2<br>(399 / 41.2) |
