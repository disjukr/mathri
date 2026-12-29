# `mathri_csc_*`: binary64 `csc`

`csc` shares its program and proof with `cot`: see [cot.md](cot.md). Outside round-to-nearest, `mathri_csc_p0` runs a program of the caller's mode, within an ulp with no axiom: `1/(h + l)` for the double-double of `sin`, `1/x` for tiny `x` ([`Mathri/Special/Csc/F64/AnyMode/`](../Mathri/Special/Csc/F64/AnyMode/)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_csc` | [-π/2, π/2] | 83.8 / 18.3 | 84.0 / 18.4 | 84.4 / 18.4 | 83.9 / 18.4 |
| | All (log-uniform) | 75.3 / 24.2 | 75.3 / 24.3 | 75.3 / 24.3 | 75.3 / 24.2 |
| `mathri_csc_p0` | [-π/2, π/2] | 85.3 / 17.4<br>(85.5 / 17.5) | 119 / 24.1<br>(119 / 24.1) | 119 / 24.2<br>(119 / 24.1) | 119 / 24.1<br>(119 / 24.2) |
| | All (log-uniform) | 94.0 / 29.1<br>(93.9 / 29.0) | 132 / 31.6<br>(132 / 31.7) | 132 / 31.6<br>(132 / 31.7) | 132 / 31.6<br>(132 / 31.8) |
| `mathri_csc_p0_x2` | [-π/2, π/2] | 83.0 / 12.9<br>(82.8 / 13.1) | 110 / 17.1<br>(110 / 17.2) | 110 / 17.2<br>(110 / 17.2) | 110 / 17.1<br>(110 / 17.2) |
| | All (log-uniform) | 145 / 36.3<br>(145 / 36.3) | 175 / 40.9<br>(175 / 41.1) | 175 / 41.0<br>(175 / 41.0) | 175 / 41.0<br>(175 / 41.0) |
| `mathri_csc_p0_x4` | [-π/2, π/2] | 112 / 13.0<br>(112 / 12.9) | 159 / 18.5<br>(159 / 18.5) | 159 / 18.5<br>(159 / 18.5) | 159 / 18.5<br>(159 / 18.5) |
| | All (log-uniform) | 219 / 38.0<br>(219 / 38.0) | 262 / 46.2<br>(262 / 46.4) | 262 / 46.2<br>(262 / 46.0) | 262 / 46.0<br>(262 / 46.2) |
| `mathri_csc_p0_x8` | [-π/2, π/2] | 135 / 12.1<br>(135 / 12.1) | 194 / 16.7<br>(195 / 16.7) | 194 / 16.7<br>(195 / 16.7) | 194 / 16.8<br>(194 / 16.6) |
| | All (log-uniform) | 319 / 33.7<br>(319 / 33.6) | 389 / 40.1<br>(390 / 39.9) | 389 / 40.0<br>(390 / 39.9) | 389 / 40.0<br>(390 / 40.1) |
