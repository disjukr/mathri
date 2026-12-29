# `mathri_sec_*`: binary64 `sec`

`sec` shares its program and proof with `cot`: see [cot.md](cot.md). Outside round-to-nearest, `mathri_sec_p0` runs a program of the caller's mode, within an ulp with no axiom: `1/(h + l)` for the double-double of `cos` ([`Mathri/Special/Sec/F64/AnyMode/`](../Mathri/Special/Sec/F64/AnyMode/)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_sec` | [-π/2, π/2] | 82.7 / 18.3 | 82.7 / 18.3 | 82.7 / 18.3 | 82.7 / 18.2 |
| | All (log-uniform) | 74.0 / 24.3 | 74.0 / 24.2 | 74.0 / 24.2 | 74.0 / 24.2 |
| `mathri_sec_p0` | [-π/2, π/2] | 86.1 / 17.9<br>(86.1 / 18.0) | 119 / 24.2<br>(119 / 24.1) | 119 / 24.1<br>(119 / 24.2) | 119 / 24.2<br>(119 / 24.2) |
| | All (log-uniform) | 73.4 / 28.5<br>(74.2 / 28.6) | 84.1 / 30.3<br>(85.0 / 30.2) | 84.5 / 30.3<br>(85.2 / 30.3) | 84.7 / 30.3<br>(85.0 / 30.2) |
| `mathri_sec_p0_x2` | [-π/2, π/2] | 84.1 / 12.5<br>(84.1 / 12.5) | 110 / 17.3<br>(110 / 17.4) | 110 / 17.4<br>(110 / 17.3) | 110 / 17.4<br>(110 / 17.4) |
| | All (log-uniform) | 135 / 33.1<br>(135 / 33.1) | 158 / 36.7<br>(158 / 36.8) | 159 / 36.8<br>(158 / 36.7) | 159 / 36.7<br>(158 / 36.7) |
| `mathri_sec_p0_x4` | [-π/2, π/2] | 114 / 13.2<br>(114 / 13.4) | 159 / 18.3<br>(159 / 18.4) | 159 / 18.4<br>(159 / 18.5) | 159 / 18.4<br>(159 / 18.4) |
| | All (log-uniform) | 215 / 36.7<br>(215 / 36.5) | 248 / 42.0<br>(248 / 42.1) | 248 / 42.1<br>(248 / 42.4) | 248 / 42.0<br>(248 / 42.1) |
| `mathri_sec_p0_x8` | [-π/2, π/2] | 134 / 12.1<br>(134 / 12.1) | 183 / 16.4<br>(183 / 16.4) | 183 / 16.5<br>(183 / 16.5) | 183 / 16.4<br>(183 / 16.3) |
| | All (log-uniform) | 314 / 32.9<br>(314 / 33.0) | 355 / 36.5<br>(355 / 36.3) | 355 / 36.5<br>(355 / 36.7) | 355 / 36.6<br>(355 / 36.6) |
