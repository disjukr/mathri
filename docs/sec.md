# `mathri_sec_*`: binary64 `sec`

`sec` shares its program and proof with `cot`: see [cot.md](cot.md). Outside round-to-nearest, `mathri_sec_p0` runs a program of the caller's mode, within an ulp with no axiom: `1/(h + l)` for the double-double of `cos` ([`Mathri/Special/Sec/F64/AnyMode/`](../Mathri/Special/Sec/F64/AnyMode/)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_sec` | [-π/2, π/2] | 82.7 / 18.3 | 82.7 / 18.3 | 82.7 / 18.3 | 82.7 / 18.2 |
| | All (log-uniform) | 74.0 / 24.3 | 74.0 / 24.2 | 74.0 / 24.2 | 74.0 / 24.2 |
| `mathri_sec_p0` | [-π/2, π/2] | 86.0 / 18.0<br>(86.0 / 18.0) | 119 / 24.1<br>(119 / 24.1) | 119 / 24.1<br>(119 / 24.1) | 119 / 24.1<br>(119 / 24.1) |
| | All (log-uniform) | 68.6 / 25.0<br>(68.6 / 25.0) | 79.9 / 26.8<br>(80.0 / 26.8) | 80.3 / 26.8<br>(79.4 / 26.8) | 79.9 / 26.8<br>(79.7 / 26.8) |
| `mathri_sec_p0_x2` | [-π/2, π/2] | 84.1 / 12.5<br>(84.0 / 12.5) | 110 / 17.4<br>(110 / 17.4) | 110 / 17.4<br>(110 / 17.4) | 110 / 17.4<br>(110 / 17.4) |
| | All (log-uniform) | 137 / 33.8<br>(135 / 33.2) | 158 / 37.5<br>(158 / 36.9) | 158 / 37.5<br>(158 / 36.8) | 158 / 37.5<br>(158 / 36.8) |
| `mathri_sec_p0_x4` | [-π/2, π/2] | 114 / 12.3<br>(114 / 12.3) | 158 / 17.9<br>(158 / 17.9) | 158 / 17.9<br>(158 / 17.9) | 158 / 17.9<br>(158 / 17.9) |
| | All (log-uniform) | 208 / 35.6<br>(208 / 35.6) | 247 / 41.5<br>(248 / 41.3) | 247 / 41.4<br>(248 / 41.3) | 247 / 41.4<br>(248 / 41.4) |
| `mathri_sec_p0_x8` | [-π/2, π/2] | 135 / 11.0<br>(134 / 11.1) | 186 / 15.6<br>(187 / 15.8) | 186 / 15.7<br>(186 / 15.8) | 186 / 15.6<br>(186 / 15.6) |
| | All (log-uniform) | 312 / 32.6<br>(312 / 32.6) | 354 / 36.1<br>(354 / 36.2) | 354 / 36.2<br>(354 / 36.1) | 354 / 36.1<br>(354 / 36.1) |
