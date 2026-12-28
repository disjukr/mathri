# `mathri_sec_*`: binary64 `sec`

`sec` shares its program and proof with `cot`: see [cot.md](cot.md). Outside round-to-nearest, `mathri_sec_p0` runs a program of the caller's mode, within an ulp with no axiom: `1/(h + l)` for the double-double of `cos` ([`Mathri/Special/Sec/F64/AnyMode/`](../Mathri/Special/Sec/F64/AnyMode/)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_sec` | [-π/2, π/2] | 82.7 / 18.3 | 82.7 / 18.3 | 82.7 / 18.3 | 82.7 / 18.2 |
| | All (log-uniform) | 74.0 / 24.3 | 74.0 / 24.2 | 74.0 / 24.2 | 74.0 / 24.2 |
| `mathri_sec_p0` | [-π/2, π/2] | 85.9 / 18.0<br>(85.9 / 18.0) | 120 / 23.8<br>(120 / 23.8) | 120 / 23.8<br>(120 / 23.8) | 120 / 23.8<br>(120 / 23.8) |
| | All (log-uniform) | 74.4 / 28.6<br>(74.0 / 28.5) | 85.5 / 30.4<br>(85.4 / 30.4) | 85.2 / 30.3<br>(85.9 / 30.3) | 85.4 / 30.4<br>(85.3 / 30.3) |
| `mathri_sec_p0_x2` | [-π/2, π/2] | 87.0 / 13.4<br>(87.0 / 13.5) | 114 / 17.9<br>(114 / 17.9) | 114 / 18.1<br>(114 / 18.0) | 113 / 17.9<br>(114 / 18.0) |
| | All (log-uniform) | 136 / 33.8<br>(136 / 33.8) | 158 / 37.5<br>(159 / 37.4) | 158 / 37.4<br>(159 / 37.4) | 159 / 37.5<br>(159 / 37.4) |
| `mathri_sec_p0_x4` | [-π/2, π/2] | 117 / 13.8<br>(117 / 13.8) | 161 / 18.9<br>(161 / 18.8) | 162 / 18.9<br>(161 / 18.9) | 162 / 18.9<br>(162 / 18.9) |
| | All (log-uniform) | 209 / 36.5<br>(212 / 36.5) | 254 / 42.9<br>(254 / 42.9) | 254 / 42.7<br>(254 / 42.8) | 254 / 42.7<br>(254 / 42.8) |
| `mathri_sec_p0_x8` | [-π/2, π/2] | 141 / 12.8<br>(141 / 12.8) | 190 / 17.7<br>(190 / 17.5) | 190 / 17.6<br>(189 / 17.4) | 190 / 17.7<br>(190 / 17.4) |
| | All (log-uniform) | 319 / 33.9<br>(319 / 33.9) | 361 / 38.9<br>(360 / 38.7) | 361 / 39.4<br>(361 / 39.4) | 361 / 39.3<br>(361 / 38.5) |
