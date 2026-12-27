# `mathri_csc_*`: binary64 `csc`

`csc` shares its program and proof with `cot`: see [cot.md](cot.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_csc` | [-π/2, π/2] | 83.8 / 18.3 | 84.0 / 18.4 | 84.4 / 18.4 | 83.9 / 18.4 |
| | All (log-uniform) | 75.3 / 24.2 | 75.3 / 24.3 | 75.3 / 24.3 | 75.3 / 24.2 |
| `mathri_csc_p0` | [-π/2, π/2] | 84.5 / 17.7<br>(84.5 / 17.6) | 167 / 168<br>(167 / 168) | 167 / 168<br>(167 / 168) | 167 / 168<br>(167 / 168) |
| | All (log-uniform) | 94.8 / 29.0<br>(94.9 / 28.9) | 179 / 179<br>(179 / 179) | 179 / 179<br>(179 / 179) | 179 / 179<br>(179 / 179) |
| `mathri_csc_p0_x2` | [-π/2, π/2] | 85.3 / 13.9<br>(85.0 / 13.6) | 171 / 87.0<br>(171 / 87.2) | 171 / 87.0<br>(171 / 87.2) | 171 / 87.0<br>(171 / 87.2) |
| | All (log-uniform) | 145 / 36.7<br>(144 / 36.5) | 226 / 114<br>(226 / 114) | 226 / 114<br>(226 / 114) | 229 / 116<br>(226 / 114) |
| `mathri_csc_p0_x4` | [-π/2, π/2] | 115 / 13.8<br>(116 / 13.8) | 210 / 50.2<br>(209 / 50.5) | 210 / 50.0<br>(209 / 50.1) | 211 / 50.3<br>(210 / 50.2) |
| | All (log-uniform) | 214 / 38.0<br>(214 / 38.1) | 306 / 75.3<br>(306 / 75.3) | 306 / 75.2<br>(306 / 75.4) | 306 / 75.2<br>(306 / 75.3) |
| `mathri_csc_p0_x8` | [-π/2, π/2] | 142 / 13.4<br>(142 / 13.4) | 247 / 29.7<br>(247 / 29.7) | 247 / 29.7<br>(247 / 29.6) | 247 / 29.6<br>(247 / 29.6) |
| | All (log-uniform) | 329 / 35.1<br>(329 / 35.1) | 437 / 53.5<br>(438 / 53.6) | 438 / 53.6<br>(438 / 53.7) | 437 / 53.4<br>(437 / 53.6) |
