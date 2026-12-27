# `mathri_sec_*`: binary64 `sec`

`sec` shares its program and proof with `cot`: see [cot.md](cot.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_sec` | [-π/2, π/2] | 82.7 / 18.3 | 82.7 / 18.3 | 82.7 / 18.3 | 82.7 / 18.2 |
| | All (log-uniform) | 74.0 / 24.3 | 74.0 / 24.2 | 74.0 / 24.2 | 74.0 / 24.2 |
| `mathri_sec_p0` | [-π/2, π/2] | 85.9 / 18.0<br>(85.8 / 18.0) | 168 / 171<br>(168 / 172) | 168 / 171<br>(168 / 172) | 168 / 172<br>(168 / 172) |
| | All (log-uniform) | 74.2 / 28.6<br>(73.9 / 28.5) | 171 / 170<br>(171 / 170) | 171 / 170<br>(171 / 170) | 171 / 170<br>(171 / 170) |
| `mathri_sec_p0_x2` | [-π/2, π/2] | 86.8 / 13.5<br>(86.8 / 13.5) | 173 / 88.1<br>(173 / 88.2) | 173 / 88.1<br>(173 / 88.2) | 173 / 88.1<br>(173 / 88.1) |
| | All (log-uniform) | 136 / 33.8<br>(136 / 33.8) | 219 / 110<br>(219 / 110) | 219 / 110<br>(219 / 110) | 218 / 110<br>(218 / 110) |
| `mathri_sec_p0_x4` | [-π/2, π/2] | 117 / 13.8<br>(117 / 13.8) | 208 / 49.1<br>(208 / 49.4) | 206 / 49.1<br>(208 / 49.4) | 207 / 49.1<br>(209 / 49.5) |
| | All (log-uniform) | 209 / 36.5<br>(209 / 36.5) | 299 / 73.9<br>(298 / 73.5) | 299 / 73.7<br>(299 / 73.5) | 299 / 73.8<br>(298 / 73.6) |
| `mathri_sec_p0_x8` | [-π/2, π/2] | 141 / 13.1<br>(141 / 13.1) | 246 / 29.8<br>(244 / 29.8) | 245 / 29.5<br>(245 / 29.6) | 245 / 29.7<br>(245 / 29.6) |
| | All (log-uniform) | 317 / 33.9<br>(318 / 33.9) | 422 / 51.5<br>(422 / 51.6) | 422 / 51.4<br>(423 / 51.7) | 422 / 51.6<br>(423 / 51.6) |
