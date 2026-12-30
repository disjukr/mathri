# `mathri_secf_*`: binary32 `sec`

`secf` shares its program and proof with `cotf`: see [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_secf` | [-π/2, π/2] | 57.9 / 9.3 | 57.8 / 9.3 | 57.8 / 9.3 | 57.8 / 9.3 |
| | All (log-uniform) | 67.9 / 25.4 | 68.0 / 25.4 | 68.1 / 25.4 | 68.0 / 25.5 |
| `mathri_secf_cr` | [-π/2, π/2] | 56.3 / 9.0<br>(56.5 / 9.0) | 170 / 171<br>(169 / 170) | 171 / 171<br>(171 / 171) | 170 / 171<br>(170 / 171) |
| | All (log-uniform) | 51.9 / 22.5<br>(52.2 / 22.5) | 173 / 173<br>(173 / 172) | 173 / 173<br>(173 / 173) | 177 / 178<br>(176 / 177) |
| `mathri_secf_cr_x4` | [-π/2, π/2] | 76.8 / 7.9<br>(78.2 / 7.9) | 179 / 46.1<br>(179 / 46.1) | 179 / 46.1<br>(179 / 46.1) | 180 / 45.8<br>(180 / 45.5) |
| | All (log-uniform) | 140 / 19.7<br>(142 / 19.7) | 239 / 60.6<br>(239 / 60.6) | 239 / 60.6<br>(239 / 60.6) | 240 / 60.6<br>(240 / 60.6) |
| `mathri_secf_cr_x8` | [-π/2, π/2] | 106 / 7.6<br>(106 / 7.7) | 235 / 27.9<br>(234 / 27.9) | 235 / 28.1<br>(235 / 28.2) | 247 / 29.5<br>(245 / 29.3) |
| | All (log-uniform) | 193 / 17.2<br>(193 / 17.4) | 317 / 38.2<br>(316 / 38.1) | 319 / 38.5<br>(317 / 38.2) | 329 / 39.7<br>(326 / 39.3) |
| `mathri_secf_cr_x16` | [-π/2, π/2] | 150 / 7.3<br>(149 / 7.2) | 277 / 16.9<br>(278 / 16.9) | 279 / 16.9<br>(277 / 16.9) | 289 / 17.4<br>(289 / 17.3) |
| | All (log-uniform) | 283 / 15.3<br>(279 / 15.2) | 419 / 25.6<br>(420 / 25.6) | 422 / 25.8<br>(421 / 25.6) | 432 / 26.3<br>(430 / 26.3) |
