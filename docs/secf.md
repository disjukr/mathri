# `mathri_secf_*`: binary32 `sec`

`secf` shares its program and proof with `cotf`: see [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_secf` | [-π/2, π/2] | 57.9 / 9.3 | 57.8 / 9.3 | 57.8 / 9.3 | 57.8 / 9.3 |
| | All (log-uniform) | 67.9 / 25.4 | 68.0 / 25.4 | 68.1 / 25.4 | 68.0 / 25.5 |
| `mathri_secf_cr` | [-π/2, π/2] | 56.6 / 9.0<br>(56.6 / 9.0) | 169 / 169<br>(169 / 169) | 170 / 170<br>(170 / 171) | 170 / 170<br>(170 / 170) |
| | All (log-uniform) | 52.4 / 22.9<br>(53.7 / 22.8) | 173 / 171<br>(173 / 172) | 173 / 172<br>(173 / 172) | 176 / 177<br>(178 / 177) |
| `mathri_secf_cr_x4` | [-π/2, π/2] | 77.1 / 8.2<br>(77.7 / 8.2) | 180 / 45.9<br>(180 / 45.8) | 179 / 46.0<br>(179 / 45.9) | 181 / 45.6<br>(181 / 45.9) |
| | All (log-uniform) | 146 / 21.1<br>(146 / 21.1) | 243 / 61.8<br>(244 / 61.9) | 244 / 61.8<br>(244 / 61.9) | 245 / 61.7<br>(245 / 61.8) |
| `mathri_secf_cr_x8` | [-π/2, π/2] | 108 / 7.8<br>(109 / 7.9) | 224 / 26.1<br>(220 / 26.2) | 222 / 26.4<br>(221 / 26.4) | 230 / 27.4<br>(230 / 27.4) |
| | All (log-uniform) | 191 / 17.8<br>(191 / 17.8) | 308 / 37.2<br>(311 / 37.3) | 309 / 37.5<br>(310 / 37.5) | 320 / 38.5<br>(319 / 38.4) |
| `mathri_secf_cr_x16` | [-π/2, π/2] | 152 / 8.0<br>(152 / 8.0) | 288 / 17.4<br>(289 / 17.4) | 287 / 17.5<br>(287 / 17.5) | 300 / 18.0<br>(297 / 17.9) |
| | All (log-uniform) | 296 / 16.5<br>(296 / 16.7) | 426 / 25.9<br>(426 / 25.9) | 424 / 26.0<br>(423 / 26.0) | 435 / 26.4<br>(435 / 26.4) |
