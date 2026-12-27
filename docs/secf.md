# `mathri_secf_*`: binary32 `sec`

`secf` shares its program and proof with `cotf`: see [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_secf` | [-π/2, π/2] | 57.9 / 9.3 | 57.8 / 9.3 | 57.8 / 9.3 | 57.8 / 9.3 |
| | All (log-uniform) | 67.9 / 25.4 | 68.0 / 25.4 | 68.1 / 25.4 | 68.0 / 25.5 |
| `mathri_secf_cr` | [-π/2, π/2] | 56.5 / 9.0<br>(56.6 / 9.0) | 169 / 169<br>(169 / 169) | 170 / 170<br>(170 / 170) | 170 / 170<br>(170 / 170) |
| | All (log-uniform) | 52.1 / 22.9<br>(52.8 / 22.8) | 173 / 172<br>(173 / 171) | 173 / 172<br>(173 / 172) | 176 / 177<br>(176 / 177) |
| `mathri_secf_cr_x4` | [-π/2, π/2] | 77.7 / 8.2<br>(78.0 / 8.1) | 180 / 45.9<br>(180 / 45.8) | 179 / 46.1<br>(179 / 46.1) | 180 / 45.8<br>(178 / 45.8) |
| | All (log-uniform) | 145 / 21.0<br>(146 / 21.1) | 243 / 61.9<br>(244 / 61.9) | 243 / 61.8<br>(244 / 61.8) | 245 / 61.8<br>(245 / 61.8) |
| `mathri_secf_cr_x8` | [-π/2, π/2] | 108 / 7.8<br>(108 / 8.0) | 220 / 26.3<br>(222 / 26.1) | 221 / 26.4<br>(221 / 26.4) | 230 / 27.5<br>(230 / 27.4) |
| | All (log-uniform) | 192 / 17.8<br>(192 / 17.8) | 309 / 37.3<br>(310 / 37.3) | 310 / 37.5<br>(309 / 37.4) | 321 / 38.5<br>(319 / 38.4) |
| `mathri_secf_cr_x16` | [-π/2, π/2] | 152 / 8.0<br>(152 / 7.9) | 288 / 17.4<br>(293 / 17.6) | 287 / 17.5<br>(293 / 17.8) | 299 / 18.0<br>(305 / 18.3) |
| | All (log-uniform) | 296 / 16.5<br>(295 / 16.4) | 422 / 26.0<br>(426 / 25.9) | 424 / 26.0<br>(425 / 26.0) | 437 / 26.4<br>(436 / 26.5) |
