# `mathri_secf_*`: binary32 `sec`

`secf` shares its program and proof with `cotf`: see [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_secf` | [-π/2, π/2] | 57.9 / 9.3 | 57.8 / 9.3 | 57.8 / 9.3 | 57.8 / 9.3 |
| | All (log-uniform) | 67.9 / 25.4 | 68.0 / 25.4 | 68.1 / 25.4 | 68.0 / 25.5 |
| `mathri_secf_cr` | [-π/2, π/2] | 56.6 / 9.0<br>(56.6 / 9.0) | 169 / 169<br>(170 / 170) | 170 / 170<br>(170 / 170) | 170 / 170<br>(170 / 170) |
| | All (log-uniform) | 53.4 / 22.9<br>(51.3 / 23.1) | 173 / 171<br>(178 / 171) | 173 / 172<br>(173 / 172) | 176 / 177<br>(176 / 177) |
| `mathri_secf_cr_x4` | [-π/2, π/2] | 77.0 / 8.0<br>(77.6 / 8.1) | 181 / 46.4<br>(181 / 46.2) | 181 / 46.3<br>(181 / 46.4) | 182 / 46.1<br>(183 / 46.5) |
| | All (log-uniform) | 141 / 20.1<br>(141 / 20.0) | 240 / 61.0<br>(241 / 60.9) | 241 / 61.1<br>(241 / 60.9) | 241 / 61.0<br>(243 / 60.8) |
| `mathri_secf_cr_x8` | [-π/2, π/2] | 107 / 7.8<br>(107 / 7.8) | 221 / 26.4<br>(221 / 26.3) | 222 / 26.5<br>(222 / 26.5) | 233 / 27.4<br>(231 / 27.3) |
| | All (log-uniform) | 193 / 17.7<br>(193 / 17.7) | 309 / 37.0<br>(307 / 37.0) | 308 / 37.2<br>(309 / 37.1) | 318 / 38.1<br>(317 / 38.1) |
| `mathri_secf_cr_x16` | [-π/2, π/2] | 152 / 8.2<br>(151 / 8.2) | 288 / 17.4<br>(289 / 17.4) | 288 / 17.5<br>(288 / 17.5) | 300 / 17.9<br>(300 / 18.0) |
| | All (log-uniform) | 293 / 16.2<br>(292 / 16.2) | 428 / 26.1<br>(427 / 26.0) | 425 / 26.1<br>(428 / 26.2) | 439 / 26.6<br>(440 / 26.8) |
