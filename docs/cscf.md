# `mathri_cscf_*`: binary32 `csc`

`cscf` shares its program and proof with `cotf`: see [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_cscf` | [-π/2, π/2] | 56.6 / 9.1 | 56.7 / 9.1 | 56.6 / 9.1 | 56.7 / 9.1 |
| | All (log-uniform) | 72.7 / 24.7 | 72.9 / 24.6 | 72.8 / 24.7 | 72.8 / 24.6 |
| `mathri_cscf_cr` | [-π/2, π/2] | 55.3 / 8.2<br>(55.3 / 8.2) | 179 / 179<br>(177 / 177) | 179 / 179<br>(179 / 178) | 190 / 190<br>(189 / 189) |
| | All (log-uniform) | 71.3 / 23.2<br>(71.3 / 23.2) | 192 / 189<br>(193 / 190) | 190 / 190<br>(193 / 190) | 209 / 202<br>(203 / 201) |
| `mathri_cscf_cr_x4` | [-π/2, π/2] | 75.1 / 8.0<br>(75.2 / 8.1) | 178 / 45.1<br>(179 / 45.1) | 178 / 45.1<br>(179 / 45.1) | 181 / 45.4<br>(180 / 45.4) |
| | All (log-uniform) | 147 / 22.1<br>(148 / 22.0) | 248 / 62.8<br>(248 / 62.8) | 248 / 62.8<br>(248 / 62.8) | 249 / 62.6<br>(248 / 62.9) |
| `mathri_cscf_cr_x8` | [-π/2, π/2] | 107 / 7.9<br>(107 / 7.9) | 220 / 26.2<br>(218 / 26.2) | 219 / 26.3<br>(220 / 26.2) | 230 / 27.4<br>(229 / 27.4) |
| | All (log-uniform) | 207 / 19.4<br>(207 / 19.6) | 322 / 39.0<br>(321 / 39.0) | 322 / 39.1<br>(322 / 39.0) | 331 / 40.2<br>(332 / 40.1) |
| `mathri_cscf_cr_x16` | [-π/2, π/2] | 153 / 8.1<br>(154 / 7.9) | 284 / 17.3<br>(285 / 17.4) | 288 / 17.5<br>(288 / 17.5) | 299 / 17.9<br>(301 / 17.9) |
| | All (log-uniform) | 324 / 18.2<br>(324 / 18.2) | 454 / 27.7<br>(453 / 27.7) | 454 / 27.9<br>(455 / 27.9) | 468 / 28.4<br>(468 / 28.4) |
