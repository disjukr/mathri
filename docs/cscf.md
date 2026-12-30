# `mathri_cscf_*`: binary32 `csc`

`cscf` shares its program and proof with `cotf`: see [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_cscf` | [-π/2, π/2] | 56.6 / 9.1 | 56.7 / 9.1 | 56.6 / 9.1 | 56.7 / 9.1 |
| | All (log-uniform) | 72.7 / 24.7 | 72.9 / 24.6 | 72.8 / 24.7 | 72.8 / 24.6 |
| `mathri_cscf_cr` | [-π/2, π/2] | 55.3 / 8.0<br>(55.3 / 8.0) | 177 / 178<br>(177 / 178) | 178 / 179<br>(178 / 179) | 189 / 190<br>(189 / 190) |
| | All (log-uniform) | 71.8 / 23.2<br>(71.8 / 23.2) | 195 / 192<br>(195 / 192) | 195 / 192<br>(191 / 192) | 204 / 202<br>(205 / 202) |
| `mathri_cscf_cr_x4` | [-π/2, π/2] | 74.6 / 8.0<br>(74.6 / 8.0) | 177 / 45.9<br>(177 / 45.9) | 177 / 45.7<br>(177 / 45.7) | 179 / 45.0<br>(178 / 45.1) |
| | All (log-uniform) | 147 / 21.9<br>(147 / 21.8) | 245 / 62.5<br>(245 / 62.5) | 246 / 62.3<br>(245 / 62.2) | 246 / 62.2<br>(246 / 62.2) |
| `mathri_cscf_cr_x8` | [-π/2, π/2] | 112 / 7.9<br>(112 / 7.9) | 218 / 25.9<br>(217 / 25.9) | 220 / 26.1<br>(218 / 26.1) | 229 / 27.1<br>(228 / 27.4) |
| | All (log-uniform) | 207 / 19.4<br>(208 / 19.2) | 322 / 39.0<br>(322 / 38.9) | 323 / 39.0<br>(323 / 39.1) | 331 / 40.0<br>(334 / 40.1) |
| `mathri_cscf_cr_x16` | [-π/2, π/2] | 150 / 7.5<br>(151 / 7.5) | 279 / 16.9<br>(278 / 16.8) | 280 / 17.0<br>(279 / 16.9) | 290 / 17.5<br>(290 / 17.4) |
| | All (log-uniform) | 318 / 17.9<br>(318 / 17.9) | 469 / 28.8<br>(470 / 28.7) | 470 / 28.8<br>(472 / 28.7) | 483 / 29.3<br>(479 / 29.1) |
