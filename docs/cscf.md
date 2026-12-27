# `mathri_cscf_*`: binary32 `csc`

`cscf` shares its program and proof with `cotf`: see [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_cscf` | [-π/2, π/2] | 56.6 / 9.1 | 56.7 / 9.1 | 56.6 / 9.1 | 56.7 / 9.1 |
| | All (log-uniform) | 72.7 / 24.7 | 72.9 / 24.6 | 72.8 / 24.7 | 72.8 / 24.6 |
| `mathri_cscf_cr` | [-π/2, π/2] | 55.3 / 8.2<br>(55.3 / 8.2) | 177 / 177<br>(177 / 177) | 179 / 179<br>(179 / 179) | 189 / 189<br>(189 / 189) |
| | All (log-uniform) | 71.3 / 23.2<br>(71.2 / 23.3) | 192 / 189<br>(194 / 191) | 193 / 190<br>(194 / 190) | 203 / 201<br>(208 / 201) |
| `mathri_cscf_cr_x4` | [-π/2, π/2] | 75.1 / 8.1<br>(75.1 / 8.1) | 179 / 45.9<br>(178 / 45.2) | 179 / 45.9<br>(178 / 45.1) | 180 / 45.5<br>(181 / 45.3) |
| | All (log-uniform) | 147 / 22.1<br>(147 / 22.1) | 248 / 62.8<br>(247 / 62.7) | 247 / 62.7<br>(248 / 62.9) | 249 / 62.8<br>(249 / 62.8) |
| `mathri_cscf_cr_x8` | [-π/2, π/2] | 107 / 7.8<br>(107 / 7.8) | 219 / 26.3<br>(219 / 26.2) | 220 / 26.2<br>(221 / 26.2) | 230 / 27.4<br>(230 / 27.2) |
| | All (log-uniform) | 208 / 19.6<br>(208 / 19.7) | 321 / 39.0<br>(322 / 39.1) | 321 / 39.1<br>(323 / 39.0) | 331 / 40.1<br>(332 / 40.1) |
| `mathri_cscf_cr_x16` | [-π/2, π/2] | 154 / 8.0<br>(153 / 8.0) | 288 / 17.5<br>(287 / 17.4) | 289 / 17.6<br>(290 / 17.6) | 301 / 18.1<br>(301 / 18.0) |
| | All (log-uniform) | 325 / 18.2<br>(324 / 18.3) | 461 / 28.2<br>(461 / 28.3) | 463 / 28.4<br>(463 / 28.4) | 474 / 28.8<br>(475 / 28.9) |
