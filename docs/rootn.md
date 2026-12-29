# `mathri_rootnf_*`, `mathri_rootn_*`: the `n`-th root

`rootn(x, n)` of C23 (7.12.7.8, F.10.4.8), `x^(1/n)` for an `int64_t n`, in binary32 (`rootnf`)
and binary64 (`rootn`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `x`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_rootn_cr` | (0, π/2] × ±{1, 2, 3, 4} | 68.8 / 17.1<br>(100 / 34.8) | 99.5 / 39.2<br>(120 / 60.7) | 99.6 / 39.2<br>(120 / 60.8) | 99.6 / 39.2<br>(120 / 60.8) |
| | All (log-uniform) | 101 / 34.1<br>(132 / 49.9) | 165 / 130<br>(194 / 159) | 165 / 131<br>(194 / 159) | 165 / 130<br>(194 / 159) |
| `mathri_rootn_cr_x2` | (0, π/2] × ±{1, 2, 3, 4} | 87.2 / 20.4<br>(109 / 31.3) | 124 / 27.1<br>(140 / 41.3) | 123 / 27.1<br>(140 / 41.3) | 124 / 27.1<br>(140 / 41.2) |
| | All (log-uniform) | 153 / 44.7<br>(190 / 60.3) | 300 / 146<br>(341 / 167) | 301 / 147<br>(339 / 167) | 301 / 146<br>(340 / 167) |
| `mathri_rootn_cr_x4` | (0, π/2] × ±{1, 2, 3, 4} | 115 / 19.5<br>(150 / 29.7) | 166 / 26.0<br>(202 / 38.3) | 166 / 26.0<br>(202 / 38.2) | 166 / 26.0<br>(202 / 38.3) |
| | All (log-uniform) | 229 / 45.8<br>(312 / 73.2) | 482 / 116<br>(562 / 137) | 483 / 116<br>(564 / 137) | 484 / 116<br>(568 / 138) |
| `mathri_rootn_cr_x8` | (0, π/2] × ±{1, 2, 3, 4} | 153 / 18.9<br>(225 / 27.2) | 212 / 24.8<br>(403 / 49.4) | 213 / 24.8<br>(404 / 49.3) | 213 / 24.7<br>(414 / 50.9) |
| | All (log-uniform) | 430 / 52.0<br>(556 / 67.5) | 791 / 97.8<br>(742 / 92.0) | 793 / 98.0<br>(743 / 91.8) | 795 / 98.2<br>(751 / 93.1) |
| `mathri_rootn_p0` | (0, π/2] × ±{1, 2, 3, 4} | 66.8 / 13.1<br>(94.8 / 27.9) | 91.6 / 17.1<br>(109 / 32.5) | 91.6 / 17.2<br>(109 / 32.4) | 91.5 / 17.1<br>(109 / 32.5) |
| | All (log-uniform) | 96.6 / 27.8<br>(125 / 40.7) | 143 / 108<br>(167 / 131) | 144 / 108<br>(168 / 132) | 143 / 108<br>(167 / 131) |
| `mathri_rootn_p0_x2` | (0, π/2] × ±{1, 2, 3, 4} | 83.8 / 16.6<br>(99.4 / 25.1) | 112 / 21.1<br>(118 / 30.3) | 112 / 21.2<br>(119 / 30.3) | 112 / 21.2<br>(119 / 30.5) |
| | All (log-uniform) | 141 / 38.7<br>(173 / 51.7) | 262 / 127<br>(292 / 143) | 262 / 127<br>(293 / 143) | 261 / 127<br>(293 / 143) |
| `mathri_rootn_p0_x4` | (0, π/2] × ±{1, 2, 3, 4} | 110 / 16.2<br>(135 / 23.9) | 144 / 20.3<br>(166 / 28.4) | 144 / 20.3<br>(166 / 28.4) | 144 / 20.3<br>(166 / 28.4) |
| | All (log-uniform) | 205 / 39.6<br>(273 / 64.5) | 422 / 101<br>(491 / 120) | 423 / 102<br>(491 / 120) | 423 / 102<br>(491 / 119) |
| `mathri_rootn_p0_x8` | (0, π/2] × ±{1, 2, 3, 4} | 145 / 16.0<br>(195 / 22.1) | 178 / 19.1<br>(337 / 40.2) | 178 / 19.2<br>(336 / 40.2) | 178 / 19.1<br>(336 / 40.2) |
| | All (log-uniform) | 385 / 46.1<br>(500 / 60.3) | 690 / 84.9<br>(644 / 79.2) | 691 / 85.0<br>(644 / 79.2) | 690 / 84.8<br>(644 / 79.3) |
| `mathri_rootn_p12` | (0, π/2] × ±{1, 2, 3, 4} | 63.4 / 9.2<br>(77.7 / 11.7) | 91.6 / 17.1<br>(109 / 32.4) | 91.6 / 17.1<br>(109 / 32.4) | 91.6 / 17.1<br>(109 / 32.4) |
| | All (log-uniform) | 95.5 / 25.1<br>(115 / 31.2) | 144 / 108<br>(167 / 131) | 144 / 108<br>(167 / 131) | 143 / 108<br>(167 / 131) |
| `mathri_rootn_p12_x2` | (0, π/2] × ±{1, 2, 3, 4} | 80.9 / 11.7<br>(92.8 / 14.7) | 112 / 21.2<br>(121 / 30.3) | 112 / 21.2<br>(122 / 30.8) | 112 / 21.2<br>(121 / 30.8) |
| | All (log-uniform) | 140 / 36.7<br>(167 / 44.1) | 262 / 127<br>(293 / 143) | 263 / 127<br>(293 / 143) | 262 / 127<br>(293 / 143) |
| `mathri_rootn_p12_x4` | (0, π/2] × ±{1, 2, 3, 4} | 103 / 12.3<br>(118 / 15.0) | 144 / 20.4<br>(166 / 28.5) | 144 / 20.4<br>(167 / 28.7) | 144 / 20.3<br>(167 / 28.7) |
| | All (log-uniform) | 192 / 34.9<br>(230 / 43.0) | 414 / 99.4<br>(475 / 115) | 415 / 99.4<br>(475 / 115) | 414 / 99.6<br>(475 / 115) |
| `mathri_rootn_p12_x8` | (0, π/2] × ±{1, 2, 3, 4} | 119 / 11.6<br>(139 / 13.5) | 178 / 19.2<br>(251 / 30.5) | 178 / 19.2<br>(251 / 30.5) | 178 / 19.2<br>(252 / 30.5) |
| | All (log-uniform) | 341 / 42.1<br>(416 / 50.8) | 663 / 81.5<br>(545 / 67.2) | 662 / 81.4<br>(544 / 67.3) | 662 / 81.3<br>(544 / 67.3) |
| `mathri_rootn_p25` | (0, π/2] × ±{1, 2, 3, 4} | 60.1 / 9.0<br>(71.1 / 10.1) | 91.7 / 17.2<br>(109 / 32.5) | 91.7 / 17.2<br>(109 / 32.5) | 91.7 / 17.2<br>(109 / 32.4) |
| | All (log-uniform) | 93.1 / 24.7<br>(112 / 30.0) | 143 / 108<br>(167 / 131) | 144 / 108<br>(167 / 131) | 144 / 108<br>(167 / 131) |
| `mathri_rootn_p25_x2` | (0, π/2] × ±{1, 2, 3, 4} | 77.2 / 11.1<br>(87.0 / 13.2) | 112 / 21.2<br>(121 / 30.1) | 112 / 21.2<br>(121 / 30.2) | 112 / 21.2<br>(121 / 30.2) |
| | All (log-uniform) | 138 / 36.2<br>(164 / 43.1) | 262 / 127<br>(292 / 143) | 263 / 127<br>(292 / 143) | 263 / 127<br>(293 / 143) |
| `mathri_rootn_p25_x4` | (0, π/2] × ±{1, 2, 3, 4} | 101 / 11.5<br>(111 / 13.9) | 144 / 20.2<br>(166 / 28.4) | 144 / 20.4<br>(166 / 28.4) | 144 / 20.4<br>(165 / 28.4) |
| | All (log-uniform) | 190 / 34.0<br>(225 / 42.1) | 415 / 99.4<br>(475 / 115) | 415 / 99.3<br>(474 / 115) | 415 / 99.4<br>(474 / 115) |
| `mathri_rootn_p25_x8` | (0, π/2] × ±{1, 2, 3, 4} | 112 / 10.4<br>(124 / 12.1) | 178 / 19.1<br>(235 / 28.5) | 178 / 19.2<br>(235 / 28.5) | 178 / 19.2<br>(234 / 28.5) |
| | All (log-uniform) | 321 / 39.3<br>(405 / 49.6) | 659 / 81.1<br>(534 / 65.7) | 660 / 81.2<br>(534 / 65.8) | 658 / 81.0<br>(533 / 65.9) |
| `mathri_rootn_in` | (0, π/2] × ±{1, 2, 3, 4} | 72.0 / 21.3<br>(95.1 / 35.0) | 158 / 161<br>(183 / 185) | 163 / 162<br>(183 / 185) | 158 / 162<br>(184 / 185) |
| | All (log-uniform) | 110 / 38.3<br>(138 / 54.2) | 199 / 200<br>(231 / 233) | 197 / 197<br>(231 / 233) | 197 / 197<br>(231 / 233) |
| `mathri_rootn_in_x2` | (0, π/2] × ±{1, 2, 3, 4} | 95.2 / 23.4<br>(111 / 34.5) | 196 / 98.9<br>(211 / 107) | 196 / 99.2<br>(211 / 107) | 191 / 98.0<br>(211 / 107) |
| | All (log-uniform) | 165 / 48.7<br>(200 / 66.2) | 258 / 131<br>(296 / 150) | 259 / 131<br>(296 / 149) | 260 / 131<br>(297 / 150) |
| `mathri_rootn_in_x4` | (0, π/2] × ±{1, 2, 3, 4} | 127 / 22.4<br>(157 / 32.1) | 224 / 55.9<br>(261 / 64.8) | 223 / 55.9<br>(261 / 65.0) | 223 / 56.0<br>(261 / 64.8) |
| | All (log-uniform) | 245 / 51.1<br>(336 / 76.6) | 363 / 89.4<br>(432 / 107) | 364 / 89.6<br>(432 / 108) | 364 / 89.5<br>(432 / 108) |
| `mathri_rootn_in_x8` | (0, π/2] × ±{1, 2, 3, 4} | 183 / 21.3<br>(250 / 30.3) | 290 / 36.1<br>(367 / 45.7) | 290 / 36.1<br>(367 / 45.6) | 291 / 36.0<br>(367 / 45.6) |
| | All (log-uniform) | 464 / 55.3<br>(581 / 70.2) | 580 / 72.4<br>(707 / 88.4) | 580 / 72.2<br>(707 / 88.4) | 578 / 72.5<br>(706 / 88.3) |
| `mathri_rootnf_cr` | (0, π/2] × ±{1, 2, 3, 4} | 65.2 / 11.1<br>(75.5 / 11.8) | 108 / 18.7<br>(187 / 187) | 108 / 18.8<br>(189 / 188) | 108 / 18.7<br>(189 / 188) |
| | All (log-uniform) | 85.6 / 19.3<br>(93.5 / 20.0) | 110 / 56.1<br>(210 / 211) | 110 / 56.1<br>(212 / 211) | 110 / 56.1<br>(213 / 213) |
| `mathri_rootnf_cr_x4` | (0, π/2] × ±{1, 2, 3, 4} | 84.3 / 10.9<br>(94.7 / 13.2) | 135 / 20.5<br>(208 / 52.8) | 135 / 20.4<br>(210 / 53.0) | 134 / 20.4<br>(210 / 53.2) |
| | All (log-uniform) | 141 / 20.9<br>(146 / 22.4) | 143 / 23.4<br>(300 / 75.3) | 143 / 23.4<br>(300 / 75.5) | 143 / 23.3<br>(301 / 75.6) |
| `mathri_rootnf_cr_x8` | (0, π/2] × ±{1, 2, 3, 4} | 112 / 10.3<br>(124 / 11.8) | 184 / 18.0<br>(264 / 31.4) | 184 / 18.1<br>(266 / 31.6) | 184 / 18.0<br>(273 / 32.4) |
| | All (log-uniform) | 211 / 22.4<br>(231 / 27.6) | 196 / 19.9<br>(474 / 57.5) | 196 / 20.5<br>(473 / 57.4) | 196 / 20.1<br>(481 / 58.4) |
| `mathri_rootnf_cr_x16` | (0, π/2] × ±{1, 2, 3, 4} | 177 / 10.0<br>(194 / 10.6) | 286 / 16.9<br>(367 / 22.8) | 286 / 17.1<br>(367 / 22.6) | 285 / 16.9<br>(383 / 23.3) |
| | All (log-uniform) | 397 / 24.4<br>(414 / 24.7) | 311 / 18.5<br>(818 / 51.5) | 311 / 18.6<br>(821 / 51.4) | 311 / 18.6<br>(828 / 52.0) |
| `mathri_rootnf_p0_f64` | (0, π/2] × ±{1, 2, 3, 4} | 64.1 / 9.0<br>(72.2 / 9.8) | 106 / 16.9<br>(114 / 18.6) | 106 / 16.8<br>(114 / 18.6) | 106 / 16.8<br>(114 / 18.6) |
| | All (log-uniform) | 78.1 / 16.1<br>(90.0 / 17.4) | 107 / 17.9<br>(114 / 19.6) | 107 / 17.8<br>(114 / 19.6) | 107 / 17.9<br>(115 / 19.6) |
| `mathri_rootnf_p0_f64_x4` | (0, π/2] × ±{1, 2, 3, 4} | 82.2 / 8.8<br>(90.3 / 9.9) | 136 / 19.7<br>(144 / 21.1) | 136 / 19.7<br>(144 / 21.1) | 136 / 19.7<br>(143 / 21.1) |
| | All (log-uniform) | 123 / 17.8<br>(139 / 19.7) | 140 / 20.8<br>(147 / 22.3) | 139 / 20.8<br>(147 / 22.3) | 139 / 20.8<br>(147 / 22.3) |
| `mathri_rootnf_p0_f64_x8` | (0, π/2] × ±{1, 2, 3, 4} | 112 / 8.7<br>(122 / 9.7) | 184 / 17.3<br>(193 / 18.1) | 185 / 17.4<br>(193 / 18.1) | 184 / 17.3<br>(193 / 18.2) |
| | All (log-uniform) | 180 / 17.6<br>(201 / 19.9) | 192 / 18.4<br>(200 / 19.2) | 192 / 18.3<br>(200 / 19.2) | 192 / 18.4<br>(200 / 19.3) |
| `mathri_rootnf_p0_f64_x16` | (0, π/2] × ±{1, 2, 3, 4} | 154 / 8.5<br>(171 / 9.2) | 256 / 15.0<br>(268 / 15.9) | 258 / 15.1<br>(268 / 15.9) | 259 / 14.9<br>(269 / 15.9) |
| | All (log-uniform) | 334 / 20.4<br>(375 / 22.9) | 272 / 16.0<br>(284 / 17.0) | 272 / 16.1<br>(284 / 16.9) | 273 / 16.0<br>(283 / 17.0) |
| `mathri_rootnf_p7` | (0, π/2] × ±{1, 2, 3, 4} | 62.1 / 8.5<br>(69.9 / 9.0) | 107 / 16.9<br>(114 / 18.6) | 106 / 17.0<br>(114 / 18.5) | 106 / 16.9<br>(114 / 18.6) |
| | All (log-uniform) | 76.9 / 15.5<br>(87.2 / 16.7) | 107 / 17.9<br>(114 / 19.6) | 107 / 17.9<br>(114 / 19.6) | 107 / 17.9<br>(115 / 19.6) |
| `mathri_rootnf_p7_x4` | (0, π/2] × ±{1, 2, 3, 4} | 79.8 / 8.4<br>(86.8 / 9.2) | 136 / 19.9<br>(143 / 21.1) | 136 / 19.9<br>(144 / 21.1) | 136 / 19.9<br>(143 / 21.1) |
| | All (log-uniform) | 122 / 17.6<br>(138 / 19.3) | 140 / 20.9<br>(147 / 22.3) | 140 / 20.9<br>(147 / 22.3) | 140 / 20.9<br>(147 / 22.3) |
| `mathri_rootnf_p7_x8` | (0, π/2] × ±{1, 2, 3, 4} | 109 / 8.4<br>(116 / 9.0) | 185 / 17.4<br>(193 / 18.1) | 185 / 17.4<br>(193 / 18.1) | 185 / 17.4<br>(193 / 18.1) |
| | All (log-uniform) | 180 / 17.5<br>(199 / 19.1) | 192 / 18.4<br>(200 / 19.2) | 192 / 18.5<br>(201 / 19.2) | 192 / 18.4<br>(200 / 19.2) |
| `mathri_rootnf_p7_x16` | (0, π/2] × ±{1, 2, 3, 4} | 148 / 8.3<br>(170 / 9.1) | 259 / 15.0<br>(268 / 16.0) | 255 / 14.8<br>(269 / 15.9) | 258 / 15.0<br>(268 / 15.9) |
| | All (log-uniform) | 331 / 20.3<br>(370 / 22.5) | 273 / 16.1<br>(284 / 17.0) | 274 / 16.1<br>(285 / 17.0) | 273 / 16.1<br>(286 / 17.0) |
| `mathri_rootnf_p14` | (0, π/2] × ±{1, 2, 3, 4} | 78.9 / 9.5<br>(102 / 12.9) | 107 / 17.1<br>(114 / 18.8) | 106 / 17.1<br>(114 / 18.8) | 106 / 17.1<br>(114 / 18.8) |
| | All (log-uniform) | 89.5 / 16.3<br>(112 / 17.7) | 107 / 18.1<br>(114 / 19.9) | 107 / 18.1<br>(114 / 19.9) | 107 / 18.1<br>(114 / 19.9) |
| `mathri_rootnf_p14_x4` | (0, π/2] × ±{1, 2, 3, 4} | 69.3 / 6.4<br>(90.0 / 7.7) | 137 / 19.8<br>(144 / 21.0) | 137 / 19.8<br>(144 / 21.0) | 137 / 19.8<br>(144 / 21.0) |
| | All (log-uniform) | 110 / 15.7<br>(134 / 16.7) | 140 / 20.9<br>(148 / 22.2) | 140 / 20.9<br>(148 / 22.2) | 140 / 20.9<br>(148 / 22.2) |
| `mathri_rootnf_p14_x8` | (0, π/2] × ±{1, 2, 3, 4} | 96.0 / 6.7<br>(119 / 7.8) | 185 / 17.4<br>(193 / 18.2) | 185 / 17.4<br>(194 / 18.3) | 185 / 17.4<br>(193 / 18.2) |
| | All (log-uniform) | 156 / 14.9<br>(181 / 15.9) | 192 / 18.5<br>(201 / 19.4) | 192 / 18.5<br>(201 / 19.4) | 192 / 18.5<br>(201 / 19.4) |
| `mathri_rootnf_p14_x16` | (0, π/2] × ±{1, 2, 3, 4} | 125 / 6.2<br>(148 / 7.2) | 257 / 15.2<br>(270 / 16.1) | 259 / 15.1<br>(269 / 16.2) | 255 / 15.1<br>(269 / 16.2) |
| | All (log-uniform) | 285 / 16.9<br>(324 / 18.7) | 276 / 16.3<br>(285 / 17.1) | 274 / 16.3<br>(285 / 17.1) | 274 / 16.1<br>(286 / 17.3) |
| `mathri_rootnf_p14_f64` | (0, π/2] × ±{1, 2, 3, 4} | 61.5 / 8.2<br>(67.4 / 8.5) | 106 / 17.0<br>(114 / 18.7) | 106 / 16.9<br>(114 / 18.7) | 107 / 16.9<br>(114 / 18.6) |
| | All (log-uniform) | 76.4 / 15.4<br>(85.9 / 16.6) | 107 / 17.9<br>(115 / 19.7) | 107 / 17.9<br>(114 / 19.7) | 107 / 17.9<br>(114 / 19.7) |
| `mathri_rootnf_in` | (0, π/2] × ±{1, 2, 3, 4} | 66.7 / 14.0<br>(76.1 / 15.2) | 154 / 154<br>(164 / 165) | 154 / 154<br>(165 / 164) | 154 / 154<br>(164 / 166) |
| | All (log-uniform) | 104 / 60.6<br>(111 / 64.7) | 178 / 179<br>(187 / 190) | 178 / 179<br>(186 / 188) | 178 / 179<br>(187 / 189) |
| `mathri_rootnf_in_x4` | (0, π/2] × ±{1, 2, 3, 4} | 89.9 / 13.5<br>(102 / 15.2) | 191 / 48.4<br>(206 / 52.1) | 192 / 48.4<br>(205 / 52.3) | 192 / 48.5<br>(206 / 52.2) |
| | All (log-uniform) | 193 / 42.0<br>(199 / 42.8) | 288 / 72.9<br>(296 / 74.8) | 288 / 72.8<br>(297 / 74.8) | 288 / 72.9<br>(297 / 74.9) |
| `mathri_rootnf_in_x8` | (0, π/2] × ±{1, 2, 3, 4} | 125 / 12.5<br>(137 / 13.7) | 225 / 28.1<br>(236 / 29.3) | 225 / 27.9<br>(236 / 29.3) | 225 / 27.9<br>(237 / 29.2) |
| | All (log-uniform) | 347 / 42.0<br>(354 / 42.7) | 435 / 54.0<br>(446 / 55.4) | 435 / 54.2<br>(446 / 55.3) | 435 / 54.0<br>(445 / 55.3) |
| `mathri_rootnf_in_x16` | (0, π/2] × ±{1, 2, 3, 4} | 206 / 12.3<br>(216 / 13.3) | 327 / 20.4<br>(344 / 21.3) | 326 / 20.4<br>(341 / 21.1) | 325 / 20.2<br>(341 / 21.2) |
| | All (log-uniform) | 657 / 41.2<br>(667 / 41.7) | 782 / 49.2<br>(796 / 50.0) | 778 / 49.3<br>(798 / 49.8) | 780 / 49.3<br>(794 / 50.0) |

Before the short cut for `n = 1`, `mathri_rootnf_in` took 336 / 297 cycles on these inputs, and `mathri_rootnf_cr` about 430 outside round-to-nearest, because every call with `n = 1` took the comparison of the decoding step (about 400 ns).

On a cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the table above**, what each public name ran before the programs of [Programs](#programs) and what it runs now: the C of the emitter, clang 18 `-O3 -march=x86-64-v3`, the inputs and loops of `tests/bench_table.c`, round-to-nearest, latency / throughput in ns, both programs in one binary, the minimum of three runs. The clock drifted by up to 25% between runs, so compare within a row.

| Function | before | now | `_x4` before | `_x4` now |
|---|---|---|---|---|
| `mathri_rootn_p25` | 23.0 / 8.54 | 14.3 / 4.05 | 57.5 / 11.3 | 26.2 / 3.92 |
| `mathri_rootn_p12` | 23.0 / 8.54 | 16.4 / 4.32 | 57.5 / 11.3 | 27.2 / 4.01 |
| `mathri_rootn_p0` | 30.9 / 15.2 | 18.8 / 6.12 | 94.4 / 20.5 | 33.1 / 6.24 |
| `mathri_rootn_cr` | 26.6 / 16.1 | 19.4 / 7.93 | 94.0 / 20.8 | 32.6 / 7.08 |
| `mathri_rootn_in` | 29.5 / 18.4 | 19.3 / 9.43 | 104.8 / 22.9 | 38.2 / 7.74 |

| Function | before | now | `_x8` before | `_x8` now |
|---|---|---|---|---|
| `mathri_rootnf_p14` | 19.1 / 5.41 | 14.6 / 3.51 | unchanged | |
| `mathri_rootnf_p7` | 19.1 / 5.41 | 15.4 / 3.63 | 39.4 / 3.82 | 32.0 / 3.21 |
| `mathri_rootnf_p0` | 19.1 / 5.41 | 15.8 / 4.05 | 39.4 / 3.82 | 32.2 / 3.27 |
| `mathri_rootnf_cr` | 27.2 / 10.4 | 17.4 / 5.09 | 48.6 / 5.29 | 35.0 / 3.96 |
| `mathri_rootnf_in` | 29.8 / 20.7 | 16.0 / 6.18 | 60.5 / 6.69 | 41.8 / 4.85 |

## What is proved

`Mathri/Rootn/Spec.lean`. The real value is `rootR x n`: `x^(1/n)` (`Real.rpow`) for `x > 0`, and
the real odd root `-|x|^(1/n)` for `x < 0` and `n` odd. On the domain (finite `x ≠ 0`, `n ≠ 0`,
`x > 0` or `n` odd: `RootnDom32`, `RootnDom64`) a `_pN` program is within `2^p` ulp of `rootR x n`,
or returns `±∞` where a value within `2^p` ulp lies beyond the largest finite value. That happens
only for `n = -1` and the least subnormals. Every other input gets the value Annex F gives, with a
NaN for `n = 0` (`RootnEnds32`, `RootnEnds64`):
- zeros give `±∞` for odd `n < 0`, `+∞` for even `n < 0`, `+0` for even `n > 0`, and `±0` for odd
  `n > 0`;
- `±∞` gives `x` for `n > 0` and the zero of its sign for `n < 0`;
- `x < 0` with `n` even, `-∞` included, gives a NaN.

The binary64 `mathri_rootn_cr` is `x^(1/n)` correctly rounded to nearest-even on the domain, with
the same special values, and `mathri_rootn_in` a strict enclosure of it (`RootnSpec64CR`,
`RootnSpec64In`). No search of the hardest cases of a binary64 `x^(1/n)` exists, and no axiom is
assumed: both may fail. They say that a run that does not fail is correctly rounded (resp.
encloses the root), and that no run with `-4 ≤ n ≤ 4` fails (`RootnNF64`)
([binary64 `_cr` and `_in`](#binary64-_cr-and-_in)).

## Programs

Every tier is the kernel of a power on the exponent `1/n`, in front of a whole certified program that it calls cold, on a positive normal `x ≠ 1` and `n ≠ 0` (`|n| ≤ 2^53` in binary64; the binary32 kernels leave room for the rounding of a larger `n`):

- **binary32** (`Mathri/Rootn/F32/FastFns.lean`, instances in `FastInst.lean`): `cr`, `in`, `p0`, `p7` and `p14` on the kernel of `powf_cr`, with the ends and polynomials of [powf.md](powf.md#one-kernel) and `y = RN(1/n)` in binary64. The division does not wait for the logarithm. `rootnf_in` answers `n = 1` first. The SPMD versions of `p14` keep the program below.
- **binary64** (`Mathri/Rootn/F64/FsRed.lean`, `LiteRed.lean`, instances in `FsInst.lean`, `P12/LiteInst.lean`, `P25/Inst.lean`): the kernels of `pow` ([pow.md](pow.md#programs-with-fma)) with `y = RN(1/n)`. For `cr`, `in` and `p0` the residual `ρ = 1 - n·y`, exact by FMA, is added back into the low part of the logarithm as `ρ·log2 x`, so nothing divides a double-double; `p12` and `p25` go without it. `rootn_in` answers `n = 1` first.

Without FMA the kernels are the FMA-free ones of [powf.md](powf.md#without-fma) and [pow.md](pow.md#without-fma) (`Mathri/Rootn/F32/NoFma.lean`, `Mathri/Rootn/F64/NoFma.lean`), with the same promises: `ρ` comes from Dekker's product, `(1 - n·y) - (n·y - RN(n·y))` with `1 - RN(n·y)` exact (`rhoF`, `rho_spec` in `FsRed.lean`), and `rootn_p12` takes `|t| < 640` instead of 768.

The programs behind them run the powers' cores on the exponent `1/n` as well.

**binary32** (`Mathri/Rootn/F32`): the core of `powf` (`pqMag` with FMA, `pwMag` without) on
`yd = 1.0/(double)n`.
- The division does not wait for the logarithm, so it adds no latency.
- `|yd - 1/n| ≤ 2^-51` relatively and `|log2|x|| ≤ 150`, so `|x|^yd` is within `2^-42` of
  `|x|^(1/n)`. This is well inside the core's budget (`rootWord_p0` in `P0/Mag.lean`).
- The shell (`rootnfG`, `Shell.lean`) handles the special values and the sign.
- A fast-path guard sends positive finite `x` straight to the core. `n = 0` takes a branch that
  raises invalid.

**binary64** (`Mathri/Rootn/F64`): the core of `pown` (`Mathri.Pow.pnMag`: the double-double
`log2` kernel of `log2_cr`, the power of two of `pow`).
- The product `n·log2|x|` is replaced by a quotient, with `hn + ln ≈ log2|x|` and `n = nh + nl`
  (`nh = RN(n)`, `nl` exact):

      th = hn/nh,  p = th·nh,  e = th·nh - p (FMA, or Dekker's product without FMA)
      tl = (((hn - p) - e) + (ln - th·nl))/nh

- `th + tl` is within `37·2^-69·|X| + 2^-78` of `X = log2|x|/n`, and `|tl| < 2^-40` (`rt_t` in
  `Core.lean`). The error of the remainder is absolute: the roundings of the remainder are
  `2^-104`-relative to `hn`, and `nl ≠ 0` only when `|nh| ≥ 2^53` (`pnNl_cases`).
- `|X| ≤ 1074`, so `pown`'s power of two (`pd_main`) gives `2^X` within an ulp, or `+∞` from
  `X ≥ 1024` (`n = -1` only).
- `rootn_p0` runs the shell around the core `rootn_core` (`rootn_core_nofma` without FMA).

All four programs (two formats, with and without FMA) are proved with no axiom.

### `_p14` (binary32, SPMD)

**`rootnf_p14`** (`Mathri/Rootn/F32/P14`, with FMA and, in `P14/NoFma.lean`, without): within
`2^14` ulp, with no axiom, all in binary32 on the fast path. The core plugs into the same shell as
`p0` (`rootnfQGN`):

    t = RN(RN(1/RN((float)n)) · log2|x|)       log2 from `powf_p14`'s kernel (`lp32Fast`; FMA-free: `lgM`)
    |t| < 125          → 2^t by `exp2f_p6`'s polynomial (`Mathri.Exp2.e2pFast`)
    otherwise          → `p0`'s core, as a cold call

- The error is a few roundings of `t` times `|t| ≤ 125`: `pz_fastR` (`Mathri/Pow/F32/PnSpecR.lean`)
  is the real-level lemma, `pzBoundT14` (`PnBoundT.lean`) the bound that the fast path's test
  guarantees. `PnErr.lean`'s `pz_real` takes the exponent's error `tau` as a parameter, so that
  `powf` and `rootnf` share it.
- It replaces `p0`'s binary64 chain by one binary32 logarithm, one division and one multiplication.
  That pays in the SPMD versions (throughput about twice `p0`'s), not in the scalar latency, which is a
  few percent above `p0`'s: the ladders therefore run it in the SPMD versions alone (`rungAt (.p 14)`).

## Correct rounding (binary32)

`mathri_rootnf_cr` (`Mathri/Rootn/F32/CR`) runs the core of `powf_cr` (`Mathri.Pow.pwMag`, `E`
within `2^-41` of `|x|^yd`) on `yd = 1.0/(double)n`, so `E` is within `2^-40·R` of `R = |x|^(1/n)`.
The tail is Ziv's test:

    lo = RN32(E·(1 - 2^-39)),  hi = RN32(E·(1 + 2^-39))      (products in binary64)
    lo = hi        → RN(R)
    otherwise      → the cold decoding step on c = lo

The decoding step (`rtDec_spec`):
- For `|n| ≥ 2^32` it returns `1`: `R` is within `2^-25.2` of `1`.
- Otherwise it compares `log2|x|` with `n·log2 M`, for the midpoint `M` above `c`
  (`rtCmp`), and returns `c` or `c + 1`.
- The axiom puts `R` at least `2^-100·R` from `M`, so `log2|x| - n·log2 M` is at least about
  `2^-100` in magnitude.

The comparison is not done in floating point. It reuses the accurate path of `powf_cr`
(`Mathri.Pow.gPowf`, up to its `Y`): `Y(x, 1) ≈ (log2|x| + 2048)·2^128` and
`Y(M, n) ≈ (n·log2 M + 2048)·2^128`, in fixed point with 128 fraction bits, held in five 32-bit
limbs (160 bits). It then compares them with a margin of `2^24` units, that is `2^-104`.
- That precision is what the axiom needs. The two sides are up to about `150` in magnitude and must
  be separated to about `2^-100`, which takes more than 108 significant bits; a double-double
  carries 106, before its own rounding errors.
- The cost: each `Y` is a cold straight-line C function (`rootnf_y`, 316 multiplications of
  32-bit limbs), called twice per comparison, about 1,700 cycles in all.
- The decoding step is rare in `rootnf_cr`. There Ziv's test fails only within about `2^-39` of a
  midpoint, and an exact root lies on a float, so its `lo` and `hi` agree.
- `rootnf_in` must also know whether `R` is exact: an exact `R` gives `[R, R]`, any other the two
  floats around it. Every exact root (`n = 1`, or `x = m^n` for a float `m`) therefore went through
  the comparison, before the short cut for `n = 1` (see the directed rounding section).

The axiom `Mathri.TMD.rootnf_tmd` (`Mathri/Rootn/F32/CR/TMD.lean`) is decided by
`tools/tmd_rootnf.c`:
- It runs over every binary32 midpoint `m` and both signs of `n`, while `m^n` stays in
  `[2^-150, 2^128]`: 107,410,488,974 pairs, with the largest `|n|` 3,488,723,938.
- For `|n| ≥ 2^32` no axiom is needed: the root rounds to `1`.
- Of the pairs, 35,595,138 were checked with MPFR. None is within `2^-100`; the closest is
  `2^-88.06`.
- It takes about 14 minutes on 3 threads.

### Directed rounding: `mathri_rootnf_in`

Outside round-to-nearest, `rootnf` (without FMA its `pN` only) first runs another program in the caller's mode ([`Mathri/Rootn/F32/AnyMode/`](../Mathri/Rootn/F32/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)): `2^(log2|x|/n)` on the kernels and with the endings of [`powf`](powf.md#the-interval-versions-and-the-directed-modes), for normal `|x| ≠ 1`. What follows is about the other arguments of `cr`, and the few its test leaves undecided.

In the directed modes `mathri_rootnf_cr` takes the ends of `mathri_rootnf_in`, a strict enclosure
`[lo, hi]` of `x^(1/n)` (`RootnSpec32In`, `Mathri.Dir32N`), as `pownf_cr` does. `rootnf_in` runs the
same core with an enclosing tail (`rfTailIn_spec`), on `g = RN32(E)`:

    E ≥ 2^128 - 2^103          → [max, +∞]
    g < E·(1 - 2^-39)          → [g, g⁺]
    E·(1 + 2^-39) < g          → [g⁻, g]
    otherwise                  → the cold decoding step on g

- `g` is the binary32 nearest `E`, so the next one beyond `R` on the far side is farther from `E`
  than `g`. That puts it beyond `R`.
- The decoding step (`rfDecIn_spec`) compares `log2|x|` with `n·log2 g`. It returns `[g, g]` when
  they are equal (`R = g`, as for `8^(1/3)`), else `[g, g⁺]` or `[g⁻, g]`.
- `g` is within `2^-38·R` of `R`, and binary32 values are at least `2^-24` apart relatively
  (`Mathri.F32.gap`), so `R` lies before the next binary32 on its side.
- For `|n| ≥ 2^32`: `[1, 1]` for `|x| = 1`, else `[1, 1⁺]` or `[1⁻, 1]`, by the side of `1` that
  `|x|` and the sign of `n` give.
- For `n = 1` the core returns `[|x|, |x|]` at once (`rfOne_in`). Every root there is exact, so
  the tail would otherwise hand every call to the decoding step and its comparison. Other exact
  roots (`x = m^n`) still take that path; they are rare.

The axiom `Mathri.TMD.rootnf_in_tmd` (`Mathri/Rootn/F32/IN/TMD.lean`) is `rootnf_tmd` with binary32
values in place of the midpoints: every binary32 is `x^(1/n)` or more than `2^-100·x^(1/n)` from
it. `tools/tmd_rootnf.c in` decides it:
- 98,548,800,047 pairs.
- 12,142,435 were checked with MPFR, of which 278,813 are exact.
- None of the others is within `2^-100`; the closest is `2^-88.59`, at `x = 0x1.ae6b22p-52`,
  `n = 595995026`.
- It takes about 15 minutes on 3 threads.

These `_cr` and `_in` programs are those behind the kernel, with FMA and without.

## binary64 `_cr` and `_in`

Outside round-to-nearest and with FMA, the `pN` and `cr` first run another program in the caller's mode ([`Mathri/Rootn/F64/AnyMode/`](../Mathri/Rootn/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)), for normal `x > 0`: the kernel of [`pow`](pow.md#the-interval-versions-and-the-directed-modes) with `1/n` as a double-double in place of `y`. A negative `x`, and where the test of `cr` does not decide (exact roots among them, but not `n = 1`, which gives `x`), leave the programs below.

Without FMA they do too ([`Mathri/Rootn/F64/AnyMode/NoFma/`](../Mathri/Rootn/F64/AnyMode/NoFma/)), with the FMA-free kernel of [`pow`](pow.md#the-interval-versions-and-the-directed-modes). On the Apple M4 the x8 versions of the FMA-free `rootn_cr`, `p0`, `p12` and `p25` change the mode instead, so outside round-to-nearest the results of those `pN` may differ in the last place from the narrower widths'.

The programs behind the kernels, `rootn_cr` (`Mathri/Rootn/F64/CR`) and `rootn_in` (`Mathri/Rootn/F64/IN`), run the
shell of `rootn_p0` around cores of three tiers, on the word of `|x|` and `n`. `n = 1` returns `|x|`
at once (`[|x|, |x|]`). Every tier is proved with no axiom, so the programs are
(`Mathri.Rootn.F64.CR.Inst.rootn_cr`, `Mathri.Rootn.F64.IN.Inst.rootn_in`, and `rootn_crNoFma`,
`rootn_inNoFma`).

**The fast path** takes `th`, `tl` as `rootn_p0` does (`th + tl ≈ log2|x|/n`), then `pow_cr`'s
steps from there on ([pow.md](pow.md#correct-rounding)): the overflow and underflow tests, the power
of two and Ziv's test (`_in`: `pow_in`'s test and cell), on weaker error bounds that the
quotient's satisfy (`Mathri.Pow.pcBody_crB`, `pcBodyIn_inB`).

**The mid path** (`Mathri/Rootn/F64/CR/AccMid.lean`, `rootn_mid`, cold), for `|n| < 2^53`:

    (Lh, Ll) = ddLog2(x)                 log2|x| as a double-double (Mathri.Log2.ddLog2),
                                         within |L|·2^-100 + 2^-94
    (Xh, Xl) = (Lh, Ll)/n                the remainder of the division exact, by FMA
    w        = (|Xh|·2^-98 + 2^-94/|n|)·ln 2⁺ + 2^-93
    2^(Xh + Xl) rounded with width w     (Mathri.Exp2.ddRoundW, ddRoundInW)

`ddExp2` is within `(127/128)·2^-93` relatively (`Mathri.Exp2.ddExp2_spec`), and where `ddRoundW`
decides, its word is `RN(2^X)` (`ddRound_spec`; `ddRoundIn_spec` for the cell). The kernels are
those of `compoundn` and `pow` (`Mathri/Log2/F64/Dd`, `Mathri/Exp2/F64/Dd`, `Mathri/F64/Dd`): the
reductions and tables of the fast paths of `log2` and `exp2`, with double-double Horner steps and
the coefficients of `tools/gen_dd64.py`.

**The integer path** (`Mathri/Rootn/F64/CR/Acc.lean`), where the mid path does not decide: `pow`'s
accurate logarithm and exponential in fixed point, with `log2|x|/n` through a 9-limb reciprocal of
`|n|` by three Newton steps (`rcp_spec`). Its exponent is within 3 units of `2^-256`, and the word
is `RN` of the root unless the root lies within `2^-248` of a midpoint (`rtAcc_spec`). No root of
a binary64 with `n ≠ 1` is a midpoint (`rt_noMid_ne`), so `rootn_cr` fails on an undecided word,
reporting `x` and `n`. `rootn_in` gets either a cell or a binary64 `z` within `2^-248` of the root,
and decides `z^n = |x|` with integers (`pow_eq`, `Mathri/Rootn/F64/IN/PowEq.lean`): `[z, z]` if it
holds, a failure otherwise.

No run with `-4 ≤ n ≤ 4` fails:

- `n = ±2, ±3, -1, 4`: a root within `2^-248` of a 54-bit number is that number, by Liouville's
  bound (`rt_far54`, `Mathri/Rootn/F64/CR/Far.lean`);
- `n = -4`, which that bound does not reach: on an undecided word, `a·m^4` is compared with `1`
  exactly (`a = |x|`, `m` the midpoint, or the `z` of `rootn_in`;
  `rootn_side4`, `Acc4.lean`, `Side4.lean`);
- `n = 1`: exact.

For other `n` a run fails only where the root is within `2^-248` of a midpoint (`rootn_in`: of a
binary64 that it is not). No such input is known.

The fast path leaves about 1.3% of the calls with `|log2|x|| ≤ 64`, `2 ≤ |n| ≤ 10` to the mid path,
and 16% over all binary64 `x`; the mid path leaves about `2^-45` and `2^-40` of all calls to the
integer path (measured on a C prototype).

**Without FMA** the mid path is a program of its own (`AccMidNF.lean`, `rootn_mid_nofma`): the exact
products by Dekker's product and the other FMAs as a product and a sum, within the same bounds
(`ddLog2N`, `ddExp2N`). The fast path is that of the FMA-free `pow`, and the integer path is shared.

**Directed modes.** In round-down, round-up and round-toward-zero `mathri_rootn_cr` returns the end
of `mathri_rootn_in` the mode selects (`Mathri.Dir64N`, `Mathri.Registry.dirs64N`), or aborts where
that fails. The overflow flag is raised for `n = -1` and `|x| ≤ 2^-1024`
(`Mathri.Emit.Library.dirOverflow`).

## Tests

- `tests/random_rootn.c`: against MPFR's
  `mpfr_rootn_si` on random pairs, on `x` near `±1` with large `n`, and on `x = m^n` for midpoints
  and representable `m` (the hardest cases).
- `tests/flags_sample.c` with `-DROOTN`: the flags, where a subnormal result is exact for `n = 1`,
  and for `n = -1` when `x·y = 1`.
- The programs on the powers' kernels, on the C of the emitter compiled for x86-64 with FMA: `cr` and
  `in` equal bit for bit to the programs behind them on 12,000,000 adversarial pairs each in binary64
  and 4,500,000 in binary32, special values included; against MPFR, `rootn_p0` within 0.501 ulp,
  `rootn_p12` within `2^10.2` and `rootn_p25` within `2^20`, `rootnf_p0_f64` within 0.513, `rootnf_p7` and
  `rootnf_p14_f64` within 62. The SPMD versions return the scalar bits; all pass `tests/rmode.c`. `cr` passes
  `tests/flags_sample.c`; `_pN` and `_in` leave out the overflow or underflow flag of a result their kernel
  takes as beyond the range, which only `cr` promises. The FMA-free programs passed the same tests (compiled for
  x86-64-v2), and `cr` in the directed modes as well.
