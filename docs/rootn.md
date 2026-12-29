# `mathri_rootnf_*`, `mathri_rootn_*`: the `n`-th root

`rootn(x, n)` of C23 (7.12.7.8, F.10.4.8), `x^(1/n)` for an `int64_t n`, in binary32 (`rootnf`)
and binary64 (`rootn`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `x`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_rootn_cr` | (0, π/2] × ±{1, 2, 3, 4} | 68.8 / 17.0<br>(99.3 / 34.5) | 99.6 / 39.1<br>(120 / 60.6) | 99.5 / 39.2<br>(120 / 60.6) | 99.5 / 39.1<br>(120 / 60.6) |
| | All (log-uniform) | 101 / 33.7<br>(131 / 49.4) | 166 / 131<br>(191 / 158) | 166 / 131<br>(191 / 158) | 166 / 131<br>(191 / 158) |
| `mathri_rootn_cr_x2` | (0, π/2] × ±{1, 2, 3, 4} | 84.7 / 19.0<br>(108 / 30.0) | 122 / 25.9<br>(139 / 39.8) | 122 / 25.9<br>(139 / 39.8) | 122 / 26.0<br>(139 / 39.8) |
| | All (log-uniform) | 150 / 43.5<br>(188 / 58.5) | 299 / 146<br>(336 / 165) | 299 / 146<br>(335 / 165) | 299 / 146<br>(335 / 165) |
| `mathri_rootn_cr_x4` | (0, π/2] × ±{1, 2, 3, 4} | 112 / 18.1<br>(149 / 28.7) | 163 / 24.8<br>(199 / 37.4) | 161 / 24.8<br>(200 / 37.4) | 162 / 24.8<br>(200 / 37.5) |
| | All (log-uniform) | 224 / 44.4<br>(305 / 70.8) | 473 / 114<br>(554 / 135) | 473 / 114<br>(555 / 135) | 477 / 114<br>(559 / 135) |
| `mathri_rootn_cr_x8` | (0, π/2] × ±{1, 2, 3, 4} | 141 / 17.1<br>(212 / 25.3) | 201 / 23.3<br>(378 / 46.5) | 201 / 23.3<br>(379 / 46.7) | 201 / 23.3<br>(396 / 47.7) |
| | All (log-uniform) | 415 / 50.0<br>(545 / 65.2) | 762 / 94.1<br>(719 / 89.5) | 763 / 94.1<br>(721 / 89.5) | 766 / 94.3<br>(730 / 90.7) |
| `mathri_rootn_p0` | (0, π/2] × ±{1, 2, 3, 4} | 66.9 / 13.1<br>(94.8 / 28.1) | 91.6 / 17.1<br>(108 / 32.2) | 91.6 / 17.1<br>(108 / 32.3) | 91.6 / 17.1<br>(108 / 32.2) |
| | All (log-uniform) | 95.3 / 28.0<br>(125 / 40.7) | 143 / 108<br>(168 / 132) | 143 / 108<br>(167 / 132) | 143 / 108<br>(167 / 132) |
| `mathri_rootn_p0_x2` | (0, π/2] × ±{1, 2, 3, 4} | 81.4 / 15.0<br>(99.4 / 24.0) | 109 / 19.8<br>(119 / 28.7) | 109 / 19.7<br>(119 / 28.8) | 109 / 19.7<br>(119 / 28.8) |
| | All (log-uniform) | 141 / 37.8<br>(171 / 50.7) | 261 / 126<br>(292 / 143) | 261 / 126<br>(292 / 143) | 261 / 126<br>(292 / 143) |
| `mathri_rootn_p0_x4` | (0, π/2] × ±{1, 2, 3, 4} | 107 / 14.9<br>(135 / 22.7) | 141 / 18.8<br>(163 / 27.5) | 140 / 18.9<br>(163 / 27.5) | 141 / 18.8<br>(163 / 27.6) |
| | All (log-uniform) | 203 / 39.1<br>(265 / 61.3) | 421 / 101<br>(490 / 118) | 419 / 101<br>(488 / 118) | 420 / 101<br>(490 / 119) |
| `mathri_rootn_p0_x8` | (0, π/2] × ±{1, 2, 3, 4} | 130 / 14.2<br>(183 / 20.9) | 166 / 17.6<br>(315 / 37.9) | 166 / 17.7<br>(315 / 37.9) | 166 / 17.7<br>(316 / 37.8) |
| | All (log-uniform) | 373 / 44.8<br>(484 / 58.2) | 672 / 82.7<br>(628 / 77.2) | 672 / 82.7<br>(628 / 77.3) | 678 / 83.4<br>(628 / 77.3) |
| `mathri_rootn_p12` | (0, π/2] × ±{1, 2, 3, 4} | 63.5 / 9.2<br>(77.7 / 11.7) | 91.6 / 17.1<br>(108 / 32.4) | 91.6 / 17.1<br>(108 / 32.3) | 91.6 / 17.1<br>(108 / 32.3) |
| | All (log-uniform) | 95.2 / 25.5<br>(115 / 31.3) | 144 / 108<br>(167 / 132) | 144 / 108<br>(167 / 132) | 144 / 108<br>(167 / 132) |
| `mathri_rootn_p12_x2` | (0, π/2] × ±{1, 2, 3, 4} | 79.7 / 11.3<br>(92.3 / 14.6) | 109 / 19.8<br>(119 / 28.8) | 109 / 19.8<br>(119 / 28.7) | 109 / 19.8<br>(119 / 28.8) |
| | All (log-uniform) | 141 / 36.3<br>(166 / 43.8) | 261 / 126<br>(293 / 143) | 260 / 126<br>(293 / 143) | 260 / 126<br>(293 / 143) |
| `mathri_rootn_p12_x4` | (0, π/2] × ±{1, 2, 3, 4} | 103 / 11.6<br>(118 / 14.6) | 141 / 18.9<br>(163 / 27.4) | 141 / 18.9<br>(163 / 27.5) | 141 / 18.9<br>(163 / 27.4) |
| | All (log-uniform) | 192 / 34.3<br>(229 / 42.8) | 413 / 98.8<br>(476 / 115) | 414 / 98.8<br>(475 / 115) | 414 / 98.8<br>(476 / 115) |
| `mathri_rootn_p12_x8` | (0, π/2] × ±{1, 2, 3, 4} | 116 / 10.7<br>(130 / 12.8) | 165 / 17.7<br>(251 / 30.4) | 165 / 17.7<br>(250 / 30.3) | 164 / 17.8<br>(251 / 30.4) |
| | All (log-uniform) | 332 / 40.8<br>(418 / 50.9) | 649 / 79.8<br>(541 / 66.8) | 649 / 79.8<br>(541 / 66.7) | 648 / 79.8<br>(541 / 66.9) |
| `mathri_rootn_p25` | (0, π/2] × ±{1, 2, 3, 4} | 60.1 / 9.0<br>(71.1 / 10.2) | 91.6 / 17.1<br>(108 / 32.2) | 91.6 / 17.2<br>(108 / 32.2) | 91.6 / 17.1<br>(108 / 32.2) |
| | All (log-uniform) | 92.3 / 24.9<br>(112 / 30.0) | 143 / 108<br>(167 / 133) | 143 / 108<br>(167 / 133) | 143 / 108<br>(167 / 133) |
| `mathri_rootn_p25_x2` | (0, π/2] × ±{1, 2, 3, 4} | 76.5 / 10.6<br>(86.3 / 13.1) | 109 / 19.7<br>(119 / 28.8) | 109 / 19.7<br>(119 / 28.8) | 109 / 19.7<br>(119 / 28.8) |
| | All (log-uniform) | 140 / 36.0<br>(164 / 43.0) | 260 / 126<br>(292 / 143) | 260 / 125<br>(291 / 142) | 260 / 126<br>(292 / 142) |
| `mathri_rootn_p25_x4` | (0, π/2] × ±{1, 2, 3, 4} | 102 / 11.0<br>(112 / 13.3) | 141 / 18.9<br>(163 / 27.6) | 141 / 18.9<br>(163 / 27.4) | 141 / 18.9<br>(163 / 27.4) |
| | All (log-uniform) | 190 / 33.7<br>(225 / 41.5) | 414 / 99.6<br>(474 / 114) | 415 / 99.4<br>(473 / 114) | 414 / 99.5<br>(474 / 114) |
| `mathri_rootn_p25_x8` | (0, π/2] × ±{1, 2, 3, 4} | 108 / 9.8<br>(122 / 11.5) | 166 / 17.8<br>(230 / 27.8) | 165 / 17.8<br>(231 / 27.5) | 165 / 17.8<br>(231 / 27.8) |
| | All (log-uniform) | 315 / 36.9<br>(401 / 49.1) | 642 / 79.0<br>(525 / 64.8) | 642 / 78.9<br>(526 / 64.7) | 642 / 79.1<br>(525 / 64.8) |
| `mathri_rootn_in` | (0, π/2] × ±{1, 2, 3, 4} | 72.0 / 21.2<br>(94.3 / 35.2) | 158 / 158<br>(186 / 186) | 158 / 158<br>(185 / 185) | 158 / 158<br>(186 / 186) |
| | All (log-uniform) | 109 / 38.0<br>(135 / 53.5) | 198 / 197<br>(230 / 230) | 198 / 197<br>(230 / 230) | 198 / 197<br>(230 / 230) |
| `mathri_rootn_in_x2` | (0, π/2] × ±{1, 2, 3, 4} | 93.7 / 22.4<br>(111 / 33.4) | 195 / 98.6<br>(214 / 108) | 195 / 98.7<br>(214 / 108) | 195 / 98.6<br>(214 / 108) |
| | All (log-uniform) | 163 / 47.3<br>(198 / 64.4) | 258 / 130<br>(296 / 149) | 258 / 130<br>(296 / 149) | 258 / 130<br>(296 / 149) |
| `mathri_rootn_in_x4` | (0, π/2] × ±{1, 2, 3, 4} | 125 / 20.9<br>(154 / 31.2) | 221 / 54.5<br>(259 / 64.0) | 221 / 54.5<br>(257 / 63.8) | 221 / 54.5<br>(258 / 64.0) |
| | All (log-uniform) | 237 / 48.3<br>(331 / 75.8) | 352 / 86.4<br>(423 / 105) | 352 / 86.3<br>(423 / 105) | 350 / 85.9<br>(424 / 105) |
| `mathri_rootn_in_x8` | (0, π/2] × ±{1, 2, 3, 4} | 163 / 19.4<br>(234 / 28.2) | 274 / 33.7<br>(355 / 44.0) | 275 / 33.9<br>(355 / 44.0) | 275 / 33.8<br>(355 / 44.0) |
| | All (log-uniform) | 450 / 54.0<br>(567 / 68.7) | 552 / 68.5<br>(690 / 85.8) | 552 / 68.8<br>(689 / 85.8) | 552 / 68.7<br>(689 / 85.8) |
| `mathri_rootnf_cr` | (0, π/2] × ±{1, 2, 3, 4} | 65.2 / 11.1<br>(75.4 / 11.8) | 108 / 18.7<br>(186 / 187) | 108 / 18.7<br>(188 / 187) | 108 / 18.6<br>(188 / 187) |
| | All (log-uniform) | 85.4 / 19.3<br>(93.6 / 20.2) | 110 / 56.0<br>(209 / 209) | 110 / 56.0<br>(210 / 210) | 110 / 56.0<br>(212 / 210) |
| `mathri_rootnf_cr_x4` | (0, π/2] × ±{1, 2, 3, 4} | 82.7 / 10.8<br>(94.2 / 13.2) | 134 / 20.4<br>(212 / 53.6) | 134 / 20.5<br>(212 / 53.7) | 134 / 20.4<br>(212 / 53.6) |
| | All (log-uniform) | 141 / 20.6<br>(145 / 22.1) | 142 / 23.2<br>(301 / 76.0) | 142 / 23.2<br>(302 / 76.0) | 142 / 23.2<br>(302 / 76.1) |
| `mathri_rootnf_cr_x8` | (0, π/2] × ±{1, 2, 3, 4} | 111 / 10.0<br>(124 / 11.4) | 182 / 17.6<br>(259 / 30.7) | 182 / 17.7<br>(259 / 30.8) | 182 / 17.7<br>(266 / 31.6) |
| | All (log-uniform) | 210 / 22.2<br>(229 / 27.2) | 194 / 20.0<br>(468 / 56.8) | 193 / 20.0<br>(467 / 56.9) | 193 / 19.9<br>(474 / 57.7) |
| `mathri_rootnf_cr_x16` | (0, π/2] × ±{1, 2, 3, 4} | 162 / 9.6<br>(193 / 10.6) | 279 / 16.7<br>(368 / 22.7) | 279 / 16.7<br>(369 / 22.5) | 280 / 16.6<br>(377 / 23.4) |
| | All (log-uniform) | 401 / 23.9<br>(421 / 24.7) | 306 / 18.2<br>(814 / 50.9) | 304 / 18.3<br>(816 / 51.2) | 306 / 18.3<br>(828 / 51.7) |
| `mathri_rootnf_p0_f64` | (0, π/2] × ±{1, 2, 3, 4} | 64.8 / 9.0<br>(72.6 / 9.8) | 106 / 17.1<br>(114 / 18.9) | 106 / 17.1<br>(114 / 19.0) | 106 / 17.1<br>(114 / 18.9) |
| | All (log-uniform) | 79.6 / 15.9<br>(90.1 / 17.3) | 107 / 18.0<br>(115 / 19.9) | 107 / 18.0<br>(115 / 19.9) | 107 / 18.0<br>(115 / 19.9) |
| `mathri_rootnf_p0_f64_x4` | (0, π/2] × ±{1, 2, 3, 4} | 81.5 / 8.7<br>(90.3 / 9.8) | 135 / 19.7<br>(144 / 21.1) | 135 / 19.7<br>(142 / 21.0) | 135 / 19.8<br>(142 / 21.1) |
| | All (log-uniform) | 122 / 17.8<br>(139 / 19.5) | 138 / 20.8<br>(146 / 22.1) | 138 / 20.8<br>(145 / 22.1) | 138 / 20.8<br>(146 / 22.1) |
| `mathri_rootnf_p0_f64_x8` | (0, π/2] × ±{1, 2, 3, 4} | 108 / 8.7<br>(120 / 9.5) | 180 / 16.9<br>(190 / 17.8) | 181 / 16.9<br>(190 / 17.8) | 180 / 16.9<br>(190 / 17.8) |
| | All (log-uniform) | 176 / 16.9<br>(199 / 19.1) | 188 / 18.0<br>(197 / 18.8) | 187 / 18.0<br>(197 / 18.9) | 187 / 18.0<br>(196 / 18.8) |
| `mathri_rootnf_p0_f64_x16` | (0, π/2] × ±{1, 2, 3, 4} | 147 / 8.1<br>(172 / 9.1) | 254 / 14.7<br>(263 / 15.6) | 254 / 14.8<br>(265 / 15.7) | 254 / 14.9<br>(265 / 15.6) |
| | All (log-uniform) | 328 / 20.0<br>(385 / 22.6) | 269 / 15.8<br>(280 / 16.8) | 269 / 15.9<br>(280 / 16.6) | 270 / 16.0<br>(281 / 16.5) |
| `mathri_rootnf_p7` | (0, π/2] × ±{1, 2, 3, 4} | 62.0 / 8.5<br>(69.5 / 9.0) | 106 / 17.3<br>(114 / 18.9) | 106 / 17.3<br>(114 / 18.9) | 106 / 17.3<br>(114 / 19.0) |
| | All (log-uniform) | 76.9 / 15.6<br>(88.0 / 16.7) | 107 / 18.2<br>(115 / 19.9) | 107 / 18.2<br>(115 / 19.9) | 107 / 18.2<br>(115 / 19.9) |
| `mathri_rootnf_p7_x4` | (0, π/2] × ±{1, 2, 3, 4} | 79.5 / 8.3<br>(86.4 / 9.2) | 134 / 19.8<br>(142 / 21.0) | 134 / 19.8<br>(142 / 21.0) | 134 / 19.8<br>(142 / 21.0) |
| | All (log-uniform) | 121 / 17.5<br>(137 / 19.1) | 138 / 20.8<br>(145 / 22.2) | 138 / 20.8<br>(145 / 22.2) | 138 / 20.9<br>(146 / 22.2) |
| `mathri_rootnf_p7_x8` | (0, π/2] × ±{1, 2, 3, 4} | 105 / 8.3<br>(114 / 8.7) | 181 / 17.0<br>(190 / 17.8) | 181 / 17.0<br>(190 / 17.7) | 180 / 17.0<br>(189 / 17.8) |
| | All (log-uniform) | 178 / 17.1<br>(198 / 18.7) | 187 / 18.0<br>(197 / 18.9) | 188 / 18.0<br>(197 / 18.9) | 188 / 18.0<br>(197 / 18.9) |
| `mathri_rootnf_p7_x16` | (0, π/2] × ±{1, 2, 3, 4} | 145 / 7.9<br>(164 / 8.5) | 254 / 14.9<br>(266 / 15.8) | 254 / 14.8<br>(263 / 15.8) | 253 / 14.8<br>(267 / 15.9) |
| | All (log-uniform) | 330 / 19.6<br>(385 / 22.5) | 269 / 15.9<br>(282 / 16.7) | 269 / 15.8<br>(281 / 16.7) | 268 / 15.8<br>(280 / 16.6) |
| `mathri_rootnf_p14` | (0, π/2] × ±{1, 2, 3, 4} | 78.9 / 9.5<br>(102 / 13.0) | 106 / 17.4<br>(114 / 18.9) | 106 / 17.3<br>(114 / 19.0) | 106 / 17.4<br>(114 / 18.9) |
| | All (log-uniform) | 89.6 / 16.3<br>(112 / 17.6) | 107 / 18.3<br>(114 / 20.1) | 107 / 18.3<br>(114 / 20.1) | 107 / 18.3<br>(114 / 20.1) |
| `mathri_rootnf_p14_x4` | (0, π/2] × ±{1, 2, 3, 4} | 69.7 / 6.4<br>(90.2 / 7.7) | 137 / 19.8<br>(145 / 21.1) | 136 / 19.8<br>(145 / 21.1) | 136 / 19.8<br>(145 / 21.0) |
| | All (log-uniform) | 111 / 15.7<br>(135 / 16.7) | 140 / 20.9<br>(149 / 22.2) | 140 / 20.9<br>(149 / 22.2) | 140 / 20.9<br>(149 / 22.2) |
| `mathri_rootnf_p14_x8` | (0, π/2] × ±{1, 2, 3, 4} | 96.3 / 6.7<br>(120 / 7.9) | 181 / 17.0<br>(189 / 17.8) | 181 / 17.0<br>(190 / 17.8) | 181 / 17.0<br>(190 / 17.8) |
| | All (log-uniform) | 156 / 14.9<br>(181 / 15.9) | 188 / 18.1<br>(197 / 19.0) | 188 / 18.1<br>(197 / 19.0) | 188 / 18.1<br>(197 / 19.0) |
| `mathri_rootnf_p14_x16` | (0, π/2] × ±{1, 2, 3, 4} | 125 / 6.2<br>(144 / 7.1) | 256 / 15.2<br>(264 / 15.6) | 255 / 15.2<br>(264 / 15.8) | 256 / 15.1<br>(266 / 15.8) |
| | All (log-uniform) | 284 / 16.8<br>(325 / 18.8) | 271 / 16.1<br>(283 / 16.8) | 270 / 16.0<br>(281 / 16.9) | 271 / 16.0<br>(284 / 16.8) |
| `mathri_rootnf_p14_f64` | (0, π/2] × ±{1, 2, 3, 4} | 61.8 / 8.2<br>(67.5 / 8.6) | 106 / 17.1<br>(114 / 18.8) | 106 / 17.2<br>(114 / 18.8) | 106 / 17.1<br>(114 / 18.8) |
| | All (log-uniform) | 76.5 / 15.4<br>(85.7 / 16.4) | 107 / 18.1<br>(115 / 19.8) | 107 / 18.0<br>(115 / 19.8) | 107 / 18.0<br>(115 / 19.8) |
| `mathri_rootnf_in` | (0, π/2] × ±{1, 2, 3, 4} | 66.9 / 13.8<br>(76.9 / 15.0) | 154 / 154<br>(163 / 163) | 155 / 154<br>(163 / 163) | 155 / 154<br>(163 / 163) |
| | All (log-uniform) | 103 / 60.1<br>(111 / 64.5) | 178 / 180<br>(185 / 187) | 178 / 179<br>(186 / 186) | 178 / 179<br>(185 / 186) |
| `mathri_rootnf_in_x4` | (0, π/2] × ±{1, 2, 3, 4} | 89.3 / 13.5<br>(102 / 15.2) | 193 / 49.2<br>(208 / 52.8) | 193 / 49.1<br>(209 / 52.9) | 194 / 49.2<br>(209 / 52.6) |
| | All (log-uniform) | 192 / 41.5<br>(199 / 42.6) | 289 / 72.8<br>(298 / 75.3) | 289 / 72.7<br>(299 / 75.6) | 289 / 72.6<br>(299 / 75.7) |
| `mathri_rootnf_in_x8` | (0, π/2] × ±{1, 2, 3, 4} | 124 / 12.3<br>(135 / 13.4) | 224 / 27.7<br>(234 / 28.8) | 224 / 27.9<br>(234 / 28.7) | 225 / 27.6<br>(236 / 28.7) |
| | All (log-uniform) | 339 / 40.9<br>(349 / 42.1) | 433 / 53.8<br>(441 / 54.4) | 434 / 53.9<br>(442 / 54.7) | 434 / 53.6<br>(441 / 54.7) |
| `mathri_rootnf_in_x16` | (0, π/2] × ±{1, 2, 3, 4} | 210 / 12.3<br>(221 / 13.0) | 322 / 20.1<br>(339 / 21.1) | 321 / 20.0<br>(339 / 21.2) | 321 / 20.1<br>(339 / 21.1) |
| | All (log-uniform) | 651 / 40.7<br>(665 / 41.6) | 775 / 48.6<br>(792 / 49.8) | 773 / 48.8<br>(790 / 49.7) | 774 / 48.8<br>(790 / 49.8) |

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
