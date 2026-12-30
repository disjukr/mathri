# `mathri_j0f_*`, `mathri_j1f_*`, `mathri_y0f_*`, `mathri_y1f_*` and the binary64 `mathri_j0_*`, `mathri_j1_*`, `mathri_y0_*`, `mathri_y1_*`: `J₀`, `J₁`, `Y₀`, `Y₁`

The Bessel functions of the first and the second kind of the orders 0 and 1, `J_n(x) = 1/π·∫₀^π cos(n·t - x·sin t) dt` and
`Y_n(x)` for `x > 0`: the two solutions of `x²y″ + xy′ + (x² - n²)y = 0` that go as `√(2/(πx))` times the cosine and the sine of
`x - (2n + 1)π/4` for large `x`. They oscillate, with infinitely many zeros. The names are those of POSIX, which has them in
`double` only.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| glibc `j0f` | [-π/2, π/2] | 45.6 / 20.1 | 45.8 / 20.1 | 45.8 / 20.1 | 45.6 / 20.1 |
| | All (log-uniform) | 82.8 / 64.9 | 113 / 126 | 129 / 125 | 130 / 126 |
| musl `j0f` | [-π/2, π/2] | 46.8 / 10.0 | 46.8 / 10.0 | 46.8 / 10.0 | 46.4 / 9.0 |
| | All (log-uniform) | 293 / 241 | 295 / 240 | 296 / 240 | 294 / 239 |
| GSL `gsl_sf_bessel_J0` | [-π/2, π/2] | 108 / 38.2 | 107 / 38.1 | 107 / 38.0 | 107 / 38.1 |
| | All (log-uniform) | 189 / 101 | 189 / 101 | 189 / 101 | 189 / 101 |
| Cephes `j0f` | [-π/2, π/2] | 30.1 / 10.0 | 29.8 / 10.0 | 29.9 / 10.0 | 29.8 / 10.0 |
| | All (log-uniform) | 57.6 / 38.9 | 57.4 / 37.0 | 57.4 / 37.0 | 57.4 / 36.9 |
| pxfm `f_j0f` | [-π/2, π/2] | 52.5 / 22.3 | 52.5 / 22.4 | 52.5 / 22.4 | 52.4 / 22.4 |
| | All (log-uniform) | 83.3 / 36.7 | 83.2 / 37.0 | 83.2 / 36.9 | 83.3 / 36.8 |
| `mathri_j0f_p0` | [-π/2, π/2] | 50.7 / 8.3<br>(57.6 / 10.4) | 131 / 134<br>(141 / 140) | 131 / 134<br>(140 / 140) | 131 / 134<br>(140 / 140) |
| | All (log-uniform) | 73.5 / 20.2<br>(78.8 / 21.4) | 150 / 149<br>(159 / 158) | 150 / 149<br>(159 / 158) | 150 / 149<br>(159 / 158) |
| `mathri_j0f_p0_x4` | [-π/2, π/2] | 86.3 / 10.4<br>(91.5 / 11.8) | 167 / 42.9<br>(170 / 45.0) | 167 / 43.0<br>(170 / 43.9) | 167 / 43.1<br>(169 / 44.0) |
| | All (log-uniform) | 120 / 17.9<br>(132 / 21.1) | 203 / 52.3<br>(212 / 54.4) | 204 / 52.4<br>(212 / 54.6) | 204 / 52.5<br>(212 / 54.5) |
| `mathri_j0f_p0_x8` | [-π/2, π/2] | 138 / 11.5<br>(145 / 12.1) | 230 / 27.2<br>(237 / 28.1) | 229 / 27.1<br>(237 / 28.0) | 229 / 27.1<br>(237 / 28.0) |
| | All (log-uniform) | 192 / 17.4<br>(209 / 21.0) | 283 / 34.4<br>(316 / 39.1) | 284 / 34.3<br>(316 / 39.2) | 284 / 34.3<br>(316 / 39.2) |
| `mathri_j0f_p0_x16` | [-π/2, π/2] | 197 / 10.6<br>(235 / 13.2) | 311 / 18.9<br>(337 / 20.5) | 311 / 18.9<br>(337 / 20.6) | 311 / 18.9<br>(337 / 20.6) |
| | All (log-uniform) | 300 / 16.3<br>(392 / 23.6) | 404 / 25.0<br>(513 / 31.4) | 404 / 24.9<br>(513 / 31.4) | 405 / 25.0<br>(512 / 31.4) |
| glibc `j1f` | [-π/2, π/2] | 43.1 / 10.3 | 43.2 / 10.3 | 42.6 / 10.3 | 43.2 / 10.3 |
| | All (log-uniform) | 103 / 67.3 | 137 / 129 | 137 / 129 | 137 / 129 |
| musl `j1f` | [-π/2, π/2] | 49.3 / 8.0 | 49.2 / 8.0 | 49.0 / 8.0 | 49.2 / 8.0 |
| | All (log-uniform) | 294 / 240 | 297 / 240 | 296 / 239 | 296 / 240 |
| GSL `gsl_sf_bessel_J1` | [-π/2, π/2] | 130 / 39.3 | 130 / 39.1 | 130 / 38.9 | 130 / 39.1 |
| | All (log-uniform) | 197 / 103 | 198 / 103 | 198 / 103 | 198 / 103 |
| Cephes `j1f` | [-π/2, π/2] | 30.0 / 9.0 | 30.7 / 9.0 | 30.3 / 9.0 | 30.6 / 9.0 |
| | All (log-uniform) | 64.1 / 39.8 | 64.6 / 38.3 | 64.6 / 38.2 | 64.7 / 38.2 |
| pxfm `f_j1f` | [-π/2, π/2] | 65.7 / 30.2 | 65.9 / 30.1 | 65.9 / 30.1 | 66.1 / 30.0 |
| | All (log-uniform) | 83.4 / 35.5 | 83.3 / 35.3 | 83.3 / 35.4 | 83.4 / 35.4 |
| `mathri_j1f_p0` | [-π/2, π/2] | 53.6 / 9.0<br>(58.9 / 10.7) | 134 / 133<br>(141 / 141) | 134 / 133<br>(140 / 141) | 133 / 133<br>(141 / 141) |
| | All (log-uniform) | 75.5 / 20.8<br>(81.0 / 22.3) | 152 / 151<br>(157 / 158) | 152 / 151<br>(158 / 158) | 152 / 151<br>(158 / 158) |
| `mathri_j1f_p0_x4` | [-π/2, π/2] | 88.9 / 10.8<br>(93.4 / 12.1) | 169 / 43.5<br>(171 / 44.4) | 169 / 43.4<br>(171 / 44.3) | 169 / 43.5<br>(171 / 44.3) |
| | All (log-uniform) | 120 / 18.1<br>(133 / 21.3) | 200 / 51.9<br>(212 / 54.8) | 201 / 51.6<br>(212 / 55.0) | 200 / 51.8<br>(212 / 54.9) |
| `mathri_j1f_p0_x8` | [-π/2, π/2] | 137 / 11.8<br>(146 / 12.3) | 229 / 27.3<br>(236 / 28.1) | 230 / 27.3<br>(237 / 28.0) | 229 / 27.3<br>(236 / 28.1) |
| | All (log-uniform) | 191 / 17.3<br>(218 / 20.6) | 282 / 34.4<br>(318 / 39.3) | 282 / 34.4<br>(318 / 39.4) | 282 / 34.3<br>(318 / 39.4) |
| `mathri_j1f_p0_x16` | [-π/2, π/2] | 213 / 10.8<br>(241 / 13.7) | 318 / 19.3<br>(348 / 21.3) | 322 / 19.6<br>(348 / 21.3) | 321 / 19.6<br>(348 / 21.3) |
| | All (log-uniform) | 302 / 16.8<br>(385 / 23.0) | 417 / 25.6<br>(503 / 30.9) | 415 / 25.6<br>(503 / 31.0) | 417 / 25.6<br>(503 / 30.9) |
| glibc `y0f` | (0, π/2] | 96.8 / 37.9 | 109 / 52.1 | 109 / 52.2 | 109 / 52.1 |
| | All (log-uniform) | 116 / 69.7 | 154 / 131 | 154 / 130 | 155 / 131 |
| musl `y0f` | (0, π/2] | 57.6 / 23.0 | 56.9 / 23.0 | 56.9 / 23.0 | 57.0 / 23.0 |
| | All (log-uniform) | 311 / 244 | 312 / 243 | 311 / 243 | 313 / 244 |
| GSL `gsl_sf_bessel_Y0` | (0, π/2] | 133 / 85.1 | 133 / 85.1 | 133 / 85.1 | 133 / 85.1 |
| | All (log-uniform) | 150 / 85.0 | 150 / 85.0 | 150 / 84.8 | 150 / 84.9 |
| Cephes `y0f` | (0, π/2] | 101 / 39.1 | 101 / 39.5 | 101 / 39.6 | 101 / 39.7 |
| | All (log-uniform) | 110 / 48.1 | 110 / 47.8 | 110 / 47.6 | 110 / 47.5 |
| pxfm `f_y0f` | (0, π/2] | 51.7 / 16.2 | 51.4 / 15.9 | 51.4 / 15.9 | 51.4 / 16.0 |
| | All (log-uniform) | 101 / 34.8 | 101 / 34.7 | 101 / 34.6 | 101 / 34.6 |
| `mathri_y0f_p0` | (0, π/2] | 56.2 / 16.4<br>(62.6 / 18.1) | 136 / 136<br>(141 / 140) | 136 / 136<br>(141 / 141) | 136 / 136<br>(141 / 140) |
| | All (log-uniform) | 71.2 / 21.1<br>(75.2 / 22.4) | 146 / 146<br>(152 / 152) | 146 / 146<br>(152 / 152) | 146 / 145<br>(152 / 152) |
| `mathri_y0f_p0_x4` | (0, π/2] | 104 / 16.2<br>(116 / 19.0) | 186 / 47.3<br>(198 / 51.0) | 187 / 47.4<br>(198 / 51.1) | 186 / 47.4<br>(198 / 51.1) |
| | All (log-uniform) | 100 / 15.0<br>(113 / 18.5) | 185 / 47.5<br>(198 / 51.1) | 185 / 47.6<br>(198 / 51.0) | 185 / 47.5<br>(198 / 51.1) |
| `mathri_y0f_p0_x8` | (0, π/2] | 169 / 16.1<br>(189 / 18.3) | 265 / 31.7<br>(282 / 33.8) | 266 / 31.7<br>(282 / 33.7) | 266 / 31.6<br>(281 / 33.9) |
| | All (log-uniform) | 166 / 15.2<br>(193 / 19.4) | 261 / 31.7<br>(299 / 36.9) | 261 / 31.7<br>(299 / 36.9) | 261 / 31.7<br>(299 / 37.0) |
| `mathri_y0f_p0_x16` | (0, π/2] | 269 / 15.4<br>(322 / 18.6) | 379 / 23.3<br>(424 / 26.0) | 379 / 23.3<br>(425 / 26.1) | 379 / 23.3<br>(425 / 26.1) |
| | All (log-uniform) | 284 / 16.1<br>(348 / 20.3) | 388 / 24.0<br>(473 / 29.1) | 389 / 24.0<br>(474 / 29.1) | 387 / 24.0<br>(474 / 29.2) |
| glibc `y1f` | (0, π/2] | 68.7 / 25.0 | 68.7 / 25.0 | 68.6 / 25.1 | 68.6 / 25.1 |
| | All (log-uniform) | 104 / 72.1 | 142 / 131 | 142 / 131 | 143 / 131 |
| musl `y1f` | (0, π/2] | 62.7 / 20.0 | 62.6 / 20.0 | 62.7 / 20.0 | 62.3 / 20.0 |
| | All (log-uniform) | 300 / 241 | 303 / 242 | 301 / 241 | 302 / 242 |
| GSL `gsl_sf_bessel_Y1` | (0, π/2] | 179 / 93.7 | 178 / 93.8 | 178 / 93.8 | 178 / 93.8 |
| | All (log-uniform) | 134 / 74.4 | 135 / 75.3 | 135 / 75.2 | 135 / 75.0 |
| Cephes `y1f` | (0, π/2] | 100 / 38.0 | 100 / 39.1 | 101 / 38.6 | 100 / 38.7 |
| | All (log-uniform) | 111 / 47.1 | 110 / 46.2 | 110 / 46.2 | 110 / 47.2 |
| pxfm `f_y1f` | (0, π/2] | 53.3 / 15.9 | 53.3 / 15.8 | 53.3 / 15.8 | 53.3 / 15.8 |
| | All (log-uniform) | 105 / 39.2 | 105 / 39.2 | 105 / 39.2 | 105 / 39.2 |
| `mathri_y1f_p0` | (0, π/2] | 56.4 / 16.4<br>(64.0 / 18.1) | 136 / 136<br>(143 / 142) | 136 / 136<br>(143 / 142) | 136 / 136<br>(143 / 142) |
| | All (log-uniform) | 72.0 / 21.2<br>(77.8 / 22.6) | 147 / 147<br>(155 / 154) | 147 / 147<br>(155 / 154) | 147 / 147<br>(155 / 154) |
| `mathri_y1f_p0_x4` | (0, π/2] | 105 / 16.4<br>(116 / 19.5) | 191 / 48.9<br>(198 / 51.0) | 190 / 48.7<br>(197 / 51.0) | 191 / 48.9<br>(198 / 51.0) |
| | All (log-uniform) | 102 / 15.3<br>(115 / 18.9) | 186 / 47.3<br>(201 / 52.2) | 186 / 47.2<br>(201 / 52.1) | 186 / 47.2<br>(201 / 52.2) |
| `mathri_y1f_p0_x8` | (0, π/2] | 172 / 16.7<br>(192 / 18.7) | 271 / 32.2<br>(287 / 34.4) | 271 / 32.2<br>(286 / 34.3) | 270 / 32.2<br>(287 / 34.2) |
| | All (log-uniform) | 173 / 15.5<br>(202 / 19.8) | 266 / 32.2<br>(302 / 37.2) | 267 / 32.2<br>(302 / 37.2) | 267 / 32.3<br>(302 / 37.2) |
| `mathri_y1f_p0_x16` | (0, π/2] | 272 / 15.7<br>(329 / 19.0) | 384 / 23.4<br>(439 / 26.9) | 383 / 23.5<br>(439 / 26.9) | 382 / 23.4<br>(438 / 26.9) |
| | All (log-uniform) | 286 / 16.2<br>(356 / 21.3) | 390 / 24.1<br>(483 / 29.6) | 391 / 24.2<br>(484 / 29.5) | 391 / 24.2<br>(484 / 29.6) |
| Apple `j0` | [-π/2, π/2] | 43.7 / 17.8 | 43.8 / 17.4 | 43.8 / 17.5 | 43.3 / 17.6 |
| | All (log-uniform) | 92.9 / 74.3 | 92.8 / 73.2 | 92.4 / 73.2 | 92.4 / 73.2 |
| glibc `j0` | [-π/2, π/2] | 45.5 / 20.8 | 46.0 / 20.6 | 46.0 / 20.7 | 46.0 / 20.6 |
| | All (log-uniform) | 228 / 205 | 346 / 337 | 352 / 343 | 352 / 343 |
| musl `j0` | [-π/2, π/2] | 49.4 / 12.0 | 49.1 / 12.0 | 49.2 / 11.0 | 49.1 / 12.0 |
| | All (log-uniform) | 455 / 403 | 458 / 402 | 458 / 404 | 457 / 404 |
| GSL `gsl_sf_bessel_J0` | [-π/2, π/2] | 101 / 37.3 | 102 / 37.5 | 102 / 37.4 | 102 / 37.5 |
| | All (log-uniform) | 163 / 90.0 | 165 / 89.8 | 165 / 89.8 | 164 / 89.7 |
| Cephes `j0` | [-π/2, π/2] | 48.3 / 18.0 | 48.2 / 18.0 | 48.2 / 18.0 | 48.2 / 18.0 |
| | All (log-uniform) | 76.8 / 49.3 | 76.9 / 47.9 | 76.7 / 49.3 | 77.0 / 47.2 |
| pxfm `f_j0` | [-π/2, π/2] | 106 / 48.3 | 106 / 47.9 | 106 / 47.8 | 106 / 47.8 |
| | All (log-uniform) | 121 / 61.5 | 123 / 62.8 | 123 / 63.0 | 122 / 62.9 |
| `mathri_j0_p0` | [-π/2, π/2] | 47.3 / 8.2<br>(60.4 / 15.0) | 130 / 130<br>(138 / 141) | 130 / 130<br>(138 / 141) | 130 / 130<br>(138 / 141) |
| | All (log-uniform) | 96.5 / 31.4<br>(106 / 45.0) | 175 / 177<br>(186 / 187) | 175 / 177<br>(186 / 187) | 175 / 177<br>(186 / 187) |
| `mathri_j0_p0_x2` | [-π/2, π/2] | 60.8 / 9.5<br>(71.2 / 12.7) | 141 / 71.7<br>(154 / 78.6) | 141 / 71.7<br>(154 / 78.5) | 141 / 71.7<br>(153 / 78.3) |
| | All (log-uniform) | 146 / 46.2<br>(159 / 57.5) | 232 / 118<br>(244 / 124) | 232 / 118<br>(244 / 124) | 232 / 117<br>(245 / 124) |
| `mathri_j0_p0_x4` | [-π/2, π/2] | 97.9 / 14.2<br>(109 / 15.1) | 181 / 41.9<br>(196 / 46.1) | 181 / 42.0<br>(196 / 46.1) | 181 / 41.9<br>(196 / 46.0) |
| | All (log-uniform) | 244 / 45.8<br>(307 / 59.9) | 337 / 82.2<br>(402 / 98.0) | 337 / 82.1<br>(402 / 98.1) | 337 / 82.1<br>(403 / 98.1) |
| `mathri_j0_p0_x8` | [-π/2, π/2] | 118 / 10.7<br>(138 / 12.1) | 212 / 25.6<br>(232 / 28.2) | 212 / 25.6<br>(232 / 28.2) | 213 / 25.6<br>(231 / 28.3) |
| | All (log-uniform) | 419 / 47.1<br>(521 / 59.8) | 529 / 65.2<br>(624 / 77.3) | 529 / 65.2<br>(624 / 77.3) | 530 / 65.2<br>(624 / 77.4) |
| Apple `j1` | [-π/2, π/2] | 39.6 / 9.0 | 39.5 / 9.0 | 39.5 / 9.0 | 39.5 / 8.4 |
| | All (log-uniform) | 101 / 74.6 | 101 / 73.0 | 101 / 73.2 | 101 / 73.2 |
| glibc `j1` | [-π/2, π/2] | 45.2 / 10.0 | 44.8 / 10.0 | 44.9 / 10.0 | 44.9 / 10.0 |
| | All (log-uniform) | 239 / 205 | 358 / 344 | 358 / 344 | 358 / 343 |
| musl `j1` | [-π/2, π/2] | 49.5 / 10.0 | 50.4 / 10.0 | 50.7 / 10.0 | 50.5 / 10.0 |
| | All (log-uniform) | 460 / 406 | 462 / 407 | 464 / 407 | 462 / 407 |
| GSL `gsl_sf_bessel_J1` | [-π/2, π/2] | 125 / 37.3 | 125 / 37.3 | 125 / 37.4 | 125 / 37.3 |
| | All (log-uniform) | 182 / 92.3 | 182 / 92.2 | 183 / 92.2 | 183 / 92.3 |
| Cephes `j1` | [-π/2, π/2] | 54.9 / 17.0 | 55.0 / 17.0 | 55.0 / 17.0 | 55.0 / 17.0 |
| | All (log-uniform) | 94.3 / 57.9 | 94.4 / 53.8 | 94.3 / 54.8 | 94.3 / 54.7 |
| pxfm `f_j1` | [-π/2, π/2] | 125 / 45.5 | 125 / 44.6 | 125 / 44.9 | 125 / 44.9 |
| | All (log-uniform) | 646 / 614 | 644 / 604 | 646 / 608 | 643 / 604 |
| `mathri_j1_p0` | [-π/2, π/2] | 51.6 / 9.6<br>(64.4 / 15.7) | 136 / 136<br>(150 / 149) | 136 / 136<br>(150 / 148) | 133 / 133<br>(150 / 149) |
| | All (log-uniform) | 101 / 33.4<br>(110 / 46.8) | 179 / 180<br>(192 / 193) | 179 / 180<br>(192 / 193) | 179 / 180<br>(192 / 193) |
| `mathri_j1_p0_x2` | [-π/2, π/2] | 65.5 / 10.1<br>(77.4 / 13.4) | 147 / 73.7<br>(160 / 82.8) | 147 / 73.6<br>(160 / 82.1) | 147 / 73.6<br>(160 / 82.8) |
| | All (log-uniform) | 150 / 46.6<br>(162 / 58.2) | 237 / 120<br>(250 / 128) | 237 / 120<br>(250 / 128) | 237 / 120<br>(250 / 128) |
| `mathri_j1_p0_x4` | [-π/2, π/2] | 104 / 14.6<br>(117 / 15.9) | 187 / 43.4<br>(202 / 47.4) | 187 / 43.4<br>(202 / 47.4) | 187 / 43.4<br>(202 / 47.4) |
| | All (log-uniform) | 251 / 46.5<br>(313 / 61.1) | 341 / 82.6<br>(400 / 97.5) | 341 / 82.6<br>(400 / 97.6) | 341 / 82.5<br>(400 / 97.6) |
| `mathri_j1_p0_x8` | [-π/2, π/2] | 123 / 11.3<br>(142 / 12.6) | 221 / 26.6<br>(238 / 28.8) | 221 / 26.5<br>(238 / 28.7) | 221 / 26.7<br>(238 / 28.7) |
| | All (log-uniform) | 423 / 47.4<br>(524 / 60.0) | 534 / 65.5<br>(629 / 77.5) | 534 / 65.4<br>(629 / 77.4) | 534 / 65.6<br>(629 / 77.5) |
| Apple `y0` | (0, π/2] | 77.3 / 35.8 | 77.1 / 34.6 | 77.1 / 34.7 | 77.2 / 34.8 |
| | All (log-uniform) | 119 / 60.6 | 119 / 59.0 | 119 / 59.0 | 119 / 58.9 |
| glibc `y0` | (0, π/2] | 102 / 37.2 | 102 / 37.3 | 102 / 37.2 | 102 / 37.3 |
| | All (log-uniform) | 261 / 208 | 375 / 346 | 375 / 348 | 364 / 342 |
| musl `y0` | (0, π/2] | 62.1 / 30.9 | 62.1 / 30.9 | 62.1 / 29.9 | 62.1 / 30.9 |
| | All (log-uniform) | 473 / 405 | 486 / 406 | 477 / 405 | 476 / 406 |
| GSL `gsl_sf_bessel_Y0` | (0, π/2] | 127 / 83.8 | 127 / 83.8 | 127 / 83.8 | 127 / 83.8 |
| | All (log-uniform) | 77.6 / 45.8 | 77.0 / 46.4 | 77.2 / 46.5 | 77.1 / 46.5 |
| Cephes `y0` | (0, π/2] | 111 / 88.3 | 111 / 92.9 | 111 / 92.3 | 111 / 91.3 |
| | All (log-uniform) | 120 / 76.7 | 121 / 73.4 | 121 / 71.3 | 121 / 73.5 |
| pxfm `f_y0` | (0, π/2] | 144 / 83.7 | 144 / 83.8 | 144 / 83.7 | 144 / 83.6 |
| | All (log-uniform) | 194 / 94.8 | 194 / 95.0 | 194 / 94.8 | 194 / 94.9 |
| `mathri_y0_p0` | (0, π/2] | 74.7 / 19.1<br>(86.0 / 27.8) | 155 / 157<br>(167 / 169) | 155 / 156<br>(167 / 169) | 153 / 154<br>(167 / 169) |
| | All (log-uniform) | 117 / 35.9<br>(136 / 57.5) | 197 / 198<br>(217 / 217) | 197 / 198<br>(217 / 217) | 197 / 198<br>(217 / 218) |
| `mathri_y0_p0_x2` | (0, π/2] | 100 / 25.8<br>(118 / 34.8) | 186 / 93.6<br>(204 / 104) | 186 / 93.6<br>(205 / 104) | 186 / 93.6<br>(204 / 104) |
| | All (log-uniform) | 162 / 52.9<br>(186 / 70.5) | 252 / 127<br>(277 / 140) | 252 / 127<br>(277 / 140) | 252 / 127<br>(277 / 140) |
| `mathri_y0_p0_x4` | (0, π/2] | 142 / 26.9<br>(194 / 37.4) | 239 / 56.3<br>(287 / 68.9) | 239 / 56.2<br>(288 / 68.9) | 240 / 56.3<br>(287 / 69.1) |
| | All (log-uniform) | 266 / 53.9<br>(348 / 75.0) | 365 / 88.3<br>(453 / 111) | 364 / 88.3<br>(453 / 111) | 364 / 88.3<br>(453 / 111) |
| `mathri_y0_p0_x8` | (0, π/2] | 219 / 24.0<br>(328 / 36.4) | 324 / 39.5<br>(418 / 51.9) | 320 / 39.2<br>(420 / 51.9) | 322 / 39.3<br>(420 / 51.8) |
| | All (log-uniform) | 472 / 54.0<br>(643 / 76.3) | 584 / 71.8<br>(746 / 92.9) | 584 / 71.7<br>(746 / 92.8) | 585 / 71.8<br>(746 / 92.7) |
| Apple `y1` | (0, π/2] | 70.5 / 34.8 | 70.5 / 34.1 | 70.5 / 34.1 | 70.4 / 34.2 |
| | All (log-uniform) | 101 / 57.4 | 101 / 55.6 | 101 / 55.6 | 100 / 55.5 |
| glibc `y1` | (0, π/2] | 99.7 / 29.5 | 99.7 / 29.5 | 99.7 / 29.5 | 99.8 / 29.5 |
| | All (log-uniform) | 244 / 205 | 360 / 344 | 360 / 343 | 361 / 344 |
| musl `y1` | (0, π/2] | 65.5 / 27.0 | 65.5 / 27.0 | 65.7 / 26.2 | 65.3 / 26.3 |
| | All (log-uniform) | 460 / 403 | 464 / 404 | 461 / 404 | 460 / 404 |
| GSL `gsl_sf_bessel_Y1` | (0, π/2] | 172 / 90.2 | 172 / 90.2 | 172 / 90.2 | 172 / 90.3 |
| | All (log-uniform) | 59.3 / 36.6 | 59.6 / 37.8 | 59.8 / 38.1 | 59.6 / 37.7 |
| Cephes `y1` | (0, π/2] | 109 / 86.7 | 109 / 85.5 | 109 / 88.3 | 109 / 87.3 |
| | All (log-uniform) | 119 / 76.7 | 121 / 79.3 | 121 / 79.6 | 120 / 80.8 |
| pxfm `f_y1` | (0, π/2] | 132 / 72.6 | 131 / 72.2 | 131 / 72.3 | 131 / 72.2 |
| | All (log-uniform) | 196 / 98.3 | 196 / 98.3 | 196 / 98.3 | 196 / 98.4 |
| `mathri_y1_p0` | (0, π/2] | 72.5 / 19.1<br>(88.1 / 28.9) | 151 / 152<br>(170 / 170) | 151 / 152<br>(170 / 170) | 151 / 152<br>(170 / 170) |
| | All (log-uniform) | 105 / 33.1<br>(123 / 50.2) | 185 / 185<br>(206 / 205) | 185 / 185<br>(206 / 205) | 185 / 185<br>(206 / 205) |
| `mathri_y1_p0_x2` | (0, π/2] | 99.3 / 25.9<br>(118 / 35.3) | 185 / 93.7<br>(206 / 105) | 185 / 93.4<br>(205 / 105) | 185 / 93.5<br>(205 / 105) |
| | All (log-uniform) | 167 / 53.6<br>(188 / 69.4) | 253 / 128<br>(276 / 140) | 253 / 128<br>(276 / 140) | 253 / 128<br>(276 / 140) |
| `mathri_y1_p0_x4` | (0, π/2] | 143 / 27.4<br>(196 / 37.9) | 242 / 57.3<br>(292 / 70.3) | 242 / 57.2<br>(291 / 70.4) | 242 / 57.3<br>(292 / 70.3) |
| | All (log-uniform) | 284 / 60.8<br>(372 / 80.8) | 383 / 93.3<br>(475 / 116) | 384 / 93.3<br>(475 / 116) | 384 / 93.0<br>(474 / 116) |
| `mathri_y1_p0_x8` | (0, π/2] | 222 / 24.6<br>(330 / 36.7) | 327 / 39.9<br>(425 / 52.6) | 325 / 39.6<br>(426 / 52.7) | 323 / 39.8<br>(424 / 52.5) |
| | All (log-uniform) | 532 / 63.8<br>(703 / 84.5) | 649 / 79.8<br>(824 / 102) | 648 / 79.7<br>(825 / 103) | 647 / 79.8<br>(825 / 102) |

## What they promise

Each `_p0` is within an ulp at every finite `x` (`Y_n`: at every finite `x > 0`), next to the zeros and at the largest `x` too,
subnormal results included, with FMA and without, and with no axiom but Lean's three
(`Mathri/Special/BesselJ/F32/P0/Inst.lean`, `Mathri/Special/BesselJ/F64/P0/Inst.lean`). Near `0`, `Y₁(x) ≈ -2/(πx)` leaves the finite range; `-∞` is given only where the
value, or an ulp more, is beyond the largest finite one.

| | `±0` | `+∞` | `-∞` | `x < 0` |
|---|---|---|---|---|
| `J₀` | 1 | +0 | +0 | `J₀(-x)` |
| `J₁` | `±0` | +0 | -0 | `-J₁(-x)` |
| `Y₀`, `Y₁` | `-∞` | +0 | NaN | NaN, as `Y_n` is not real there |

NaN gives NaN. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The binary32 programs

`Mathri/Special/BesselJ/F32/Fn.lean`, in binary64, for `a = |x|`:

    Y, x < 1/2     two polynomials in x², one of them times log x
    a < 49/2       a polynomial about the centre of x's row
    a ≥ 49/2       an amplitude times the sine of the distance from the nearest zero

A row has a width of 1. Where the function has a zero in it, the row's centre `c` is the binary64 next to that zero, and the row gives
`f + (a - c)·h(a - c)` with the tiny `f`, the value at `c`. The subtraction is exact, so the result is as accurate relatively at the
zero as elsewhere.

For a large `a`, `J_n(a) = √(2/(πa))·β·cos θ` and `Y_n(a) = √(2/(πa))·β·sin θ` with `θ = a + φ - (2n + 1)π/4`; `β` and `φ` are
polynomials in `1/a`. The tables of `sinf` give `a` minus the nearest zero of the leading term, modulo `π`, as a 64-bit integer;
`φ` is added to it in binary64. That sum cancels next to a zero of the function, but never by more than the proof allows for.

One rounding to binary32 ends each program.

### The proof

* The rows are Taylor's expansions of a solution of the equation about the centre, with a bound of the rest from the equation
  itself (`Mathri/Special/BesselJ/Row.lean`), from enclosures of the values there (`Center.lean`).
* The asymptotic series comes from an integral, with a bound of its rest; `φ` and `β` are checked against it as polynomials
  (`asyOK` in `Asym.lean`).
* The relative error next to a zero needs a lower bound of the distance of every binary32 `x` from the zeros of
  `sin θ` or `cos θ`. `Mathri/Special/Real/Window.lean` proves it for blocks of consecutive floats by a descent as in Euclid's
  algorithm, and the certificates (`F32/Cert/Far…`) go through all blocks.
* The value before the last rounding is within `3/2·2^-26` relatively, or `2^-152`, and so its rounding is one of the two
  neighbours of the exact value (`Mathri/Special/F32/RndFar.lean`).

### Tests

`tests/ext_besselj.c` compares with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`), after a check of
MPFR's functions against the integral above and the Wronskian `J₁Y₀ - J₀Y₁ = 2/(πx)`.

## The binary64 programs

`Mathri/Special/BesselJ/F64/Fn.lean`, for `a = |x|`:

    Y, x < 1/2          polynomials in x²/4 and the logarithm as a pair
    a < 44              a row of a table: the function about a centre, as a pair
    a ≥ 44              √(2/(πa)) times the modulus and the sine of the phase, a function of its own
    J₁, a < 2^-60       x/2
    Y, x < 2^-1000      Y₀ (for Y₁ below 2^-449) by a scaled argument, out of line with the other special cases

**Rows.** A table has 128 rows of 16 words (16 KB a function). `J` has a row for each multiple of `π/8`, the nearest to `a`; `Y` has eight a binade from `1/2` to 4
and then those of `J`. A select picks the row of `Y`. A row holds a centre `c`, `f(c)` and `f'(c)` as pairs and eleven more coefficients of a polynomial in
`z = a - c`, which is exact. Where the function has a zero in the row, `c` is the binary64 next to it, so that the result is as accurate relatively at the
zero as elsewhere. The sum is a pair until the last addition.

**Far path.** `J_n(a)` and `Y_n(a)` are `√(2/(πa))·β·sin(a + φ + k·π/128)`, where `k` is 32, 224 or 160: `J₀` and `Y₀` share one function, `J₁` and `Y₁` another. The modulus
`β` is a polynomial in `1/a²`, the phase `φ` is `1/a` times one. The Payne–Hanek reduction of the FMA-free `sin` gives `a` modulo `π/128` as a pair; `φ` is a small pair beside it, and
the sine comes from the table of `sin` and `cos` at the multiples of `π/128`. The square root and the division are taken of a scaled `a`, so
that the largest arguments work like the others.

Within half a step of a multiple of `π` in the phase, where the zeros are, another function goes on (one argument in 128, by a branch). It takes `a + k·π/128`
from the integer reduction with its whole precision, adds `φ`, evaluated in pairs, and has the sine as an odd polynomial, so that its result is right relatively.

### The proof

* The rows are Taylor's expansions, as in binary32, with enclosures of 190 bits; `Mathri.IR.SL` bounds the rounding errors of the program by computation
  (`Ker.lean`, `Row.lean`). The certificates are `F64/Cert/Row…`.
* The asymptotic series is that of binary32 with more terms (`Asym64.lean`, `Cert/AsyF.lean`, `Cert/AsyC.lean`).
* The path next to the zeros needs a lower bound of the distance of every binary64 `x` from the zeros of the asymptotic form. Up to `2^63` it comes from a
  descent as in Euclid's algorithm for blocks of consecutive numbers (`Cert/Blk…`). From `2^63` on `φ(x)` is too small to matter, and the distance is that
  of `4x` from the multiples of `π`: the certificate of the library up to `x < 2^1023`, and a descent of its own for the last binade below `2^1024`, where `4x`
  is beyond that certificate (`Cert/PiTop.lean`).

### Tests

`tests/ext_besselj64.c` compares with MPFR in the four rounding modes, scalar and SPMD: everywhere, at the ends of the ranges, next to 500 zeros and then to zeros up to `3·10^13`,
at `2^63` and in the last binade.
