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
| `mathri_j0f_p0` | [-π/2, π/2] | 50.8 / 8.4<br>(56.9 / 10.3) | 131 / 131<br>(139 / 139) | 131 / 131<br>(139 / 139) | 131 / 131<br>(139 / 139) |
| | All (log-uniform) | 73.9 / 20.9<br>(79.0 / 22.1) | 149 / 150<br>(158 / 157) | 150 / 150<br>(158 / 157) | 150 / 150<br>(158 / 157) |
| `mathri_j0f_p0_x4` | [-π/2, π/2] | 86.3 / 10.3<br>(91.0 / 11.8) | 168 / 43.1<br>(166 / 43.4) | 168 / 43.0<br>(165 / 43.2) | 165 / 42.4<br>(168 / 43.2) |
| | All (log-uniform) | 120 / 18.3<br>(132 / 21.1) | 206 / 52.5<br>(214 / 54.4) | 206 / 52.2<br>(214 / 54.4) | 204 / 51.9<br>(214 / 54.6) |
| `mathri_j0f_p0_x8` | [-π/2, π/2] | 137 / 11.7<br>(144 / 12.1) | 230 / 27.2<br>(234 / 27.6) | 230 / 27.2<br>(234 / 27.6) | 230 / 27.3<br>(233 / 27.6) |
| | All (log-uniform) | 190 / 17.8<br>(211 / 20.6) | 284 / 34.3<br>(319 / 39.0) | 285 / 34.3<br>(320 / 39.1) | 284 / 34.4<br>(319 / 38.9) |
| `mathri_j0f_p0_x16` | [-π/2, π/2] | 194 / 10.6<br>(236 / 13.3) | 310 / 18.9<br>(349 / 21.1) | 308 / 19.0<br>(349 / 21.4) | 309 / 19.0<br>(348 / 21.2) |
| | All (log-uniform) | 300 / 17.2<br>(376 / 22.6) | 417 / 25.8<br>(493 / 30.4) | 418 / 25.9<br>(494 / 30.3) | 417 / 25.8<br>(493 / 30.3) |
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
| `mathri_j1f_p0` | [-π/2, π/2] | 53.5 / 9.1<br>(58.6 / 10.1) | 131 / 133<br>(140 / 141) | 131 / 133<br>(142 / 141) | 131 / 133<br>(140 / 141) |
| | All (log-uniform) | 75.0 / 21.0<br>(80.7 / 22.8) | 152 / 151<br>(158 / 158) | 152 / 151<br>(158 / 158) | 152 / 152<br>(159 / 158) |
| `mathri_j1f_p0_x4` | [-π/2, π/2] | 88.7 / 10.7<br>(93.6 / 12.2) | 171 / 43.7<br>(170 / 43.8) | 171 / 43.6<br>(167 / 42.9) | 168 / 43.1<br>(169 / 43.8) |
| | All (log-uniform) | 119 / 18.7<br>(132 / 21.5) | 205 / 52.6<br>(211 / 54.5) | 205 / 52.6<br>(210 / 54.0) | 203 / 52.1<br>(211 / 54.0) |
| `mathri_j1f_p0_x8` | [-π/2, π/2] | 139 / 12.0<br>(146 / 12.3) | 230 / 27.4<br>(236 / 28.0) | 231 / 27.4<br>(235 / 28.0) | 231 / 27.3<br>(236 / 28.1) |
| | All (log-uniform) | 193 / 18.2<br>(212 / 21.0) | 287 / 34.7<br>(319 / 38.9) | 286 / 34.7<br>(319 / 38.9) | 287 / 34.5<br>(320 / 38.9) |
| `mathri_j1f_p0_x16` | [-π/2, π/2] | 199 / 10.9<br>(239 / 13.6) | 315 / 19.2<br>(347 / 20.9) | 316 / 19.2<br>(347 / 20.9) | 316 / 19.2<br>(347 / 20.9) |
| | All (log-uniform) | 306 / 17.8<br>(377 / 22.4) | 423 / 26.0<br>(481 / 29.8) | 423 / 26.0<br>(484 / 29.7) | 423 / 26.0<br>(482 / 29.8) |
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
| `mathri_y0f_p0` | (0, π/2] | 56.0 / 16.6<br>(62.7 / 17.9) | 135 / 135<br>(142 / 141) | 135 / 135<br>(142 / 141) | 135 / 135<br>(141 / 141) |
| | All (log-uniform) | 70.9 / 21.4<br>(75.3 / 22.9) | 146 / 145<br>(152 / 152) | 146 / 145<br>(152 / 152) | 146 / 145<br>(152 / 149) |
| `mathri_y0f_p0_x4` | (0, π/2] | 104 / 16.9<br>(116 / 19.5) | 189 / 48.3<br>(199 / 52.0) | 190 / 48.5<br>(199 / 51.8) | 190 / 48.5<br>(200 / 51.8) |
| | All (log-uniform) | 100 / 15.8<br>(113 / 19.1) | 186 / 47.6<br>(200 / 51.5) | 186 / 47.6<br>(201 / 51.9) | 186 / 47.7<br>(200 / 51.7) |
| `mathri_y0f_p0_x8` | (0, π/2] | 170 / 16.4<br>(189 / 18.7) | 271 / 32.3<br>(284 / 34.2) | 272 / 32.4<br>(284 / 34.3) | 271 / 32.5<br>(284 / 34.1) |
| | All (log-uniform) | 167 / 15.7<br>(192 / 19.1) | 263 / 31.6<br>(288 / 34.8) | 263 / 31.7<br>(288 / 34.7) | 262 / 31.8<br>(288 / 34.8) |
| `mathri_y0f_p0_x16` | (0, π/2] | 283 / 16.6<br>(328 / 19.2) | 412 / 25.3<br>(440 / 26.9) | 412 / 25.4<br>(441 / 27.0) | 410 / 25.2<br>(440 / 27.0) |
| | All (log-uniform) | 296 / 17.4<br>(349 / 20.4) | 420 / 25.8<br>(463 / 28.3) | 420 / 25.9<br>(463 / 28.3) | 423 / 25.9<br>(463 / 28.3) |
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
| `mathri_y1f_p0` | (0, π/2] | 56.8 / 17.0<br>(64.3 / 18.4) | 136 / 135<br>(143 / 142) | 136 / 135<br>(143 / 142) | 137 / 135<br>(143 / 143) |
| | All (log-uniform) | 71.7 / 21.7<br>(77.6 / 23.2) | 147 / 146<br>(155 / 154) | 147 / 146<br>(155 / 154) | 147 / 146<br>(155 / 154) |
| `mathri_y1f_p0_x4` | (0, π/2] | 106 / 17.2<br>(117 / 19.6) | 194 / 49.3<br>(202 / 51.9) | 194 / 49.2<br>(200 / 51.5) | 193 / 49.4<br>(202 / 51.8) |
| | All (log-uniform) | 102 / 16.3<br>(115 / 19.4) | 190 / 48.4<br>(202 / 51.6) | 189 / 48.4<br>(202 / 51.7) | 189 / 48.5<br>(202 / 51.7) |
| `mathri_y1f_p0_x8` | (0, π/2] | 173 / 17.0<br>(192 / 19.0) | 272 / 32.6<br>(287 / 34.5) | 272 / 32.6<br>(288 / 34.5) | 273 / 32.6<br>(287 / 34.4) |
| | All (log-uniform) | 166 / 15.9<br>(195 / 19.4) | 271 / 32.6<br>(291 / 35.1) | 270 / 32.6<br>(292 / 35.2) | 271 / 32.6<br>(291 / 35.1) |
| `mathri_y1f_p0_x16` | (0, π/2] | 293 / 16.9<br>(337 / 19.7) | 414 / 25.6<br>(445 / 27.3) | 414 / 25.6<br>(445 / 27.3) | 414 / 25.6<br>(446 / 27.3) |
| | All (log-uniform) | 302 / 17.7<br>(357 / 20.8) | 424 / 26.2<br>(469 / 28.7) | 424 / 26.1<br>(470 / 28.8) | 423 / 26.1<br>(470 / 28.8) |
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
| `mathri_j0_p0` | [-π/2, π/2] | 47.5 / 8.2<br>(60.4 / 15.0) | 130 / 130<br>(138 / 143) | 128 / 130<br>(138 / 140) | 130 / 130<br>(138 / 140) |
| | All (log-uniform) | 101 / 35.0<br>(111 / 47.5) | 181 / 181<br>(192 / 193) | 180 / 181<br>(191 / 193) | 180 / 181<br>(191 / 193) |
| `mathri_j0_p0_x2` | [-π/2, π/2] | 60.4 / 11.2<br>(71.8 / 12.8) | 141 / 71.5<br>(152 / 78.5) | 141 / 71.5<br>(153 / 78.1) | 141 / 71.4<br>(154 / 77.6) |
| | All (log-uniform) | 146 / 46.2<br>(160 / 57.9) | 232 / 118<br>(245 / 124) | 232 / 118<br>(245 / 124) | 232 / 118<br>(245 / 124) |
| `mathri_j0_p0_x4` | [-π/2, π/2] | 98.0 / 14.2<br>(111 / 14.9) | 182 / 42.3<br>(199 / 46.6) | 182 / 42.2<br>(199 / 46.7) | 182 / 42.3<br>(199 / 46.6) |
| | All (log-uniform) | 255 / 46.7<br>(314 / 61.7) | 349 / 84.4<br>(403 / 98.2) | 348 / 84.4<br>(404 / 98.3) | 349 / 84.4<br>(403 / 98.3) |
| `mathri_j0_p0_x8` | [-π/2, π/2] | 119 / 11.4<br>(138 / 12.3) | 216 / 25.8<br>(236 / 28.4) | 217 / 25.8<br>(235 / 28.5) | 216 / 25.8<br>(236 / 28.4) |
| | All (log-uniform) | 445 / 50.7<br>(543 / 61.9) | 545 / 66.8<br>(651 / 80.0) | 546 / 66.9<br>(653 / 80.0) | 545 / 66.9<br>(652 / 80.0) |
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
| `mathri_j1_p0` | [-π/2, π/2] | 51.8 / 9.5<br>(64.5 / 15.7) | 133 / 134<br>(146 / 148) | 133 / 134<br>(146 / 149) | 133 / 133<br>(146 / 148) |
| | All (log-uniform) | 105 / 37.8<br>(116 / 50.2) | 185 / 187<br>(195 / 197) | 185 / 186<br>(195 / 197) | 185 / 186<br>(195 / 196) |
| `mathri_j1_p0_x2` | [-π/2, π/2] | 65.7 / 11.1<br>(77.4 / 13.5) | 146 / 73.7<br>(160 / 82.1) | 146 / 73.6<br>(161 / 83.1) | 146 / 73.7<br>(160 / 83.5) |
| | All (log-uniform) | 150 / 47.3<br>(162 / 58.3) | 238 / 120<br>(250 / 128) | 238 / 120<br>(250 / 127) | 238 / 121<br>(250 / 127) |
| `mathri_j1_p0_x4` | [-π/2, π/2] | 103 / 15.1<br>(117 / 16.7) | 188 / 43.5<br>(202 / 47.4) | 188 / 43.6<br>(202 / 47.4) | 188 / 43.6<br>(202 / 47.5) |
| | All (log-uniform) | 260 / 47.4<br>(318 / 62.0) | 350 / 84.7<br>(410 / 100) | 350 / 84.7<br>(411 / 100) | 350 / 84.6<br>(411 / 100) |
| `mathri_j1_p0_x8` | [-π/2, π/2] | 124 / 12.7<br>(144 / 13.6) | 223 / 26.8<br>(240 / 28.5) | 223 / 26.8<br>(240 / 28.6) | 223 / 26.9<br>(240 / 28.6) |
| | All (log-uniform) | 449 / 51.9<br>(550 / 63.0) | 546 / 67.2<br>(660 / 81.2) | 546 / 67.2<br>(661 / 81.3) | 547 / 67.2<br>(662 / 81.2) |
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
| `mathri_y0_p0` | (0, π/2] | 73.5 / 19.0<br>(87.6 / 27.8) | 153 / 153<br>(168 / 170) | 153 / 153<br>(168 / 170) | 152 / 153<br>(169 / 170) |
| | All (log-uniform) | 123 / 39.5<br>(141 / 59.6) | 204 / 204<br>(223 / 223) | 204 / 204<br>(223 / 223) | 204 / 204<br>(223 / 223) |
| `mathri_y0_p0_x2` | (0, π/2] | 101 / 25.7<br>(119 / 34.9) | 187 / 94.3<br>(205 / 104) | 187 / 93.9<br>(204 / 104) | 185 / 93.6<br>(205 / 104) |
| | All (log-uniform) | 162 / 53.0<br>(186 / 70.6) | 252 / 127<br>(277 / 141) | 251 / 127<br>(277 / 141) | 252 / 127<br>(277 / 141) |
| `mathri_y0_p0_x4` | (0, π/2] | 143 / 26.0<br>(195 / 37.9) | 243 / 57.4<br>(288 / 69.1) | 244 / 57.3<br>(289 / 69.2) | 244 / 57.4<br>(289 / 69.4) |
| | All (log-uniform) | 282 / 54.5<br>(361 / 77.7) | 381 / 92.5<br>(458 / 112) | 382 / 92.6<br>(458 / 112) | 381 / 92.6<br>(458 / 112) |
| `mathri_y0_p0_x8` | (0, π/2] | 227 / 25.2<br>(328 / 37.1) | 333 / 40.3<br>(430 / 52.9) | 332 / 40.3<br>(427 / 53.0) | 331 / 40.2<br>(429 / 52.9) |
| | All (log-uniform) | 493 / 58.3<br>(657 / 77.9) | 612 / 75.4<br>(774 / 95.9) | 613 / 75.4<br>(774 / 96.0) | 613 / 75.3<br>(774 / 96.1) |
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
| `mathri_y1_p0` | (0, π/2] | 72.2 / 19.3<br>(86.8 / 28.4) | 150 / 152<br>(169 / 170) | 151 / 152<br>(169 / 170) | 150 / 152<br>(167 / 170) |
| | All (log-uniform) | 110 / 36.9<br>(129 / 51.6) | 192 / 190<br>(210 / 210) | 192 / 190<br>(210 / 210) | 192 / 191<br>(210 / 209) |
| `mathri_y1_p0_x2` | (0, π/2] | 99.6 / 25.8<br>(117 / 35.1) | 186 / 93.6<br>(206 / 105) | 185 / 93.6<br>(203 / 103) | 185 / 93.2<br>(205 / 105) |
| | All (log-uniform) | 169 / 53.9<br>(188 / 69.4) | 254 / 128<br>(276 / 140) | 253 / 128<br>(276 / 140) | 252 / 128<br>(276 / 140) |
| `mathri_y1_p0_x4` | (0, π/2] | 143 / 27.5<br>(198 / 38.4) | 243 / 57.0<br>(290 / 70.2) | 242 / 57.2<br>(291 / 70.1) | 246 / 58.0<br>(291 / 70.1) |
| | All (log-uniform) | 291 / 60.1<br>(378 / 81.8) | 390 / 94.7<br>(477 / 117) | 390 / 94.8<br>(478 / 117) | 390 / 94.8<br>(477 / 117) |
| `mathri_y1_p0_x8` | (0, π/2] | 226 / 25.3<br>(333 / 37.7) | 334 / 40.3<br>(437 / 53.9) | 332 / 40.4<br>(437 / 53.9) | 335 / 40.6<br>(438 / 53.8) |
| | All (log-uniform) | 562 / 67.3<br>(723 / 87.8) | 674 / 83.0<br>(849 / 105) | 673 / 82.8<br>(849 / 105) | 674 / 82.9<br>(847 / 105) |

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
