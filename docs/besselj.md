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
| `mathri_j0f_p0` | [-π/2, π/2] | 50.9 / 8.4<br>(56.8 / 10.2) | 131 / 131<br>(138 / 138) | 131 / 131<br>(138 / 138) | 131 / 131<br>(138 / 138) |
| | All (log-uniform) | 73.8 / 20.9<br>(79.1 / 22.1) | 150 / 150<br>(157 / 156) | 150 / 150<br>(157 / 156) | 150 / 149<br>(157 / 156) |
| `mathri_j0f_p0_x4` | [-π/2, π/2] | 87.2 / 10.5<br>(93.4 / 12.2) | 169 / 43.0<br>(169 / 43.1) | 168 / 42.9<br>(170 / 43.1) | 169 / 42.9<br>(170 / 43.4) |
| | All (log-uniform) | 120 / 18.3<br>(131 / 21.1) | 209 / 52.8<br>(216 / 54.8) | 208 / 52.7<br>(216 / 54.9) | 208 / 52.6<br>(216 / 54.8) |
| `mathri_j0f_p0_x8` | [-π/2, π/2] | 137 / 11.7<br>(144 / 12.0) | 228 / 26.8<br>(239 / 28.4) | 228 / 26.9<br>(239 / 28.2) | 228 / 26.8<br>(238 / 28.2) |
| | All (log-uniform) | 190 / 17.9<br>(213 / 20.7) | 284 / 34.1<br>(322 / 39.0) | 283 / 34.1<br>(322 / 39.0) | 284 / 34.0<br>(322 / 39.2) |
| `mathri_j0f_p0_x16` | [-π/2, π/2] | 200 / 11.2<br>(216 / 11.8) | 322 / 19.4<br>(324 / 19.8) | 321 / 19.4<br>(325 / 19.6) | 322 / 19.5<br>(326 / 19.7) |
| | All (log-uniform) | 315 / 18.8<br>(348 / 20.8) | 451 / 27.6<br>(466 / 28.6) | 451 / 27.6<br>(468 / 28.5) | 452 / 27.6<br>(465 / 28.5) |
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
| `mathri_j1f_p0` | [-π/2, π/2] | 53.5 / 9.1<br>(58.7 / 10.2) | 131 / 133<br>(140 / 141) | 131 / 133<br>(140 / 141) | 131 / 133<br>(140 / 141) |
| | All (log-uniform) | 75.1 / 21.0<br>(80.7 / 22.9) | 152 / 151<br>(158 / 158) | 152 / 151<br>(158 / 159) | 152 / 152<br>(158 / 158) |
| `mathri_j1f_p0_x4` | [-π/2, π/2] | 89.8 / 10.9<br>(95.9 / 12.4) | 169 / 43.5<br>(171 / 43.8) | 169 / 43.4<br>(173 / 44.0) | 170 / 43.2<br>(171 / 43.8) |
| | All (log-uniform) | 119 / 18.6<br>(130 / 21.4) | 206 / 52.4<br>(215 / 54.7) | 206 / 52.4<br>(215 / 54.7) | 206 / 52.4<br>(216 / 54.8) |
| `mathri_j1f_p0_x8` | [-π/2, π/2] | 139 / 12.1<br>(147 / 12.3) | 229 / 27.1<br>(240 / 28.6) | 229 / 27.1<br>(240 / 28.5) | 230 / 27.1<br>(240 / 28.4) |
| | All (log-uniform) | 191 / 18.2<br>(215 / 20.9) | 286 / 34.8<br>(323 / 39.0) | 286 / 34.6<br>(323 / 39.1) | 287 / 34.6<br>(322 / 39.1) |
| `mathri_j1f_p0_x16` | [-π/2, π/2] | 202 / 11.6<br>(229 / 12.3) | 323 / 19.6<br>(331 / 20.1) | 322 / 19.6<br>(330 / 20.1) | 324 / 19.6<br>(332 / 20.0) |
| | All (log-uniform) | 310 / 18.2<br>(355 / 21.1) | 429 / 26.2<br>(468 / 28.6) | 426 / 26.2<br>(467 / 28.6) | 428 / 26.2<br>(467 / 28.6) |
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
| `mathri_y0f_p0` | (0, π/2] | 56.1 / 16.5<br>(62.8 / 18.3) | 136 / 135<br>(142 / 141) | 136 / 135<br>(142 / 141) | 135 / 135<br>(142 / 141) |
| | All (log-uniform) | 71.0 / 21.3<br>(75.3 / 23.0) | 146 / 145<br>(152 / 152) | 146 / 145<br>(152 / 152) | 146 / 145<br>(153 / 152) |
| `mathri_y0f_p0_x4` | (0, π/2] | 107 / 16.7<br>(116 / 19.5) | 192 / 49.1<br>(201 / 51.9) | 192 / 49.2<br>(202 / 51.9) | 192 / 49.1<br>(202 / 51.8) |
| | All (log-uniform) | 101 / 15.7<br>(114 / 19.1) | 188 / 47.7<br>(201 / 51.8) | 188 / 47.6<br>(202 / 51.9) | 188 / 47.6<br>(202 / 51.7) |
| `mathri_y0f_p0_x8` | (0, π/2] | 169 / 16.1<br>(189 / 18.7) | 270 / 32.1<br>(288 / 34.6) | 269 / 32.0<br>(288 / 34.5) | 268 / 32.1<br>(287 / 34.5) |
| | All (log-uniform) | 166 / 15.7<br>(193 / 19.2) | 262 / 31.8<br>(289 / 34.9) | 261 / 31.7<br>(289 / 34.9) | 262 / 31.8<br>(289 / 34.9) |
| `mathri_y0f_p0_x16` | (0, π/2] | 284 / 16.5<br>(322 / 18.8) | 406 / 24.7<br>(434 / 26.5) | 407 / 24.7<br>(433 / 26.4) | 407 / 24.7<br>(433 / 26.4) |
| | All (log-uniform) | 296 / 17.6<br>(348 / 20.4) | 417 / 25.4<br>(464 / 28.3) | 418 / 25.5<br>(463 / 28.3) | 419 / 25.4<br>(463 / 28.3) |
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
| `mathri_y1f_p0` | (0, π/2] | 56.4 / 16.9<br>(64.4 / 18.5) | 136 / 136<br>(143 / 142) | 136 / 136<br>(145 / 145) | 136 / 136<br>(145 / 145) |
| | All (log-uniform) | 71.7 / 21.7<br>(77.6 / 23.2) | 147 / 146<br>(155 / 155) | 147 / 146<br>(156 / 155) | 147 / 146<br>(155 / 155) |
| `mathri_y1f_p0_x4` | (0, π/2] | 109 / 17.1<br>(117 / 19.7) | 197 / 50.1<br>(200 / 51.5) | 197 / 50.0<br>(201 / 51.7) | 197 / 50.3<br>(200 / 51.6) |
| | All (log-uniform) | 102 / 16.3<br>(115 / 19.5) | 190 / 48.5<br>(202 / 51.6) | 190 / 48.5<br>(202 / 51.6) | 190 / 48.5<br>(203 / 51.6) |
| `mathri_y1f_p0_x8` | (0, π/2] | 171 / 16.7<br>(193 / 19.1) | 272 / 32.5<br>(288 / 34.5) | 272 / 32.6<br>(288 / 34.5) | 272 / 32.4<br>(289 / 34.4) |
| | All (log-uniform) | 165 / 15.8<br>(195 / 19.5) | 267 / 32.0<br>(293 / 35.1) | 266 / 32.1<br>(293 / 35.1) | 267 / 32.0<br>(294 / 35.2) |
| `mathri_y1f_p0_x16` | (0, π/2] | 288 / 16.8<br>(328 / 19.3) | 409 / 24.9<br>(438 / 26.8) | 409 / 24.9<br>(438 / 26.8) | 408 / 24.9<br>(437 / 26.8) |
| | All (log-uniform) | 305 / 17.8<br>(351 / 20.7) | 422 / 25.6<br>(467 / 28.6) | 423 / 25.7<br>(466 / 28.5) | 421 / 25.6<br>(467 / 28.6) |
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
| `mathri_j0_p0` | [-π/2, π/2] | 54.6 / 17.1<br>(62.8 / 17.8) | 135 / 137<br>(145 / 149) | 135 / 136<br>(145 / 149) | 135 / 137<br>(145 / 148) |
| | All (log-uniform) | 103 / 37.9<br>(115 / 49.0) | 184 / 184<br>(196 / 197) | 184 / 184<br>(193 / 195) | 184 / 184<br>(196 / 197) |
| `mathri_j0_p0_x2` | [-π/2, π/2] | 71.4 / 14.4<br>(82.0 / 18.1) | 151 / 76.7<br>(165 / 84.3) | 151 / 76.5<br>(165 / 84.3) | 151 / 76.7<br>(165 / 84.4) |
| | All (log-uniform) | 156 / 51.3<br>(169 / 63.0) | 238 / 121<br>(252 / 128) | 237 / 121<br>(253 / 129) | 238 / 121<br>(253 / 129) |
| `mathri_j0_p0_x4` | [-π/2, π/2] | 115 / 16.6<br>(128 / 18.0) | 203 / 47.6<br>(215 / 51.3) | 203 / 47.7<br>(215 / 51.3) | 203 / 47.8<br>(214 / 51.2) |
| | All (log-uniform) | 276 / 52.1<br>(334 / 66.7) | 369 / 90.0<br>(423 / 103) | 369 / 90.0<br>(422 / 103) | 369 / 89.8<br>(423 / 103) |
| `mathri_j0_p0_x8` | [-π/2, π/2] | 151 / 14.4<br>(177 / 18.4) | 251 / 30.3<br>(281 / 34.3) | 250 / 30.4<br>(280 / 34.1) | 251 / 30.4<br>(280 / 34.1) |
| | All (log-uniform) | 477 / 54.1<br>(590 / 68.5) | 578 / 71.3<br>(704 / 87.0) | 580 / 71.3<br>(704 / 86.8) | 580 / 71.6<br>(705 / 87.0) |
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
| `mathri_j1_p0` | [-π/2, π/2] | 58.6 / 17.7<br>(67.9 / 19.1) | 138 / 138<br>(150 / 153) | 138 / 138<br>(150 / 153) | 138 / 138<br>(150 / 153) |
| | All (log-uniform) | 107 / 41.1<br>(118 / 52.1) | 188 / 190<br>(202 / 204) | 188 / 190<br>(202 / 204) | 188 / 190<br>(202 / 204) |
| `mathri_j1_p0_x2` | [-π/2, π/2] | 76.1 / 15.0<br>(86.7 / 18.8) | 157 / 81.2<br>(168 / 88.4) | 158 / 81.6<br>(169 / 89.7) | 157 / 80.5<br>(169 / 89.9) |
| | All (log-uniform) | 160 / 52.4<br>(173 / 64.4) | 245 / 125<br>(258 / 132) | 245 / 125<br>(257 / 132) | 245 / 125<br>(258 / 132) |
| `mathri_j1_p0_x4` | [-π/2, π/2] | 120 / 17.7<br>(134 / 18.8) | 210 / 49.6<br>(222 / 52.9) | 210 / 49.5<br>(222 / 52.8) | 210 / 49.5<br>(222 / 53.0) |
| | All (log-uniform) | 281 / 52.9<br>(337 / 67.1) | 376 / 91.6<br>(427 / 105) | 377 / 91.7<br>(427 / 105) | 376 / 91.7<br>(428 / 105) |
| `mathri_j1_p0_x8` | [-π/2, π/2] | 155 / 15.0<br>(182 / 19.3) | 256 / 30.9<br>(287 / 34.9) | 256 / 30.8<br>(286 / 34.9) | 255 / 30.8<br>(287 / 34.8) |
| | All (log-uniform) | 484 / 55.8<br>(596 / 69.3) | 587 / 72.4<br>(705 / 87.1) | 591 / 72.7<br>(704 / 87.0) | 589 / 72.7<br>(704 / 87.0) |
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
| `mathri_y0_p0` | (0, π/2] | 73.1 / 24.1<br>(86.8 / 31.3) | 159 / 159<br>(171 / 172) | 160 / 159<br>(171 / 172) | 157 / 158<br>(171 / 172) |
| | All (log-uniform) | 122 / 40.1<br>(141 / 59.7) | 203 / 203<br>(222 / 224) | 203 / 203<br>(222 / 224) | 203 / 203<br>(222 / 224) |
| `mathri_y0_p0_x2` | (0, π/2] | 107 / 30.8<br>(126 / 40.2) | 194 / 98.3<br>(214 / 109) | 194 / 98.2<br>(214 / 109) | 195 / 98.3<br>(213 / 109) |
| | All (log-uniform) | 163 / 54.0<br>(188 / 71.5) | 254 / 128<br>(280 / 142) | 254 / 129<br>(281 / 142) | 254 / 128<br>(280 / 142) |
| `mathri_y0_p0_x4` | (0, π/2] | 161 / 30.7<br>(215 / 42.1) | 262 / 63.1<br>(307 / 74.7) | 262 / 63.0<br>(307 / 74.7) | 262 / 62.9<br>(307 / 74.6) |
| | All (log-uniform) | 284 / 55.5<br>(365 / 79.1) | 382 / 93.2<br>(463 / 114) | 382 / 93.5<br>(464 / 114) | 382 / 93.2<br>(463 / 114) |
| `mathri_y0_p0_x8` | (0, π/2] | 258 / 28.6<br>(369 / 43.3) | 366 / 44.6<br>(469 / 57.8) | 365 / 44.6<br>(468 / 58.1) | 367 / 44.7<br>(472 / 58.0) |
| | All (log-uniform) | 494 / 58.1<br>(666 / 79.5) | 607 / 74.7<br>(780 / 96.4) | 607 / 75.0<br>(781 / 96.5) | 606 / 75.0<br>(781 / 96.4) |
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
| `mathri_y1_p0` | (0, π/2] | 71.8 / 24.4<br>(86.1 / 31.9) | 155 / 154<br>(171 / 171) | 155 / 154<br>(171 / 171) | 156 / 154<br>(171 / 171) |
| | All (log-uniform) | 109 / 37.3<br>(127 / 51.5) | 191 / 190<br>(210 / 211) | 191 / 190<br>(210 / 211) | 191 / 190<br>(209 / 211) |
| `mathri_y1_p0_x2` | (0, π/2] | 107 / 30.8<br>(126 / 40.6) | 194 / 98.0<br>(215 / 110) | 193 / 97.6<br>(216 / 111) | 194 / 97.9<br>(215 / 110) |
| | All (log-uniform) | 168 / 54.9<br>(190 / 71.0) | 253 / 128<br>(277 / 141) | 254 / 128<br>(277 / 141) | 253 / 128<br>(277 / 141) |
| `mathri_y1_p0_x4` | (0, π/2] | 164 / 31.6<br>(216 / 43.0) | 261 / 62.4<br>(313 / 76.1) | 261 / 62.3<br>(313 / 75.9) | 261 / 62.5<br>(313 / 75.9) |
| | All (log-uniform) | 297 / 63.1<br>(381 / 84.0) | 396 / 97.1<br>(483 / 118) | 396 / 97.0<br>(483 / 118) | 397 / 97.0<br>(483 / 119) |
| `mathri_y1_p0_x8` | (0, π/2] | 261 / 28.7<br>(376 / 44.2) | 366 / 44.8<br>(477 / 58.6) | 366 / 44.8<br>(476 / 58.8) | 366 / 44.7<br>(477 / 58.7) |
| | All (log-uniform) | 557 / 67.4<br>(742 / 89.7) | 677 / 83.4<br>(862 / 107) | 676 / 83.5<br>(861 / 107) | 676 / 83.4<br>(861 / 107) |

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
