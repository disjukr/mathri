# `mathri_k0_*`, `mathri_k1_*`, `mathri_k2_*`, `mathri_k0e_*`, `mathri_k1e_*` and their binary32 forms: the modified Bessel functions `K₀`, `K₁`, `K₂`

`K_n(x) = ∫₀^∞ e^(-x·cosh t)·cosh(n·t) dt`, the modified Bessel functions of the second kind, for `x > 0`; `k0e` and `k1e`
are `e^x·K₀(x)` and `e^x·K₁(x)`, which do not underflow for large `x`. `k0`, `k1`, `k0e` and `k1e` are the names of Cephes and
SciPy; `k2` is SciPy's `kn(2, x)`. Each has a binary64 and a binary32 version (`k0f`, …, `k1ef`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_bessel_K0` | (0, π/2] | 160 / 79.8 | 157 / 79.1 | 156 / 78.8 | 157 / 79.0 |
| | All (log-uniform) | 86.8 / 59.6 | 87.1 / 59.6 | 87.9 / 59.3 | 86.9 / 59.3 |
| Cephes `k0f` | (0, π/2] | 152 / 73.4 | 150 / 74.0 | 150 / 74.1 | 150 / 74.0 |
| | All (log-uniform) | 145 / 53.6 | 145 / 53.5 | 145 / 53.3 | 145 / 54.0 |
| pxfm `f_k0f` | (0, π/2] | 62.1 / 19.8 | 62.1 / 19.8 | 62.0 / 19.9 | 62.1 / 19.9 |
| | All (log-uniform) | 37.2 / 20.5 | 37.2 / 20.6 | 37.3 / 20.6 | 37.2 / 20.6 |
| `mathri_k0f_p0` | (0, π/2] | 61.6 / 16.9<br>(63.3 / 18.0) | 140 / 139<br>(143 / 143) | 139 / 139<br>(143 / 143) | 140 / 139<br>(143 / 143) |
| | All (log-uniform) | 32.7 / 18.9<br>(35.8 / 19.9) | 122 / 119<br>(125 / 123) | 122 / 119<br>(125 / 123) | 122 / 120<br>(125 / 123) |
| `mathri_k0f_p0_x4` | (0, π/2] | 92.1 / 15.0<br>(99.9 / 17.2) | 179 / 46.5<br>(189 / 48.5) | 179 / 46.5<br>(189 / 49.0) | 179 / 46.5<br>(188 / 48.5) |
| | All (log-uniform) | 64.8 / 9.4<br>(73.3 / 11.2) | 145 / 37.0<br>(154 / 39.6) | 145 / 37.1<br>(156 / 39.8) | 146 / 37.0<br>(154 / 39.5) |
| `mathri_k0f_p0_x8` | (0, π/2] | 159 / 15.1<br>(175 / 16.9) | 257 / 30.5<br>(270 / 32.4) | 256 / 30.6<br>(271 / 32.7) | 257 / 30.7<br>(270 / 32.5) |
| | All (log-uniform) | 111 / 9.9<br>(126 / 11.8) | 207 / 24.2<br>(222 / 26.3) | 207 / 24.2<br>(225 / 26.5) | 207 / 24.3<br>(222 / 26.3) |
| `mathri_k0f_p0_x16` | (0, π/2] | 263 / 15.3<br>(287 / 16.9) | 366 / 22.4<br>(388 / 23.6) | 364 / 22.4<br>(387 / 23.6) | 366 / 22.3<br>(388 / 23.6) |
| | All (log-uniform) | 206 / 12.0<br>(228 / 13.2) | 315 / 19.2<br>(334 / 20.3) | 314 / 19.3<br>(334 / 20.2) | 317 / 19.3<br>(334 / 20.3) |
| GSL `gsl_sf_bessel_K1` | (0, π/2] | 171 / 83.8 | 172 / 84.1 | 172 / 83.3 | 172 / 83.8 |
| | All (log-uniform) | 96.2 / 62.0 | 96.5 / 62.4 | 96.3 / 62.1 | 96.5 / 62.1 |
| Cephes `k1f` | (0, π/2] | 133 / 72.0 | 133 / 73.2 | 133 / 73.4 | 133 / 73.8 |
| | All (log-uniform) | 136 / 52.9 | 136 / 53.9 | 136 / 53.7 | 136 / 53.8 |
| pxfm `f_k1f` | (0, π/2] | 66.0 / 20.3 | 66.0 / 20.3 | 66.0 / 20.2 | 66.1 / 20.3 |
| | All (log-uniform) | 29.6 / 19.6 | 29.7 / 19.6 | 29.6 / 19.5 | 29.5 / 19.5 |
| `mathri_k1f_p0` | (0, π/2] | 62.4 / 17.2<br>(65.0 / 18.1) | 140 / 139<br>(144 / 144) | 140 / 139<br>(144 / 144) | 139 / 139<br>(144 / 144) |
| | All (log-uniform) | 33.6 / 19.5<br>(37.7 / 20.0) | 122 / 120<br>(127 / 126) | 122 / 120<br>(127 / 126) | 122 / 120<br>(127 / 126) |
| `mathri_k1f_p0_x4` | (0, π/2] | 92.8 / 15.7<br>(102 / 17.7) | 178 / 46.9<br>(189 / 49.3) | 178 / 46.9<br>(190 / 48.9) | 177 / 46.6<br>(190 / 49.4) |
| | All (log-uniform) | 68.0 / 9.9<br>(78.6 / 11.7) | 149 / 38.3<br>(161 / 41.4) | 149 / 38.3<br>(162 / 41.3) | 149 / 38.3<br>(161 / 41.4) |
| `mathri_k1f_p0_x8` | (0, π/2] | 161 / 15.1<br>(179 / 17.1) | 257 / 30.6<br>(273 / 33.0) | 260 / 30.9<br>(273 / 33.1) | 257 / 30.7<br>(273 / 33.0) |
| | All (log-uniform) | 117 / 10.3<br>(130 / 12.1) | 213 / 24.9<br>(225 / 26.7) | 213 / 24.9<br>(225 / 26.7) | 210 / 24.7<br>(225 / 26.7) |
| `mathri_k1f_p0_x16` | (0, π/2] | 264 / 15.4<br>(293 / 17.4) | 369 / 22.6<br>(400 / 24.4) | 368 / 22.5<br>(401 / 24.4) | 369 / 22.6<br>(400 / 24.4) |
| | All (log-uniform) | 211 / 12.3<br>(238 / 13.5) | 324 / 19.8<br>(345 / 21.0) | 325 / 19.9<br>(346 / 20.9) | 323 / 19.7<br>(345 / 21.0) |
| GSL `gsl_sf_bessel_Kn` | (0, π/2] | 209 / 187 | 210 / 187 | 210 / 187 | 210 / 187 |
| | All (log-uniform) | 193 / 124 | 193 / 122 | 191 / 122 | 192 / 122 |
| Cephes `knf` | (0, π/2] | 188 / 146 | 187 / 145 | 187 / 145 | 187 / 146 |
| | All (log-uniform) | 81.5 / 58.6 | 81.0 / 58.0 | 80.9 / 58.5 | 81.1 / 58.5 |
| pxfm `f_k2f` | (0, π/2] | 69.6 / 26.3 | 69.6 / 26.4 | 69.6 / 26.4 | 69.8 / 26.5 |
| | All (log-uniform) | 29.8 / 19.4 | 29.9 / 19.4 | 29.9 / 19.4 | 29.9 / 19.5 |
| `mathri_k2f_p0` | (0, π/2] | 63.1 / 17.2<br>(63.9 / 18.1) | 140 / 140<br>(143 / 143) | 140 / 140<br>(143 / 143) | 140 / 140<br>(143 / 143) |
| | All (log-uniform) | 33.9 / 19.5<br>(36.5 / 20.1) | 122 / 120<br>(125 / 124) | 122 / 120<br>(125 / 124) | 122 / 120<br>(125 / 124) |
| `mathri_k2f_p0_x4` | (0, π/2] | 92.3 / 15.6<br>(101 / 17.7) | 180 / 47.0<br>(191 / 49.6) | 180 / 46.9<br>(190 / 48.9) | 180 / 47.2<br>(190 / 49.6) |
| | All (log-uniform) | 68.4 / 10.0<br>(76.0 / 11.7) | 151 / 38.6<br>(158 / 40.5) | 151 / 38.6<br>(158 / 40.5) | 151 / 38.6<br>(158 / 40.5) |
| `mathri_k2f_p0_x8` | (0, π/2] | 162 / 15.3<br>(179 / 17.2) | 257 / 30.6<br>(274 / 33.0) | 257 / 30.5<br>(274 / 33.1) | 257 / 30.7<br>(274 / 33.1) |
| | All (log-uniform) | 114 / 10.3<br>(130 / 12.2) | 211 / 24.7<br>(226 / 26.9) | 210 / 24.7<br>(226 / 26.9) | 211 / 24.7<br>(226 / 26.9) |
| `mathri_k2f_p0_x16` | (0, π/2] | 270 / 16.1<br>(294 / 17.4) | 377 / 23.0<br>(401 / 24.5) | 376 / 23.1<br>(401 / 24.5) | 376 / 23.1<br>(402 / 24.4) |
| | All (log-uniform) | 217 / 12.4<br>(242 / 13.9) | 328 / 20.1<br>(349 / 21.2) | 330 / 19.9<br>(348 / 21.3) | 329 / 19.9<br>(349 / 21.2) |
| GSL `gsl_sf_bessel_K0_scaled` | (0, π/2] | 149 / 61.5 | 149 / 60.7 | 149 / 60.7 | 149 / 60.8 |
| | All (log-uniform) | 129 / 48.8 | 130 / 48.1 | 130 / 48.1 | 129 / 48.3 |
| Cephes `k0ef` | (0, π/2] | 213 / 103 | 212 / 104 | 212 / 103 | 212 / 103 |
| | All (log-uniform) | 168 / 59.8 | 167 / 59.5 | 167 / 61.1 | 167 / 58.9 |
| pxfm `f_k0ef` | (0, π/2] | 58.7 / 20.6 | 58.7 / 20.9 | 58.7 / 20.9 | 58.8 / 20.9 |
| | All (log-uniform) | 67.4 / 21.7 | 67.3 / 21.8 | 67.4 / 21.9 | 67.3 / 21.8 |
| `mathri_k0ef_p0` | (0, π/2] | 55.7 / 14.7<br>(59.3 / 16.2) | 132 / 132<br>(136 / 137) | 133 / 132<br>(136 / 137) | 132 / 132<br>(137 / 137) |
| | All (log-uniform) | 63.4 / 20.8<br>(64.2 / 22.2) | 142 / 142<br>(145 / 145) | 142 / 142<br>(145 / 145) | 142 / 142<br>(145 / 145) |
| `mathri_k0ef_p0_x4` | (0, π/2] | 80.9 / 13.2<br>(88.5 / 15.2) | 171 / 43.8<br>(174 / 45.0) | 171 / 43.8<br>(175 / 45.1) | 171 / 43.9<br>(173 / 45.3) |
| | All (log-uniform) | 81.5 / 13.7<br>(91.0 / 16.0) | 171 / 44.5<br>(180 / 47.1) | 171 / 44.5<br>(178 / 46.9) | 171 / 44.5<br>(179 / 47.0) |
| `mathri_k0ef_p0_x8` | (0, π/2] | 146 / 14.5<br>(160 / 15.8) | 240 / 28.2<br>(257 / 30.4) | 240 / 28.2<br>(257 / 30.5) | 240 / 28.2<br>(257 / 30.4) |
| | All (log-uniform) | 152 / 14.3<br>(170 / 16.3) | 248 / 29.6<br>(270 / 32.5) | 247 / 29.6<br>(270 / 32.3) | 247 / 29.5<br>(270 / 32.4) |
| `mathri_k0ef_p0_x16` | (0, π/2] | 245 / 14.4<br>(275 / 16.0) | 359 / 22.0<br>(381 / 23.2) | 359 / 21.8<br>(385 / 23.4) | 360 / 21.9<br>(381 / 23.3) |
| | All (log-uniform) | 270 / 15.4<br>(297 / 17.0) | 385 / 23.3<br>(406 / 24.8) | 382 / 23.2<br>(411 / 25.1) | 382 / 23.3<br>(405 / 24.8) |
| GSL `gsl_sf_bessel_K1_scaled` | (0, π/2] | 161 / 64.7 | 160 / 64.2 | 160 / 64.3 | 160 / 64.3 |
| | All (log-uniform) | 136 / 49.9 | 136 / 49.5 | 136 / 49.5 | 136 / 49.8 |
| Cephes `k1ef` | (0, π/2] | 148 / 90.8 | 148 / 91.8 | 148 / 91.9 | 148 / 93.6 |
| | All (log-uniform) | 137 / 56.3 | 137 / 59.1 | 137 / 58.3 | 137 / 59.4 |
| pxfm `f_k1ef` | (0, π/2] | 63.9 / 20.9 | 63.9 / 20.9 | 63.9 / 20.9 | 63.9 / 20.8 |
| | All (log-uniform) | 54.1 / 21.2 | 54.2 / 21.2 | 54.2 / 21.2 | 54.3 / 21.2 |
| `mathri_k1ef_p0` | (0, π/2] | 57.2 / 15.4<br>(60.1 / 16.2) | 134 / 134<br>(137 / 138) | 134 / 135<br>(137 / 139) | 134 / 134<br>(137 / 138) |
| | All (log-uniform) | 64.0 / 21.4<br>(65.0 / 22.4) | 144 / 144<br>(145 / 145) | 144 / 144<br>(145 / 145) | 144 / 144<br>(145 / 145) |
| `mathri_k1ef_p0_x4` | (0, π/2] | 83.4 / 13.7<br>(91.3 / 15.6) | 170 / 44.2<br>(177 / 45.7) | 171 / 44.0<br>(177 / 45.9) | 170 / 44.1<br>(177 / 45.8) |
| | All (log-uniform) | 82.1 / 13.9<br>(93.0 / 16.2) | 171 / 44.1<br>(186 / 47.6) | 171 / 44.3<br>(187 / 47.9) | 170 / 43.9<br>(186 / 47.7) |
| `mathri_k1ef_p0_x8` | (0, π/2] | 147 / 14.7<br>(164 / 16.3) | 244 / 28.8<br>(260 / 30.8) | 243 / 28.7<br>(260 / 30.8) | 243 / 28.8<br>(260 / 30.8) |
| | All (log-uniform) | 153 / 14.7<br>(175 / 16.7) | 251 / 29.9<br>(272 / 32.6) | 251 / 30.0<br>(272 / 32.8) | 251 / 30.1<br>(272 / 32.7) |
| `mathri_k1ef_p0_x16` | (0, π/2] | 248 / 14.5<br>(282 / 16.4) | 367 / 22.4<br>(385 / 23.5) | 366 / 22.4<br>(387 / 23.5) | 367 / 22.3<br>(385 / 23.5) |
| | All (log-uniform) | 273 / 15.6<br>(305 / 17.4) | 394 / 24.1<br>(410 / 25.1) | 396 / 24.1<br>(411 / 25.1) | 395 / 24.0<br>(411 / 25.0) |
| GSL `gsl_sf_bessel_K0` | (0, π/2] | 154 / 77.4 | 151 / 76.7 | 151 / 76.6 | 151 / 76.7 |
| | All (log-uniform) | 76.7 / 53.9 | 76.8 / 53.4 | 77.0 / 53.4 | 76.7 / 53.7 |
| Cephes `k0` | (0, π/2] | 287 / 152 | 287 / 151 | 286 / 151 | 288 / 152 |
| | All (log-uniform) | 254 / 94.3 | 254 / 95.1 | 254 / 93.5 | 255 / 93.4 |
| pxfm `f_k0` | (0, π/2] | 157 / 81.2 | 156 / 81.0 | 156 / 81.0 | 156 / 81.1 |
| | All (log-uniform) | 80.8 / 44.7 | 80.7 / 44.7 | 80.6 / 44.6 | 80.8 / 44.7 |
| `mathri_k0_p0` | (0, π/2] | 62.4 / 18.4<br>(84.3 / 28.8) | 143 / 147<br>(173 / 173) | 144 / 148<br>(173 / 173) | 143 / 148<br>(173 / 173) |
| | All (log-uniform) | 45.8 / 23.7<br>(57.5 / 29.7) | 136 / 136<br>(148 / 148) | 136 / 136<br>(148 / 148) | 136 / 136<br>(148 / 147) |
| `mathri_k0_p0_x2` | (0, π/2] | 99.8 / 26.1<br>(119 / 35.6) | 181 / 93.9<br>(206 / 107) | 181 / 94.1<br>(206 / 107) | 181 / 94.0<br>(206 / 107) |
| | All (log-uniform) | 84.0 / 22.7<br>(96.5 / 29.0) | 168 / 84.4<br>(182 / 92.1) | 167 / 84.4<br>(182 / 92.3) | 167 / 84.3<br>(182 / 91.9) |
| `mathri_k0_p0_x4` | (0, π/2] | 170 / 29.5<br>(208 / 37.8) | 264 / 64.0<br>(302 / 74.3) | 264 / 64.1<br>(302 / 74.3) | 263 / 64.2<br>(303 / 74.3) |
| | All (log-uniform) | 131 / 26.9<br>(160 / 35.1) | 228 / 53.7<br>(256 / 61.3) | 228 / 53.7<br>(255 / 61.0) | 228 / 53.6<br>(256 / 61.2) |
| `mathri_k0_p0_x8` | (0, π/2] | 254 / 27.6<br>(343 / 39.0) | 359 / 43.6<br>(449 / 55.1) | 358 / 43.6<br>(451 / 55.1) | 358 / 43.6<br>(451 / 55.2) |
| | All (log-uniform) | 256 / 31.1<br>(318 / 38.7) | 366 / 44.6<br>(426 / 52.1) | 366 / 44.7<br>(426 / 52.1) | 365 / 44.6<br>(427 / 52.1) |
| GSL `gsl_sf_bessel_K1` | (0, π/2] | 165 / 81.8 | 166 / 81.0 | 166 / 80.9 | 166 / 81.1 |
| | All (log-uniform) | 86.3 / 56.3 | 85.5 / 55.7 | 85.7 / 55.7 | 85.8 / 55.8 |
| Cephes `k1` | (0, π/2] | 239 / 146 | 239 / 150 | 238 / 150 | 239 / 150 |
| | All (log-uniform) | 228 / 92.2 | 229 / 92.8 | 228 / 92.8 | 228 / 93.7 |
| pxfm `f_k1` | (0, π/2] | 161 / 89.5 | 161 / 89.6 | 161 / 89.7 | 161 / 89.6 |
| | All (log-uniform) | 26.2 / 19.9 | 26.0 / 19.9 | 26.1 / 19.9 | 26.0 / 19.9 |
| `mathri_k1_p0` | (0, π/2] | 62.2 / 18.2<br>(84.0 / 29.2) | 146 / 146<br>(173 / 173) | 146 / 146<br>(173 / 173) | 146 / 146<br>(173 / 173) |
| | All (log-uniform) | 45.7 / 23.2<br>(57.0 / 30.5) | 137 / 138<br>(149 / 149) | 137 / 138<br>(149 / 149) | 137 / 138<br>(149 / 149) |
| `mathri_k1_p0_x2` | (0, π/2] | 99.9 / 26.2<br>(118 / 35.9) | 181 / 94.3<br>(207 / 107) | 181 / 94.4<br>(207 / 107) | 181 / 94.1<br>(207 / 108) |
| | All (log-uniform) | 84.8 / 22.5<br>(97.2 / 31.0) | 168 / 84.9<br>(181 / 91.3) | 167 / 84.9<br>(181 / 91.1) | 168 / 85.0<br>(181 / 91.5) |
| `mathri_k1_p0_x4` | (0, π/2] | 170 / 29.5<br>(211 / 38.6) | 264 / 64.1<br>(307 / 75.1) | 264 / 64.3<br>(307 / 75.2) | 264 / 64.2<br>(307 / 75.1) |
| | All (log-uniform) | 132 / 27.1<br>(164 / 36.6) | 231 / 54.4<br>(261 / 62.7) | 231 / 54.3<br>(261 / 62.5) | 230 / 54.4<br>(261 / 62.6) |
| `mathri_k1_p0_x8` | (0, π/2] | 254 / 27.4<br>(351 / 40.3) | 359 / 43.7<br>(459 / 56.2) | 359 / 43.6<br>(458 / 56.2) | 360 / 43.7<br>(458 / 56.0) |
| | All (log-uniform) | 251 / 30.2<br>(323 / 39.1) | 359 / 43.8<br>(431 / 52.9) | 359 / 43.8<br>(430 / 52.8) | 359 / 43.7<br>(431 / 52.7) |
| GSL `gsl_sf_bessel_Kn` | (0, π/2] | 207 / 186 | 207 / 186 | 207 / 186 | 207 / 186 |
| | All (log-uniform) | 161 / 101 | 161 / 100 | 160 / 100 | 161 / 100 |
| Cephes `kn` | (0, π/2] | 192 / 143 | 193 / 144 | 180 / 142 | 186 / 143 |
| | All (log-uniform) | 70.6 / 54.8 | 69.5 / 54.0 | 69.3 / 54.0 | 70.2 / 54.1 |
| `mathri_k2_p0` | (0, π/2] | 79.4 / 26.4<br>(105 / 43.4) | 161 / 162<br>(187 / 190) | 161 / 162<br>(187 / 190) | 161 / 162<br>(187 / 190) |
| | All (log-uniform) | 30.8 / 21.9<br>(36.0 / 26.3) | 121 / 121<br>(127 / 127) | 120 / 119<br>(127 / 127) | 120 / 120<br>(127 / 127) |
| `mathri_k2_p0_x2` | (0, π/2] | 98.2 / 29.1<br>(124 / 43.8) | 185 / 94.5<br>(217 / 111) | 185 / 94.5<br>(217 / 111) | 185 / 94.5<br>(217 / 111) |
| | All (log-uniform) | 78.9 / 27.5<br>(92.0 / 33.6) | 167 / 84.9<br>(179 / 91.1) | 167 / 84.9<br>(179 / 91.2) | 164 / 84.7<br>(179 / 91.3) |
| `mathri_k2_p0_x4` | (0, π/2] | 160 / 30.4<br>(228 / 47.8) | 262 / 62.9<br>(327 / 79.6) | 262 / 63.0<br>(329 / 79.7) | 261 / 62.9<br>(328 / 79.7) |
| | All (log-uniform) | 150 / 31.9<br>(181 / 40.3) | 248 / 58.5<br>(280 / 67.3) | 247 / 58.6<br>(280 / 67.3) | 248 / 58.8<br>(280 / 67.3) |
| `mathri_k2_p0_x8` | (0, π/2] | 272 / 30.0<br>(403 / 47.0) | 377 / 46.1<br>(514 / 63.1) | 377 / 46.0<br>(515 / 63.0) | 377 / 46.0<br>(514 / 63.0) |
| | All (log-uniform) | 288 / 34.6<br>(370 / 44.9) | 394 / 48.2<br>(479 / 58.7) | 393 / 48.2<br>(479 / 58.8) | 393 / 48.1<br>(479 / 58.8) |
| GSL `gsl_sf_bessel_K0_scaled` | (0, π/2] | 142 / 59.5 | 142 / 58.8 | 142 / 58.8 | 142 / 58.9 |
| | All (log-uniform) | 122 / 46.1 | 122 / 45.4 | 122 / 45.3 | 122 / 45.3 |
| Cephes `k0e` | (0, π/2] | 354 / 199 | 355 / 201 | 353 / 201 | 354 / 200 |
| | All (log-uniform) | 281 / 113 | 280 / 113 | 281 / 113 | 280 / 113 |
| pxfm `f_k0e` | (0, π/2] | 161 / 83.5 | 161 / 83.4 | 161 / 83.5 | 160 / 83.4 |
| | All (log-uniform) | 164 / 85.0 | 164 / 85.0 | 164 / 84.9 | 164 / 84.9 |
| `mathri_k0e_p0` | (0, π/2] | 56.1 / 14.1<br>(73.8 / 19.8) | 134 / 134<br>(152 / 153) | 134 / 134<br>(152 / 153) | 134 / 134<br>(152 / 153) |
| | All (log-uniform) | 94.9 / 30.4<br>(125 / 45.3) | 176 / 172<br>(207 / 206) | 176 / 172<br>(207 / 206) | 176 / 172<br>(207 / 206) |
| `mathri_k0e_p0_x2` | (0, π/2] | 92.5 / 23.1<br>(106 / 29.2) | 176 / 90.0<br>(187 / 96.5) | 176 / 90.1<br>(187 / 96.5) | 176 / 89.8<br>(187 / 96.5) |
| | All (log-uniform) | 118 / 34.2<br>(141 / 49.1) | 207 / 105<br>(231 / 119) | 208 / 106<br>(231 / 119) | 208 / 106<br>(231 / 119) |
| `mathri_k0e_p0_x4` | (0, π/2] | 156 / 27.2<br>(189 / 35.2) | 250 / 59.9<br>(279 / 68.0) | 250 / 60.1<br>(280 / 68.0) | 249 / 59.8<br>(280 / 67.9) |
| | All (log-uniform) | 190 / 36.0<br>(253 / 53.3) | 292 / 69.6<br>(345 / 84.8) | 293 / 69.8<br>(346 / 84.8) | 291 / 69.4<br>(345 / 84.8) |
| `mathri_k0e_p0_x8` | (0, π/2] | 247 / 27.0<br>(328 / 37.5) | 352 / 42.8<br>(434 / 53.0) | 353 / 43.0<br>(434 / 53.1) | 353 / 43.0<br>(434 / 53.0) |
| | All (log-uniform) | 312 / 34.8<br>(433 / 50.2) | 417 / 51.1<br>(545 / 67.0) | 419 / 51.0<br>(546 / 67.0) | 418 / 51.0<br>(545 / 67.1) |
| GSL `gsl_sf_bessel_K1_scaled` | (0, π/2] | 153 / 63.1 | 153 / 62.6 | 153 / 62.7 | 153 / 62.7 |
| | All (log-uniform) | 128 / 47.2 | 128 / 46.7 | 128 / 46.7 | 128 / 46.9 |
| Cephes `k1e` | (0, π/2] | 254 / 180 | 254 / 185 | 254 / 184 | 256 / 184 |
| | All (log-uniform) | 229 / 103 | 228 / 103 | 228 / 102 | 229 / 103 |
| pxfm `f_k1e` | (0, π/2] | 166 / 92.0 | 166 / 91.8 | 167 / 91.8 | 166 / 91.8 |
| | All (log-uniform) | 102 / 55.5 | 102 / 55.4 | 102 / 55.4 | 102 / 55.3 |
| `mathri_k1e_p0` | (0, π/2] | 56.6 / 14.2<br>(74.9 / 20.1) | 135 / 135<br>(153 / 154) | 135 / 135<br>(153 / 154) | 134 / 135<br>(153 / 154) |
| | All (log-uniform) | 96.5 / 30.9<br>(127 / 46.5) | 181 / 180<br>(210 / 210) | 181 / 180<br>(210 / 210) | 179 / 180<br>(210 / 210) |
| `mathri_k1e_p0_x2` | (0, π/2] | 91.3 / 23.2<br>(107 / 29.9) | 175 / 89.8<br>(187 / 97.1) | 175 / 89.8<br>(187 / 97.0) | 175 / 89.7<br>(187 / 97.2) |
| | All (log-uniform) | 118 / 34.7<br>(142 / 50.6) | 208 / 106<br>(234 / 120) | 208 / 106<br>(234 / 120) | 208 / 106<br>(234 / 120) |
| `mathri_k1e_p0_x4` | (0, π/2] | 160 / 28.0<br>(191 / 36.1) | 251 / 60.3<br>(285 / 69.5) | 251 / 60.1<br>(285 / 69.3) | 250 / 60.0<br>(285 / 69.1) |
| | All (log-uniform) | 193 / 37.3<br>(261 / 55.8) | 294 / 70.2<br>(353 / 86.7) | 295 / 70.3<br>(353 / 86.7) | 294 / 70.2<br>(354 / 86.7) |
| `mathri_k1e_p0_x8` | (0, π/2] | 256 / 28.2<br>(341 / 39.1) | 357 / 43.6<br>(449 / 54.8) | 356 / 43.4<br>(448 / 54.7) | 356 / 43.3<br>(449 / 54.7) |
| | All (log-uniform) | 325 / 36.6<br>(449 / 52.3) | 426 / 52.2<br>(561 / 68.8) | 426 / 52.1<br>(560 / 68.8) | 426 / 52.0<br>(560 / 68.8) |

## What they promise

Each `_p0` is within an ulp at every finite `x > 0`, subnormal results included, with FMA and without, and with no axiom but
Lean's three (`Mathri/Special/BesselK/F32/P0/Inst.lean`, `Mathri/Special/BesselK/F64/P0/Inst.lean`). `K₁`, `K₂` and `e^x·K₁` leave the finite range near `0`; `+∞` is
given only where the value, or an ulp more, is beyond the largest finite one.

`±0` give `+∞`, `+∞` gives `+0`, NaN gives NaN. `x < 0` gives NaN: `K_n` has a branch cut there and is not real. There is no
`_cr` or `_in` version: the hard cases have not been searched.

## The programs

### binary32

`Mathri/Special/BesselK/F32/Fn.lean`, in binary64:

    x < 1/2          K_n from log x and two polynomials in x²
    1/2 ≤ x < 32     e^x·K_n(x) by a polynomial of degree 6 about the center of x's row, eight rows to a binade
    x ≥ 32           √x·e^x·K_n(x) by a polynomial of degree 5 in 1/x

Below `1/2`, with `Λ = log(2/x) - γ`, no sum cancels:

    K₀ = Λ·I₀(x) + x²·(…)      K₁ = 1/x - x·(Λ·(…) - …)      K₂ = 2/x² + (…)

The scaled functions multiply the first by `e^x`, the plain ones the other two by `e^(-x)`. From `128` on the plain functions are
below `2^-152` and give `+0` at once. `K₂` has rows of its own; `K₂ = K₀ + (2/x)·K₁` would be as accurate but takes two rows. One
rounding to binary32 ends each program.

### binary64

`Mathri/Special/BesselK/F64/Fn.lean`, on pairs of binary64, with the same three forms:

    x < 1/4 (K₂: 1)    K_n from log x, 1/x or 2/x², and two polynomials in x²
    x < 32             8·e^x·K_n(x) from the row of x
    x ≥ 32             8·√x·e^x·K_n(x) from the row of 1/x, over √x

Near 0 the logarithm is the pair of the elementary functions' kernel, and `K₀ = -m + x²·(B - m·A)` with `-m = log 2 - γ - log x`
adds up terms that do not cancel. For `K₁` and `K₂` the leading `1/x` and `2/x²` are pairs from a division and its
remainder, and the logarithm is needed in one binary64 only.

A row is a polynomial of degree 9 about its center, whose value and slope are pairs; 16 rows divide each binade, and those of
`1/x` follow them in one table of 16 KB for each `n`. `K₂` has rows of its own here too. The scaled functions add up the
pair; `k0`, `k1` and `k2` multiply it by `e^(-x)` from the exponential's kernel, in two steps, as `e^(-x)` is subnormal before
`K_n(x)` is.

Where the result is subnormal it is rounded twice: the pair's product to 53 bits, and then the scaling by a power of two to the
subnormal grid. The first adds at most a small part of the subnormal ulp, and the bound of one ulp counts both.

Out of line are the subnormal `x`, `x < 2^-449` for `K₂` (`+∞` below `2^-512`), `x ≥ 745`, where `K_n(x) < 2^-1074` and the
result is `+0`, and the inputs that give `+∞` or NaN.

## The proof

* The rows are as for [`i0ef`](besselin.md), with the moments of `e^(-x(cosh t - 1))` (`Mathri/Special/BesselK/Int.lean`).
* The series with the logarithm is proved from the integral (`Mathri/Special/BesselK/Ser.lean`) up to its constant
  `log 2 - γ`, which the value at a large `x` encloses (`Mathri/Special/BesselK/Const.lean`). The asymptotic series has a bound of its rest (`Mathri/Special/BesselI/Asy.lean`).
* The value before the last rounding is within `2^-26` relatively (`Mathri/Special/BesselK/F32/Ker.lean`), and so its rounding
  is one of the two neighbours of the exact value.
* In binary64 the certificates of the rows (`Mathri/Special/BesselK/F64/Cert`, written by
  [`tools/gen_bessel64.py`](../tools/gen_bessel64.py)) bound both the polynomials' distance to `e^x·K_n(x)` and the rounding
  errors of their evaluation. `NearSpec.lean` and `Near2Spec.lean` bound the pairs near 0, `Main.lean` and `NearMain.lean` the
  results on the main paths, `Low.lean` those out of line; `Range.lean` puts them together.

## Tests

`tests/ext_besselk.c` compares with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`). The reference is
the series with the logarithm for `x ≤ 50` and the asymptotic series above (`tests/ext_bessel.h`); where both hold, they are
compared with each other. Apart from the whole range and `[0.001, 40]`, the inputs crowd at the borders of the programs, at
subnormal `x`, at the overflow of `K₂` and at the subnormal results (700 to 746).
