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
| `mathri_k0f_p0` | (0, π/2] | 60.4 / 17.5<br>(63.7 / 18.9) | 140 / 141<br>(144 / 143) | 140 / 141<br>(144 / 143) | 139 / 141<br>(144 / 143) |
| | All (log-uniform) | 32.9 / 19.2<br>(35.7 / 20.1) | 121 / 120<br>(125 / 124) | 121 / 120<br>(125 / 124) | 121 / 120<br>(125 / 124) |
| `mathri_k0f_p0_x4` | (0, π/2] | 104 / 17.6<br>(111 / 19.8) | 188 / 48.4<br>(197 / 51.3) | 188 / 48.5<br>(197 / 51.4) | 187 / 48.6<br>(197 / 51.3) |
| | All (log-uniform) | 65.8 / 9.7<br>(74.2 / 11.5) | 147 / 37.2<br>(157 / 40.3) | 147 / 37.2<br>(156 / 40.5) | 147 / 37.2<br>(156 / 40.3) |
| `mathri_k0f_p0_x8` | (0, π/2] | 183 / 17.8<br>(197 / 19.6) | 276 / 33.2<br>(291 / 35.3) | 275 / 33.1<br>(292 / 35.3) | 275 / 33.2<br>(292 / 35.3) |
| | All (log-uniform) | 114 / 10.3<br>(130 / 12.2) | 211 / 24.8<br>(226 / 26.9) | 211 / 24.8<br>(227 / 26.9) | 211 / 24.9<br>(227 / 26.9) |
| `mathri_k0f_p0_x16` | (0, π/2] | 305 / 18.2<br>(336 / 20.2) | 413 / 25.3<br>(444 / 27.3) | 415 / 25.4<br>(443 / 27.3) | 414 / 25.3<br>(445 / 27.2) |
| | All (log-uniform) | 218 / 13.0<br>(245 / 14.4) | 334 / 20.1<br>(357 / 21.6) | 333 / 20.0<br>(358 / 21.6) | 333 / 20.2<br>(356 / 21.6) |
| GSL `gsl_sf_bessel_K1` | (0, π/2] | 171 / 83.8 | 172 / 84.1 | 172 / 83.3 | 172 / 83.8 |
| | All (log-uniform) | 96.2 / 62.0 | 96.5 / 62.4 | 96.3 / 62.1 | 96.5 / 62.1 |
| Cephes `k1f` | (0, π/2] | 133 / 72.0 | 133 / 73.2 | 133 / 73.4 | 133 / 73.8 |
| | All (log-uniform) | 136 / 52.9 | 136 / 53.9 | 136 / 53.7 | 136 / 53.8 |
| pxfm `f_k1f` | (0, π/2] | 66.0 / 20.3 | 66.0 / 20.3 | 66.0 / 20.2 | 66.1 / 20.3 |
| | All (log-uniform) | 29.6 / 19.6 | 29.7 / 19.6 | 29.6 / 19.5 | 29.5 / 19.5 |
| `mathri_k1f_p0` | (0, π/2] | 61.0 / 17.9<br>(64.9 / 18.9) | 140 / 141<br>(144 / 145) | 140 / 141<br>(144 / 145) | 140 / 141<br>(144 / 145) |
| | All (log-uniform) | 33.7 / 19.5<br>(37.6 / 20.0) | 122 / 120<br>(127 / 126) | 122 / 120<br>(127 / 126) | 122 / 120<br>(127 / 126) |
| `mathri_k1f_p0_x4` | (0, π/2] | 105 / 17.9<br>(112 / 20.2) | 189 / 49.4<br>(200 / 52.0) | 189 / 49.3<br>(200 / 51.7) | 189 / 49.2<br>(200 / 52.2) |
| | All (log-uniform) | 69.1 / 10.1<br>(79.8 / 11.9) | 150 / 38.4<br>(161 / 41.4) | 150 / 38.5<br>(161 / 41.4) | 150 / 38.4<br>(161 / 41.4) |
| `mathri_k1f_p0_x8` | (0, π/2] | 180 / 17.4<br>(203 / 20.2) | 276 / 33.1<br>(300 / 36.0) | 276 / 33.2<br>(300 / 36.0) | 276 / 33.2<br>(300 / 35.9) |
| | All (log-uniform) | 117 / 10.5<br>(136 / 12.7) | 214 / 25.1<br>(233 / 27.6) | 213 / 25.2<br>(235 / 27.6) | 214 / 25.2<br>(235 / 27.6) |
| `mathri_k1f_p0_x16` | (0, π/2] | 311 / 18.6<br>(358 / 21.5) | 423 / 25.8<br>(455 / 27.8) | 423 / 25.7<br>(454 / 27.9) | 423 / 25.7<br>(455 / 27.9) |
| | All (log-uniform) | 229 / 13.6<br>(268 / 15.8) | 345 / 20.9<br>(366 / 22.3) | 346 / 21.0<br>(365 / 22.3) | 346 / 21.0<br>(363 / 22.2) |
| GSL `gsl_sf_bessel_Kn` | (0, π/2] | 209 / 187 | 210 / 187 | 210 / 187 | 210 / 187 |
| | All (log-uniform) | 193 / 124 | 193 / 122 | 191 / 122 | 192 / 122 |
| Cephes `knf` | (0, π/2] | 188 / 146 | 187 / 145 | 187 / 145 | 187 / 146 |
| | All (log-uniform) | 81.5 / 58.6 | 81.0 / 58.0 | 80.9 / 58.5 | 81.1 / 58.5 |
| pxfm `f_k2f` | (0, π/2] | 69.6 / 26.3 | 69.6 / 26.4 | 69.6 / 26.4 | 69.8 / 26.5 |
| | All (log-uniform) | 29.8 / 19.4 | 29.9 / 19.4 | 29.9 / 19.4 | 29.9 / 19.5 |
| `mathri_k2f_p0` | (0, π/2] | 60.4 / 17.9<br>(63.9 / 19.0) | 140 / 141<br>(144 / 144) | 140 / 141<br>(143 / 144) | 140 / 141<br>(143 / 144) |
| | All (log-uniform) | 34.1 / 19.9<br>(36.2 / 20.3) | 122 / 120<br>(126 / 124) | 122 / 120<br>(126 / 124) | 122 / 120<br>(126 / 124) |
| `mathri_k2f_p0_x4` | (0, π/2] | 106 / 18.0<br>(112 / 20.2) | 190 / 49.5<br>(198 / 51.7) | 190 / 49.3<br>(199 / 51.3) | 190 / 49.3<br>(199 / 51.7) |
| | All (log-uniform) | 69.6 / 10.2<br>(77.1 / 12.0) | 152 / 38.8<br>(158 / 40.4) | 152 / 38.8<br>(158 / 40.2) | 152 / 38.8<br>(158 / 40.4) |
| `mathri_k2f_p0_x8` | (0, π/2] | 182 / 17.8<br>(203 / 20.2) | 279 / 33.6<br>(301 / 36.2) | 280 / 33.5<br>(300 / 36.2) | 280 / 33.6<br>(301 / 36.2) |
| | All (log-uniform) | 118 / 10.7<br>(135 / 12.8) | 216 / 25.5<br>(234 / 27.6) | 216 / 25.4<br>(234 / 27.6) | 216 / 25.4<br>(233 / 27.6) |
| `mathri_k2f_p0_x16` | (0, π/2] | 316 / 18.8<br>(347 / 20.7) | 426 / 26.0<br>(455 / 27.9) | 426 / 26.1<br>(455 / 27.9) | 426 / 26.1<br>(456 / 28.0) |
| | All (log-uniform) | 233 / 13.8<br>(258 / 15.2) | 347 / 21.1<br>(368 / 22.4) | 347 / 21.1<br>(369 / 22.6) | 347 / 21.1<br>(367 / 22.5) |
| GSL `gsl_sf_bessel_K0_scaled` | (0, π/2] | 149 / 61.5 | 149 / 60.7 | 149 / 60.7 | 149 / 60.8 |
| | All (log-uniform) | 129 / 48.8 | 130 / 48.1 | 130 / 48.1 | 129 / 48.3 |
| Cephes `k0ef` | (0, π/2] | 213 / 103 | 212 / 104 | 212 / 103 | 212 / 103 |
| | All (log-uniform) | 168 / 59.8 | 167 / 59.5 | 167 / 61.1 | 167 / 58.9 |
| pxfm `f_k0ef` | (0, π/2] | 58.7 / 20.6 | 58.7 / 20.9 | 58.7 / 20.9 | 58.8 / 20.9 |
| | All (log-uniform) | 67.4 / 21.7 | 67.3 / 21.8 | 67.4 / 21.9 | 67.3 / 21.8 |
| `mathri_k0ef_p0` | (0, π/2] | 52.6 / 15.7<br>(56.8 / 17.2) | 130 / 131<br>(136 / 135) | 131 / 131<br>(136 / 135) | 131 / 131<br>(136 / 135) |
| | All (log-uniform) | 63.2 / 20.8<br>(64.0 / 22.3) | 142 / 142<br>(144 / 145) | 142 / 142<br>(144 / 145) | 142 / 142<br>(145 / 144) |
| `mathri_k0ef_p0_x4` | (0, π/2] | 98.2 / 16.1<br>(101 / 18.0) | 184 / 46.8<br>(188 / 48.4) | 184 / 46.9<br>(188 / 48.4) | 183 / 46.9<br>(188 / 48.5) |
| | All (log-uniform) | 84.2 / 14.4<br>(94.8 / 16.6) | 171 / 44.8<br>(185 / 47.1) | 172 / 44.7<br>(185 / 47.1) | 172 / 44.6<br>(185 / 47.2) |
| `mathri_k0ef_p0_x8` | (0, π/2] | 173 / 16.8<br>(191 / 18.9) | 270 / 32.3<br>(289 / 34.7) | 270 / 32.3<br>(288 / 34.8) | 269 / 32.3<br>(289 / 34.8) |
| | All (log-uniform) | 156 / 14.6<br>(175 / 17.2) | 253 / 30.4<br>(272 / 32.8) | 254 / 30.4<br>(272 / 32.9) | 254 / 30.4<br>(272 / 32.8) |
| `mathri_k0ef_p0_x16` | (0, π/2] | 289 / 16.7<br>(329 / 19.2) | 411 / 25.2<br>(445 / 27.4) | 409 / 25.2<br>(442 / 27.5) | 410 / 25.2<br>(444 / 27.4) |
| | All (log-uniform) | 287 / 16.4<br>(318 / 18.4) | 401 / 24.6<br>(434 / 26.8) | 402 / 24.6<br>(435 / 26.8) | 401 / 24.6<br>(435 / 26.8) |
| GSL `gsl_sf_bessel_K1_scaled` | (0, π/2] | 161 / 64.7 | 160 / 64.2 | 160 / 64.3 | 160 / 64.3 |
| | All (log-uniform) | 136 / 49.9 | 136 / 49.5 | 136 / 49.5 | 136 / 49.8 |
| Cephes `k1ef` | (0, π/2] | 148 / 90.8 | 148 / 91.8 | 148 / 91.9 | 148 / 93.6 |
| | All (log-uniform) | 137 / 56.3 | 137 / 59.1 | 137 / 58.3 | 137 / 59.4 |
| pxfm `f_k1ef` | (0, π/2] | 63.9 / 20.9 | 63.9 / 20.9 | 63.9 / 20.9 | 63.9 / 20.8 |
| | All (log-uniform) | 54.1 / 21.2 | 54.2 / 21.2 | 54.2 / 21.2 | 54.3 / 21.2 |
| `mathri_k1ef_p0` | (0, π/2] | 53.0 / 16.5<br>(57.3 / 17.3) | 133 / 133<br>(136 / 136) | 133 / 133<br>(136 / 136) | 133 / 133<br>(136 / 136) |
| | All (log-uniform) | 63.7 / 21.5<br>(65.0 / 22.5) | 144 / 144<br>(145 / 145) | 144 / 145<br>(144 / 145) | 144 / 144<br>(145 / 145) |
| `mathri_k1ef_p0_x4` | (0, π/2] | 98.9 / 16.1<br>(102 / 18.4) | 185 / 47.8<br>(191 / 49.0) | 186 / 48.0<br>(190 / 49.2) | 184 / 47.5<br>(191 / 49.4) |
| | All (log-uniform) | 84.7 / 14.6<br>(95.5 / 17.0) | 173 / 45.3<br>(185 / 48.0) | 174 / 45.6<br>(183 / 48.6) | 176 / 45.6<br>(185 / 48.0) |
| `mathri_k1ef_p0_x8` | (0, π/2] | 179 / 17.6<br>(197 / 19.5) | 279 / 33.2<br>(295 / 35.5) | 275 / 32.8<br>(294 / 35.3) | 275 / 32.9<br>(294 / 35.5) |
| | All (log-uniform) | 159 / 15.6<br>(180 / 17.7) | 260 / 31.1<br>(279 / 33.7) | 257 / 30.7<br>(279 / 33.5) | 257 / 30.8<br>(279 / 33.7) |
| `mathri_k1ef_p0_x16` | (0, π/2] | 290 / 17.2<br>(338 / 19.8) | 421 / 25.9<br>(456 / 27.9) | 414 / 25.4<br>(458 / 27.9) | 413 / 25.4<br>(456 / 27.8) |
| | All (log-uniform) | 288 / 17.0<br>(328 / 19.0) | 414 / 25.4<br>(449 / 27.3) | 405 / 24.9<br>(446 / 27.3) | 406 / 24.8<br>(449 / 27.2) |
| GSL `gsl_sf_bessel_K0` | (0, π/2] | 154 / 77.4 | 151 / 76.7 | 151 / 76.6 | 151 / 76.7 |
| | All (log-uniform) | 76.7 / 53.9 | 76.8 / 53.4 | 77.0 / 53.4 | 76.7 / 53.7 |
| Cephes `k0` | (0, π/2] | 287 / 152 | 287 / 151 | 286 / 151 | 288 / 152 |
| | All (log-uniform) | 254 / 94.3 | 254 / 95.1 | 254 / 93.5 | 255 / 93.4 |
| pxfm `f_k0` | (0, π/2] | 157 / 81.2 | 156 / 81.0 | 156 / 81.0 | 156 / 81.1 |
| | All (log-uniform) | 80.8 / 44.7 | 80.7 / 44.7 | 80.6 / 44.6 | 80.8 / 44.7 |
| `mathri_k0_p0` | (0, π/2] | 62.4 / 18.4<br>(84.2 / 28.9) | 144 / 148<br>(173 / 173) | 144 / 148<br>(173 / 173) | 144 / 148<br>(173 / 173) |
| | All (log-uniform) | 45.8 / 23.6<br>(57.4 / 29.8) | 136 / 136<br>(148 / 148) | 136 / 135<br>(148 / 147) | 136 / 135<br>(148 / 148) |
| `mathri_k0_p0_x2` | (0, π/2] | 99.8 / 26.2<br>(119 / 35.6) | 182 / 94.1<br>(205 / 105) | 182 / 93.9<br>(205 / 105) | 182 / 94.1<br>(205 / 105) |
| | All (log-uniform) | 84.2 / 22.7<br>(96.5 / 29.1) | 168 / 84.5<br>(182 / 92.1) | 168 / 84.4<br>(182 / 92.2) | 168 / 84.3<br>(182 / 92.0) |
| `mathri_k0_p0_x4` | (0, π/2] | 169 / 29.3<br>(207 / 37.4) | 264 / 63.9<br>(302 / 74.1) | 264 / 63.9<br>(302 / 74.2) | 264 / 64.0<br>(302 / 74.1) |
| | All (log-uniform) | 130 / 27.7<br>(160 / 35.3) | 231 / 54.5<br>(255 / 61.1) | 231 / 54.6<br>(255 / 61.1) | 231 / 54.6<br>(256 / 61.0) |
| `mathri_k0_p0_x8` | (0, π/2] | 256 / 28.1<br>(342 / 38.9) | 362 / 44.1<br>(449 / 54.8) | 362 / 44.1<br>(449 / 54.8) | 362 / 44.1<br>(449 / 54.9) |
| | All (log-uniform) | 256 / 31.0<br>(316 / 38.4) | 366 / 44.6<br>(423 / 51.7) | 365 / 44.5<br>(422 / 51.6) | 365 / 44.6<br>(425 / 51.9) |
| GSL `gsl_sf_bessel_K1` | (0, π/2] | 165 / 81.8 | 166 / 81.0 | 166 / 80.9 | 166 / 81.1 |
| | All (log-uniform) | 86.3 / 56.3 | 85.5 / 55.7 | 85.7 / 55.7 | 85.8 / 55.8 |
| Cephes `k1` | (0, π/2] | 239 / 146 | 239 / 150 | 238 / 150 | 239 / 150 |
| | All (log-uniform) | 228 / 92.2 | 229 / 92.8 | 228 / 92.8 | 228 / 93.7 |
| pxfm `f_k1` | (0, π/2] | 161 / 89.5 | 161 / 89.6 | 161 / 89.7 | 161 / 89.6 |
| | All (log-uniform) | 26.2 / 19.9 | 26.0 / 19.9 | 26.1 / 19.9 | 26.0 / 19.9 |
| `mathri_k1_p0` | (0, π/2] | 62.1 / 18.3<br>(84.0 / 29.4) | 144 / 148<br>(173 / 173) | 144 / 148<br>(173 / 173) | 144 / 148<br>(173 / 173) |
| | All (log-uniform) | 45.5 / 23.3<br>(57.2 / 30.6) | 139 / 138<br>(150 / 149) | 139 / 138<br>(149 / 149) | 139 / 138<br>(148 / 149) |
| `mathri_k1_p0_x2` | (0, π/2] | 99.6 / 26.1<br>(120 / 36.2) | 182 / 93.8<br>(206 / 106) | 181 / 94.0<br>(206 / 106) | 181 / 93.8<br>(206 / 106) |
| | All (log-uniform) | 85.1 / 22.5<br>(97.0 / 30.6) | 168 / 85.1<br>(181 / 91.4) | 168 / 84.9<br>(181 / 91.5) | 168 / 85.0<br>(181 / 91.2) |
| `mathri_k1_p0_x4` | (0, π/2] | 170 / 29.9<br>(210 / 38.4) | 263 / 64.2<br>(306 / 74.8) | 264 / 64.3<br>(306 / 74.8) | 264 / 64.2<br>(306 / 74.9) |
| | All (log-uniform) | 131 / 27.6<br>(164 / 36.6) | 229 / 53.9<br>(262 / 62.6) | 229 / 54.0<br>(261 / 62.8) | 228 / 54.0<br>(261 / 62.6) |
| `mathri_k1_p0_x8` | (0, π/2] | 255 / 28.2<br>(351 / 40.1) | 359 / 43.8<br>(460 / 56.4) | 359 / 43.8<br>(459 / 56.3) | 359 / 43.8<br>(460 / 56.3) |
| | All (log-uniform) | 248 / 30.2<br>(322 / 39.0) | 358 / 43.8<br>(433 / 53.0) | 358 / 43.6<br>(431 / 52.9) | 359 / 43.8<br>(432 / 53.0) |
| GSL `gsl_sf_bessel_Kn` | (0, π/2] | 207 / 186 | 207 / 186 | 207 / 186 | 207 / 186 |
| | All (log-uniform) | 161 / 101 | 161 / 100 | 160 / 100 | 161 / 100 |
| Cephes `kn` | (0, π/2] | 192 / 143 | 193 / 144 | 180 / 142 | 186 / 143 |
| | All (log-uniform) | 70.6 / 54.8 | 69.5 / 54.0 | 69.3 / 54.0 | 70.2 / 54.1 |
| `mathri_k2_p0` | (0, π/2] | 79.4 / 26.4<br>(105 / 43.4) | 161 / 162<br>(187 / 190) | 162 / 162<br>(187 / 190) | 162 / 162<br>(188 / 190) |
| | All (log-uniform) | 30.9 / 22.2<br>(36.0 / 26.2) | 120 / 120<br>(127 / 127) | 120 / 120<br>(127 / 126) | 121 / 120<br>(127 / 127) |
| `mathri_k2_p0_x2` | (0, π/2] | 97.6 / 29.3<br>(125 / 44.0) | 185 / 93.7<br>(218 / 112) | 185 / 93.8<br>(217 / 112) | 185 / 93.8<br>(218 / 112) |
| | All (log-uniform) | 78.7 / 27.6<br>(91.8 / 33.7) | 167 / 84.9<br>(179 / 91.3) | 167 / 84.9<br>(179 / 91.2) | 167 / 84.9<br>(179 / 91.3) |
| `mathri_k2_p0_x4` | (0, π/2] | 165 / 31.3<br>(227 / 47.6) | 267 / 64.1<br>(329 / 80.0) | 267 / 64.2<br>(330 / 79.9) | 267 / 64.4<br>(330 / 80.2) |
| | All (log-uniform) | 149 / 32.3<br>(179 / 39.8) | 249 / 59.3<br>(277 / 66.5) | 249 / 59.0<br>(277 / 66.6) | 249 / 59.0<br>(277 / 66.2) |
| `mathri_k2_p0_x8` | (0, π/2] | 272 / 30.6<br>(403 / 46.8) | 378 / 46.1<br>(515 / 63.3) | 378 / 46.1<br>(514 / 63.3) | 377 / 46.2<br>(515 / 63.3) |
| | All (log-uniform) | 289 / 34.5<br>(370 / 44.7) | 394 / 48.2<br>(479 / 58.8) | 395 / 48.3<br>(481 / 58.9) | 394 / 48.3<br>(480 / 58.9) |
| GSL `gsl_sf_bessel_K0_scaled` | (0, π/2] | 142 / 59.5 | 142 / 58.8 | 142 / 58.8 | 142 / 58.9 |
| | All (log-uniform) | 122 / 46.1 | 122 / 45.4 | 122 / 45.3 | 122 / 45.3 |
| Cephes `k0e` | (0, π/2] | 354 / 199 | 355 / 201 | 353 / 201 | 354 / 200 |
| | All (log-uniform) | 281 / 113 | 280 / 113 | 281 / 113 | 280 / 113 |
| pxfm `f_k0e` | (0, π/2] | 161 / 83.5 | 161 / 83.4 | 161 / 83.5 | 160 / 83.4 |
| | All (log-uniform) | 164 / 85.0 | 164 / 85.0 | 164 / 84.9 | 164 / 84.9 |
| `mathri_k0e_p0` | (0, π/2] | 56.0 / 14.1<br>(74.0 / 19.9) | 134 / 134<br>(152 / 153) | 134 / 134<br>(152 / 153) | 134 / 134<br>(152 / 153) |
| | All (log-uniform) | 94.6 / 30.4<br>(126 / 45.2) | 175 / 172<br>(206 / 206) | 175 / 172<br>(206 / 206) | 175 / 172<br>(206 / 206) |
| `mathri_k0e_p0_x2` | (0, π/2] | 92.0 / 23.1<br>(106 / 29.4) | 175 / 88.6<br>(187 / 96.3) | 176 / 89.0<br>(187 / 96.2) | 175 / 88.5<br>(187 / 96.4) |
| | All (log-uniform) | 117 / 34.2<br>(141 / 49.0) | 208 / 106<br>(233 / 120) | 208 / 106<br>(234 / 120) | 208 / 106<br>(233 / 120) |
| `mathri_k0e_p0_x4` | (0, π/2] | 157 / 28.1<br>(191 / 35.1) | 252 / 60.7<br>(282 / 68.3) | 252 / 60.9<br>(282 / 68.4) | 252 / 60.7<br>(282 / 68.2) |
| | All (log-uniform) | 191 / 36.2<br>(254 / 53.6) | 292 / 70.4<br>(349 / 85.7) | 292 / 70.3<br>(349 / 85.8) | 292 / 70.2<br>(348 / 85.6) |
| `mathri_k0e_p0_x8` | (0, π/2] | 249 / 27.4<br>(329 / 37.8) | 353 / 43.0<br>(436 / 53.3) | 353 / 43.0<br>(436 / 53.3) | 353 / 43.1<br>(437 / 53.4) |
| | All (log-uniform) | 314 / 35.0<br>(435 / 50.3) | 422 / 51.6<br>(547 / 67.8) | 422 / 51.5<br>(546 / 67.6) | 422 / 51.8<br>(546 / 67.6) |
| GSL `gsl_sf_bessel_K1_scaled` | (0, π/2] | 153 / 63.1 | 153 / 62.6 | 153 / 62.7 | 153 / 62.7 |
| | All (log-uniform) | 128 / 47.2 | 128 / 46.7 | 128 / 46.7 | 128 / 46.9 |
| Cephes `k1e` | (0, π/2] | 254 / 180 | 254 / 185 | 254 / 184 | 256 / 184 |
| | All (log-uniform) | 229 / 103 | 228 / 103 | 228 / 102 | 229 / 103 |
| pxfm `f_k1e` | (0, π/2] | 166 / 92.0 | 166 / 91.8 | 167 / 91.8 | 166 / 91.8 |
| | All (log-uniform) | 102 / 55.5 | 102 / 55.4 | 102 / 55.4 | 102 / 55.3 |
| `mathri_k1e_p0` | (0, π/2] | 56.5 / 14.3<br>(74.9 / 20.1) | 135 / 135<br>(153 / 154) | 135 / 135<br>(153 / 154) | 134 / 135<br>(153 / 154) |
| | All (log-uniform) | 96.1 / 30.9<br>(127 / 46.5) | 180 / 180<br>(209 / 208) | 179 / 180<br>(209 / 208) | 179 / 180<br>(209 / 208) |
| `mathri_k1e_p0_x2` | (0, π/2] | 91.0 / 23.2<br>(107 / 29.9) | 174 / 88.2<br>(187 / 96.6) | 175 / 88.5<br>(187 / 96.6) | 175 / 88.4<br>(187 / 96.6) |
| | All (log-uniform) | 117 / 34.6<br>(144 / 50.6) | 208 / 105<br>(238 / 121) | 208 / 105<br>(238 / 121) | 208 / 106<br>(238 / 121) |
| `mathri_k1e_p0_x4` | (0, π/2] | 159 / 28.3<br>(194 / 36.4) | 253 / 61.0<br>(286 / 69.4) | 253 / 61.0<br>(286 / 69.3) | 254 / 60.9<br>(286 / 69.5) |
| | All (log-uniform) | 192 / 37.2<br>(262 / 56.1) | 296 / 71.1<br>(360 / 88.3) | 296 / 71.2<br>(359 / 88.2) | 296 / 71.2<br>(359 / 88.3) |
| `mathri_k1e_p0_x8` | (0, π/2] | 255 / 27.9<br>(342 / 39.3) | 359 / 43.7<br>(448 / 54.7) | 359 / 43.7<br>(447 / 54.7) | 358 / 43.6<br>(447 / 54.7) |
| | All (log-uniform) | 322 / 36.0<br>(447 / 52.4) | 424 / 52.0<br>(560 / 68.7) | 424 / 52.0<br>(559 / 68.6) | 425 / 52.0<br>(560 / 68.6) |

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
