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
| `mathri_k0f_p0` | (0, π/2] | 61.5 / 16.9<br>(63.3 / 17.7) | 139 / 139<br>(143 / 142) | 139 / 139<br>(144 / 142) | 139 / 139<br>(143 / 142) |
| | All (log-uniform) | 32.8 / 19.1<br>(35.5 / 19.7) | 120 / 119<br>(125 / 124) | 120 / 119<br>(125 / 123) | 121 / 119<br>(125 / 124) |
| `mathri_k0f_p0_x4` | (0, π/2] | 91.9 / 14.6<br>(101 / 16.9) | 179 / 46.2<br>(185 / 48.0) | 178 / 45.9<br>(185 / 47.8) | 178 / 45.9<br>(185 / 48.0) |
| | All (log-uniform) | 64.7 / 9.4<br>(72.7 / 11.1) | 147 / 38.2<br>(154 / 39.2) | 147 / 38.2<br>(154 / 39.3) | 147 / 38.1<br>(154 / 39.1) |
| `mathri_k0f_p0_x8` | (0, π/2] | 157 / 14.1<br>(175 / 16.3) | 249 / 30.4<br>(265 / 32.4) | 250 / 30.3<br>(265 / 32.4) | 250 / 30.4<br>(264 / 32.4) |
| | All (log-uniform) | 112 / 9.8<br>(126 / 11.5) | 207 / 24.6<br>(219 / 26.7) | 207 / 24.4<br>(219 / 26.7) | 208 / 24.5<br>(219 / 26.7) |
| `mathri_k0f_p0_x16` | (0, π/2] | 247 / 13.7<br>(280 / 15.9) | 343 / 21.0<br>(381 / 23.2) | 343 / 21.0<br>(383 / 23.4) | 343 / 21.0<br>(383 / 23.4) |
| | All (log-uniform) | 192 / 10.4<br>(230 / 12.8) | 298 / 18.1<br>(331 / 20.2) | 298 / 18.1<br>(333 / 20.4) | 298 / 18.1<br>(334 / 20.5) |
| GSL `gsl_sf_bessel_K1` | (0, π/2] | 171 / 83.8 | 172 / 84.1 | 172 / 83.3 | 172 / 83.8 |
| | All (log-uniform) | 96.2 / 62.0 | 96.5 / 62.4 | 96.3 / 62.1 | 96.5 / 62.1 |
| Cephes `k1f` | (0, π/2] | 133 / 72.0 | 133 / 73.2 | 133 / 73.4 | 133 / 73.8 |
| | All (log-uniform) | 136 / 52.9 | 136 / 53.9 | 136 / 53.7 | 136 / 53.8 |
| pxfm `f_k1f` | (0, π/2] | 66.0 / 20.3 | 66.0 / 20.3 | 66.0 / 20.2 | 66.1 / 20.3 |
| | All (log-uniform) | 29.6 / 19.6 | 29.7 / 19.6 | 29.6 / 19.5 | 29.5 / 19.5 |
| `mathri_k1f_p0` | (0, π/2] | 62.3 / 17.1<br>(65.3 / 17.8) | 140 / 140<br>(144 / 145) | 140 / 139<br>(144 / 145) | 140 / 139<br>(144 / 145) |
| | All (log-uniform) | 33.5 / 19.3<br>(37.5 / 19.7) | 122 / 120<br>(127 / 126) | 122 / 120<br>(127 / 126) | 122 / 120<br>(127 / 126) |
| `mathri_k1f_p0_x4` | (0, π/2] | 94.0 / 14.9<br>(102 / 17.4) | 178 / 46.4<br>(188 / 49.0) | 178 / 46.3<br>(188 / 48.9) | 179 / 46.1<br>(188 / 48.9) |
| | All (log-uniform) | 68.0 / 9.7<br>(78.3 / 11.4) | 149 / 38.6<br>(159 / 41.1) | 149 / 38.5<br>(159 / 41.2) | 149 / 38.6<br>(159 / 41.2) |
| `mathri_k1f_p0_x8` | (0, π/2] | 162 / 15.1<br>(179 / 16.7) | 259 / 32.3<br>(271 / 33.2) | 259 / 32.4<br>(271 / 33.2) | 259 / 32.4<br>(272 / 33.2) |
| | All (log-uniform) | 116 / 10.2<br>(130 / 11.8) | 211 / 25.6<br>(222 / 26.8) | 210 / 25.5<br>(222 / 26.7) | 211 / 25.5<br>(222 / 26.8) |
| `mathri_k1f_p0_x16` | (0, π/2] | 248 / 13.6<br>(287 / 16.2) | 348 / 21.3<br>(386 / 23.6) | 348 / 21.2<br>(387 / 23.6) | 348 / 21.1<br>(387 / 23.6) |
| | All (log-uniform) | 201 / 10.9<br>(234 / 13.0) | 302 / 18.4<br>(334 / 20.5) | 302 / 18.4<br>(334 / 20.5) | 302 / 18.4<br>(334 / 20.5) |
| GSL `gsl_sf_bessel_Kn` | (0, π/2] | 209 / 187 | 210 / 187 | 210 / 187 | 210 / 187 |
| | All (log-uniform) | 193 / 124 | 193 / 122 | 191 / 122 | 192 / 122 |
| Cephes `knf` | (0, π/2] | 188 / 146 | 187 / 145 | 187 / 145 | 187 / 146 |
| | All (log-uniform) | 81.5 / 58.6 | 81.0 / 58.0 | 80.9 / 58.5 | 81.1 / 58.5 |
| pxfm `f_k2f` | (0, π/2] | 69.6 / 26.3 | 69.6 / 26.4 | 69.6 / 26.4 | 69.8 / 26.5 |
| | All (log-uniform) | 29.8 / 19.4 | 29.9 / 19.4 | 29.9 / 19.4 | 29.9 / 19.5 |
| `mathri_k2f_p0` | (0, π/2] | 62.0 / 17.3<br>(63.8 / 18.1) | 140 / 140<br>(143 / 143) | 140 / 140<br>(143 / 143) | 140 / 140<br>(143 / 143) |
| | All (log-uniform) | 33.9 / 19.9<br>(36.4 / 20.1) | 122 / 120<br>(125 / 124) | 122 / 120<br>(125 / 124) | 122 / 120<br>(125 / 124) |
| `mathri_k2f_p0_x4` | (0, π/2] | 93.7 / 14.9<br>(103 / 17.4) | 179 / 48.3<br>(189 / 49.5) | 180 / 48.3<br>(189 / 49.3) | 179 / 48.3<br>(189 / 49.5) |
| | All (log-uniform) | 68.7 / 9.8<br>(76.1 / 11.5) | 150 / 38.5<br>(157 / 40.2) | 150 / 38.7<br>(157 / 40.1) | 150 / 38.7<br>(157 / 40.2) |
| `mathri_k2f_p0_x8` | (0, π/2] | 158 / 14.4<br>(179 / 16.8) | 250 / 30.4<br>(271 / 33.1) | 250 / 30.3<br>(271 / 33.0) | 250 / 30.4<br>(271 / 33.2) |
| | All (log-uniform) | 115 / 10.0<br>(130 / 12.0) | 208 / 24.6<br>(222 / 26.9) | 208 / 24.7<br>(222 / 26.9) | 207 / 24.6<br>(222 / 26.9) |
| `mathri_k2f_p0_x16` | (0, π/2] | 249 / 13.8<br>(289 / 16.3) | 351 / 21.4<br>(388 / 23.7) | 350 / 21.4<br>(389 / 23.8) | 350 / 21.4<br>(389 / 23.7) |
| | All (log-uniform) | 205 / 11.0<br>(239 / 13.2) | 306 / 18.7<br>(340 / 20.8) | 306 / 18.6<br>(338 / 20.7) | 306 / 18.7<br>(340 / 20.8) |
| GSL `gsl_sf_bessel_K0_scaled` | (0, π/2] | 149 / 61.5 | 149 / 60.7 | 149 / 60.7 | 149 / 60.8 |
| | All (log-uniform) | 129 / 48.8 | 130 / 48.1 | 130 / 48.1 | 129 / 48.3 |
| Cephes `k0ef` | (0, π/2] | 213 / 103 | 212 / 104 | 212 / 103 | 212 / 103 |
| | All (log-uniform) | 168 / 59.8 | 167 / 59.5 | 167 / 61.1 | 167 / 58.9 |
| pxfm `f_k0ef` | (0, π/2] | 58.7 / 20.6 | 58.7 / 20.9 | 58.7 / 20.9 | 58.8 / 20.9 |
| | All (log-uniform) | 67.4 / 21.7 | 67.3 / 21.8 | 67.4 / 21.9 | 67.3 / 21.8 |
| `mathri_k0ef_p0` | (0, π/2] | 56.5 / 14.6<br>(59.6 / 15.8) | 132 / 132<br>(137 / 138) | 132 / 132<br>(137 / 138) | 132 / 132<br>(137 / 138) |
| | All (log-uniform) | 63.2 / 20.4<br>(64.1 / 21.8) | 142 / 142<br>(145 / 145) | 142 / 142<br>(145 / 145) | 142 / 142<br>(145 / 145) |
| `mathri_k0ef_p0_x4` | (0, π/2] | 80.0 / 12.9<br>(88.7 / 15.1) | 166 / 43.3<br>(172 / 44.0) | 166 / 43.3<br>(172 / 44.1) | 166 / 43.3<br>(171 / 44.5) |
| | All (log-uniform) | 81.8 / 13.4<br>(90.3 / 15.7) | 167 / 42.4<br>(176 / 44.9) | 167 / 42.4<br>(176 / 44.9) | 167 / 42.4<br>(176 / 44.9) |
| `mathri_k0ef_p0_x8` | (0, π/2] | 144 / 14.1<br>(160 / 15.8) | 236 / 27.8<br>(251 / 29.7) | 236 / 27.9<br>(251 / 29.7) | 236 / 27.8<br>(251 / 29.7) |
| | All (log-uniform) | 148 / 13.3<br>(169 / 15.7) | 245 / 29.8<br>(261 / 31.8) | 246 / 29.9<br>(261 / 31.9) | 245 / 29.9<br>(261 / 32.0) |
| `mathri_k0ef_p0_x16` | (0, π/2] | 236 / 13.4<br>(273 / 15.5) | 342 / 20.8<br>(374 / 22.8) | 342 / 20.8<br>(373 / 22.9) | 341 / 20.8<br>(374 / 22.8) |
| | All (log-uniform) | 260 / 14.1<br>(292 / 16.5) | 376 / 22.9<br>(403 / 24.9) | 377 / 22.8<br>(403 / 24.9) | 377 / 22.9<br>(402 / 24.8) |
| GSL `gsl_sf_bessel_K1_scaled` | (0, π/2] | 161 / 64.7 | 160 / 64.2 | 160 / 64.3 | 160 / 64.3 |
| | All (log-uniform) | 136 / 49.9 | 136 / 49.5 | 136 / 49.5 | 136 / 49.8 |
| Cephes `k1ef` | (0, π/2] | 148 / 90.8 | 148 / 91.8 | 148 / 91.9 | 148 / 93.6 |
| | All (log-uniform) | 137 / 56.3 | 137 / 59.1 | 137 / 58.3 | 137 / 59.4 |
| pxfm `f_k1ef` | (0, π/2] | 63.9 / 20.9 | 63.9 / 20.9 | 63.9 / 20.9 | 63.9 / 20.8 |
| | All (log-uniform) | 54.1 / 21.2 | 54.2 / 21.2 | 54.2 / 21.2 | 54.3 / 21.2 |
| `mathri_k1ef_p0` | (0, π/2] | 57.1 / 15.0<br>(60.2 / 16.1) | 134 / 133<br>(136 / 138) | 134 / 133<br>(136 / 138) | 134 / 133<br>(136 / 138) |
| | All (log-uniform) | 63.5 / 21.3<br>(64.8 / 22.4) | 143 / 143<br>(144 / 144) | 143 / 143<br>(145 / 144) | 143 / 143<br>(144 / 144) |
| `mathri_k1ef_p0_x4` | (0, π/2] | 82.1 / 13.3<br>(91.4 / 15.3) | 171 / 44.6<br>(176 / 45.5) | 170 / 44.5<br>(176 / 45.3) | 170 / 44.7<br>(176 / 45.4) |
| | All (log-uniform) | 83.1 / 13.8<br>(91.9 / 15.9) | 167 / 43.8<br>(177 / 45.2) | 168 / 43.8<br>(177 / 45.2) | 166 / 43.7<br>(177 / 45.2) |
| `mathri_k1ef_p0_x8` | (0, π/2] | 147 / 14.4<br>(163 / 16.2) | 236 / 27.8<br>(254 / 30.2) | 236 / 27.8<br>(254 / 30.2) | 237 / 27.8<br>(254 / 30.1) |
| | All (log-uniform) | 150 / 13.8<br>(172 / 16.1) | 250 / 30.1<br>(265 / 32.2) | 249 / 30.2<br>(265 / 32.3) | 249 / 30.1<br>(266 / 32.2) |
| `mathri_k1ef_p0_x16` | (0, π/2] | 236 / 13.6<br>(291 / 16.2) | 344 / 20.9<br>(398 / 24.1) | 344 / 20.8<br>(398 / 24.2) | 344 / 20.9<br>(398 / 24.3) |
| | All (log-uniform) | 261 / 14.5<br>(311 / 17.4) | 380 / 23.1<br>(417 / 25.6) | 380 / 23.1<br>(416 / 25.6) | 380 / 23.1<br>(416 / 25.6) |
| GSL `gsl_sf_bessel_K0` | (0, π/2] | 154 / 77.4 | 151 / 76.7 | 151 / 76.6 | 151 / 76.7 |
| | All (log-uniform) | 76.7 / 53.9 | 76.8 / 53.4 | 77.0 / 53.4 | 76.7 / 53.7 |
| Cephes `k0` | (0, π/2] | 287 / 152 | 287 / 151 | 286 / 151 | 288 / 152 |
| | All (log-uniform) | 254 / 94.3 | 254 / 95.1 | 254 / 93.5 | 255 / 93.4 |
| pxfm `f_k0` | (0, π/2] | 157 / 81.2 | 156 / 81.0 | 156 / 81.0 | 156 / 81.1 |
| | All (log-uniform) | 80.8 / 44.7 | 80.7 / 44.7 | 80.6 / 44.6 | 80.8 / 44.7 |
| `mathri_k0_p0` | (0, π/2] | 62.3 / 18.2<br>(83.7 / 28.7) | 143 / 149<br>(172 / 173) | 144 / 148<br>(172 / 173) | 143 / 148<br>(172 / 173) |
| | All (log-uniform) | 46.1 / 23.9<br>(57.8 / 29.5) | 136 / 135<br>(148 / 148) | 136 / 135<br>(148 / 148) | 136 / 135<br>(148 / 148) |
| `mathri_k0_p0_x2` | (0, π/2] | 99.7 / 26.2<br>(118 / 35.5) | 181 / 94.1<br>(205 / 107) | 181 / 94.2<br>(205 / 107) | 181 / 94.1<br>(205 / 107) |
| | All (log-uniform) | 83.9 / 23.2<br>(96.2 / 28.9) | 167 / 84.5<br>(182 / 91.9) | 168 / 84.5<br>(182 / 92.0) | 168 / 84.5<br>(182 / 91.9) |
| `mathri_k0_p0_x4` | (0, π/2] | 170 / 29.1<br>(206 / 37.2) | 261 / 63.7<br>(300 / 74.2) | 261 / 63.6<br>(300 / 74.2) | 261 / 63.5<br>(300 / 74.3) |
| | All (log-uniform) | 129 / 28.3<br>(158 / 34.7) | 227 / 53.7<br>(253 / 60.6) | 227 / 53.8<br>(253 / 60.6) | 227 / 53.8<br>(254 / 60.6) |
| `mathri_k0_p0_x8` | (0, π/2] | 253 / 27.0<br>(340 / 38.3) | 355 / 43.5<br>(445 / 54.5) | 355 / 43.5<br>(444 / 54.5) | 355 / 43.5<br>(444 / 54.4) |
| | All (log-uniform) | 261 / 31.3<br>(319 / 38.6) | 364 / 44.3<br>(425 / 51.9) | 364 / 44.5<br>(424 / 51.9) | 365 / 44.6<br>(425 / 52.0) |
| GSL `gsl_sf_bessel_K1` | (0, π/2] | 165 / 81.8 | 166 / 81.0 | 166 / 80.9 | 166 / 81.1 |
| | All (log-uniform) | 86.3 / 56.3 | 85.5 / 55.7 | 85.7 / 55.7 | 85.8 / 55.8 |
| Cephes `k1` | (0, π/2] | 239 / 146 | 239 / 150 | 238 / 150 | 239 / 150 |
| | All (log-uniform) | 228 / 92.2 | 229 / 92.8 | 228 / 92.8 | 228 / 93.7 |
| pxfm `f_k1` | (0, π/2] | 161 / 89.5 | 161 / 89.6 | 161 / 89.7 | 161 / 89.6 |
| | All (log-uniform) | 26.2 / 19.9 | 26.0 / 19.9 | 26.1 / 19.9 | 26.0 / 19.9 |
| `mathri_k1_p0` | (0, π/2] | 62.0 / 18.1<br>(84.4 / 29.3) | 143 / 148<br>(171 / 173) | 143 / 148<br>(171 / 173) | 143 / 148<br>(170 / 173) |
| | All (log-uniform) | 45.3 / 23.0<br>(57.3 / 30.6) | 137 / 136<br>(148 / 148) | 136 / 136<br>(149 / 149) | 137 / 136<br>(149 / 149) |
| `mathri_k1_p0_x2` | (0, π/2] | 99.7 / 26.2<br>(118 / 36.0) | 180 / 94.3<br>(208 / 108) | 181 / 94.1<br>(208 / 108) | 181 / 94.2<br>(208 / 108) |
| | All (log-uniform) | 85.0 / 22.3<br>(97.3 / 30.4) | 168 / 85.0<br>(182 / 92.0) | 168 / 85.0<br>(182 / 91.9) | 168 / 85.0<br>(182 / 92.0) |
| `mathri_k1_p0_x4` | (0, π/2] | 170 / 29.1<br>(210 / 38.0) | 260 / 63.3<br>(304 / 74.8) | 260 / 63.3<br>(303 / 74.8) | 260 / 63.2<br>(303 / 74.8) |
| | All (log-uniform) | 130 / 27.3<br>(160 / 35.5) | 228 / 54.0<br>(257 / 61.5) | 228 / 53.9<br>(257 / 61.5) | 227 / 53.8<br>(256 / 61.4) |
| `mathri_k1_p0_x8` | (0, π/2] | 253 / 26.8<br>(349 / 39.5) | 354 / 43.5<br>(451 / 55.3) | 354 / 43.5<br>(450 / 55.3) | 355 / 43.5<br>(451 / 55.3) |
| | All (log-uniform) | 254 / 30.7<br>(327 / 39.4) | 356 / 43.5<br>(430 / 52.6) | 356 / 43.5<br>(431 / 52.7) | 357 / 43.6<br>(430 / 52.6) |
| GSL `gsl_sf_bessel_Kn` | (0, π/2] | 207 / 186 | 207 / 186 | 207 / 186 | 207 / 186 |
| | All (log-uniform) | 161 / 101 | 161 / 100 | 160 / 100 | 161 / 100 |
| Cephes `kn` | (0, π/2] | 192 / 143 | 193 / 144 | 180 / 142 | 186 / 143 |
| | All (log-uniform) | 70.6 / 54.8 | 69.5 / 54.0 | 69.3 / 54.0 | 70.2 / 54.1 |
| `mathri_k2_p0` | (0, π/2] | 78.8 / 26.1<br>(104 / 43.1) | 161 / 163<br>(188 / 190) | 161 / 163<br>(188 / 190) | 161 / 163<br>(188 / 190) |
| | All (log-uniform) | 30.6 / 21.9<br>(35.5 / 25.4) | 120 / 120<br>(129 / 126) | 120 / 120<br>(129 / 126) | 120 / 120<br>(129 / 126) |
| `mathri_k2_p0_x2` | (0, π/2] | 98.1 / 29.2<br>(123 / 43.9) | 186 / 94.5<br>(217 / 111) | 185 / 94.6<br>(217 / 111) | 186 / 94.4<br>(217 / 111) |
| | All (log-uniform) | 79.1 / 27.5<br>(90.0 / 33.6) | 168 / 85.1<br>(179 / 91.5) | 168 / 85.0<br>(179 / 91.4) | 168 / 85.0<br>(179 / 91.6) |
| `mathri_k2_p0_x4` | (0, π/2] | 163 / 30.1<br>(227 / 46.5) | 264 / 63.2<br>(326 / 80.1) | 264 / 63.3<br>(326 / 80.1) | 264 / 63.2<br>(327 / 80.2) |
| | All (log-uniform) | 142 / 31.7<br>(175 / 39.3) | 243 / 57.4<br>(270 / 64.8) | 241 / 57.2<br>(269 / 64.5) | 243 / 57.6<br>(270 / 64.5) |
| `mathri_k2_p0_x8` | (0, π/2] | 271 / 29.3<br>(402 / 46.2) | 374 / 45.7<br>(506 / 62.1) | 374 / 45.7<br>(506 / 62.1) | 373 / 45.7<br>(506 / 62.1) |
| | All (log-uniform) | 282 / 33.9<br>(365 / 43.8) | 390 / 47.7<br>(473 / 58.1) | 392 / 47.7<br>(475 / 58.2) | 391 / 47.9<br>(474 / 58.1) |
| GSL `gsl_sf_bessel_K0_scaled` | (0, π/2] | 142 / 59.5 | 142 / 58.8 | 142 / 58.8 | 142 / 58.9 |
| | All (log-uniform) | 122 / 46.1 | 122 / 45.4 | 122 / 45.3 | 122 / 45.3 |
| Cephes `k0e` | (0, π/2] | 354 / 199 | 355 / 201 | 353 / 201 | 354 / 200 |
| | All (log-uniform) | 281 / 113 | 280 / 113 | 281 / 113 | 280 / 113 |
| pxfm `f_k0e` | (0, π/2] | 161 / 83.5 | 161 / 83.4 | 161 / 83.5 | 160 / 83.4 |
| | All (log-uniform) | 164 / 85.0 | 164 / 85.0 | 164 / 84.9 | 164 / 84.9 |
| `mathri_k0e_p0` | (0, π/2] | 56.0 / 13.8<br>(74.0 / 19.9) | 133 / 134<br>(152 / 153) | 133 / 134<br>(152 / 153) | 133 / 134<br>(152 / 153) |
| | All (log-uniform) | 94.3 / 29.7<br>(125 / 45.0) | 174 / 172<br>(205 / 206) | 174 / 172<br>(205 / 206) | 174 / 172<br>(205 / 206) |
| `mathri_k0e_p0_x2` | (0, π/2] | 92.3 / 23.2<br>(106 / 29.3) | 176 / 90.1<br>(187 / 96.6) | 176 / 89.9<br>(187 / 96.7) | 176 / 89.9<br>(187 / 96.7) |
| | All (log-uniform) | 118 / 34.4<br>(141 / 49.0) | 208 / 106<br>(230 / 119) | 208 / 106<br>(231 / 119) | 208 / 106<br>(231 / 119) |
| `mathri_k0e_p0_x4` | (0, π/2] | 159 / 27.3<br>(186 / 34.8) | 251 / 60.4<br>(277 / 67.3) | 251 / 60.4<br>(277 / 67.5) | 251 / 60.4<br>(277 / 67.2) |
| | All (log-uniform) | 189 / 34.8<br>(250 / 51.9) | 289 / 68.9<br>(347 / 85.1) | 288 / 68.8<br>(347 / 85.1) | 288 / 68.9<br>(347 / 85.1) |
| `mathri_k0e_p0_x8` | (0, π/2] | 252 / 27.1<br>(327 / 36.5) | 356 / 43.3<br>(430 / 52.4) | 356 / 43.4<br>(429 / 52.4) | 356 / 43.3<br>(429 / 52.5) |
| | All (log-uniform) | 312 / 33.9<br>(425 / 48.6) | 410 / 50.2<br>(535 / 65.8) | 410 / 50.3<br>(535 / 65.8) | 410 / 50.2<br>(535 / 65.6) |
| GSL `gsl_sf_bessel_K1_scaled` | (0, π/2] | 153 / 63.1 | 153 / 62.6 | 153 / 62.7 | 153 / 62.7 |
| | All (log-uniform) | 128 / 47.2 | 128 / 46.7 | 128 / 46.7 | 128 / 46.9 |
| Cephes `k1e` | (0, π/2] | 254 / 180 | 254 / 185 | 254 / 184 | 256 / 184 |
| | All (log-uniform) | 229 / 103 | 228 / 103 | 228 / 102 | 229 / 103 |
| pxfm `f_k1e` | (0, π/2] | 166 / 92.0 | 166 / 91.8 | 167 / 91.8 | 166 / 91.8 |
| | All (log-uniform) | 102 / 55.5 | 102 / 55.4 | 102 / 55.4 | 102 / 55.3 |
| `mathri_k1e_p0` | (0, π/2] | 56.5 / 14.1<br>(74.8 / 20.1) | 134 / 135<br>(153 / 154) | 134 / 135<br>(153 / 154) | 134 / 135<br>(153 / 154) |
| | All (log-uniform) | 96.9 / 30.2<br>(126 / 46.2) | 180 / 179<br>(210 / 210) | 180 / 179<br>(210 / 210) | 180 / 179<br>(210 / 210) |
| `mathri_k1e_p0_x2` | (0, π/2] | 91.1 / 23.1<br>(106 / 29.8) | 175 / 89.6<br>(187 / 97.2) | 175 / 89.7<br>(187 / 97.2) | 175 / 89.6<br>(187 / 97.1) |
| | All (log-uniform) | 118 / 34.7<br>(142 / 50.7) | 207 / 106<br>(233 / 120) | 207 / 106<br>(234 / 120) | 207 / 106<br>(234 / 120) |
| `mathri_k1e_p0_x4` | (0, π/2] | 159 / 27.8<br>(192 / 36.2) | 253 / 60.6<br>(285 / 69.5) | 253 / 60.7<br>(285 / 69.5) | 253 / 60.6<br>(285 / 69.5) |
| | All (log-uniform) | 194 / 35.7<br>(261 / 54.0) | 292 / 69.8<br>(355 / 87.5) | 292 / 69.8<br>(355 / 87.4) | 292 / 69.8<br>(355 / 87.5) |
| `mathri_k1e_p0_x8` | (0, π/2] | 255 / 27.6<br>(341 / 38.3) | 355 / 43.3<br>(447 / 54.3) | 355 / 43.3<br>(445 / 54.3) | 355 / 43.3<br>(446 / 54.3) |
| | All (log-uniform) | 313 / 34.6<br>(442 / 50.8) | 411 / 50.5<br>(551 / 67.8) | 412 / 50.4<br>(551 / 67.9) | 412 / 50.6<br>(551 / 67.8) |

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

#### Outside round-to-nearest

`mathri_k0f_p0`, `mathri_k1f_p0`, `mathri_k2f_p0`, `mathri_k0ef_p0` and `mathri_k1ef_p0` run their `_p0_any` programs
there, without a change of the rounding mode (`Mathri/Special/BesselK/F32/P0/Any.lean`): the same scheme in binary64 in
the caller's mode, around the `log` of that mode, and the rounding to binary32 on the words of the binary64, to nearest
in every mode. `k1f`, `k2f`, `k0ef` and `k1ef` give `+∞` where the binary64 reaches the largest finite binary32. They are
within an ulp in all modes, with no axiom (`any_spec`).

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
