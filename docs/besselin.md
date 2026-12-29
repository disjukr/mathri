# `mathri_i0_*`, `mathri_i1_*`, `mathri_i2_*`, `mathri_i0e_*`, `mathri_i1e_*`: the modified Bessel functions `I₀`, `I₁`, `I₂`

`I_n(x) = Σ_k (x/2)^(2k+n)/(k!·(k+n)!)`; `i0e` and `i1e` are `e^(-|x|)·I₀(x)` and `e^(-|x|)·I₁(x)`, Cephes' and SciPy's names
of the scaled functions, which neither overflow nor lose accuracy for large `x`. In binary32 this page is about
`mathri_i0ef_*`, `mathri_i1ef_*` and `mathri_i2f_*`; `mathri_i0f` and `mathri_i1f` have a page of their own
([besseli.md](besseli.md)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_bessel_I0_scaled` | [-π/2, π/2] | 139 / 42.4 | 138 / 42.2 | 138 / 42.2 | 138 / 42.2 |
| | All (log-uniform) | 143 / 55.7 | 143 / 55.7 | 143 / 55.6 | 143 / 55.6 |
| Cephes `i0ef` | [-π/2, π/2] | 108 / 25.1 | 108 / 23.2 | 108 / 24.1 | 108 / 23.4 |
| | All (log-uniform) | 114 / 32.3 | 114 / 32.9 | 114 / 32.9 | 114 / 33.0 |
| pxfm `f_i0ef` | [-π/2, π/2] | 62.3 / 18.7 | 62.3 / 18.4 | 62.3 / 18.5 | 62.3 / 18.5 |
| | All (log-uniform) | 55.7 / 22.4 | 55.8 / 22.4 | 55.8 / 22.4 | 55.8 / 22.4 |
| `mathri_i0ef_p0` | [-π/2, π/2] | 43.4 / 6.2<br>(46.1 / 7.0) | 125 / 125<br>(127 / 127) | 125 / 125<br>(126 / 127) | 125 / 125<br>(126 / 128) |
| | All (log-uniform) | 58.1 / 18.7<br>(61.9 / 19.0) | 137 / 137<br>(139 / 139) | 137 / 137<br>(139 / 139) | 137 / 137<br>(139 / 139) |
| `mathri_i0ef_p0_x4` | [-π/2, π/2] | 76.8 / 7.0<br>(78.3 / 7.8) | 155 / 39.2<br>(154 / 39.6) | 154 / 39.0<br>(155 / 39.3) | 154 / 38.9<br>(154 / 39.6) |
| | All (log-uniform) | 77.0 / 9.3<br>(80.7 / 10.6) | 159 / 42.1<br>(165 / 43.8) | 158 / 42.2<br>(165 / 43.9) | 159 / 42.0<br>(165 / 43.8) |
| `mathri_i0ef_p0_x8` | [-π/2, π/2] | 111 / 9.0<br>(115 / 8.6) | 214 / 25.2<br>(208 / 24.4) | 214 / 25.1<br>(208 / 24.5) | 213 / 25.0<br>(209 / 24.5) |
| | All (log-uniform) | 130 / 10.8<br>(141 / 10.9) | 227 / 26.7<br>(232 / 27.5) | 227 / 26.8<br>(232 / 27.4) | 227 / 26.7<br>(232 / 27.4) |
| `mathri_i0ef_p0_x16` | [-π/2, π/2] | 142 / 7.2<br>(157 / 8.0) | 253 / 15.2<br>(261 / 15.8) | 253 / 15.2<br>(261 / 15.8) | 253 / 15.2<br>(260 / 15.7) |
| | All (log-uniform) | 188 / 9.1<br>(202 / 10.9) | 290 / 17.7<br>(320 / 19.6) | 290 / 17.7<br>(320 / 19.4) | 289 / 17.6<br>(321 / 19.6) |
| GSL `gsl_sf_bessel_I1_scaled` | [-π/2, π/2] | 135 / 41.2 | 135 / 41.0 | 135 / 41.0 | 135 / 40.9 |
| | All (log-uniform) | 128 / 57.2 | 132 / 56.9 | 131 / 56.8 | 132 / 56.9 |
| Cephes `i1ef` | [-π/2, π/2] | 112 / 24.4 | 112 / 23.9 | 112 / 24.0 | 112 / 24.4 |
| | All (log-uniform) | 117 / 32.1 | 117 / 32.4 | 117 / 32.4 | 117 / 32.4 |
| pxfm `f_i1ef` | [-π/2, π/2] | 55.7 / 11.8 | 55.7 / 12.0 | 55.7 / 12.0 | 55.7 / 12.0 |
| | All (log-uniform) | 59.9 / 23.5 | 59.2 / 23.6 | 59.3 / 23.6 | 59.2 / 23.6 |
| `mathri_i1ef_p0` | [-π/2, π/2] | 45.9 / 6.5<br>(49.7 / 7.0) | 124 / 126<br>(134 / 131) | 124 / 125<br>(131 / 132) | 124 / 125<br>(134 / 134) |
| | All (log-uniform) | 63.8 / 19.0<br>(67.1 / 19.3) | 141 / 141<br>(144 / 143) | 141 / 141<br>(144 / 144) | 141 / 141<br>(144 / 144) |
| `mathri_i1ef_p0_x4` | [-π/2, π/2] | 78.5 / 7.1<br>(81.7 / 8.0) | 157 / 39.8<br>(158 / 40.6) | 158 / 39.8<br>(158 / 40.7) | 157 / 39.8<br>(158 / 40.6) |
| | All (log-uniform) | 83.7 / 9.7<br>(84.9 / 11.0) | 163 / 43.5<br>(178 / 46.1) | 163 / 43.9<br>(178 / 46.0) | 163 / 43.6<br>(178 / 46.2) |
| `mathri_i1ef_p0_x8` | [-π/2, π/2] | 114 / 8.8<br>(120 / 8.8) | 206 / 24.1<br>(209 / 24.7) | 206 / 24.1<br>(209 / 24.7) | 206 / 24.1<br>(209 / 24.7) |
| | All (log-uniform) | 137 / 10.9<br>(148 / 11.2) | 237 / 28.0<br>(239 / 28.6) | 237 / 28.1<br>(238 / 28.6) | 237 / 28.1<br>(238 / 28.5) |
| `mathri_i1ef_p0_x16` | [-π/2, π/2] | 147 / 7.2<br>(163 / 8.1) | 264 / 16.0<br>(269 / 16.5) | 263 / 15.9<br>(268 / 16.4) | 264 / 15.9<br>(270 / 16.4) |
| | All (log-uniform) | 192 / 9.4<br>(208 / 11.1) | 303 / 18.6<br>(331 / 20.3) | 304 / 18.7<br>(330 / 20.2) | 303 / 18.6<br>(325 / 20.3) |
| GSL `gsl_sf_bessel_In` | [-π/2, π/2] | 247 / 171 | 246 / 171 | 246 / 171 | 247 / 171 |
| | All (log-uniform) | 4057 / 3996 | 4057 / 3995 | 4057 / 3995 | 4056 / 3994 |
| Cephes `ivf` | [-π/2, π/2] | 397 / 385 | 395 / 384 | 395 / 384 | 395 / 384 |
| | All (log-uniform) | 355 / 302 | 355 / 303 | 356 / 303 | 355 / 302 |
| pxfm `f_i2f` | [-π/2, π/2] | 46.5 / 8.0 | 46.5 / 8.0 | 46.5 / 8.0 | 46.5 / 8.0 |
| | All (log-uniform) | 28.9 / 19.4 | 29.0 / 19.4 | 28.9 / 19.4 | 29.0 / 19.4 |
| `mathri_i2f_p0` | [-π/2, π/2] | 53.5 / 11.0<br>(55.0 / 12.3) | 133 / 134<br>(134 / 135) | 133 / 134<br>(134 / 135) | 133 / 134<br>(134 / 135) |
| | All (log-uniform) | 49.8 / 20.5<br>(49.9 / 21.1) | 130 / 129<br>(130 / 130) | 128 / 129<br>(130 / 130) | 129 / 129<br>(130 / 130) |
| `mathri_i2f_p0_x4` | [-π/2, π/2] | 85.2 / 11.6<br>(88.5 / 12.4) | 168 / 42.8<br>(173 / 44.0) | 167 / 42.8<br>(170 / 43.6) | 167 / 42.8<br>(169 / 43.0) |
| | All (log-uniform) | 85.3 / 12.5<br>(88.2 / 13.2) | 170 / 43.8<br>(175 / 45.1) | 170 / 43.6<br>(175 / 45.0) | 170 / 43.7<br>(175 / 45.1) |
| `mathri_i2f_p0_x8` | [-π/2, π/2] | 149 / 11.9<br>(156 / 12.6) | 243 / 29.3<br>(249 / 30.0) | 243 / 29.3<br>(248 / 29.9) | 243 / 29.2<br>(249 / 30.1) |
| | All (log-uniform) | 154 / 12.5<br>(161 / 13.3) | 249 / 29.9<br>(256 / 30.8) | 249 / 29.9<br>(255 / 30.8) | 250 / 30.0<br>(255 / 30.8) |
| `mathri_i2f_p0_x16` | [-π/2, π/2] | 220 / 11.8<br>(229 / 12.2) | 326 / 19.9<br>(336 / 20.3) | 326 / 19.9<br>(337 / 20.3) | 326 / 19.9<br>(336 / 20.3) |
| | All (log-uniform) | 229 / 12.4<br>(241 / 13.1) | 339 / 20.6<br>(349 / 21.1) | 339 / 20.6<br>(349 / 21.1) | 339 / 20.7<br>(350 / 21.1) |
| GSL `gsl_sf_bessel_I0` | [-π/2, π/2] | 130 / 38.1 | 130 / 38.1 | 130 / 38.1 | 130 / 38.0 |
| | All (log-uniform) | 28.6 / 24.4 | 28.2 / 23.8 | 28.2 / 23.8 | 28.3 / 23.9 |
| Cephes `i0` | [-π/2, π/2] | 208 / 87.5 | 207 / 87.1 | 208 / 86.8 | 207 / 87.3 |
| | All (log-uniform) | 220 / 71.4 | 219 / 71.1 | 220 / 71.3 | 219 / 72.0 |
| pxfm `f_i0` | [-π/2, π/2] | 111 / 36.8 | 111 / 36.7 | 113 / 37.0 | 113 / 37.0 |
| | All (log-uniform) | 22.8 / 19.6 | 26.2 / 21.3 | 25.9 / 21.4 | 26.1 / 21.4 |
| `mathri_i0_p0` | [-π/2, π/2] | 58.9 / 14.8<br>(79.4 / 27.1) | 140 / 142<br>(167 / 172) | 139 / 143<br>(167 / 172) | 140 / 142<br>(167 / 172) |
| | All (log-uniform) | 41.7 / 23.2<br>(51.5 / 28.1) | 131 / 129<br>(144 / 143) | 131 / 129<br>(144 / 143) | 131 / 129<br>(144 / 143) |
| `mathri_i0_p0_x2` | [-π/2, π/2] | 86.8 / 18.5<br>(96.4 / 25.4) | 167 / 86.3<br>(179 / 93.6) | 167 / 85.3<br>(179 / 92.8) | 167 / 85.6<br>(179 / 93.4) |
| | All (log-uniform) | 81.9 / 26.5<br>(95.4 / 30.6) | 169 / 85.6<br>(178 / 91.2) | 168 / 85.7<br>(179 / 91.4) | 169 / 86.0<br>(178 / 91.3) |
| `mathri_i0_p0_x4` | [-π/2, π/2] | 130 / 18.9<br>(155 / 24.2) | 217 / 51.8<br>(251 / 61.4) | 217 / 51.8<br>(251 / 61.1) | 217 / 51.8<br>(251 / 61.2) |
| | All (log-uniform) | 154 / 32.6<br>(175 / 36.4) | 246 / 58.6<br>(271 / 65.2) | 246 / 58.7<br>(272 / 65.1) | 247 / 58.5<br>(272 / 65.3) |
| `mathri_i0_p0_x8` | [-π/2, π/2] | 185 / 18.9<br>(228 / 23.3) | 291 / 35.1<br>(332 / 40.1) | 291 / 35.1<br>(333 / 40.3) | 291 / 35.1<br>(332 / 40.1) |
| | All (log-uniform) | 301 / 36.0<br>(350 / 42.5) | 410 / 50.0<br>(462 / 56.6) | 409 / 49.9<br>(462 / 56.5) | 410 / 50.0<br>(461 / 56.6) |
| GSL `gsl_sf_bessel_I1` | [-π/2, π/2] | 103 / 34.1 | 103 / 34.1 | 103 / 34.3 | 103 / 34.3 |
| | All (log-uniform) | 29.6 / 27.0 | 29.1 / 26.3 | 29.1 / 26.3 | 29.1 / 26.3 |
| Cephes `i1` | [-π/2, π/2] | 187 / 89.6 | 187 / 87.8 | 187 / 87.8 | 188 / 92.0 |
| | All (log-uniform) | 211 / 72.5 | 211 / 73.0 | 211 / 72.0 | 211 / 72.4 |
| pxfm `f_i1` | [-π/2, π/2] | 144 / 59.9 | 144 / 59.6 | 144 / 59.5 | 144 / 59.6 |
| | All (log-uniform) | 28.5 / 21.8 | 30.6 / 24.1 | 30.6 / 24.0 | 30.6 / 24.1 |
| `mathri_i1_p0` | [-π/2, π/2] | 65.2 / 16.6<br>(84.2 / 31.7) | 145 / 146<br>(175 / 178) | 145 / 146<br>(175 / 178) | 146 / 146<br>(174 / 178) |
| | All (log-uniform) | 50.5 / 24.2<br>(63.6 / 30.4) | 134 / 138<br>(149 / 149) | 136 / 138<br>(149 / 152) | 136 / 138<br>(150 / 152) |
| `mathri_i1_p0_x2` | [-π/2, π/2] | 89.8 / 19.8<br>(104 / 29.0) | 175 / 89.4<br>(194 / 99.7) | 174 / 88.9<br>(196 / 99.8) | 174 / 89.2<br>(195 / 99.9) |
| | All (log-uniform) | 89.1 / 27.1<br>(102 / 33.1) | 175 / 88.5<br>(191 / 97.2) | 174 / 88.4<br>(191 / 97.2) | 174 / 88.6<br>(191 / 97.0) |
| `mathri_i1_p0_x4` | [-π/2, π/2] | 138 / 20.3<br>(171 / 27.4) | 228 / 55.0<br>(266 / 65.3) | 229 / 54.9<br>(267 / 65.1) | 229 / 54.9<br>(266 / 65.2) |
| | All (log-uniform) | 160 / 34.6<br>(187 / 40.1) | 256 / 61.1<br>(287 / 68.7) | 256 / 60.9<br>(286 / 68.7) | 256 / 60.9<br>(287 / 68.8) |
| `mathri_i1_p0_x8` | [-π/2, π/2] | 193 / 19.4<br>(250 / 26.1) | 295 / 35.7<br>(354 / 42.9) | 296 / 35.7<br>(355 / 43.0) | 295 / 35.7<br>(354 / 42.9) |
| | All (log-uniform) | 306 / 36.6<br>(369 / 44.6) | 413 / 50.5<br>(474 / 58.3) | 413 / 50.5<br>(475 / 58.2) | 413 / 50.5<br>(474 / 58.2) |
| GSL `gsl_sf_bessel_In` | [-π/2, π/2] | 242 / 172 | 240 / 172 | 241 / 171 | 240 / 171 |
| | All (log-uniform) | 631 / 584 | 631 / 584 | 649 / 583 | 631 / 584 |
| Cephes `iv` | [-π/2, π/2] | 866 / 755 | 860 / 746 | 868 / 757 | 865 / 756 |
| | All (log-uniform) | 371 / 354 | 372 / 354 | 372 / 354 | 370 / 351 |
| pxfm `f_i2` | [-π/2, π/2] | 132 / 76.1 | 132 / 76.1 | 131 / 76.1 | 131 / 76.1 |
| | All (log-uniform) | 38.9 / 31.2 | 38.7 / 30.8 | 38.8 / 30.8 | 38.5 / 30.8 |
| `mathri_i2_p0` | [-π/2, π/2] | 65.2 / 17.3<br>(85.7 / 34.8) | 147 / 149<br>(175 / 184) | 147 / 148<br>(175 / 183) | 147 / 150<br>(174 / 186) |
| | All (log-uniform) | 43.3 / 24.2<br>(54.1 / 31.4) | 135 / 134<br>(148 / 150) | 135 / 134<br>(149 / 150) | 135 / 134<br>(149 / 150) |
| `mathri_i2_p0_x2` | [-π/2, π/2] | 90.5 / 19.9<br>(105 / 30.2) | 172 / 89.1<br>(190 / 97.2) | 173 / 89.0<br>(191 / 97.8) | 172 / 89.1<br>(192 / 97.6) |
| | All (log-uniform) | 88.5 / 27.5<br>(101 / 34.3) | 172 / 87.3<br>(187 / 95.2) | 172 / 87.4<br>(187 / 95.0) | 173 / 87.4<br>(187 / 95.2) |
| `mathri_i2_p0_x4` | [-π/2, π/2] | 139 / 21.2<br>(171 / 29.2) | 227 / 54.5<br>(269 / 65.2) | 227 / 54.4<br>(269 / 65.3) | 227 / 54.5<br>(269 / 65.3) |
| | All (log-uniform) | 162 / 34.3<br>(190 / 41.6) | 256 / 61.1<br>(290 / 69.7) | 256 / 61.1<br>(290 / 69.6) | 256 / 61.1<br>(290 / 69.6) |
| `mathri_i2_p0_x8` | [-π/2, π/2] | 195 / 19.7<br>(259 / 27.2) | 298 / 36.0<br>(360 / 44.4) | 298 / 35.9<br>(361 / 44.3) | 297 / 35.9<br>(361 / 44.3) |
| | All (log-uniform) | 309 / 37.0<br>(377 / 45.7) | 419 / 51.2<br>(487 / 60.1) | 420 / 51.2<br>(487 / 60.1) | 416 / 50.8<br>(487 / 60.0) |
| GSL `gsl_sf_bessel_I0_scaled` | [-π/2, π/2] | 133 / 40.7 | 133 / 40.7 | 133 / 40.7 | 132 / 40.6 |
| | All (log-uniform) | 127 / 48.8 | 127 / 48.8 | 127 / 48.9 | 127 / 48.8 |
| Cephes `i0e` | [-π/2, π/2] | 176 / 47.9 | 176 / 47.9 | 175 / 47.8 | 176 / 47.6 |
| | All (log-uniform) | 206 / 52.8 | 206 / 53.4 | 206 / 53.4 | 206 / 53.3 |
| pxfm `f_i0e` | [-π/2, π/2] | 121 / 46.1 | 121 / 46.3 | 121 / 46.2 | 121 / 46.3 |
| | All (log-uniform) | 71.1 / 25.3 | 71.3 / 25.2 | 71.6 / 25.1 | 70.8 / 25.1 |
| `mathri_i0e_p0` | [-π/2, π/2] | 48.1 / 9.1<br>(62.3 / 12.6) | 126 / 126<br>(141 / 141) | 126 / 127<br>(141 / 143) | 126 / 126<br>(141 / 143) |
| | All (log-uniform) | 74.8 / 24.0<br>(90.7 / 30.8) | 158 / 153<br>(172 / 170) | 158 / 153<br>(172 / 170) | 152 / 153<br>(172 / 170) |
| `mathri_i0e_p0_x2` | [-π/2, π/2] | 70.6 / 12.5<br>(78.0 / 15.3) | 154 / 78.1<br>(156 / 81.0) | 154 / 78.0<br>(156 / 81.1) | 154 / 78.0<br>(156 / 79.6) |
| | All (log-uniform) | 102 / 28.6<br>(116 / 35.0) | 190 / 96.7<br>(200 / 104) | 190 / 96.4<br>(202 / 104) | 190 / 96.7<br>(200 / 104) |
| `mathri_i0e_p0_x4` | [-π/2, π/2] | 111 / 14.3<br>(117 / 16.6) | 203 / 47.7<br>(209 / 49.5) | 203 / 47.7<br>(209 / 49.5) | 202 / 47.7<br>(209 / 49.3) |
| | All (log-uniform) | 165 / 27.9<br>(201 / 36.2) | 259 / 61.8<br>(294 / 71.3) | 260 / 61.8<br>(294 / 71.2) | 259 / 62.0<br>(294 / 71.3) |
| `mathri_i0e_p0_x8` | [-π/2, π/2] | 139 / 13.3<br>(156 / 14.7) | 241 / 28.8<br>(257 / 30.6) | 241 / 28.6<br>(256 / 30.8) | 240 / 28.7<br>(257 / 30.9) |
| | All (log-uniform) | 259 / 26.8<br>(314 / 34.9) | 360 / 43.9<br>(420 / 51.4) | 359 / 44.0<br>(420 / 51.4) | 361 / 43.9<br>(420 / 51.5) |
| GSL `gsl_sf_bessel_I1_scaled` | [-π/2, π/2] | 128 / 39.3 | 128 / 39.3 | 128 / 39.4 | 128 / 39.4 |
| | All (log-uniform) | 113 / 50.8 | 113 / 50.4 | 113 / 50.6 | 113 / 50.6 |
| Cephes `i1e` | [-π/2, π/2] | 177 / 52.6 | 177 / 52.7 | 177 / 52.7 | 177 / 52.7 |
| | All (log-uniform) | 205 / 53.7 | 205 / 53.9 | 205 / 53.7 | 205 / 53.8 |
| pxfm `f_i1e` | [-π/2, π/2] | 156 / 75.1 | 156 / 75.0 | 156 / 75.1 | 156 / 75.0 |
| | All (log-uniform) | 88.3 / 27.8 | 88.9 / 27.2 | 88.1 / 27.3 | 88.2 / 27.3 |
| `mathri_i1e_p0` | [-π/2, π/2] | 52.7 / 10.1<br>(69.5 / 17.8) | 132 / 133<br>(149 / 150) | 131 / 133<br>(149 / 151) | 133 / 134<br>(149 / 151) |
| | All (log-uniform) | 78.6 / 24.5<br>(95.7 / 33.6) | 163 / 161<br>(182 / 181) | 163 / 161<br>(182 / 181) | 162 / 161<br>(182 / 181) |
| `mathri_i1e_p0_x2` | [-π/2, π/2] | 76.1 / 13.5<br>(85.6 / 18.4) | 157 / 80.9<br>(167 / 87.2) | 157 / 81.0<br>(167 / 87.0) | 157 / 81.0<br>(167 / 87.1) |
| | All (log-uniform) | 106 / 29.3<br>(123 / 37.6) | 192 / 97.5<br>(206 / 106) | 192 / 97.5<br>(206 / 106) | 192 / 97.5<br>(205 / 106) |
| `mathri_i1e_p0_x4` | [-π/2, π/2] | 116 / 15.1<br>(133 / 18.3) | 210 / 49.2<br>(219 / 51.6) | 210 / 49.4<br>(219 / 51.9) | 210 / 49.1<br>(218 / 51.9) |
| | All (log-uniform) | 174 / 29.1<br>(216 / 39.1) | 265 / 63.0<br>(302 / 73.3) | 265 / 63.0<br>(303 / 73.5) | 265 / 63.1<br>(302 / 73.4) |
| `mathri_i1e_p0_x8` | [-π/2, π/2] | 156 / 14.5<br>(171 / 16.9) | 266 / 32.1<br>(276 / 33.1) | 264 / 31.7<br>(275 / 33.2) | 264 / 31.8<br>(276 / 33.1) |
| | All (log-uniform) | 272 / 28.5<br>(331 / 36.4) | 376 / 46.0<br>(436 / 53.2) | 376 / 45.9<br>(437 / 53.3) | 375 / 45.8<br>(435 / 53.2) |

## What they promise

Each `_p0` is within an ulp at every finite `x`, subnormal results included, with FMA and without, and with no axiom but
Lean's three (`Mathri/Special/BesselIn/F32/P0/Inst.lean`, `Mathri/Special/BesselIn/F64/P0/Inst.lean`).

| | `i0` | `i1` | `i2`, `i2f` | `i0e`, `i0ef` | `i1e`, `i1ef` |
|---|---|---|---|---|---|
| `±0` | 1 | `±0` | `+0` | 1 | `±0` |
| `±∞` | `+∞` | `±∞` | `+∞` | `+0` | `±0` |
| NaN | NaN | NaN | NaN | NaN | NaN |

`i0`, `i1`, `i2` and `i2f` give an infinity at a finite `x` only where the value, or an ulp more, is beyond the largest finite
one. `i1`, `i1e` and `i1ef` are odd, the others are even.
There is no `_cr` or `_in` version: the hard cases have not been searched.

## The programs

### binary32

`Mathri/Special/BesselIn/F32/Fn.lean`, in binary64, with `a = |x|`:

    a < 31     f_n(a) = e^(-a)·I_n(a)/a^n by a polynomial of degree 6 about the center of a's row
    a ≥ 31     √a·e^(-a)·I_n(a) by a polynomial of degree 5 in 1/a

The rows divide `[1, 32)` in eighths of each binade of `1 + a`, so that the top bits of `1 + a` give the row and one table
serves the small arguments as well. `f_n` decreases slowly and has no zero, so that nothing cancels: `i0ef` is `f₀(a)`, `i1ef`
is `x·f₁(a)` and `i2f` is `a²·f₂(a)·e^a`. In particular `I₂ = I₀ - (2/x)·I₁`, which cancels for small `x`, is not used. The
scaled functions call no exponential. One rounding to binary32 ends each program.

### binary64

`Mathri/Special/BesselIn/F64/Fn.lean`, on pairs of binary64, with the same two forms:

    a < 31     f_n(a) = e^(-a)·I_n(a)/a^n from the row of 3 + a, times a^n
    a ≥ 31     √a·e^(-a)·I_n(a) from the row of 1/a, over √a

A row is a polynomial of degree 9 about its center, whose value and slope are pairs; 32 rows divide each binade of `3 + a`, and
three more hold the large arguments. All 118 are in one table of 16 KB for each `n`.

`i0e` and `i1e` add up the pair; `i0`, `i1` and `i2` multiply it by `e^a` from the exponential's kernel, in two steps at the
end of the range, where the scale alone would overflow. The rounding of that last sum is the only one that counts: the error
before it is a few hundredths of an ulp.

## The proof

* The Taylor coefficients of `f_n` about a center are moments of `e^(-x(1 - cos t))` (`Mathri/Special/BesselI/Order.lean`),
  enclosed by a recurrence in integers. Each row is a theorem: the generator
  ([`tools/gen_bessel.py`](../tools/gen_bessel.py)) writes the coefficients and Lean's kernel checks them.
* For `a ≥ 31` the asymptotic series comes with a bound of its rest (`Mathri/Special/BesselI/Asy.lean`).
* The value before the last rounding is within `2^-26` relatively (`Mathri/Special/BesselIn/F32/Ker.lean`), and so its
  rounding is one of the two neighbours of the exact value.
* In binary64 a row's certificate (`Mathri/Special/BesselIn/F64/Cert`, written by
  [`tools/gen_bessel64.py`](../tools/gen_bessel64.py)) bounds both the polynomial's distance to `f_n` and the rounding errors
  of its evaluation. `Mathri/Special/BesselIn/F64/{Main,Scaled}.lean` carry the pair through `a^n`, `√a` and `e^a`,
  `Range.lean` covers the overflow of `i0`, `i1`, `i2` and the subnormal results of `i1`, `i1e` and `i2`.

## Tests

`tests/ext_besselin.c` compares with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`). The reference is
the power series for `|x| ≤ 60` and the asymptotic series above (`tests/ext_bessel.h`); where both hold, they are compared with
each other. Apart from the whole range and `[-40, 40]`, the inputs crowd at the borders of the programs, at the overflow (713
to 717) and at the subnormal results.
