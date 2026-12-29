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
| `mathri_i0ef_p0` | [-π/2, π/2] | 45.4 / 5.0<br>(48.5 / 5.7) | 126 / 124<br>(128 / 128) | 125 / 124<br>(128 / 129) | 126 / 124<br>(128 / 129) |
| | All (log-uniform) | 58.6 / 17.8<br>(62.0 / 18.4) | 137 / 137<br>(140 / 140) | 137 / 137<br>(139 / 140) | 137 / 137<br>(140 / 140) |
| `mathri_i0ef_p0_x4` | [-π/2, π/2] | 63.9 / 5.3<br>(65.8 / 5.6) | 144 / 36.5<br>(147 / 37.2) | 144 / 36.5<br>(146 / 36.9) | 144 / 36.2<br>(147 / 37.6) |
| | All (log-uniform) | 66.9 / 7.0<br>(69.5 / 8.2) | 147 / 37.6<br>(153 / 38.5) | 147 / 37.6<br>(153 / 38.5) | 147 / 37.7<br>(153 / 38.6) |
| `mathri_i0ef_p0_x8` | [-π/2, π/2] | 96.9 / 7.8<br>(91.1 / 7.5) | 186 / 21.4<br>(186 / 21.7) | 185 / 21.4<br>(188 / 21.6) | 185 / 21.4<br>(186 / 21.6) |
| | All (log-uniform) | 116 / 9.4<br>(125 / 9.3) | 219 / 25.7<br>(216 / 25.6) | 219 / 25.6<br>(216 / 25.7) | 219 / 25.7<br>(216 / 25.7) |
| `mathri_i0ef_p0_x16` | [-π/2, π/2] | 111 / 5.7<br>(122 / 6.1) | 216 / 13.0<br>(222 / 13.3) | 216 / 13.1<br>(222 / 13.3) | 215 / 12.9<br>(223 / 13.3) |
| | All (log-uniform) | 159 / 7.6<br>(167 / 8.4) | 269 / 16.2<br>(289 / 17.7) | 270 / 16.2<br>(288 / 17.3) | 270 / 16.4<br>(287 / 17.6) |
| GSL `gsl_sf_bessel_I1_scaled` | [-π/2, π/2] | 135 / 41.2 | 135 / 41.0 | 135 / 41.0 | 135 / 40.9 |
| | All (log-uniform) | 128 / 57.2 | 132 / 56.9 | 131 / 56.8 | 132 / 56.9 |
| Cephes `i1ef` | [-π/2, π/2] | 112 / 24.4 | 112 / 23.9 | 112 / 24.0 | 112 / 24.4 |
| | All (log-uniform) | 117 / 32.1 | 117 / 32.4 | 117 / 32.4 | 117 / 32.4 |
| pxfm `f_i1ef` | [-π/2, π/2] | 55.7 / 11.8 | 55.7 / 12.0 | 55.7 / 12.0 | 55.7 / 12.0 |
| | All (log-uniform) | 59.9 / 23.5 | 59.2 / 23.6 | 59.3 / 23.6 | 59.2 / 23.6 |
| `mathri_i1ef_p0` | [-π/2, π/2] | 48.0 / 5.0<br>(51.4 / 6.2) | 130 / 130<br>(131 / 131) | 127 / 128<br>(133 / 133) | 127 / 128<br>(131 / 132) |
| | All (log-uniform) | 64.1 / 18.2<br>(67.1 / 18.5) | 142 / 142<br>(145 / 145) | 142 / 142<br>(145 / 145) | 142 / 142<br>(145 / 145) |
| `mathri_i1ef_p0_x4` | [-π/2, π/2] | 67.3 / 5.2<br>(69.2 / 6.0) | 147 / 36.9<br>(150 / 37.9) | 146 / 36.6<br>(150 / 38.0) | 146 / 36.9<br>(150 / 38.0) |
| | All (log-uniform) | 71.0 / 7.4<br>(74.0 / 8.8) | 154 / 39.1<br>(160 / 40.9) | 152 / 38.8<br>(160 / 40.7) | 152 / 38.7<br>(160 / 40.7) |
| `mathri_i1ef_p0_x8` | [-π/2, π/2] | 98.9 / 7.9<br>(95.7 / 7.6) | 187 / 21.6<br>(191 / 22.0) | 187 / 21.7<br>(191 / 22.1) | 187 / 21.6<br>(191 / 22.0) |
| | All (log-uniform) | 125 / 9.6<br>(133 / 9.5) | 227 / 26.8<br>(227 / 27.0) | 228 / 26.8<br>(227 / 27.0) | 227 / 26.8<br>(226 / 26.9) |
| `mathri_i1ef_p0_x16` | [-π/2, π/2] | 126 / 6.4<br>(131 / 6.5) | 233 / 14.0<br>(233 / 14.2) | 232 / 14.0<br>(235 / 14.2) | 233 / 14.0<br>(234 / 14.2) |
| | All (log-uniform) | 175 / 8.3<br>(174 / 8.8) | 281 / 17.3<br>(292 / 17.8) | 282 / 17.3<br>(292 / 17.8) | 282 / 17.3<br>(293 / 17.8) |
| GSL `gsl_sf_bessel_In` | [-π/2, π/2] | 247 / 171 | 246 / 171 | 246 / 171 | 247 / 171 |
| | All (log-uniform) | 4057 / 3996 | 4057 / 3995 | 4057 / 3995 | 4056 / 3994 |
| Cephes `ivf` | [-π/2, π/2] | 397 / 385 | 395 / 384 | 395 / 384 | 395 / 384 |
| | All (log-uniform) | 355 / 302 | 355 / 303 | 356 / 303 | 355 / 302 |
| pxfm `f_i2f` | [-π/2, π/2] | 46.5 / 8.0 | 46.5 / 8.0 | 46.5 / 8.0 | 46.5 / 8.0 |
| | All (log-uniform) | 28.9 / 19.4 | 29.0 / 19.4 | 28.9 / 19.4 | 29.0 / 19.4 |
| `mathri_i2f_p0` | [-π/2, π/2] | 53.9 / 10.6<br>(55.8 / 12.3) | 134 / 134<br>(135 / 137) | 135 / 134<br>(136 / 136) | 134 / 134<br>(135 / 137) |
| | All (log-uniform) | 49.6 / 20.0<br>(49.8 / 20.1) | 129 / 129<br>(129 / 130) | 129 / 129<br>(129 / 129) | 129 / 129<br>(129 / 130) |
| `mathri_i2f_p0_x4` | [-π/2, π/2] | 73.6 / 9.0<br>(75.2 / 9.9) | 156 / 39.8<br>(158 / 40.8) | 154 / 39.3<br>(158 / 40.6) | 154 / 40.0<br>(158 / 41.1) |
| | All (log-uniform) | 73.7 / 9.7<br>(75.7 / 10.4) | 157 / 40.7<br>(160 / 40.9) | 157 / 40.8<br>(159 / 41.0) | 158 / 40.8<br>(160 / 41.0) |
| `mathri_i2f_p0_x8` | [-π/2, π/2] | 131 / 10.2<br>(136 / 10.1) | 226 / 26.6<br>(231 / 27.6) | 225 / 26.7<br>(233 / 27.9) | 225 / 26.7<br>(232 / 27.9) |
| | All (log-uniform) | 133 / 10.7<br>(141 / 10.8) | 230 / 27.3<br>(238 / 28.5) | 231 / 27.2<br>(240 / 28.6) | 230 / 27.3<br>(239 / 28.5) |
| `mathri_i2f_p0_x16` | [-π/2, π/2] | 176 / 9.1<br>(190 / 9.8) | 284 / 17.4<br>(298 / 18.1) | 284 / 17.5<br>(298 / 18.1) | 285 / 17.4<br>(298 / 18.1) |
| | All (log-uniform) | 188 / 10.0<br>(203 / 10.7) | 298 / 18.1<br>(312 / 18.9) | 298 / 18.1<br>(311 / 18.8) | 298 / 18.0<br>(311 / 18.9) |
| GSL `gsl_sf_bessel_I0` | [-π/2, π/2] | 130 / 38.1 | 130 / 38.1 | 130 / 38.1 | 130 / 38.0 |
| | All (log-uniform) | 28.6 / 24.4 | 28.2 / 23.8 | 28.2 / 23.8 | 28.3 / 23.9 |
| Cephes `i0` | [-π/2, π/2] | 208 / 87.5 | 207 / 87.1 | 208 / 86.8 | 207 / 87.3 |
| | All (log-uniform) | 220 / 71.4 | 219 / 71.1 | 220 / 71.3 | 219 / 72.0 |
| pxfm `f_i0` | [-π/2, π/2] | 111 / 36.8 | 111 / 36.7 | 113 / 37.0 | 113 / 37.0 |
| | All (log-uniform) | 22.8 / 19.6 | 26.2 / 21.3 | 25.9 / 21.4 | 26.1 / 21.4 |
| `mathri_i0_p0` | [-π/2, π/2] | 58.9 / 14.8<br>(79.4 / 26.9) | 140 / 144<br>(167 / 172) | 140 / 144<br>(167 / 172) | 140 / 144<br>(167 / 172) |
| | All (log-uniform) | 41.6 / 23.3<br>(51.1 / 27.9) | 132 / 130<br>(144 / 143) | 132 / 130<br>(144 / 143) | 132 / 130<br>(144 / 143) |
| `mathri_i0_p0_x2` | [-π/2, π/2] | 85.5 / 18.3<br>(96.4 / 25.4) | 167 / 86.1<br>(181 / 94.4) | 167 / 86.0<br>(181 / 94.5) | 167 / 86.0<br>(181 / 94.5) |
| | All (log-uniform) | 83.8 / 26.6<br>(95.9 / 30.4) | 169 / 86.0<br>(179 / 91.9) | 169 / 86.0<br>(179 / 92.0) | 169 / 86.1<br>(178 / 91.9) |
| `mathri_i0_p0_x4` | [-π/2, π/2] | 129 / 19.0<br>(154 / 24.2) | 217 / 51.5<br>(250 / 61.4) | 217 / 51.5<br>(250 / 61.5) | 217 / 51.6<br>(250 / 61.5) |
| | All (log-uniform) | 154 / 32.8<br>(174 / 36.2) | 247 / 58.5<br>(269 / 65.0) | 247 / 58.4<br>(270 / 64.6) | 247 / 58.5<br>(269 / 64.6) |
| `mathri_i0_p0_x8` | [-π/2, π/2] | 189 / 18.8<br>(231 / 23.4) | 291 / 35.1<br>(330 / 40.0) | 291 / 35.1<br>(330 / 39.9) | 292 / 35.1<br>(330 / 40.0) |
| | All (log-uniform) | 304 / 36.4<br>(353 / 42.6) | 409 / 50.0<br>(458 / 56.0) | 410 / 50.1<br>(458 / 55.9) | 410 / 50.0<br>(457 / 55.8) |
| GSL `gsl_sf_bessel_I1` | [-π/2, π/2] | 103 / 34.1 | 103 / 34.1 | 103 / 34.3 | 103 / 34.3 |
| | All (log-uniform) | 29.6 / 27.0 | 29.1 / 26.3 | 29.1 / 26.3 | 29.1 / 26.3 |
| Cephes `i1` | [-π/2, π/2] | 187 / 89.6 | 187 / 87.8 | 187 / 87.8 | 188 / 92.0 |
| | All (log-uniform) | 211 / 72.5 | 211 / 73.0 | 211 / 72.0 | 211 / 72.4 |
| pxfm `f_i1` | [-π/2, π/2] | 144 / 59.9 | 144 / 59.6 | 144 / 59.5 | 144 / 59.6 |
| | All (log-uniform) | 28.5 / 21.8 | 30.6 / 24.1 | 30.6 / 24.0 | 30.6 / 24.1 |
| `mathri_i1_p0` | [-π/2, π/2] | 65.1 / 16.6<br>(86.0 / 31.6) | 146 / 146<br>(175 / 178) | 145 / 146<br>(175 / 178) | 146 / 146<br>(173 / 178) |
| | All (log-uniform) | 50.5 / 24.2<br>(63.3 / 30.4) | 136 / 138<br>(150 / 152) | 136 / 138<br>(148 / 152) | 136 / 138<br>(149 / 152) |
| `mathri_i1_p0_x2` | [-π/2, π/2] | 90.5 / 19.8<br>(105 / 29.0) | 174 / 89.0<br>(193 / 100) | 173 / 88.0<br>(193 / 100) | 172 / 87.8<br>(193 / 100) |
| | All (log-uniform) | 87.8 / 26.8<br>(104 / 33.0) | 174 / 88.7<br>(191 / 97.0) | 174 / 89.1<br>(190 / 97.3) | 174 / 88.7<br>(191 / 97.6) |
| `mathri_i1_p0_x4` | [-π/2, π/2] | 138 / 19.4<br>(169 / 27.7) | 227 / 54.0<br>(262 / 64.4) | 227 / 54.0<br>(262 / 64.5) | 227 / 54.1<br>(262 / 64.4) |
| | All (log-uniform) | 159 / 31.8<br>(187 / 39.7) | 249 / 59.1<br>(282 / 67.7) | 252 / 59.9<br>(282 / 67.8) | 252 / 59.9<br>(282 / 67.7) |
| `mathri_i1_p0_x8` | [-π/2, π/2] | 189 / 18.9<br>(250 / 25.9) | 292 / 35.1<br>(355 / 43.0) | 292 / 35.2<br>(355 / 43.0) | 292 / 35.3<br>(355 / 42.9) |
| | All (log-uniform) | 305 / 36.5<br>(367 / 44.5) | 408 / 49.8<br>(474 / 58.1) | 407 / 49.8<br>(474 / 58.2) | 407 / 49.8<br>(474 / 58.1) |
| GSL `gsl_sf_bessel_In` | [-π/2, π/2] | 242 / 172 | 240 / 172 | 241 / 171 | 240 / 171 |
| | All (log-uniform) | 631 / 584 | 631 / 584 | 649 / 583 | 631 / 584 |
| Cephes `iv` | [-π/2, π/2] | 866 / 755 | 860 / 746 | 868 / 757 | 865 / 756 |
| | All (log-uniform) | 371 / 354 | 372 / 354 | 372 / 354 | 370 / 351 |
| pxfm `f_i2` | [-π/2, π/2] | 132 / 76.1 | 132 / 76.1 | 131 / 76.1 | 131 / 76.1 |
| | All (log-uniform) | 38.9 / 31.2 | 38.7 / 30.8 | 38.8 / 30.8 | 38.5 / 30.8 |
| `mathri_i2_p0` | [-π/2, π/2] | 65.1 / 17.2<br>(85.5 / 34.6) | 148 / 152<br>(177 / 187) | 148 / 151<br>(177 / 183) | 148 / 150<br>(174 / 183) |
| | All (log-uniform) | 43.6 / 24.0<br>(54.5 / 31.4) | 135 / 134<br>(148 / 150) | 135 / 134<br>(148 / 150) | 135 / 134<br>(148 / 150) |
| `mathri_i2_p0_x2` | [-π/2, π/2] | 91.8 / 19.9<br>(104 / 30.0) | 173 / 88.3<br>(189 / 101) | 173 / 87.7<br>(200 / 103) | 174 / 88.8<br>(191 / 99.6) |
| | All (log-uniform) | 89.1 / 27.7<br>(102 / 33.9) | 173 / 88.4<br>(186 / 95.9) | 173 / 88.4<br>(186 / 96.6) | 173 / 88.6<br>(186 / 96.6) |
| `mathri_i2_p0_x4` | [-π/2, π/2] | 139 / 20.5<br>(169 / 29.0) | 226 / 53.8<br>(267 / 65.6) | 225 / 53.9<br>(268 / 65.5) | 226 / 53.9<br>(267 / 65.7) |
| | All (log-uniform) | 160 / 32.7<br>(191 / 41.3) | 254 / 60.4<br>(288 / 69.2) | 254 / 60.3<br>(287 / 69.3) | 254 / 60.2<br>(288 / 69.4) |
| `mathri_i2_p0_x8` | [-π/2, π/2] | 195 / 19.2<br>(260 / 27.4) | 295 / 35.5<br>(363 / 44.0) | 295 / 35.5<br>(363 / 44.0) | 295 / 35.5<br>(363 / 44.0) |
| | All (log-uniform) | 312 / 37.4<br>(377 / 45.6) | 417 / 51.2<br>(486 / 59.8) | 415 / 51.1<br>(486 / 59.6) | 419 / 51.2<br>(486 / 59.6) |
| GSL `gsl_sf_bessel_I0_scaled` | [-π/2, π/2] | 133 / 40.7 | 133 / 40.7 | 133 / 40.7 | 132 / 40.6 |
| | All (log-uniform) | 127 / 48.8 | 127 / 48.8 | 127 / 48.9 | 127 / 48.8 |
| Cephes `i0e` | [-π/2, π/2] | 176 / 47.9 | 176 / 47.9 | 175 / 47.8 | 176 / 47.6 |
| | All (log-uniform) | 206 / 52.8 | 206 / 53.4 | 206 / 53.4 | 206 / 53.3 |
| pxfm `f_i0e` | [-π/2, π/2] | 121 / 46.1 | 121 / 46.3 | 121 / 46.2 | 121 / 46.3 |
| | All (log-uniform) | 71.1 / 25.3 | 71.3 / 25.2 | 71.6 / 25.1 | 70.8 / 25.1 |
| `mathri_i0e_p0` | [-π/2, π/2] | 48.2 / 9.1<br>(62.3 / 12.6) | 126 / 126<br>(141 / 143) | 126 / 126<br>(141 / 143) | 126 / 126<br>(141 / 143) |
| | All (log-uniform) | 74.7 / 24.0<br>(90.7 / 30.8) | 157 / 153<br>(175 / 174) | 157 / 153<br>(175 / 174) | 156 / 153<br>(170 / 171) |
| `mathri_i0e_p0_x2` | [-π/2, π/2] | 70.8 / 12.4<br>(78.1 / 15.3) | 150 / 76.9<br>(158 / 81.2) | 153 / 76.6<br>(156 / 80.0) | 149 / 77.0<br>(157 / 79.4) |
| | All (log-uniform) | 101 / 29.0<br>(116 / 35.1) | 189 / 97.0<br>(200 / 103) | 187 / 96.8<br>(200 / 103) | 189 / 97.3<br>(200 / 103) |
| `mathri_i0e_p0_x4` | [-π/2, π/2] | 111 / 13.7<br>(117 / 16.6) | 201 / 47.5<br>(203 / 48.0) | 201 / 47.4<br>(203 / 48.2) | 201 / 47.4<br>(203 / 48.2) |
| | All (log-uniform) | 163 / 27.8<br>(200 / 36.3) | 258 / 61.4<br>(292 / 71.0) | 258 / 61.5<br>(293 / 70.9) | 258 / 61.5<br>(292 / 70.9) |
| `mathri_i0e_p0_x8` | [-π/2, π/2] | 139 / 13.2<br>(154 / 14.4) | 237 / 28.3<br>(259 / 31.2) | 238 / 28.3<br>(259 / 31.3) | 237 / 28.3<br>(260 / 31.2) |
| | All (log-uniform) | 257 / 26.5<br>(312 / 34.3) | 356 / 43.1<br>(423 / 51.6) | 355 / 43.2<br>(422 / 51.9) | 355 / 43.1<br>(422 / 51.7) |
| GSL `gsl_sf_bessel_I1_scaled` | [-π/2, π/2] | 128 / 39.3 | 128 / 39.3 | 128 / 39.4 | 128 / 39.4 |
| | All (log-uniform) | 113 / 50.8 | 113 / 50.4 | 113 / 50.6 | 113 / 50.6 |
| Cephes `i1e` | [-π/2, π/2] | 177 / 52.6 | 177 / 52.7 | 177 / 52.7 | 177 / 52.7 |
| | All (log-uniform) | 205 / 53.7 | 205 / 53.9 | 205 / 53.7 | 205 / 53.8 |
| pxfm `f_i1e` | [-π/2, π/2] | 156 / 75.1 | 156 / 75.0 | 156 / 75.1 | 156 / 75.0 |
| | All (log-uniform) | 88.3 / 27.8 | 88.9 / 27.2 | 88.1 / 27.3 | 88.2 / 27.3 |
| `mathri_i1e_p0` | [-π/2, π/2] | 52.7 / 10.1<br>(69.5 / 17.8) | 133 / 134<br>(149 / 152) | 134 / 135<br>(149 / 151) | 133 / 134<br>(149 / 150) |
| | All (log-uniform) | 78.5 / 24.6<br>(95.0 / 33.5) | 164 / 162<br>(181 / 180) | 164 / 162<br>(181 / 180) | 164 / 162<br>(181 / 180) |
| `mathri_i1e_p0_x2` | [-π/2, π/2] | 75.8 / 13.4<br>(86.2 / 18.3) | 160 / 81.6<br>(165 / 86.1) | 160 / 81.6<br>(164 / 86.6) | 160 / 81.5<br>(165 / 85.1) |
| | All (log-uniform) | 106 / 29.6<br>(122 / 37.5) | 194 / 98.2<br>(206 / 107) | 194 / 98.1<br>(206 / 107) | 193 / 98.1<br>(205 / 107) |
| `mathri_i1e_p0_x4` | [-π/2, π/2] | 116 / 15.0<br>(130 / 18.3) | 204 / 48.1<br>(216 / 51.6) | 203 / 48.1<br>(217 / 51.3) | 203 / 48.0<br>(216 / 51.4) |
| | All (log-uniform) | 172 / 28.8<br>(212 / 38.9) | 263 / 62.9<br>(305 / 73.9) | 263 / 62.7<br>(305 / 73.8) | 263 / 62.7<br>(304 / 73.7) |
| `mathri_i1e_p0_x8` | [-π/2, π/2] | 149 / 14.2<br>(171 / 16.9) | 249 / 29.8<br>(272 / 32.8) | 249 / 29.8<br>(272 / 32.8) | 249 / 29.8<br>(272 / 32.9) |
| | All (log-uniform) | 268 / 28.0<br>(332 / 36.2) | 370 / 45.0<br>(438 / 53.5) | 370 / 45.0<br>(438 / 53.4) | 370 / 45.0<br>(438 / 53.4) |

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
