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
| `mathri_i0ef_p0` | [-π/2, π/2] | 46.4 / 5.6<br>(48.5 / 5.7) | 127 / 126<br>(128 / 132) | 127 / 127<br>(128 / 132) | 127 / 127<br>(128 / 132) |
| | All (log-uniform) | 59.0 / 17.5<br>(62.0 / 18.1) | 137 / 136<br>(140 / 140) | 137 / 136<br>(140 / 140) | 136 / 137<br>(139 / 140) |
| `mathri_i0ef_p0_x4` | [-π/2, π/2] | 63.5 / 5.1<br>(66.2 / 5.8) | 145 / 36.5<br>(145 / 36.4) | 145 / 36.5<br>(145 / 36.4) | 145 / 36.4<br>(145 / 36.5) |
| | All (log-uniform) | 66.8 / 6.9<br>(71.3 / 8.2) | 147 / 37.6<br>(152 / 39.0) | 147 / 37.5<br>(152 / 38.6) | 147 / 37.6<br>(152 / 38.9) |
| `mathri_i0ef_p0_x8` | [-π/2, π/2] | 93.3 / 7.8<br>(91.7 / 7.5) | 185 / 21.4<br>(189 / 22.0) | 185 / 21.4<br>(189 / 22.0) | 185 / 21.4<br>(189 / 21.9) |
| | All (log-uniform) | 120 / 8.5<br>(128 / 8.6) | 213 / 25.1<br>(222 / 26.6) | 214 / 25.0<br>(221 / 26.6) | 213 / 25.1<br>(221 / 26.8) |
| `mathri_i0ef_p0_x16` | [-π/2, π/2] | 101 / 5.7<br>(122 / 6.0) | 216 / 13.0<br>(221 / 13.3) | 217 / 13.0<br>(221 / 13.3) | 217 / 13.1<br>(222 / 13.3) |
| | All (log-uniform) | 147 / 6.4<br>(168 / 8.1) | 256 / 15.6<br>(288 / 17.4) | 257 / 15.5<br>(288 / 17.4) | 257 / 15.5<br>(288 / 17.4) |
| GSL `gsl_sf_bessel_I1_scaled` | [-π/2, π/2] | 135 / 41.2 | 135 / 41.0 | 135 / 41.0 | 135 / 40.9 |
| | All (log-uniform) | 128 / 57.2 | 132 / 56.9 | 131 / 56.8 | 132 / 56.9 |
| Cephes `i1ef` | [-π/2, π/2] | 112 / 24.4 | 112 / 23.9 | 112 / 24.0 | 112 / 24.4 |
| | All (log-uniform) | 117 / 32.1 | 117 / 32.4 | 117 / 32.4 | 117 / 32.4 |
| pxfm `f_i1ef` | [-π/2, π/2] | 55.7 / 11.8 | 55.7 / 12.0 | 55.7 / 12.0 | 55.7 / 12.0 |
| | All (log-uniform) | 59.9 / 23.5 | 59.2 / 23.6 | 59.3 / 23.6 | 59.2 / 23.6 |
| `mathri_i1ef_p0` | [-π/2, π/2] | 47.8 / 5.0<br>(52.5 / 7.2) | 130 / 130<br>(135 / 136) | 130 / 130<br>(135 / 136) | 130 / 130<br>(135 / 136) |
| | All (log-uniform) | 64.1 / 17.9<br>(67.1 / 18.3) | 141 / 142<br>(144 / 145) | 142 / 142<br>(145 / 145) | 141 / 142<br>(145 / 145) |
| `mathri_i1ef_p0_x4` | [-π/2, π/2] | 67.1 / 5.1<br>(69.6 / 5.7) | 146 / 37.6<br>(149 / 38.1) | 146 / 37.7<br>(149 / 38.4) | 146 / 37.6<br>(149 / 38.1) |
| | All (log-uniform) | 71.1 / 7.3<br>(74.8 / 8.6) | 154 / 38.8<br>(160 / 41.8) | 154 / 38.7<br>(161 / 41.5) | 154 / 38.8<br>(161 / 41.5) |
| `mathri_i1ef_p0_x8` | [-π/2, π/2] | 98.7 / 8.0<br>(95.8 / 7.8) | 188 / 21.9<br>(191 / 22.2) | 188 / 21.9<br>(191 / 22.2) | 188 / 21.9<br>(191 / 22.2) |
| | All (log-uniform) | 129 / 8.6<br>(134 / 8.8) | 220 / 26.1<br>(227 / 26.9) | 220 / 25.9<br>(227 / 27.0) | 219 / 26.0<br>(228 / 27.0) |
| `mathri_i1ef_p0_x16` | [-π/2, π/2] | 112 / 5.8<br>(132 / 6.4) | 220 / 13.2<br>(235 / 13.9) | 221 / 13.3<br>(234 / 13.9) | 220 / 13.3<br>(234 / 14.0) |
| | All (log-uniform) | 153 / 7.2<br>(180 / 8.7) | 261 / 15.9<br>(299 / 18.2) | 262 / 16.0<br>(299 / 18.2) | 261 / 15.9<br>(299 / 18.2) |
| GSL `gsl_sf_bessel_In` | [-π/2, π/2] | 247 / 171 | 246 / 171 | 246 / 171 | 247 / 171 |
| | All (log-uniform) | 4057 / 3996 | 4057 / 3995 | 4057 / 3995 | 4056 / 3994 |
| Cephes `ivf` | [-π/2, π/2] | 397 / 385 | 395 / 384 | 395 / 384 | 395 / 384 |
| | All (log-uniform) | 355 / 302 | 355 / 303 | 356 / 303 | 355 / 302 |
| pxfm `f_i2f` | [-π/2, π/2] | 46.5 / 8.0 | 46.5 / 8.0 | 46.5 / 8.0 | 46.5 / 8.0 |
| | All (log-uniform) | 28.9 / 19.4 | 29.0 / 19.4 | 28.9 / 19.4 | 29.0 / 19.4 |
| `mathri_i2f_p0` | [-π/2, π/2] | 53.9 / 10.6<br>(55.8 / 12.2) | 133 / 136<br>(135 / 137) | 133 / 136<br>(135 / 137) | 133 / 136<br>(135 / 137) |
| | All (log-uniform) | 49.7 / 19.7<br>(49.7 / 20.2) | 128 / 129<br>(129 / 129) | 129 / 129<br>(129 / 129) | 128 / 129<br>(129 / 129) |
| `mathri_i2f_p0_x4` | [-π/2, π/2] | 73.2 / 8.8<br>(74.9 / 9.7) | 153 / 41.2<br>(158 / 40.1) | 153 / 39.7<br>(158 / 40.1) | 153 / 39.3<br>(158 / 40.1) |
| | All (log-uniform) | 73.7 / 9.6<br>(76.1 / 10.2) | 155 / 39.5<br>(159 / 41.0) | 156 / 39.4<br>(159 / 41.1) | 155 / 39.5<br>(159 / 41.2) |
| `mathri_i2f_p0_x8` | [-π/2, π/2] | 129 / 9.5<br>(135 / 9.9) | 222 / 26.5<br>(229 / 27.5) | 223 / 26.5<br>(229 / 27.5) | 222 / 26.5<br>(229 / 27.5) |
| | All (log-uniform) | 136 / 10.0<br>(142 / 10.6) | 230 / 27.5<br>(237 / 28.4) | 230 / 27.6<br>(237 / 28.4) | 230 / 27.5<br>(237 / 28.4) |
| `mathri_i2f_p0_x16` | [-π/2, π/2] | 174 / 8.6<br>(191 / 9.4) | 282 / 17.3<br>(292 / 17.9) | 282 / 17.3<br>(292 / 17.9) | 282 / 17.3<br>(292 / 17.9) |
| | All (log-uniform) | 187 / 9.4<br>(206 / 10.3) | 297 / 18.3<br>(307 / 18.8) | 297 / 18.3<br>(307 / 18.7) | 297 / 18.3<br>(307 / 18.8) |
| GSL `gsl_sf_bessel_I0` | [-π/2, π/2] | 130 / 38.1 | 130 / 38.1 | 130 / 38.1 | 130 / 38.0 |
| | All (log-uniform) | 28.6 / 24.4 | 28.2 / 23.8 | 28.2 / 23.8 | 28.3 / 23.9 |
| Cephes `i0` | [-π/2, π/2] | 208 / 87.5 | 207 / 87.1 | 208 / 86.8 | 207 / 87.3 |
| | All (log-uniform) | 220 / 71.4 | 219 / 71.1 | 220 / 71.3 | 219 / 72.0 |
| pxfm `f_i0` | [-π/2, π/2] | 111 / 36.8 | 111 / 36.7 | 113 / 37.0 | 113 / 37.0 |
| | All (log-uniform) | 22.8 / 19.6 | 26.2 / 21.3 | 25.9 / 21.4 | 26.1 / 21.4 |
| `mathri_i0_p0` | [-π/2, π/2] | 58.4 / 14.8<br>(79.4 / 27.1) | 139 / 144<br>(166 / 173) | 139 / 144<br>(166 / 173) | 140 / 144<br>(166 / 173) |
| | All (log-uniform) | 41.5 / 22.8<br>(51.0 / 27.7) | 132 / 130<br>(143 / 143) | 132 / 130<br>(143 / 143) | 132 / 130<br>(143 / 143) |
| `mathri_i0_p0_x2` | [-π/2, π/2] | 85.2 / 18.3<br>(95.4 / 25.5) | 166 / 87.4<br>(181 / 94.5) | 166 / 87.2<br>(181 / 94.7) | 166 / 87.1<br>(181 / 94.5) |
| | All (log-uniform) | 84.1 / 26.9<br>(96.1 / 30.4) | 169 / 86.2<br>(179 / 91.9) | 169 / 86.2<br>(179 / 92.0) | 169 / 86.2<br>(179 / 91.8) |
| `mathri_i0_p0_x4` | [-π/2, π/2] | 129 / 18.5<br>(154 / 24.8) | 219 / 52.0<br>(243 / 60.0) | 219 / 52.1<br>(244 / 59.7) | 219 / 52.0<br>(244 / 59.9) |
| | All (log-uniform) | 145 / 30.8<br>(170 / 36.5) | 238 / 56.4<br>(263 / 63.1) | 237 / 56.5<br>(263 / 63.2) | 238 / 56.3<br>(263 / 63.2) |
| `mathri_i0_p0_x8` | [-π/2, π/2] | 179 / 17.0<br>(217 / 22.4) | 279 / 33.6<br>(325 / 38.8) | 279 / 33.7<br>(319 / 38.7) | 278 / 33.6<br>(319 / 38.7) |
| | All (log-uniform) | 292 / 35.3<br>(337 / 40.6) | 406 / 49.6<br>(455 / 55.4) | 407 / 49.7<br>(453 / 55.4) | 407 / 49.7<br>(453 / 55.4) |
| GSL `gsl_sf_bessel_I1` | [-π/2, π/2] | 103 / 34.1 | 103 / 34.1 | 103 / 34.3 | 103 / 34.3 |
| | All (log-uniform) | 29.6 / 27.0 | 29.1 / 26.3 | 29.1 / 26.3 | 29.1 / 26.3 |
| Cephes `i1` | [-π/2, π/2] | 187 / 89.6 | 187 / 87.8 | 187 / 87.8 | 188 / 92.0 |
| | All (log-uniform) | 211 / 72.5 | 211 / 73.0 | 211 / 72.0 | 211 / 72.4 |
| pxfm `f_i1` | [-π/2, π/2] | 144 / 59.9 | 144 / 59.6 | 144 / 59.5 | 144 / 59.6 |
| | All (log-uniform) | 28.5 / 21.8 | 30.6 / 24.1 | 30.6 / 24.0 | 30.6 / 24.1 |
| `mathri_i1_p0` | [-π/2, π/2] | 65.3 / 16.6<br>(84.0 / 31.8) | 144 / 152<br>(175 / 178) | 145 / 150<br>(175 / 178) | 145 / 151<br>(175 / 178) |
| | All (log-uniform) | 51.2 / 23.8<br>(63.5 / 30.0) | 137 / 137<br>(150 / 152) | 137 / 138<br>(150 / 152) | 137 / 137<br>(150 / 152) |
| `mathri_i1_p0_x2` | [-π/2, π/2] | 91.2 / 19.6<br>(105 / 29.0) | 173 / 90.2<br>(193 / 100) | 173 / 89.9<br>(193 / 100) | 172 / 89.8<br>(192 / 100) |
| | All (log-uniform) | 88.0 / 26.8<br>(103 / 32.9) | 175 / 88.8<br>(192 / 98.1) | 175 / 88.9<br>(192 / 98.4) | 174 / 88.7<br>(192 / 98.3) |
| `mathri_i1_p0_x4` | [-π/2, π/2] | 136 / 19.3<br>(169 / 27.5) | 228 / 54.3<br>(268 / 65.4) | 228 / 54.3<br>(268 / 65.3) | 228 / 54.3<br>(268 / 65.4) |
| | All (log-uniform) | 152 / 31.3<br>(183 / 39.2) | 247 / 58.8<br>(284 / 68.2) | 247 / 58.8<br>(285 / 68.3) | 246 / 58.7<br>(285 / 68.5) |
| `mathri_i1_p0_x8` | [-π/2, π/2] | 189 / 18.1<br>(240 / 25.1) | 289 / 34.8<br>(342 / 41.7) | 289 / 34.9<br>(342 / 41.6) | 289 / 34.8<br>(342 / 41.6) |
| | All (log-uniform) | 302 / 36.2<br>(357 / 42.9) | 404 / 49.3<br>(459 / 56.1) | 404 / 49.3<br>(460 / 56.2) | 403 / 49.3<br>(459 / 56.1) |
| GSL `gsl_sf_bessel_In` | [-π/2, π/2] | 242 / 172 | 240 / 172 | 241 / 171 | 240 / 171 |
| | All (log-uniform) | 631 / 584 | 631 / 584 | 649 / 583 | 631 / 584 |
| Cephes `iv` | [-π/2, π/2] | 866 / 755 | 860 / 746 | 868 / 757 | 865 / 756 |
| | All (log-uniform) | 371 / 354 | 372 / 354 | 372 / 354 | 370 / 351 |
| pxfm `f_i2` | [-π/2, π/2] | 132 / 76.1 | 132 / 76.1 | 131 / 76.1 | 131 / 76.1 |
| | All (log-uniform) | 38.9 / 31.2 | 38.7 / 30.8 | 38.8 / 30.8 | 38.5 / 30.8 |
| `mathri_i2_p0` | [-π/2, π/2] | 65.1 / 17.2<br>(84.5 / 34.8) | 147 / 150<br>(173 / 187) | 147 / 150<br>(173 / 187) | 147 / 150<br>(173 / 187) |
| | All (log-uniform) | 43.4 / 23.7<br>(54.8 / 31.3) | 134 / 132<br>(147 / 149) | 134 / 132<br>(147 / 149) | 134 / 132<br>(147 / 149) |
| `mathri_i2_p0_x2` | [-π/2, π/2] | 90.9 / 19.9<br>(104 / 30.1) | 173 / 88.0<br>(201 / 101) | 173 / 88.3<br>(201 / 103) | 173 / 87.7<br>(201 / 103) |
| | All (log-uniform) | 88.7 / 27.9<br>(102 / 34.0) | 173 / 88.5<br>(193 / 97.3) | 173 / 88.5<br>(193 / 97.4) | 173 / 88.4<br>(193 / 97.2) |
| `mathri_i2_p0_x4` | [-π/2, π/2] | 139 / 19.7<br>(169 / 29.5) | 228 / 54.5<br>(268 / 66.0) | 228 / 54.3<br>(267 / 66.0) | 227 / 54.1<br>(268 / 66.0) |
| | All (log-uniform) | 153 / 33.4<br>(185 / 40.8) | 245 / 58.3<br>(284 / 68.2) | 245 / 58.5<br>(284 / 68.3) | 245 / 58.4<br>(284 / 68.3) |
| `mathri_i2_p0_x8` | [-π/2, π/2] | 191 / 18.7<br>(251 / 26.4) | 295 / 35.8<br>(354 / 43.1) | 294 / 35.8<br>(354 / 43.1) | 294 / 35.7<br>(354 / 43.1) |
| | All (log-uniform) | 304 / 36.6<br>(368 / 44.4) | 412 / 50.3<br>(470 / 57.4) | 412 / 50.3<br>(470 / 57.5) | 412 / 50.1<br>(470 / 57.5) |
| GSL `gsl_sf_bessel_I0_scaled` | [-π/2, π/2] | 133 / 40.7 | 133 / 40.7 | 133 / 40.7 | 132 / 40.6 |
| | All (log-uniform) | 127 / 48.8 | 127 / 48.8 | 127 / 48.9 | 127 / 48.8 |
| Cephes `i0e` | [-π/2, π/2] | 176 / 47.9 | 176 / 47.9 | 175 / 47.8 | 176 / 47.6 |
| | All (log-uniform) | 206 / 52.8 | 206 / 53.4 | 206 / 53.4 | 206 / 53.3 |
| pxfm `f_i0e` | [-π/2, π/2] | 121 / 46.1 | 121 / 46.3 | 121 / 46.2 | 121 / 46.3 |
| | All (log-uniform) | 71.1 / 25.3 | 71.3 / 25.2 | 71.6 / 25.1 | 70.8 / 25.1 |
| `mathri_i0e_p0` | [-π/2, π/2] | 48.2 / 9.1<br>(62.1 / 12.6) | 126 / 127<br>(141 / 144) | 126 / 127<br>(141 / 144) | 126 / 127<br>(141 / 144) |
| | All (log-uniform) | 74.6 / 22.9<br>(90.7 / 30.0) | 158 / 155<br>(173 / 171) | 157 / 155<br>(173 / 172) | 158 / 155<br>(173 / 171) |
| `mathri_i0e_p0_x2` | [-π/2, π/2] | 70.7 / 12.4<br>(78.0 / 15.4) | 148 / 76.8<br>(158 / 82.1) | 148 / 76.7<br>(158 / 82.1) | 149 / 76.9<br>(158 / 82.0) |
| | All (log-uniform) | 102 / 29.0<br>(115 / 35.3) | 187 / 95.7<br>(199 / 103) | 187 / 95.8<br>(199 / 103) | 188 / 96.4<br>(199 / 103) |
| `mathri_i0e_p0_x4` | [-π/2, π/2] | 108 / 13.7<br>(117 / 15.9) | 200 / 47.3<br>(203 / 48.3) | 200 / 47.4<br>(203 / 48.4) | 200 / 47.3<br>(204 / 48.2) |
| | All (log-uniform) | 164 / 27.7<br>(195 / 35.7) | 257 / 61.1<br>(290 / 70.3) | 257 / 61.0<br>(290 / 70.3) | 257 / 61.0<br>(290 / 70.3) |
| `mathri_i0e_p0_x8` | [-π/2, π/2] | 138 / 12.5<br>(150 / 14.1) | 239 / 28.6<br>(254 / 31.6) | 239 / 28.6<br>(253 / 31.5) | 239 / 28.5<br>(253 / 31.5) |
| | All (log-uniform) | 256 / 25.9<br>(308 / 33.6) | 358 / 44.1<br>(414 / 51.2) | 358 / 44.1<br>(414 / 51.1) | 358 / 44.2<br>(415 / 51.2) |
| GSL `gsl_sf_bessel_I1_scaled` | [-π/2, π/2] | 128 / 39.3 | 128 / 39.3 | 128 / 39.4 | 128 / 39.4 |
| | All (log-uniform) | 113 / 50.8 | 113 / 50.4 | 113 / 50.6 | 113 / 50.6 |
| Cephes `i1e` | [-π/2, π/2] | 177 / 52.6 | 177 / 52.7 | 177 / 52.7 | 177 / 52.7 |
| | All (log-uniform) | 205 / 53.7 | 205 / 53.9 | 205 / 53.7 | 205 / 53.8 |
| pxfm `f_i1e` | [-π/2, π/2] | 156 / 75.1 | 156 / 75.0 | 156 / 75.1 | 156 / 75.0 |
| | All (log-uniform) | 88.3 / 27.8 | 88.9 / 27.2 | 88.1 / 27.3 | 88.2 / 27.3 |
| `mathri_i1e_p0` | [-π/2, π/2] | 52.7 / 10.1<br>(70.1 / 17.9) | 133 / 134<br>(149 / 153) | 133 / 134<br>(149 / 153) | 133 / 134<br>(149 / 153) |
| | All (log-uniform) | 78.0 / 23.8<br>(95.5 / 32.5) | 163 / 161<br>(182 / 183) | 162 / 161<br>(181 / 183) | 163 / 161<br>(182 / 183) |
| `mathri_i1e_p0_x2` | [-π/2, π/2] | 75.7 / 13.4<br>(86.7 / 18.3) | 160 / 81.6<br>(164 / 86.2) | 160 / 81.6<br>(164 / 86.2) | 160 / 81.5<br>(164 / 86.3) |
| | All (log-uniform) | 105 / 29.5<br>(122 / 37.6) | 194 / 98.2<br>(206 / 107) | 194 / 98.1<br>(206 / 107) | 194 / 98.1<br>(206 / 106) |
| `mathri_i1e_p0_x4` | [-π/2, π/2] | 116 / 14.4<br>(127 / 18.0) | 201 / 47.4<br>(217 / 52.0) | 201 / 47.3<br>(216 / 51.9) | 202 / 47.4<br>(216 / 51.9) |
| | All (log-uniform) | 168 / 28.5<br>(210 / 39.1) | 261 / 62.3<br>(301 / 73.6) | 262 / 62.2<br>(300 / 73.8) | 261 / 62.4<br>(301 / 73.8) |
| `mathri_i1e_p0_x8` | [-π/2, π/2] | 147 / 13.6<br>(168 / 16.4) | 245 / 29.4<br>(271 / 32.8) | 245 / 29.4<br>(271 / 32.8) | 245 / 29.4<br>(271 / 32.7) |
| | All (log-uniform) | 264 / 27.1<br>(326 / 35.7) | 361 / 43.9<br>(430 / 52.7) | 361 / 44.0<br>(430 / 52.6) | 360 / 43.9<br>(430 / 52.6) |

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

#### Outside round-to-nearest

`mathri_i0ef_p0`, `mathri_i1ef_p0` and `mathri_i2f_p0` run `mathri_i0ef_p0_any`, `mathri_i1ef_p0_any` and
`mathri_i2f_p0_any` there, without a change of the rounding mode (`Mathri/Special/BesselIn/F32/P0/Any.lean`): the same
kernel in binary64 in the caller's mode, and the rounding to binary32 on the words of the binary64, to nearest in every
mode. `i2f` gives `+∞` where the binary64 reaches the largest finite binary32, and `i1ef` and `i2f` return at once at
`±0`, so that no underflow is raised there. They are within an ulp in all modes, with no axiom (`i0_specM`,
`i1_specM`, `i2_specM`).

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
