# `mathri_compoundnf_*`, `mathri_compoundn_*`: the compound interest

`compoundn(x, n)` of C23 (7.12.7.2, F.10.4.2) computes `(1 + x)^n` for an `int64_t n`. mathri has
it in binary32 (`compoundnf`) and in binary64 (`compoundn`), within an ulp (`_p0`, and so every
`_pN`), correctly rounded (`_cr`) and as a strict enclosure (`_in`). The binary64 `_cr` and `_in`
may fail on some inputs ([binary64 `_cr` and `_in`](#binary64-_cr-and-_in)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `x`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_compoundn_cr` | (0, π/2] × {-4, …, 4} | 62.6 / 21.6<br>(91.5 / 33.5) | 86.0 / 31.8<br>(103 / 47.2) | 86.0 / 31.6<br>(103 / 47.2) | 86.0 / 31.7<br>(103 / 47.1) |
| | All (log-uniform) | 35.8 / 32.2<br>(40.6 / 36.0) | 186 / 183<br>(53.7 / 35.5) | 187 / 183<br>(53.7 / 35.5) | 187 / 183<br>(53.7 / 35.6) |
| `mathri_compoundn_cr_x2` | (0, π/2] × {-4, …, 4} | 112 / 31.4<br>(132 / 41.1) | 127 / 30.9<br>(144 / 45.1) | 127 / 30.8<br>(144 / 45.3) | 127 / 30.9<br>(144 / 45.1) |
| | All (log-uniform) | 108 / 45.8<br>(116 / 49.7) | 267 / 131<br>(125 / 44.8) | 268 / 131<br>(125 / 44.7) | 265 / 130<br>(125 / 44.7) |
| `mathri_compoundn_cr_x4` | (0, π/2] × {-4, …, 4} | 152 / 28.8<br>(184 / 36.3) | 169 / 30.0<br>(209 / 43.8) | 169 / 30.0<br>(209 / 43.8) | 169 / 29.9<br>(209 / 43.7) |
| | All (log-uniform) | 193 / 42.4<br>(208 / 46.0) | 408 / 95.5<br>(211 / 44.4) | 409 / 95.9<br>(212 / 44.5) | 413 / 96.6<br>(212 / 44.3) |
| `mathri_compoundn_cr_x8` | (0, π/2] × {-4, …, 4} | 209 / 25.6<br>(276 / 33.0) | 232 / 27.8<br>(352 / 42.7) | 233 / 27.6<br>(353 / 42.6) | 232 / 27.8<br>(352 / 42.6) |
| | All (log-uniform) | 328 / 40.2<br>(381 / 46.4) | 638 / 79.0<br>(377 / 45.6) | 642 / 79.0<br>(377 / 45.6) | 647 / 79.3<br>(377 / 45.6) |
| `mathri_compoundn_p0` | (0, π/2] × {-4, …, 4} | 49.8 / 17.0<br>(80.3 / 28.3) | 88.2 / 19.4<br>(102 / 29.9) | 88.2 / 19.3<br>(102 / 29.9) | 88.2 / 19.3<br>(102 / 29.9) |
| | All (log-uniform) | 32.4 / 28.6<br>(36.6 / 32.0) | 143 / 142<br>(32.2 / 28.0) | 143 / 143<br>(32.2 / 28.0) | 143 / 142<br>(32.2 / 28.0) |
| `mathri_compoundn_p0_x2` | (0, π/2] × {-4, …, 4} | 88.7 / 20.1<br>(105 / 27.2) | 119 / 24.6<br>(128 / 33.8) | 119 / 24.6<br>(128 / 33.7) | 119 / 24.6<br>(128 / 33.8) |
| | All (log-uniform) | 100 / 40.2<br>(107 / 43.6) | 245 / 121<br>(109 / 37.8) | 245 / 121<br>(109 / 38.0) | 245 / 120<br>(109 / 37.9) |
| `mathri_compoundn_p0_x4` | (0, π/2] × {-4, …, 4} | 121 / 20.1<br>(142 / 25.2) | 153 / 23.9<br>(176 / 32.9) | 153 / 24.0<br>(176 / 32.9) | 153 / 24.0<br>(176 / 32.9) |
| | All (log-uniform) | 180 / 37.8<br>(187 / 40.6) | 372 / 87.4<br>(180 / 37.5) | 373 / 87.2<br>(180 / 37.5) | 372 / 87.4<br>(180 / 37.6) |
| `mathri_compoundn_p0_x8` | (0, π/2] × {-4, …, 4} | 174 / 20.4<br>(220 / 25.0) | 198 / 22.0<br>(267 / 31.2) | 198 / 21.9<br>(267 / 31.2) | 197 / 21.9<br>(266 / 31.2) |
| | All (log-uniform) | 300 / 36.8<br>(343 / 41.6) | 566 / 69.1<br>(313 / 37.6) | 566 / 69.2<br>(313 / 37.5) | 564 / 69.0<br>(313 / 37.6) |
| `mathri_compoundn_p12` | (0, π/2] × {-4, …, 4} | 44.6 / 13.7<br>(59.6 / 16.2) | 88.2 / 19.3<br>(102 / 30.1) | 88.2 / 19.3<br>(102 / 30.1) | 88.2 / 19.3<br>(102 / 30.0) |
| | All (log-uniform) | 30.4 / 25.1<br>(34.0 / 28.2) | 141 / 141<br>(31.9 / 27.8) | 141 / 141<br>(31.9 / 27.8) | 142 / 140<br>(31.9 / 27.8) |
| `mathri_compoundn_p12_x2` | (0, π/2] × {-4, …, 4} | 88.5 / 14.7<br>(98.4 / 17.3) | 118 / 24.2<br>(128 / 33.6) | 118 / 24.2<br>(128 / 33.6) | 118 / 24.2<br>(128 / 33.7) |
| | All (log-uniform) | 88.5 / 33.0<br>(93.7 / 34.9) | 234 / 117<br>(108 / 37.6) | 233 / 117<br>(108 / 37.6) | 233 / 117<br>(108 / 37.5) |
| `mathri_compoundn_p12_x4` | (0, π/2] × {-4, …, 4} | 114 / 15.4<br>(128 / 17.5) | 153 / 23.9<br>(176 / 33.1) | 153 / 23.9<br>(176 / 33.0) | 153 / 24.0<br>(176 / 33.0) |
| | All (log-uniform) | 141 / 27.6<br>(151 / 29.4) | 342 / 80.0<br>(180 / 37.4) | 342 / 79.6<br>(180 / 37.4) | 343 / 79.9<br>(180 / 37.4) |
| `mathri_compoundn_p12_x8` | (0, π/2] × {-4, …, 4} | 142 / 16.1<br>(172 / 18.9) | 197 / 21.9<br>(267 / 31.3) | 198 / 22.1<br>(268 / 31.2) | 198 / 21.9<br>(267 / 31.3) |
| | All (log-uniform) | 218 / 25.5<br>(238 / 27.9) | 494 / 59.9<br>(312 / 37.5) | 493 / 59.8<br>(312 / 37.5) | 493 / 59.8<br>(313 / 37.5) |
| `mathri_compoundn_p25` | (0, π/2] × {-4, …, 4} | 36.7 / 11.8<br>(49.6 / 12.9) | 88.2 / 19.3<br>(102 / 29.9) | 88.2 / 19.4<br>(102 / 29.9) | 88.2 / 19.3<br>(102 / 29.9) |
| | All (log-uniform) | 28.8 / 23.6<br>(32.3 / 26.5) | 139 / 139<br>(31.8 / 27.7) | 140 / 139<br>(31.8 / 27.7) | 140 / 139<br>(31.8 / 27.6) |
| `mathri_compoundn_p25_x2` | (0, π/2] × {-4, …, 4} | 81.5 / 12.4<br>(91.4 / 14.4) | 118 / 24.3<br>(127 / 33.4) | 118 / 24.3<br>(128 / 33.4) | 118 / 24.2<br>(127 / 33.2) |
| | All (log-uniform) | 85.0 / 31.4<br>(89.6 / 32.9) | 228 / 113<br>(107 / 37.1) | 228 / 113<br>(107 / 37.0) | 228 / 113<br>(107 / 37.0) |
| `mathri_compoundn_p25_x4` | (0, π/2] × {-4, …, 4} | 107 / 13.0<br>(117 / 14.9) | 153 / 24.0<br>(176 / 33.0) | 153 / 24.0<br>(176 / 33.1) | 153 / 24.0<br>(176 / 33.0) |
| | All (log-uniform) | 136 / 26.0<br>(143 / 27.3) | 331 / 77.5<br>(179 / 37.4) | 331 / 77.4<br>(179 / 37.3) | 331 / 77.6<br>(179 / 37.3) |
| `mathri_compoundn_p25_x8` | (0, π/2] × {-4, …, 4} | 125 / 12.3<br>(136 / 13.5) | 199 / 21.9<br>(267 / 31.2) | 198 / 21.9<br>(267 / 31.2) | 199 / 21.9<br>(267 / 31.2) |
| | All (log-uniform) | 198 / 22.8<br>(212 / 24.4) | 472 / 57.6<br>(311 / 37.2) | 472 / 57.4<br>(311 / 37.3) | 472 / 57.5<br>(311 / 37.4) |
| `mathri_compoundn_in` | (0, π/2] × {-4, …, 4} | 71.6 / 23.8<br>(97.2 / 36.1) | 166 / 169<br>(118 / 48.6) | 166 / 169<br>(118 / 48.5) | 166 / 169<br>(118 / 48.6) |
| | All (log-uniform) | 40.1 / 33.7<br>(44.8 / 38.3) | 138 / 140<br>(49.4 / 34.1) | 138 / 140<br>(49.4 / 34.1) | 138 / 140<br>(49.5 / 34.1) |
| `mathri_compoundn_in_x2` | (0, π/2] × {-4, …, 4} | 114 / 33.7<br>(133 / 43.2) | 218 / 110<br>(155 / 49.6) | 218 / 110<br>(155 / 49.6) | 218 / 111<br>(155 / 49.5) |
| | All (log-uniform) | 109 / 47.0<br>(117 / 50.2) | 200 / 101<br>(111 / 43.9) | 200 / 101<br>(111 / 43.9) | 200 / 101<br>(111 / 43.8) |
| `mathri_compoundn_in_x4` | (0, π/2] × {-4, …, 4} | 171 / 31.5<br>(193 / 39.2) | 259 / 64.9<br>(223 / 48.4) | 259 / 64.9<br>(223 / 48.3) | 259 / 64.8<br>(223 / 48.2) |
| | All (log-uniform) | 200 / 43.9<br>(213 / 47.3) | 294 / 73.6<br>(191 / 44.1) | 293 / 73.3<br>(191 / 44.2) | 293 / 73.6<br>(191 / 44.1) |
| `mathri_compoundn_in_x8` | (0, π/2] × {-4, …, 4} | 231 / 27.4<br>(293 / 35.3) | 340 / 43.1<br>(392 / 48.6) | 340 / 43.1<br>(393 / 48.5) | 339 / 43.1<br>(394 / 48.5) |
| | All (log-uniform) | 359 / 44.9<br>(406 / 50.7) | 474 / 59.4<br>(367 / 45.5) | 472 / 59.4<br>(368 / 45.6) | 472 / 59.3<br>(367 / 45.5) |
| `mathri_compoundnf_cr` | (0, π/2] × {-4, …, 4} | 37.7 / 16.2<br>(47.8 / 17.6) | 69.0 / 22.5<br>(197 / 198) | 69.0 / 22.6<br>(198 / 198) | 69.0 / 22.5<br>(198 / 199) |
| | All (log-uniform) | 76.0 / 50.2<br>(92.3 / 60.1) | 73.7 / 58.5<br>(214 / 216) | 73.7 / 58.6<br>(215 / 216) | 73.8 / 58.6<br>(215 / 217) |
| `mathri_compoundnf_cr_x4` | (0, π/2] × {-4, …, 4} | 113 / 17.1<br>(130 / 19.4) | 148 / 27.1<br>(244 / 61.6) | 148 / 27.0<br>(243 / 61.8) | 148 / 27.0<br>(242 / 61.5) |
| | All (log-uniform) | 108 / 21.6<br>(123 / 24.8) | 146 / 27.8<br>(228 / 57.7) | 147 / 27.8<br>(228 / 57.7) | 146 / 27.7<br>(227 / 57.5) |
| `mathri_compoundnf_cr_x8` | (0, π/2] × {-4, …, 4} | 140 / 13.8<br>(157 / 15.7) | 217 / 24.6<br>(288 / 35.4) | 216 / 24.5<br>(288 / 35.6) | 217 / 24.5<br>(298 / 35.5) |
| | All (log-uniform) | 152 / 15.7<br>(170 / 17.6) | 193 / 20.5<br>(288 / 35.5) | 193 / 20.5<br>(288 / 35.7) | 193 / 20.5<br>(297 / 35.5) |
| `mathri_compoundnf_cr_x16` | (0, π/2] × {-4, …, 4} | 209 / 12.1<br>(236 / 13.9) | 357 / 21.9<br>(426 / 26.6) | 358 / 22.0<br>(429 / 26.6) | 358 / 22.0<br>(438 / 27.2) |
| | All (log-uniform) | 253 / 14.9<br>(276 / 16.4) | 317 / 19.4<br>(460 / 28.8) | 317 / 19.5<br>(461 / 28.8) | 317 / 19.4<br>(467 / 29.1) |
| `mathri_compoundnf_p0` | (0, π/2] × {-4, …, 4} | 38.2 / 11.4<br>(47.6 / 12.2) | 60.6 / 15.7<br>(70.7 / 18.4) | 60.6 / 15.7<br>(70.6 / 18.4) | 60.7 / 15.7<br>(70.6 / 18.4) |
| | All (log-uniform) | 79.5 / 42.5<br>(91.6 / 50.5) | 79.8 / 38.3<br>(83.2 / 42.0) | 79.3 / 38.3<br>(82.7 / 42.1) | 79.4 / 38.4<br>(82.8 / 42.0) |
| `mathri_compoundnf_p0_x4` | (0, π/2] × {-4, …, 4} | 94.5 / 9.9<br>(109 / 12.6) | 131 / 20.7<br>(148 / 23.9) | 131 / 20.8<br>(148 / 24.0) | 131 / 20.8<br>(148 / 23.9) |
| | All (log-uniform) | 98.2 / 12.8<br>(112 / 15.6) | 129 / 19.4<br>(148 / 22.7) | 129 / 19.3<br>(148 / 22.7) | 130 / 19.3<br>(148 / 22.7) |
| `mathri_compoundnf_p0_x8` | (0, π/2] × {-4, …, 4} | 131 / 10.2<br>(147 / 12.3) | 179 / 18.4<br>(195 / 21.2) | 179 / 18.4<br>(196 / 21.2) | 179 / 18.4<br>(195 / 21.3) |
| | All (log-uniform) | 132 / 10.6<br>(149 / 12.4) | 180 / 16.5<br>(196 / 19.0) | 180 / 16.5<br>(196 / 19.0) | 180 / 16.5<br>(196 / 19.0) |
| `mathri_compoundnf_p0_x16` | (0, π/2] × {-4, …, 4} | 173 / 9.3<br>(196 / 10.7) | 264 / 15.5<br>(304 / 18.4) | 263 / 15.7<br>(306 / 18.4) | 264 / 15.5<br>(304 / 18.3) |
| | All (log-uniform) | 189 / 10.0<br>(214 / 11.6) | 252 / 14.6<br>(288 / 17.6) | 253 / 14.7<br>(288 / 17.4) | 254 / 14.5<br>(289 / 17.5) |
| `mathri_compoundnf_p7` | (0, π/2] × {-4, …, 4} | 36.1 / 10.6<br>(44.5 / 11.6) | 60.7 / 15.7<br>(70.7 / 18.6) | 60.8 / 15.7<br>(70.7 / 18.7) | 60.8 / 15.7<br>(70.7 / 18.7) |
| | All (log-uniform) | 76.2 / 40.5<br>(88.2 / 48.5) | 79.9 / 38.2<br>(82.6 / 43.0) | 80.0 / 38.2<br>(82.9 / 42.8) | 80.0 / 38.2<br>(83.0 / 42.9) |
| `mathri_compoundnf_p7_x4` | (0, π/2] × {-4, …, 4} | 91.4 / 9.6<br>(105 / 11.5) | 131 / 20.8<br>(148 / 23.9) | 131 / 20.7<br>(148 / 24.0) | 131 / 20.7<br>(148 / 23.9) |
| | All (log-uniform) | 94.5 / 12.2<br>(108 / 14.7) | 130 / 19.3<br>(148 / 22.8) | 130 / 19.3<br>(148 / 22.7) | 130 / 19.3<br>(148 / 22.7) |
| `mathri_compoundnf_p7_x8` | (0, π/2] × {-4, …, 4} | 127 / 9.5<br>(141 / 11.0) | 179 / 18.4<br>(195 / 21.2) | 179 / 18.4<br>(196 / 21.2) | 179 / 18.4<br>(196 / 21.2) |
| | All (log-uniform) | 128 / 10.2<br>(144 / 11.7) | 180 / 16.6<br>(196 / 19.0) | 180 / 16.6<br>(196 / 19.0) | 180 / 16.6<br>(196 / 19.1) |
| `mathri_compoundnf_p7_x16` | (0, π/2] × {-4, …, 4} | 175 / 9.4<br>(183 / 10.2) | 263 / 15.4<br>(302 / 18.6) | 262 / 15.5<br>(303 / 18.5) | 262 / 15.4<br>(302 / 18.6) |
| | All (log-uniform) | 176 / 9.7<br>(192 / 10.8) | 254 / 14.5<br>(287 / 17.6) | 250 / 14.6<br>(287 / 17.6) | 252 / 14.7<br>(286 / 17.5) |
| `mathri_compoundnf_p14` | (0, π/2] × {-4, …, 4} | 45.3 / 11.2<br>(56.8 / 12.7) | 60.8 / 15.8<br>(70.7 / 18.4) | 60.8 / 15.8<br>(70.7 / 18.4) | 60.8 / 15.8<br>(70.7 / 18.4) |
| | All (log-uniform) | 87.4 / 51.5<br>(91.3 / 44.2) | 79.4 / 38.4<br>(82.8 / 42.0) | 79.8 / 38.3<br>(83.0 / 42.0) | 79.5 / 38.2<br>(82.8 / 42.1) |
| `mathri_compoundnf_p14_x4` | (0, π/2] × {-4, …, 4} | 76.2 / 7.4<br>(99.5 / 9.1) | 130 / 20.9<br>(149 / 24.1) | 130 / 20.9<br>(149 / 24.0) | 130 / 20.9<br>(148 / 24.0) |
| | All (log-uniform) | 298 / 63.3<br>(164 / 27.8) | 129 / 19.2<br>(148 / 22.9) | 129 / 19.2<br>(148 / 22.9) | 129 / 19.2<br>(148 / 22.8) |
| `mathri_compoundnf_p14_x8` | (0, π/2] × {-4, …, 4} | 104 / 7.1<br>(131 / 8.9) | 179 / 18.6<br>(196 / 21.3) | 179 / 18.6<br>(196 / 21.3) | 179 / 18.6<br>(196 / 21.4) |
| | All (log-uniform) | 545 / 64.5<br>(210 / 21.7) | 180 / 16.7<br>(196 / 19.1) | 180 / 16.7<br>(196 / 19.1) | 180 / 16.7<br>(196 / 19.1) |
| `mathri_compoundnf_p14_x16` | (0, π/2] × {-4, …, 4} | 133 / 6.6<br>(159 / 7.8) | 268 / 15.8<br>(308 / 18.6) | 265 / 15.7<br>(306 / 18.6) | 265 / 15.7<br>(307 / 18.8) |
| | All (log-uniform) | 974 / 60.6<br>(332 / 19.5) | 256 / 14.8<br>(291 / 17.7) | 254 / 14.9<br>(290 / 17.6) | 254 / 14.7<br>(291 / 17.7) |
| `mathri_compoundnf_p14_f64` | (0, π/2] × {-4, …, 4} | 36.0 / 10.5<br>(42.7 / 11.5) | 60.7 / 15.7<br>(70.5 / 18.3) | 60.6 / 15.7<br>(70.5 / 18.4) | 60.6 / 15.7<br>(70.6 / 18.3) |
| | All (log-uniform) | 75.8 / 40.4<br>(85.9 / 45.9) | 79.3 / 38.1<br>(82.6 / 42.0) | 79.6 / 38.3<br>(82.7 / 41.9) | 79.7 / 38.3<br>(82.8 / 42.1) |
| `mathri_compoundnf_in` | (0, π/2] × {-4, …, 4} | 46.2 / 17.8<br>(56.4 / 19.4) | 160 / 160<br>(173 / 173) | 161 / 160<br>(173 / 173) | 160 / 160<br>(173 / 174) |
| | All (log-uniform) | 84.3 / 56.1<br>(99.0 / 68.8) | 164 / 163<br>(177 / 179) | 163 / 163<br>(177 / 179) | 164 / 163<br>(177 / 179) |
| `mathri_compoundnf_in_x4` | (0, π/2] × {-4, …, 4} | 118 / 19.1<br>(134 / 21.4) | 226 / 56.7<br>(239 / 60.3) | 226 / 56.8<br>(238 / 60.2) | 230 / 57.6<br>(239 / 60.2) |
| | All (log-uniform) | 111 / 21.6<br>(126 / 24.9) | 211 / 53.2<br>(225 / 56.5) | 212 / 53.3<br>(224 / 56.5) | 211 / 53.4<br>(225 / 56.5) |
| `mathri_compoundnf_in_x8` | (0, π/2] × {-4, …, 4} | 153 / 15.5<br>(168 / 17.6) | 248 / 31.4<br>(263 / 33.1) | 248 / 31.4<br>(262 / 33.1) | 248 / 31.3<br>(263 / 33.2) |
| | All (log-uniform) | 157 / 16.3<br>(172 / 18.4) | 252 / 31.9<br>(269 / 34.0) | 252 / 31.8<br>(268 / 33.8) | 251 / 31.8<br>(269 / 33.9) |
| `mathri_compoundnf_in_x16` | (0, π/2] × {-4, …, 4} | 243 / 14.9<br>(260 / 16.2) | 376 / 23.6<br>(402 / 25.1) | 375 / 23.6<br>(401 / 25.2) | 376 / 23.6<br>(402 / 25.3) |
| | All (log-uniform) | 294 / 17.6<br>(303 / 18.8) | 421 / 26.5<br>(436 / 27.4) | 421 / 26.5<br>(435 / 27.4) | 422 / 26.5<br>(436 / 27.4) |

On a cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the table above**, what each public name ran before the programs of [Programs on the powers' kernels](#programs-on-the-powers-kernels) and what it runs now: the C of the emitter, clang 18 `-O3 -march=x86-64-v3`, the inputs and loops of `tests/bench_table.c`, round-to-nearest, latency / throughput in ns, both programs in one binary, the minimum of three runs. The clock drifted by up to 25% between runs, so compare within a row.

| Function | before | now | `_x4` before | `_x4` now |
|---|---|---|---|---|
| `mathri_compoundn_p25` | 21.9 / 8.81 | 13.4 / 5.14 | 43.9 / 7.25 | 29.5 / 4.36 |
| `mathri_compoundn_p12` | 21.9 / 8.81 | 16.4 / 6.56 | 43.9 / 7.25 | 32.7 / 5.26 |
| `mathri_compoundn_p0` | 30.6 / 22.9 | 18.9 / 8.96 | 66.7 / 13.4 | 36.4 / 7.22 |
| `mathri_compoundn_cr` | 28.9 / 21.6 | 17.9 / 10.4 | 67.5 / 13.7 | 45.0 / 10.1 |
| `mathri_compoundn_in` | 31.1 / 21.9 | 20.4 / 12.0 | 88.9 / 18.0 | 50.6 / 10.8 |

| Function | before | now | `_x8` before | `_x8` now |
|---|---|---|---|---|
| `mathri_compoundnf_p14` | 16.5 / 4.75 | 13.7 / 4.62 | unchanged | |
| `mathri_compoundnf_p7` | 23.7 / 8.82 | 14.2 / 4.77 | 58.8 / 6.05 | 38.3 / 3.78 |
| `mathri_compoundnf_p0` | 23.7 / 8.82 | 14.9 / 5.06 | 58.8 / 6.05 | 38.9 / 3.88 |
| `mathri_compoundnf_cr` | 26.8 / 13.6 | 14.9 / 6.60 | 70.3 / 8.20 | 45.2 / 5.40 |
| `mathri_compoundnf_in` | 29.6 / 22.6 | 17.1 / 8.19 | 93.2 / 10.3 | 50.4 / 6.05 |

## What is proved

The promise is in `Mathri/Compoundn/Spec.lean`.

On the domain, a `_pN` program is within `2^p` ulp of `(1 + x)^n`. Where a value within `2^p` ulp
lies beyond the largest finite value, it returns `+∞` instead (`CompoundnSpec32`,
`CompoundnSpec64`). The domain is a
finite `x > -1` with `x ≠ 0`, and `n ≠ 0`.

Every other input gets the value Annex F gives (`CompoundnEnds`), which is also what MPFR's
`mpfr_compound_si` returns:

- `n = 0` gives `1` for `x ≥ -1` and for a NaN;
- `x = ±0` gives `1`;
- `x = -1` gives `+∞` for `n < 0` (a pole, raising divide-by-zero) and `+0` for `n > 0`;
- `x = +∞` gives `+∞` for `n > 0` and `+0` for `n < 0`;
- `x < -1`, including `-∞`, gives a NaN, even for `n = 0`.

`mathri_compoundnf_cr` is `(1 + x)^n` correctly rounded to nearest-even on the domain
(`CompoundnSpec32CR`), with the same special values. In the directed modes it rounds the strict
enclosure of `mathri_compoundnf_in` (`CompoundnSpec32In`, on the axiom
`Mathri.TMD.compoundnf_in_tmd`; `Mathri.Registry.dirs32N`).

## The axiom of `compoundnf_cr`

`Mathri.TMD.compoundnf_tmd` (`Mathri/Compoundn/F32/CR/TMD.lean`) comes from the search of
`lifthrasiir/mathri-tmd` (release `compoundnf-wc-68`): for `n ≠ 1`, `|n·log(1 + x)| ≥ 2^-26` and
`(1 + x)^n` between `2^-151` and `2^128`, everything within `2^-130` of `v = (1 + x)^n` (relatively)
rounds as `v`, or `v` is a midpoint. The header has the release, the checksums and the audit. The
cases it leaves out are decided without it: `n = 1` (`1 + x` is one binary32 addition), tiny
`|n·log(1 + x)|` (strictly between the midpoints around `1`), and results out of range (closed
form).

No such search exists for the binary64 `compoundn`: its `_cr` uses the axioms of `pow`, and may fail
where they do not apply.

## Programs on the powers' kernels

Every tier is the kernel of a power on `1 + x`, in front of a whole certified program (the following sections) that it calls cold. `n = 0` gives `1`, and in `cr` and `in` `n = 1` gives `RN(1 + x)` or its enclosure, beside the kernel (`front1x` in `Mathri/Pow/F64/Front.lean`, `One.lean`): a branch in scalar code, a select in SPMD code, where one such lane would send the whole vector to the cold path. For the other `n`:

- **binary32** (`Mathri/Compoundn/F32/FastRed.lean`, `FastFns.lean`, instances in `FastInst.lean`), for every finite `x > -1` but `0`: `X = RN(1 + x)` in binary64, exact for `2^-29 ≤ |x| < 2^29` and close enough above. For `|x| < 2^-20` the reduced argument is `x` itself, whatever `X` lost. `cr`, `in`, `p0`, `p7` and `p14` run the kernel of `powf_cr` on it, with the ends and polynomials of [powf.md](powf.md#one-kernel). `p14` runs the program below in its SPMD versions.
- **binary64** (`Mathri/Compoundn/F64/FsRed.lean`, `LiteRed.lean`, instances in `FsInst.lean`, `P12/LiteInst.lean`, `P25/Inst.lean`), for `2^-50 ≤ |x| < 2^898`: the kernels of `pow` ([pow.md](pow.md#programs-with-fma)) on `X = RN(1 + x)`, with `X + t = 1 + x` exactly (2Sum). `cr`, `in` and `p0` take `|n| ≤ 2^53` there; `p12` and `p25` leave room for the rounding of a larger `n` (`p12` up to `|t| < 600` then). In the cells around `1` the reduced argument is `x` itself. Elsewhere `log2(1 + t/X)` enters the low part of the logarithm, as `t1·C1·(1 - r + r²)` with `t1 = t·2^-k·R` (`cr`, `in`, `p0`), or `t1` enters `r` (`p12`), or it is left out (`p25`): `|log2(1 + x)| ≥ 1/400` there, so it is below `2^-43` relatively. Outside that range of `|x|` (`Tiny.lean`): for `|n·x| < 2^-57` the result rounds to `1`, and lies between `1` and its neighbour on the side of `n·x`; for `|x| ≥ 2^898` and `|n| ≥ 2` it is `+∞` or `+0`, for `n = 1` `x`, or `x` and its neighbour above, and for `n = -1` `_pN` return `1/x`. The rest goes to the program behind.

Without FMA the kernels are the FMA-free ones of [powf.md](powf.md#without-fma) and [pow.md](pow.md#without-fma), with the same promises (`Mathri/Compoundn/F32/NoFma.lean`, `Mathri/Compoundn/F64/NoFma.lean`). In binary32 the reduced argument is a product of a 48-bit `X` by a 28-bit `R`, exact in two parts: `X` has its last five bits `0` for `|x| ≤ 2^40`, and above, clearing them moves `log2 X` by little more than its rounding does (`NoFma/{Split,Red}.lean`). `compoundn_p12` takes `|t| < 1018` for `|n| < 1536` and `|t| < 512` beyond. Inputs with a result near overflow or underflow can take longer than before, up to about 2 times (`compoundn_p12_x2`).

## Programs: binary32

The programs are in `Mathri/Compoundn/F32`.

The core, on a finite `x > -1`, `x ≠ 0`, and `n ≠ 0`:

    L = log2(1 + x)      the arms of log2p1f_cr around the FMA-free kernel of log2f_cr
    t = RN((double)n · L)
    t < -151             → +0, raising underflow
    t ≥ 128              → +∞, raising overflow
    otherwise            → RN32(E), E ≈ 2^t

How the core is computed:
- `L` is within `2^-48·|log2(1 + x)|` of `log2(1 + x)` (`Mathri.Log2p1.lpCR_arm`).
- `(double)n` is within `2^-53` of `n` relatively, so `|t - n·log2(1 + x)| ≤ 2^-47·|n·log2(1 + x)| + 2^-190` (`cm_t_real`).
- In the middle range this is below `2^-39` (`cm_cases`).
- `E` comes from the FMA core of `powf_p0` (`Mathri.Pow.pqCoreF`, within `2^-35`). Without FMA it comes from the Estrin core of `powf` (`Mathri.Pow.pwE2Core`, within `3·2^-53`).
- `E` is within `2^-25` of `(1 + x)^n` relatively, which faithful rounding needs (`cmMag_p0`).

The arms are one C function (`compoundnf_log2p1`) and the kernel another (`compoundnf_ker`), each
with a `_nofma` twin in the FMA-free program.

Both programs are proved with no axiom:
- `Mathri.Compoundn.F32.P0.Inst.compoundnf_p0`;
- `Mathri.Compoundn.F32.P0.Inst.compoundnf_p0NoFma`.

### `mathri_compoundnf_cr`

`Mathri/Compoundn/F32/CR` (`Gen.lean`; the program in `Fn.lean`, the slow path in `SlowIR.lean`).
It is the program behind the kernel, with FMA and without. The fast path is `p0`'s FMA-free core with Ziv's test:

    t = RN((double)n · L)          as in p0 (`|t - n·log2(1 + x)| ≤ 2^-39` in the middle range)
    t < -151 → +0, t ≥ 128 → +∞    (`cmT_spec`: then the result rounds there)
    E ≈ 2^t                        the Estrin core of powf (within 3·2^-53)
    lo = RN32(E·(1 - 2^-36)), hi = RN32(E·(1 + 2^-36))
    lo = hi                        → hi    (`Mathri.Pow.pw_zivW`)
    otherwise                      → the slow path, a cold call

`E` is within `2^-37` of `(1 + x)^n` relatively (`cmCR_spec`), so `lo = hi` decides the rounding.
The slow path (`cmSlow`, `cmSlow_spec`), on the word of `x`:

    n = 1               RN32(1 + x), one binary32 addition (`cmOne`)
    x ≥ 2^53            only n ∈ {2, -1, -2} reach here: for n ∈ {-1, -2}, or n = 2 and x < 2^64,
                        (1 + x)^n in binary64 on a 25-bit grid point with an exact side test,
                        then rounded (`cmBig`); for n = 2 and x ≥ 2^64, +∞
    |x| < 2^-89         1 (the sign of n·x decides between the midpoints, `cm_tiny`)
    |x| < 2^-29         arm (b): M = ⌊a·H/2^96⌋ with a = |x|·2^128 and H the series of
                        log2(1 + w) (`pow`'s `gHorN`), then pow's T, exp and output (`cmAccB`)
    otherwise           arm (a): pow's accurate log2 of X = 1 + x (exact in binary64), then T,
                        exp and output (`cmAccA`)

Arms (a) and (b) are integer word programs (`Mathri.IR.Lin`) on the steps of the correctly rounded
binary64 `pow` (`gPLog`, `gHorN`, `gPT`, `gPExp`), with a binary32 output step (`gCmOut`). Their
exponent `T` is within `3·2^-256` of `n·log2(1 + x)`, far inside the axiom's `2^-130`, so the axiom
decides every rounding (`cmFromT_spec`). They are the C functions `compoundnf_acc_a` and
`compoundnf_acc_b`; `x ≥ 2^53` is `compoundnf_big`.

The theorem is `Mathri.Compoundn.F32.CR.Gen.compoundnf_cr`.

### `mathri_compoundnf_in`

`Mathri/Compoundn/F32/IN` (`Gen.lean`): the same program, on words of `Mathri.Pow.InN` (the lower
end of the enclosure, and whether the upper is the next binary32). It is the program behind the kernel,
with FMA and without.

    n = 1               1 + x in binary64, exact for |x| < 2^53, then its enclosing pair
                        (`cmOneIn`, `cmTailW`); x ≥ 2^53 gives (x, next above x)
    t < -151 → (+0, 2^-149), t ≥ 128 → (max, +∞)    as in `_cr`
    lo = RN32(E·(1 - 2^-36)), hi = RN32(E·(1 + 2^-36))
    hi < E·(1 - 2^-36)  → (hi, next)      E·(1 + 2^-36) < lo → (prev, lo)
    otherwise           → the slow path (`cmZivIn`)

The slow path (`cmSlowIn`) has the arms of `_cr`'s. Arms (a) and (b) are the same C functions:
`gCmOut` returns the `_cr` word in its low 32 bits and the interval word in its high 32 bits
(`cmOut2`), whose ends are those of `T ± 2^-120`-scaled bounds (`cmOutIn_spec`), decided by the
axiom `compoundnf_in_tmd` (window `2^-130`, `cm_near`). `x ≥ 2^53` encloses `_cr`'s binary64
value on the 25-bit grid (`cmCellW`), and `|x| < 2^-89` gives `(1, 1 + 2^-23)` or `(1 - 2^-24, 1)` by
the sign of `n·x`.

Outside round-to-nearest, the `pN` and `cr` first run another program in the caller's mode ([`Mathri/Compoundn/F32/AnyMode/`](../Mathri/Compoundn/F32/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)): `2^(n·log2(1 + x))` in binary64, with the endings of [`powf`](powf.md#the-interval-versions-and-the-directed-modes). `cr` does so with FMA only, and leaves the few values its test does not decide to the interval version.

The directed modes of `_cr` raise overflow by `Mathri.Emit.Library.dirOverflow`, exactly: for `x ≥ 2^53`,
`n ≥ 2`; for an even `n`, `compoundnf_in(x, n/2)` against `2^64`; for an odd `n` with
`|x| ≥ 2^-29`, the binary64 `pown_in(1 + x, n)` (`1 + x` exact) against `2^128` below `2^53` in
magnitude, and always from there (`|n·log2(1 + x)| > 2^24`). For an odd `n` with `|x| < 2^-29`
(`|x| = m·2^-k`), `(1 + x)^n ≥ 2^128` exactly when `|n|·m ≥ Θ = 128 ln 2 · 2^k · x/ln(1 + x)`;
the C computes `⌊Θ⌋` in 64-bit words and binary64, within `2^-48` of `Θ`, from 192 bits of
`128 ln 2` and the series `x/ln(1 + x) = 1 + x/2 - x²/12 + x³/24 - …`. `tests/compoundn_window.c`
computes the distance of `Θ` to the nearest integer for all 5·10^8 binary32 `x` with
`2^-60 ≤ |x| < 2^-29` (below, no `n` reaches `2^128`) and checks the closest against MPFR: the
least is `1.02·2^-30` (at `x = -0x1.0d6a8p-57`), so the rounding of `Θ` is never in doubt.

The theorem is `Mathri.Compoundn.F32.IN.Gen.compoundnf_in`.

### `mathri_compoundnf_p14`

`Mathri/Compoundn/F32/P14` (with FMA; `P14/NoFma.lean` without): within `2^14` ulp, with no axiom,
all in binary32 on the fast path, in the shell of `p0` (`cmfG`):

    L = log2(1 + x)       `log2p1f_p6`'s kernel (`l1p32Fast`; with the guard `l1p32Test` on `x`)
    t = RN((float)n · L)
    |t| < 125         → 2^t by `exp2f_p6`'s polynomial (`Mathri.Exp2.e2pFast`)
    otherwise         → `p0`'s core, as a cold call (also for `n` beyond what the guard admits)

The bound is `pzBoundT14` (`Mathri/Pow/F32/PnBoundT.lean`) on the real-level lemma `pz_fastR`
(`PnSpecR.lean`), shared with `rootnf_p14`. It replaces `p0`'s binary64 chain by binary32
arithmetic. With FMA it runs in the SPMD versions; scalar code runs `compoundnf_p14_f64`.

## Programs: binary64

The programs are in `Mathri/Compoundn/F64`. The core is `pown`'s (`Mathri.Pow.pnMag`, see
`docs/pow.md`) with a double-double `hn + ln ≈ L = log2(1 + x)` in place of `log2|x|`
(`Mathri.Compoundn.cnHL`), from three arms on `|x|`:

    |x| < 2^-450        1                  ((1 + x)^n is within 2^-385 of 1, `tiny_close`)
    |x| < 2^-25         log2p1_cr's small arm: h = RN(x·K), l = RN(e + x·(Kl + x·(K2 + x·K3))),
                        e = x·K - h exactly                                   (`cn_small`)
    otherwise           X + T = 1 + x exactly (log1p's split), (h, l0) pown's renormalized
                        log2_cr kernel on X, l = RN(l0 + RN(RN(T/X)·K))         (`cn_main`)

then `hn = RN(h + l)`, `ln = (h - hn) + l` (exact), and `pown`'s steps on the split `n = nh + nl`:

    th = RN(RN(nh·hn) + RN(nl·hn)),  tl ≈ (nh·hn - th0) + nh·ln + rounding errors
    th ≥ 1024 + 2^-40   → +∞, raising overflow
    th ≤ -1075          → +0, raising underflow
    otherwise           → 2^(th + tl) by pown's power of two (within an ulp, `Mathri.Pow.pd_main`)

Why `log2p1_cr`'s fast path alone is not enough: `pown`'s power of two needs `th + tl` within
`39850·2^-69` of `n·L`, for `|n·L|` up to `1075`, so `hn + ln` must be within about `37.07·2^-69`
of `L` relatively. `log2p1_cr`'s arms are proved within `2^-63` (`64·2^-69`). Two changes close the
gap:
- the main arm starts from `pown`'s renormalized kernel (`|l0| ≤ 2^-53·|h|`, `Mathri.Pow.pd_hn`),
  so the rounding of `l` is below `2^-100` instead of `2^-65`;
- the small arm's error is about `2^-74·|x|`; the `2^-63` there was a loose bound.

Both arms are then within `1185·2^-74 = 37.03·2^-69` of `L` (`CnPair`), and
`1185·2^-74·(1075 + 2^-39) + 2^-80 ≤ 39850·2^-69` (`Mathri.Compoundn.gMag_spec`).

The core is the C function `compoundn_core` (`compoundn_core_nofma` in the FMA-free program). With
FMA, `e` and `nh·hn - th0` are FMAs. Without, they are Dekker's products (`fmsN`, `pdTP`), and the
power of two is `pown`'s FMA-free one.

Both programs are proved with no axiom:
- `Mathri.Compoundn.F64.P0.Inst.compoundn_p0`;
- `Mathri.Compoundn.F64.P0.Inst.compoundn_p0NoFma`.

## binary64 `_cr` and `_in`

`mathri_compoundn_cr` is `(1 + x)^n` correctly rounded to nearest-even on the domain, and
`mathri_compoundn_in` a strict enclosure of it (`CompoundnSpec64CR`, `CompoundnSpec64In` in
`Mathri/Compoundn/Spec.lean`), with the special values of `_p0`. Both may fail. A run that does not
fail is correct, with no axiom, and no run fails on the inputs of `CompoundnNF64`:

| inputs | decided by |
|---|---|
| `\|x\| < 2^-126`, any `n`; `n = 1` | exact rules |
| `n = -1`, `n = 2` | Liouville's bound (`cn_far`) and the side rule |
| `n = -2` with `\|x\| < 2^-58`, `2^-43 ≤ \|x\|` and `x ≤ 2^96`, or `x ≥ 2^165` | the same |
| `1 + x` a binary64 and `-180 ≤ n ≤ 13113` | `Mathri.TMD.pow_tmd` (`_in`: `pow_in_tmd`) |

Elsewhere a run fails only where `(1 + x)^n` is within `2^-248` of a midpoint (`_in`: of a
binary64 that it is not) and the exact checks cannot settle it. No such input is known.

The theorems are `Mathri.Compoundn.F64.CR.Inst.compoundn_cr`,
`Mathri.Compoundn.F64.IN.Inst.compoundn_in`, and `compoundn_crNoFma`, `compoundn_inNoFma`
(`compoundnCR_spec`, `compoundnIN_spec`).

### Programs

The programs are in `Mathri/Compoundn/F64/CR` and `IN`, in the shell of `compoundn_p0`. The core
returns `1` for `|x| < 2^-126` (`_in`: `[1, 1⁺]` or `[1⁻, 1]`, by the sign of `n·x`) and `1 + x` for
`n = 1` (`_in`: from the exact split `X + T = 1 + x`). Otherwise it has three tiers.

**The fast path** takes `hn`, `ln`, `th`, `tl` as `compoundn_p0` does, then `pow_cr`'s steps from
`th`, `tl` on ([pow.md](pow.md#correct-rounding)): the overflow and underflow tests, the power of
two and Ziv's test (`_in`: `pow_in`'s test and cell).

**The mid path** (`Mathri/Compoundn/F64/CR/AccMid.lean`, `compoundn_mid`, cold), for `|n| < 2^13`:
`X + T = 1 + x` exactly (`log1pT`), `L ≈ log2(1 + x)` as a double-double from
`Mathri.Log2.ddLog2(X, T)`, within `|L|·2^-100 + 2^-94`, the product by `n` as a double-double
(by FMA), and `2^(n·L)` rounded with width `(|Xh|·2^-98 + 2^-94·|n|)·ln 2⁺ + 2^-93`
(`Mathri.Exp2.ddRoundW`, `ddRoundInW`). Above `2^13` the error of `n·L` would pass the `2^-80` that
`ddRound_spec` allows. The kernels and their bounds are those of
[`rootn`](rootn.md#binary64-_cr-and-_in).

**The integer path** (`Acc.lean`, `Log.lean`), where the mid path does not decide: `log2(1 + x)` in
fixed point `2^-320` by three arms (`|x| < 2^-76`, the series; `|x| ≤ 2^-8`, `pow`'s series near 1;
above, `pow`'s logarithm of `X` plus the series of `log2(1 + T/X)`), then `pow`'s exponential. The
exponent is within 3 units of `2^-256`. An undecided word names a grid point `G` within `2^-248` of
`(1 + x)^n`, and the exact checks, with integers (`pow_eq`):

    T = 0 and X^n = G     → (1 + x)^n = G: _cr rounds to even, _in gives [G, G]
    x > 0 and x^n = G     → (1 + x)^n is above G for n > 0, below for n < 0 (`cn_side`)
    otherwise             → a failure reporting x and n

**Without FMA** the mid path is a program of its own (`AccMidNF.lean`, `compoundn_mid_nofma`):
Dekker's product for the exact products and a product and a sum for the other FMAs, within the same
bounds. The fast path is that of the FMA-free `pow`, and the integer path is shared.

On a C prototype the fast path leaves about 3.7% of the calls with `x < 0.2`, `n ≤ 360` to the mid
path, and 11% of those with `x` in `(-1, 4)`, `|n| ≤ 100`; the mid path leaves about `2^-39` of all
calls to the integer path.

### Directed modes

Outside round-to-nearest and with FMA, the `pN` and `cr` first run another program in the caller's mode ([`Mathri/Compoundn/F64/AnyMode/`](../Mathri/Compoundn/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)): the kernel of [`pow`](pow.md#the-interval-versions-and-the-directed-modes) on the logarithm of `1 + x`, whose rounding error goes into the low part. It covers `2^-50 ≤ |x| < 2^898` under the limits given there, with `1` for `n = 0` and, in `cr`, the sum `1 + x` for `n = 1`. What follows is about `cr` on the other inputs, and where its test does not decide.

Without FMA they do too ([`Mathri/Compoundn/F64/AnyMode/NoFma/`](../Mathri/Compoundn/F64/AnyMode/NoFma/)), on the FMA-free kernel of [`pow`](pow.md#the-interval-versions-and-the-directed-modes), and also make the sure overflows, underflows and results next to 1 at once. `_in` first takes both ends from that kernel and the error bound of `cr`'s test, and runs the guarded program where it cannot decide.

In round-down, round-up and round-toward-zero `mathri_compoundn_cr` returns the end of
`mathri_compoundn_in` the mode selects (`Mathri.Dir64N`, `Mathri.Registry.dirs64N`), or aborts
where that fails. When that enclosure is `[max finite, +∞]`, the overflow flag needs the side of
`2^1024` on which `(1 + x)^n` lies, which a certified program of its own decides:
`compoundn_over` (`Mathri.Compoundn.F64.CR.Inst.compoundn_over`, `Over.lean`). It takes, in turn,
the cheap cases, the fast path's estimate of `n·log2(1 + x)`, the integer path's estimate of
`(1 + x)^n` against `2^1024`, and the exact checks, else fails. It is right wherever it does not
fail, with no axiom, and does not fail on `CompoundnNF64`: where `1 + x` is a binary64, by
`pow_in_tmd`, and for an odd `n` above `2046` there by `Mathri.TMD.compoundn_over_tmd`
(`Mathri/Compoundn/F64/CR/TMD.lean`):

> For a finite binary64 `b > 0` and an odd `n` from 1 to 13113, `b^n` is farther than
> `2^-60·2^1024` from `2^1024`.

An even `n` and a small `n` reduce to `pow_in_tmd`; the others do not stay in the range of binary64
there. `tools/tmd_over64.c` decides the axiom: for a fixed `n`, `b ↦ b^n` increases, so the two
53-bit numbers around `2^(1024/n)` suffice. The closest case is at `2^-55.96·2^1024` (`n = 161`,
`b = 0x1.489d15e9a9cdep+6`).

## Tests

- `tests/random_compoundn.c`: against MPFR's `mpfr_compound_si` to 200 bits, then
  rounded to the format: MPFR 4.2.2 misrounds `mpfr_compound_si` at precision 24 (a wrong
  rounding direction in its `log2p1`, fixed on MPFR's master by 7759068dc). `_cr` is checked bit
  for bit in all four modes, with the overflow flag in the directed modes,
  and `_in` end for end against the 200-bit directed results rounded down and up.
- `tests/compoundn_window.c` (`compoundnf_cr`): the distances of `Θ` above, and the odd `n` around
  `128/log2(1 + x)` for the closest `x` and random ones, in the four modes against MPFR's `pow` on
  `1 + x`: the value and the overflow flag. The pairs are random, plus aimed ones:
  - tiny `x` with large `n`, across the whole result range;
  - exact powers of two (`x = 2^k - 1`);
  - `x` near `-1`.
- `tests/flags_sample.c` with `-DCOMPOUND`, using `POLE=6` for the pole at `(-1, n < 0)`.
- The programs of [Programs on the powers' kernels](#programs-on-the-powers-kernels), on the C of the emitter compiled for x86-64
  with FMA: `cr` and `in` equal bit for bit to the programs behind them on 12,000,000 adversarial pairs
  each in binary64 and 4,500,000 in binary32, special values included; against 200-bit references,
  `compoundn_p0` within 0.516 ulp, `compoundn_p12` within `2^11.1` and `compoundn_p25` within `2^24`,
  `compoundnf_p0` within 0.513, `compoundnf_p7` within 65 and `compoundnf_p14_f64` within 8,940. The SPMD
  versions return the scalar bits; all pass `tests/rmode.c`. `cr` passes
  `tests/flags_sample.c`; `_pN` and `_in` leave out the overflow or underflow flag of a result their kernel
  takes as beyond the range, which only `cr` promises. The FMA-free programs passed the same tests (compiled for
  x86-64-v2), and `cr` in the directed modes as well.
