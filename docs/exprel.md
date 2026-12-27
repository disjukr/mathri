# `mathri_exprel_*`, `mathri_log1mexp_*`, `mathri_sqrt1pm1_*`, `mathri_exprelf_*`, `mathri_log1mexpf_*`, `mathri_log1pmxf_*`, `mathri_sqrt1pm1f_*`

    exprel(x)   = (e^x - 1)/x      ±0 → 1, +∞ → +∞, -∞ → +0; x > 0x1.750868p+6 (binary64: 0x1.662dae9df3736p+9) → +∞ (overflow)
    log1mexp(x) = log(1 - e^x)     x < 0; ±0 → -∞ (division by zero), -∞ → -0, x > 0 → NaN (invalid)
    log1pmx(x)  = log(1 + x) - x   x > -1; ±0 → +0, -1 → -∞ (division by zero), +∞ → -∞, x < -1 → NaN (invalid)
    sqrt1pm1(x) = √(1 + x) - 1     x ≥ -1; ±0 → ±0, +∞ → +∞, x < -1 → NaN (invalid)

NaN gives NaN. ISO C has none of the four. They are stated in `Mathri/Special/Exprel/Real.lean`, their promises in `Mathri/Special/Exprel/Promise.lean`.

`_p0` in binary32: within one ulp in round-to-nearest, which the guard sets in the other modes, with no axiom. `log1mexpf` also has `_cr`, correctly rounded in every mode, and `_in`, on the axiom `Mathri.TMD.log1mexpf_cell`. The others have neither: no search of their hardest cases was made. `sqrt1pm1` is exact at thousands of inputs (`x = k² - 1` and more), and `exprel`, `log1pmx` and `sqrt1pm1` lie next to points of the grid near `0`, so a search would need a treatment of its own for each.

In binary64, in round-to-nearest, with no axiom: `sqrt1pm1` from `_p2` on (within 2<sup>2</sup> ulp), `exprel` and `log1mexp` from `_p3` on (within 2<sup>3</sup> ulp). There is no binary64 `log1pmx`: near `0` it needs a long certified series, since `log(1 + x) - x` cancels up to all 53 bits.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_exprel` | [-π/2, π/2] | 82.0 / 26.3 | 82.0 / 26.2 | 82.0 / 26.1 | 82.0 / 26.1 |
| | All (log-uniform) | 32.8 / 20.9 | 33.2 / 20.7 | 33.2 / 20.7 | 33.4 / 20.6 |
| `mathri_exprel_p3` | [-π/2, π/2] | 76.4 / 23.3<br>(76.3 / 23.2) | 155 / 157<br>(156 / 157) | 156 / 158<br>(156 / 157) | 156 / 157<br>(156 / 157) |
| | All (log-uniform) | 23.2 / 19.6<br>(23.2 / 19.7) | 111 / 111<br>(111 / 111) | 111 / 111<br>(111 / 111) | 111 / 111<br>(111 / 111) |
| `mathri_exprel_p3_x2` | [-π/2, π/2] | 69.8 / 11.9<br>(69.8 / 11.9) | 159 / 81.4<br>(159 / 81.5) | 159 / 81.4<br>(159 / 81.4) | 160 / 81.5<br>(159 / 81.4) |
| | All (log-uniform) | 46.1 / 17.7<br>(45.9 / 17.7) | 131 / 65.2<br>(130 / 65.3) | 131 / 65.3<br>(130 / 65.3) | 131 / 65.3<br>(130 / 65.2) |
| `mathri_exprel_p3_x4` | [-π/2, π/2] | 102 / 11.9<br>(101 / 11.9) | 198 / 49.3<br>(198 / 49.0) | 197 / 48.8<br>(198 / 48.7) | 198 / 49.1<br>(198 / 49.1) |
| | All (log-uniform) | 72.3 / 11.9<br>(72.5 / 12.0) | 168 / 39.1<br>(168 / 38.9) | 168 / 39.0<br>(168 / 39.0) | 168 / 38.9<br>(168 / 39.0) |
| `mathri_exprel_p3_x8` | [-π/2, π/2] | 132 / 12.2<br>(132 / 12.2) | 238 / 28.7<br>(239 / 28.6) | 239 / 28.7<br>(239 / 28.7) | 239 / 28.6<br>(240 / 28.6) |
| | All (log-uniform) | 104 / 10.9<br>(104 / 10.9) | 211 / 25.3<br>(215 / 25.6) | 213 / 25.3<br>(215 / 25.6) | 213 / 25.4<br>(215 / 25.6) |
| GSL `gsl_sf_exprel` | [-π/2, π/2] | 88.8 / 28.3 | 88.8 / 28.0 | 88.7 / 28.1 | 88.8 / 28.0 |
| | All (log-uniform) | 43.4 / 24.8 | 43.8 / 24.8 | 43.7 / 24.8 | 43.6 / 24.7 |
| `mathri_exprelf_p0` | [-π/2, π/2] | 104 / 26.8<br>(104 / 26.7) | 180 / 182<br>(180 / 182) | 179 / 182<br>(181 / 182) | 181 / 182<br>(179 / 182) |
| | All (log-uniform) | 39.0 / 21.6<br>(39.3 / 21.6) | 122 / 124<br>(122 / 125) | 123 / 124<br>(121 / 124) | 123 / 126<br>(122 / 123) |
| `mathri_exprelf_p0_x4` | [-π/2, π/2] | 110 / 14.9<br>(109 / 14.8) | 197 / 50.5<br>(197 / 50.5) | 197 / 50.5<br>(198 / 50.4) | 198 / 50.4<br>(198 / 50.3) |
| | All (log-uniform) | 74.8 / 10.8<br>(75.1 / 10.7) | 154 / 39.1<br>(154 / 39.1) | 154 / 39.2<br>(154 / 39.1) | 154 / 39.2<br>(154 / 39.2) |
| `mathri_exprelf_p0_x8` | [-π/2, π/2] | 168 / 15.9<br>(169 / 15.9) | 270 / 32.7<br>(269 / 32.6) | 270 / 32.7<br>(270 / 32.6) | 270 / 32.7<br>(270 / 32.6) |
| | All (log-uniform) | 139 / 12.0<br>(139 / 12.1) | 237 / 28.5<br>(237 / 28.5) | 236 / 28.5<br>(237 / 28.5) | 237 / 28.4<br>(237 / 28.5) |
| `mathri_exprelf_p0_x16` | [-π/2, π/2] | 276 / 16.2<br>(275 / 16.1) | 380 / 23.2<br>(378 / 23.1) | 382 / 23.2<br>(380 / 23.2) | 379 / 23.3<br>(382 / 23.2) |
| | All (log-uniform) | 243 / 13.9<br>(240 / 13.9) | 346 / 21.1<br>(345 / 21.1) | 345 / 21.1<br>(347 / 21.1) | 346 / 21.1<br>(346 / 21.1) |
| `mathri_log1mexp_p3` | [-π/2, 0) | 155 / 49.9<br>(154 / 49.9) | 239 / 240<br>(239 / 241) | 240 / 241<br>(238 / 240) | 239 / 241<br>(240 / 241) |
| | All (log-uniform) | 48.0 / 25.1<br>(48.5 / 24.9) | 140 / 140<br>(139 / 140) | 140 / 140<br>(139 / 140) | 139 / 140<br>(140 / 140) |
| `mathri_log1mexp_p3_x2` | [-π/2, 0) | 179 / 58.5<br>(179 / 58.5) | 275 / 137<br>(273 / 138) | 274 / 137<br>(274 / 137) | 274 / 137<br>(273 / 138) |
| | All (log-uniform) | 93.0 / 24.6<br>(93.1 / 24.8) | 177 / 89.9<br>(177 / 89.7) | 177 / 89.9<br>(178 / 89.9) | 177 / 89.9<br>(178 / 90.0) |
| `mathri_log1mexp_p3_x4` | [-π/2, 0) | 310 / 60.8<br>(310 / 60.9) | 407 / 99.7<br>(407 / 99.7) | 407 / 99.6<br>(407 / 99.9) | 407 / 99.7<br>(407 / 99.6) |
| | All (log-uniform) | 151 / 24.1<br>(151 / 24.1) | 246 / 59.2<br>(246 / 59.2) | 247 / 59.5<br>(246 / 59.4) | 247 / 59.4<br>(246 / 59.2) |
| `mathri_log1mexp_p3_x8` | [-π/2, 0) | 445 / 51.9<br>(445 / 51.8) | 551 / 67.8<br>(551 / 67.7) | 550 / 67.7<br>(551 / 67.7) | 551 / 67.8<br>(551 / 67.7) |
| | All (log-uniform) | 224 / 24.8<br>(224 / 24.8) | 326 / 39.6<br>(326 / 39.5) | 326 / 39.6<br>(327 / 39.5) | 326 / 39.6<br>(327 / 39.6) |
| `mathri_log1mexpf_cr` | [-π/2, 0) | 167 / 53.9<br>(167 / 54.0) | 278 / 279<br>(279 / 279) | 279 / 280<br>(279 / 279) | 279 / 280<br>(279 / 281) |
| | All (log-uniform) | 72.9 / 36.3<br>(72.9 / 36.6) | 187 / 188<br>(186 / 187) | 187 / 188<br>(187 / 188) | 188 / 188<br>(187 / 188) |
| `mathri_log1mexpf_cr_x4` | [-π/2, 0) | 315 / 66.6<br>(313 / 66.5) | 424 / 107<br>(421 / 107) | 421 / 107<br>(421 / 107) | 427 / 107<br>(422 / 107) |
| | All (log-uniform) | 226 / 45.6<br>(225 / 45.4) | 333 / 84.1<br>(332 / 84.0) | 333 / 83.9<br>(333 / 84.0) | 335 / 84.0<br>(335 / 84.0) |
| `mathri_log1mexpf_cr_x8` | [-π/2, 0) | 494 / 56.9<br>(493 / 56.8) | 611 / 75.2<br>(611 / 75.2) | 612 / 75.3<br>(612 / 75.0) | 624 / 76.5<br>(624 / 76.4) |
| | All (log-uniform) | 418 / 47.7<br>(418 / 47.8) | 533 / 65.4<br>(533 / 65.5) | 534 / 65.6<br>(534 / 65.5) | 544 / 66.5<br>(545 / 66.6) |
| `mathri_log1mexpf_cr_x16` | [-π/2, 0) | 1051 / 64.6<br>(1048 / 64.4) | 1186 / 73.3<br>(1181 / 72.8) | 1186 / 73.5<br>(1175 / 73.0) | 1201 / 73.9<br>(1193 / 73.9) |
| | All (log-uniform) | 963 / 59.1<br>(961 / 59.0) | 1090 / 67.5<br>(1094 / 67.5) | 1093 / 67.7<br>(1094 / 67.8) | 1102 / 68.2<br>(1108 / 68.3) |
| `mathri_log1mexpf_p0` | [-π/2, 0) | 168 / 55.5<br>(168 / 55.5) | 250 / 250<br>(253 / 255) | 250 / 250<br>(253 / 255) | 250 / 251<br>(253 / 255) |
| | All (log-uniform) | 61.1 / 29.5<br>(60.8 / 29.5) | 152 / 150<br>(152 / 154) | 151 / 151<br>(151 / 154) | 152 / 151<br>(151 / 154) |
| `mathri_log1mexpf_p0_x4` | [-π/2, 0) | 194 / 38.4<br>(193 / 38.5) | 281 / 71.0<br>(281 / 70.9) | 281 / 71.0<br>(280 / 70.8) | 281 / 71.0<br>(281 / 70.9) |
| | All (log-uniform) | 189 / 35.6<br>(190 / 35.8) | 269 / 68.2<br>(271 / 68.7) | 269 / 68.1<br>(271 / 68.7) | 269 / 68.3<br>(271 / 68.6) |
| `mathri_log1mexpf_p0_x8` | [-π/2, 0) | 290 / 31.4<br>(290 / 31.4) | 384 / 46.8<br>(385 / 47.0) | 384 / 46.9<br>(385 / 46.8) | 384 / 46.8<br>(385 / 46.8) |
| | All (log-uniform) | 376 / 42.2<br>(375 / 42.0) | 481 / 59.1<br>(480 / 58.9) | 481 / 59.1<br>(479 / 59.0) | 481 / 59.1<br>(480 / 58.9) |
| `mathri_log1mexpf_p0_x16` | [-π/2, 0) | 561 / 34.2<br>(564 / 34.2) | 671 / 41.7<br>(676 / 41.6) | 675 / 41.6<br>(673 / 41.3) | 672 / 41.6<br>(676 / 41.3) |
| | All (log-uniform) | 786 / 48.2<br>(785 / 48.2) | 898 / 55.9<br>(900 / 56.0) | 902 / 56.1<br>(901 / 56.0) | 901 / 55.9<br>(902 / 56.0) |
| GSL `gsl_sf_log1pmx` | (-1, π/2] | 111 / 45.4 | 111 / 44.4 | 111 / 44.9 | 111 / 44.9 |
| | All (log-uniform) | 95.0 / 27.2 | 94.9 / 28.1 | 95.3 / 28.1 | 95.0 / 28.1 |
| pxfm `f_log1pmxf` | (-1, π/2] | 48.2 / 7.7 | 48.3 / 7.7 | 48.3 / 7.7 | 48.3 / 7.7 |
| | All (log-uniform) | 49.2 / 20.4 | 49.2 / 20.2 | 49.0 / 20.1 | 49.0 / 20.1 |
| `mathri_log1pmxf_p0` | (-1, π/2] | 120 / 38.9<br>(119 / 38.8) | 203 / 205<br>(203 / 205) | 203 / 205<br>(203 / 205) | 203 / 205<br>(203 / 205) |
| | All (log-uniform) | 75.4 / 32.1<br>(75.4 / 32.2) | 159 / 160<br>(161 / 161) | 160 / 160<br>(161 / 161) | 159 / 161<br>(159 / 161) |
| `mathri_log1pmxf_p0_x4` | (-1, π/2] | 135 / 23.1<br>(136 / 23.0) | 225 / 56.4<br>(224 / 56.5) | 224 / 56.5<br>(224 / 56.5) | 224 / 56.5<br>(224 / 56.4) |
| | All (log-uniform) | 128 / 22.0<br>(127 / 21.9) | 215 / 54.1<br>(215 / 54.0) | 214 / 54.0<br>(215 / 54.1) | 215 / 54.1<br>(215 / 54.1) |
| `mathri_log1pmxf_p0_x8` | (-1, π/2] | 218 / 22.2<br>(218 / 22.1) | 313 / 38.3<br>(314 / 38.4) | 314 / 38.4<br>(314 / 38.3) | 313 / 38.1<br>(314 / 38.2) |
| | All (log-uniform) | 218 / 21.7<br>(217 / 21.7) | 311 / 38.0<br>(313 / 37.9) | 311 / 38.1<br>(313 / 38.0) | 311 / 38.0<br>(313 / 38.1) |
| `mathri_log1pmxf_p0_x16` | (-1, π/2] | 421 / 25.6<br>(424 / 25.8) | 524 / 32.1<br>(526 / 32.3) | 524 / 32.2<br>(525 / 32.3) | 524 / 32.3<br>(526 / 32.2) |
| | All (log-uniform) | 421 / 25.7<br>(422 / 25.8) | 525 / 32.2<br>(526 / 32.1) | 523 / 32.2<br>(525 / 32.2) | 526 / 32.1<br>(524 / 32.1) |
| pxfm `f_sqrt1pm1` | (-1, π/2] | 47.3 / 9.3 | 47.4 / 9.3 | 47.4 / 9.3 | 47.4 / 9.3 |
| | All (log-uniform) | 23.1 / 13.7 | 23.1 / 13.6 | 23.1 / 13.6 | 23.0 / 13.6 |
| `mathri_sqrt1pm1_p2` | (-1, π/2] | 44.1 / 15.3<br>(44.2 / 15.6) | 126 / 128<br>(126 / 127) | 127 / 127<br>(128 / 127) | 127 / 127<br>(127 / 127) |
| | All (log-uniform) | 26.5 / 18.8<br>(26.5 / 18.8) | 111 / 113<br>(111 / 113) | 109 / 113<br>(112 / 113) | 110 / 113<br>(111 / 113) |
| `mathri_sqrt1pm1_p2_x2` | (-1, π/2] | 40.0 / 4.2<br>(40.0 / 4.1) | 126 / 63.0<br>(126 / 63.0) | 126 / 63.0<br>(126 / 63.0) | 126 / 63.0<br>(125 / 63.0) |
| | All (log-uniform) | 48.3 / 12.8<br>(48.4 / 12.7) | 131 / 65.7<br>(131 / 65.7) | 131 / 65.7<br>(131 / 65.7) | 131 / 65.6<br>(131 / 65.7) |
| `mathri_sqrt1pm1_p2_x4` | (-1, π/2] | 65.0 / 4.1<br>(63.0 / 4.1) | 158 / 36.1<br>(158 / 36.0) | 157 / 36.1<br>(158 / 36.0) | 158 / 36.1<br>(158 / 36.0) |
| | All (log-uniform) | 71.5 / 7.1<br>(71.5 / 7.1) | 163 / 37.8<br>(163 / 38.1) | 163 / 37.9<br>(163 / 37.8) | 163 / 37.8<br>(163 / 38.0) |
| `mathri_sqrt1pm1_p2_x8` | (-1, π/2] | 80.2 / 4.5<br>(78.7 / 4.5) | 182 / 21.7<br>(180 / 21.4) | 182 / 21.3<br>(182 / 21.4) | 180 / 21.2<br>(181 / 21.5) |
| | All (log-uniform) | 84.2 / 5.5<br>(84.3 / 5.5) | 186 / 22.2<br>(186 / 22.4) | 187 / 22.3<br>(186 / 22.3) | 186 / 22.4<br>(186 / 22.3) |
| pxfm `f_sqrt1pm1f` | (-1, π/2] | 30.2 / 6.3 | 30.2 / 6.3 | 30.2 / 6.3 | 30.2 / 6.3 |
| | All (log-uniform) | 31.3 / 18.8 | 31.4 / 18.8 | 31.3 / 18.8 | 31.5 / 18.8 |
| `mathri_sqrt1pm1f_p0` | (-1, π/2] | 49.5 / 15.2<br>(49.5 / 15.1) | 132 / 132<br>(133 / 132) | 131 / 132<br>(132 / 132) | 131 / 131<br>(132 / 132) |
| | All (log-uniform) | 48.0 / 13.1<br>(48.0 / 13.3) | 130 / 130<br>(130 / 130) | 129 / 130<br>(130 / 130) | 130 / 130<br>(131 / 130) |
| `mathri_sqrt1pm1f_p0_x4` | (-1, π/2] | 47.8 / 2.9<br>(47.6 / 2.9) | 135 / 34.0<br>(134 / 34.0) | 135 / 33.9<br>(135 / 33.8) | 135 / 33.9<br>(132 / 34.0) |
| | All (log-uniform) | 47.6 / 2.9<br>(47.6 / 2.9) | 135 / 34.0<br>(135 / 34.0) | 135 / 34.0<br>(135 / 34.0) | 135 / 34.0<br>(135 / 34.0) |
| `mathri_sqrt1pm1f_p0_x8` | (-1, π/2] | 73.4 / 2.8<br>(72.9 / 2.8) | 170 / 19.6<br>(170 / 19.6) | 170 / 19.6<br>(168 / 19.6) | 170 / 19.6<br>(168 / 19.4) |
| | All (log-uniform) | 73.0 / 2.8<br>(73.0 / 2.8) | 170 / 19.6<br>(170 / 19.6) | 170 / 19.6<br>(170 / 19.6) | 170 / 19.6<br>(170 / 19.6) |
| `mathri_sqrt1pm1f_p0_x16` | (-1, π/2] | 83.8 / 3.2<br>(83.7 / 3.2) | 194 / 11.5<br>(193 / 11.7) | 193 / 11.6<br>(195 / 11.7) | 195 / 11.5<br>(193 / 11.7) |
| | All (log-uniform) | 83.7 / 3.2<br>(83.6 / 3.2) | 193 / 11.8<br>(195 / 11.8) | 195 / 11.7<br>(195 / 11.6) | 193 / 11.8<br>(194 / 11.7) |

## Programs

### binary32

`Mathri/Special/Exprel/F32/P0/Fn.lean`. Each finds a binary64 value within 2<sup>-26</sup> relatively and rounds it once, on the binary64 `e^x` (`E`), `log(1 + x)` (`L`) and `log x` (`G`) of `mathri_exp_p0`, `mathri_log1p_p0` and `mathri_log_p0` without FMA. No program has an FMA, so each serves both ladders.

    exprel     |x| < 2^-16          1 + x(1/2 + x/6)
               x < -64              -1/x
               otherwise            (E(x) - 1)/x
    log1mexp   -104 < x < -2^-16    L(-E(x))
               -2^-16 ≤ x < 0       G(-x) + x/2
               x ≤ -104             -0
    log1pmx    |x| < 2^-16          x²(x/3 - 1/2)
               otherwise            L(x) - x
    sqrt1pm1                        x/(√(1 + x) + 1)

`log1mexpf_cr` and `_in` (`Mathri/Special/Exprel/F32/CellFn.lean`) run the binary64 `mathri_log1mexp_p3` instead, for `-104 < x < 0`, or take a listed exception by a perfect hash of the word of `x`; from `-104` down the magnitude is below 2<sup>-150</sup> and any tiny value has its rounding. `_cr` rounds the binary64 once, `_in` takes its ends, `[-2^-149, -0]` above `-2^-149`.

The subtractions `E(x) - 1`, `1 - E(x)` and `L(x) - x` cancel up to 19 bits of 53 before the series take over at 2<sup>-16</sup>, which leaves more than binary32 needs.

### binary64

`Mathri/Special/Exprel/F64/Fn.lean`, on the binary64 `e^x` (`E`), `e^x - 1` (`M`), `log(1 + x)` (`L`) and `log x` (`G`), each within one ulp and without FMA. These programs have no FMA either.

    sqrt1pm1   |x| < 2^-60          x/2
               -1 ≤ x ≤ 2^110       x/(√(1 + x) + 1)
               x > 2^110            √x
    exprel     |x| < 2^-60          1
               x < -64              -1/x
               -64 ≤ x ≤ 709        M(x)/x
               x > 709              E(x/2)·(E(x/2)/x)
    log1mexp   x < -40              -E(x)
               -40 ≤ x < -45/64     L(-E(x))
               -45/64 ≤ x ≤ -2^-60  G(-M(x))
               -2^-60 < x < 0       G(-x)

`-45/64` is near `-log 2`, where `e^x = 1/2`: below it `L` takes a small argument, above it `M` loses nothing near `0`.

## Proof

- The kernels against the exact values: `Mathri/Special/Exprel/F32/P0/Err.lean` (`sqQ_spec`, `exQ_spec`), `ErrLog.lean` (`lpQ_spec`, `lmQ_spec`), with the series and the lower bounds of the magnitudes in `Real.lean`.
- `p0_rnd` (`Spec.lean`): a binary64 within 2<sup>-26</sup> of the exact value, rounded, is within one ulp, subnormal results included.
- `0x1.750868p+6` is the last binary32 whose `exprel` is below 2<sup>128</sup>: `exprel_top` and `exprel_ovf`, from two verified bounds of `e^x` (`interval`) and monotonicity.
- `log1mexpf_cr`, `_in`: the binary64 value lies in the cell of the exact one on the 25-bit grid, by the axiom and the kernel's `2^3` ulp, at most 2<sup>-49</sup> relatively (`lmV_cell`, `Mathri/Special/Exprel/F32/Cell.lean`), which gives its rounding (`lm_cr`) and its ends (`lm_in`).
- binary64: the kernels in `Mathri/Special/Exprel/F64/Err.lean` (`exprel`, `log1mexp`) and `ErrSqrt.lean` (`sqrt1pm1`), the ranges put together in `Spec.lean` (`sqD_spec`, `exD_spec`, `lmD_spec`).

## The axiom

`Mathri.TMD.log1mexpf_cell` (`Mathri/Special/Exprel/F32/CR/TMD.lean`): for each of the 1120927743 binary32 `-104 < x < 0`, the cell of the 25-bit grid that holds `-log(1 - e^x)` holds every real within 2<sup>-49</sup> of it, relatively, but for 109 listed inputs, given with their cells. `tools/tmd_log1mexpf_cell.c` decides it with MPFR on every one of them, in 6.5 minutes on 4 CPUs of a cloud machine. `tools/gen_log1mexpf_cr.py` writes the exceptions of the programs from the list.

## Tests

`tests/ext_exprel.c` (`tools/check_ext.py`): the public names against MPFR in the four modes, scalar and SPMD, with and without FMA: 19091448 results in each build, all within the promise (`log1mexpf_cr` and `_in` exact, one ulp for the other binary32 names, 2<sup>2</sup> for `sqrt1pm1` and 2<sup>3</sup> for `exprel` and `log1mexp` in binary64).

`mathri_log1mexpf_cr` and `_in` were also run in round-to-nearest (scalar, with FMA) on every binary32 `-128 < x < 0`, 1124073471 inputs, against long double and MPFR: no wrong result.
