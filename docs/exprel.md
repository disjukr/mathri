# `mathri_exprel_*`, `mathri_log1mexp_*`, `mathri_sqrt1pm1_*`, `mathri_exprelf_*`, `mathri_log1mexpf_*`, `mathri_log1pmxf_*`, `mathri_sqrt1pm1f_*`

    exprel(x)   = (e^x - 1)/x      ±0 → 1, +∞ → +∞, -∞ → +0; x > 0x1.750868p+6 (binary64: 0x1.662dae9df3736p+9) → +∞ (overflow)
    log1mexp(x) = log(1 - e^x)     x < 0; ±0 → -∞ (division by zero), -∞ → -0, x > 0 → NaN (invalid)
    log1pmx(x)  = log(1 + x) - x   x > -1; ±0 → +0, -1 → -∞ (division by zero), +∞ → -∞, x < -1 → NaN (invalid)
    sqrt1pm1(x) = √(1 + x) - 1     x ≥ -1; ±0 → ±0, +∞ → +∞, x < -1 → NaN (invalid)

NaN gives NaN. ISO C has none of the four. They are stated in `Mathri/Special/Exprel/Real.lean`, their promises in `Mathri/Special/Exprel/Promise.lean`.

`_p0` in binary32: within one ulp in round-to-nearest with no axiom. Outside it, `exprelf`, `log1pmxf` and `sqrt1pm1f` run programs in binary64 in the caller's mode (`mathri_<f>_p0_any`), rounded to nearest on their words and within one ulp in every mode; for the others the guard sets round-to-nearest. `log1mexpf` also has `_cr`, correctly rounded in every mode, and `_in`, on the axiom `Mathri.TMD.log1mexpf_cell`. The others have neither: no search of their hardest cases was made. `sqrt1pm1` is exact at thousands of inputs (`x = k² - 1` and more), and `exprel`, `log1pmx` and `sqrt1pm1` lie next to points of the grid near `0`, so a search would need a treatment of its own for each.

In binary64, in round-to-nearest, with no axiom: `sqrt1pm1` from `_p2` on (within 2<sup>2</sup> ulp), `exprel` and `log1mexp` from `_p3` on (within 2<sup>3</sup> ulp). Outside round-to-nearest, `sqrt1pm1` `_p2` runs a program of the caller's mode, within 4 ulp. There is no binary64 `log1pmx`: near `0` it needs a long certified series, since `log(1 + x) - x` cancels up to all 53 bits.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_exprel` | [-π/2, π/2] | 82.0 / 26.3 | 82.0 / 26.2 | 82.0 / 26.1 | 82.0 / 26.1 |
| | All (log-uniform) | 32.8 / 20.9 | 33.2 / 20.7 | 33.2 / 20.7 | 33.4 / 20.6 |
| `mathri_exprel_p3` | [-π/2, π/2] | 76.3 / 23.2<br>(76.3 / 22.9) | 156 / 158<br>(156 / 157) | 156 / 157<br>(155 / 157) | 156 / 157<br>(156 / 157) |
| | All (log-uniform) | 23.2 / 19.8<br>(23.2 / 19.6) | 111 / 111<br>(111 / 111) | 111 / 111<br>(111 / 111) | 111 / 111<br>(111 / 111) |
| `mathri_exprel_p3_x2` | [-π/2, π/2] | 69.8 / 11.9<br>(69.8 / 11.9) | 159 / 81.4<br>(159 / 81.4) | 159 / 81.4<br>(159 / 81.4) | 160 / 81.4<br>(159 / 81.5) |
| | All (log-uniform) | 45.4 / 17.7<br>(45.9 / 17.6) | 130 / 65.2<br>(130 / 65.4) | 130 / 65.2<br>(130 / 65.3) | 130 / 65.2<br>(130 / 65.4) |
| `mathri_exprel_p3_x4` | [-π/2, π/2] | 102 / 11.9<br>(102 / 11.9) | 198 / 49.3<br>(197 / 48.9) | 198 / 49.3<br>(198 / 48.9) | 198 / 49.3<br>(197 / 48.4) |
| | All (log-uniform) | 72.4 / 11.9<br>(72.1 / 11.9) | 168 / 38.8<br>(168 / 38.8) | 168 / 38.9<br>(168 / 38.8) | 168 / 38.9<br>(168 / 38.7) |
| `mathri_exprel_p3_x8` | [-π/2, π/2] | 132 / 12.4<br>(132 / 12.3) | 239 / 28.6<br>(240 / 28.6) | 239 / 28.6<br>(238 / 28.6) | 240 / 28.6<br>(239 / 28.6) |
| | All (log-uniform) | 105 / 10.9<br>(105 / 10.9) | 212 / 25.2<br>(211 / 25.2) | 212 / 25.2<br>(211 / 25.2) | 212 / 25.3<br>(211 / 25.2) |
| GSL `gsl_sf_exprel` | [-π/2, π/2] | 88.8 / 28.3 | 88.8 / 28.0 | 88.7 / 28.1 | 88.8 / 28.0 |
| | All (log-uniform) | 43.4 / 24.8 | 43.8 / 24.8 | 43.7 / 24.8 | 43.6 / 24.7 |
| `mathri_exprelf_p0` | [-π/2, π/2] | 104 / 26.7<br>(104 / 26.8) | 96.2 / 24.3<br>(96.2 / 24.0) | 96.3 / 24.3<br>(96.2 / 24.1) | 96.3 / 24.3<br>(96.0 / 23.9) |
| | All (log-uniform) | 39.0 / 21.3<br>(39.1 / 21.9) | 47.9 / 22.3<br>(48.2 / 21.7) | 47.9 / 22.3<br>(48.2 / 21.7) | 48.0 / 22.3<br>(48.2 / 21.6) |
| `mathri_exprelf_p0_x4` | [-π/2, π/2] | 109 / 14.7<br>(109 / 14.9) | 95.1 / 11.3<br>(95.0 / 11.3) | 95.2 / 11.3<br>(95.2 / 11.3) | 94.7 / 11.3<br>(95.0 / 11.3) |
| | All (log-uniform) | 74.7 / 10.7<br>(74.8 / 10.8) | 90.0 / 14.3<br>(90.2 / 14.3) | 90.8 / 14.4<br>(90.5 / 14.6) | 90.5 / 14.3<br>(90.5 / 14.4) |
| `mathri_exprelf_p0_x8` | [-π/2, π/2] | 169 / 16.0<br>(169 / 16.0) | 153 / 12.0<br>(152 / 12.0) | 153 / 12.0<br>(153 / 12.0) | 152 / 12.0<br>(153 / 12.0) |
| | All (log-uniform) | 139 / 12.1<br>(139 / 12.1) | 172 / 15.6<br>(172 / 15.6) | 172 / 15.6<br>(172 / 15.6) | 172 / 15.6<br>(172 / 15.6) |
| `mathri_exprelf_p0_x16` | [-π/2, π/2] | 276 / 16.1<br>(271 / 15.8) | 229 / 13.3<br>(230 / 13.2) | 229 / 13.2<br>(230 / 13.2) | 230 / 13.1<br>(230 / 13.1) |
| | All (log-uniform) | 242 / 13.8<br>(239 / 13.6) | 280 / 16.0<br>(280 / 16.1) | 281 / 16.0<br>(281 / 16.1) | 281 / 16.0<br>(280 / 16.1) |
| `mathri_log1mexp_p3` | [-π/2, 0) | 155 / 49.9<br>(155 / 50.0) | 239 / 240<br>(240 / 241) | 240 / 241<br>(240 / 241) | 239 / 240<br>(240 / 240) |
| | All (log-uniform) | 48.0 / 25.1<br>(48.0 / 24.9) | 139 / 138<br>(138 / 140) | 139 / 140<br>(139 / 140) | 139 / 140<br>(138 / 140) |
| `mathri_log1mexp_p3_x2` | [-π/2, 0) | 179 / 58.4<br>(180 / 58.3) | 273 / 137<br>(274 / 137) | 272 / 138<br>(274 / 138) | 274 / 138<br>(274 / 138) |
| | All (log-uniform) | 93.1 / 24.6<br>(93.0 / 24.6) | 178 / 89.9<br>(178 / 89.8) | 178 / 89.9<br>(178 / 89.8) | 177 / 89.8<br>(178 / 90.0) |
| `mathri_log1mexp_p3_x4` | [-π/2, 0) | 310 / 60.9<br>(310 / 61.0) | 407 / 99.8<br>(408 / 99.7) | 407 / 99.7<br>(407 / 99.7) | 407 / 99.7<br>(408 / 99.7) |
| | All (log-uniform) | 151 / 24.1<br>(151 / 24.1) | 246 / 59.3<br>(246 / 59.1) | 246 / 59.0<br>(245 / 59.1) | 246 / 59.0<br>(246 / 59.1) |
| `mathri_log1mexp_p3_x8` | [-π/2, 0) | 445 / 52.0<br>(444 / 51.8) | 550 / 67.6<br>(551 / 67.7) | 550 / 67.6<br>(551 / 67.8) | 550 / 67.5<br>(551 / 67.8) |
| | All (log-uniform) | 224 / 24.8<br>(224 / 24.9) | 326 / 39.5<br>(326 / 39.6) | 326 / 39.5<br>(327 / 39.5) | 326 / 39.6<br>(327 / 39.6) |
| `mathri_log1mexpf_cr` | [-π/2, 0) | 167 / 53.8<br>(168 / 53.9) | 279 / 279<br>(278 / 278) | 279 / 280<br>(279 / 279) | 278 / 280<br>(280 / 281) |
| | All (log-uniform) | 72.7 / 36.5<br>(72.9 / 36.4) | 186 / 187<br>(187 / 187) | 187 / 188<br>(187 / 188) | 188 / 189<br>(187 / 189) |
| `mathri_log1mexpf_cr_x4` | [-π/2, 0) | 313 / 66.7<br>(312 / 66.5) | 420 / 107<br>(422 / 107) | 421 / 107<br>(423 / 107) | 423 / 107<br>(425 / 107) |
| | All (log-uniform) | 225 / 45.4<br>(225 / 45.3) | 332 / 84.1<br>(333 / 83.8) | 333 / 84.1<br>(333 / 84.1) | 334 / 84.1<br>(335 / 84.0) |
| `mathri_log1mexpf_cr_x8` | [-π/2, 0) | 495 / 57.0<br>(497 / 57.1) | 611 / 75.0<br>(614 / 75.3) | 611 / 75.1<br>(615 / 75.4) | 621 / 76.2<br>(625 / 76.8) |
| | All (log-uniform) | 418 / 47.9<br>(418 / 47.6) | 533 / 65.7<br>(533 / 65.3) | 534 / 65.5<br>(535 / 65.6) | 544 / 66.5<br>(545 / 66.7) |
| `mathri_log1mexpf_cr_x16` | [-π/2, 0) | 1053 / 64.7<br>(1050 / 64.5) | 1181 / 73.2<br>(1179 / 73.1) | 1179 / 73.2<br>(1181 / 73.2) | 1192 / 73.6<br>(1193 / 73.7) |
| | All (log-uniform) | 961 / 59.0<br>(961 / 59.0) | 1090 / 67.6<br>(1088 / 67.5) | 1088 / 67.6<br>(1091 / 67.7) | 1102 / 68.0<br>(1099 / 68.0) |
| `mathri_log1mexpf_p0` | [-π/2, 0) | 168 / 55.5<br>(168 / 55.5) | 250 / 250<br>(250 / 250) | 250 / 250<br>(250 / 251) | 250 / 250<br>(250 / 250) |
| | All (log-uniform) | 60.8 / 29.4<br>(60.8 / 29.4) | 151 / 153<br>(151 / 152) | 151 / 151<br>(151 / 151) | 151 / 151<br>(151 / 151) |
| `mathri_log1mexpf_p0_x4` | [-π/2, 0) | 193 / 38.4<br>(194 / 38.5) | 280 / 70.9<br>(281 / 70.8) | 281 / 71.0<br>(281 / 70.9) | 281 / 70.9<br>(280 / 70.8) |
| | All (log-uniform) | 190 / 35.7<br>(190 / 35.7) | 270 / 68.2<br>(269 / 68.2) | 270 / 68.3<br>(269 / 68.3) | 270 / 68.2<br>(269 / 68.2) |
| `mathri_log1mexpf_p0_x8` | [-π/2, 0) | 291 / 31.4<br>(291 / 31.4) | 385 / 46.9<br>(385 / 46.8) | 385 / 47.0<br>(385 / 46.9) | 384 / 46.9<br>(385 / 46.9) |
| | All (log-uniform) | 374 / 42.0<br>(374 / 41.9) | 479 / 58.7<br>(479 / 58.9) | 479 / 58.8<br>(479 / 58.9) | 478 / 58.7<br>(478 / 58.7) |
| `mathri_log1mexpf_p0_x16` | [-π/2, 0) | 565 / 34.2<br>(563 / 34.2) | 669 / 41.3<br>(672 / 41.3) | 672 / 41.4<br>(674 / 41.4) | 674 / 41.5<br>(673 / 41.6) |
| | All (log-uniform) | 787 / 48.3<br>(788 / 48.3) | 898 / 55.9<br>(900 / 56.0) | 899 / 55.9<br>(900 / 56.1) | 899 / 55.9<br>(903 / 56.0) |
| GSL `gsl_sf_log1pmx` | (-1, π/2] | 111 / 45.4 | 111 / 44.4 | 111 / 44.9 | 111 / 44.9 |
| | All (log-uniform) | 95.0 / 27.2 | 94.9 / 28.1 | 95.3 / 28.1 | 95.0 / 28.1 |
| pxfm `f_log1pmxf` | (-1, π/2] | 48.2 / 7.7 | 48.3 / 7.7 | 48.3 / 7.7 | 48.3 / 7.7 |
| | All (log-uniform) | 49.2 / 20.4 | 49.2 / 20.2 | 49.0 / 20.1 | 49.0 / 20.1 |
| `mathri_log1pmxf_p0` | (-1, π/2] | 119 / 38.8<br>(119 / 38.9) | 86.8 / 22.4<br>(87.0 / 22.4) | 86.8 / 22.3<br>(87.0 / 22.2) | 86.7 / 22.4<br>(87.0 / 22.3) |
| | All (log-uniform) | 75.6 / 32.2<br>(75.5 / 32.0) | 72.4 / 35.1<br>(72.5 / 35.2) | 72.4 / 35.1<br>(72.4 / 35.0) | 72.5 / 35.1<br>(72.3 / 35.2) |
| `mathri_log1pmxf_p0_x4` | (-1, π/2] | 136 / 23.0<br>(135 / 22.9) | 90.8 / 11.9<br>(90.8 / 11.9) | 90.7 / 11.9<br>(90.4 / 11.9) | 90.7 / 11.9<br>(90.8 / 11.9) |
| | All (log-uniform) | 128 / 21.9<br>(127 / 22.0) | 111 / 18.1<br>(111 / 18.1) | 111 / 18.1<br>(111 / 18.1) | 110 / 18.1<br>(111 / 18.1) |
| `mathri_log1pmxf_p0_x8` | (-1, π/2] | 227 / 22.9<br>(225 / 22.1) | 156 / 12.7<br>(156 / 12.7) | 156 / 12.7<br>(155 / 12.7) | 156 / 12.7<br>(156 / 12.8) |
| | All (log-uniform) | 224 / 21.9<br>(224 / 21.9) | 194 / 17.4<br>(194 / 17.4) | 194 / 17.4<br>(195 / 17.4) | 194 / 17.4<br>(194 / 17.4) |
| `mathri_log1pmxf_p0_x16` | (-1, π/2] | 419 / 25.6<br>(420 / 25.5) | 216 / 11.9<br>(216 / 12.0) | 216 / 11.9<br>(216 / 12.0) | 216 / 11.9<br>(216 / 12.0) |
| | All (log-uniform) | 420 / 25.6<br>(418 / 25.4) | 294 / 16.1<br>(295 / 16.2) | 294 / 16.2<br>(295 / 16.1) | 294 / 16.1<br>(295 / 16.1) |
| pxfm `f_sqrt1pm1` | (-1, π/2] | 47.3 / 9.3 | 47.4 / 9.3 | 47.4 / 9.3 | 47.4 / 9.3 |
| | All (log-uniform) | 23.1 / 13.7 | 23.1 / 13.6 | 23.1 / 13.6 | 23.0 / 13.6 |
| `mathri_sqrt1pm1_p2` | (-1, π/2] | 44.1 / 15.3<br>(44.1 / 15.6) | 72.2 / 14.5<br>(72.2 / 14.6) | 72.2 / 14.6<br>(72.1 / 14.6) | 72.2 / 14.5<br>(72.2 / 14.6) |
| | All (log-uniform) | 26.5 / 18.7<br>(26.5 / 18.6) | 35.7 / 15.8<br>(35.7 / 15.7) | 35.6 / 15.7<br>(35.7 / 15.7) | 35.7 / 15.7<br>(35.6 / 15.8) |
| `mathri_sqrt1pm1_p2_x2` | (-1, π/2] | 40.0 / 4.2<br>(40.1 / 4.1) | 63.3 / 7.5<br>(63.3 / 7.5) | 63.3 / 7.5<br>(63.3 / 7.4) | 63.2 / 7.5<br>(63.4 / 7.5) |
| | All (log-uniform) | 48.4 / 12.8<br>(48.2 / 12.8) | 45.8 / 9.8<br>(45.6 / 9.8) | 45.7 / 9.9<br>(45.6 / 9.8) | 45.9 / 9.8<br>(45.7 / 9.8) |
| `mathri_sqrt1pm1_p2_x4` | (-1, π/2] | 64.9 / 4.1<br>(62.9 / 4.1) | 105 / 8.4<br>(105 / 8.4) | 105 / 8.4<br>(105 / 8.4) | 105 / 8.4<br>(105 / 8.4) |
| | All (log-uniform) | 71.5 / 7.2<br>(71.7 / 7.2) | 91.7 / 8.6<br>(91.5 / 8.6) | 91.7 / 8.6<br>(91.6 / 8.5) | 91.7 / 8.5<br>(91.7 / 8.5) |
| `mathri_sqrt1pm1_p2_x8` | (-1, π/2] | 78.1 / 4.5<br>(78.0 / 4.5) | 118 / 9.1<br>(118 / 9.1) | 118 / 9.1<br>(118 / 9.1) | 118 / 9.1<br>(118 / 9.2) |
| | All (log-uniform) | 85.9 / 5.5<br>(86.5 / 5.5) | 116 / 10.6<br>(116 / 10.6) | 116 / 10.6<br>(116 / 10.6) | 116 / 10.6<br>(116 / 10.6) |
| pxfm `f_sqrt1pm1f` | (-1, π/2] | 30.2 / 6.3 | 30.2 / 6.3 | 30.2 / 6.3 | 30.2 / 6.3 |
| | All (log-uniform) | 31.3 / 18.8 | 31.4 / 18.8 | 31.3 / 18.8 | 31.5 / 18.8 |
| `mathri_sqrt1pm1f_p0` | (-1, π/2] | 49.5 / 14.9<br>(49.5 / 14.8) | 62.9 / 17.9<br>(62.9 / 17.6) | 62.8 / 17.7<br>(63.0 / 17.8) | 62.9 / 17.9<br>(62.9 / 17.9) |
| | All (log-uniform) | 48.0 / 13.3<br>(48.1 / 13.1) | 61.4 / 16.7<br>(61.6 / 16.9) | 61.5 / 16.8<br>(61.5 / 16.8) | 61.5 / 16.8<br>(61.5 / 16.8) |
| `mathri_sqrt1pm1f_p0_x4` | (-1, π/2] | 47.6 / 2.9<br>(47.6 / 2.9) | 61.7 / 5.3<br>(61.5 / 5.3) | 61.6 / 5.3<br>(61.5 / 5.3) | 61.4 / 5.3<br>(61.6 / 5.3) |
| | All (log-uniform) | 47.6 / 2.9<br>(47.6 / 2.9) | 63.4 / 6.0<br>(63.6 / 6.0) | 63.7 / 6.0<br>(63.5 / 6.0) | 63.5 / 6.0<br>(63.5 / 6.0) |
| `mathri_sqrt1pm1f_p0_x8` | (-1, π/2] | 73.0 / 2.8<br>(73.0 / 2.8) | 109 / 5.6<br>(109 / 5.6) | 109 / 5.6<br>(110 / 5.6) | 109 / 5.5<br>(109 / 5.6) |
| | All (log-uniform) | 73.0 / 2.8<br>(73.7 / 2.8) | 113 / 6.2<br>(113 / 6.2) | 113 / 6.2<br>(113 / 6.3) | 113 / 6.2<br>(113 / 6.2) |
| `mathri_sqrt1pm1f_p0_x16` | (-1, π/2] | 83.3 / 3.1<br>(83.5 / 3.2) | 137 / 5.9<br>(136 / 5.8) | 137 / 5.8<br>(137 / 5.8) | 136 / 5.8<br>(137 / 5.9) |
| | All (log-uniform) | 83.5 / 3.1<br>(83.7 / 3.2) | 149 / 6.6<br>(150 / 6.6) | 151 / 6.6<br>(149 / 6.6) | 150 / 6.7<br>(150 / 6.7) |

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
