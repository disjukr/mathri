# `mathri_exprel_*`, `mathri_log1mexp_*`, `mathri_sqrt1pm1_*`, `mathri_exprelf_*`, `mathri_log1mexpf_*`, `mathri_log1pmxf_*`, `mathri_sqrt1pm1f_*`

    exprel(x)   = (e^x - 1)/x      ±0 → 1, +∞ → +∞, -∞ → +0; x > 0x1.750868p+6 (binary64: 0x1.662dae9df3736p+9) → +∞ (overflow)
    log1mexp(x) = log(1 - e^x)     x < 0; ±0 → -∞ (division by zero), -∞ → -0, x > 0 → NaN (invalid)
    log1pmx(x)  = log(1 + x) - x   x > -1; ±0 → +0, -1 → -∞ (division by zero), +∞ → -∞, x < -1 → NaN (invalid)
    sqrt1pm1(x) = √(1 + x) - 1     x ≥ -1; ±0 → ±0, +∞ → +∞, x < -1 → NaN (invalid)

NaN gives NaN. ISO C has none of the four. They are stated in `Mathri/Special/Exprel/Real.lean`, their promises in `Mathri/Special/Exprel/Promise.lean`.

`_p0` in binary32: within one ulp with no axiom. `log1pmxf` runs one program in every mode, in binary64 in the caller's mode, rounded to nearest on its words. Outside round-to-nearest, `exprelf` and `sqrt1pm1f` run such programs too (`mathri_<f>_p0_any`); for `log1mexpf` the guard sets round-to-nearest. `log1mexpf` also has `_cr`, correctly rounded in every mode, and `_in`, on the axiom `Mathri.TMD.log1mexpf_cell`. The others have neither: no search of their hardest cases was made. `sqrt1pm1` is exact at thousands of inputs (`x = k² - 1` and more), and `exprel`, `log1pmx` and `sqrt1pm1` lie next to points of the grid near `0`, so a search would need a treatment of its own for each.

In binary64, in round-to-nearest, with no axiom: `sqrt1pm1` from `_p2` on (within 2<sup>2</sup> ulp), `exprel` and `log1mexp` from `_p3` on (within 2<sup>3</sup> ulp). Outside round-to-nearest, `sqrt1pm1` `_p2` runs a program of the caller's mode, within 4 ulp, and so does `log1mexp` `_p3`, within 2<sup>3</sup> ulp: the steps of its program of round-to-nearest with `exp`, `expm1`, `log` and `log1p` of that mode (`Mathri/Special/Exprel/F64/AnyMode/`). There is no binary64 `log1pmx`: near `0` it needs a long certified series, since `log(1 + x) - x` cancels up to all 53 bits.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_exprel` | [-π/2, π/2] | 82.0 / 26.3 | 82.0 / 26.2 | 82.0 / 26.1 | 82.0 / 26.1 |
| | All (log-uniform) | 32.8 / 20.9 | 33.2 / 20.7 | 33.2 / 20.7 | 33.4 / 20.6 |
| `mathri_exprel_p3` | [-π/2, π/2] | 76.0 / 23.1<br>(76.0 / 22.9) | 156 / 157<br>(156 / 157) | 156 / 157<br>(156 / 156) | 156 / 157<br>(156 / 157) |
| | All (log-uniform) | 23.2 / 19.7<br>(23.3 / 19.9) | 111 / 110<br>(111 / 110) | 111 / 110<br>(111 / 110) | 111 / 110<br>(111 / 110) |
| `mathri_exprel_p3_x2` | [-π/2, π/2] | 67.8 / 11.4<br>(68.0 / 11.4) | 164 / 82.8<br>(161 / 81.0) | 164 / 82.8<br>(161 / 81.0) | 164 / 82.8<br>(161 / 81.0) |
| | All (log-uniform) | 46.0 / 17.6<br>(45.9 / 17.7) | 133 / 67.0<br>(131 / 65.8) | 133 / 67.0<br>(131 / 65.6) | 133 / 66.9<br>(131 / 66.0) |
| `mathri_exprel_p3_x4` | [-π/2, π/2] | 99.5 / 11.1<br>(99.3 / 11.0) | 194 / 46.4<br>(194 / 46.4) | 194 / 46.3<br>(194 / 46.5) | 194 / 46.3<br>(194 / 46.3) |
| | All (log-uniform) | 71.4 / 11.7<br>(71.4 / 11.7) | 169 / 39.0<br>(169 / 39.0) | 169 / 39.0<br>(169 / 39.0) | 169 / 39.0<br>(169 / 38.9) |
| `mathri_exprel_p3_x8` | [-π/2, π/2] | 128 / 10.9<br>(128 / 10.9) | 226 / 27.6<br>(227 / 27.5) | 226 / 27.5<br>(226 / 27.6) | 226 / 27.5<br>(226 / 27.6) |
| | All (log-uniform) | 101 / 9.5<br>(102 / 9.7) | 206 / 24.8<br>(207 / 24.9) | 207 / 24.8<br>(207 / 24.8) | 206 / 24.7<br>(207 / 24.9) |
| GSL `gsl_sf_exprel` | [-π/2, π/2] | 88.8 / 28.3 | 88.8 / 28.0 | 88.7 / 28.1 | 88.8 / 28.0 |
| | All (log-uniform) | 43.4 / 24.8 | 43.8 / 24.8 | 43.7 / 24.8 | 43.6 / 24.7 |
| `mathri_exprelf_p0` | [-π/2, π/2] | 104 / 26.4<br>(104 / 26.4) | 96.2 / 23.0<br>(96.4 / 23.0) | 96.2 / 23.0<br>(96.2 / 23.0) | 96.2 / 23.0<br>(96.3 / 23.0) |
| | All (log-uniform) | 39.0 / 20.3<br>(39.1 / 20.2) | 48.1 / 21.0<br>(48.1 / 21.2) | 48.0 / 21.0<br>(48.0 / 21.2) | 48.0 / 21.0<br>(48.1 / 21.2) |
| `mathri_exprelf_p0_x4` | [-π/2, π/2] | 109 / 14.4<br>(109 / 14.4) | 95.1 / 11.3<br>(95.2 / 11.3) | 94.9 / 11.3<br>(95.3 / 11.3) | 95.3 / 11.3<br>(95.1 / 11.3) |
| | All (log-uniform) | 72.9 / 10.6<br>(73.0 / 10.7) | 90.0 / 14.4<br>(90.0 / 14.3) | 89.8 / 14.4<br>(90.1 / 14.4) | 89.7 / 14.3<br>(90.2 / 14.5) |
| `mathri_exprelf_p0_x8` | [-π/2, π/2] | 163 / 14.0<br>(163 / 14.0) | 158 / 11.1<br>(158 / 11.1) | 159 / 11.1<br>(159 / 11.1) | 158 / 11.1<br>(159 / 11.1) |
| | All (log-uniform) | 134 / 11.3<br>(133 / 11.2) | 168 / 14.5<br>(167 / 14.6) | 167 / 14.5<br>(168 / 14.4) | 168 / 14.5<br>(167 / 14.4) |
| `mathri_exprelf_p0_x16` | [-π/2, π/2] | 253 / 14.6<br>(253 / 14.5) | 214 / 12.1<br>(218 / 12.1) | 214 / 12.1<br>(217 / 12.1) | 214 / 12.0<br>(217 / 12.1) |
| | All (log-uniform) | 222 / 12.4<br>(222 / 12.4) | 275 / 15.3<br>(274 / 15.5) | 274 / 15.2<br>(275 / 15.5) | 275 / 15.3<br>(274 / 15.5) |
| `mathri_log1mexp_p3` | [-π/2, 0) | 155 / 49.6<br>(155 / 49.6) | 241 / 241<br>(241 / 241) | 241 / 241<br>(242 / 241) | 241 / 241<br>(241 / 241) |
| | All (log-uniform) | 47.0 / 24.9<br>(47.4 / 25.3) | 140 / 140<br>(140 / 140) | 140 / 140<br>(140 / 140) | 140 / 140<br>(140 / 140) |
| `mathri_log1mexp_p3_x2` | [-π/2, 0) | 181 / 58.9<br>(181 / 59.0) | 277 / 139<br>(277 / 139) | 277 / 139<br>(277 / 139) | 276 / 138<br>(276 / 139) |
| | All (log-uniform) | 93.2 / 24.7<br>(93.0 / 24.8) | 180 / 90.2<br>(180 / 90.1) | 180 / 90.1<br>(180 / 90.1) | 178 / 89.8<br>(180 / 90.4) |
| `mathri_log1mexp_p3_x4` | [-π/2, 0) | 291 / 57.9<br>(291 / 57.8) | 384 / 93.5<br>(384 / 93.6) | 384 / 93.4<br>(384 / 93.6) | 384 / 93.4<br>(384 / 93.5) |
| | All (log-uniform) | 142 / 23.3<br>(142 / 23.3) | 237 / 56.7<br>(237 / 56.8) | 237 / 56.8<br>(237 / 56.8) | 236 / 56.8<br>(237 / 56.9) |
| `mathri_log1mexp_p3_x8` | [-π/2, 0) | 439 / 50.3<br>(440 / 50.3) | 540 / 66.9<br>(539 / 66.6) | 540 / 66.9<br>(539 / 66.7) | 541 / 66.9<br>(539 / 66.6) |
| | All (log-uniform) | 223 / 23.9<br>(226 / 24.3) | 322 / 39.4<br>(326 / 39.9) | 322 / 39.4<br>(326 / 39.8) | 323 / 39.5<br>(326 / 39.9) |
| `mathri_log1mexpf_cr` | [-π/2, 0) | 169 / 53.6<br>(169 / 53.7) | 281 / 281<br>(281 / 281) | 282 / 282<br>(282 / 283) | 282 / 283<br>(282 / 284) |
| | All (log-uniform) | 72.3 / 36.4<br>(73.2 / 36.1) | 187 / 187<br>(187 / 188) | 188 / 188<br>(188 / 188) | 188 / 189<br>(188 / 190) |
| `mathri_log1mexpf_cr_x4` | [-π/2, 0) | 309 / 64.6<br>(308 / 64.4) | 417 / 105<br>(414 / 105) | 418 / 105<br>(416 / 105) | 416 / 105<br>(417 / 105) |
| | All (log-uniform) | 223 / 44.2<br>(223 / 44.3) | 332 / 83.9<br>(331 / 83.5) | 332 / 83.8<br>(331 / 83.5) | 331 / 83.7<br>(332 / 83.6) |
| `mathri_log1mexpf_cr_x8` | [-π/2, 0) | 491 / 55.7<br>(493 / 55.8) | 610 / 75.9<br>(613 / 76.0) | 612 / 75.7<br>(618 / 76.1) | 622 / 77.0<br>(629 / 77.1) |
| | All (log-uniform) | 429 / 47.7<br>(427 / 47.6) | 541 / 67.1<br>(542 / 66.9) | 543 / 67.1<br>(543 / 67.0) | 553 / 68.2<br>(553 / 68.3) |
| `mathri_log1mexpf_cr_x16` | [-π/2, 0) | 972 / 59.2<br>(978 / 59.5) | 1102 / 68.4<br>(1104 / 68.5) | 1102 / 68.2<br>(1108 / 68.6) | 1114 / 68.8<br>(1118 / 69.2) |
| | All (log-uniform) | 906 / 55.1<br>(897 / 54.6) | 1041 / 64.5<br>(1030 / 63.6) | 1040 / 64.5<br>(1030 / 63.8) | 1052 / 65.1<br>(1040 / 64.3) |
| `mathri_log1mexpf_p0` | [-π/2, 0) | 168 / 55.4<br>(168 / 55.3) | 251 / 253<br>(249 / 252) | 251 / 253<br>(249 / 252) | 251 / 253<br>(249 / 252) |
| | All (log-uniform) | 60.7 / 29.3<br>(60.3 / 29.2) | 152 / 152<br>(152 / 152) | 152 / 152<br>(152 / 152) | 152 / 152<br>(152 / 152) |
| `mathri_log1mexpf_p0_x4` | [-π/2, 0) | 193 / 38.1<br>(192 / 38.0) | 286 / 72.5<br>(284 / 72.2) | 285 / 72.5<br>(284 / 72.3) | 284 / 72.2<br>(284 / 72.1) |
| | All (log-uniform) | 193 / 35.9<br>(193 / 35.6) | 276 / 69.9<br>(275 / 69.7) | 275 / 69.9<br>(275 / 69.7) | 274 / 69.3<br>(275 / 69.7) |
| `mathri_log1mexpf_p0_x8` | [-π/2, 0) | 286 / 30.9<br>(286 / 30.9) | 380 / 46.3<br>(379 / 46.2) | 380 / 46.3<br>(379 / 46.2) | 380 / 46.2<br>(379 / 46.1) |
| | All (log-uniform) | 364 / 40.4<br>(364 / 40.4) | 470 / 57.8<br>(468 / 57.5) | 470 / 58.0<br>(468 / 57.5) | 469 / 57.8<br>(468 / 57.7) |
| `mathri_log1mexpf_p0_x16` | [-π/2, 0) | 521 / 31.2<br>(522 / 31.4) | 627 / 38.5<br>(624 / 38.4) | 623 / 38.4<br>(625 / 38.4) | 626 / 38.4<br>(625 / 38.4) |
| | All (log-uniform) | 763 / 46.5<br>(763 / 46.4) | 874 / 54.1<br>(875 / 54.1) | 873 / 54.1<br>(875 / 54.1) | 872 / 54.0<br>(875 / 54.1) |
| GSL `gsl_sf_log1pmx` | (-1, π/2] | 111 / 45.4 | 111 / 44.4 | 111 / 44.9 | 111 / 44.9 |
| | All (log-uniform) | 95.0 / 27.2 | 94.9 / 28.1 | 95.3 / 28.1 | 95.0 / 28.1 |
| pxfm `f_log1pmxf` | (-1, π/2] | 48.2 / 7.7 | 48.3 / 7.7 | 48.3 / 7.7 | 48.3 / 7.7 |
| | All (log-uniform) | 49.2 / 20.4 | 49.2 / 20.2 | 49.0 / 20.1 | 49.0 / 20.1 |
| `mathri_log1pmxf_p0` | (-1, π/2] | 120 / 38.5<br>(120 / 38.5) | 86.5 / 21.9<br>(86.5 / 21.8) | 86.5 / 21.9<br>(86.6 / 21.9) | 86.4 / 21.9<br>(86.5 / 21.9) |
| | All (log-uniform) | 75.5 / 31.5<br>(75.5 / 31.5) | 73.2 / 34.7<br>(73.2 / 34.6) | 73.2 / 34.6<br>(73.3 / 34.6) | 73.3 / 34.7<br>(73.2 / 34.6) |
| `mathri_log1pmxf_p0_x4` | (-1, π/2] | 132 / 22.6<br>(132 / 22.6) | 87.3 / 11.4<br>(87.7 / 11.4) | 87.8 / 11.4<br>(87.7 / 11.4) | 87.6 / 11.4<br>(87.8 / 11.4) |
| | All (log-uniform) | 124 / 21.6<br>(124 / 21.6) | 108 / 17.9<br>(109 / 17.9) | 108 / 17.9<br>(109 / 17.9) | 109 / 17.9<br>(109 / 17.8) |
| `mathri_log1pmxf_p0_x8` | (-1, π/2] | 216 / 21.4<br>(215 / 21.4) | 146 / 11.2<br>(145 / 11.2) | 145 / 11.2<br>(145 / 11.1) | 145 / 11.2<br>(146 / 11.2) |
| | All (log-uniform) | 214 / 21.2<br>(214 / 21.1) | 182 / 16.2<br>(182 / 16.2) | 182 / 16.2<br>(182 / 16.2) | 182 / 16.3<br>(183 / 16.2) |
| `mathri_log1pmxf_p0_x16` | (-1, π/2] | 384 / 22.8<br>(389 / 23.1) | 213 / 11.1<br>(213 / 11.1) | 213 / 11.1<br>(213 / 11.1) | 213 / 11.1<br>(212 / 11.0) |
| | All (log-uniform) | 383 / 22.9<br>(389 / 23.0) | 289 / 15.9<br>(288 / 15.9) | 289 / 15.8<br>(289 / 15.6) | 289 / 15.8<br>(287 / 15.7) |
| pxfm `f_sqrt1pm1` | (-1, π/2] | 47.3 / 9.3 | 47.4 / 9.3 | 47.4 / 9.3 | 47.4 / 9.3 |
| | All (log-uniform) | 23.1 / 13.7 | 23.1 / 13.6 | 23.1 / 13.6 | 23.0 / 13.6 |
| `mathri_sqrt1pm1_p2` | (-1, π/2] | 44.0 / 15.7<br>(43.9 / 15.8) | 72.2 / 14.5<br>(72.2 / 14.6) | 72.1 / 14.6<br>(72.2 / 14.5) | 72.2 / 14.5<br>(72.2 / 14.5) |
| | All (log-uniform) | 26.5 / 18.6<br>(26.4 / 18.4) | 35.9 / 16.5<br>(35.6 / 15.2) | 35.9 / 16.6<br>(35.6 / 15.1) | 35.8 / 16.5<br>(35.7 / 15.1) |
| `mathri_sqrt1pm1_p2_x2` | (-1, π/2] | 40.0 / 4.2<br>(40.0 / 4.2) | 63.3 / 7.5<br>(63.2 / 7.5) | 63.3 / 7.5<br>(63.3 / 7.5) | 63.3 / 7.5<br>(63.3 / 7.5) |
| | All (log-uniform) | 48.4 / 12.7<br>(48.3 / 12.8) | 45.6 / 9.8<br>(45.6 / 9.8) | 45.6 / 9.8<br>(45.6 / 9.8) | 45.7 / 9.8<br>(45.7 / 9.7) |
| `mathri_sqrt1pm1_p2_x4` | (-1, π/2] | 64.8 / 4.1<br>(64.9 / 4.1) | 106 / 8.1<br>(106 / 8.2) | 106 / 8.1<br>(106 / 8.1) | 106 / 8.1<br>(106 / 8.2) |
| | All (log-uniform) | 71.3 / 7.1<br>(71.1 / 7.0) | 91.3 / 8.3<br>(91.2 / 8.3) | 91.3 / 8.3<br>(91.4 / 8.3) | 91.3 / 8.3<br>(91.4 / 8.3) |
| `mathri_sqrt1pm1_p2_x8` | (-1, π/2] | 74.1 / 4.1<br>(75.0 / 4.0) | 114 / 8.1<br>(114 / 8.1) | 114 / 8.1<br>(115 / 8.1) | 114 / 8.1<br>(114 / 8.1) |
| | All (log-uniform) | 83.8 / 4.8<br>(84.5 / 4.8) | 123 / 10.0<br>(123 / 10.0) | 124 / 10.0<br>(123 / 10.0) | 123 / 10.0<br>(123 / 10.0) |
| pxfm `f_sqrt1pm1f` | (-1, π/2] | 30.2 / 6.3 | 30.2 / 6.3 | 30.2 / 6.3 | 30.2 / 6.3 |
| | All (log-uniform) | 31.3 / 18.8 | 31.4 / 18.8 | 31.3 / 18.8 | 31.5 / 18.8 |
| `mathri_sqrt1pm1f_p0` | (-1, π/2] | 49.6 / 15.1<br>(49.7 / 15.0) | 62.6 / 18.0<br>(62.8 / 17.8) | 62.7 / 17.8<br>(62.7 / 17.7) | 62.7 / 17.2<br>(62.7 / 17.8) |
| | All (log-uniform) | 48.0 / 13.2<br>(48.1 / 13.1) | 61.4 / 16.9<br>(61.4 / 16.5) | 61.4 / 16.7<br>(61.3 / 16.5) | 61.6 / 16.1<br>(61.3 / 16.5) |
| `mathri_sqrt1pm1f_p0_x4` | (-1, π/2] | 47.8 / 2.9<br>(47.7 / 2.9) | 61.0 / 5.3<br>(62.4 / 5.3) | 61.0 / 5.3<br>(62.5 / 5.3) | 61.1 / 5.3<br>(62.0 / 5.3) |
| | All (log-uniform) | 47.6 / 2.9<br>(47.6 / 2.9) | 63.2 / 6.1<br>(64.8 / 6.1) | 63.2 / 6.1<br>(64.7 / 6.1) | 63.1 / 6.0<br>(64.7 / 6.1) |
| `mathri_sqrt1pm1f_p0_x8` | (-1, π/2] | 73.9 / 2.8<br>(73.8 / 2.8) | 116 / 5.5<br>(118 / 5.5) | 116 / 5.5<br>(118 / 5.5) | 115 / 5.5<br>(118 / 5.5) |
| | All (log-uniform) | 73.8 / 2.8<br>(73.8 / 2.7) | 119 / 6.2<br>(122 / 6.2) | 120 / 6.3<br>(122 / 6.2) | 120 / 6.3<br>(122 / 6.2) |
| `mathri_sqrt1pm1f_p0_x16` | (-1, π/2] | 86.3 / 2.8<br>(86.3 / 2.8) | 159 / 5.8<br>(151 / 5.5) | 160 / 5.8<br>(151 / 5.5) | 160 / 5.8<br>(151 / 5.5) |
| | All (log-uniform) | 86.2 / 2.8<br>(86.3 / 2.8) | 165 / 6.6<br>(157 / 6.2) | 166 / 6.6<br>(157 / 6.2) | 166 / 6.6<br>(158 / 6.3) |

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
