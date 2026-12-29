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
| `mathri_exprel_p3` | [-π/2, π/2] | 76.4 / 23.4<br>(76.3 / 23.3) | 156 / 158<br>(156 / 158) | 157 / 158<br>(156 / 158) | 154 / 157<br>(156 / 158) |
| | All (log-uniform) | 23.1 / 19.6<br>(23.2 / 19.7) | 111 / 111<br>(111 / 111) | 111 / 111<br>(111 / 111) | 111 / 111<br>(111 / 111) |
| `mathri_exprel_p3_x2` | [-π/2, π/2] | 68.0 / 11.4<br>(68.1 / 11.4) | 160 / 80.9<br>(160 / 81.0) | 160 / 80.9<br>(160 / 81.0) | 160 / 80.9<br>(159 / 80.8) |
| | All (log-uniform) | 46.1 / 17.6<br>(46.1 / 17.7) | 130 / 65.3<br>(130 / 65.5) | 130 / 65.3<br>(130 / 65.3) | 130 / 65.4<br>(130 / 65.4) |
| `mathri_exprel_p3_x4` | [-π/2, π/2] | 98.8 / 11.4<br>(98.6 / 11.5) | 194 / 46.7<br>(195 / 47.2) | 194 / 46.6<br>(195 / 47.0) | 194 / 46.5<br>(195 / 47.3) |
| | All (log-uniform) | 72.6 / 11.9<br>(72.3 / 11.9) | 168 / 39.1<br>(169 / 39.2) | 168 / 39.0<br>(169 / 39.1) | 168 / 39.0<br>(168 / 38.8) |
| `mathri_exprel_p3_x8` | [-π/2, π/2] | 128 / 11.8<br>(129 / 11.9) | 238 / 29.5<br>(238 / 29.4) | 238 / 29.6<br>(238 / 29.5) | 238 / 29.5<br>(238 / 29.5) |
| | All (log-uniform) | 102 / 10.5<br>(102 / 10.5) | 209 / 25.6<br>(210 / 25.8) | 209 / 25.8<br>(210 / 25.8) | 209 / 25.7<br>(209 / 25.8) |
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
| `mathri_log1mexp_p3` | [-π/2, 0) | 155 / 50.0<br>(155 / 49.9) | 240 / 241<br>(240 / 241) | 238 / 241<br>(239 / 241) | 240 / 241<br>(239 / 241) |
| | All (log-uniform) | 48.1 / 25.0<br>(47.8 / 25.1) | 139 / 140<br>(139 / 137) | 139 / 139<br>(139 / 139) | 139 / 139<br>(139 / 139) |
| `mathri_log1mexp_p3_x2` | [-π/2, 0) | 181 / 59.0<br>(181 / 58.9) | 275 / 138<br>(276 / 138) | 276 / 139<br>(275 / 138) | 275 / 139<br>(275 / 138) |
| | All (log-uniform) | 93.1 / 24.8<br>(93.4 / 24.8) | 178 / 89.5<br>(178 / 90.6) | 178 / 89.5<br>(178 / 90.6) | 178 / 89.5<br>(178 / 90.2) |
| `mathri_log1mexp_p3_x4` | [-π/2, 0) | 302 / 61.3<br>(302 / 61.2) | 402 / 97.8<br>(402 / 98.2) | 403 / 98.0<br>(402 / 98.1) | 402 / 98.1<br>(402 / 97.8) |
| | All (log-uniform) | 144 / 23.8<br>(144 / 23.8) | 247 / 59.3<br>(247 / 59.4) | 247 / 59.5<br>(247 / 59.2) | 248 / 59.3<br>(247 / 59.6) |
| `mathri_log1mexp_p3_x8` | [-π/2, 0) | 442 / 51.8<br>(442 / 51.6) | 543 / 66.7<br>(543 / 66.9) | 543 / 66.8<br>(544 / 66.9) | 542 / 66.7<br>(544 / 66.9) |
| | All (log-uniform) | 223 / 24.7<br>(223 / 24.8) | 325 / 39.5<br>(326 / 39.5) | 325 / 39.4<br>(325 / 39.4) | 324 / 39.3<br>(326 / 39.5) |
| `mathri_log1mexpf_cr` | [-π/2, 0) | 169 / 54.0<br>(168 / 54.1) | 281 / 282<br>(281 / 281) | 282 / 283<br>(281 / 282) | 283 / 284<br>(281 / 282) |
| | All (log-uniform) | 72.6 / 36.5<br>(72.4 / 36.8) | 188 / 188<br>(187 / 187) | 188 / 189<br>(188 / 188) | 189 / 190<br>(188 / 190) |
| `mathri_log1mexpf_cr_x4` | [-π/2, 0) | 314 / 66.8<br>(312 / 66.4) | 420 / 106<br>(420 / 106) | 420 / 106<br>(420 / 106) | 422 / 106<br>(423 / 106) |
| | All (log-uniform) | 225 / 45.6<br>(227 / 45.7) | 333 / 84.2<br>(334 / 84.0) | 334 / 84.3<br>(334 / 84.3) | 335 / 84.1<br>(335 / 84.3) |
| `mathri_log1mexpf_cr_x8` | [-π/2, 0) | 492 / 56.6<br>(490 / 56.4) | 613 / 75.5<br>(609 / 75.0) | 612 / 75.4<br>(610 / 74.9) | 623 / 76.6<br>(619 / 76.0) |
| | All (log-uniform) | 417 / 47.6<br>(415 / 47.4) | 533 / 65.8<br>(533 / 65.8) | 535 / 65.5<br>(533 / 65.5) | 544 / 66.5<br>(544 / 66.6) |
| `mathri_log1mexpf_cr_x16` | [-π/2, 0) | 1045 / 64.2<br>(1041 / 63.8) | 1177 / 72.4<br>(1175 / 72.9) | 1174 / 72.7<br>(1180 / 73.0) | 1185 / 73.3<br>(1188 / 73.5) |
| | All (log-uniform) | 967 / 59.0<br>(966 / 59.5) | 1096 / 67.8<br>(1094 / 68.0) | 1099 / 68.1<br>(1094 / 67.8) | 1107 / 68.5<br>(1104 / 68.4) |
| `mathri_log1mexpf_p0` | [-π/2, 0) | 168 / 55.4<br>(168 / 55.4) | 251 / 252<br>(250 / 252) | 250 / 253<br>(250 / 252) | 251 / 253<br>(250 / 253) |
| | All (log-uniform) | 60.8 / 29.5<br>(61.0 / 29.6) | 152 / 154<br>(152 / 154) | 152 / 154<br>(151 / 154) | 152 / 154<br>(151 / 154) |
| `mathri_log1mexpf_p0_x4` | [-π/2, 0) | 198 / 39.1<br>(198 / 39.2) | 288 / 72.5<br>(287 / 72.4) | 288 / 72.4<br>(287 / 72.4) | 288 / 72.5<br>(287 / 72.5) |
| | All (log-uniform) | 193 / 36.4<br>(193 / 36.2) | 274 / 69.2<br>(273 / 69.1) | 274 / 69.3<br>(273 / 69.1) | 274 / 69.3<br>(273 / 69.2) |
| `mathri_log1mexpf_p0_x8` | [-π/2, 0) | 295 / 32.3<br>(294 / 32.3) | 393 / 47.8<br>(392 / 47.7) | 393 / 47.9<br>(392 / 47.8) | 393 / 47.9<br>(392 / 47.8) |
| | All (log-uniform) | 380 / 42.6<br>(380 / 42.5) | 486 / 59.9<br>(485 / 59.9) | 486 / 60.0<br>(487 / 60.0) | 486 / 59.9<br>(486 / 59.8) |
| `mathri_log1mexpf_p0_x16` | [-π/2, 0) | 557 / 33.8<br>(555 / 33.9) | 665 / 40.8<br>(662 / 40.8) | 661 / 40.7<br>(664 / 40.9) | 664 / 40.9<br>(660 / 40.8) |
| | All (log-uniform) | 788 / 48.4<br>(791 / 48.4) | 898 / 55.8<br>(900 / 56.0) | 899 / 55.8<br>(899 / 56.0) | 898 / 55.8<br>(900 / 56.0) |
| GSL `gsl_sf_log1pmx` | (-1, π/2] | 111 / 45.4 | 111 / 44.4 | 111 / 44.9 | 111 / 44.9 |
| | All (log-uniform) | 95.0 / 27.2 | 94.9 / 28.1 | 95.3 / 28.1 | 95.0 / 28.1 |
| pxfm `f_log1pmxf` | (-1, π/2] | 48.2 / 7.7 | 48.3 / 7.7 | 48.3 / 7.7 | 48.3 / 7.7 |
| | All (log-uniform) | 49.2 / 20.4 | 49.2 / 20.2 | 49.0 / 20.1 | 49.0 / 20.1 |
| `mathri_log1pmxf_p0` | (-1, π/2] | 120 / 39.0<br>(120 / 39.0) | 86.4 / 22.3<br>(86.4 / 22.4) | 86.5 / 22.2<br>(86.3 / 22.2) | 86.4 / 22.2<br>(86.4 / 22.2) |
| | All (log-uniform) | 75.5 / 32.1<br>(75.8 / 32.1) | 73.1 / 35.2<br>(73.2 / 35.3) | 73.2 / 35.3<br>(73.3 / 35.2) | 73.3 / 35.1<br>(73.0 / 35.3) |
| `mathri_log1pmxf_p0_x4` | (-1, π/2] | 137 / 23.4<br>(137 / 23.6) | 88.1 / 11.7<br>(88.3 / 11.7) | 88.3 / 11.7<br>(88.0 / 11.7) | 88.3 / 11.7<br>(88.1 / 11.8) |
| | All (log-uniform) | 128 / 22.5<br>(128 / 22.4) | 109 / 18.1<br>(109 / 18.1) | 109 / 18.0<br>(110 / 18.0) | 110 / 18.1<br>(109 / 18.0) |
| `mathri_log1pmxf_p0_x8` | (-1, π/2] | 226 / 22.0<br>(226 / 22.0) | 155 / 12.7<br>(157 / 12.8) | 156 / 12.8<br>(157 / 12.9) | 156 / 12.8<br>(158 / 12.9) |
| | All (log-uniform) | 224 / 21.9<br>(224 / 21.9) | 193 / 17.3<br>(195 / 17.4) | 194 / 17.2<br>(194 / 17.3) | 194 / 17.3<br>(194 / 17.3) |
| `mathri_log1pmxf_p0_x16` | (-1, π/2] | 412 / 25.0<br>(411 / 25.1) | 219 / 11.8<br>(219 / 11.8) | 219 / 11.8<br>(219 / 11.8) | 219 / 11.8<br>(219 / 11.8) |
| | All (log-uniform) | 413 / 25.0<br>(412 / 25.1) | 296 / 16.5<br>(296 / 16.6) | 295 / 16.6<br>(295 / 16.5) | 295 / 16.6<br>(295 / 16.6) |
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
