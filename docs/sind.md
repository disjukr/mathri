# `mathri_sind_*`, `mathri_cosd_*`, `mathri_tand_*`: binary64 sine, cosine and tangent of degrees

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `cosdg` | [-90, 90] | 120 / 58.9 | 120 / 56.9 | 120 / 56.8 | 120 / 56.7 |
| | All (log-uniform) | 62.1 / 39.1 | 62.0 / 37.4 | 62.3 / 37.1 | 62.1 / 37.1 |
| `mathri_cosd_p0` | [-90, 90] | 99.0 / 15.6<br>(124 / 25.9) | 177 / 177<br>(205 / 207) | 177 / 177<br>(206 / 207) | 177 / 177<br>(205 / 207) |
| | All (log-uniform) | 57.6 / 21.2<br>(68.2 / 23.7) | 148 / 147<br>(163 / 162) | 148 / 147<br>(163 / 162) | 148 / 147<br>(163 / 162) |
| `mathri_cosd_p0_x2` | [-90, 90] | 130 / 20.9<br>(135 / 25.7) | 214 / 109<br>(217 / 110) | 214 / 109<br>(217 / 110) | 214 / 108<br>(217 / 110) |
| | All (log-uniform) | 118 / 21.8<br>(122 / 24.9) | 202 / 102<br>(204 / 104) | 202 / 102<br>(204 / 104) | 202 / 102<br>(204 / 104) |
| `mathri_cosd_p0_x4` | [-90, 90] | 158 / 19.8<br>(167 / 23.0) | 253 / 61.0<br>(262 / 63.9) | 253 / 61.2<br>(262 / 63.9) | 251 / 61.0<br>(262 / 63.9) |
| | All (log-uniform) | 156 / 19.7<br>(164 / 22.8) | 251 / 60.6<br>(257 / 63.1) | 250 / 60.8<br>(257 / 63.0) | 251 / 60.6<br>(257 / 62.6) |
| `mathri_cosd_p0_x8` | [-90, 90] | 183 / 17.6<br>(200 / 20.7) | 284 / 34.5<br>(301 / 36.7) | 283 / 34.5<br>(301 / 36.6) | 283 / 34.5<br>(299 / 36.6) |
| | All (log-uniform) | 182 / 17.5<br>(199 / 20.7) | 285 / 34.3<br>(300 / 36.7) | 284 / 34.2<br>(300 / 36.5) | 285 / 34.4<br>(300 / 36.6) |
| Cephes `sindg` | [-90, 90] | 120 / 59.2 | 120 / 59.3 | 119 / 59.3 | 120 / 57.8 |
| | All (log-uniform) | 63.7 / 38.8 | 63.5 / 37.8 | 63.1 / 38.0 | 63.3 / 38.0 |
| `mathri_sind_p0` | [-90, 90] | 99.8 / 16.1<br>(126 / 26.5) | 180 / 181<br>(209 / 208) | 180 / 181<br>(209 / 212) | 180 / 181<br>(209 / 211) |
| | All (log-uniform) | 71.3 / 21.4<br>(82.7 / 24.0) | 151 / 151<br>(165 / 166) | 151 / 151<br>(165 / 166) | 151 / 152<br>(165 / 167) |
| `mathri_sind_p0_x2` | [-90, 90] | 127 / 20.8<br>(135 / 25.8) | 210 / 107<br>(216 / 110) | 211 / 107<br>(216 / 110) | 210 / 107<br>(216 / 110) |
| | All (log-uniform) | 118 / 21.8<br>(123 / 24.9) | 200 / 100<br>(205 / 103) | 200 / 100<br>(204 / 103) | 200 / 101<br>(204 / 103) |
| `mathri_sind_p0_x4` | [-90, 90] | 163 / 20.2<br>(167 / 23.1) | 263 / 62.6<br>(258 / 63.2) | 263 / 63.0<br>(259 / 63.3) | 263 / 62.6<br>(257 / 63.0) |
| | All (log-uniform) | 162 / 20.4<br>(164 / 23.0) | 267 / 63.7<br>(256 / 63.0) | 266 / 63.6<br>(256 / 62.9) | 266 / 63.8<br>(257 / 62.9) |
| `mathri_sind_p0_x8` | [-90, 90] | 182 / 17.5<br>(200 / 20.5) | 283 / 34.2<br>(298 / 36.3) | 282 / 34.2<br>(298 / 36.1) | 282 / 34.0<br>(298 / 36.1) |
| | All (log-uniform) | 182 / 17.7<br>(200 / 20.6) | 281 / 34.0<br>(303 / 36.7) | 282 / 34.1<br>(302 / 36.6) | 282 / 34.1<br>(302 / 36.8) |
| Cephes `tandg` | [-90, 90] | 128 / 60.8 | 129 / 60.2 | 129 / 59.9 | 128 / 60.4 |
| | All (log-uniform) | 53.2 / 36.6 | 52.2 / 35.8 | 53.4 / 35.8 | 52.9 / 35.6 |
| `mathri_tand_p0` | [-90, 90] | 133 / 43.2<br>(159 / 41.5) | 215 / 219<br>(246 / 245) | 214 / 218<br>(244 / 245) | 215 / 218<br>(246 / 245) |
| | All (log-uniform) | 84.4 / 31.3<br>(98.2 / 29.6) | 167 / 169<br>(182 / 184) | 168 / 169<br>(182 / 184) | 168 / 169<br>(182 / 184) |
| `mathri_tand_p0_x2` | [-90, 90] | 165 / 40.0<br>(160 / 35.4) | 244 / 125<br>(243 / 126) | 244 / 125<br>(243 / 126) | 244 / 125<br>(243 / 126) |
| | All (log-uniform) | 145 / 36.4<br>(142 / 32.9) | 229 / 116<br>(227 / 116) | 228 / 116<br>(227 / 115) | 229 / 116<br>(227 / 115) |
| `mathri_tand_p0_x4` | [-90, 90] | 219 / 37.2<br>(205 / 33.0) | 316 / 76.1<br>(296 / 72.3) | 317 / 76.3<br>(298 / 72.4) | 317 / 76.0<br>(297 / 72.4) |
| | All (log-uniform) | 215 / 36.9<br>(200 / 32.7) | 316 / 75.3<br>(295 / 71.3) | 316 / 76.1<br>(294 / 70.9) | 315 / 76.0<br>(295 / 71.2) |
| `mathri_tand_p0_x8` | [-90, 90] | 288 / 31.3<br>(262 / 27.4) | 407 / 49.0<br>(369 / 45.2) | 405 / 49.1<br>(368 / 45.1) | 406 / 49.1<br>(369 / 45.2) |
| | All (log-uniform) | 289 / 31.4<br>(262 / 27.5) | 403 / 49.0<br>(368 / 45.0) | 403 / 49.1<br>(368 / 45.0) | 403 / 49.0<br>(368 / 44.9) |

## What is promised

`sind(x) = sin(πx/180)`, `cosd(x) = cos(πx/180)` and `tand(x) = tan(πx/180)`, faithful (`p0`: within 1 ulp) for every finite `x`, with no axiom. The reduction modulo 360 is exact at every exponent. The zeros and poles are those of [`sindf`](sindf.md), and so are the statements (`Mathri.Special.Deg.SinDSpec64`, `CosDSpec64`, `TanDSpec64` in [`Mathri/Special/Deg/Spec.lean`](../Mathri/Special/Deg/Spec.lean)). At the multiples of 90 the result is exact. At the other rational values (`sind(30)`, `tand(45)`) the theorems promise 1 ulp; the tests find the exact value.

There is no `cr` and no `in`: no search of the hardest cases of these functions exists.

## Programs

As those of [`sinpi`](pi.md), on the same kernels with FMA and without, with another reduction (`Mathri/Special/Deg/F64/Red.lean`):

* **Any exponent.** From `2^55` on, the exponent field loses the multiple of 12 that brings `|x|` into `[2^55, 2^67)`, which keeps it modulo 360 (`2^12 ≡ 1 (mod 45)`, as in [`sindf`](sindf.md)). The result `a` is then split into a multiple `a1` of `2^41` and a rest of at most `2^40`; `2^-36·a1` is congruent to `a1`, and `2^-36·a1 + (a - a1)` is an exact integer of at most `2^42`.
* **The reduction.** From `2^30` on, `r = a - 360·rint(a/360)`; below, `r = a`. Then `K = rint(32r/45)` and `y = 32r - 45K`, all exact, so that `πa/180 = Kπ/128 + yπ/5760` modulo `2π`.
* **The kernel** takes `y·(π/5760)` as a double-double, within `2^-102` relative with FMA. Without it (`Mathri/Special/Deg/F64/NoFma.lean`), a split product and Fast2Sum give it within `2^-71`, which is what the FMA-free kernels ask. At `y = 0` on an entry `0 mod 64` the result comes from a table of four words instead.
* Below `2^-54`, `sind` and `tand` are `x·RN(π/180)`, and `cosd` is 1.

## Tests

[`tests/ext_deg64.c`](../tests/ext_deg64.c), as for [`sindf`](sindf.md#tests).
