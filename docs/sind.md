# `mathri_sind_*`, `mathri_cosd_*`, `mathri_tand_*`: binary64 sine, cosine and tangent of degrees

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `cosdg` | [-90, 90] | 120 / 58.9 | 120 / 56.9 | 120 / 56.8 | 120 / 56.7 |
| | All (log-uniform) | 62.1 / 39.1 | 62.0 / 37.4 | 62.3 / 37.1 | 62.1 / 37.1 |
| `mathri_cosd_p0` | [-90, 90] | 99.8 / 15.5<br>(124 / 26.2) | 179 / 178<br>(205 / 208) | 179 / 178<br>(205 / 208) | 179 / 178<br>(205 / 208) |
| | All (log-uniform) | 57.9 / 21.2<br>(67.5 / 23.7) | 149 / 148<br>(162 / 162) | 149 / 148<br>(162 / 162) | 149 / 148<br>(164 / 162) |
| `mathri_cosd_p0_x2` | [-90, 90] | 127 / 19.6<br>(135 / 24.4) | 209 / 107<br>(214 / 109) | 209 / 107<br>(214 / 109) | 209 / 107<br>(214 / 109) |
| | All (log-uniform) | 117 / 20.7<br>(123 / 23.9) | 200 / 101<br>(205 / 103) | 200 / 101<br>(204 / 103) | 200 / 101<br>(205 / 103) |
| `mathri_cosd_p0_x4` | [-90, 90] | 155 / 18.7<br>(164 / 21.9) | 249 / 60.6<br>(260 / 63.6) | 248 / 60.6<br>(260 / 63.7) | 249 / 60.6<br>(260 / 63.6) |
| | All (log-uniform) | 153 / 18.6<br>(161 / 21.6) | 247 / 59.9<br>(258 / 62.6) | 247 / 59.9<br>(258 / 62.7) | 247 / 59.9<br>(258 / 62.6) |
| `mathri_cosd_p0_x8` | [-90, 90] | 174 / 16.6<br>(194 / 19.3) | 271 / 32.7<br>(287 / 35.0) | 271 / 32.7<br>(287 / 35.1) | 272 / 32.8<br>(288 / 35.0) |
| | All (log-uniform) | 173 / 16.6<br>(193 / 19.2) | 272 / 32.7<br>(288 / 35.0) | 270 / 32.7<br>(288 / 35.1) | 273 / 32.8<br>(288 / 35.0) |
| Cephes `sindg` | [-90, 90] | 120 / 59.2 | 120 / 59.3 | 119 / 59.3 | 120 / 57.8 |
| | All (log-uniform) | 63.7 / 38.8 | 63.5 / 37.8 | 63.1 / 38.0 | 63.3 / 38.0 |
| `mathri_sind_p0` | [-90, 90] | 98.8 / 15.8<br>(126 / 26.4) | 179 / 183<br>(205 / 210) | 179 / 183<br>(205 / 210) | 179 / 183<br>(205 / 210) |
| | All (log-uniform) | 71.1 / 21.3<br>(82.2 / 23.9) | 150 / 152<br>(164 / 166) | 150 / 151<br>(164 / 166) | 150 / 151<br>(164 / 166) |
| `mathri_sind_p0_x2` | [-90, 90] | 126 / 19.4<br>(135 / 24.5) | 208 / 107<br>(217 / 109) | 208 / 107<br>(216 / 109) | 208 / 107<br>(217 / 109) |
| | All (log-uniform) | 116 / 20.7<br>(121 / 23.8) | 199 / 101<br>(206 / 103) | 200 / 101<br>(204 / 103) | 197 / 99.9<br>(206 / 104) |
| `mathri_sind_p0_x4` | [-90, 90] | 154 / 18.8<br>(163 / 21.9) | 247 / 60.3<br>(259 / 63.5) | 248 / 60.1<br>(258 / 63.4) | 247 / 60.2<br>(259 / 63.5) |
| | All (log-uniform) | 152 / 18.8<br>(161 / 21.8) | 245 / 59.5<br>(253 / 62.0) | 246 / 59.4<br>(253 / 62.0) | 245 / 59.5<br>(253 / 62.0) |
| `mathri_sind_p0_x8` | [-90, 90] | 173 / 16.6<br>(193 / 19.1) | 271 / 32.8<br>(286 / 34.9) | 271 / 32.8<br>(286 / 34.9) | 270 / 32.8<br>(285 / 34.8) |
| | All (log-uniform) | 173 / 16.7<br>(192 / 19.3) | 269 / 32.5<br>(287 / 34.9) | 270 / 32.5<br>(286 / 35.1) | 269 / 32.5<br>(287 / 35.0) |
| Cephes `tandg` | [-90, 90] | 128 / 60.8 | 129 / 60.2 | 129 / 59.9 | 128 / 60.4 |
| | All (log-uniform) | 53.2 / 36.6 | 52.2 / 35.8 | 53.4 / 35.8 | 52.9 / 35.6 |
| `mathri_tand_p0` | [-90, 90] | 134 / 43.2<br>(159 / 41.1) | 212 / 214<br>(244 / 245) | 212 / 214<br>(244 / 245) | 212 / 214<br>(244 / 245) |
| | All (log-uniform) | 84.1 / 30.9<br>(98.6 / 29.6) | 167 / 168<br>(182 / 183) | 167 / 168<br>(183 / 184) | 167 / 169<br>(182 / 184) |
| `mathri_tand_p0_x2` | [-90, 90] | 159 / 37.5<br>(156 / 32.6) | 244 / 124<br>(238 / 121) | 244 / 124<br>(238 / 121) | 244 / 124<br>(238 / 121) |
| | All (log-uniform) | 141 / 34.5<br>(139 / 30.5) | 223 / 113<br>(225 / 113) | 223 / 113<br>(223 / 112) | 223 / 114<br>(224 / 113) |
| `mathri_tand_p0_x4` | [-90, 90] | 212 / 35.5<br>(206 / 31.1) | 310 / 75.0<br>(289 / 69.6) | 308 / 75.5<br>(288 / 69.6) | 310 / 75.4<br>(290 / 69.7) |
| | All (log-uniform) | 208 / 35.2<br>(200 / 30.9) | 300 / 72.9<br>(284 / 68.5) | 299 / 72.9<br>(284 / 68.5) | 299 / 72.9<br>(283 / 68.3) |
| `mathri_tand_p0_x8` | [-90, 90] | 269 / 28.8<br>(249 / 25.5) | 384 / 46.9<br>(355 / 42.9) | 385 / 46.8<br>(355 / 42.8) | 386 / 47.0<br>(354 / 42.9) |
| | All (log-uniform) | 269 / 29.0<br>(248 / 25.7) | 391 / 47.2<br>(353 / 42.7) | 390 / 47.1<br>(352 / 42.8) | 390 / 47.2<br>(353 / 42.7) |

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
