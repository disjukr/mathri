# `mathri_sind_*`, `mathri_cosd_*`, `mathri_tand_*`: binary64 sine, cosine and tangent of degrees

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `cosdg` | [-90, 90] | 120 / 58.9 | 120 / 56.9 | 120 / 56.8 | 120 / 56.7 |
| | All (log-uniform) | 62.1 / 39.1 | 62.0 / 37.4 | 62.3 / 37.1 | 62.1 / 37.1 |
| `mathri_cosd_p0` | [-90, 90] | 99.6 / 15.5<br>(124 / 26.2) | 179 / 180<br>(206 / 207) | 179 / 180<br>(206 / 207) | 179 / 180<br>(206 / 207) |
| | All (log-uniform) | 57.8 / 20.8<br>(66.6 / 23.5) | 149 / 148<br>(163 / 161) | 149 / 148<br>(163 / 161) | 149 / 148<br>(163 / 162) |
| `mathri_cosd_p0_x2` | [-90, 90] | 127 / 19.7<br>(134 / 24.4) | 209 / 107<br>(218 / 110) | 209 / 107<br>(218 / 110) | 209 / 107<br>(218 / 110) |
| | All (log-uniform) | 117 / 20.8<br>(122 / 23.9) | 200 / 101<br>(205 / 104) | 199 / 101<br>(205 / 103) | 199 / 101<br>(205 / 104) |
| `mathri_cosd_p0_x4` | [-90, 90] | 156 / 18.3<br>(164 / 20.8) | 246 / 59.3<br>(256 / 62.1) | 246 / 59.2<br>(256 / 62.1) | 246 / 59.2<br>(256 / 62.1) |
| | All (log-uniform) | 154 / 18.3<br>(161 / 20.9) | 244 / 58.9<br>(253 / 61.4) | 244 / 58.8<br>(252 / 61.4) | 244 / 58.8<br>(252 / 61.4) |
| `mathri_cosd_p0_x8` | [-90, 90] | 174 / 16.0<br>(193 / 18.5) | 267 / 32.5<br>(289 / 35.4) | 267 / 32.4<br>(289 / 35.2) | 267 / 32.4<br>(289 / 35.2) |
| | All (log-uniform) | 173 / 15.9<br>(192 / 18.3) | 266 / 32.5<br>(288 / 35.1) | 266 / 32.3<br>(288 / 35.1) | 267 / 32.5<br>(289 / 35.0) |
| Cephes `sindg` | [-90, 90] | 120 / 59.2 | 120 / 59.3 | 119 / 59.3 | 120 / 57.8 |
| | All (log-uniform) | 63.7 / 38.8 | 63.5 / 37.8 | 63.1 / 38.0 | 63.3 / 38.0 |
| `mathri_sind_p0` | [-90, 90] | 98.5 / 15.8<br>(126 / 26.5) | 179 / 183<br>(208 / 211) | 179 / 183<br>(208 / 211) | 179 / 183<br>(208 / 211) |
| | All (log-uniform) | 71.1 / 20.8<br>(83.1 / 23.5) | 150 / 151<br>(165 / 165) | 150 / 151<br>(165 / 165) | 150 / 151<br>(165 / 166) |
| `mathri_sind_p0_x2` | [-90, 90] | 126 / 19.5<br>(135 / 24.3) | 208 / 107<br>(216 / 110) | 208 / 107<br>(216 / 110) | 208 / 108<br>(216 / 110) |
| | All (log-uniform) | 116 / 20.8<br>(123 / 23.9) | 198 / 100<br>(204 / 103) | 198 / 100<br>(204 / 103) | 197 / 100<br>(204 / 103) |
| `mathri_sind_p0_x4` | [-90, 90] | 154 / 18.3<br>(163 / 20.9) | 246 / 60.3<br>(254 / 62.5) | 246 / 60.3<br>(254 / 62.4) | 246 / 60.3<br>(254 / 62.4) |
| | All (log-uniform) | 152 / 18.3<br>(160 / 20.9) | 244 / 59.7<br>(252 / 61.5) | 243 / 59.6<br>(252 / 61.5) | 244 / 59.8<br>(251 / 61.5) |
| `mathri_sind_p0_x8` | [-90, 90] | 176 / 16.5<br>(193 / 18.4) | 271 / 32.9<br>(289 / 36.0) | 272 / 32.8<br>(289 / 36.0) | 271 / 32.8<br>(289 / 35.9) |
| | All (log-uniform) | 175 / 16.4<br>(193 / 18.5) | 272 / 33.3<br>(291 / 35.8) | 273 / 33.2<br>(290 / 35.8) | 272 / 33.3<br>(290 / 35.8) |
| Cephes `tandg` | [-90, 90] | 128 / 60.8 | 129 / 60.2 | 129 / 59.9 | 128 / 60.4 |
| | All (log-uniform) | 53.2 / 36.6 | 52.2 / 35.8 | 53.4 / 35.8 | 52.9 / 35.6 |
| `mathri_tand_p0` | [-90, 90] | 134 / 43.3<br>(159 / 41.3) | 212 / 214<br>(244 / 245) | 212 / 214<br>(244 / 245) | 212 / 214<br>(244 / 245) |
| | All (log-uniform) | 84.2 / 30.8<br>(98.7 / 29.2) | 167 / 168<br>(183 / 183) | 167 / 168<br>(182 / 184) | 167 / 168<br>(183 / 184) |
| `mathri_tand_p0_x2` | [-90, 90] | 160 / 37.6<br>(156 / 32.6) | 245 / 123<br>(238 / 121) | 245 / 124<br>(238 / 121) | 245 / 123<br>(238 / 121) |
| | All (log-uniform) | 142 / 34.7<br>(139 / 30.6) | 226 / 115<br>(223 / 112) | 226 / 114<br>(223 / 112) | 226 / 115<br>(223 / 112) |
| `mathri_tand_p0_x4` | [-90, 90] | 212 / 35.0<br>(203 / 29.6) | 314 / 75.3<br>(287 / 68.5) | 314 / 75.4<br>(287 / 68.6) | 313 / 75.2<br>(287 / 68.5) |
| | All (log-uniform) | 208 / 34.8<br>(200 / 29.4) | 306 / 73.2<br>(280 / 67.5) | 306 / 73.2<br>(280 / 67.6) | 306 / 73.3<br>(281 / 67.5) |
| `mathri_tand_p0_x8` | [-90, 90] | 275 / 28.6<br>(246 / 24.5) | 398 / 49.1<br>(349 / 43.1) | 399 / 49.0<br>(344 / 43.0) | 399 / 49.1<br>(349 / 43.0) |
| | All (log-uniform) | 275 / 28.6<br>(246 / 24.6) | 399 / 49.1<br>(348 / 43.0) | 399 / 49.1<br>(348 / 42.9) | 398 / 49.1<br>(349 / 42.9) |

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
