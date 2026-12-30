# `mathri_sech*`, `mathri_csch*`, `mathri_coth*`: the reciprocal hyperbolic functions

`sech(x) = 1/cosh(x)`, `csch(x) = 1/sinh(x)`, `coth(x) = 1/tanh(x)`, in binary32 (`sechf`, `cschf`,
`cothf`: `_cr` and `_in`) and binary64 (`sech`, `csch`, `coth`: `_p0`).

| `x` | `sech` | `csch` | `coth` |
|---|---|---|---|
| `±0` | `1` | `±∞` (division by zero) | `±∞` (division by zero) |
| `±∞` | `+0` | `±0` | `±1` |
| NaN | NaN | NaN | NaN |

`csch` and `coth` overflow next to their pole: exactly for `|x| ≤ 2^-128` (binary32) and
`|x| ≤ 2^-1024` (binary64). `sech` and `csch` are subnormal, then `0`, for large `|x|`, well past the
overflow of `cosh` and `sinh` in the binary64 functions.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_coth_p0` | [-π/2, π/2] | 105 / 24.4<br>(122 / 32.3) | 188 / 189<br>(205 / 207) | 188 / 189<br>(205 / 206) | 188 / 189<br>(205 / 207) |
| | All (log-uniform) | 29.5 / 18.6<br>(29.5 / 18.7) | 113 / 114<br>(113 / 115) | 113 / 114<br>(113 / 115) | 113 / 115<br>(113 / 115) |
| `mathri_coth_p0_x2` | [-π/2, π/2] | 116 / 21.4<br>(131 / 26.1) | 199 / 101<br>(212 / 109) | 199 / 101<br>(211 / 109) | 199 / 101<br>(212 / 109) |
| | All (log-uniform) | 35.4 / 11.8<br>(35.6 / 12.0) | 118 / 59.9<br>(118 / 60.0) | 118 / 59.6<br>(118 / 59.8) | 118 / 59.5<br>(118 / 60.0) |
| `mathri_coth_p0_x4` | [-π/2, π/2] | 163 / 22.1<br>(183 / 26.6) | 257 / 62.4<br>(274 / 66.7) | 257 / 62.5<br>(274 / 66.7) | 257 / 62.3<br>(274 / 66.7) |
| | All (log-uniform) | 55.3 / 6.7<br>(61.5 / 6.7) | 154 / 35.0<br>(155 / 35.4) | 154 / 35.1<br>(155 / 35.4) | 154 / 35.0<br>(155 / 35.4) |
| `mathri_coth_p0_x8` | [-π/2, π/2] | 237 / 22.7<br>(262 / 26.0) | 341 / 41.5<br>(364 / 44.8) | 340 / 41.5<br>(365 / 44.8) | 340 / 41.5<br>(364 / 44.8) |
| | All (log-uniform) | 81.3 / 5.9<br>(75.2 / 6.1) | 190 / 22.4<br>(188 / 22.1) | 190 / 22.4<br>(188 / 22.2) | 190 / 22.3<br>(187 / 22.0) |
| `mathri_cothf_cr` | [-π/2, π/2] | 87.5 / 16.9<br>(128 / 24.5) | 209 / 209<br>(249 / 249) | 210 / 210<br>(251 / 251) | 222 / 222<br>(261 / 263) |
| | All (log-uniform) | 37.5 / 19.5<br>(40.7 / 19.5) | 162 / 160<br>(165 / 162) | 163 / 160<br>(166 / 164) | 174 / 172<br>(177 / 175) |
| `mathri_cothf_cr_x4` | [-π/2, π/2] | 139 / 18.9<br>(168 / 23.1) | 237 / 60.3<br>(266 / 68.1) | 237 / 60.5<br>(266 / 68.0) | 239 / 60.2<br>(267 / 67.9) |
| | All (log-uniform) | 84.0 / 14.3<br>(93.8 / 14.8) | 183 / 47.2<br>(193 / 49.5) | 182 / 46.5<br>(193 / 49.6) | 184 / 46.7<br>(193 / 48.5) |
| `mathri_cothf_cr_x8` | [-π/2, π/2] | 199 / 18.1<br>(239 / 22.3) | 312 / 38.3<br>(352 / 43.1) | 314 / 38.4<br>(352 / 43.2) | 322 / 39.2<br>(361 / 44.0) |
| | All (log-uniform) | 137 / 12.0<br>(149 / 12.9) | 247 / 29.7<br>(262 / 31.5) | 248 / 29.8<br>(263 / 31.8) | 256 / 30.5<br>(271 / 32.7) |
| `mathri_cothf_cr_x16` | [-π/2, π/2] | 311 / 16.9<br>(373 / 20.8) | 438 / 26.9<br>(510 / 31.3) | 439 / 27.0<br>(512 / 31.5) | 452 / 27.4<br>(522 / 31.7) |
| | All (log-uniform) | 234 / 12.6<br>(255 / 13.9) | 364 / 22.3<br>(391 / 23.9) | 364 / 22.3<br>(392 / 24.1) | 377 / 22.8<br>(404 / 24.4) |
| `mathri_csch_p0` | [-π/2, π/2] | 104 / 21.8<br>(121 / 29.6) | 189 / 190<br>(207 / 208) | 189 / 190<br>(207 / 208) | 188 / 190<br>(207 / 208) |
| | All (log-uniform) | 29.3 / 19.3<br>(29.4 / 19.4) | 113 / 115<br>(113 / 115) | 113 / 114<br>(113 / 115) | 113 / 114<br>(113 / 114) |
| `mathri_csch_p0_x2` | [-π/2, π/2] | 116 / 20.0<br>(131 / 25.1) | 198 / 101<br>(215 / 112) | 198 / 101<br>(215 / 112) | 198 / 101<br>(215 / 111) |
| | All (log-uniform) | 36.8 / 12.6<br>(38.1 / 12.7) | 119 / 61.2<br>(120 / 61.0) | 119 / 61.0<br>(120 / 61.3) | 119 / 60.1<br>(120 / 61.2) |
| `mathri_csch_p0_x4` | [-π/2, π/2] | 161 / 20.7<br>(182 / 24.7) | 249 / 60.9<br>(273 / 66.3) | 248 / 60.8<br>(273 / 66.3) | 249 / 60.8<br>(272 / 66.3) |
| | All (log-uniform) | 60.2 / 7.3<br>(61.0 / 7.4) | 152 / 34.7<br>(153 / 35.2) | 152 / 34.7<br>(153 / 35.1) | 152 / 34.7<br>(153 / 35.1) |
| `mathri_csch_p0_x8` | [-π/2, π/2] | 226 / 21.1<br>(251 / 24.0) | 331 / 39.8<br>(355 / 44.0) | 331 / 39.8<br>(351 / 43.5) | 331 / 39.9<br>(352 / 43.5) |
| | All (log-uniform) | 86.9 / 6.9<br>(85.3 / 7.1) | 187 / 21.9<br>(188 / 22.4) | 187 / 21.9<br>(186 / 22.3) | 188 / 22.0<br>(188 / 22.5) |
| `mathri_cschf_cr` | [-π/2, π/2] | 70.8 / 18.1<br>(87.1 / 23.9) | 193 / 192<br>(212 / 212) | 194 / 194<br>(213 / 213) | 205 / 205<br>(224 / 223) |
| | All (log-uniform) | 39.4 / 20.2<br>(40.2 / 20.6) | 156 / 155<br>(158 / 156) | 157 / 156<br>(156 / 157) | 168 / 167<br>(169 / 167) |
| `mathri_cschf_cr_x4` | [-π/2, π/2] | 137 / 21.8<br>(155 / 25.2) | 238 / 60.7<br>(254 / 65.1) | 239 / 60.7<br>(254 / 65.1) | 239 / 60.8<br>(255 / 65.2) |
| | All (log-uniform) | 95.4 / 16.9<br>(98.5 / 17.2) | 189 / 48.1<br>(190 / 48.3) | 189 / 48.1<br>(190 / 48.3) | 191 / 48.2<br>(191 / 48.4) |
| `mathri_cschf_cr_x8` | [-π/2, π/2] | 213 / 20.4<br>(245 / 24.3) | 328 / 40.2<br>(361 / 44.1) | 329 / 40.5<br>(363 / 44.3) | 337 / 41.3<br>(372 / 45.2) |
| | All (log-uniform) | 155 / 14.3<br>(163 / 15.2) | 259 / 31.5<br>(267 / 32.4) | 260 / 31.5<br>(268 / 32.4) | 268 / 32.4<br>(277 / 33.3) |
| `mathri_cschf_cr_x16` | [-π/2, π/2] | 365 / 20.7<br>(390 / 22.3) | 498 / 30.7<br>(533 / 32.8) | 498 / 30.6<br>(536 / 33.0) | 508 / 31.0<br>(545 / 33.2) |
| | All (log-uniform) | 291 / 16.2<br>(294 / 16.7) | 424 / 26.1<br>(444 / 27.4) | 426 / 26.2<br>(446 / 27.4) | 436 / 26.5<br>(458 / 27.8) |
| `mathri_sech_p0` | [-π/2, π/2] | 104 / 21.8<br>(122 / 30.3) | 185 / 189<br>(208 / 208) | 184 / 189<br>(208 / 209) | 184 / 189<br>(208 / 208) |
| | All (log-uniform) | 74.4 / 23.2<br>(83.0 / 26.3) | 157 / 157<br>(165 / 166) | 157 / 157<br>(166 / 166) | 157 / 157<br>(166 / 166) |
| `mathri_sech_p0_x2` | [-π/2, π/2] | 105 / 16.9<br>(121 / 21.9) | 186 / 94.0<br>(206 / 106) | 186 / 94.0<br>(206 / 106) | 186 / 94.0<br>(206 / 106) |
| | All (log-uniform) | 94.5 / 19.2<br>(105 / 22.4) | 176 / 89.2<br>(189 / 96.7) | 176 / 89.2<br>(189 / 96.6) | 176 / 89.2<br>(189 / 96.4) |
| `mathri_sech_p0_x4` | [-π/2, π/2] | 138 / 16.7<br>(157 / 20.9) | 227 / 55.1<br>(248 / 60.8) | 227 / 55.1<br>(248 / 60.8) | 227 / 55.1<br>(248 / 60.8) |
| | All (log-uniform) | 140 / 17.8<br>(158 / 21.9) | 230 / 55.9<br>(250 / 61.0) | 230 / 55.9<br>(250 / 61.0) | 230 / 55.9<br>(250 / 60.9) |
| `mathri_sech_p0_x8` | [-π/2, π/2] | 172 / 15.5<br>(200 / 18.5) | 273 / 33.4<br>(302 / 37.2) | 273 / 33.3<br>(302 / 37.2) | 273 / 33.3<br>(302 / 37.2) |
| | All (log-uniform) | 178 / 16.4<br>(206 / 19.9) | 278 / 33.9<br>(309 / 37.9) | 279 / 33.9<br>(309 / 37.9) | 278 / 33.9<br>(309 / 37.9) |
| `mathri_sechf_cr` | [-π/2, π/2] | 65.9 / 15.5<br>(84.0 / 23.1) | 179 / 182<br>(199 / 201) | 182 / 183<br>(200 / 202) | 182 / 183<br>(200 / 201) |
| | All (log-uniform) | 24.6 / 19.4<br>(25.3 / 19.6) | 139 / 140<br>(141 / 142) | 140 / 140<br>(141 / 142) | 139 / 141<br>(141 / 142) |
| `mathri_sechf_cr_x4` | [-π/2, π/2] | 99.7 / 15.0<br>(119 / 19.1) | 206 / 53.7<br>(225 / 58.8) | 206 / 53.6<br>(224 / 58.8) | 208 / 53.5<br>(226 / 58.7) |
| | All (log-uniform) | 71.4 / 12.1<br>(76.9 / 13.2) | 167 / 42.3<br>(172 / 43.5) | 167 / 42.4<br>(172 / 43.6) | 170 / 42.5<br>(173 / 43.3) |
| `mathri_sechf_cr_x8` | [-π/2, π/2] | 166 / 14.9<br>(203 / 18.8) | 288 / 34.7<br>(322 / 39.1) | 286 / 34.8<br>(323 / 39.2) | 297 / 36.0<br>(333 / 40.5) |
| | All (log-uniform) | 142 / 12.6<br>(160 / 14.3) | 259 / 30.6<br>(269 / 32.4) | 254 / 30.6<br>(270 / 32.6) | 264 / 31.8<br>(280 / 33.7) |
| `mathri_sechf_cr_x16` | [-π/2, π/2] | 326 / 18.1<br>(361 / 20.3) | 448 / 27.4<br>(486 / 29.7) | 450 / 27.5<br>(489 / 29.8) | 461 / 28.0<br>(498 / 30.4) |
| | All (log-uniform) | 283 / 15.7<br>(308 / 17.2) | 410 / 24.9<br>(444 / 27.1) | 411 / 25.0<br>(444 / 27.3) | 422 / 25.6<br>(454 / 27.7) |

## binary32: `_cr` and `_in`

The programs (`Mathri/Special/Sech/F32/Fn.lean`) call the body of a proved binary64 `cosh`, `sinh` or `tanh`
(the `_p0` programs of [`docs/sinh.md`](sinh.md), within an ulp with no axiom) and divide:

    a = |x|     a < lo                           a < hi            otherwise
    sechf       1 - 2^-40        (lo = 2^-13)    1/cosh((double)x)  2^-200          (hi = 105)
    cschf       (1/x)(1 - 2^-51) (lo = 2^-26)    1/sinh((double)x)  ±2^-200         (hi = 105)
    cothf       (1/x)(1 + 2^-51) (lo = 2^-26)    1/tanh((double)x)  ±(1 + 2^-40)    (hi = 9)

This binary64 `y` rounds as the function in every direction, because both lie strictly inside one
cell of the 25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`):

* **On `[lo, hi)`** `y` is within `2^-50` of the function relatively (`main_err`). The axioms
  `Mathri.TMD.sechf_cell`, `cschf_cell` and `cothf_cell` (`Mathri/Special/Sech/F32/CR/TMD.lean`) say that the
  function's cell holds everything that near it, but for 3, 21 and 10 inputs. These, with both signs,
  have a binary64 inside their cell in a table behind a perfect hash (`tools/gen_sechf.py`), checked
  by the kernel. `tools/tmd_sechf_cell.c` has decided every binary32 of the ranges with MPFR (about 6
  to 10 minutes per function on 4 busy cores).
* **Next to the pole** no search is needed (`Mathri/Special/Sech/F32/Tiny.lean`). A point `g ≠ 1/a` of the
  grid is at least `2^-49/a` from `1/a`: `g·a` is a multiple of `2^-j` with `j ≤ 49` where it is near
  `1` (25 bits times 24). `csch a` lies below `1/a` and `coth a` above, both within `2^-50/a`, and the
  factor `1 ∓ 2^-51` puts `y` on the same side: so for a power of two, whose reciprocal is on the
  grid, `y` still lies in the function's cell.
* **At the other end** `y` is a constant of the cell that holds the function.

`_cr` returns `round(y)`. `_in` returns the two ends of `y` (`Mathri.F32.tail2IR`), except where the
function is past the largest binary32 (`|x| ≤ 2^-128`: `[largest, +∞]`) or below the smallest (`sech`
and `csch` from the word `0x42cff1b5`, about `150·log 2`: `[0, 2^-149]`). `_cr` takes its directed
modes from `_in` (`dirs32`). The `_pN` names run `_cr`.

## binary64: `_p0`

Faithful with no axiom (`Mathri/Special/Sech/F64/`), on the kernel of the binary64 `exp` with FMA and
without. No search of the hardest cases of these functions exists, so there is no `_cr`.

* **`a < 26`**: `cosh a` and `sinh a` are the unevaluated sums that `cosh_p0` and `sinh_p0` add last,
  within `2^-59` and `9·2^-59` relatively (`Pair.lean`). The quotient of two such pairs takes one
  division, its remainder by Dekker's product, and a division of the remainder (`Quot.lean`):
  within `2^-90` before the last addition, the only rounding that matters. `sech` and `csch` have the
  numerator `1`; `coth` is `cosh a/sinh a`.
* **`26 ≤ a < 1075·log 2`**: `sech a` and `csch a` are `2·e^-a` within `2^-70` relatively, and
  `exp2`'s main path computes it with one added to the exponent (`Big.lean`), subnormal results
  included, which it rounds once. From there on they are below `2^-1074` and the result is `0`.
  `coth a` is `1` within `2^-60`.
* **`csch`, `coth`, `a < 1/8`**: `1/a + a·P(a²)`, `P` the first six coefficients of the Laurent
  series, the remainder of `1/a` as above (`Poly.lean`); below `2^-28`, `1/x`.

## Tests

`tests/ext_sech.c` compares every public name with MPFR, in the four rounding modes (`tools/check_ext.py`).
