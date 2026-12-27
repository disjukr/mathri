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
| `mathri_coth_p0` | [-π/2, π/2] | 105 / 24.4<br>(122 / 32.3) | 187 / 189<br>(207 / 207) | 187 / 189<br>(207 / 207) | 187 / 189<br>(207 / 207) |
| | All (log-uniform) | 29.4 / 18.7<br>(29.5 / 18.7) | 113 / 115<br>(113 / 115) | 113 / 114<br>(112 / 115) | 113 / 115<br>(112 / 115) |
| `mathri_coth_p0_x2` | [-π/2, π/2] | 117 / 21.4<br>(132 / 25.9) | 201 / 102<br>(215 / 110) | 201 / 102<br>(215 / 110) | 201 / 102<br>(215 / 110) |
| | All (log-uniform) | 35.6 / 11.7<br>(35.4 / 11.8) | 117 / 60.1<br>(118 / 60.2) | 118 / 60.0<br>(118 / 60.2) | 118 / 59.8<br>(118 / 60.2) |
| `mathri_coth_p0_x4` | [-π/2, π/2] | 166 / 22.2<br>(182 / 26.7) | 259 / 63.0<br>(274 / 66.5) | 259 / 62.8<br>(274 / 66.8) | 258 / 62.8<br>(274 / 67.0) |
| | All (log-uniform) | 61.9 / 6.8<br>(55.5 / 6.8) | 156 / 35.4<br>(156 / 35.9) | 156 / 35.5<br>(156 / 35.9) | 156 / 35.5<br>(156 / 35.8) |
| `mathri_coth_p0_x8` | [-π/2, π/2] | 237 / 23.0<br>(264 / 26.0) | 342 / 41.5<br>(366 / 45.0) | 342 / 41.5<br>(366 / 45.0) | 342 / 41.5<br>(366 / 44.9) |
| | All (log-uniform) | 76.8 / 6.3<br>(77.5 / 6.4) | 189 / 22.3<br>(192 / 23.4) | 189 / 22.2<br>(193 / 23.2) | 189 / 22.2<br>(193 / 23.4) |
| `mathri_cothf_cr` | [-π/2, π/2] | 87.6 / 16.9<br>(128 / 24.5) | 210 / 210<br>(250 / 250) | 211 / 211<br>(251 / 251) | 222 / 222<br>(262 / 263) |
| | All (log-uniform) | 37.5 / 19.4<br>(40.6 / 19.5) | 163 / 159<br>(164 / 162) | 163 / 160<br>(166 / 163) | 178 / 171<br>(177 / 175) |
| `mathri_cothf_cr_x4` | [-π/2, π/2] | 139 / 19.5<br>(169 / 23.5) | 240 / 61.0<br>(267 / 68.5) | 239 / 61.0<br>(268 / 68.5) | 241 / 61.0<br>(269 / 68.4) |
| | All (log-uniform) | 84.7 / 14.6<br>(95.8 / 15.1) | 182 / 46.2<br>(192 / 48.8) | 182 / 46.5<br>(192 / 49.2) | 183 / 46.2<br>(193 / 49.0) |
| `mathri_cothf_cr_x8` | [-π/2, π/2] | 202 / 18.6<br>(239 / 22.5) | 317 / 38.5<br>(351 / 42.8) | 318 / 38.6<br>(352 / 42.9) | 327 / 39.9<br>(360 / 44.0) |
| | All (log-uniform) | 137 / 12.1<br>(150 / 13.2) | 251 / 29.9<br>(263 / 31.6) | 251 / 30.1<br>(264 / 31.7) | 261 / 31.3<br>(272 / 32.8) |
| `mathri_cothf_cr_x16` | [-π/2, π/2] | 331 / 18.0<br>(383 / 21.5) | 453 / 27.9<br>(519 / 31.8) | 453 / 28.0<br>(520 / 32.0) | 469 / 28.3<br>(529 / 32.2) |
| | All (log-uniform) | 246 / 13.4<br>(267 / 14.7) | 371 / 22.8<br>(400 / 24.4) | 371 / 22.8<br>(401 / 24.6) | 385 / 23.1<br>(412 / 24.9) |
| `mathri_csch_p0` | [-π/2, π/2] | 104 / 21.7<br>(122 / 29.5) | 188 / 189<br>(207 / 208) | 188 / 189<br>(207 / 208) | 188 / 189<br>(206 / 208) |
| | All (log-uniform) | 29.3 / 19.4<br>(29.5 / 19.4) | 113 / 114<br>(113 / 114) | 111 / 114<br>(113 / 115) | 113 / 114<br>(113 / 115) |
| `mathri_csch_p0_x2` | [-π/2, π/2] | 116 / 20.1<br>(131 / 24.8) | 199 / 101<br>(212 / 109) | 199 / 101<br>(212 / 109) | 199 / 101<br>(212 / 109) |
| | All (log-uniform) | 37.2 / 12.2<br>(36.2 / 12.7) | 119 / 60.9<br>(120 / 61.2) | 119 / 60.5<br>(120 / 61.3) | 119 / 61.0<br>(120 / 61.3) |
| `mathri_csch_p0_x4` | [-π/2, π/2] | 164 / 21.3<br>(180 / 25.0) | 262 / 64.1<br>(268 / 65.8) | 262 / 64.0<br>(268 / 65.9) | 262 / 63.9<br>(267 / 65.9) |
| | All (log-uniform) | 65.3 / 7.6<br>(61.0 / 7.5) | 163 / 37.4<br>(154 / 35.1) | 160 / 36.9<br>(154 / 35.2) | 163 / 37.4<br>(154 / 35.3) |
| `mathri_csch_p0_x8` | [-π/2, π/2] | 226 / 21.7<br>(252 / 24.6) | 331 / 40.5<br>(349 / 42.6) | 331 / 40.6<br>(349 / 42.7) | 331 / 40.6<br>(350 / 42.7) |
| | All (log-uniform) | 85.5 / 7.0<br>(85.7 / 7.3) | 189 / 22.7<br>(185 / 22.2) | 189 / 22.6<br>(185 / 22.1) | 189 / 22.6<br>(185 / 22.1) |
| `mathri_cschf_cr` | [-π/2, π/2] | 70.5 / 18.1<br>(87.0 / 23.9) | 193 / 192<br>(212 / 213) | 194 / 193<br>(213 / 213) | 204 / 205<br>(224 / 223) |
| | All (log-uniform) | 39.5 / 20.2<br>(40.3 / 20.5) | 156 / 155<br>(157 / 156) | 156 / 156<br>(157 / 157) | 166 / 166<br>(168 / 167) |
| `mathri_cschf_cr_x4` | [-π/2, π/2] | 138 / 22.3<br>(157 / 25.5) | 238 / 61.3<br>(259 / 65.8) | 239 / 61.3<br>(258 / 65.8) | 241 / 61.2<br>(261 / 65.8) |
| | All (log-uniform) | 97.5 / 17.1<br>(100 / 17.6) | 189 / 48.0<br>(192 / 48.8) | 189 / 48.0<br>(193 / 49.0) | 192 / 48.4<br>(194 / 48.8) |
| `mathri_cschf_cr_x8` | [-π/2, π/2] | 218 / 21.4<br>(244 / 24.3) | 335 / 40.9<br>(361 / 44.2) | 337 / 41.0<br>(362 / 44.0) | 345 / 42.3<br>(371 / 45.3) |
| | All (log-uniform) | 154 / 14.3<br>(161 / 15.1) | 265 / 31.7<br>(271 / 32.4) | 267 / 31.8<br>(272 / 32.4) | 276 / 33.0<br>(281 / 33.6) |
| `mathri_cschf_cr_x16` | [-π/2, π/2] | 364 / 20.8<br>(410 / 23.5) | 493 / 30.2<br>(535 / 32.9) | 496 / 30.5<br>(536 / 33.0) | 506 / 30.8<br>(548 / 33.4) |
| | All (log-uniform) | 286 / 16.2<br>(317 / 17.9) | 424 / 25.9<br>(449 / 27.5) | 426 / 26.1<br>(450 / 27.6) | 437 / 26.5<br>(462 / 28.1) |
| `mathri_sech_p0` | [-π/2, π/2] | 103 / 21.8<br>(123 / 30.4) | 186 / 186<br>(207 / 209) | 185 / 187<br>(207 / 209) | 185 / 187<br>(207 / 209) |
| | All (log-uniform) | 73.9 / 23.3<br>(82.8 / 26.4) | 157 / 158<br>(166 / 167) | 156 / 158<br>(167 / 168) | 156 / 158<br>(167 / 168) |
| `mathri_sech_p0_x2` | [-π/2, π/2] | 105 / 17.0<br>(123 / 21.5) | 190 / 95.4<br>(204 / 105) | 190 / 95.3<br>(204 / 105) | 190 / 95.8<br>(204 / 105) |
| | All (log-uniform) | 94.3 / 18.9<br>(106 / 22.4) | 178 / 89.9<br>(189 / 95.7) | 179 / 89.9<br>(188 / 95.7) | 178 / 89.9<br>(188 / 95.8) |
| `mathri_sech_p0_x4` | [-π/2, π/2] | 137 / 16.9<br>(157 / 20.5) | 231 / 56.9<br>(250 / 61.0) | 231 / 56.9<br>(250 / 61.0) | 231 / 57.1<br>(249 / 60.8) |
| | All (log-uniform) | 139 / 18.0<br>(157 / 21.8) | 234 / 56.9<br>(249 / 60.2) | 233 / 57.1<br>(249 / 60.3) | 234 / 57.0<br>(249 / 60.2) |
| `mathri_sech_p0_x8` | [-π/2, π/2] | 171 / 16.0<br>(201 / 18.8) | 277 / 33.8<br>(304 / 37.2) | 277 / 33.8<br>(303 / 37.2) | 278 / 33.8<br>(303 / 37.2) |
| | All (log-uniform) | 177 / 17.0<br>(207 / 20.1) | 284 / 34.5<br>(310 / 37.7) | 284 / 34.6<br>(310 / 37.7) | 285 / 34.6<br>(310 / 37.7) |
| `mathri_sechf_cr` | [-π/2, π/2] | 66.2 / 15.7<br>(83.9 / 23.0) | 181 / 181<br>(199 / 201) | 182 / 182<br>(199 / 201) | 182 / 183<br>(200 / 201) |
| | All (log-uniform) | 24.1 / 19.5<br>(25.2 / 19.9) | 142 / 139<br>(143 / 141) | 144 / 140<br>(141 / 141) | 139 / 140<br>(141 / 142) |
| `mathri_sechf_cr_x4` | [-π/2, π/2] | 101 / 15.2<br>(118 / 19.1) | 212 / 54.0<br>(230 / 59.6) | 212 / 55.0<br>(230 / 59.5) | 213 / 54.7<br>(231 / 59.2) |
| | All (log-uniform) | 72.4 / 12.2<br>(77.3 / 13.1) | 166 / 42.3<br>(171 / 43.6) | 166 / 42.2<br>(172 / 43.6) | 168 / 41.9<br>(173 / 43.3) |
| `mathri_sechf_cr_x8` | [-π/2, π/2] | 172 / 16.3<br>(202 / 19.6) | 299 / 36.2<br>(330 / 39.8) | 298 / 36.3<br>(331 / 40.0) | 308 / 37.4<br>(340 / 41.0) |
| | All (log-uniform) | 145 / 13.3<br>(160 / 14.6) | 260 / 31.2<br>(274 / 32.8) | 261 / 31.4<br>(276 / 33.0) | 271 / 32.4<br>(285 / 34.1) |
| `mathri_sechf_cr_x16` | [-π/2, π/2] | 332 / 19.0<br>(362 / 21.3) | 469 / 28.8<br>(501 / 30.8) | 470 / 28.8<br>(502 / 30.9) | 483 / 29.4<br>(516 / 31.4) |
| | All (log-uniform) | 285 / 16.1<br>(312 / 18.2) | 429 / 26.2<br>(464 / 28.5) | 428 / 26.3<br>(465 / 28.6) | 442 / 26.8<br>(477 / 29.0) |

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
