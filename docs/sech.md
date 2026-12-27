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
| `mathri_coth_p0` | [-π/2, π/2] | 105 / 24.4<br>(122 / 32.2) | 187 / 189<br>(205 / 206) | 187 / 189<br>(205 / 206) | 187 / 189<br>(205 / 206) |
| | All (log-uniform) | 29.5 / 18.6<br>(29.5 / 18.7) | 113 / 114<br>(113 / 115) | 113 / 114<br>(114 / 115) | 113 / 115<br>(114 / 115) |
| `mathri_coth_p0_x2` | [-π/2, π/2] | 117 / 21.4<br>(132 / 25.9) | 201 / 102<br>(215 / 110) | 201 / 102<br>(215 / 110) | 201 / 102<br>(214 / 110) |
| | All (log-uniform) | 35.4 / 12.0<br>(35.6 / 11.9) | 117 / 59.7<br>(118 / 60.2) | 117 / 59.8<br>(118 / 60.1) | 117 / 59.1<br>(118 / 60.2) |
| `mathri_coth_p0_x4` | [-π/2, π/2] | 166 / 22.4<br>(183 / 26.7) | 259 / 62.6<br>(274 / 72.5) | 259 / 62.7<br>(275 / 67.0) | 259 / 62.9<br>(274 / 67.1) |
| | All (log-uniform) | 61.9 / 6.7<br>(55.5 / 6.8) | 156 / 35.5<br>(155 / 35.6) | 156 / 35.4<br>(155 / 35.5) | 156 / 35.5<br>(154 / 35.5) |
| `mathri_coth_p0_x8` | [-π/2, π/2] | 237 / 23.1<br>(263 / 26.2) | 343 / 41.5<br>(366 / 45.2) | 343 / 41.5<br>(367 / 45.1) | 343 / 41.5<br>(367 / 45.1) |
| | All (log-uniform) | 76.8 / 6.3<br>(77.4 / 6.4) | 189 / 22.2<br>(190 / 22.8) | 189 / 22.3<br>(193 / 23.2) | 189 / 22.2<br>(193 / 23.2) |
| `mathri_cothf_cr` | [-π/2, π/2] | 87.5 / 16.9<br>(128 / 24.5) | 209 / 209<br>(250 / 250) | 210 / 210<br>(251 / 251) | 221 / 222<br>(262 / 263) |
| | All (log-uniform) | 37.4 / 19.2<br>(40.7 / 19.4) | 162 / 158<br>(166 / 162) | 163 / 160<br>(163 / 163) | 173 / 171<br>(177 / 175) |
| `mathri_cothf_cr_x4` | [-π/2, π/2] | 140 / 19.6<br>(169 / 23.5) | 239 / 61.0<br>(268 / 68.5) | 239 / 61.2<br>(268 / 68.5) | 241 / 60.7<br>(269 / 68.5) |
| | All (log-uniform) | 85.9 / 14.7<br>(95.5 / 15.2) | 182 / 46.6<br>(194 / 49.4) | 182 / 46.5<br>(194 / 49.5) | 183 / 46.4<br>(194 / 49.2) |
| `mathri_cothf_cr_x8` | [-π/2, π/2] | 203 / 18.8<br>(238 / 22.6) | 318 / 38.7<br>(351 / 42.8) | 319 / 38.8<br>(352 / 42.9) | 325 / 39.7<br>(362 / 44.1) |
| | All (log-uniform) | 138 / 12.3<br>(149 / 13.2) | 252 / 30.1<br>(263 / 31.7) | 253 / 30.1<br>(264 / 31.7) | 261 / 31.3<br>(273 / 32.8) |
| `mathri_cothf_cr_x16` | [-π/2, π/2] | 331 / 18.1<br>(382 / 21.5) | 456 / 27.8<br>(517 / 31.7) | 455 / 28.1<br>(518 / 31.9) | 467 / 28.3<br>(527 / 32.1) |
| | All (log-uniform) | 246 / 13.4<br>(267 / 14.7) | 372 / 22.7<br>(399 / 24.4) | 374 / 22.9<br>(401 / 24.6) | 386 / 23.3<br>(412 / 24.9) |
| `mathri_csch_p0` | [-π/2, π/2] | 104 / 21.7<br>(121 / 29.6) | 185 / 187<br>(207 / 208) | 186 / 187<br>(207 / 208) | 187 / 187<br>(206 / 208) |
| | All (log-uniform) | 29.3 / 19.4<br>(29.4 / 19.4) | 113 / 114<br>(113 / 115) | 113 / 115<br>(113 / 115) | 113 / 114<br>(112 / 115) |
| `mathri_csch_p0_x2` | [-π/2, π/2] | 115 / 20.0<br>(131 / 24.7) | 199 / 101<br>(212 / 109) | 199 / 101<br>(212 / 109) | 199 / 101<br>(212 / 109) |
| | All (log-uniform) | 37.0 / 12.3<br>(37.3 / 12.2) | 119 / 61.1<br>(119 / 60.9) | 119 / 60.9<br>(119 / 61.1) | 119 / 60.7<br>(119 / 60.9) |
| `mathri_csch_p0_x4` | [-π/2, π/2] | 164 / 21.1<br>(180 / 25.1) | 262 / 64.2<br>(268 / 65.8) | 262 / 64.2<br>(267 / 65.8) | 262 / 64.1<br>(268 / 65.8) |
| | All (log-uniform) | 64.9 / 7.6<br>(60.9 / 7.4) | 160 / 36.7<br>(154 / 35.3) | 162 / 37.3<br>(154 / 35.1) | 161 / 36.8<br>(154 / 35.2) |
| `mathri_csch_p0_x8` | [-π/2, π/2] | 225 / 21.6<br>(251 / 24.7) | 332 / 40.5<br>(350 / 42.8) | 331 / 40.6<br>(350 / 42.7) | 331 / 40.6<br>(350 / 42.6) |
| | All (log-uniform) | 85.2 / 7.0<br>(85.9 / 7.3) | 189 / 22.6<br>(185 / 22.1) | 189 / 22.6<br>(185 / 22.0) | 189 / 22.6<br>(185 / 22.1) |
| `mathri_cschf_cr` | [-π/2, π/2] | 70.5 / 18.1<br>(87.1 / 24.1) | 193 / 193<br>(212 / 213) | 194 / 194<br>(213 / 213) | 205 / 204<br>(224 / 224) |
| | All (log-uniform) | 39.7 / 20.6<br>(40.2 / 20.5) | 156 / 156<br>(157 / 156) | 157 / 156<br>(157 / 156) | 172 / 166<br>(168 / 167) |
| `mathri_cschf_cr_x4` | [-π/2, π/2] | 138 / 22.2<br>(157 / 25.5) | 239 / 61.2<br>(258 / 65.7) | 238 / 61.0<br>(258 / 65.8) | 241 / 61.4<br>(261 / 65.8) |
| | All (log-uniform) | 97.6 / 17.1<br>(101 / 17.8) | 190 / 48.2<br>(192 / 48.8) | 189 / 48.1<br>(192 / 48.8) | 191 / 48.0<br>(193 / 48.8) |
| `mathri_cschf_cr_x8` | [-π/2, π/2] | 217 / 21.5<br>(243 / 24.3) | 334 / 40.7<br>(362 / 44.1) | 335 / 40.8<br>(362 / 44.2) | 343 / 42.0<br>(371 / 45.5) |
| | All (log-uniform) | 154 / 14.4<br>(160 / 15.2) | 262 / 31.3<br>(273 / 32.5) | 263 / 31.5<br>(274 / 32.6) | 272 / 32.7<br>(282 / 33.9) |
| `mathri_cschf_cr_x16` | [-π/2, π/2] | 363 / 20.9<br>(410 / 23.6) | 496 / 30.5<br>(536 / 33.0) | 499 / 30.7<br>(537 / 33.2) | 509 / 30.9<br>(547 / 33.5) |
| | All (log-uniform) | 287 / 16.2<br>(319 / 18.2) | 426 / 26.0<br>(451 / 27.8) | 427 / 26.2<br>(453 / 27.9) | 438 / 26.6<br>(463 / 28.1) |
| `mathri_sech_p0` | [-π/2, π/2] | 103 / 21.7<br>(123 / 30.4) | 184 / 186<br>(207 / 209) | 185 / 187<br>(207 / 209) | 185 / 188<br>(206 / 209) |
| | All (log-uniform) | 74.2 / 23.8<br>(82.8 / 26.4) | 157 / 158<br>(167 / 167) | 156 / 158<br>(166 / 168) | 156 / 158<br>(166 / 167) |
| `mathri_sech_p0_x2` | [-π/2, π/2] | 105 / 17.0<br>(123 / 21.6) | 190 / 95.3<br>(205 / 105) | 190 / 95.4<br>(205 / 105) | 190 / 95.5<br>(204 / 104) |
| | All (log-uniform) | 94.3 / 18.9<br>(106 / 22.3) | 178 / 89.9<br>(189 / 95.7) | 178 / 89.8<br>(189 / 95.7) | 179 / 89.9<br>(188 / 95.6) |
| `mathri_sech_p0_x4` | [-π/2, π/2] | 138 / 16.9<br>(157 / 20.6) | 231 / 56.8<br>(250 / 60.6) | 231 / 56.8<br>(250 / 60.8) | 231 / 56.7<br>(250 / 60.6) |
| | All (log-uniform) | 140 / 18.0<br>(157 / 21.8) | 234 / 57.1<br>(249 / 60.1) | 234 / 57.1<br>(249 / 60.1) | 234 / 57.1<br>(249 / 60.1) |
| `mathri_sech_p0_x8` | [-π/2, π/2] | 171 / 15.9<br>(201 / 18.7) | 277 / 33.7<br>(303 / 37.2) | 276 / 33.7<br>(304 / 37.2) | 276 / 33.7<br>(304 / 37.2) |
| | All (log-uniform) | 177 / 16.9<br>(206 / 20.1) | 283 / 34.6<br>(310 / 37.8) | 283 / 34.5<br>(311 / 37.8) | 283 / 34.5<br>(310 / 37.7) |
| `mathri_sechf_cr` | [-π/2, π/2] | 66.0 / 15.4<br>(84.0 / 22.9) | 181 / 182<br>(199 / 201) | 182 / 183<br>(200 / 201) | 182 / 183<br>(200 / 201) |
| | All (log-uniform) | 24.2 / 19.3<br>(25.1 / 19.7) | 142 / 139<br>(141 / 141) | 140 / 140<br>(141 / 141) | 139 / 140<br>(141 / 142) |
| `mathri_sechf_cr_x4` | [-π/2, π/2] | 100 / 15.1<br>(119 / 19.1) | 211 / 55.0<br>(230 / 59.2) | 212 / 55.1<br>(230 / 59.7) | 213 / 54.1<br>(231 / 58.9) |
| | All (log-uniform) | 72.4 / 12.1<br>(77.0 / 13.1) | 166 / 42.1<br>(172 / 43.7) | 166 / 42.3<br>(172 / 43.6) | 167 / 41.7<br>(173 / 43.5) |
| `mathri_sechf_cr_x8` | [-π/2, π/2] | 172 / 16.4<br>(202 / 19.3) | 297 / 36.0<br>(331 / 39.8) | 299 / 36.2<br>(332 / 40.1) | 307 / 37.2<br>(341 / 41.2) |
| | All (log-uniform) | 144 / 13.2<br>(159 / 14.7) | 258 / 30.7<br>(275 / 33.0) | 258 / 30.9<br>(275 / 33.1) | 268 / 31.9<br>(285 / 34.2) |
| `mathri_sechf_cr_x16` | [-π/2, π/2] | 331 / 18.9<br>(362 / 21.3) | 471 / 28.9<br>(502 / 30.8) | 473 / 29.0<br>(504 / 30.9) | 484 / 29.4<br>(517 / 31.5) |
| | All (log-uniform) | 284 / 16.1<br>(311 / 18.1) | 430 / 26.3<br>(463 / 28.5) | 430 / 26.4<br>(464 / 28.7) | 444 / 26.9<br>(477 / 29.0) |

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
