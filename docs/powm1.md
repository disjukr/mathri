# `mathri_powm1f_*` and `mathri_powm1_*`: `powm1(x, y) = x^y - 1`

Accurate relatively also where `x^y` is near 1, for `y·log x` near 0, where `pow(x, y) - 1` loses its bits. The
domain is `pow`'s: finite `x > 0`, or finite `x < 0` with `y` an integer. Every other input gives what C's `pow`
gives there, less 1:

* `powm1(x, ±0) = 0` and `powm1(1, y) = 0` for every `x`, `y`, NaN included;
* `powm1(±0, y) = -1` for `y > 0`, an infinity for `y < 0`;
* `powm1(x, y)` is NaN for `x < 0` and a finite `y` not an integer.

An overflow gives an infinity. The sign of a zero result is not specified: `powm1f` may return `-0`.

Boost.Math, SciPy (`scipy.special.powm1`) and pxfm have it by the same name.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_powm1f` | (0, π/2] × [-4, 4] | 112 / 18.5 | — | — | — |
| | All (log-uniform) | 121 / 59.3 | — | — | — |
| `mathri_powm1f_p0` | (0, π/2] × [-4, 4] | 72.9 / 11.1<br>(102 / 18.0) | 151 / 154<br>(183 / 187) | 152 / 154<br>(184 / 187) | 152 / 154<br>(184 / 187) |
| | All (log-uniform) | 75.6 / 59.8<br>(97.3 / 75.5) | 161 / 159<br>(183 / 182) | 161 / 160<br>(183 / 182) | 161 / 159<br>(183 / 183) |
| `mathri_powm1f_p0_x4` | (0, π/2] × [-4, 4] | 93.7 / 10.5<br>(117 / 15.4) | 184 / 47.2<br>(207 / 53.1) | 184 / 47.3<br>(206 / 53.2) | 184 / 47.4<br>(207 / 53.2) |
| | All (log-uniform) | 208 / 46.6<br>(237 / 53.5) | 295 / 74.3<br>(324 / 81.2) | 294 / 74.3<br>(324 / 81.3) | 293 / 74.0<br>(324 / 81.5) |
| `mathri_powm1f_p0_x8` | (0, π/2] × [-4, 4] | 127 / 10.5<br>(152 / 13.8) | 227 / 26.8<br>(248 / 29.5) | 226 / 26.8<br>(247 / 29.5) | 226 / 26.9<br>(248 / 29.6) |
| | All (log-uniform) | 299 / 34.4<br>(343 / 40.0) | 399 / 48.7<br>(440 / 53.8) | 398 / 48.6<br>(442 / 54.0) | 400 / 48.8<br>(441 / 53.8) |
| `mathri_powm1f_p0_x16` | (0, π/2] × [-4, 4] | 170 / 9.7<br>(228 / 13.6) | 290 / 17.6<br>(352 / 21.4) | 291 / 17.6<br>(352 / 21.5) | 290 / 17.6<br>(351 / 21.5) |
| | All (log-uniform) | 535 / 32.9<br>(664 / 40.9) | 652 / 40.6<br>(776 / 48.1) | 653 / 40.7<br>(778 / 48.1) | 654 / 40.8<br>(777 / 48.2) |
| pxfm `f_powm1` | (0, π/2] × [-4, 4] | 120 / 42.3 | 120 / 42.3 | 120 / 42.4 | 120 / 42.9 |
| | All (log-uniform) | 80.8 / 53.4 | 80.8 / 53.3 | 80.8 / 53.5 | 81.4 / 53.9 |
| `mathri_powm1_p0` | (0, π/2] × [-4, 4] | 105 / 34.8<br>(139 / 53.0) | 188 / 192<br>(222 / 227) | 189 / 193<br>(220 / 225) | 186 / 191<br>(221 / 228) |
| | All (log-uniform) | 89.3 / 79.0<br>(104 / 91.5) | 175 / 175<br>(194 / 194) | 178 / 178<br>(191 / 192) | 176 / 175<br>(191 / 195) |
| `mathri_powm1_p0_x2` | (0, π/2] × [-4, 4] | 128 / 33.2<br>(151 / 43.2) | 215 / 107<br>(246 / 122) | 217 / 108<br>(244 / 123) | 214 / 107<br>(244 / 122) |
| | All (log-uniform) | 192 / 89.6<br>(217 / 101) | 284 / 141<br>(315 / 155) | 288 / 142<br>(312 / 154) | 285 / 142<br>(312 / 154) |
| `mathri_powm1_p0_x4` | (0, π/2] × [-4, 4] | 172 / 30.1<br>(201 / 37.4) | 273 / 66.7<br>(302 / 74.7) | 271 / 66.5<br>(303 / 73.5) | 271 / 65.9<br>(303 / 73.5) |
| | All (log-uniform) | 387 / 93.4<br>(422 / 103) | 495 / 122<br>(534 / 132) | 494 / 122<br>(534 / 131) | 492 / 121<br>(534 / 131) |
| `mathri_powm1_p0_x8` | (0, π/2] × [-4, 4] | 212 / 24.2<br>(282 / 33.3) | 335 / 41.5<br>(415 / 52.1) | 336 / 41.7<br>(413 / 51.8) | 334 / 41.3<br>(414 / 51.9) |
| | All (log-uniform) | 751 / 95.0<br>(846 / 107) | 867 / 109<br>(975 / 123) | 868 / 110<br>(975 / 123) | 870 / 109<br>(973 / 123) |

## `mathri_powm1f_p0`

Within an ulp (`Mathri.Special.Powm1.F32.powm1Fn_spec`), with FMA and without, with no axiom, in binary64:

    x > 0                     RN32(expm1(y·log x))
    x < 0, y even             RN32(expm1(y·log|x|))
    x < 0, y odd              RN32(-2 - expm1(y·log|x|))

* `log` and `expm1` are the bodies of `mathri_log_p3` and `mathri_expm1_p9`. An error `δ` of the exponent `t`,
  relatively, moves `e^t - 1` by about `(1 + |t|)·δ` (`expm1_arg`); in binary32's range that is below `2^17` ulp of
  binary64 in all, against the `2^29` of a binary32 ulp.
* `x ≤ 0`, `y = 0`, the infinities and NaNs are out of line.

## `mathri_powm1_p0`

Within an ulp (`Mathri.Special.Powm1.F64.powm1Fn_spec`), with FMA and without, with no axiom
(`Mathri/Special/Powm1/F64/Fn.lean`). As in `pow`,

    hn + ln ≈ log2|x|                                       `log2`'s kernel
    th + tl ≈ y·(hn + ln)

and the size of `th` decides, for `D = -1`, or `D = +1` where `x < 0` and `y` is odd (the result is then negated):

    1/8 ≤ |th| < 64           2^ie·((k + D·2^-ie) + fl),    2^(th + tl) ≈ 2^ie·(k + fl) by `exp2`'s kernel
    2^-30 ≤ |th| < 1/8        p + (q + p·(p/2 + …))
    |th| < 2^-30              y·(g + (d + g·(y·g/2)))
    |th| ≥ 64, |y| ≥ 2^64     the core of `pow`, plus D

* **The middle** (`F64/Mid.lean`): `k + D·2^-ie` is a 2Sum, exact. From `|th| = 1/8` on the sum cancels at most four
  bits, which the kernel has to spare. `D = +1` takes this path for every `|th| < 64`.
* **Near 0** (`F64/Near.lean`): `p + q ≈ (th + tl)·log 2` within `2^-59·|p|`, then the Taylor series of
  `e^t - 1`, its coefficients rounded to binary64 (`tools/gen_powm1.py`). Everything after `p` is below `p/16`, and
  the sum rounds a value within half an ulp of the result (`near_spec`, with the rounding-error checker
  `Mathri.IR.SL`).
* **Tiny exponents** (`F64/Tiny.lean`), out of line: `g + d ≈ log|x|` within `2^-63`. `e^(y·log|x|) - 1` is `y` times
  the bracket within `2^-61`, also where the result is subnormal: the product is formed with `y` scaled.
* **Far from 0** (`F64/Far.lean`), out of line: above `2^63` the 1 moves the logarithm by less than `2^-60`, so `pow`'s
  core is as close to `x^y ± 1` as to `x^y` (`mag_add`); below `2^-63` the sum rounds within an ulp.

It uses the tables of `mathri_log2_p0` (3 KB) and of `exp2` (2 KB).

There is no `_cr`: the hardest cases of the `2^64` and `2^128` pairs are not known.

## Tests

`tests/ext_powm1.c` compares with MPFR (`expm1(y·log|x|)`, or `-(exp(y·log|x|) + 1)`) in the four rounding modes:
random pairs of every magnitude; exponents `y·log2 x` drawn at will, among them the borders of the paths, tiny ones
and those near overflow; `x` next to 1 with `y` up to the largest and down to the least; negative `x` with odd, even
and fractional `y`; and the special values against C's `pow` less 1 (`tools/check_ext.py`).
