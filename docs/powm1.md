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
| `mathri_powm1f_p0` | (0, π/2] × [-4, 4] | 72.7 / 11.1<br>(102 / 18.1) | 152 / 155<br>(183 / 183) | 152 / 155<br>(183 / 183) | 152 / 155<br>(183 / 183) |
| | All (log-uniform) | 75.6 / 57.9<br>(97.1 / 73.8) | 160 / 160<br>(183 / 182) | 160 / 160<br>(183 / 182) | 160 / 160<br>(183 / 182) |
| `mathri_powm1f_p0_x4` | (0, π/2] × [-4, 4] | 92.3 / 10.1<br>(116 / 15.0) | 184 / 46.6<br>(209 / 53.2) | 184 / 46.6<br>(210 / 53.1) | 184 / 46.7<br>(209 / 53.1) |
| | All (log-uniform) | 203 / 45.8<br>(232 / 53.5) | 288 / 72.2<br>(319 / 80.5) | 288 / 72.3<br>(319 / 80.5) | 288 / 72.5<br>(320 / 80.4) |
| `mathri_powm1f_p0_x8` | (0, π/2] × [-4, 4] | 121 / 9.3<br>(156 / 13.4) | 218 / 26.1<br>(253 / 30.5) | 218 / 26.2<br>(253 / 30.5) | 218 / 26.2<br>(254 / 30.5) |
| | All (log-uniform) | 305 / 34.7<br>(348 / 40.2) | 402 / 49.3<br>(452 / 55.1) | 402 / 49.3<br>(451 / 54.9) | 402 / 49.3<br>(451 / 55.0) |
| `mathri_powm1f_p0_x16` | (0, π/2] × [-4, 4] | 166 / 9.3<br>(216 / 12.5) | 292 / 17.8<br>(332 / 20.4) | 285 / 17.5<br>(332 / 20.3) | 293 / 17.9<br>(332 / 20.4) |
| | All (log-uniform) | 495 / 29.9<br>(594 / 36.6) | 613 / 37.8<br>(718 / 44.5) | 611 / 37.9<br>(718 / 44.6) | 612 / 37.8<br>(717 / 44.5) |
| pxfm `f_powm1` | (0, π/2] × [-4, 4] | 120 / 42.3 | 120 / 42.3 | 120 / 42.4 | 120 / 42.9 |
| | All (log-uniform) | 80.8 / 53.4 | 80.8 / 53.3 | 80.8 / 53.5 | 81.4 / 53.9 |
| `mathri_powm1_p0` | (0, π/2] × [-4, 4] | 105 / 34.0<br>(140 / 51.9) | 188 / 190<br>(221 / 220) | 187 / 189<br>(220 / 220) | 186 / 188<br>(221 / 220) |
| | All (log-uniform) | 86.8 / 75.3<br>(102 / 88.0) | 178 / 176<br>(190 / 190) | 177 / 176<br>(190 / 190) | 176 / 175<br>(190 / 190) |
| `mathri_powm1_p0_x2` | (0, π/2] × [-4, 4] | 128 / 33.3<br>(154 / 44.2) | 219 / 110<br>(244 / 125) | 215 / 109<br>(244 / 124) | 213 / 108<br>(244 / 125) |
| | All (log-uniform) | 191 / 89.7<br>(218 / 102) | 287 / 145<br>(312 / 157) | 284 / 143<br>(312 / 157) | 281 / 142<br>(311 / 157) |
| `mathri_powm1_p0_x4` | (0, π/2] × [-4, 4] | 164 / 29.0<br>(199 / 36.6) | 258 / 63.5<br>(293 / 70.8) | 258 / 62.4<br>(293 / 70.8) | 258 / 62.2<br>(292 / 70.8) |
| | All (log-uniform) | 382 / 91.5<br>(424 / 102) | 473 / 117<br>(524 / 128) | 474 / 116<br>(523 / 128) | 473 / 116<br>(524 / 129) |
| `mathri_powm1_p0_x8` | (0, π/2] × [-4, 4] | 211 / 23.2<br>(276 / 31.8) | 325 / 40.1<br>(396 / 48.8) | 326 / 39.8<br>(396 / 48.9) | 326 / 39.4<br>(396 / 48.9) |
| | All (log-uniform) | 789 / 97.8<br>(890 / 110) | 898 / 112<br>(999 / 124) | 896 / 112<br>(999 / 124) | 899 / 112<br>(996 / 124) |

## `mathri_powm1f_p0`

Within an ulp (`Mathri.Special.Powm1.F32.powm1Fn_spec`), with FMA and without, with no axiom, in binary64:

    x > 0                     RN32(expm1(y·log x))
    x < 0, y even             RN32(expm1(y·log|x|))
    x < 0, y odd              RN32(-2 - expm1(y·log|x|))

* `log` and `expm1` are the bodies of `mathri_log_p3` and `mathri_expm1_p9`. An error `δ` of the exponent `t`,
  relatively, moves `e^t - 1` by about `(1 + |t|)·δ` (`expm1_arg`); in binary32's range that is below `2^17` ulp of
  binary64 in all, against the `2^29` of a binary32 ulp.
* `x ≤ 0`, `y = 0`, the infinities and NaNs are out of line.

Outside round-to-nearest, `mathri_powm1f_p0` runs `mathri_powm1f_p0_any`: `e^T - 1`, `T = y·log|x|`, from `exp`'s table of every mode, in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Powm1/F32/P0/Any.lean)).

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
