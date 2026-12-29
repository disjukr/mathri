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

Not measured yet.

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
