# `mathri_log1pmx_*`: `log1pmx(x) = log(1 + x) - x`

Accurate relatively for every finite `x > -1`, however small: near `0` it is `-x²/2`, where the subtraction of a
computed `log(1 + x)` would lose every bit. `±0` give `+0`, `-1` gives `-∞` (divide-by-zero), `+∞` gives `-∞`; a
number below `-1`, `-∞` and NaN give NaN. A nonzero `x` whose `x²/2` is below the least subnormal may give a zero.

R, Boost.Math and Julia's LogExpFunctions call it `log1pmx` as well, GSL `gsl_sf_log_1plusx_mx`; some libraries call
it `logp1mx`. The binary32 `log1pmxf` is described with
[`exprel`](exprel.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#log1pmx"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1pmx.ryzen-9700x.svg" alt="log1pmx on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#log1pmx"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1pmx.apple-m4.svg" alt="log1pmx on Apple M4" width="49%"></a>
</p>

## The program

`mathri_log1pmx_p0` (`Mathri/Special/Log1pmx/F64/Fn.lean`) is within an ulp on every finite `x > -1`, with no axiom,
with FMA and without (`Mathri.Special.Log1pmx.F64.lFn_spec`):

    2^-64 ≤ |x| < 1/16          the kernel near 0
    1/16 ≤ |x|, -1 < x < 2^64   the kernel on log(1 + x)
    |x| < 2^-64                 (-x/2)·x
    x ≥ 2^64                    -x                          log(1 + x) is below half an ulp

The last two, with the special values, are out of line.

**Near 0** (`F64/Near.lean`), with `xh` the high 26 bits of `x` and `xl = x - xh`:

    p = -xh²/2                                              exact
    p + (x³·q(x) + (x + xh)·(-xl/2))                        q of degree 12

* `p + (x + xh)·(-xl/2) = -x²/2` exactly, so the rounding errors come only from the parenthesis, below `x²/32`. They
  are at most `0.16·2^-53·x²` (`nearS_spec`, by the rounding-error checker `Mathri.IR.SL`).
* `q` is the Taylor series of `(log(1 + x) - x + x²/2)/x³`, its coefficients rounded to binary64
  (`tools/gen_log1pmx.py`). Below `1/16` its truncation is within `2^-58·x²` (`tay_near`).
* The result is at least `0.45·x²` (`near_ge`), so the last sum rounds a value within a quarter ulp of it.

**From 1/16 on** (`F64/Far.lean`):

    X + T = 1 + x                                           2Sum, exact
    rh + d ≈ log X                                          the pair of `log2`'s kernel
    s + e = rh - x                                          2Sum, exact
    s + (e + (d + T/X))

* `rh + d` is within `2^-61·|log X|` (`Mathri.Special.F64.lnPair_spec`). It uses the tables of `mathri_log2_p0` (3 KB).
* `log(1 + x) - x` cancels at most a factor 40 there (`far_ratio`): the last sum is within `2^-54` relatively before
  it rounds.

There is no `_cr`: it needs a search of the hardest cases, which has not been made.

## Tests

`tests/ext_log1pmx.c` compares with MPFR (`log(1 + x) - x` with the cancelled bits added to the precision) in the four
rounding modes, on random inputs of every magnitude, close to `-1`, around the borders `2^-64`, `1/16` and `2^64`, and
on the special values (`tools/check_ext.py`).
