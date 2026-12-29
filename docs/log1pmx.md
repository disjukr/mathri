# `mathri_log1pmx_*`: `log1pmx(x) = log(1 + x) - x`

Accurate relatively for every finite `x > -1`, however small: near `0` it is `-x²/2`, where the subtraction of a
computed `log(1 + x)` would lose every bit. `±0` give `+0`, `-1` gives `-∞` (divide-by-zero), `+∞` gives `-∞`; a
number below `-1`, `-∞` and NaN give NaN. A nonzero `x` whose `x²/2` is below the least subnormal may give a zero.

R, Boost.Math and Julia's LogExpFunctions call it `log1pmx` as well, GSL `gsl_sf_log_1plusx_mx`; some libraries call
it `logp1mx`. The binary32 `log1pmxf` is described with
[`exprel`](exprel.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_log1pmx` | (-1, π/2] | 103 / 42.3 | 103 / 42.7 | 103 / 42.8 | 103 / 42.8 |
| | All (log-uniform) | 84.6 / 21.9 | 84.7 / 21.6 | 84.4 / 21.6 | 84.2 / 22.5 |
| pxfm `f_log1pmx` | (-1, π/2] | 80.2 / 19.2 | 80.1 / 19.1 | 80.2 / 19.1 | 80.2 / 19.1 |
| | All (log-uniform) | 60.2 / 37.8 | 59.6 / 37.4 | 59.6 / 37.6 | 59.2 / 37.3 |
| `mathri_log1pmx_p0` | (-1, π/2] | 68.0 / 18.1<br>(87.8 / 29.2) | 153 / 154<br>(172 / 176) | 153 / 154<br>(173 / 176) | 153 / 154<br>(172 / 176) |
| | All (log-uniform) | 19.8 / 13.1<br>(20.5 / 13.2) | 102 / 105<br>(103 / 105) | 104 / 105<br>(104 / 105) | 104 / 105<br>(104 / 105) |
| `mathri_log1pmx_p0_x2` | (-1, π/2] | 82.0 / 15.0<br>(95.6 / 21.5) | 170 / 86.5<br>(180 / 91.7) | 170 / 86.5<br>(180 / 91.5) | 170 / 86.5<br>(180 / 91.4) |
| | All (log-uniform) | 52.4 / 15.4<br>(53.3 / 16.6) | 139 / 68.6<br>(138 / 68.7) | 139 / 68.6<br>(138 / 68.6) | 139 / 68.7<br>(138 / 68.6) |
| `mathri_log1pmx_p0_x4` | (-1, π/2] | 116 / 16.1<br>(136 / 21.2) | 207 / 49.7<br>(227 / 54.7) | 207 / 49.9<br>(227 / 54.5) | 207 / 49.7<br>(228 / 54.6) |
| | All (log-uniform) | 112 / 20.8<br>(113 / 21.4) | 203 / 47.9<br>(205 / 48.3) | 203 / 47.8<br>(206 / 48.3) | 203 / 47.9<br>(205 / 48.1) |
| `mathri_log1pmx_p0_x8` | (-1, π/2] | 159 / 15.5<br>(207 / 21.4) | 257 / 31.3<br>(321 / 38.7) | 257 / 31.4<br>(320 / 38.6) | 258 / 31.3<br>(319 / 38.6) |
| | All (log-uniform) | 208 / 23.9<br>(215 / 24.8) | 317 / 38.7<br>(333 / 39.6) | 317 / 38.6<br>(332 / 39.7) | 318 / 38.6<br>(332 / 39.7) |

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
