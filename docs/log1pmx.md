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
| `mathri_log1pmx_p0` | (-1, π/2] | 69.0 / 18.0<br>(88.1 / 29.2) | 153 / 155<br>(172 / 177) | 153 / 155<br>(172 / 177) | 153 / 155<br>(172 / 177) |
| | All (log-uniform) | 19.7 / 12.9<br>(20.5 / 13.2) | 104 / 105<br>(104 / 106) | 104 / 105<br>(104 / 106) | 104 / 106<br>(104 / 103) |
| `mathri_log1pmx_p0_x2` | (-1, π/2] | 82.0 / 15.0<br>(95.7 / 21.5) | 170 / 86.5<br>(180 / 92.0) | 170 / 86.5<br>(180 / 92.0) | 170 / 86.5<br>(180 / 92.0) |
| | All (log-uniform) | 53.4 / 15.5<br>(53.6 / 16.6) | 137 / 68.8<br>(137 / 68.9) | 137 / 68.8<br>(137 / 69.0) | 137 / 68.8<br>(137 / 69.0) |
| `mathri_log1pmx_p0_x4` | (-1, π/2] | 116 / 15.4<br>(135 / 21.1) | 206 / 49.3<br>(229 / 55.4) | 206 / 49.2<br>(229 / 55.2) | 206 / 49.2<br>(229 / 55.3) |
| | All (log-uniform) | 108 / 19.3<br>(111 / 20.2) | 199 / 46.2<br>(201 / 47.3) | 197 / 46.2<br>(201 / 47.0) | 197 / 46.2<br>(201 / 47.1) |
| `mathri_log1pmx_p0_x8` | (-1, π/2] | 158 / 15.2<br>(204 / 20.8) | 254 / 31.2<br>(305 / 37.4) | 254 / 31.1<br>(307 / 37.4) | 253 / 31.1<br>(306 / 37.4) |
| | All (log-uniform) | 193 / 21.7<br>(203 / 22.8) | 293 / 35.7<br>(310 / 38.2) | 295 / 35.8<br>(311 / 38.2) | 295 / 35.8<br>(310 / 38.0) |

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
