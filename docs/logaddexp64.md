# `mathri_logaddexp_*`: binary64 `logaddexp`

`logaddexp(x, y) = log(e^x + e^y)`, for every pair of finite inputs. An input `+∞` gives `+∞`, and an input `-∞`
gives the other input as it is; a NaN gives NaN, against an infinity too. The binary32 function is on
[its own page](logaddexpf.md).

NumPy, SciPy and Julia's LogExpFunctions have it by the same name. NumPy's and the usual
`max + log1p(e^(min - max))` lose the relative accuracy where the result cancels.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_logaddexp_p0` | [-π/2, π/2]² | 141 / 74.6<br>(179 / 99.9) | 229 / 230<br>(267 / 271) | 231 / 234<br>(265 / 268) | 229 / 230<br>(266 / 269) |
| | All (log-uniform) | 61.7 / 38.7<br>(70.9 / 42.7) | 140 / 140<br>(152 / 152) | 142 / 142<br>(150 / 150) | 140 / 139<br>(151 / 150) |
| `mathri_logaddexp_p0_x2` | [-π/2, π/2]² | 192 / 54.0<br>(219 / 67.4) | 280 / 140<br>(312 / 155) | 282 / 140<br>(310 / 155) | 280 / 140<br>(310 / 155) |
| | All (log-uniform) | 111 / 29.9<br>(122 / 34.5) | 190 / 95.3<br>(205 / 102) | 193 / 95.9<br>(203 / 101) | 190 / 95.4<br>(203 / 102) |
| `mathri_logaddexp_p0_x4` | [-π/2, π/2]² | 274 / 53.4<br>(309 / 62.3) | 370 / 90.7<br>(406 / 99.6) | 371 / 91.3<br>(405 / 99.2) | 371 / 90.7<br>(405 / 99.3) |
| | All (log-uniform) | 173 / 32.1<br>(201 / 42.4) | 269 / 64.5<br>(296 / 71.9) | 271 / 65.8<br>(295 / 71.5) | 269 / 65.2<br>(295 / 71.9) |
| `mathri_logaddexp_p0_x8` | [-π/2, π/2]² | 414 / 47.7<br>(470 / 55.1) | 530 / 65.5<br>(589 / 73.0) | 531 / 65.8<br>(588 / 72.6) | 530 / 65.5<br>(588 / 72.6) |
| | All (log-uniform) | 310 / 37.7<br>(359 / 43.8) | 425 / 52.4<br>(472 / 58.6) | 426 / 52.8<br>(472 / 58.4) | 424 / 52.4<br>(472 / 58.4) |

## What is promised

For all finite `x`, `y` the result `r` of `mathri_logaddexp_p0` is finite and

    |r - log(e^x + e^y)| ≤ 1 ulp + 2^-183·|max(x, y)|

with no axiom, with FMA and without (`Mathri.Special.Logaddexp.F64.la_spec`).

The second term is there because the result is `0` on the curve `e^x + e^y = 1`. Beside it, how small the result of
a pair of binary64 numbers can be is not known. The term is below a quarter of an ulp wherever the result is above
`2^-128·|max(x, y)|`. There are about `2^62` values of `max(x, y)` below 0 whose curve point is in range, so by
chance alone the least result is near `2^-115·|max(x, y)|`: a plain one-ulp bound is very likely true. Proving it takes a
search, whose binary32 counterpart is the axiom of `logaddexpf`.

## The program

With `M = max(x, y)`, `m = min(x, y)` and `d = m - M` (`Mathri/Special/Logaddexp/F64/Fn.lean`):

    log(e^x + e^y) = M + g,    g = log(1 + e^d)

**The fast path**, for `|x|, |y| < 2^64` and `d > -690`:

    dh + dl = m - M                                         2Sum, exact
    Eh + El ≈ e^d                                           `exp`'s kernel
    g ≈ log X + (T + El)/X,    X + T = 1 + Eh exactly       d > -24, by `log2`'s kernel
    g ≈ Eh + (El - Eh²/2)                                   d ≤ -24
    s + r = M + g.hi                                        2Sum, exact
    s + (r + g.lo)

* `g` is known to about `2^-60` of itself (`gPair_spec`). The result is within an ulp unless it cancels to below
  `2^-5·g`; those pairs go to the accurate path.

**The accurate path** (`F64/Acc.lean`), for `M < 0` close to `log(1 - e^m)`, works in 256-bit fixed point:

    S = e^m - (1 - e^M),    log(1 + S)

* `e^m` is the exponential of the accurate path of `pow_cr`, with its tables; `1 - e^M` is a Horner scheme of 46
  terms (`laQ_spec`). `S` is within `2^-62·|S| + 2^-190·|M|` (`acc_real`).
* The leading bits of `S` become a pair of binary64 numbers. The result is that pair below `2^-64`, and
  `log1pmx`'s kernel gives `log(1 + S)` above (`out_spec`).

**Out of line** besides: `|M| < 2^-900`, where the sum `M + e^m` is formed at the scale `2^400`; the pairs with
`d ≤ -690` or an input past `2^64`, whose result is `M`; and the infinities and NaNs.

It uses the tables of `mathri_log2_p0` (3 KB), of `exp2` (2 KB) and of the accurate path of `pow_cr` (8 KB).

## Tests

`tests/ext_logaddexp64.c` compares with MPFR at 700 bits in the four rounding modes: random pairs of every magnitude;
the borders `d = -24`, `d = -690` and `|M| = 2^64`; tiny maxima; and for random `x` the binary64 numbers on either
side of `log(1 - e^x)`, in both orders of the arguments. It asks for one ulp, without the second term
(`tools/check_ext.py`).
