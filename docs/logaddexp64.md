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
| `mathri_logaddexp_p0k` | [-π/2, π/2]² | 141 / 73.7<br>(178 / 97.9) | 231 / 232<br>(265 / 265) | 229 / 230<br>(265 / 264) | 228 / 229<br>(265 / 265) |
| | All (log-uniform) | 59.8 / 36.4<br>(68.8 / 39.1) | 141 / 140<br>(150 / 149) | 140 / 139<br>(150 / 149) | 139 / 139<br>(150 / 149) |
| `mathri_logaddexp_p0k_x2` | [-π/2, π/2]² | 192 / 54.0<br>(219 / 67.2) | 282 / 142<br>(309 / 156) | 280 / 141<br>(308 / 156) | 279 / 140<br>(309 / 156) |
| | All (log-uniform) | 111 / 29.5<br>(121 / 33.9) | 196 / 97.2<br>(206 / 102) | 193 / 96.1<br>(205 / 102) | 192 / 95.8<br>(205 / 102) |
| `mathri_logaddexp_p0k_x4` | [-π/2, π/2]² | 275 / 52.2<br>(309 / 62.0) | 375 / 92.8<br>(409 / 101) | 374 / 91.9<br>(409 / 100) | 375 / 91.4<br>(410 / 100) |
| | All (log-uniform) | 170 / 30.8<br>(194 / 41.6) | 264 / 64.8<br>(291 / 69.8) | 265 / 63.8<br>(291 / 69.9) | 266 / 64.0<br>(291 / 70.0) |
| `mathri_logaddexp_p0k_x8` | [-π/2, π/2]² | 412 / 47.4<br>(472 / 54.8) | 526 / 65.6<br>(584 / 72.2) | 526 / 65.2<br>(583 / 72.1) | 526 / 65.2<br>(584 / 72.1) |
| | All (log-uniform) | 314 / 37.6<br>(371 / 44.6) | 430 / 53.4<br>(483 / 59.6) | 430 / 53.2<br>(482 / 59.7) | 429 / 53.2<br>(482 / 59.6) |

## What is promised

For all finite `x`, `y` the result of `mathri_logaddexp_pNk` is finite and within `2^N·(1 + κ)` ulp of `f = log(e^x + e^y)`,
`κ = (|x·∂f/∂x| + |y·∂f/∂y|)/|f|` ([the accuracy `_pNk`](special.md#the-accuracy-_pnk)), with no axiom, with FMA and without
(`Mathri.Special.Logaddexp.F64.P0K.Gen`).

More is proved (`Mathri.Special.Logaddexp.F64.la_spec`): the result `r` of `mathri_logaddexp_p0k` has

    |r - log(e^x + e^y)| ≤ 1 ulp + 2^-183·|max(x, y)|

It implies the promise because `κ·|f| ≥ |max(x, y)|/2` (`sens_ge`): the larger argument has at least half of the weight.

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
