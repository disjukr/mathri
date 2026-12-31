# `mathri_logaddexp_*`: binary64 `logaddexp`

`logaddexp(x, y) = log(e^x + e^y)`, for every pair of finite inputs. An input `+∞` gives `+∞`, and an input `-∞`
gives the other input as it is; a NaN gives NaN, against an infinity too. The binary32 function is on
[its own page](logaddexpf.md).

NumPy, SciPy and Julia's LogExpFunctions have it by the same name. NumPy's and the usual
`max + log1p(e^(min - max))` lose the relative accuracy where the result cancels.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#logaddexp"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logaddexp.ryzen-9700x.svg" alt="logaddexp on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#logaddexp"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logaddexp.apple-m4.svg" alt="logaddexp on Apple M4" width="49%"></a>
</p>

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
