# `mathri_logcosh_*`: `log(cosh x)` in binary64

`logcosh x = log(cosh x)` (`Mathri.Special.Logcosh.logcosh`), about `x²/2` near `0` and `|x| - log 2` far out. The
binary32 functions are in [logcosh.md](logcosh.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lncosh` | [-π/2, π/2] | 125 / 32.4 | 125 / 32.0 | 125 / 32.1 | 125 / 32.0 |
| | All (log-uniform) | 61.9 / 37.7 | 61.7 / 37.5 | 61.8 / 37.5 | 61.8 / 37.5 |
| `mathri_logcosh_p0` | [-π/2, π/2] | 87.7 / 26.5<br>(123 / 46.8) | 170 / 174<br>(209 / 210) | 170 / 174<br>(206 / 210) | 170 / 174<br>(209 / 210) |
| | All (log-uniform) | 24.7 / 17.9<br>(24.9 / 18.0) | 108 / 111<br>(108 / 111) | 109 / 111<br>(108 / 109) | 107 / 111<br>(108 / 109) |
| `mathri_logcosh_p0_x2` | [-π/2, π/2] | 127 / 28.6<br>(162 / 41.9) | 211 / 106<br>(247 / 125) | 211 / 106<br>(247 / 125) | 211 / 106<br>(247 / 125) |
| | All (log-uniform) | 32.8 / 11.7<br>(33.0 / 11.7) | 115 / 58.7<br>(115 / 58.4) | 114 / 58.1<br>(115 / 58.7) | 114 / 57.5<br>(115 / 58.9) |
| `mathri_logcosh_p0_x4` | [-π/2, π/2] | 173 / 29.2<br>(224 / 41.8) | 267 / 63.8<br>(317 / 76.5) | 267 / 63.8<br>(316 / 76.5) | 267 / 63.9<br>(316 / 76.4) |
| | All (log-uniform) | 52.2 / 5.8<br>(52.9 / 5.9) | 147 / 33.5<br>(147 / 33.6) | 147 / 33.5<br>(147 / 33.6) | 148 / 33.6<br>(148 / 33.6) |
| `mathri_logcosh_p0_x8` | [-π/2, π/2] | 238 / 25.4<br>(319 / 35.7) | 346 / 42.2<br>(418 / 51.3) | 346 / 42.3<br>(418 / 51.4) | 346 / 42.3<br>(419 / 51.3) |
| | All (log-uniform) | 68.2 / 5.0<br>(72.3 / 5.3) | 175 / 20.6<br>(170 / 20.1) | 175 / 20.7<br>(170 / 20.1) | 175 / 20.7<br>(170 / 20.1) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_logcosh_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_logcosh_pN` | run `mathri_logcosh_p0` | |

Every finite input has a finite result. `±0` gives `+0`, `±∞` gives `+∞`, NaN gives NaN. The bound holds down to
underflow: a result below `2^-1022` is within a subnormal ulp. There is no `_cr` (no search of the hardest cases
has been run), no `_in` and nothing outside round-to-nearest.

## The program

On `a = |x|` (`Mathri/Special/Logcosh/F64/Fn.lean`):

    a < 2^-26      (a/2)·a                        the next term, -a⁴/12, is below half an ulp's share
    a < 1/2        h·h/2 + ((a - h)·(a + h)/2 + a⁴·P(a²))
                                                  h is a's top 26 bits, h·h/2 exact; P of degree 10
    a < 22         log(s + l), as K(s, l/s)       s + l = cosh a, a double-double from the exp kernel;
                                                  K the kernel of log with an addend
    finite a       a - log 2                      log(1 + e^(-2a)) < 2^-62
    otherwise      a                              +∞ and NaN

The FMA and FMA-free programs differ in the two kernels only (those of `exp` and of `log2`).

## The proof

* The polynomial path (`Mathri/Special/Logcosh/F64/Poly.lean`): the derivative of
  `log cosh a - a²/2 - a⁴·P(a²)` is `tanh a - a·Q(a²)`, and `sinh a - a·Q(a²)·cosh a` is, up to Taylor's
  remainders, a polynomial that a Chebyshev certificate bounds. So the approximation is within `a²/2^57`. `P` and
  the certificate are written by `tools/gen_logcosh.py`.
* The rounding errors of the paths are in `Mathri/Special/Logcosh/F64/Err.lean` (below `1/2`) and `Core.lean`
  (above), which ends in `Mathri.Special.Logcosh.F64.lcF_spec`.

## Tests

`tests/ext_logcosh64.c` compares the function and its SPMD versions with MPFR (`tools/check_ext.py`).
