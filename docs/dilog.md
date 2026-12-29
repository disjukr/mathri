# `mathri_dilog_*`: the real dilogarithm

`Re Li₂(x) = -∫₀ˣ log|1-t|/t dt`, which is `Σ xᵏ/k²` on `[-1, 1]`: the function of [`dilogf`](dilogf.md) in binary64.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_dilog` | [-π/2, π/2] | 341 / 271 | 340 / 267 | 341 / 269 | 341 / 267 |
| | All (log-uniform) | 173 / 116 | 127 / 63.4 | 1019 / 955 | 127 / 64.0 |
| `mathri_dilog_p0` | [-π/2, π/2] | 54.0 / 12.9<br>(68.8 / 17.9) | 135 / 136<br>(151 / 152) | 135 / 136<br>(151 / 152) | 135 / 135<br>(151 / 152) |
| | All (log-uniform) | 68.4 / 23.7<br>(83.7 / 32.5) | 151 / 151<br>(169 / 167) | 151 / 151<br>(168 / 167) | 151 / 151<br>(168 / 167) |
| `mathri_dilog_p0_x2` | [-π/2, π/2] | 85.9 / 19.6<br>(97.3 / 23.8) | 172 / 87.8<br>(179 / 91.3) | 173 / 87.7<br>(179 / 91.1) | 173 / 87.6<br>(179 / 91.4) |
| | All (log-uniform) | 91.3 / 21.8<br>(106 / 30.2) | 177 / 89.3<br>(192 / 96.8) | 177 / 89.2<br>(191 / 96.8) | 177 / 89.3<br>(192 / 96.8) |
| `mathri_dilog_p0_x4` | [-π/2, π/2] | 144 / 22.0<br>(160 / 27.2) | 234 / 55.8<br>(250 / 60.3) | 234 / 55.9<br>(250 / 60.4) | 234 / 55.8<br>(250 / 60.4) |
| | All (log-uniform) | 135 / 21.2<br>(160 / 29.3) | 232 / 55.7<br>(255 / 61.8) | 232 / 55.6<br>(255 / 61.9) | 231 / 55.6<br>(255 / 62.0) |
| `mathri_dilog_p0_x8` | [-π/2, π/2] | 223 / 24.0<br>(276 / 30.4) | 324 / 39.5<br>(376 / 46.0) | 325 / 39.5<br>(375 / 45.9) | 324 / 39.5<br>(376 / 46.0) |
| | All (log-uniform) | 185 / 19.3<br>(261 / 28.4) | 293 / 35.6<br>(370 / 45.2) | 293 / 35.5<br>(369 / 45.3) | 293 / 35.6<br>(370 / 45.3) |

## What is promised

`mathri_dilog_p0` is within an ulp for every finite `x`, next to its zeros too, with no axiom. `±0` give `±0`, both infinities give `-∞` (the limits), and NaN gives NaN. The statement is `Mathri.Special.Dilog.DilogSpec64` in [`Mathri/Special/Dilog/Spec64.lean`](../Mathri/Special/Dilog/Spec64.lean), with the function of the binary32 program, defined by the integral.

There is no `_cr` and no `_in`: they need a search of the hard cases, which has not been made.

**Other libraries.** GSL's `gsl_sf_dilog` is the same function, the real part above 1 included. Cephes and SciPy have `spence(z) = Li₂(1 - z)`. For `x > 1` the complex `Li₂` also has an imaginary part, `∓π·log x`, which is not returned.

## The program

[`Mathri/Special/Dilog/F64/Fn.lean`](../Mathri/Special/Dilog/F64/Fn.lean), one text with FMA or without, with `y = 1 - x`, rounded:

    |x| < 1/16          x + x·r, r = x/4 + x²/9 + …; x itself below 2^-60
    1/8 ≤ |y| < 16      the row of y: Li₂(c + z), z = x - c exact
    |y| < 1/8           π²/6 + y·(L·(1 + y·A(y)) - (1 + y·B(y))), L = log|y|
    16 ≤ |y|            C - L²/2 - q·(1 + q·S(q)), L = log|x|, q = 1/x, C = π²/3 (x > 0) or -π²/6 (x < 0)
    otherwise           out of line: x = 1, ±∞, NaN

* **The table** has 16 intervals to each binade of `|1 - x|` in `[1/8, 16)`, on both sides of 1: `Li₂` is singular at 1 alone, so the intervals grow with the distance from it. A row holds the polynomial of `Li₂(c + z)`, its first coefficients as pairs, and `c`; the kernel is that of the rows of `erf` (`Mathri.Erf.rowKerF`). The row is found by the rounded `y`, but `z` is taken from `x`, so that the rounding costs nothing.
* **The second zero**, `12.5951703698…`. The row that has it is centered on the double next to the zero, and its constant term is `Li₂(c)` as a pair. The result is then relatively accurate on both sides of the zero.
* **Next to 1**, the reflection `Li₂(1 - t) = π²/6 - log(1 - t)·log|t| - Li₂(t)` for either sign of `t`; `1 - x` is exact there.
* **Far from 1**, the inversion. `log|t|` and `log|x|` are pairs, from the kernel of the binary64 [`log2`](log2.md) and its table.

## The proof

* The functional equations and the integral are those of the binary32 proof ([`Mathri/Special/Dilog/Real.lean`](../Mathri/Special/Dilog/Real.lean)).
* `Li₂` at a rational is enclosed in integers: a functional equation takes the argument to `|u| ≤ 1/2`, where the series is summed in fixed point ([`Encl.lean`](../Mathri/Special/Dilog/Encl.lean)).
* A row is checked against a Taylor polynomial of `Li₂` at its center. That polynomial is itself checked by `x·Li₂'(x) = -log|1 - x|`, whose right side has the series of the logarithm ([`F64/Tay.lean`](../Mathri/Special/Dilog/F64/Tay.lean)). The kernel's polynomial less the Taylor one is bounded by its coefficients, and the rounding errors by a run of the kernel on bounds (`F64/Cert/Rows0`–`Rows27`).
* The row of the zero is checked for each binade of `|x - c|`, and on the 3 doubles next to the zero one by one ([`F64/Zero.lean`](../Mathri/Special/Dilog/F64/Zero.lean), `F64/Cert/Pts`).
* The other ranges are bounded with `Mathri.IR.SL` ([`F64/Small.lean`](../Mathri/Special/Dilog/F64/Small.lean), [`Near.lean`](../Mathri/Special/Dilog/F64/Near.lean), [`Far.lean`](../Mathri/Special/Dilog/F64/Far.lean)).

`tools/gen_dilog64.py` writes the table, the straight-line programs and the data of all checks.

## Tests

[`tests/ext_dilog64.c`](../tests/ext_dilog64.c) compares every name and its SPMD versions with MPFR's `mpfr_li2` at 500 bits, in the four rounding modes, on random inputs of every magnitude, around the ends of the ranges, next to `1`, and next to the second zero.
