# `mathri_dilog_*`: the real dilogarithm

`Re Li₂(x) = -∫₀ˣ log|1-t|/t dt`, which is `Σ xᵏ/k²` on `[-1, 1]`: the function of [`dilogf`](dilogf.md) in binary64.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_dilog` | [-π/2, π/2] | 341 / 271 | 340 / 267 | 341 / 269 | 341 / 267 |
| | All (log-uniform) | 173 / 116 | 127 / 63.4 | 1019 / 955 | 127 / 64.0 |
| `mathri_dilog_p0` | [-π/2, π/2] | 54.4 / 12.7<br>(68.8 / 17.9) | 135 / 136<br>(150 / 152) | 135 / 136<br>(151 / 152) | 135 / 136<br>(151 / 152) |
| | All (log-uniform) | 68.5 / 23.7<br>(83.7 / 32.6) | 151 / 151<br>(168 / 167) | 151 / 151<br>(168 / 167) | 152 / 151<br>(168 / 167) |
| `mathri_dilog_p0_x2` | [-π/2, π/2] | 86.9 / 19.7<br>(96.1 / 23.7) | 171 / 88.1<br>(180 / 92.8) | 170 / 88.1<br>(180 / 92.8) | 171 / 88.1<br>(180 / 92.9) |
| | All (log-uniform) | 91.3 / 21.8<br>(106 / 30.3) | 176 / 89.1<br>(192 / 97.2) | 176 / 89.1<br>(192 / 97.1) | 176 / 88.9<br>(192 / 96.9) |
| `mathri_dilog_p0_x4` | [-π/2, π/2] | 142 / 23.4<br>(160 / 27.1) | 234 / 55.8<br>(250 / 60.5) | 233 / 55.6<br>(250 / 60.4) | 234 / 55.6<br>(250 / 60.4) |
| | All (log-uniform) | 136 / 21.2<br>(160 / 29.3) | 232 / 55.7<br>(257 / 62.0) | 232 / 55.7<br>(256 / 61.9) | 231 / 55.7<br>(256 / 62.0) |
| `mathri_dilog_p0_x8` | [-π/2, π/2] | 222 / 23.8<br>(279 / 30.8) | 321 / 39.2<br>(378 / 46.1) | 322 / 39.3<br>(379 / 46.1) | 322 / 39.2<br>(380 / 46.4) |
| | All (log-uniform) | 184 / 19.3<br>(261 / 28.4) | 294 / 35.6<br>(371 / 45.2) | 294 / 35.6<br>(370 / 45.3) | 294 / 35.6<br>(374 / 45.6) |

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
