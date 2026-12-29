# `mathri_fresnel_s_*`, `mathri_fresnel_c_*`: the Fresnel integrals

`S(x) = ∫₀ˣ sin(πt²/2) dt` and `C(x) = ∫₀ˣ cos(πt²/2) dt`, odd functions that oscillate around `±1/2` with an amplitude of about `1/(π|x|)`: the functions of [`fresnel_sf` and `fresnel_cf`](fresnelf.md) in binary64.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `fresnl` | [-π/2, π/2] | 48.8 / 34.0 | 48.8 / 34.0 | 48.7 / 34.0 | 48.8 / 34.0 |
| | All (log-uniform) | 47.6 / 38.8 | 47.3 / 37.9 | 47.5 / 38.2 | 47.4 / 38.2 |
| `mathri_fresnel_s_p0` | [-π/2, π/2] | 60.2 / 17.9<br>(74.0 / 20.9) | 141 / 141<br>(154 / 155) | 141 / 141<br>(154 / 155) | 141 / 141<br>(154 / 155) |
| | All (log-uniform) | 56.8 / 8.3<br>(70.9 / 12.5) | 136 / 137<br>(149 / 150) | 138 / 137<br>(149 / 150) | 136 / 137<br>(149 / 150) |
| `mathri_fresnel_s_p0_x2` | [-π/2, π/2] | 93.2 / 22.9<br>(96.6 / 26.6) | 174 / 87.0<br>(182 / 93.0) | 173 / 87.0<br>(182 / 92.8) | 173 / 87.1<br>(182 / 92.6) |
| | All (log-uniform) | 59.8 / 8.2<br>(64.9 / 11.1) | 142 / 71.9<br>(147 / 76.1) | 142 / 71.8<br>(148 / 76.9) | 142 / 71.9<br>(147 / 76.0) |
| `mathri_fresnel_s_p0_x4` | [-π/2, π/2] | 128 / 20.1<br>(147 / 24.7) | 218 / 51.5<br>(236 / 56.7) | 219 / 51.6<br>(236 / 56.6) | 218 / 51.8<br>(236 / 56.8) |
| | All (log-uniform) | 94.6 / 9.8<br>(106 / 13.0) | 185 / 43.0<br>(199 / 47.5) | 185 / 43.1<br>(199 / 47.4) | 185 / 43.1<br>(198 / 47.5) |
| `mathri_fresnel_s_p0_x8` | [-π/2, π/2] | 178 / 17.9<br>(214 / 22.4) | 292 / 35.4<br>(315 / 38.2) | 291 / 35.3<br>(314 / 38.1) | 291 / 35.3<br>(316 / 37.9) |
| | All (log-uniform) | 134 / 11.6<br>(162 / 15.3) | 240 / 28.9<br>(264 / 31.6) | 240 / 28.9<br>(264 / 31.7) | 240 / 28.9<br>(263 / 31.6) |
| Cephes `fresnl` | [-π/2, π/2] | 50.2 / 34.0 | 49.8 / 33.0 | 50.3 / 33.0 | 50.2 / 33.0 |
| | All (log-uniform) | 52.8 / 38.8 | 52.9 / 37.4 | 52.9 / 37.5 | 52.8 / 37.4 |
| `mathri_fresnel_c_p0` | [-π/2, π/2] | 59.5 / 17.6<br>(70.3 / 20.1) | 140 / 139<br>(152 / 152) | 140 / 139<br>(151 / 152) | 140 / 139<br>(152 / 152) |
| | All (log-uniform) | 25.7 / 6.0<br>(26.2 / 6.1) | 108 / 106<br>(106 / 107) | 103 / 97.1<br>(109 / 106) | 105 / 106<br>(108 / 106) |
| `mathri_fresnel_c_p0_x2` | [-π/2, π/2] | 94.0 / 22.7<br>(95.9 / 25.1) | 174 / 88.0<br>(178 / 91.5) | 174 / 88.0<br>(178 / 91.5) | 174 / 87.9<br>(179 / 91.6) |
| | All (log-uniform) | 26.4 / 6.3<br>(27.2 / 6.4) | 108 / 54.1<br>(111 / 55.5) | 108 / 54.1<br>(110 / 55.0) | 108 / 54.2<br>(111 / 55.5) |
| `mathri_fresnel_c_p0_x4` | [-π/2, π/2] | 136 / 19.7<br>(138 / 22.5) | 226 / 53.7<br>(227 / 54.5) | 226 / 54.2<br>(227 / 54.5) | 224 / 53.7<br>(227 / 54.3) |
| | All (log-uniform) | 61.7 / 7.3<br>(64.4 / 8.3) | 156 / 35.2<br>(156 / 36.4) | 156 / 35.1<br>(156 / 36.5) | 156 / 35.3<br>(156 / 36.4) |
| `mathri_fresnel_c_p0_x8` | [-π/2, π/2] | 169 / 16.8<br>(180 / 18.5) | 279 / 33.7<br>(283 / 34.4) | 278 / 33.6<br>(283 / 34.4) | 278 / 33.7<br>(283 / 34.5) |
| | All (log-uniform) | 101 / 9.2<br>(101 / 9.4) | 234 / 28.1<br>(203 / 24.1) | 233 / 28.0<br>(203 / 24.1) | 234 / 28.1<br>(202 / 24.1) |

## What is promised

`mathri_fresnel_s_p0` and `mathri_fresnel_c_p0` are within an ulp for every finite `x`, with no axiom. `±0` give `±0`, `±∞` give `±1/2`, and NaN gives NaN. The statement is `Mathri.Special.Fresnel.FresnelSpec64` in [`Mathri/Special/Fresnel/Spec64.lean`](../Mathri/Special/Fresnel/Spec64.lean), with the functions of the binary32 programs, defined by the integrals.

There is no `_cr` and no `_in`: they need a search of the inputs hardest to round, which has not been made.

**Other libraries.** Cephes `fresnl` and SciPy `fresnel` have the same normalization and return both functions, `S` first. Some books and libraries integrate `sin t²` and `cos t²` instead: `∫₀ˣ sin t² dt = √(π/2)·S(x·√(2/π))`.

## The program

[`Mathri/Special/Fresnel/F64/Fn.lean`](../Mathri/Special/Fresnel/F64/Fn.lean), one text with FMA or without, with `a = |x|`:

    a < 1/2              S: a³·(1/2 + P(a⁴)), C: a - a·(a⁴·Q(a⁴))
    1/2 ≤ a < 5.875      the row of a: S or C at c + z, z = a - c exact
    5.875 ≤ a < 2^53     1/2 - F·cos θ - G·sin θ, 1/2 + F·sin θ - G·cos θ, θ = πa²/2
    otherwise            out of line: 1/2 for the large a, a or (π/6)·a³ for the small, NaN

then the sign of `x`.

* **Small arguments.** `S` is `q/2 + t`, with `q` the rounded cube and the errors of the square and the cube in `t`. `C` needs no pair: the correction is at most 1/60 of `a`.
* **The table.** The functions oscillate as `a²` grows, so the 277 rows are for the multiples of `1/8` nearest to `a² + 1`, or to `2a` below 1. A row holds the polynomial at its center `c`, the first coefficients as pairs, and `c`; the kernel is that of the rows of `erf` (`Mathri.Erf.rowKerF`). `S` and `C` have a table each.
* **The auxiliary functions.** `F` and `G` are polynomials in `1/a⁴`, times `1/a` and `1/a³`. The quotient `1/a` is split into 26 bits and a rest, so that the leading `1/(4a)` of `F` is a pair.
* **The angle** is not rounded. Below `2^21`, `a²` is a product and its error, and the nearest integer is taken off exactly. From there on the square of the mantissa is taken modulo `2^64` as an integer; only the fraction is then rounded, where `F` is below `2^-22`.
* **The quadrant** `j` is the integer modulo 4, one more for `C`. It selects the factors of `F` and `G`, not a branch; its sign goes on the `1/2` before the sum and on the result.
* **Large arguments.** From `2^53` on, `±1/2` is within an ulp.
* **Tiny arguments.** `(π/6)·a³` is computed on the mantissa and scaled once, so that a subnormal result is rounded once more at the most. Below `2^-360`, `S` is less than the least subnormal and the result is `±0`.

## The proof

* **The table.** A row is checked against Taylor polynomials of `S` and `C` at its center. Their derivatives `A`, `B` nearly satisfy `A' = πx·B`, `B' = -πx·A`, the equations of `sin θ` and `cos θ`, so they stay near them as they are at the center ([`F64/Tay.lean`](../Mathri/Special/Fresnel/F64/Tay.lean)). The four values at the center are enclosed in integers by their series ([`Encl.lean`](../Mathri/Special/Fresnel/Encl.lean)). The kernel's polynomial less the Taylor one is bounded by its coefficients, and the rounding errors by a run of the kernel on bounds (`F64/Cert/Rows0`–`Rows34`).
* **The auxiliary functions.** As in the [binary32 proof](fresnelf.md), `S + F·cos θ + G·sin θ` and `C - F·sin θ + G·cos θ` stay constant up to the integral of two residuals. For the first 16 terms of the asymptotic series one residual is zero and the integral of the other from `5.875` on is below `2^-65` ([`Asy.lean`](../Mathri/Special/Fresnel/Asy.lean)). The values at `5.875` itself, enclosed as above, give the constant, so the limits `1/2` need no proof of their own.
* **The rest** is bounded with `Mathri.IR.SL`: [`F64/Small.lean`](../Mathri/Special/Fresnel/F64/Small.lean), [`Tiny.lean`](../Mathri/Special/Fresnel/F64/Tiny.lean), [`Reduce.lean`](../Mathri/Special/Fresnel/F64/Reduce.lean), [`Quo.lean`](../Mathri/Special/Fresnel/F64/Quo.lean), [`Trig.lean`](../Mathri/Special/Fresnel/F64/Trig.lean), [`FarRun.lean`](../Mathri/Special/Fresnel/F64/FarRun.lean) and [`Far.lean`](../Mathri/Special/Fresnel/F64/Far.lean).

`tools/gen_fresnel64.py` writes the tables, the straight-line programs and the data of all checks.

## Tests

[`tests/ext_fresnel64.c`](../tests/ext_fresnel64.c) compares every name and its SPMD versions with MPFR, by the power series below 12 and the asymptotic series above at 1000 bits, in the four rounding modes, on random inputs of every magnitude and around the ends of the ranges.
