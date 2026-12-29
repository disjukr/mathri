# `mathri_fresnel_s_*`, `mathri_fresnel_c_*`: the Fresnel integrals

`S(x) = ∫₀ˣ sin(πt²/2) dt` and `C(x) = ∫₀ˣ cos(πt²/2) dt`, odd functions that oscillate around `±1/2` with an amplitude of about `1/(π|x|)`: the functions of [`fresnel_sf` and `fresnel_cf`](fresnelf.md) in binary64.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `fresnl` | [-π/2, π/2] | 48.8 / 34.0 | 48.8 / 34.0 | 48.7 / 34.0 | 48.8 / 34.0 |
| | All (log-uniform) | 47.6 / 38.8 | 47.3 / 37.9 | 47.5 / 38.2 | 47.4 / 38.2 |
| `mathri_fresnel_s_p0` | [-π/2, π/2] | 60.4 / 17.9<br>(74.1 / 20.9) | 141 / 141<br>(154 / 155) | 141 / 142<br>(154 / 155) | 141 / 141<br>(154 / 155) |
| | All (log-uniform) | 56.7 / 8.3<br>(70.8 / 12.5) | 139 / 138<br>(149 / 151) | 139 / 140<br>(149 / 150) | 136 / 140<br>(149 / 151) |
| `mathri_fresnel_s_p0_x2` | [-π/2, π/2] | 93.2 / 23.1<br>(98.5 / 26.8) | 171 / 87.1<br>(185 / 92.8) | 172 / 86.8<br>(185 / 93.1) | 172 / 87.2<br>(185 / 93.2) |
| | All (log-uniform) | 59.7 / 8.2<br>(65.1 / 11.1) | 142 / 71.4<br>(148 / 76.5) | 142 / 71.3<br>(148 / 76.5) | 142 / 71.3<br>(147 / 76.6) |
| `mathri_fresnel_s_p0_x4` | [-π/2, π/2] | 130 / 21.2<br>(150 / 25.7) | 223 / 52.8<br>(238 / 57.5) | 223 / 52.6<br>(238 / 57.3) | 223 / 52.6<br>(239 / 57.5) |
| | All (log-uniform) | 94.6 / 9.8<br>(106 / 13.0) | 185 / 43.2<br>(199 / 47.6) | 185 / 43.2<br>(198 / 47.5) | 185 / 43.2<br>(200 / 47.5) |
| `mathri_fresnel_s_p0_x8` | [-π/2, π/2] | 174 / 17.6<br>(212 / 22.4) | 280 / 34.4<br>(313 / 38.2) | 281 / 34.3<br>(313 / 38.0) | 280 / 34.3<br>(313 / 38.1) |
| | All (log-uniform) | 134 / 11.5<br>(162 / 15.1) | 239 / 29.1<br>(261 / 31.8) | 239 / 29.1<br>(261 / 31.7) | 239 / 29.1<br>(261 / 31.7) |
| Cephes `fresnl` | [-π/2, π/2] | 50.2 / 34.0 | 49.8 / 33.0 | 50.3 / 33.0 | 50.2 / 33.0 |
| | All (log-uniform) | 52.8 / 38.8 | 52.9 / 37.4 | 52.9 / 37.5 | 52.8 / 37.4 |
| `mathri_fresnel_c_p0` | [-π/2, π/2] | 59.5 / 17.8<br>(70.6 / 20.0) | 140 / 139<br>(152 / 152) | 140 / 139<br>(152 / 152) | 140 / 139<br>(152 / 152) |
| | All (log-uniform) | 25.7 / 6.0<br>(26.3 / 6.2) | 108 / 107<br>(106 / 106) | 108 / 108<br>(109 / 109) | 106 / 107<br>(108 / 106) |
| `mathri_fresnel_c_p0_x2` | [-π/2, π/2] | 94.3 / 22.9<br>(97.2 / 25.2) | 173 / 87.4<br>(181 / 91.0) | 173 / 87.5<br>(180 / 91.0) | 173 / 87.5<br>(180 / 91.1) |
| | All (log-uniform) | 26.4 / 6.3<br>(27.2 / 6.4) | 108 / 54.0<br>(110 / 55.0) | 108 / 54.1<br>(110 / 55.0) | 108 / 54.5<br>(111 / 55.0) |
| `mathri_fresnel_c_p0_x4` | [-π/2, π/2] | 134 / 20.2<br>(140 / 22.9) | 224 / 53.5<br>(231 / 55.1) | 224 / 53.5<br>(230 / 55.2) | 224 / 53.2<br>(231 / 55.3) |
| | All (log-uniform) | 61.6 / 7.2<br>(63.7 / 8.2) | 156 / 35.4<br>(156 / 36.1) | 156 / 35.5<br>(156 / 36.1) | 156 / 35.4<br>(156 / 36.0) |
| `mathri_fresnel_c_p0_x8` | [-π/2, π/2] | 166 / 17.1<br>(184 / 19.0) | 277 / 33.7<br>(285 / 34.6) | 276 / 33.7<br>(285 / 34.6) | 277 / 33.7<br>(285 / 34.6) |
| | All (log-uniform) | 92.7 / 8.4<br>(100 / 9.4) | 196 / 23.6<br>(202 / 24.0) | 201 / 24.1<br>(202 / 24.0) | 196 / 23.8<br>(202 / 24.0) |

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
