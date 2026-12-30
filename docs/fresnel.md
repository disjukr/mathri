# `mathri_fresnel_s_*`, `mathri_fresnel_c_*`: the Fresnel integrals

`S(x) = ∫₀ˣ sin(πt²/2) dt` and `C(x) = ∫₀ˣ cos(πt²/2) dt`, odd functions that oscillate around `±1/2` with an amplitude of about `1/(π|x|)`: the functions of [`fresnel_sf` and `fresnel_cf`](fresnelf.md) in binary64.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `fresnl` | [-π/2, π/2] | 48.8 / 34.0 | 48.8 / 34.0 | 48.7 / 34.0 | 48.8 / 34.0 |
| | All (log-uniform) | 47.6 / 38.8 | 47.3 / 37.9 | 47.5 / 38.2 | 47.4 / 38.2 |
| `mathri_fresnel_s_p0` | [-π/2, π/2] | 60.0 / 17.4<br>(74.2 / 20.8) | 141 / 141<br>(154 / 154) | 141 / 141<br>(154 / 154) | 141 / 141<br>(154 / 154) |
| | All (log-uniform) | 56.8 / 8.2<br>(70.8 / 12.5) | 139 / 140<br>(152 / 152) | 139 / 139<br>(152 / 152) | 139 / 139<br>(152 / 152) |
| `mathri_fresnel_s_p0_x2` | [-π/2, π/2] | 93.0 / 22.9<br>(96.2 / 26.8) | 172 / 87.1<br>(183 / 93.2) | 172 / 87.1<br>(183 / 93.1) | 172 / 87.0<br>(183 / 93.0) |
| | All (log-uniform) | 59.8 / 8.3<br>(65.1 / 11.1) | 142 / 71.7<br>(148 / 77.1) | 142 / 71.7<br>(148 / 77.0) | 142 / 71.8<br>(148 / 77.0) |
| `mathri_fresnel_s_p0_x4` | [-π/2, π/2] | 145 / 21.4<br>(145 / 25.2) | 241 / 57.6<br>(237 / 56.9) | 240 / 57.6<br>(237 / 57.0) | 240 / 57.6<br>(237 / 57.0) |
| | All (log-uniform) | 105 / 9.7<br>(106 / 12.7) | 195 / 45.9<br>(198 / 47.1) | 194 / 45.6<br>(198 / 47.2) | 194 / 45.7<br>(198 / 47.2) |
| `mathri_fresnel_s_p0_x8` | [-π/2, π/2] | 166 / 16.6<br>(209 / 21.9) | 269 / 32.6<br>(310 / 38.0) | 269 / 32.7<br>(312 / 37.9) | 295 / 35.9<br>(309 / 37.9) |
| | All (log-uniform) | 128 / 10.5<br>(161 / 14.6) | 226 / 27.4<br>(260 / 31.7) | 226 / 27.3<br>(259 / 31.7) | 230 / 28.3<br>(259 / 31.6) |
| Cephes `fresnl` | [-π/2, π/2] | 50.2 / 34.0 | 49.8 / 33.0 | 50.3 / 33.0 | 50.2 / 33.0 |
| | All (log-uniform) | 52.8 / 38.8 | 52.9 / 37.4 | 52.9 / 37.5 | 52.8 / 37.4 |
| `mathri_fresnel_c_p0` | [-π/2, π/2] | 59.5 / 17.4<br>(70.1 / 19.7) | 140 / 140<br>(151 / 151) | 140 / 140<br>(151 / 151) | 140 / 140<br>(151 / 151) |
| | All (log-uniform) | 25.8 / 5.9<br>(26.4 / 6.2) | 108 / 107<br>(109 / 108) | 108 / 108<br>(109 / 108) | 108 / 108<br>(109 / 109) |
| `mathri_fresnel_c_p0_x2` | [-π/2, π/2] | 93.6 / 22.6<br>(95.8 / 25.2) | 175 / 87.8<br>(179 / 91.2) | 175 / 87.8<br>(179 / 91.3) | 175 / 87.7<br>(179 / 91.2) |
| | All (log-uniform) | 26.5 / 6.3<br>(27.2 / 6.4) | 108 / 54.1<br>(110 / 55.1) | 108 / 54.1<br>(110 / 55.0) | 108 / 54.1<br>(110 / 55.0) |
| `mathri_fresnel_c_p0_x4` | [-π/2, π/2] | 127 / 20.1<br>(142 / 23.6) | 221 / 52.2<br>(228 / 54.8) | 221 / 52.8<br>(228 / 55.0) | 222 / 52.2<br>(228 / 54.6) |
| | All (log-uniform) | 69.5 / 7.5<br>(64.7 / 8.3) | 157 / 35.9<br>(156 / 36.4) | 157 / 35.9<br>(156 / 36.4) | 157 / 35.8<br>(156 / 36.5) |
| `mathri_fresnel_c_p0_x8` | [-π/2, π/2] | 159 / 15.7<br>(180 / 18.5) | 269 / 32.7<br>(287 / 34.9) | 270 / 32.9<br>(287 / 35.0) | 270 / 32.6<br>(287 / 34.8) |
| | All (log-uniform) | 95.2 / 8.1<br>(104 / 9.2) | 196 / 23.4<br>(205 / 24.6) | 198 / 23.7<br>(205 / 24.7) | 201 / 23.6<br>(205 / 24.7) |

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
