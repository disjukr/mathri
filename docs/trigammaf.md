# `mathri_trigammaf_*`: binary32 `trigamma`

`trigamma(x) = ψ₁(x)`, the second derivative of `log Γ`, is the sum of `1/(x + n)²` over `n ≥ 0`, which is how `Mathri.Special.Trigamma.psi1` defines it. `mathri_trigammaf_p0` is within one ulp for every finite `x > 0`, with no axiom. `±0` give `+∞` (the double pole, division by zero), `0 < x ≤ 2^-64` overflows, and `+∞` gives `+0`. Negative arguments are not supported: `x < 0`, `-∞` and NaN give NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_psi_1` | (0, π/2] | 128 / 33.8 | 128 / 33.4 | 128 / 33.4 | 128 / 33.4 |
| | All (log-uniform) | 126 / 34.0 | 127 / 33.1 | 127 / 32.8 | 128 / 32.9 |
| Cephes `zetaf` | (0, π/2] | 464 / 394 | 465 / 391 | 464 / 391 | 465 / 392 |
| | All (log-uniform) | 575 / 357 | 624 / 358 | 605 / 359 | 604 / 358 |
| pxfm `f_trigammaf` | (0, π/2] | 59.5 / 18.9 | 59.3 / 18.9 | 59.4 / 19.0 | 59.5 / 18.9 |
| | All (log-uniform) | 50.6 / 19.2 | 50.4 / 19.1 | 50.4 / 19.1 | 50.7 / 19.2 |
| `mathri_trigammaf_p0` | (0, π/2] | 68.2 / 16.0<br>(68.5 / 15.5) | 79.4 / 16.0<br>(79.3 / 16.0) | 79.3 / 16.0<br>(79.3 / 16.0) | 79.4 / 15.9<br>(79.2 / 16.0) |
| | All (log-uniform) | 60.3 / 18.2<br>(60.5 / 18.2) | 68.3 / 20.7<br>(68.3 / 20.6) | 68.4 / 20.6<br>(68.3 / 20.6) | 68.3 / 20.6<br>(68.3 / 20.6) |
| `mathri_trigammaf_p0_x4` | (0, π/2] | 75.1 / 8.8<br>(74.9 / 8.8) | 83.3 / 9.8<br>(83.3 / 9.8) | 83.3 / 9.8<br>(83.3 / 9.8) | 83.2 / 9.8<br>(83.4 / 9.8) |
| | All (log-uniform) | 85.7 / 11.6<br>(85.8 / 11.6) | 95.2 / 13.6<br>(94.8 / 13.6) | 94.9 / 13.6<br>(95.6 / 13.6) | 95.1 / 13.6<br>(96.4 / 13.6) |
| `mathri_trigammaf_p0_x8` | (0, π/2] | 130 / 9.2<br>(129 / 9.1) | 149 / 10.4<br>(149 / 10.4) | 149 / 10.4<br>(149 / 10.4) | 149 / 10.4<br>(149 / 10.4) |
| | All (log-uniform) | 145 / 11.1<br>(149 / 11.0) | 176 / 13.7<br>(176 / 13.7) | 176 / 13.7<br>(176 / 13.7) | 176 / 13.7<br>(176 / 13.7) |
| `mathri_trigammaf_p0_x16` | (0, π/2] | 183 / 10.2<br>(184 / 9.6) | 208 / 10.7<br>(208 / 10.7) | 208 / 10.8<br>(208 / 10.7) | 208 / 10.8<br>(208 / 10.7) |
| | All (log-uniform) | 215 / 12.6<br>(216 / 11.7) | 258 / 13.9<br>(258 / 14.0) | 258 / 14.0<br>(258 / 14.0) | 258 / 13.9<br>(258 / 14.0) |

## The program

In binary64 without FMA (`Mathri/Special/Trigamma/F32/P0/Fn.lean`), rounded once:

    x < 8        1/x² + 1/(x+1)² + … + 1/(x+7)² + G(x+8)
    otherwise    G(x)
    G(z) = 1/z + 1/(2z²) + 1/(6z³) - 1/(30z⁵) + 1/(42z⁷)

Outside round-to-nearest, `_p0` runs `mathri_trigammaf_p0_any`: the same sums in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Trigamma/F32/P0/Any.lean)).

## The proof

`G(z) - 1/(30z⁹) ≤ ψ₁(z) ≤ G(z)` for every `z > 0`, by telescoping (`Mathri.Special.Trigamma.Real`): `G(z) - G(z+1) - 1/z²` is a quotient of polynomials in `z` with positive coefficients, and so is the reverse difference for the lower bound. From `z = 8` on the truncated term is below `2^-28` of `ψ₁`. The rounding errors of the operations, all on positive values, add less than `2^-44` relatively (`Mathri.Special.Trigamma.F32.P0.Ap`). The binary64 result is within `2^-26` of `ψ₁(x)`, below half an ulp, and the last rounding stays within one.

## Tests

`tests/ext_trigamma.c` compares the public names with a sum of 40 terms and 20 terms of the asymptotic series in MPFR (`tools/check_ext.py`).
