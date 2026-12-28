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
| `mathri_trigammaf_p0` | (0, π/2] | 68.5 / 15.7<br>(68.4 / 15.6) | 79.2 / 16.1<br>(79.4 / 16.1) | 79.2 / 16.0<br>(79.2 / 16.1) | 79.2 / 16.1<br>(79.2 / 16.1) |
| | All (log-uniform) | 60.3 / 18.3<br>(60.2 / 18.3) | 68.0 / 20.7<br>(68.0 / 20.7) | 68.0 / 20.7<br>(68.0 / 20.7) | 68.0 / 20.6<br>(68.0 / 20.7) |
| `mathri_trigammaf_p0_x4` | (0, π/2] | 77.5 / 8.6<br>(77.1 / 9.1) | 84.3 / 9.9<br>(84.3 / 9.9) | 84.3 / 9.9<br>(84.3 / 9.9) | 84.3 / 9.9<br>(84.3 / 9.9) |
| | All (log-uniform) | 87.9 / 11.6<br>(87.9 / 11.5) | 95.7 / 13.6<br>(96.6 / 13.6) | 95.8 / 13.7<br>(96.6 / 13.8) | 95.8 / 13.8<br>(96.0 / 13.8) |
| `mathri_trigammaf_p0_x8` | (0, π/2] | 112 / 8.8<br>(111 / 8.8) | 140 / 10.1<br>(140 / 10.1) | 140 / 10.2<br>(140 / 10.2) | 140 / 10.1<br>(140 / 10.1) |
| | All (log-uniform) | 138 / 11.2<br>(138 / 11.2) | 167 / 13.8<br>(168 / 13.8) | 167 / 13.8<br>(167 / 13.9) | 167 / 13.8<br>(167 / 13.8) |
| `mathri_trigammaf_p0_x16` | (0, π/2] | 168 / 9.5<br>(166 / 9.2) | 191 / 10.3<br>(191 / 10.3) | 190 / 10.3<br>(190 / 10.3) | 190 / 10.3<br>(191 / 10.3) |
| | All (log-uniform) | 201 / 11.4<br>(201 / 11.4) | 258 / 14.7<br>(259 / 14.8) | 258 / 14.8<br>(258 / 14.8) | 259 / 14.7<br>(259 / 14.8) |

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
