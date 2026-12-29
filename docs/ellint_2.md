# `mathri_ellint_2f_*`: the incomplete elliptic integral of the second kind

`ellint_2f(k, φ) = E(k, φ) = ∫₀^φ √(1 - k² sin²θ) dθ`, of the modulus `k` and the amplitude `φ`, in the order of C++17's `std::ellint_2` (`Mathri/Special/Ellint2/Spec.lean`): for `|k| ≤ 1` and any `φ`, even in `k` and odd in `φ`. A zero or infinite `φ` gives itself. `|k| > 1` and NaN give NaN.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_ellint_2f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Ellint2.F32.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases. The binary64 version has a page of its own ([ellint64.md](ellint64.md)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_ellint_E` | (-1, 1) × [-π/2, π/2] | 437 / 361 | 439 / 362 | 439 / 362 | 439 / 363 |
| | All (log-uniform) | 442 / 395 | 447 / 400 | 447 / 400 | 447 / 400 |
| Cephes `ellief` | (-1, 1) × [-π/2, π/2] | 460 / 459 | 464 / 458 | 461 / 456 | 463 / 458 |
| | All (log-uniform) | 144 / 114 | 144 / 113 | 170 / 148 | 144 / 113 |
| `mathri_ellint_2f_p0` | (-1, 1) × [-π/2, π/2] | 152 / 55.4<br>(154 / 72.2) | 266 / 271<br>(279 / 283) | 265 / 271<br>(279 / 282) | 265 / 271<br>(280 / 283) |
| | All (log-uniform) | 142 / 75.3<br>(147 / 90.3) | 235 / 235<br>(251 / 252) | 235 / 235<br>(251 / 252) | 235 / 235<br>(251 / 252) |
| `mathri_ellint_2f_p0_x4` | (-1, 1) × [-π/2, π/2] | 180 / 37.3<br>(222 / 50.2) | 308 / 77.1<br>(347 / 86.9) | 308 / 76.9<br>(348 / 86.8) | 308 / 76.8<br>(347 / 86.8) |
| | All (log-uniform) | 481 / 94.3<br>(560 / 130) | 573 / 143<br>(667 / 167) | 572 / 143<br>(668 / 168) | 573 / 143<br>(668 / 167) |
| `mathri_ellint_2f_p0_x8` | (-1, 1) × [-π/2, π/2] | 288 / 35.2<br>(357 / 41.7) | 428 / 51.9<br>(474 / 57.7) | 426 / 52.0<br>(474 / 57.7) | 427 / 51.8<br>(472 / 57.8) |
| | All (log-uniform) | 968 / 113<br>(1073 / 130) | 1096 / 136<br>(1186 / 147) | 1096 / 136<br>(1187 / 147) | 1094 / 136<br>(1184 / 147) |
| `mathri_ellint_2f_p0_x16` | (-1, 1) × [-π/2, π/2] | 550 / 33.5<br>(684 / 42.2) | 705 / 43.8<br>(817 / 50.6) | 705 / 43.9<br>(815 / 50.4) | 705 / 43.9<br>(816 / 50.5) |
| | All (log-uniform) | 2044 / 127<br>(2220 / 137) | 2205 / 138<br>(2345 / 146) | 2203 / 138<br>(2349 / 147) | 2201 / 138<br>(2347 / 147) |

## The program

That of [`ellint_1f`](ellint_1.md) around another core (`Mathri/Special/Ellint2/F32/Core.lean`), with three halvings, or six for `q = 1 - k² sin²φ < 0.05`:

    E/s = F/s - m s²·(S + 2^n·5√5/(W√W)·Q(s²/W))

with `s = sin φ`, `m = k²`. `S` is a sum with one term from each halving, `W = x + y + 3z` of the three numbers after the last, and `Q` a polynomial: Carlson's `R_D`. The second term takes at most a constant factor off the first. At `|k| = 1`, `E/s = 1`.

## The proof

As for [`ellint_1f`](ellint_1.md#the-proof): the halving and the series are proved for the integral itself, the core is within `4.6·10^-9` relatively, and the binary64 result within `2^-26`.

## Tests

`tests/ext_ellint.c`, against Gauss's descending transformation in MPFR, in the four rounding modes.
