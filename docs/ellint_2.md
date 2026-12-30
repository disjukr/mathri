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
| `mathri_ellint_2f_p0` | (-1, 1) × [-π/2, π/2] | 152 / 52.6<br>(156 / 72.1) | 266 / 269<br>(280 / 284) | 266 / 269<br>(281 / 284) | 266 / 269<br>(280 / 284) |
| | All (log-uniform) | 139 / 71.0<br>(141 / 84.9) | 227 / 228<br>(243 / 245) | 227 / 228<br>(243 / 245) | 227 / 228<br>(243 / 245) |
| `mathri_ellint_2f_p0_x4` | (-1, 1) × [-π/2, π/2] | 183 / 37.2<br>(205 / 46.6) | 315 / 79.1<br>(330 / 82.8) | 314 / 79.3<br>(330 / 83.1) | 315 / 79.3<br>(330 / 82.9) |
| | All (log-uniform) | 453 / 88.7<br>(538 / 126) | 543 / 136<br>(645 / 163) | 543 / 136<br>(645 / 162) | 544 / 136<br>(645 / 162) |
| `mathri_ellint_2f_p0_x8` | (-1, 1) × [-π/2, π/2] | 265 / 32.6<br>(364 / 43.6) | 417 / 50.5<br>(491 / 60.0) | 417 / 50.6<br>(489 / 59.8) | 417 / 50.5<br>(491 / 60.1) |
| | All (log-uniform) | 885 / 102<br>(1078 / 129) | 1019 / 126<br>(1198 / 149) | 1019 / 126<br>(1198 / 149) | 1018 / 126<br>(1197 / 149) |
| `mathri_ellint_2f_p0_x16` | (-1, 1) × [-π/2, π/2] | 515 / 31.2<br>(744 / 45.6) | 673 / 41.8<br>(859 / 53.4) | 672 / 41.8<br>(860 / 53.4) | 673 / 41.7<br>(859 / 53.4) |
| | All (log-uniform) | 1923 / 119<br>(2353 / 146) | 2064 / 129<br>(2476 / 154) | 2066 / 129<br>(2476 / 154) | 2072 / 128<br>(2477 / 154) |

## The program

That of [`ellint_1f`](ellint_1.md) around another core (`Mathri/Special/Ellint2/F32/Core.lean`), with three halvings, or six for `q = 1 - k² sin²φ < 0.05`:

    E/s = F/s - m s²·(S + 2^n·5√5/(W√W)·Q(s²/W))

with `s = sin φ`, `m = k²`. `S` is a sum with one term from each halving, `W = x + y + 3z` of the three numbers after the last, and `Q` a polynomial: Carlson's `R_D`. The second term takes at most a constant factor off the first. At `|k| = 1`, `E/s = 1`.

## The proof

As for [`ellint_1f`](ellint_1.md#the-proof): the halving and the series are proved for the integral itself, the core is within `4.6·10^-9` relatively, and the binary64 result within `2^-26`.

## Tests

`tests/ext_ellint.c`, against Gauss's descending transformation in MPFR, in the four rounding modes.
