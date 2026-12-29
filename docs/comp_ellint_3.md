# `mathri_comp_ellint_3f_*`: the complete elliptic integral of the third kind

`comp_ellint_3f(k, n) = Π(n, k) = ∫₀^{π/2} dθ/((1 - n sin²θ)√(1 - k² sin²θ))`, of the modulus `k` and the characteristic `n`, with the arguments and the sign of `n` of C++17's `std::comp_ellint_3(k, ν)` (`Mathri/Special/CompEllint3/Spec.lean`): for `|k| < 1` and any `n ≠ 1`, for `n > 1` the Cauchy principal value.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_comp_ellint_3f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.CompEllint3.F32.P0.Gen.p0` | none |

One program without FMA serves both ladders. There is no `_cr` and no `_in`, as no search has decided the hard cases. The binary64 version is on [its own page](comp_ellint_3_64.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_ellint_Pcomp` | (-1, 1)² | 586 / 479 | 591 / 474 | 592 / 473 | 591 / 474 |
| | All (log-uniform) | 1214 / 1102 | 1218 / 1102 | 1217 / 1101 | 1218 / 1102 |
| `mathri_comp_ellint_3f_p0` | (-1, 1)² | 161 / 54.3<br>(161 / 54.8) | 248 / 250<br>(248 / 250) | 248 / 249<br>(248 / 250) | 248 / 250<br>(247 / 250) |
| | All (log-uniform) | 161 / 54.2<br>(161 / 54.3) | 248 / 249<br>(247 / 250) | 248 / 250<br>(248 / 250) | 248 / 249<br>(248 / 250) |
| `mathri_comp_ellint_3f_p0_x4` | (-1, 1)² | 169 / 21.9<br>(170 / 22.0) | 256 / 65.4<br>(256 / 66.1) | 256 / 66.4<br>(255 / 66.9) | 254 / 66.7<br>(254 / 66.7) |
| | All (log-uniform) | 168 / 21.8<br>(169 / 21.9) | 256 / 66.6<br>(254 / 66.0) | 257 / 67.0<br>(255 / 66.5) | 256 / 66.4<br>(255 / 66.4) |
| `mathri_comp_ellint_3f_p0_x8` | (-1, 1)² | 248 / 22.9<br>(248 / 22.9) | 343 / 41.7<br>(342 / 41.5) | 342 / 41.4<br>(339 / 41.5) | 343 / 41.6<br>(341 / 41.2) |
| | All (log-uniform) | 248 / 22.9<br>(248 / 22.9) | 342 / 41.6<br>(339 / 41.3) | 343 / 41.6<br>(340 / 40.8) | 342 / 41.6<br>(341 / 41.4) |
| `mathri_comp_ellint_3f_p0_x16` | (-1, 1)² | 396 / 24.4<br>(396 / 24.2) | 559 / 34.7<br>(557 / 34.4) | 559 / 34.7<br>(559 / 34.2) | 557 / 34.5<br>(560 / 34.4) |
| | All (log-uniform) | 396 / 24.4<br>(394 / 24.2) | 560 / 34.7<br>(557 / 34.5) | 560 / 34.7<br>(558 / 34.5) | 556 / 34.6<br>(561 / 34.3) |

## Special values

| Input | Result |
|---|---|
| `n = 1`, `\|k\| ≤ 1` | `+∞` (division by zero) |
| `\|k\| = 1`, finite `n < 1` | `+∞` (division by zero) |
| `\|k\| = 1`, finite `n > 1` | `-∞` (division by zero) |
| `n = -∞`, `\|k\| < 1` | `+0` |
| `n = +∞`, `\|k\| < 1` | `-0` |
| `\|k\| = 1`, `n = ±∞` | NaN (invalid) |
| `\|k\| > 1`, or a NaN | NaN |

`n = 1` is not a limit of what lies above it. For `n ≤ 1` the integrand is positive, and at `n = 1` it is `1/(cos²θ·Δ)`, whose integral up to `π/2` diverges: the only value is `+∞`, to which `Π` also grows as `n` goes to 1 from below. For `n > 1` the pole lies inside the interval, at `sin²θ = 1/n`, and the infinite areas on its two sides have opposite signs. The principal value cuts the same distance off on both and is finite, however near `n` is to 1: as `n` goes to 1 from above it tends to `K(k) - Π(k², k)`, that is `K - E/(1 - k²)`. At `n = 1` itself the pole is at the end of the interval, and there is no second side to cancel the first.

## Other libraries

The sign of `n`: the integrand has `1 - n sin²θ` here, in C++17 and in Boost (their `ν`), and `1 + n sin²θ` in GSL (`gsl_sf_ellint_Pcomp(k, n)`), whose `n` is `-n` here. SciPy has no function for `Π`; its `elliprf` and `elliprj` give it as `R_F(0, 1 - k², 1) + (n/3)·R_J(0, 1 - k², 1, 1 - n)`, with the sign used here.

What they give where they differ, by running Boost 1.74, the `std::comp_ellint_3` of GCC 11 and SciPy 1.8 at `k = 0.6` and `k = 1`, and by the source of GSL:

| Input | Here | Boost | libstdc++ | GSL | SciPy, by `elliprj` |
|---|---|---|---|---|---|
| `n > 1` | the principal value | domain error | domain error | domain error | the principal value |
| `n = 1` | `+∞` | domain error | `+∞` | domain error | NaN |
| `\|k\| = 1` | `±∞` | domain error | domain error | domain error | not tried |

## The program

In binary64, rounded once at the end. Six steps of the arithmetic-geometric mean bring `a = 1`, `b = √(1 - k²)` together, and with them

    P → (P + ab/P)/2,   A → (A + W/P)/2,   W → (A·ab/P + W)/2,

which keep the integral of `(A a² cos²θ + W P sin²θ)/((a² cos²θ + P² sin²θ)√(a² cos²θ + b² sin²θ))` over the quarter period. Once `a = b`, that integral is `(π/2)(A a + W)/(a (a + P))` whatever `P` is, so a large `|n|` takes no more steps (`Mathri/Special/CompEllint3/F32/Step.lean`).

* For `n < 1` it starts at `P = √(1 - n)`, `A = 1`, `W = 1/P`.
* For `n > 1` the principal value is `-(k²/n)` times the integral from `P = √((n - k²)/n)`, `A = 0`, `W = 1/P`.

Every number is positive and only sums, products, quotients and square roots occur, so nothing cancels, for `n` near 1 or `k` near 1 either. The two cases differ in four numbers, chosen by selects.

## The proof

A step is Landen's substitution (`Mathri/Special/Real/CelInt.lean`): it carries the new integrand to the mean of the old one and of its image under `tan ψ = (a/b) cot θ`, which keeps the integral. At the end the integral lies between the closed form over `a` and over `b` (`CelEnd.lean`), and six steps take the ratio `a/b ≤ 2^12` to within `2^-43` of 1. `Π` is defined as the limit of the integral without `|1 - n sin²θ| < ε` (`EllP.lean`); past the pole that is `F - Π(k²/n)` and a logarithm, which is 0 at `π/2` (`CelPi.lean`). The rounding errors are at most `98318·2^-52` relatively, so the binary64 result is well within `2^-26`, a quarter of an ulp, to which the rounding adds a half.

## Tests

`tests/ext_comp_ellint_3.c`, against another form of the mean (DLMF 19.8.5 to 19.8.9) in MPFR, in the four rounding modes; the reference itself is compared with sums over the definition, principal values included.
