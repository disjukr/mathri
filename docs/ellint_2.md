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
| `mathri_ellint_2f_p0` | (-1, 1) × [-π/2, π/2] | 152 / 55.9<br>(156 / 72.7) | 267 / 271<br>(281 / 283) | 267 / 271<br>(281 / 283) | 267 / 271<br>(281 / 283) |
| | All (log-uniform) | 144 / 75.7<br>(147 / 90.4) | 235 / 236<br>(250 / 251) | 237 / 236<br>(250 / 251) | 236 / 236<br>(249 / 251) |
| `mathri_ellint_2f_p0_x4` | (-1, 1) × [-π/2, π/2] | 182 / 41.8<br>(222 / 50.6) | 330 / 82.2<br>(342 / 85.3) | 329 / 82.2<br>(342 / 85.0) | 330 / 82.0<br>(343 / 85.1) |
| | All (log-uniform) | 486 / 96.0<br>(564 / 131) | 578 / 144<br>(675 / 169) | 577 / 144<br>(676 / 169) | 578 / 144<br>(676 / 169) |
| `mathri_ellint_2f_p0_x8` | (-1, 1) × [-π/2, π/2] | 313 / 38.5<br>(362 / 42.4) | 457 / 55.7<br>(478 / 58.2) | 457 / 55.8<br>(477 / 58.1) | 456 / 55.7<br>(478 / 58.4) |
| | All (log-uniform) | 974 / 114<br>(1123 / 137) | 1113 / 138<br>(1235 / 153) | 1111 / 138<br>(1235 / 153) | 1112 / 138<br>(1236 / 154) |
| `mathri_ellint_2f_p0_x16` | (-1, 1) × [-π/2, π/2] | 610 / 37.5<br>(702 / 42.9) | 768 / 47.6<br>(829 / 51.4) | 768 / 47.6<br>(829 / 51.4) | 769 / 47.6<br>(827 / 51.3) |
| | All (log-uniform) | 2102 / 130<br>(2254 / 139) | 2267 / 142<br>(2371 / 148) | 2268 / 142<br>(2374 / 148) | 2270 / 142<br>(2372 / 148) |

## The program

That of [`ellint_1f`](ellint_1.md) around another core (`Mathri/Special/Ellint2/F32/Core.lean`), with three halvings, or six for `q = 1 - k² sin²φ < 0.05`:

    E/s = F/s - m s²·(S + 2^n·5√5/(W√W)·Q(s²/W))

with `s = sin φ`, `m = k²`. `S` is a sum with one term from each halving, `W = x + y + 3z` of the three numbers after the last, and `Q` a polynomial: Carlson's `R_D`. The second term takes at most a constant factor off the first. At `|k| = 1`, `E/s = 1`.

## The proof

As for [`ellint_1f`](ellint_1.md#the-proof): the halving and the series are proved for the integral itself, the core is within `4.6·10^-9` relatively, and the binary64 result within `2^-26`.

## Tests

`tests/ext_ellint.c`, against Gauss's descending transformation in MPFR, in the four rounding modes.
