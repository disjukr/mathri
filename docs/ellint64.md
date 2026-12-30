# `mathri_ellint_1_*`, `mathri_ellint_2_*`: the incomplete elliptic integrals in binary64

`ellint_1(k, φ) = F(k, φ) = ∫₀^φ dθ/√(1 - k² sin²θ)` and `ellint_2(k, φ) = E(k, φ) = ∫₀^φ √(1 - k² sin²θ) dθ`, of the modulus `k` and the amplitude `φ`, in the order of C++17's `std::ellint_1` and `std::ellint_2`: for `|k| ≤ 1` and every finite `φ`, even in `k` and odd in `φ`. The special inputs are those of [`ellint_1f`](ellint_1.md) and [`ellint_2f`](ellint_2.md): a zero or infinite `φ` gives itself, `F(±1, φ)` is `±∞` for `|φ| ≥ π/2` (division by zero), and `|k| > 1` and NaN give NaN.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_ellint_1_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Ellint1.F64.P0.Gen.p0`, `p0NoFma` | none |
| `mathri_ellint_2_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Ellint2.F64.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_ellint_F` | (-1, 1) × [-π/2, π/2] | 275 / 223 | 277 / 224 | 277 / 225 | 277 / 226 |
| | All (log-uniform) | 279 / 214 | 278 / 214 | 278 / 214 | 278 / 215 |
| Cephes `ellik` | (-1, 1) × [-π/2, π/2] | 456 / 455 | 463 / 457 | 462 / 456 | 464 / 459 |
| | All (log-uniform) | 98.9 / 82.2 | 98.6 / 80.5 | 120 / 117 | 99.9 / 82.4 |
| `mathri_ellint_1_p0` | (-1, 1) × [-π/2, π/2] | 414 / 262<br>(632 / 476) | 541 / 544<br>(771 / 771) | 541 / 542<br>(768 / 769) | 541 / 541<br>(769 / 770) |
| | All (log-uniform) | 156 / 128<br>(232 / 205) | 327 / 325<br>(406 / 406) | 325 / 324<br>(407 / 406) | 322 / 324<br>(409 / 405) |
| `mathri_ellint_1_p0_x2` | (-1, 1) × [-π/2, π/2] | 534 / 215<br>(798 / 354) | 668 / 334<br>(931 / 466) | 667 / 333<br>(931 / 465) | 666 / 333<br>(931 / 466) |
| | All (log-uniform) | 313 / 121<br>(371 / 168) | 468 / 235<br>(522 / 261) | 467 / 234<br>(521 / 261) | 467 / 234<br>(522 / 260) |
| `mathri_ellint_1_p0_x4` | (-1, 1) × [-π/2, π/2] | 868 / 205<br>(1314 / 320) | 1002 / 249<br>(1443 / 358) | 1002 / 248<br>(1442 / 358) | 1003 / 248<br>(1443 / 357) |
| | All (log-uniform) | 516 / 123<br>(592 / 145) | 655 / 162<br>(729 / 180) | 655 / 161<br>(729 / 180) | 654 / 161<br>(730 / 180) |
| `mathri_ellint_1_p0_x8` | (-1, 1) × [-π/2, π/2] | 1582 / 195<br>(2764 / 341) | 1697 / 212<br>(2902 / 362) | 1697 / 211<br>(2901 / 362) | 1698 / 211<br>(2901 / 362) |
| | All (log-uniform) | 941 / 116<br>(1411 / 174) | 1066 / 133<br>(1560 / 194) | 1066 / 133<br>(1560 / 194) | 1065 / 132<br>(1560 / 195) |
| GSL `gsl_sf_ellint_E` | (-1, 1) × [-π/2, π/2] | 435 / 360 | 435 / 360 | 435 / 359 | 435 / 360 |
| | All (log-uniform) | 425 / 384 | 434 / 393 | 433 / 394 | 433 / 393 |
| Cephes `ellie` | (-1, 1) × [-π/2, π/2] | 979 / 967 | 989 / 968 | 981 / 962 | 984 / 962 |
| | All (log-uniform) | 144 / 128 | 141 / 124 | 211 / 211 | 143 / 129 |
| `mathri_ellint_2_p0` | (-1, 1) × [-π/2, π/2] | 467 / 332<br>(734 / 643) | 604 / 604<br>(867 / 872) | 598 / 600<br>(866 / 871) | 597 / 599<br>(867 / 871) |
| | All (log-uniform) | 171 / 151<br>(259 / 255) | 340 / 342<br>(404 / 408) | 333 / 335<br>(414 / 413) | 341 / 342<br>(407 / 408) |
| `mathri_ellint_2_p0_x2` | (-1, 1) × [-π/2, π/2] | 641 / 278<br>(1045 / 504) | 767 / 383<br>(1172 / 586) | 765 / 383<br>(1172 / 586) | 765 / 382<br>(1174 / 587) |
| | All (log-uniform) | 324 / 145<br>(421 / 202) | 478 / 239<br>(541 / 270) | 476 / 238<br>(541 / 270) | 475 / 237<br>(541 / 270) |
| `mathri_ellint_2_p0_x4` | (-1, 1) × [-π/2, π/2] | 1108 / 271<br>(2083 / 505) | 1212 / 301<br>(2201 / 548) | 1212 / 300<br>(2200 / 547) | 1212 / 300<br>(2201 / 548) |
| | All (log-uniform) | 564 / 138<br>(896 / 221) | 679 / 168<br>(1049 / 260) | 678 / 167<br>(1049 / 260) | 677 / 167<br>(1050 / 260) |
| `mathri_ellint_2_p0_x8` | (-1, 1) × [-π/2, π/2] | 2050 / 252<br>(4088 / 505) | 2161 / 270<br>(4225 / 528) | 2161 / 269<br>(4225 / 528) | 2160 / 269<br>(4224 / 527) |
| | All (log-uniform) | 1052 / 129<br>(1849 / 229) | 1183 / 147<br>(2001 / 249) | 1183 / 147<br>(2001 / 249) | 1183 / 147<br>(2001 / 250) |

## The program

Gauss's descending transformation. With `a = 1`, `b = √(1 - k²)` and `Δ² = a²cos²θ + b²sin²θ`, the step

    a' = (a + b)/2    b' = √(ab)    sin φ' = (a + b)·sin φ/(a + Δ(φ))

keeps `∫₀^φ dθ/Δ`, and `∫₀^φ Δ dθ` up to terms without an integral. It converges quadratically, and when `a` and `b` are close, the rest is a short series.

* **No angle and no subtraction in a step.** The sine, the cosine and `Δ` are kept as `a·s/U`, `√C/U` and `V/U`, with one `s = sin φ` for all steps (`Mathri/Special/Real/EllGaussSt.lean`). Every step is a few sums, products and two square roots of positive numbers, in pairs of doubles (`gStep`, `F64/EllStep.lean`).
* **The last step is the cheap one.** Its corrections are so small that plain doubles give them (`F64/EllEnd.lean`).
* **The argument** is reduced as in `ci`: `φ = nπ ± r` with `sin r` and `cos r` in pairs, by the table of `sin` (`F64/EllArg.lean`). `nπ` joins the last angle, so one formula holds for every `φ`: the whole periods need no complete integral. From `2^100` on the program works on `2^-530·φ`.
* **The paths:**

      |k| ≤ 57/64 (F), 27/32 (E)    two steps; the last angle is r plus 2·arctan of a small quotient
      up to 1                       six steps; the last angle from its tangent, by a table step and a polynomial, in pairs
      1                             F: the logarithm of (1 + sin φ)/cos φ in pairs, E: 2n ± sin r
      |φ| < 2^-26                   φ

* **E** also sums `W = 1 - k²/2 - …`, the ratio of the two complete integrals, and the terms `T` with the sines. Both sums are pairs. On the first path `W` is a square, so that nothing cancels.

The first path is the same text for scalars and for lanes; the others are out of line. For a random `k` the choice of the path is the one branch that is hard to predict.

## The proof

There is no axiom.

* The step is proved for the integrals themselves, by the derivative of both sides (`gauG_step`, `gauJ_step` in `Mathri/Special/Real/EllGauss.lean`), and the end by the Taylor series of `(1 - μ·sin²θ)^(∓1/2)` with a proved remainder (`EllGaussEnd.lean`).
* A pair carries the value it stands for with a relative error in units of `2^-100`. A step takes `K` units to at most `9K + 302` (`GPr.next`), so six steps lose fewer than 30 of the 100 bits.
* The rounding errors that count are those of the last sum. The first path leaves the ulp the least room; its bounds `57/64` and `27/32` are where the proof has it.

`tools/gen_ell64_poly.py` writes the polynomials with their rounding proofs.

## Tests

`tests/ext_ellint64.c` compares with the same transformation in MPFR, with the angles, in the four rounding modes: random `k` and `φ` of every magnitude, `k` near 1 and near the ends of the paths, `φ` near the multiples of `π/2`, `|k| = 1`, and the special inputs. The forms for lanes are compared with the scalar one.
