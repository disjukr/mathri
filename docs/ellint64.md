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
| `mathri_ellint_1_p0` | (-1, 1) × [-π/2, π/2] | 414 / 262<br>(631 / 478) | 543 / 544<br>(776 / 776) | 543 / 544<br>(774 / 775) | 542 / 543<br>(778 / 778) |
| | All (log-uniform) | 159 / 132<br>(235 / 209) | 330 / 331<br>(417 / 414) | 330 / 331<br>(414 / 412) | 330 / 331<br>(412 / 412) |
| `mathri_ellint_1_p0_x2` | (-1, 1) × [-π/2, π/2] | 535 / 215<br>(799 / 354) | 664 / 333<br>(928 / 464) | 664 / 332<br>(930 / 463) | 663 / 332<br>(930 / 463) |
| | All (log-uniform) | 313 / 120<br>(372 / 168) | 466 / 234<br>(524 / 260) | 467 / 233<br>(523 / 260) | 468 / 233<br>(523 / 260) |
| `mathri_ellint_1_p0_x4` | (-1, 1) × [-π/2, π/2] | 873 / 207<br>(1330 / 325) | 1003 / 249<br>(1450 / 360) | 1002 / 249<br>(1451 / 360) | 1002 / 248<br>(1450 / 360) |
| | All (log-uniform) | 526 / 125<br>(603 / 146) | 656 / 162<br>(733 / 181) | 657 / 162<br>(733 / 181) | 657 / 162<br>(733 / 181) |
| `mathri_ellint_1_p0_x8` | (-1, 1) × [-π/2, π/2] | 1609 / 199<br>(2649 / 329) | 1727 / 215<br>(2774 / 347) | 1727 / 215<br>(2771 / 346) | 1724 / 215<br>(2772 / 346) |
| | All (log-uniform) | 965 / 119<br>(1305 / 162) | 1094 / 136<br>(1441 / 180) | 1096 / 136<br>(1444 / 180) | 1094 / 136<br>(1441 / 180) |
| GSL `gsl_sf_ellint_E` | (-1, 1) × [-π/2, π/2] | 435 / 360 | 435 / 360 | 435 / 359 | 435 / 360 |
| | All (log-uniform) | 425 / 384 | 434 / 393 | 433 / 394 | 433 / 393 |
| Cephes `ellie` | (-1, 1) × [-π/2, π/2] | 979 / 967 | 989 / 968 | 981 / 962 | 984 / 962 |
| | All (log-uniform) | 144 / 128 | 141 / 124 | 211 / 211 | 143 / 129 |
| `mathri_ellint_2_p0` | (-1, 1) × [-π/2, π/2] | 466 / 331<br>(737 / 644) | 602 / 603<br>(875 / 876) | 603 / 603<br>(875 / 876) | 601 / 603<br>(877 / 878) |
| | All (log-uniform) | 176 / 155<br>(264 / 260) | 344 / 345<br>(421 / 422) | 343 / 344<br>(417 / 418) | 343 / 343<br>(425 / 421) |
| `mathri_ellint_2_p0_x2` | (-1, 1) × [-π/2, π/2] | 645 / 280<br>(1043 / 503) | 768 / 383<br>(1171 / 585) | 769 / 383<br>(1171 / 584) | 768 / 383<br>(1172 / 584) |
| | All (log-uniform) | 325 / 145<br>(418 / 200) | 477 / 237<br>(541 / 269) | 477 / 237<br>(542 / 269) | 477 / 237<br>(542 / 269) |
| `mathri_ellint_2_p0_x4` | (-1, 1) × [-π/2, π/2] | 1136 / 277<br>(2085 / 508) | 1243 / 309<br>(2239 / 558) | 1244 / 308<br>(2214 / 551) | 1244 / 308<br>(2238 / 558) |
| | All (log-uniform) | 578 / 141<br>(902 / 222) | 695 / 171<br>(1052 / 260) | 694 / 171<br>(1052 / 260) | 696 / 171<br>(1052 / 260) |
| `mathri_ellint_2_p0_x8` | (-1, 1) × [-π/2, π/2] | 2068 / 254<br>(3931 / 487) | 2176 / 271<br>(4100 / 511) | 2176 / 271<br>(4099 / 512) | 2176 / 271<br>(4098 / 512) |
| | All (log-uniform) | 1078 / 133<br>(1691 / 209) | 1203 / 150<br>(1852 / 231) | 1204 / 150<br>(1853 / 231) | 1205 / 150<br>(1854 / 231) |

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
