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
| `mathri_ellint_1_p0` | (-1, 1) × [-π/2, π/2] | 416 / 263<br>(632 / 478) | 550 / 551<br>(780 / 778) | 552 / 553<br>(775 / 777) | 550 / 551<br>(776 / 777) |
| | All (log-uniform) | 159 / 132<br>(236 / 211) | 331 / 331<br>(416 / 417) | 333 / 332<br>(413 / 414) | 330 / 330<br>(421 / 415) |
| `mathri_ellint_1_p0_x2` | (-1, 1) × [-π/2, π/2] | 537 / 216<br>(800 / 356) | 670 / 334<br>(934 / 465) | 670 / 334<br>(932 / 465) | 669 / 334<br>(933 / 465) |
| | All (log-uniform) | 314 / 121<br>(374 / 169) | 467 / 234<br>(525 / 261) | 469 / 234<br>(522 / 261) | 466 / 233<br>(522 / 261) |
| `mathri_ellint_1_p0_x4` | (-1, 1) × [-π/2, π/2] | 879 / 208<br>(1332 / 325) | 1009 / 250<br>(1454 / 362) | 1008 / 250<br>(1454 / 361) | 1009 / 250<br>(1455 / 362) |
| | All (log-uniform) | 528 / 126<br>(605 / 147) | 663 / 164<br>(742 / 184) | 663 / 164<br>(742 / 183) | 663 / 163<br>(742 / 183) |
| `mathri_ellint_1_p0_x8` | (-1, 1) × [-π/2, π/2] | 1621 / 200<br>(2661 / 331) | 1737 / 217<br>(2783 / 347) | 1738 / 217<br>(2784 / 348) | 1737 / 216<br>(2783 / 347) |
| | All (log-uniform) | 979 / 121<br>(1320 / 165) | 1114 / 139<br>(1454 / 181) | 1114 / 139<br>(1452 / 181) | 1110 / 138<br>(1452 / 181) |
| GSL `gsl_sf_ellint_E` | (-1, 1) × [-π/2, π/2] | 435 / 360 | 435 / 360 | 435 / 359 | 435 / 360 |
| | All (log-uniform) | 425 / 384 | 434 / 393 | 433 / 394 | 433 / 393 |
| Cephes `ellie` | (-1, 1) × [-π/2, π/2] | 979 / 967 | 989 / 968 | 981 / 962 | 984 / 962 |
| | All (log-uniform) | 144 / 128 | 141 / 124 | 211 / 211 | 143 / 129 |
| `mathri_ellint_2_p0` | (-1, 1) × [-π/2, π/2] | 465 / 333<br>(737 / 643) | 600 / 602<br>(877 / 879) | 603 / 605<br>(875 / 877) | 601 / 604<br>(876 / 879) |
| | All (log-uniform) | 176 / 155<br>(265 / 263) | 347 / 348<br>(430 / 424) | 346 / 346<br>(427 / 427) | 344 / 345<br>(418 / 419) |
| `mathri_ellint_2_p0_x2` | (-1, 1) × [-π/2, π/2] | 647 / 281<br>(1035 / 502) | 770 / 384<br>(1166 / 582) | 772 / 384<br>(1165 / 581) | 770 / 383<br>(1165 / 582) |
| | All (log-uniform) | 326 / 145<br>(414 / 199) | 475 / 237<br>(534 / 266) | 476 / 237<br>(534 / 266) | 475 / 237<br>(535 / 266) |
| `mathri_ellint_2_p0_x4` | (-1, 1) × [-π/2, π/2] | 1142 / 280<br>(2094 / 511) | 1249 / 310<br>(2224 / 554) | 1251 / 311<br>(2224 / 554) | 1249 / 310<br>(2224 / 553) |
| | All (log-uniform) | 582 / 142<br>(906 / 223) | 696 / 172<br>(1058 / 263) | 697 / 172<br>(1058 / 263) | 697 / 172<br>(1058 / 262) |
| `mathri_ellint_2_p0_x8` | (-1, 1) × [-π/2, π/2] | 2074 / 256<br>(4088 / 507) | 2189 / 273<br>(4242 / 530) | 2190 / 273<br>(4243 / 530) | 2189 / 272<br>(4242 / 530) |
| | All (log-uniform) | 1094 / 135<br>(1879 / 233) | 1224 / 152<br>(2040 / 254) | 1225 / 153<br>(2039 / 254) | 1224 / 152<br>(2035 / 254) |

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
