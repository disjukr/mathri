# `mathri_comp_ellint_3_*`: the complete elliptic integral of the third kind in binary64

`comp_ellint_3(k, n) = Π(n, k) = ∫₀^{π/2} dθ/((1 - n sin²θ)√(1 - k² sin²θ))`, of the modulus `k` and the characteristic `n`, with the arguments and the sign of `n` of C++17's `std::comp_ellint_3(k, ν)`: for `|k| < 1` and any finite `n ≠ 1`, for `n > 1` the Cauchy principal value. The special inputs, and what other libraries give for them, are those of [`comp_ellint_3f`](comp_ellint_3.md): `n = 1` gives `+∞`, `|k| = 1` gives `+∞` for `n < 1` and `-∞` for `n > 1` (all with division by zero), `n = ∓∞` gives `±0`, and `|k| = 1` with an infinite `n`, `|k| > 1` and NaN give NaN.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_comp_ellint_3_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.CompEllint3.F64.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_ellint_Pcomp` | (-1, 1)² | 586 / 479 | 579 / 473 | 579 / 473 | 579 / 473 |
| | All (log-uniform) | 1030 / 922 | 1028 / 920 | 1028 / 921 | 1027 / 921 |
| `mathri_comp_ellint_3_p0` | (-1, 1)² | 297 / 171<br>(439 / 287) | 387 / 389<br>(521 / 523) | 387 / 389<br>(519 / 523) | 386 / 389<br>(520 / 523) |
| | All (log-uniform) | 238 / 125<br>(345 / 209) | 328 / 329<br>(425 / 428) | 327 / 329<br>(425 / 428) | 327 / 329<br>(425 / 428) |
| `mathri_comp_ellint_3_p0_x2` | (-1, 1)² | 358 / 124<br>(491 / 195) | 459 / 228<br>(592 / 295) | 458 / 227<br>(592 / 295) | 459 / 227<br>(592 / 294) |
| | All (log-uniform) | 285 / 87.0<br>(357 / 122) | 385 / 191<br>(457 / 227) | 384 / 190<br>(456 / 227) | 384 / 190<br>(457 / 227) |
| `mathri_comp_ellint_3_p0_x4` | (-1, 1)² | 509 / 114<br>(779 / 183) | 623 / 155<br>(878 / 217) | 623 / 154<br>(878 / 217) | 623 / 153<br>(878 / 217) |
| | All (log-uniform) | 334 / 67.5<br>(466 / 104) | 442 / 110<br>(569 / 140) | 442 / 109<br>(568 / 140) | 441 / 109<br>(568 / 140) |
| `mathri_comp_ellint_3_p0_x8` | (-1, 1)² | 894 / 109<br>(1444 / 176) | 1020 / 127<br>(1567 / 195) | 1018 / 126<br>(1568 / 195) | 1017 / 126<br>(1567 / 195) |
| | All (log-uniform) | 510 / 61.1<br>(808 / 96.4) | 633 / 78.5<br>(924 / 115) | 632 / 78.2<br>(924 / 115) | 632 / 78.0<br>(924 / 115) |

## The program

The arithmetic-geometric mean of `comp_ellint_3f`, in pairs of doubles: from `a = 1`, `b = √(1 - k²)`, with `g = ab/P`,

    a, b → (a + b)/2, √(ab)    P → (P + g)/2    A → (A + W/P)/2    W → (A g + W)/2

keeps the integral of `(A a² cos²θ + W P sin²θ)/((a² cos²θ + P² sin²θ)√(a² cos²θ + b² sin²θ))` over the quarter period (`cjStep`, `Mathri/Special/CompEllint3/F64/Step.lean`).

* **The start keeps `P` near `a` and `b`, however large `n` is** (`F64/Pair.lean`):

      |n| ≤ max(|k|, 2^-90)    P² = 1 - n,     A = 1,  W = 1/P     Π = J
      n > 1                    P² = 1 - k²/n,  A = 0,  W = 1/P     Π = -(k²/n) J
      the rest                 the same                           Π = (π/2)/√((1 - n) P²) - (k²/n) J

  In the last line nothing cancels for a negative `n`, and for a positive one the term taken away is at most as large as the result. `A` and `W` are taken times `P²`, which leaves every number of the state near 1.
* **The end is a short series.** The defect `E = W - P A` falls quadratically, and after the steps the rest of the integral is `(π/2)/agm(a, b)` times `A + E/(2P) + E'/(2P') + E''/(a'' + P'')`, whose terms after `A` plain doubles give (`cjD`). The mean comes from the state before it, by a polynomial (`cjK`).
* **The paths:** two steps for `|k| ≤ 27/32`, six above, those out of line. For a random `k` this is the one branch that is hard to predict. The choice among the three starts is by selects.
* **The scales.** `|n| ≥ 1` is multiplied by a power of four and `k²` split into a number near 1 and a power of two, so nothing overflows, and the result is a pair times two powers of two. They are multiplied one after the other: their product can be subnormal where the result is not.
* **`n > 1` and `|k| < 2^-537`** give `-0`: the value is below `2^-1074`.

## The proof

There is no axiom.

* The step and the start for a large `|n|` are proved for the integrals themselves (`EllGauss.lean`, `CelInt.lean` and `CelFar.lean` in `Mathri/Special/Real/`). `CelGap.lean` and `CelRun.lean` bound the defect after the steps.
* A pair is within `κ·2^-100` of what it stands for, relatively; a step takes `κ` to at most `4κ + 2^20` (`cjStep_ok`). So the pairs count for nothing beside the end.
* Before the last rounding the pair is within `0.495·2^-53` of the value after two steps and within `2^-58` after six (`compS_ok2`, `compS_ok6` in `F64/PairOk.lean`). The error is that of the doubles in the series, in proportion to the defect: the first path has it from `|k|` near `27/32`.

## Tests

`tests/ext_comp_ellint_3_64.c` compares with the sums of DLMF 19.8 in MPFR, themselves checked against sums over the definition, in the four rounding modes: random `k` and `n` of every magnitude, `k` near 1 and near `27/32`, `n` near 1, near `±k` and near `k²`, subnormal results, the ends of the program's parts, and the special inputs. The forms for lanes are compared with the scalar one.
