# `mathri_ellint_1f_*`: the incomplete elliptic integral of the first kind

`ellint_1f(k, φ) = F(k, φ) = ∫₀^φ dθ/√(1 - k² sin²θ)`, of the modulus `k` and the amplitude `φ`, in the order of C++17's `std::ellint_1` (`Mathri/Special/Ellint1/Spec.lean`): for `|k| ≤ 1` and any `φ`, even in `k` and odd in `φ`. A zero or infinite `φ` gives itself. At `|k| = 1` the integral diverges for `|φ| ≥ π/2`, and the result is `±∞` (division by zero). `|k| > 1` and NaN give NaN.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_ellint_1f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Ellint1.F32.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases. The binary64 version has a page of its own ([ellint64.md](ellint64.md)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_ellint_F` | (-1, 1) × [-π/2, π/2] | 279 / 222 | 280 / 225 | 280 / 225 | 280 / 226 |
| | All (log-uniform) | 291 / 218 | 291 / 219 | 291 / 219 | 292 / 219 |
| Cephes `ellikf` | (-1, 1) × [-π/2, π/2] | 316 / 316 | 321 / 316 | 316 / 312 | 321 / 316 |
| | All (log-uniform) | 84.2 / 59.3 | 85.0 / 58.4 | 74.8 / 62.4 | 85.1 / 58.5 |
| `mathri_ellint_1f_p0` | (-1, 1) × [-π/2, π/2] | 115 / 33.9<br>(122 / 50.5) | 222 / 223<br>(244 / 245) | 221 / 223<br>(244 / 245) | 221 / 223<br>(244 / 246) |
| | All (log-uniform) | 126 / 62.3<br>(130 / 74.2) | 219 / 219<br>(234 / 235) | 219 / 219<br>(233 / 234) | 220 / 219<br>(234 / 235) |
| `mathri_ellint_1f_p0_x4` | (-1, 1) × [-π/2, π/2] | 134 / 26.7<br>(164 / 37.6) | 274 / 67.9<br>(299 / 74.8) | 274 / 67.9<br>(299 / 75.1) | 273 / 67.9<br>(299 / 75.1) |
| | All (log-uniform) | 405 / 76.2<br>(457 / 106) | 495 / 124<br>(559 / 141) | 495 / 124<br>(559 / 141) | 495 / 124<br>(560 / 141) |
| `mathri_ellint_1f_p0_x8` | (-1, 1) × [-π/2, π/2] | 206 / 23.8<br>(275 / 31.1) | 350 / 42.4<br>(379 / 45.9) | 352 / 42.4<br>(379 / 45.9) | 350 / 42.3<br>(379 / 45.9) |
| | All (log-uniform) | 763 / 87.1<br>(872 / 105) | 892 / 110<br>(984 / 122) | 893 / 110<br>(984 / 122) | 893 / 110<br>(984 / 122) |
| `mathri_ellint_1f_p0_x16` | (-1, 1) × [-π/2, π/2] | 392 / 24.1<br>(508 / 30.5) | 544 / 33.7<br>(637 / 39.2) | 543 / 33.6<br>(638 / 39.2) | 543 / 33.6<br>(638 / 39.2) |
| | All (log-uniform) | 1581 / 97.7<br>(1754 / 108) | 1738 / 109<br>(1868 / 116) | 1737 / 109<br>(1869 / 116) | 1736 / 109<br>(1867 / 117) |

## The program

In binary64, rounded once at the end. With `s = sin φ`, `c = |cos φ|`, `m = k²` and `q = 1 - m s² = c² + (1 - m)s²` (`Mathri/Special/Ellint1/F32/Core.lean`):

* Halving the angle `n` times takes the three arguments of Carlson's `R_F` close together: `n = 2`, or 6 for `q < 0.05`. Each step takes square roots only. The first uses `c` and `√q`, so nothing cancels as `q → 0`.
* The integral about the mean `A` of the three is a polynomial in `s²/A` and `m`, times `2^n·√3/√A`: of weight 12 after two halvings, 7 after six.
* That is `F/s` for `|φ| < π/2`. Beyond, `F(φ) = 2N·K ± s·(F/s)`, with `N` the multiple of `π` nearest to `φ` and `K` the same program at `s = 1`, `c = 0` (`Red.lean`, `Shell.lean`).

`sin φ` and `cos φ` come with FMA from one reduction and two rows of `mathri_sinf_cr`'s table, for `2^-12 ≤ |φ| < 2^20`, and otherwise from `mathri_sin_p9` and `mathri_cos_p9`. Below `2^-12` the result is `φ`.

[`ellint_2f`](ellint_2.md) shares all but the core and the case `|k| = 1`.

## The proof

The halving is proved for the integral itself: `F(φ) = 2F(h)` for the `h` with `sin²h` as the program computes it, by the derivative of both sides (`Mathri/Special/Real/EllInc.lean`, `EllCarl.lean`), so no property of `R_F` is needed. The series is the Taylor polynomial of `(1 - x)^(-1/2)` integrated term by term, with a proved remainder (`Mathri/Special/Real/EllSer.lean`, `EllSerT.lean`, by `tools/gen_ell_ser.py`). The core is within `4.6·10^-9` relatively, rounding errors included, and as `2N·K` and `F(r)` never cancel by more than a constant factor, the binary64 result is within `2^-26` relatively: a quarter of an ulp, to which the rounding adds a half.

## Tests

`tests/ext_ellint.c`, against Gauss's descending transformation in MPFR, in the four rounding modes.
