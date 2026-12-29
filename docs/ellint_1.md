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
| `mathri_ellint_1f_p0` | (-1, 1) × [-π/2, π/2] | 115 / 35.5<br>(122 / 50.8) | 222 / 225<br>(239 / 240) | 222 / 224<br>(239 / 240) | 222 / 224<br>(239 / 240) |
| | All (log-uniform) | 129 / 62.6<br>(130 / 74.7) | 220 / 220<br>(233 / 235) | 220 / 220<br>(233 / 235) | 220 / 220<br>(234 / 234) |
| `mathri_ellint_1f_p0_x4` | (-1, 1) × [-π/2, π/2] | 138 / 31.5<br>(164 / 37.6) | 290 / 72.1<br>(297 / 73.8) | 290 / 72.0<br>(295 / 74.1) | 290 / 72.0<br>(296 / 73.9) |
| | All (log-uniform) | 410 / 78.0<br>(458 / 106) | 502 / 125<br>(561 / 141) | 501 / 125<br>(561 / 141) | 501 / 125<br>(562 / 141) |
| `mathri_ellint_1f_p0_x8` | (-1, 1) × [-π/2, π/2] | 228 / 27.7<br>(278 / 31.5) | 380 / 46.1<br>(383 / 46.2) | 379 / 46.1<br>(385 / 46.4) | 380 / 46.2<br>(384 / 46.4) |
| | All (log-uniform) | 774 / 89.2<br>(921 / 112) | 908 / 112<br>(1040 / 128) | 908 / 112<br>(1038 / 128) | 910 / 112<br>(1038 / 128) |
| `mathri_ellint_1f_p0_x16` | (-1, 1) × [-π/2, π/2] | 463 / 28.5<br>(509 / 30.7) | 607 / 37.5<br>(645 / 40.0) | 607 / 37.5<br>(646 / 40.0) | 606 / 37.4<br>(647 / 40.0) |
| | All (log-uniform) | 1638 / 101<br>(1777 / 109) | 1805 / 113<br>(1897 / 118) | 1803 / 113<br>(1907 / 118) | 1803 / 113<br>(1904 / 119) |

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
