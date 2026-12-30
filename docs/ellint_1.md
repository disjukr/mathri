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
| `mathri_ellint_1f_p0` | (-1, 1) × [-π/2, π/2] | 114 / 34.1<br>(122 / 50.8) | 222 / 223<br>(243 / 242) | 222 / 223<br>(243 / 243) | 222 / 223<br>(243 / 242) |
| | All (log-uniform) | 122 / 56.8<br>(124 / 67.6) | 212 / 212<br>(226 / 226) | 212 / 212<br>(226 / 226) | 212 / 212<br>(226 / 226) |
| `mathri_ellint_1f_p0_x4` | (-1, 1) × [-π/2, π/2] | 143 / 26.6<br>(165 / 37.5) | 278 / 69.7<br>(293 / 74.1) | 279 / 69.7<br>(295 / 74.2) | 279 / 69.9<br>(295 / 74.2) |
| | All (log-uniform) | 379 / 71.6<br>(443 / 102) | 469 / 118<br>(545 / 137) | 469 / 118<br>(546 / 138) | 469 / 118<br>(545 / 138) |
| `mathri_ellint_1f_p0_x8` | (-1, 1) × [-π/2, π/2] | 202 / 23.9<br>(270 / 32.2) | 357 / 43.1<br>(392 / 47.8) | 356 / 43.1<br>(394 / 47.8) | 356 / 43.1<br>(392 / 47.7) |
| | All (log-uniform) | 713 / 80.9<br>(875 / 105) | 839 / 104<br>(996 / 123) | 841 / 104<br>(995 / 123) | 841 / 104<br>(996 / 123) |
| `mathri_ellint_1f_p0_x16` | (-1, 1) × [-π/2, π/2] | 378 / 23.1<br>(551 / 33.7) | 527 / 32.6<br>(671 / 41.6) | 529 / 32.7<br>(671 / 41.6) | 528 / 32.6<br>(671 / 41.5) |
| | All (log-uniform) | 1477 / 90.8<br>(1874 / 116) | 1631 / 102<br>(1994 / 124) | 1629 / 102<br>(1993 / 124) | 1632 / 102<br>(1995 / 124) |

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
