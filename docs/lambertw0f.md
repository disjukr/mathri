# `mathri_lambertw0f_*`: the principal branch of Lambert's `W`

`lambertw0f(x) = W₀(x)`, the `y ≥ -1` with `y·e^y = x`, for `x ≥ -1/e` (`Mathri/Special/Lambertw0/Spec.lean`): `±0` give `±0`, `+∞` gives `+∞`, and `x < -1/e`, `-∞` and NaN give NaN (invalid, but for NaN). No binary32 is `-1/e`, and no input overflows: the result at the greatest one is about 84.3.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_lambertw0f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Lambertw0.F32.P0.Gen.p0` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases. The binary64 version is on [its own page](lambertw0.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lambert_W0` | [-1/e, π/2] | 586 / 407 | 586 / 406 | 586 / 406 | 586 / 406 |
| | All (log-uniform) | 251 / 116 | 251 / 116 | 251 / 116 | 251 / 116 |
| `mathri_lambertw0f_p0` | [-1/e, π/2] | 166 / 37.1<br>(166 / 37.1) | 246 / 246<br>(245 / 246) | 246 / 246<br>(245 / 246) | 246 / 246<br>(245 / 246) |
| | All (log-uniform) | 179 / 33.6<br>(179 / 33.7) | 266 / 265<br>(263 / 263) | 266 / 265<br>(263 / 263) | 266 / 265<br>(263 / 263) |
| `mathri_lambertw0f_p0_x4` | [-1/e, π/2] | 251 / 44.0<br>(250 / 44.0) | 337 / 85.7<br>(337 / 85.8) | 337 / 85.8<br>(336 / 85.6) | 337 / 85.7<br>(336 / 85.5) |
| | All (log-uniform) | 254 / 40.3<br>(254 / 40.2) | 340 / 86.2<br>(340 / 86.1) | 340 / 86.2<br>(340 / 86.0) | 340 / 86.3<br>(340 / 86.1) |
| `mathri_lambertw0f_p0_x8` | [-1/e, π/2] | 410 / 43.7<br>(412 / 43.7) | 502 / 62.0<br>(502 / 61.9) | 502 / 62.1<br>(502 / 61.9) | 502 / 62.0<br>(502 / 62.0) |
| | All (log-uniform) | 386 / 35.3<br>(387 / 35.3) | 475 / 58.0<br>(475 / 57.9) | 475 / 57.9<br>(476 / 58.0) | 475 / 58.0<br>(475 / 58.0) |
| `mathri_lambertw0f_p0_x16` | [-1/e, π/2] | 762 / 45.4<br>(760 / 45.4) | 874 / 54.0<br>(871 / 54.0) | 873 / 54.0<br>(872 / 54.1) | 874 / 54.1<br>(871 / 54.1) |
| | All (log-uniform) | 578 / 33.1<br>(578 / 33.2) | 685 / 42.3<br>(685 / 42.4) | 685 / 42.4<br>(685 / 42.4) | 686 / 42.3<br>(685 / 42.4) |

## The program

In binary64 on `d = x`, rounded once at the end (`Mathri/Special/Lambertw0/F32/Fn.lean`):

    x > 1/8:             16·row_L(log d + 3)
    |x| ≤ 1/8:           d·q(4·d)
    -1/e ≤ x < -1/8:     t = √(2(e·d + 1));  -s(t) for t < 1/2, else -16·row_T(t)

`log` is `mathri_log_p0`. A row is a polynomial of degree 10 on one of eight cells per binade, chosen by the leading bits of the argument. `s` and `q` are single polynomials. `W₀` has a square-root singularity at `-1/e`, which `t` removes. No FMA: one program for both ladders.

[`lambertwm1f`](lambertwm1f.md) shares `s`, `row_T` and `t`.

## The proof

`W = W₀(x)` solves `log W + W = log x` for `x > 0`, and `w = -W` solves `log w - w = log(-x)` for `x < 0`. For the polynomial `p` of a cell, the residual of that equation is `S(v) = log p(v) ± p(v) + A(v)`, with `A` the known side. Its derivative is a rational function of `v`, so `S` is bounded by its value at the centre and a bound of `S′` over the cell: rational arithmetic, checked by the kernel (`Mathri/Special/Lambertw0/Check.lean`, the certificates in `Mathri/Special/Lambertw0/F32/Cert/`, written by `tools/gen_lambertwf.py`). A small residual then puts `p` near `W` (`near_plus`, `near_below`, `near_above` and `near_ratio` in `Mathri/Special/Lambertw0/Real.lean`). Near `-1/e` the equation is degenerate, and there `S` is bounded by a multiple of `t`.

The binary64 value is within 2<sup>-26</sup> of the result, relatively, that is a quarter of a binary32 ulp, and the rounding adds a half (`Mathri/Special/Lambertw0/F32/Val.lean`).

## Tests

`tests/ext_lambertw0.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.
