# `mathri_lambertwm1f_*`: the lower branch of Lambert's `W`

`lambertwm1f(x) = W₋₁(x)`, the `y ≤ -1` with `y·e^y = x`, for `-1/e ≤ x < 0` (`Mathri/Special/Lambertwm1/Spec.lean`): `-0` gives `-∞` (division by zero), and `+0`, `x < -1/e`, `x > 0`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: the result at the negative binary32 nearest to zero is about -108.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_lambertwm1f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Lambertwm1.F32.P0.Gen.p0` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases. The binary64 version is on [its own page](lambertwm1.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lambert_Wm1` | [-1/e, 0) | 326 / 200 | 326 / 201 | 326 / 201 | 326 / 201 |
| | All (log-uniform) | 273 / 152 | 272 / 153 | 273 / 152 | 272 / 152 |
| `mathri_lambertwm1f_p0` | [-1/e, 0) | 165 / 34.9<br>(165 / 35.0) | 246 / 245<br>(246 / 245) | 246 / 246<br>(246 / 245) | 246 / 246<br>(246 / 245) |
| | All (log-uniform) | 156 / 31.6<br>(156 / 31.4) | 236 / 240<br>(236 / 240) | 238 / 239<br>(236 / 239) | 239 / 239<br>(236 / 240) |
| `mathri_lambertwm1f_p0_x4` | [-1/e, 0) | 273 / 51.6<br>(276 / 52.0) | 357 / 91.2<br>(359 / 91.5) | 357 / 91.2<br>(359 / 91.5) | 357 / 91.2<br>(359 / 91.4) |
| | All (log-uniform) | 195 / 26.2<br>(196 / 26.2) | 278 / 70.5<br>(279 / 70.7) | 278 / 70.5<br>(279 / 70.6) | 279 / 70.7<br>(279 / 70.6) |
| `mathri_lambertwm1f_p0_x8` | [-1/e, 0) | 439 / 48.1<br>(444 / 48.6) | 527 / 65.2<br>(536 / 66.2) | 527 / 65.2<br>(537 / 66.3) | 527 / 65.3<br>(536 / 66.3) |
| | All (log-uniform) | 248 / 23.8<br>(256 / 24.3) | 336 / 41.8<br>(346 / 42.0) | 336 / 41.9<br>(346 / 41.9) | 337 / 41.7<br>(347 / 42.0) |
| `mathri_lambertwm1f_p0_x16` | [-1/e, 0) | 770 / 46.0<br>(767 / 46.0) | 879 / 54.1<br>(879 / 54.3) | 878 / 54.3<br>(878 / 54.3) | 879 / 54.3<br>(878 / 54.2) |
| | All (log-uniform) | 386 / 22.0<br>(387 / 21.9) | 494 / 30.4<br>(495 / 30.4) | 494 / 30.4<br>(495 / 30.5) | 496 / 30.5<br>(494 / 30.4) |

## The program

In binary64 on `d = x`, rounded once at the end (`wm1IR` in `Mathri/Special/Lambertw0/F32/Fn.lean`):

    -1/e ≤ x ≤ -3/16:    t = √(2(e·d + 1));  -s(-t) for t < 1/2, else -16·row_T(t)
    -3/16 < x < 0:       -16·row_M(-log(-d))

The parts, the certificates and the proof are those of [`lambertw0f`](lambertw0f.md): the polynomial `s` around `-1/e` is the same one, at `-t`. No FMA: one program for both ladders.

## Tests

`tests/ext_lambertwm1.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.
