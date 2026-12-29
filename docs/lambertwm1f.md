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
| `mathri_lambertwm1f_p0` | [-1/e, 0) | 164 / 35.2<br>(164 / 35.8) | 243 / 242<br>(246 / 248) | 243 / 242<br>(246 / 247) | 243 / 242<br>(246 / 248) |
| | All (log-uniform) | 156 / 31.3<br>(156 / 31.4) | 236 / 238<br>(239 / 239) | 236 / 238<br>(239 / 239) | 236 / 238<br>(239 / 239) |
| `mathri_lambertwm1f_p0_x4` | [-1/e, 0) | 275 / 53.2<br>(275 / 53.3) | 359 / 92.4<br>(360 / 92.5) | 359 / 92.3<br>(360 / 92.2) | 359 / 92.2<br>(360 / 92.3) |
| | All (log-uniform) | 197 / 27.5<br>(198 / 27.6) | 280 / 70.6<br>(281 / 70.8) | 280 / 70.5<br>(278 / 70.6) | 281 / 70.7<br>(281 / 70.7) |
| `mathri_lambertwm1f_p0_x8` | [-1/e, 0) | 439 / 48.8<br>(439 / 48.8) | 535 / 66.1<br>(537 / 66.0) | 536 / 66.2<br>(536 / 66.0) | 536 / 66.2<br>(536 / 66.2) |
| | All (log-uniform) | 248 / 24.5<br>(247 / 24.3) | 340 / 42.2<br>(340 / 42.2) | 339 / 42.2<br>(339 / 42.1) | 340 / 42.3<br>(339 / 42.1) |
| `mathri_lambertwm1f_p0_x16` | [-1/e, 0) | 788 / 47.1<br>(786 / 47.2) | 896 / 55.4<br>(896 / 55.4) | 896 / 55.4<br>(895 / 55.4) | 896 / 55.4<br>(895 / 55.4) |
| | All (log-uniform) | 394 / 22.5<br>(391 / 22.4) | 498 / 30.7<br>(498 / 30.7) | 498 / 30.7<br>(499 / 30.6) | 499 / 30.7<br>(498 / 30.7) |

## The program

In binary64 on `d = x`, rounded once at the end (`wm1IR` in `Mathri/Special/Lambertw0/F32/Fn.lean`):

    -1/e ≤ x ≤ -3/16:    t = √(2(e·d + 1));  -s(-t) for t < 1/2, else -16·row_T(t)
    -3/16 < x < 0:       -16·row_M(-log(-d))

The parts, the certificates and the proof are those of [`lambertw0f`](lambertw0f.md): the polynomial `s` around `-1/e` is the same one, at `-t`. No FMA: one program for both ladders.

## Tests

`tests/ext_lambertwm1.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.
