# `mathri_erfcx_*`: binary64 `erfcx`

`erfcx x = e^(x²)·erfc x`, the scaled complementary error function. The binary32 function is in [erfcxf.md](erfcxf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_erfcx` | [-π/2, π/2] | 112 / 42.1 | 112 / 41.5 | 112 / 41.4 | 112 / 41.4 |
| | All (log-uniform) | 67.4 / 31.2 | 66.9 / 31.0 | 66.9 / 31.0 | 66.9 / 30.9 |
| pxfm `f_erfcx` | [-π/2, π/2] | 139 / 84.1 | 139 / 84.0 | 139 / 84.1 | 139 / 84.0 |
| | All (log-uniform) | 58.0 / 35.6 | 57.5 / 35.9 | 58.1 / 36.0 | 57.8 / 36.0 |
| `mathri_erfcx_p3` | [-π/2, π/2] | 131 / 52.1<br>(101 / 31.8) | 101 / 32.2<br>(101 / 32.1) | 101 / 32.4<br>(101 / 32.0) | 101 / 32.3<br>(101 / 32.1) |
| | All (log-uniform) | 29.5 / 24.9<br>(28.7 / 24.0) | 30.0 / 24.7<br>(30.1 / 25.5) | 30.0 / 24.8<br>(30.1 / 25.5) | 30.0 / 24.7<br>(30.0 / 25.5) |
| `mathri_erfcx_p3_x2` | [-π/2, π/2] | 230 / 74.8<br>(160 / 44.8) | 159 / 44.5<br>(159 / 44.6) | 160 / 44.5<br>(160 / 44.4) | 159 / 44.5<br>(159 / 44.5) |
| | All (log-uniform) | 54.8 / 20.5<br>(48.4 / 19.1) | 48.0 / 18.9<br>(48.0 / 18.8) | 48.1 / 18.9<br>(47.9 / 18.8) | 48.2 / 19.0<br>(47.8 / 18.8) |
| `mathri_erfcx_p3_x4` | [-π/2, π/2] | 416 / 89.0<br>(245 / 46.9) | 261 / 48.0<br>(260 / 48.1) | 260 / 48.1<br>(260 / 48.0) | 260 / 48.0<br>(260 / 48.0) |
| | All (log-uniform) | 93.5 / 16.2<br>(84.3 / 13.5) | 99.6 / 15.7<br>(99.3 / 15.5) | 99.4 / 15.7<br>(99.4 / 15.6) | 99.4 / 15.4<br>(99.6 / 15.6) |
| `mathri_erfcx_p3_x8` | [-π/2, π/2] | 796 / 96.1<br>(427 / 49.6) | 436 / 49.5<br>(436 / 50.0) | 435 / 49.7<br>(435 / 49.9) | 434 / 49.7<br>(436 / 49.9) |
| | All (log-uniform) | 144 / 15.6<br>(118 / 13.2) | 135 / 14.3<br>(139 / 14.5) | 135 / 14.3<br>(139 / 14.5) | 135 / 14.3<br>(139 / 14.5) |

## What it promises

`mathri_erfcx_p3(x)` is within 8 ulp of erfcx x = e^(x²)·erfc x for every finite binary64 x with erfcx x < 2^1024 (x ≥ -0x1.aa0f4d2e063cep+4, about -26.6287), subnormal results included (from x ≈ 2^1021 on), and +∞ below. +∞ gives +0, -∞ gives +∞, ±0 give 1 and NaN gives NaN. There is no axiom. The public names start at `_p3`: no program is proved more accurate, and no search of the hardest cases was made for a `_cr`.

## The program

One program (`Mathri.Special.Erfcx.ecFn`), without FMA, serves every target. It is proved in round-to-nearest. A second FMA-free program, within 8 ulp in every rounding mode with no axiom ([`Mathri/Special/Erfcx/F64/P3/NoFma.lean`](../Mathri/Special/Erfcx/F64/P3/NoFma.lean)), is what `mathri_erfcx_p3` runs without FMA, and outside round-to-nearest with FMA. It calls the bodies of `mathri_exp_p0` and `mathri_erfc_p0`, both without FMA:

| x | result |
|---|---|
| \|x\| < 2^-54 | 1 |
| 2^-54 ≤ \|x\| < 7/16 | exp(x·x)·erfc(x) |
| 7/16 ≤ \|x\|, x < 26, in range | exp(Xh)·((1 + Xl·(1 + Xl·(1/2 + Xl/6)))·erfc(x)) |
| 26 ≤ x < 2^30 | (C/x)·Q(32/x²), C ≈ 1/√π |
| 2^30 ≤ x | C/x |

- An error of x² is multiplied by up to 709 in e^(x²), so the square is taken as Xh + Xl (`Mathri.Erfc.c64Sq`, as in `erfc`): Xh is the exact square of the upper 26 bits of x, and Xh + Xl is within x²/2^72 of x².
- Q is the polynomial of the 13 first terms of the asymptotic expansion that `erfcxf` uses.

## The proof

The bounds are relative to erfcx x, in units of 2^-52 (an ulp is at least half a unit):

- `mainM_spec`: 1 for `exp`, 1 for `erfc`, 0.8 for the factor e^(x² - Xh) and 1/2 for each of the two products, 3.8 in all. This is the largest error, hence `_p3`.
- `smallM_spec`: 3.
- `asym64_spec`: 2.75; `far64_spec` allows for one more ulp of a subnormal result.
- Overflow (`erfcx_over64`, `erfcx_under64`): erfcx x lies between 2·e^(x²) - 1 and 2·e^(x²) for x < 0, so the last input in range follows from x² against 1023·log 2 at two neighbouring binary64.

## Tests

`tests/ext_erfcx.c` compares it with MPFR over the whole range, next to every branch, at the overflow and for subnormal results, in the scalar and SPMD versions and the four rounding modes.
