# `mathri_atan2pi_*`: binary64 `atan2pi`

`atan2pi(y, x) = atan2(y, x)/π` (C23 7.12.4.5, F.10.1.5), first argument `y`, in `(-1, 1]`. The special values are those of `atan2` divided by `π`, all exact: `atan2pi(±0, x)` is `±0` for `x` with a clear sign bit and `±1` otherwise; a finite `y ≠ 0` gives `±1/2` at `x = ±0`, `±0` at `x = +∞` and `±1` at `x = -∞`; `y = ±∞` gives `±1/2` for a finite `x`, `±1/4` at `x = +∞` and `±3/4` at `x = -∞`. A NaN in gives a NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `y`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), see [Directed rounding modes](#directed-rounding-modes).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `atan2pi` | [-1, 1]² | 122 / 43.6 | 122 / 43.9 | 122 / 44.3 | 122 / 44.4 |
| | All (log-uniform) | 385 / 357 | 374 / 361 | 371 / 358 | 376 / 363 |
| Metallic `atan2pi` | [-1, 1]² | 129 / 43.3 | 129 / 42.9 | 129 / 43.0 | 129 / 42.7 |
| | All (log-uniform) | 84.5 / 39.6 | 1520 / 1477 | 1525 / 1481 | 1519 / 1475 |
| pxfm `f_atan2pi` | [-1, 1]² | 71.9 / 18.7 | 71.9 / 18.5 | 71.9 / 18.6 | 71.9 / 18.4 |
| | All (log-uniform) | 42.8 / 23.0 | 42.9 / 22.2 | 42.9 / 22.3 | 42.7 / 21.6 |
| `mathri_atan2pi_cr` | [-1, 1]² | 73.0 / 20.8<br>(92.0 / 28.2) | 128 / 38.8<br>(163 / 54.8) | 128 / 37.6<br>(163 / 54.9) | 127 / 37.8<br>(163 / 55.3) |
| | All (log-uniform) | 44.6 / 29.4<br>(48.6 / 27.8) | 66.5 / 47.8<br>(57.3 / 32.1) | 66.3 / 47.0<br>(57.2 / 31.9) | 67.2 / 47.0<br>(57.4 / 32.4) |
| `mathri_atan2pi_cr_x2` | [-1, 1]² | 108 / 24.5<br>(118 / 29.4) | 131 / 31.0<br>(161 / 45.9) | 131 / 30.9<br>(160 / 45.9) | 131 / 30.9<br>(161 / 46.1) |
| | All (log-uniform) | 97.5 / 29.2<br>(98.7 / 30.4) | 125 / 49.6<br>(97.4 / 36.2) | 124 / 48.7<br>(97.2 / 36.0) | 125 / 49.2<br>(97.7 / 36.5) |
| `mathri_atan2pi_cr_x4` | [-1, 1]² | 150 / 24.1<br>(158 / 27.6) | 192 / 30.1<br>(215 / 40.5) | 192 / 30.0<br>(215 / 40.4) | 192 / 30.1<br>(215 / 40.6) |
| | All (log-uniform) | 154 / 24.4<br>(152 / 24.9) | 214 / 44.1<br>(180 / 36.2) | 214 / 43.8<br>(180 / 36.3) | 217 / 44.1<br>(181 / 36.8) |
| `mathri_atan2pi_cr_x8` | [-1, 1]² | 199 / 22.9<br>(218 / 24.9) | 249 / 29.0<br>(332 / 38.4) | 249 / 29.1<br>(332 / 38.2) | 250 / 29.0<br>(333 / 38.5) |
| | All (log-uniform) | 220 / 23.7<br>(231 / 25.3) | 341 / 41.9<br>(295 / 33.6) | 341 / 41.7<br>(295 / 33.5) | 347 / 42.3<br>(297 / 33.9) |
| `mathri_atan2pi_p0` | [-1, 1]² | 69.4 / 10.8<br>(83.3 / 17.7) | 126 / 30.8<br>(161 / 46.0) | 126 / 30.3<br>(161 / 46.0) | 126 / 29.7<br>(161 / 45.9) |
| | All (log-uniform) | 43.7 / 27.6<br>(47.5 / 27.8) | 63.7 / 43.9<br>(52.3 / 25.7) | 63.6 / 42.7<br>(52.3 / 25.6) | 63.5 / 42.3<br>(52.4 / 25.7) |
| `mathri_atan2pi_p0_x2` | [-1, 1]² | 92.8 / 13.5<br>(98.3 / 18.0) | 116 / 23.8<br>(146 / 38.4) | 116 / 23.6<br>(146 / 38.4) | 116 / 23.6<br>(146 / 38.3) |
| | All (log-uniform) | 92.7 / 26.6<br>(93.2 / 26.7) | 117 / 46.1<br>(84.4 / 30.2) | 116 / 45.3<br>(84.7 / 30.1) | 115 / 44.8<br>(84.6 / 30.1) |
| `mathri_atan2pi_p0_x4` | [-1, 1]² | 123 / 12.8<br>(131 / 16.9) | 158 / 22.9<br>(187 / 33.2) | 158 / 22.8<br>(187 / 33.2) | 158 / 22.8<br>(187 / 33.2) |
| | All (log-uniform) | 142 / 20.7<br>(148 / 22.1) | 191 / 39.5<br>(153 / 29.4) | 191 / 39.1<br>(152 / 29.3) | 191 / 39.0<br>(152 / 29.4) |
| `mathri_atan2pi_p0_x8` | [-1, 1]² | 141 / 12.5<br>(161 / 15.6) | 195 / 21.1<br>(273 / 30.7) | 195 / 21.1<br>(273 / 30.7) | 195 / 21.0<br>(273 / 30.7) |
| | All (log-uniform) | 196 / 20.0<br>(211 / 22.6) | 312 / 37.4<br>(236 / 26.5) | 311 / 37.0<br>(237 / 26.5) | 311 / 37.1<br>(236 / 26.5) |
| `mathri_atan2pi_p4` | [-1, 1]² | 59.1 / 9.0<br>(67.1 / 10.0) | 125 / 30.7<br>(161 / 46.0) | 125 / 30.1<br>(161 / 46.0) | 126 / 29.7<br>(161 / 45.9) |
| | All (log-uniform) | 31.0 / 26.4<br>(46.6 / 27.8) | 59.5 / 39.5<br>(52.3 / 25.8) | 59.2 / 38.3<br>(52.4 / 25.6) | 59.2 / 37.9<br>(52.4 / 25.7) |
| `mathri_atan2pi_p4_x2` | [-1, 1]² | 80.2 / 10.1<br>(88.6 / 11.6) | 116 / 23.8<br>(146 / 38.4) | 116 / 23.7<br>(146 / 38.4) | 116 / 23.6<br>(146 / 38.4) |
| | All (log-uniform) | 64.6 / 24.7<br>(91.7 / 26.3) | 108 / 41.9<br>(84.8 / 30.2) | 107 / 41.0<br>(84.8 / 30.1) | 106 / 40.4<br>(84.4 / 30.1) |
| `mathri_atan2pi_p4_x4` | [-1, 1]² | 109 / 10.4<br>(117 / 11.7) | 158 / 22.8<br>(187 / 33.3) | 158 / 22.9<br>(186 / 33.2) | 158 / 22.7<br>(187 / 33.2) |
| | All (log-uniform) | 100 / 15.8<br>(142 / 21.0) | 175 / 35.5<br>(156 / 29.8) | 175 / 35.0<br>(156 / 29.6) | 175 / 34.8<br>(156 / 29.6) |
| `mathri_atan2pi_p4_x8` | [-1, 1]² | 116 / 9.7<br>(130 / 11.0) | 195 / 21.0<br>(270 / 30.4) | 195 / 21.1<br>(270 / 30.3) | 195 / 21.1<br>(270 / 30.4) |
| | All (log-uniform) | 122 / 13.1<br>(200 / 21.1) | 281 / 33.4<br>(238 / 26.8) | 279 / 33.2<br>(237 / 26.8) | 280 / 33.2<br>(238 / 26.8) |
| `mathri_atan2pi_p6` | [-1, 1]² | 56.7 / 8.7<br>(64.5 / 9.7) | 126 / 30.4<br>(161 / 46.6) | 126 / 29.7<br>(161 / 46.5) | 126 / 29.5<br>(161 / 46.5) |
| | All (log-uniform) | 30.9 / 26.0<br>(46.7 / 27.7) | 59.5 / 39.4<br>(52.1 / 26.0) | 59.2 / 38.3<br>(52.1 / 25.8) | 59.2 / 37.9<br>(52.1 / 25.9) |
| `mathri_atan2pi_p6_x2` | [-1, 1]² | 77.5 / 9.8<br>(84.8 / 11.0) | 115 / 23.7<br>(146 / 38.4) | 115 / 23.7<br>(146 / 38.4) | 115 / 23.6<br>(146 / 38.4) |
| | All (log-uniform) | 63.6 / 24.4<br>(91.6 / 26.4) | 109 / 42.4<br>(85.1 / 30.2) | 108 / 41.4<br>(84.6 / 30.0) | 107 / 40.9<br>(84.8 / 30.2) |
| `mathri_atan2pi_p6_x4` | [-1, 1]² | 107 / 10.1<br>(114 / 11.1) | 158 / 22.9<br>(187 / 33.2) | 158 / 22.9<br>(187 / 33.2) | 158 / 22.8<br>(186 / 33.2) |
| | All (log-uniform) | 99.7 / 16.0<br>(141 / 20.9) | 175 / 35.5<br>(154 / 29.6) | 175 / 35.1<br>(155 / 29.5) | 175 / 35.1<br>(154 / 29.6) |
| `mathri_atan2pi_p6_x8` | [-1, 1]² | 114 / 9.5<br>(126 / 10.7) | 195 / 21.0<br>(269 / 30.3) | 195 / 21.0<br>(269 / 30.4) | 195 / 21.0<br>(269 / 30.4) |
| | All (log-uniform) | 121 / 12.6<br>(195 / 20.8) | 280 / 33.4<br>(241 / 26.9) | 280 / 33.2<br>(241 / 27.1) | 279 / 33.0<br>(240 / 27.1) |
| `mathri_atan2pi_p13` | [-1, 1]² | 93.5 / 16.1<br>(—) | 126 / 30.7<br>(—) | 126 / 30.0<br>(—) | 126 / 29.6<br>(—) |
| | All (log-uniform) | 32.8 / 27.7<br>(—) | 59.7 / 39.1<br>(—) | 59.4 / 38.3<br>(—) | 59.3 / 37.8<br>(—) |
| `mathri_atan2pi_p13_x2` | [-1, 1]² | 86.6 / 16.1<br>(—) | 116 / 23.7<br>(—) | 116 / 23.6<br>(—) | 116 / 23.6<br>(—) |
| | All (log-uniform) | 78.5 / 25.6<br>(—) | 109 / 42.1<br>(—) | 108 / 41.2<br>(—) | 107 / 40.8<br>(—) |
| `mathri_atan2pi_p13_x4` | [-1, 1]² | 113 / 16.1<br>(—) | 157 / 23.4<br>(—) | 157 / 23.3<br>(—) | 157 / 23.2<br>(—) |
| | All (log-uniform) | 117 / 19.1<br>(—) | 177 / 35.8<br>(—) | 178 / 35.5<br>(—) | 178 / 35.3<br>(—) |
| `mathri_atan2pi_p13_x8` | [-1, 1]² | 158 / 16.7<br>(—) | 195 / 21.1<br>(—) | 195 / 21.0<br>(—) | 195 / 21.0<br>(—) |
| | All (log-uniform) | 154 / 16.2<br>(—) | 281 / 33.6<br>(—) | 280 / 33.4<br>(—) | 279 / 33.1<br>(—) |
| `mathri_atan2pi_in` | [-1, 1]² | 78.9 / 26.3<br>(97.4 / 32.2) | 169 / 170<br>(177 / 55.4) | 168 / 168<br>(177 / 55.3) | 168 / 167<br>(177 / 55.3) |
| | All (log-uniform) | 51.0 / 30.4<br>(55.1 / 31.7) | 146 / 146<br>(87.7 / 80.5) | 145 / 145<br>(87.6 / 80.2) | 144 / 145<br>(87.7 / 80.2) |
| `mathri_atan2pi_in_x2` | [-1, 1]² | 118 / 30.1<br>(129 / 34.3) | 224 / 114<br>(162 / 43.4) | 223 / 113<br>(162 / 43.5) | 222 / 112<br>(162 / 43.5) |
| | All (log-uniform) | 120 / 39.5<br>(123 / 40.4) | 212 / 107<br>(183 / 79.2) | 209 / 106<br>(184 / 79.2) | 208 / 105<br>(183 / 79.4) |
| `mathri_atan2pi_in_x4` | [-1, 1]² | 162 / 27.9<br>(176 / 32.1) | 270 / 68.9<br>(214 / 39.8) | 269 / 68.6<br>(214 / 39.9) | 268 / 68.5<br>(214 / 39.8) |
| | All (log-uniform) | 193 / 35.7<br>(197 / 37.3) | 274 / 69.5<br>(348 / 83.3) | 272 / 68.8<br>(348 / 83.2) | 272 / 68.6<br>(348 / 83.3) |
| `mathri_atan2pi_in_x8` | [-1, 1]² | 233 / 26.9<br>(249 / 29.3) | 370 / 45.8<br>(370 / 46.0) | 367 / 45.4<br>(369 / 45.9) | 367 / 45.3<br>(369 / 45.9) |
| | All (log-uniform) | 305 / 36.0<br>(312 / 37.1) | 416 / 52.1<br>(421 / 52.2) | 415 / 52.1<br>(420 / 51.9) | 414 / 51.8<br>(421 / 52.1) |

### On a cloud x86 machine

The first two-stage scalar `_cr` with FMA (the present one is as fast, below) beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.py` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `atan2pi` | 40.8 / 28.8 | 44.9 / 25.9 | 25.1 / 13.1 |

On x86-64 with AVX-512 (Xeon at 2.1 GHz, clang 18, `-O3 -march=native`; ticks of the 2.1 GHz time-stamp counter, latency/throughput, the public names), the programs before → the present ones, for `|x|, |y| ≤ 1`:

| | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0` | 53.6/25.2 → 45.7/13.9 | 90.3/24.6 → 52.8/11.2 | 90.9/12.9 → 61.8/6.2 | 134.4/10.2 → 82.1/4.7 |
| `_p4` | 57.9/21.6 → 37.0/9.7 | 63.2/13.8 → 44.2/8.1 | 63.2/7.2 → 53.1/4.4 | 75.3/5.1 → 64.7/3.2 |
| `_p6` | 57.9/21.7 → 35.1/9.7 | 63.3/13.8 → 42.0/7.9 | 63.2/7.2 → 50.9/4.2 | 75.4/5.0 → 62.1/3.0 |
| `_p13` | 51.8/18.5 → 35.1/9.7 | 57.5/12.8 → 42.0/7.9 | 57.5/6.6 → 50.9/4.2 | 71.3/4.6 → 62.1/3.0 |
| `_in` | 105.1/61.9 → 63.6/37.0 | 123.7/43.4 → 87.3/30.7 | 145.7/27.9 → 131.7/23.5 | 240.6/23.3 → 206.1/20.8 |
| `_cr` | 58.8/27.3 → 58.3/28.0 | 120.6/38.6 → 76.3/22.9 | 138.6/23.8 → 106.3/16.7 | 232.5/22.2 → 160.2/14.7 |
| `_cr` in RD | 109.3/76.6 → 67.4/61.8 | 124.6/47.4 → 94.1/36.2 | 149.5/29.3 → 138.5/26.6 | 265.1/24.1 → 254.5/24.1 |

Without FMA, on the same machine with `-O3 -march=x86-64-v2`, before → present:

| | scalar | `_x2` |
|---|---|---|
| `_p0` | 91.9/45.2 → 56.0/23.4 | 113.2/40.5 → 64.2/17.7 |
| `_p4` | 89.4/44.2 → 45.8/12.9 | 113.2/40.7 → 57.3/13.0 |
| `_p6` | 92.0/45.4 → 44.2/12.1 | 113.3/40.1 → 53.7/12.2 |
| `_p13` | 91.9/45.3 → 43.2/11.8 | 113.2/40.5 → 53.6/12.3 |
| `_cr` | 109.2/63.1 → 68.5/38.4 | 135.5/49.8 → 86.1/31.7 |
| `_in` | 126.3/75.9 → 76.1/46.8 | 155.6/62.2 → 102.3/38.9 |

## Programs

`mathri_atan2pi_p0`, `_p4`, `_p6` and `_in` are those of [`atan2`](atan2.md#programs) with the tables and the coefficients over `π`, no axiom of their own, with FMA and without, scalar and SPMD:

* `_p0` (`Mathri/Atanpi/F64/P0/Atan2Row.lean`) is the compensated kernel of `atan2_p0` on the rows of `mathri_atan2pif_cr`, faithful. The quotient `z` is multiplied by `1/π` as a double-double, `ph = z·K`, and the product's low part joins the small terms (`P0/Atan2RowFn.lean`, proved in `P0/Atan2RowSpec.lean`); the constants `±1/2` and `±1` are exact.
* `_in` is the first stage of `mathri_atan2pi_cr` with the neighbour test (`IN/Atan2Z.lean`), which fails on about 1% of the inputs; those call the program of the sections below, cold. The exact `±1/4` and `±3/4`, at `|y| = |x|`, come from there too: a binary64 is never strictly between the two neighbours.
* `_p4` and `_p6` (`P4/Atan2Row.lean`, `P6/Atan2Row.lean`), within 2<sup>4</sup> and 2<sup>6</sup> ulp, run on the rows of `mathri_atan2pif_cr` as `atan2_p3` and `atan2_p6` on those of `mathri_atan2f_cr`: one division, polynomials of degree 4 and 3. `_p6` runs the names from `_p6` on, `_p13` included. Their far quotients are those of the former `_p4`, below, and without FMA those of the former `_p0`.

All run in [the frame](atan2.md#the-frame) of `atan2`, with the far quotients of the programs below (`Mathri/Atanpi/F64/Atan2Far.lean`; `_in` inlines the whole program).

## The former `mathri_atan2pi_p0`

The far quotients of the present one, with FMA and without. The former `mathri_atan2pi_p0` (`Mathri/Atanpi/F64/Atan2Fn.lean`) runs the shell of the binary64 `atan2` ([atan2.md](atan2.md)) with the exact values `1`, `1/2`, `1/4`, `3/4` in the places of `RN(π)`, `RN(π/2)`, `RN(π/4)`, `RN(3π/4)` (`Mathri/Atanpi/F64/Atan2Shell.lean`): the special values, the sign of `y` on the magnitude, and the general case on `a ≤ b`, the smaller and the larger of `|x|` and `|y|` (prescaled by `2^968` below `2^-967`), `Q = a/b`:

    word(b) - word(a) < 55·2^52 (Q > 2^-55)   the tail on A, B (the exponent of b traded for that of 1/2)
    otherwise, x < 0 or |y| > |x|               1/2 or 1 (the clamp)
    otherwise                                   the tiny branch on a, b

**The tail** runs the fast path of `mathri_atan2_cr` (`Mathri.Atan2.a2Fast`): the double-double quotient `A/B`, the core `K2` of `atan_cr`, and `K`, `π/2 - K`, `π/2 + K` or `π - K` as one exact Fast2Sum. Its double-double `(H, L)` is within `37·2^-69` relative of `T = a2G(arctan Q)` (`Mathri.Atan2.a2Fast_zin`, the bound Ziv's test of `atan2_cr` relies on), `2^-56 ≤ T ≤ π`. The product `ap64MulS` by `1/π` of `asinpi` and `acospi` ([asinpi.md](asinpi.md)), which takes `H` up to `π`, then gives `(p, s)` within `2^-54` relative of `T/π`, and `RN(p + s)` is faithful (`Mathri.Atanpi.mulS_sum`).

**The clamp**: `1/2 ± t/π` and `1 - t/π`, `t = arctan Q ≤ 2^-55`, are within `2^-56.6` of `1/2` and `1`, less than an ulp.

**The tiny branch** (`x > 0`, `|y| ≤ |x|`, `Q ≤ 2^-55`; `Mathri/Atanpi/F64/Atan2TinyFix.lean`), which `_cr` and `_in` share, has the result `Q/π` within `2^-100`, relatively; it may be subnormal, or below the least subnormal (down to about `2^-2100`). It takes the fraction of the result as an integer, so that nothing is rounded twice and only the first operation can have a subnormal operand:

    a1 = a·2^64 if a is subnormal, a otherwise                 exact
    A  = a1 with the exponent of 1/4, B = b with that of 1/2   Q = (A/B)·2^(f - 2097)
    f  = E(a1) - E(b) + 2098 (2034 after the 2^64)            1 ≤ f ≤ 2043
    (p, s) = (A/B as a double-double)·(1/π)                    (a64DivS, ap64MulS)
    U  = p·2^65 + RN(s·2^65)                                   a 64-bit integer, 2^61 ≤ U < 3·2^62
    t  = U >> n                                                n: the bits of U below the grid of the result

`U` is within 1 of `(Q/π)·2^(2162 - f)` (`Atan2TinyFixSpec.lean`). With `t` in halves of an ulp of the result, `K·2^52 + ((t + 1) >> 1)` is its word, for the exponent field `K` that the binade of `U` and `f` give, subnormal results included (`a2pTinyRnIR`). That is within an ulp always (`Mathri.Atanpi.a2pTiny_faith` in `Atan2TinySpec.lean`), and correctly rounded unless the low `n` bits of `U` are all zero, about once in `2^9`: `_cr` and `_in` then take their accurate branches. The result raises underflow (`Flag`) when it is subnormal.

The proof, with no axiom, is `Mathri.Atanpi.atan2piP0_faith` (`Mathri/Atanpi/F64/P0/Atan2Spec.lean`); the ends are `Mathri.Atanpi.atan2pG_ends` (`Atan2ShellSpec.lean`), and the tiny branch `Mathri.Atanpi.a2pTiny_faith`. The programs with FMA and without are `Mathri.Atanpi.F64.P0.Atan2Gen.p0` and `p0NoFma`.

## The former `mathri_atan2pi_p4`, and `_p13`

The far quotients of the present `_p4` and `_p6`, and a work version. Within 2<sup>4</sup> and 2<sup>13</sup> ulp, with FMA: the tail of `atan2_p3` and `_p12` ([atan2.md](atan2.md): the polynomial of `atan_p3` and so on) times `RN(1/π)`, in the shell of `atan2pi_p0` (`Mathri/Atanpi/F64/PnAtan2.lean`; `Mathri.Atanpi.F64.P<N>.Atan2Gen`). The tiny branch (`|y/x| ≤ 2^-55`, `x > 0`) is `RN(RN(y/x)·RN(1/π))`, within `2^2` ulp of the target by `pn_mulpi`. The clamps `1/2` and `1`, the special values and the signs are those of `atan2pi_p0`. `atan2piG_close`: a tail within `2^p` ulp of `a2G` gives `atan2pi` within `2^(p+1)` ulp for `2 ≤ p ≤ 40`. A `p28` tier on `atan2_p27` was built and dropped: it gained 2–9% on `p13` (M4 and Zen 5).

## `mathri_atan2pi_cr`

`mathri_atan2pi_cr` (`Mathri/Atanpi/F64/CR/`) keeps the shell of `_p0`: the specials, the sign, the case split on `Q` and the clamp, whose values `1/2` and `1` are the nearest binary64 of `1/2 ± t/π` and `1 - t/π` (`a2pClamp_rn`).

**The tail** (`CR/Atan2Fn.lean`, proved in `CR/Atan2TailSpec.lean`) multiplies `atan2`'s fast double-double by `1/π` after a Fast2Sum (`ap64MulZ`), and rounds it when Ziv's test at `2^-62` passes. Otherwise it calls the cold `atan2pi_accurate(|y|, x, code, B, A)`, which runs the accurate path of `mathri_atan2_cr` ([atan2.md](atan2.md)) up to its value `N ≈ T·2^(254+e)` and then one more product (`Mathri/Atanpi/F64/Atan2AccOut.lean`):

    N₂ = ⌊N·IP/2^256⌋,  IP = ⌊2^257/π⌋          ≈ (T/π)·2^(254+e+1), within 2^24 units

`atan2`'s output then rounds `N₂`, or returns the word `0` near a midpoint, and the function fails (`Mathri.IR.Exp.fail`).

**The two-stage program**, scalar and SPMD, with FMA and without (`Mathri.Atanpi.F64.CR.Atan2ZGen.cr`, `crV`, `crNoFma`), runs the first stage of `mathri_atan2_cr` ([atan2.md](atan2.md#the-two-stage-program)) before these: the same table index and reduction, on rows and coefficients over `π`, with the constants `±1/2`, `±1` and one product of the quotient by `1/π`, as in `atanpi_cr`. Its error bound, the constant of the test and the share of the pairs that fail it are `atan2`'s (`Mathri/Atanpi/F64/CR/Atan2ZKerF.lean`).

**The tiny branch** (`x > 0`, `|y| ≤ |x|`, `Q ≤ 2^-55`) cannot round `RN(a/b)/π` as `atan2` rounds `RN(a/b)`: `Q/π` is not a quotient of binary64. It is that of the former `_p0`, on integers, and where its 64 bits do not decide the rounding the cold `atan2pi_tiny(a, b)`, a straight-line program on 64-bit words (`Mathri/Atanpi/F64/LinAtan2Tiny.lean`, error analysis in `Atan2TinyAcc.lean` and `Atan2TinyOut.lean`), with `a1 = a·2^64` for a subnormal `a`:

    r ≈ (M_a1/M_b)·2^254 with atan2's reciprocal R of M_b, then the exact remainder ρ
    q = (r - 32)·2^32 + ρ·R                          ≈ P·2^286, P = M_a1/M_b
    M0 = q·IP                                         ≈ (P/π)·2^260
    Z ≈ Q²·2^256,  M = M0 - M0·(Z/3 - Z²/5)           ≈ (arctan(Q)/π)·2^(260+d)

`d = E_b - E_a1 (+ 64)` is at least 55 (capped at 130 in `Z`, where `Q²` no longer counts). `M`, normalized to `[2^256, 2^257)`, is within 24 units of the exact value, and `pow`'s output (`Mathri.Pow.paOut`, `Mathri/Pow/F64/CR/AccOut.lean`) rounds it, subnormal results and underflow to zero included, or returns `paUnd` near a midpoint, where the function fails. A subnormal or zero result raises underflow.

`atan2piCR_exact` (`CR/Atan2Spec.lean`) proves with no axiom that a run that does not fail is correctly rounded. `atan2piCR_noFail` proves from the axiom `Mathri.TMD.atan2pi_tmd` ([`Mathri/Atanpi/F64/CR/TMD.lean`](../Mathri/Atanpi/F64/CR/TMD.lean)) that no run fails. Unlike `atan2_tmd`, the axiom covers the tiny range: there `atan2pi(y, x)` is `y/(πx)` up to a relative `(y/x)²/3`, and only the irrationality measure of `π` bounds how close that comes to a midpoint. The programs with FMA and without behind the first stage are `Mathri.Atanpi.F64.CR.Atan2Gen.cr` and `crNoFma`.

## `mathri_atan2pi_in`

`mathri_atan2pi_in` (`Mathri/Atanpi/F64/IN/`, `Atan2Shell.lean`) returns the ends `[lo, hi]` of an enclosure, strict where it is not exact (`Atan2piSpec64In`):

    special words          → [c, c], c the exact value of atan2pi as in _cr
    |y| = |x| (finite)     → [±1/4, ±1/4] or [±3/4, ±3/4], exact
    the clamps             → [1/2⁻, 1/2] (x > 0, |y| > |x|), [1/2, 1/2⁺] (x < 0, |y| > |x|), [1⁻, 1] (x < 0, |y| < |x|)
    the tiny branch        → [t, t + 1] on the integer of _p0's branch, else the word program of _cr with
                             pow's interval output (paOutIn)
    the tail               → the fast pair when |error| < 2^-62·|value| decides it, else the accurate path's RZ

The magnitude's ends take the sign of `y` as `[-hi, -lo]`. The clamp depends on the sign of `x`, which the shell's general case passes to it (`a2pGenIn`). `atan2` has no exact case besides the specials, but `atan2pi` does at `|y| = |x|`, which the axiom leaves out: a word comparison of `|y|` and `|x|` sends it to its exact ends (`a2pEq_enclX`). The tail (`Atan2Fn.lean`, `Atan2TailSpec.lean`) runs `_cr`'s fast path with the selection of the binary64 interval programs (`Atan2Ends.lean`), and the cold `atan2pi_in_accurate` with `atan2`'s truncating output `a2OutZ` on `N₂`. The tiny branch (`Atan2TinyFn.lean`, `Atan2TinySpec.lean`), where the integer does not decide it, decodes the word of `paOutIn` into the ends as `pow_in` does (`decLo64`, `decHi64`).

The axiom `Mathri.TMD.atan2pi_in_tmd` ([`Mathri/Atanpi/F64/IN/TMD.lean`](../Mathri/Atanpi/F64/IN/TMD.lean)) is `atan2pi_tmd` with binary64 values in place of the midpoints, outside `|y| = |x|`. `atan2piIn_sound` (`IN/Atan2Spec.lean`) puts the cases together; the programs behind the first stage are `Mathri.Atanpi.F64.IN.Atan2Gen.atan2pi_in` and `atan2pi_inNoFma`.

### Directed rounding modes

With FMA, `atan2pi` first runs [the program of `atan2`](atan2.md#directed-rounding-modes) for these modes, times `1/π` as a double-double ([`Mathri/Atanpi/F64/AnyMode/`](../Mathri/Atanpi/F64/AnyMode/)), on the same arguments. `cr` leaves the diagonals, whose results are exact, undecided. What follows is about the other arguments of `cr`.

Without FMA, the FMA-free double-double of `atan2` is multiplied by `1/π`, within 122·2<sup>-69</sup> of the result, for the faithful `pN` and `cr`'s first test, and `_in` takes its ends from it ([`Mathri/Atanpi/F64/AnyMode/NoFma/`](../Mathri/Atanpi/F64/AnyMode/NoFma/)). On the Apple M4 the FMA-free `mathri_atan2pi_in_x8` changes the mode instead.

In round-down, round-up and round-toward-zero, `mathri_atan2pi_cr` and its SPMD versions return the end of `mathri_atan2pi_in` that the mode selects (entry `atan2pi` of `Mathri.Registry.dirs64Of2`), the FMA-free interval version without FMA, in the caller's mode. No result of `atan2pi` overflows, so its directed modes need no overflow test (`Mathri.Emit.Library.dirOverflow`).

## Tests

`tests/random_atan2pi.c` checks `mathri_atan2pi_p0` against MPFR's `mpfr_atan2pi`, within an ulp, `mathri_atan2pi_cr` bit for bit in all four modes, and `mathri_atan2pi_in`'s ends against MPFR's round-down and round-up: random pairs, close exponents, every quadrant near the axes and the diagonals, ratios from `2^-120` to `1` across the tiny branch and the clamp, the tiny branch aimed at midpoints of normal and subnormal results and below the least subnormal, the continued-fraction convergents of `tan(πm)` for random midpoints `m`, subnormals, pairs that need the prescaling, and the special words bit for bit; given CORE-MATH's `atan2pi.wc` as its second argument, also its pairs with every sign. The former `_p0`, with FMA and without, passes 41306073 pairs and the 207936 pairs of `atan2pi.wc` in every sign with no error. The former `_cr` and `_in`, with FMA and without, pass 48974989 pairs each (3833425 aimed at hard ratios), and the 1870195 pairs of `atan2pi.wc` and their neighbours (`y` and `x` each moved by an ulp either way) in every sign, with no error. The present `_p0` passes 10326311 pairs with FMA and as many without, the present `_cr` and `_in` with the integer branch 73472655 each (AVX-512, AVX2 and no FMA), before the two-stage programs without FMA, which pass about 4·10<sup>6</sup> each; none against `atan2pi.wc`. `tools/check_c64.py` also checks the SPMD versions against the scalar function, the rounding modes, and the flags.
