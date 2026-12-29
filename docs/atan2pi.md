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
| `mathri_atan2pi_cr` | [-1, 1]² | 73.1 / 21.2<br>(91.6 / 28.2) | 128 / 38.2<br>(163 / 56.0) | 128 / 38.5<br>(163 / 55.8) | 128 / 37.6<br>(163 / 55.8) |
| | All (log-uniform) | 45.2 / 32.6<br>(48.5 / 29.6) | 66.5 / 47.6<br>(57.2 / 32.5) | 66.6 / 47.3<br>(57.2 / 32.4) | 67.2 / 47.9<br>(57.4 / 32.6) |
| `mathri_atan2pi_cr_x2` | [-1, 1]² | 108 / 24.4<br>(117 / 29.1) | 130 / 30.4<br>(160 / 45.8) | 130 / 30.7<br>(160 / 45.8) | 130 / 30.7<br>(160 / 46.0) |
| | All (log-uniform) | 97.1 / 30.0<br>(97.9 / 30.2) | 124 / 48.7<br>(98.0 / 36.4) | 124 / 48.5<br>(97.5 / 36.4) | 125 / 49.1<br>(98.0 / 36.6) |
| `mathri_atan2pi_cr_x4` | [-1, 1]² | 144 / 24.6<br>(160 / 28.2) | 181 / 30.6<br>(221 / 41.9) | 182 / 30.6<br>(221 / 41.8) | 182 / 30.6<br>(221 / 42.0) |
| | All (log-uniform) | 152 / 24.8<br>(154 / 25.8) | 210 / 43.8<br>(177 / 35.4) | 210 / 43.8<br>(177 / 35.4) | 212 / 44.3<br>(179 / 35.6) |
| `mathri_atan2pi_cr_x8` | [-1, 1]² | 199 / 23.9<br>(218 / 25.4) | 251 / 29.4<br>(331 / 38.8) | 251 / 29.2<br>(331 / 38.8) | 251 / 29.3<br>(332 / 38.9) |
| | All (log-uniform) | 235 / 26.0<br>(257 / 28.0) | 346 / 42.1<br>(297 / 35.0) | 347 / 42.1<br>(295 / 34.5) | 351 / 42.8<br>(299 / 35.1) |
| `mathri_atan2pi_p0` | [-1, 1]² | 69.3 / 11.3<br>(83.7 / 17.8) | 126 / 31.4<br>(161 / 46.9) | 126 / 31.2<br>(161 / 46.7) | 126 / 31.2<br>(161 / 46.5) |
| | All (log-uniform) | 44.3 / 29.3<br>(47.6 / 28.4) | 63.6 / 43.3<br>(52.1 / 26.4) | 63.5 / 43.0<br>(52.1 / 26.4) | 63.4 / 42.8<br>(52.0 / 26.4) |
| `mathri_atan2pi_p0_x2` | [-1, 1]² | 92.1 / 13.3<br>(98.7 / 17.8) | 115 / 23.5<br>(146 / 38.3) | 115 / 23.5<br>(146 / 38.3) | 115 / 23.4<br>(146 / 38.3) |
| | All (log-uniform) | 92.0 / 26.3<br>(92.3 / 26.3) | 116 / 45.2<br>(85.1 / 30.1) | 116 / 45.1<br>(85.0 / 30.2) | 116 / 44.9<br>(84.8 / 30.1) |
| `mathri_atan2pi_p0_x4` | [-1, 1]² | 123 / 13.0<br>(132 / 17.2) | 154 / 23.7<br>(193 / 34.4) | 154 / 23.7<br>(193 / 34.4) | 154 / 23.7<br>(193 / 34.3) |
| | All (log-uniform) | 145 / 21.3<br>(149 / 22.7) | 191 / 39.5<br>(151 / 28.6) | 191 / 39.2<br>(151 / 28.6) | 191 / 39.3<br>(151 / 28.6) |
| `mathri_atan2pi_p0_x8` | [-1, 1]² | 141 / 13.1<br>(160 / 16.1) | 196 / 22.1<br>(270 / 31.1) | 196 / 22.2<br>(270 / 31.1) | 196 / 22.2<br>(270 / 31.0) |
| | All (log-uniform) | 216 / 23.6<br>(246 / 25.9) | 312 / 37.8<br>(241 / 27.8) | 312 / 38.0<br>(241 / 27.6) | 312 / 37.8<br>(241 / 27.6) |
| `mathri_atan2pi_p4` | [-1, 1]² | 59.1 / 9.6<br>(67.2 / 10.2) | 126 / 31.3<br>(161 / 46.7) | 126 / 31.1<br>(161 / 46.5) | 126 / 31.2<br>(161 / 46.5) |
| | All (log-uniform) | 32.1 / 28.3<br>(46.7 / 28.3) | 59.4 / 38.9<br>(52.3 / 26.1) | 59.3 / 38.6<br>(52.3 / 26.0) | 59.2 / 38.5<br>(52.2 / 26.0) |
| `mathri_atan2pi_p4_x2` | [-1, 1]² | 80.4 / 10.0<br>(88.0 / 11.5) | 115 / 23.6<br>(146 / 38.3) | 115 / 23.6<br>(146 / 38.3) | 115 / 23.4<br>(146 / 38.3) |
| | All (log-uniform) | 64.5 / 25.0<br>(91.2 / 25.7) | 107 / 41.0<br>(85.1 / 30.2) | 107 / 40.8<br>(84.5 / 30.2) | 107 / 40.6<br>(84.7 / 30.3) |
| `mathri_atan2pi_p4_x4` | [-1, 1]² | 108 / 10.9<br>(117 / 12.0) | 154 / 23.7<br>(193 / 34.4) | 154 / 23.7<br>(193 / 34.4) | 154 / 23.7<br>(193 / 34.3) |
| | All (log-uniform) | 100 / 16.0<br>(145 / 21.3) | 175 / 35.4<br>(151 / 28.6) | 174 / 35.1<br>(151 / 28.5) | 174 / 35.0<br>(151 / 28.7) |
| `mathri_atan2pi_p4_x8` | [-1, 1]² | 123 / 10.6<br>(130 / 11.5) | 200 / 22.4<br>(272 / 31.2) | 201 / 22.4<br>(272 / 31.2) | 200 / 22.3<br>(272 / 31.3) |
| | All (log-uniform) | 143 / 14.1<br>(219 / 23.7) | 284 / 33.9<br>(242 / 28.2) | 283 / 34.1<br>(240 / 28.1) | 283 / 34.0<br>(240 / 27.9) |
| `mathri_atan2pi_p6` | [-1, 1]² | 56.6 / 9.4<br>(64.1 / 9.9) | 125 / 30.8<br>(161 / 46.7) | 125 / 30.8<br>(161 / 46.8) | 125 / 30.6<br>(161 / 46.7) |
| | All (log-uniform) | 31.8 / 27.9<br>(46.9 / 28.9) | 59.4 / 39.0<br>(52.4 / 26.2) | 59.5 / 38.9<br>(52.3 / 26.0) | 59.3 / 38.5<br>(52.4 / 26.0) |
| `mathri_atan2pi_p6_x2` | [-1, 1]² | 77.4 / 9.7<br>(85.0 / 10.9) | 115 / 23.5<br>(146 / 38.4) | 115 / 23.5<br>(146 / 38.3) | 115 / 23.4<br>(146 / 38.3) |
| | All (log-uniform) | 63.4 / 24.7<br>(91.0 / 25.8) | 108 / 41.3<br>(85.2 / 30.3) | 108 / 41.0<br>(85.3 / 30.1) | 107 / 40.7<br>(85.1 / 30.2) |
| `mathri_atan2pi_p6_x4` | [-1, 1]² | 105 / 10.5<br>(114 / 11.5) | 154 / 23.7<br>(193 / 34.3) | 154 / 23.6<br>(193 / 34.4) | 154 / 23.6<br>(193 / 34.4) |
| | All (log-uniform) | 99.9 / 16.0<br>(144 / 21.2) | 174 / 35.3<br>(151 / 28.7) | 174 / 35.3<br>(152 / 28.5) | 174 / 35.2<br>(151 / 28.4) |
| `mathri_atan2pi_p6_x8` | [-1, 1]² | 120 / 10.4<br>(127 / 11.0) | 201 / 22.4<br>(271 / 31.3) | 201 / 22.4<br>(271 / 31.2) | 200 / 22.3<br>(271 / 31.2) |
| | All (log-uniform) | 135 / 14.1<br>(219 / 23.5) | 283 / 34.1<br>(242 / 28.1) | 282 / 34.0<br>(241 / 28.1) | 282 / 33.9<br>(241 / 27.9) |
| `mathri_atan2pi_p13` | [-1, 1]² | 93.6 / 16.2<br>(—) | 126 / 31.3<br>(—) | 126 / 31.1<br>(—) | 126 / 30.8<br>(—) |
| | All (log-uniform) | 33.3 / 30.1<br>(—) | 59.2 / 39.3<br>(—) | 59.2 / 39.2<br>(—) | 59.1 / 38.8<br>(—) |
| `mathri_atan2pi_p13_x2` | [-1, 1]² | 86.5 / 16.1<br>(—) | 115 / 23.5<br>(—) | 115 / 23.5<br>(—) | 115 / 23.5<br>(—) |
| | All (log-uniform) | 78.8 / 25.9<br>(—) | 107 / 41.2<br>(—) | 107 / 41.0<br>(—) | 107 / 40.8<br>(—) |
| `mathri_atan2pi_p13_x4` | [-1, 1]² | 130 / 18.5<br>(—) | 154 / 23.7<br>(—) | 154 / 23.7<br>(—) | 154 / 23.7<br>(—) |
| | All (log-uniform) | 113 / 19.1<br>(—) | 176 / 35.5<br>(—) | 176 / 35.5<br>(—) | 176 / 35.4<br>(—) |
| `mathri_atan2pi_p13_x8` | [-1, 1]² | 170 / 18.4<br>(—) | 196 / 22.1<br>(—) | 196 / 22.1<br>(—) | 196 / 22.1<br>(—) |
| | All (log-uniform) | 161 / 18.2<br>(—) | 280 / 33.7<br>(—) | 281 / 33.8<br>(—) | 281 / 33.6<br>(—) |
| `mathri_atan2pi_in` | [-1, 1]² | 79.0 / 27.3<br>(97.7 / 32.7) | 169 / 168<br>(176 / 56.2) | 169 / 167<br>(176 / 56.2) | 168 / 167<br>(176 / 56.2) |
| | All (log-uniform) | 51.4 / 33.6<br>(55.1 / 33.7) | 145 / 145<br>(88.4 / 82.0) | 144 / 145<br>(88.3 / 81.8) | 144 / 145<br>(88.5 / 82.4) |
| `mathri_atan2pi_in_x2` | [-1, 1]² | 118 / 30.1<br>(128 / 34.0) | 222 / 113<br>(162 / 43.4) | 222 / 113<br>(162 / 43.4) | 222 / 113<br>(162 / 43.3) |
| | All (log-uniform) | 121 / 39.3<br>(124 / 40.0) | 209 / 105<br>(183 / 79.1) | 209 / 105<br>(183 / 79.8) | 209 / 105<br>(184 / 79.7) |
| `mathri_atan2pi_in_x4` | [-1, 1]² | 162 / 28.8<br>(177 / 32.8) | 270 / 69.1<br>(217 / 41.0) | 269 / 69.3<br>(217 / 40.8) | 269 / 69.0<br>(217 / 40.8) |
| | All (log-uniform) | 206 / 39.1<br>(208 / 40.0) | 290 / 73.4<br>(350 / 83.2) | 291 / 74.0<br>(350 / 82.8) | 293 / 73.3<br>(350 / 83.1) |
| `mathri_atan2pi_in_x8` | [-1, 1]² | 234 / 27.6<br>(256 / 30.3) | 371 / 45.9<br>(379 / 46.8) | 370 / 45.8<br>(379 / 46.9) | 374 / 46.0<br>(379 / 46.9) |
| | All (log-uniform) | 334 / 39.8<br>(361 / 42.2) | 442 / 54.9<br>(475 / 58.9) | 442 / 54.9<br>(475 / 58.9) | 443 / 55.0<br>(475 / 59.0) |

### On a cloud x86 machine

The first two-stage scalar `_cr` with FMA (the present one is as fast, below) beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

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
