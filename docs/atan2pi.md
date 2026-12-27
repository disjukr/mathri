# `mathri_atan2pi_*`: binary64 `atan2pi`

`atan2pi(y, x) = atan2(y, x)/π` (C23 7.12.4.5, F.10.1.5), first argument `y`, in `(-1, 1]`. The special values are those of `atan2` divided by `π`, all exact: `atan2pi(±0, x)` is `±0` for `x` with a clear sign bit and `±1` otherwise; a finite `y ≠ 0` gives `±1/2` at `x = ±0`, `±0` at `x = +∞` and `±1` at `x = -∞`; `y = ±∞` gives `±1/2` for a finite `x`, `±1/4` at `x = +∞` and `±3/4` at `x = -∞`. A NaN in gives a NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `y`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns an end of `_in`.

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `atan2pi` | [-1, 1]² | 122 / 43.6 | 122 / 43.9 | 122 / 44.3 | 122 / 44.4 |
| | All (log-uniform) | 385 / 357 | 374 / 361 | 371 / 358 | 376 / 363 |
| Metallic `atan2pi` | [-1, 1]² | 129 / 43.3 | 129 / 42.9 | 129 / 43.0 | 129 / 42.7 |
| | All (log-uniform) | 84.5 / 39.6 | 1520 / 1477 | 1525 / 1481 | 1519 / 1475 |
| pxfm `f_atan2pi` | [-1, 1]² | 71.9 / 18.7 | 71.9 / 18.5 | 71.9 / 18.6 | 71.9 / 18.4 |
| | All (log-uniform) | 42.8 / 23.0 | 42.9 / 22.2 | 42.9 / 22.3 | 42.7 / 21.6 |
| `mathri_atan2pi_cr` | [-1, 1]² | 73.1 / 21.2<br>(91.5 / 28.2) | 128 / 38.7<br>(204 / 204) | 127 / 38.0<br>(205 / 205) | 128 / 39.6<br>(218 / 218) |
| | All (log-uniform) | 44.9 / 31.7<br>(48.5 / 29.5) | 66.5 / 47.6<br>(169 / 170) | 66.3 / 46.7<br>(170 / 171) | 67.6 / 49.3<br>(181 / 181) |
| `mathri_atan2pi_cr_x2` | [-1, 1]² | 107 / 24.3<br>(117 / 29.1) | 129 / 30.8<br>(232 / 117) | 129 / 30.8<br>(233 / 118) | 129 / 30.9<br>(234 / 117) |
| | All (log-uniform) | 97.0 / 29.6<br>(98.0 / 30.1) | 127 / 49.8<br>(209 / 105) | 126 / 49.2<br>(210 / 105) | 127 / 50.4<br>(212 / 105) |
| `mathri_atan2pi_cr_x4` | [-1, 1]² | 144 / 24.4<br>(160 / 28.3) | 182 / 31.2<br>(307 / 75.7) | 182 / 31.1<br>(307 / 75.8) | 182 / 31.3<br>(319 / 77.1) |
| | All (log-uniform) | 152 / 24.6<br>(154 / 25.7) | 231 / 48.5<br>(318 / 78.3) | 229 / 47.5<br>(318 / 78.4) | 235 / 49.2<br>(325 / 78.9) |
| `mathri_atan2pi_cr_x8` | [-1, 1]² | 199 / 23.8<br>(218 / 25.5) | 252 / 30.4<br>(402 / 49.4) | 252 / 30.2<br>(403 / 49.5) | 253 / 30.4<br>(416 / 51.2) |
| | All (log-uniform) | 235 / 25.9<br>(257 / 28.1) | 428 / 51.8<br>(498 / 61.5) | 428 / 51.6<br>(499 / 61.7) | 435 / 52.2<br>(508 / 62.6) |
| `mathri_atan2pi_p0` | [-1, 1]² | 69.3 / 11.2<br>(83.6 / 18.0) | 126 / 30.7<br>(170 / 174) | 126 / 30.3<br>(170 / 173) | 126 / 31.4<br>(171 / 174) |
| | All (log-uniform) | 43.8 / 28.9<br>(47.4 / 28.4) | 63.8 / 43.3<br>(138 / 139) | 63.6 / 42.6<br>(138 / 139) | 63.9 / 44.4<br>(139 / 140) |
| `mathri_atan2pi_p0_x2` | [-1, 1]² | 92.1 / 13.3<br>(98.6 / 17.8) | 115 / 23.4<br>(185 / 92.9) | 115 / 23.4<br>(185 / 92.9) | 115 / 23.6<br>(187 / 93.3) |
| | All (log-uniform) | 92.0 / 26.1<br>(92.5 / 26.3) | 119 / 46.2<br>(179 / 89.2) | 119 / 45.4<br>(178 / 89.0) | 119 / 46.8<br>(180 / 89.3) |
| `mathri_atan2pi_p0_x4` | [-1, 1]² | 123 / 13.0<br>(130 / 17.1) | 156 / 24.1<br>(225 / 54.9) | 157 / 24.1<br>(225 / 54.6) | 156 / 24.2<br>(225 / 55.1) |
| | All (log-uniform) | 145 / 21.3<br>(149 / 22.5) | 205 / 42.2<br>(241 / 58.1) | 205 / 41.9<br>(241 / 58.1) | 205 / 42.8<br>(241 / 58.3) |
| `mathri_atan2pi_p0_x8` | [-1, 1]² | 140 / 13.0<br>(160 / 16.0) | 195 / 22.1<br>(267 / 32.9) | 195 / 22.1<br>(267 / 32.7) | 195 / 22.3<br>(267 / 32.8) |
| | All (log-uniform) | 215 / 23.3<br>(245 / 25.9) | 359 / 43.2<br>(364 / 45.1) | 361 / 43.2<br>(365 / 44.9) | 359 / 43.4<br>(365 / 45.1) |
| `mathri_atan2pi_p4` | [-1, 1]² | 59.0 / 9.5<br>(67.2 / 10.2) | 126 / 30.7<br>(150 / 151) | 126 / 29.9<br>(148 / 151) | 126 / 31.4<br>(150 / 152) |
| | All (log-uniform) | 32.0 / 27.8<br>(46.8 / 28.3) | 59.3 / 39.1<br>(137 / 138) | 59.1 / 38.3<br>(137 / 138) | 59.6 / 40.1<br>(138 / 139) |
| `mathri_atan2pi_p4_x2` | [-1, 1]² | 80.1 / 9.9<br>(89.0 / 11.5) | 115 / 23.4<br>(175 / 87.2) | 115 / 23.4<br>(174 / 86.9) | 115 / 23.6<br>(176 / 87.8) |
| | All (log-uniform) | 63.6 / 24.2<br>(91.2 / 25.8) | 108 / 41.0<br>(179 / 89.0) | 107 / 40.4<br>(179 / 89.1) | 109 / 41.9<br>(180 / 89.2) |
| `mathri_atan2pi_p4_x4` | [-1, 1]² | 108 / 10.8<br>(117 / 12.0) | 157 / 24.1<br>(207 / 50.4) | 157 / 24.1<br>(208 / 50.3) | 156 / 24.2<br>(206 / 51.0) |
| | All (log-uniform) | 100 / 15.9<br>(145 / 21.4) | 185 / 37.3<br>(237 / 57.2) | 185 / 36.8<br>(237 / 57.0) | 185 / 37.8<br>(237 / 57.4) |
| `mathri_atan2pi_p4_x8` | [-1, 1]² | 123 / 10.5<br>(132 / 11.5) | 199 / 22.3<br>(241 / 29.2) | 199 / 22.3<br>(241 / 29.2) | 199 / 22.4<br>(242 / 29.4) |
| | All (log-uniform) | 143 / 14.0<br>(219 / 23.6) | 318 / 37.9<br>(340 / 41.7) | 318 / 37.7<br>(340 / 41.8) | 318 / 37.8<br>(340 / 41.8) |
| `mathri_atan2pi_p6` | [-1, 1]² | 56.6 / 9.3<br>(64.1 / 9.9) | 125 / 30.9<br>(147 / 147) | 125 / 30.2<br>(147 / 147) | 125 / 31.4<br>(148 / 148) |
| | All (log-uniform) | 31.6 / 27.6<br>(46.8 / 28.6) | 59.4 / 39.1<br>(137 / 138) | 59.3 / 38.3<br>(137 / 138) | 59.5 / 40.3<br>(138 / 139) |
| `mathri_atan2pi_p6_x2` | [-1, 1]² | 77.7 / 9.7<br>(85.0 / 10.9) | 115 / 23.5<br>(168 / 84.2) | 115 / 23.4<br>(169 / 84.2) | 115 / 23.6<br>(171 / 84.8) |
| | All (log-uniform) | 64.2 / 24.8<br>(91.1 / 26.0) | 109 / 40.9<br>(179 / 89.1) | 108 / 40.5<br>(178 / 89.0) | 109 / 41.7<br>(180 / 89.2) |
| `mathri_atan2pi_p6_x4` | [-1, 1]² | 105 / 10.4<br>(114 / 11.5) | 156 / 24.1<br>(205 / 50.5) | 157 / 24.1<br>(205 / 50.5) | 156 / 24.1<br>(204 / 50.6) |
| | All (log-uniform) | 99.4 / 15.8<br>(144 / 21.4) | 185 / 37.3<br>(237 / 57.1) | 185 / 36.8<br>(237 / 57.1) | 185 / 37.6<br>(237 / 57.6) |
| `mathri_atan2pi_p6_x8` | [-1, 1]² | 119 / 10.5<br>(127 / 11.0) | 199 / 22.3<br>(237 / 28.9) | 199 / 22.3<br>(237 / 28.8) | 199 / 22.4<br>(238 / 29.0) |
| | All (log-uniform) | 135 / 14.0<br>(219 / 23.4) | 316 / 37.7<br>(339 / 41.4) | 316 / 37.5<br>(339 / 41.4) | 317 / 37.9<br>(339 / 41.5) |
| `mathri_atan2pi_p13` | [-1, 1]² | 93.5 / 16.3<br>(—) | 126 / 30.5<br>(—) | 126 / 30.1<br>(—) | 126 / 31.1<br>(—) |
| | All (log-uniform) | 33.4 / 29.6<br>(—) | 59.5 / 39.1<br>(—) | 59.2 / 38.3<br>(—) | 59.8 / 40.2<br>(—) |
| `mathri_atan2pi_p13_x2` | [-1, 1]² | 86.8 / 16.0<br>(—) | 115 / 23.4<br>(—) | 115 / 23.4<br>(—) | 115 / 23.6<br>(—) |
| | All (log-uniform) | 78.7 / 25.4<br>(—) | 112 / 42.8<br>(—) | 112 / 42.1<br>(—) | 113 / 43.4<br>(—) |
| `mathri_atan2pi_p13_x4` | [-1, 1]² | 130 / 18.6<br>(—) | 156 / 24.3<br>(—) | 156 / 24.2<br>(—) | 156 / 24.2<br>(—) |
| | All (log-uniform) | 113 / 19.0<br>(—) | 192 / 38.9<br>(—) | 192 / 38.4<br>(—) | 192 / 39.2<br>(—) |
| `mathri_atan2pi_p13_x8` | [-1, 1]² | 170 / 18.3<br>(—) | 195 / 22.2<br>(—) | 195 / 22.1<br>(—) | 195 / 22.1<br>(—) |
| | All (log-uniform) | 162 / 18.1<br>(—) | 326 / 38.7<br>(—) | 325 / 38.6<br>(—) | 325 / 38.8<br>(—) |
| `mathri_atan2pi_in` | [-1, 1]² | 79.0 / 27.3<br>(97.5 / 32.7) | 169 / 168<br>(187 / 188) | 168 / 167<br>(187 / 188) | 171 / 169<br>(188 / 189) |
| | All (log-uniform) | 51.6 / 32.9<br>(55.0 / 33.0) | 144 / 145<br>(151 / 151) | 144 / 144<br>(150 / 150) | 147 / 146<br>(151 / 150) |
| `mathri_atan2pi_in_x2` | [-1, 1]² | 118 / 29.9<br>(128 / 34.1) | 222 / 113<br>(232 / 118) | 221 / 113<br>(230 / 118) | 223 / 114<br>(232 / 118) |
| | All (log-uniform) | 125 / 39.1<br>(123 / 39.8) | 214 / 108<br>(210 / 106) | 211 / 107<br>(210 / 106) | 215 / 109<br>(211 / 106) |
| `mathri_atan2pi_in_x4` | [-1, 1]² | 162 / 28.8<br>(177 / 32.8) | 270 / 69.4<br>(285 / 73.2) | 269 / 68.9<br>(285 / 73.3) | 271 / 69.7<br>(286 / 73.4) |
| | All (log-uniform) | 206 / 39.3<br>(211 / 40.0) | 295 / 74.3<br>(298 / 75.3) | 289 / 72.9<br>(296 / 74.9) | 294 / 74.2<br>(297 / 75.0) |
| `mathri_atan2pi_in_x8` | [-1, 1]² | 234 / 27.6<br>(256 / 30.4) | 369 / 45.9<br>(381 / 46.9) | 367 / 45.5<br>(379 / 46.8) | 371 / 46.1<br>(380 / 46.9) |
| | All (log-uniform) | 333 / 39.8<br>(362 / 42.2) | 443 / 54.9<br>(476 / 58.9) | 440 / 54.7<br>(475 / 59.0) | 444 / 55.1<br>(476 / 59.2) |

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

In round-down, round-up and round-toward-zero, `mathri_atan2pi_cr` and its SPMD versions return the end of `mathri_atan2pi_in` that the mode selects (entry `atan2pi` of `Mathri.Registry.dirs64Of2`), the FMA-free interval version without FMA. No result of `atan2pi` overflows, so its directed modes need no overflow test (`Mathri.Emit.Library.dirOverflow`).

## Tests

`tests/random_atan2pi.c` checks `mathri_atan2pi_p0` against MPFR's `mpfr_atan2pi`, within an ulp, `mathri_atan2pi_cr` bit for bit in all four modes, and `mathri_atan2pi_in`'s ends against MPFR's round-down and round-up: random pairs, close exponents, every quadrant near the axes and the diagonals, ratios from `2^-120` to `1` across the tiny branch and the clamp, the tiny branch aimed at midpoints of normal and subnormal results and below the least subnormal, the continued-fraction convergents of `tan(πm)` for random midpoints `m`, subnormals, pairs that need the prescaling, and the special words bit for bit; given CORE-MATH's `atan2pi.wc` as its second argument, also its pairs with every sign. The former `_p0`, with FMA and without, passes 41306073 pairs and the 207936 pairs of `atan2pi.wc` in every sign with no error. The former `_cr` and `_in`, with FMA and without, pass 48974989 pairs each (3833425 aimed at hard ratios), and the 1870195 pairs of `atan2pi.wc` and their neighbours (`y` and `x` each moved by an ulp either way) in every sign, with no error. The present `_p0` passes 10326311 pairs with FMA and as many without, the present `_cr` and `_in` with the integer branch 73472655 each (AVX-512, AVX2 and no FMA), before the two-stage programs without FMA, which pass about 4·10<sup>6</sup> each; none against `atan2pi.wc`. `tools/check_c64.py` also checks the SPMD versions against the scalar function, the rounding modes, and the flags.
