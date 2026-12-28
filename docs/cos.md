# `mathri_cos_*`: binary64 cosine

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `cos` | [-π/2, π/2] | 69.2 / 20.1 | 69.2 / 20.1 | 69.3 / 20.1 | 69.4 / 20.1 |
| | All (log-uniform) | 80.6 / 32.1 | 80.7 / 32.1 | 80.6 / 32.0 | 80.8 / 32.1 |
| glibc `cos` | [-π/2, π/2] | 65.2 / 23.7 | 128 / 128 | 127 / 127 | 127 / 128 |
| | All (log-uniform) | 134 / 108 | 205 / 205 | 205 / 204 | 204 / 205 |
| musl `cos` | [-π/2, π/2] | 74.4 / 31.1 | 74.3 / 31.2 | 74.4 / 31.1 | 74.5 / 31.2 |
| | All (log-uniform) | 216 / 166 | 216 / 166 | 216 / 167 | 216 / 166 |
| LLVM-libc `cos` | [-π/2, π/2] | 64.0 / 17.0 | 64.0 / 17.0 | 64.0 / 17.0 | 64.0 / 17.0 |
| | All (log-uniform) | 54.3 / 29.3 | 53.9 / 28.0 | 53.9 / 28.1 | 54.2 / 28.3 |
| CORE-MATH `cos` | [-π/2, π/2] | 61.0 / 13.0 | 61.1 / 13.0 | 61.1 / 13.0 | 61.0 / 13.0 |
| | All (log-uniform) | 54.7 / 24.0 | 54.6 / 24.1 | 54.7 / 24.0 | 54.6 / 24.0 |
| GSL `gsl_sf_cos` | [-π/2, π/2] | 69.9 / 23.2 | 69.8 / 23.2 | 69.7 / 23.1 | 69.9 / 23.1 |
| | All (log-uniform) | 80.7 / 34.6 | 80.7 / 34.7 | 80.6 / 34.9 | 80.7 / 34.8 |
| Cephes `cos` | [-π/2, π/2] | 118 / 62.9 | 119 / 62.9 | 120 / 62.3 | 119 / 62.2 |
| | All (log-uniform) | 71.4 / 59.6 | 71.7 / 57.4 | 71.3 / 57.3 | 71.5 / 57.5 |
| Metallic `cos` | [-π/2, π/2] | 128 / 74.7 | 115 / 45.1 | 122 / 47.3 | 115 / 45.2 |
| | All (log-uniform) | 86.4 / 52.9 | 84.8 / 52.9 | 85.4 / 52.8 | 84.7 / 52.7 |
| pxfm `f_cos` | [-π/2, π/2] | 61.0 / 15.8 | 61.0 / 15.8 | 61.0 / 15.8 | 61.0 / 15.8 |
| | All (log-uniform) | 47.6 / 22.7 | 47.6 / 22.7 | 47.3 / 22.7 | 47.4 / 22.7 |
| `mathri_cos_cr` | [-π/2, π/2] | 46.1 / 10.0<br>(59.7 / 20.7) | 66.5 / 14.8<br>(92.2 / 27.9) | 66.5 / 14.8<br>(92.2 / 28.0) | 66.5 / 14.8<br>(92.3 / 28.0) |
| | All (log-uniform) | 57.0 / 30.4<br>(66.4 / 32.4) | 187 / 186<br>(76.4 / 37.4) | 187 / 187<br>(76.8 / 37.3) | 193 / 191<br>(76.9 / 37.8) |
| `mathri_cos_cr_x2` | [-π/2, π/2] | 58.1 / 10.4<br>(86.5 / 20.9) | 74.8 / 13.5<br>(99.3 / 23.9) | 74.9 / 13.5<br>(99.5 / 24.0) | 74.8 / 13.6<br>(99.5 / 24.0) |
| | All (log-uniform) | 120 / 33.3<br>(138 / 39.8) | 324 / 162<br>(152 / 43.1) | 325 / 162<br>(152 / 43.1) | 322 / 160<br>(152 / 43.3) |
| `mathri_cos_cr_x4` | [-π/2, π/2] | 85.0 / 10.2<br>(138 / 20.9) | 117 / 14.2<br>(156 / 25.4) | 117 / 14.2<br>(158 / 25.5) | 117 / 14.2<br>(157 / 25.5) |
| | All (log-uniform) | 186 / 35.3<br>(226 / 41.5) | 457 / 110<br>(235 / 45.4) | 458 / 110<br>(235 / 45.3) | 472 / 110<br>(235 / 45.5) |
| `mathri_cos_cr_x8` | [-π/2, π/2] | 104 / 9.8<br>(195 / 21.4) | 146 / 12.9<br>(220 / 23.6) | 146 / 13.0<br>(219 / 23.6) | 146 / 13.0<br>(220 / 23.7) |
| | All (log-uniform) | 318 / 37.2<br>(357 / 40.1) | 642 / 79.1<br>(364 / 40.4) | 646 / 79.3<br>(364 / 40.3) | 654 / 78.8<br>(367 / 40.4) |
| `mathri_cos_p0` | [-π/2, π/2] | 38.7 / 6.5<br>(47.9 / 10.7) | 68.5 / 10.9<br>(78.0 / 16.9) | 68.5 / 10.9<br>(77.9 / 16.8) | 68.5 / 10.9<br>(77.9 / 16.9) |
| | All (log-uniform) | 49.7 / 26.4<br>(61.1 / 28.0) | 101 / 99.5<br>(68.5 / 29.8) | 101 / 99.3<br>(69.1 / 29.7) | 101 / 99.5<br>(69.5 / 29.7) |
| `mathri_cos_p0_x2` | [-π/2, π/2] | 49.8 / 5.9<br>(57.6 / 8.4) | 72.8 / 9.6<br>(79.4 / 13.2) | 72.8 / 9.6<br>(79.4 / 13.1) | 72.8 / 9.6<br>(79.8 / 13.2) |
| | All (log-uniform) | 118 / 31.0<br>(124 / 33.0) | 232 / 109<br>(132 / 34.1) | 232 / 109<br>(132 / 34.0) | 232 / 109<br>(132 / 34.0) |
| `mathri_cos_p0_x4` | [-π/2, π/2] | 79.0 / 6.4<br>(84.7 / 8.5) | 107 / 10.5<br>(117 / 14.6) | 110 / 10.5<br>(119 / 14.4) | 110 / 10.5<br>(119 / 14.8) |
| | All (log-uniform) | 185 / 32.2<br>(194 / 34.6) | 366 / 87.6<br>(208 / 37.0) | 365 / 87.7<br>(208 / 37.0) | 366 / 87.6<br>(208 / 37.0) |
| `mathri_cos_p0_x8` | [-π/2, π/2] | 88.2 / 6.5<br>(103 / 8.1) | 126 / 9.8<br>(146 / 13.7) | 125 / 9.7<br>(146 / 13.8) | 126 / 9.8<br>(146 / 13.7) |
| | All (log-uniform) | 287 / 30.5<br>(303 / 32.1) | 538 / 64.1<br>(318 / 34.1) | 537 / 64.0<br>(318 / 34.1) | 538 / 64.1<br>(318 / 34.4) |
| `mathri_cos_p2` | [-π/2, π/2] | 35.4 / 6.0<br>(44.8 / 7.2) | 68.5 / 10.9<br>(77.9 / 16.8) | 68.8 / 10.9<br>(77.8 / 16.9) | 68.3 / 10.9<br>(78.0 / 16.8) |
| | All (log-uniform) | 50.7 / 25.6<br>(61.0 / 26.8) | 103 / 102<br>(68.5 / 29.7) | 103 / 102<br>(68.8 / 29.8) | 103 / 102<br>(69.1 / 29.8) |
| `mathri_cos_p2_x2` | [-π/2, π/2] | 42.4 / 5.0<br>(46.0 / 6.1) | 72.8 / 9.5<br>(79.8 / 13.2) | 72.8 / 9.5<br>(79.9 / 13.2) | 72.8 / 9.5<br>(79.9 / 13.2) |
| | All (log-uniform) | 115 / 30.0<br>(126 / 32.0) | 228 / 107<br>(132 / 34.0) | 228 / 107<br>(132 / 34.0) | 229 / 107<br>(132 / 34.0) |
| `mathri_cos_p2_x4` | [-π/2, π/2] | 72.0 / 5.4<br>(73.8 / 6.4) | 109 / 10.5<br>(120 / 14.8) | 109 / 10.5<br>(117 / 14.4) | 110 / 10.5<br>(117 / 14.3) |
| | All (log-uniform) | 185 / 31.2<br>(199 / 34.0) | 363 / 86.3<br>(208 / 37.0) | 364 / 86.6<br>(209 / 37.1) | 363 / 86.4<br>(208 / 37.1) |
| `mathri_cos_p2_x8` | [-π/2, π/2] | 77.8 / 5.3<br>(84.3 / 6.4) | 126 / 9.9<br>(148 / 13.6) | 126 / 9.8<br>(148 / 13.6) | 126 / 9.9<br>(148 / 13.6) |
| | All (log-uniform) | 284 / 29.3<br>(307 / 34.4) | 526 / 63.0<br>(319 / 34.3) | 527 / 63.2<br>(319 / 34.2) | 527 / 62.9<br>(319 / 34.2) |
| `mathri_cos_p9` | [-π/2, π/2] | 33.7 / 5.3<br>(40.9 / 6.6) | 67.1 / 10.9<br>(77.9 / 16.9) | 68.5 / 10.9<br>(78.0 / 16.9) | 68.2 / 10.9<br>(78.1 / 16.9) |
| | All (log-uniform) | 49.9 / 25.5<br>(56.3 / 26.1) | 101 / 100<br>(68.8 / 29.7) | 101 / 100<br>(68.6 / 29.8) | 101 / 100<br>(68.9 / 29.7) |
| `mathri_cos_p9_x2` | [-π/2, π/2] | 38.5 / 4.2<br>(42.1 / 5.1) | 72.8 / 9.6<br>(80.0 / 13.2) | 72.7 / 9.6<br>(79.1 / 13.1) | 72.8 / 9.6<br>(79.3 / 13.2) |
| | All (log-uniform) | 115 / 28.6<br>(120 / 29.8) | 227 / 107<br>(132 / 34.0) | 227 / 106<br>(132 / 34.0) | 227 / 106<br>(132 / 34.0) |
| `mathri_cos_p9_x4` | [-π/2, π/2] | 64.9 / 4.8<br>(66.2 / 5.6) | 110 / 10.5<br>(117 / 14.4) | 110 / 10.5<br>(117 / 14.4) | 110 / 10.5<br>(117 / 14.3) |
| | All (log-uniform) | 176 / 29.7<br>(190 / 31.5) | 356 / 86.2<br>(209 / 37.0) | 356 / 86.0<br>(208 / 37.1) | 356 / 86.1<br>(209 / 37.0) |
| `mathri_cos_p9_x8` | [-π/2, π/2] | 70.8 / 4.7<br>(75.0 / 5.4) | 126 / 9.9<br>(148 / 13.7) | 126 / 9.7<br>(147 / 13.6) | 126 / 9.8<br>(148 / 13.8) |
| | All (log-uniform) | 268 / 27.7<br>(279 / 31.6) | 518 / 61.8<br>(318 / 34.2) | 517 / 61.7<br>(318 / 34.2) | 518 / 62.0<br>(318 / 34.1) |
| `mathri_cos_p26` | [-π/2, π/2] | 30.2 / 5.0<br>(37.3 / 6.0) | 67.8 / 10.9<br>(77.9 / 16.8) | 68.0 / 10.9<br>(77.8 / 16.8) | 67.8 / 10.9<br>(77.8 / 16.9) |
| | All (log-uniform) | 50.7 / 24.9<br>(57.3 / 25.6) | 103 / 102<br>(69.0 / 29.8) | 103 / 102<br>(68.8 / 29.7) | 103 / 102<br>(69.0 / 29.8) |
| `mathri_cos_p26_x2` | [-π/2, π/2] | 38.5 / 4.0<br>(39.8 / 4.6) | 72.7 / 9.6<br>(80.0 / 13.2) | 72.8 / 9.6<br>(79.2 / 13.2) | 72.8 / 9.6<br>(79.6 / 13.2) |
| | All (log-uniform) | 116 / 27.6<br>(121 / 29.2) | 230 / 107<br>(132 / 34.0) | 230 / 108<br>(132 / 34.0) | 230 / 108<br>(132 / 34.0) |
| `mathri_cos_p26_x4` | [-π/2, π/2] | 65.2 / 4.4<br>(67.2 / 5.0) | 110 / 10.6<br>(117 / 14.4) | 110 / 10.5<br>(117 / 14.4) | 110 / 10.5<br>(117 / 14.4) |
| | All (log-uniform) | 179 / 28.9<br>(184 / 31.2) | 359 / 86.4<br>(208 / 37.0) | 358 / 86.4<br>(208 / 37.0) | 359 / 86.5<br>(208 / 37.0) |
| `mathri_cos_p26_x8` | [-π/2, π/2] | 72.2 / 4.6<br>(73.9 / 4.9) | 130 / 9.9<br>(146 / 13.5) | 130 / 10.0<br>(147 / 13.4) | 130 / 10.0<br>(146 / 13.5) |
| | All (log-uniform) | 269 / 27.2<br>(272 / 28.1) | 519 / 61.8<br>(318 / 33.8) | 520 / 61.7<br>(318 / 33.7) | 519 / 61.7<br>(318 / 33.9) |
| `mathri_cos_in` | [-π/2, π/2] | 62.9 / 12.0<br>(80.6 / 24.9) | 154 / 155<br>(101 / 27.2) | 151 / 155<br>(101 / 27.2) | 154 / 155<br>(101 / 27.2) |
| | All (log-uniform) | 86.6 / 34.1<br>(94.3 / 37.2) | 174 / 172<br>(95.1 / 36.9) | 175 / 171<br>(95.0 / 37.0) | 174 / 172<br>(95.1 / 36.9) |
| `mathri_cos_in_x2` | [-π/2, π/2] | 67.4 / 13.2<br>(89.8 / 23.5) | 173 / 88.0<br>(104 / 25.9) | 173 / 88.0<br>(104 / 25.9) | 173 / 88.0<br>(104 / 26.0) |
| | All (log-uniform) | 154 / 45.3<br>(144 / 44.8) | 243 / 123<br>(153 / 45.7) | 243 / 123<br>(153 / 45.6) | 243 / 123<br>(153 / 45.6) |
| `mathri_cos_in_x4` | [-π/2, π/2] | 95.9 / 12.2<br>(146 / 24.5) | 194 / 48.7<br>(164 / 25.8) | 193 / 48.6<br>(164 / 25.8) | 193 / 48.6<br>(164 / 25.9) |
| | All (log-uniform) | 234 / 44.2<br>(225 / 46.0) | 322 / 80.2<br>(243 / 46.5) | 322 / 80.1<br>(243 / 46.4) | 322 / 80.2<br>(243 / 46.4) |
| `mathri_cos_in_x8` | [-π/2, π/2] | 120 / 12.5<br>(206 / 23.7) | 230 / 29.1<br>(231 / 25.0) | 230 / 29.1<br>(231 / 25.0) | 230 / 29.1<br>(232 / 25.1) |
| | All (log-uniform) | 383 / 44.9<br>(376 / 44.5) | 482 / 60.7<br>(389 / 45.0) | 483 / 60.8<br>(388 / 44.8) | 481 / 60.5<br>(388 / 44.8) |

## Programs

`mathri_cos_*` run the reduction and the kernel of the `mathri_sin_*` of the same accuracy, with the kernel at the table entry `k + 64` (`cos x = sin(x + π/2)`). With FMA the `pN` run the short program of [`mathri_sin_pN`](sin.md#the-pn-programs) for `2^-27 ≤ |x| < 2^20`, and their former programs (`mathri_cos_p0_full` and so on) elsewhere. They return 1 below 2<sup>-27</sup>. The C calls the same kernel function for both.

`mathri_cos_cr` does the same with both stages of `mathri_sin_cr` ([sin.md](sin.md#the-first-stage-of-cr)): the first on `2^-27 ≤ |x| < 2^30`, the second in the work version `mathri_cos_cr_dd`. Its accurate path is that of `mathri_sin_cr` at the entry `j + 64`.

On the M4 their timings are within 10% of those of `mathri_sin_*`. On a Zen 5 all are within a few percent.

Against MPFR, on 1.12 million inputs in each of nine classes, the largest errors of the `pN` with FMA are 0.771, 1.72, 64.1 and 1.2·10<sup>7</sup> ulps. The times of the new programs of `pN` and `in` with FMA are on a cloud virtual machine with an Intel Xeon at 2.3 GHz (AVX-512; clang 18, `-O3 -march=native`), in ticks of the time stamp counter, latency / throughput per element, before and now, the two alternating in one process, the minimum of their runs (the M4 cells above are those of the former programs). For `|x| ≤ π/2`:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_cos_p0` | 30.6 / 9.23 → 29.0 / 6.86 | 38.5 / 8.17 → 33.0 / 6.51 | 46.5 / 4.56 → 40.7 / 3.65 | 59.4 / 3.26 → 49.4 / 2.61 |
| `mathri_cos_p2` | 34.2 / 8.08 → 27.0 / 6.15 | 37.3 / 7.67 → 27.1 / 5.18 | 41.0 / 4.26 → 33.1 / 2.98 | 49.7 / 3.01 → 39.9 / 2.18 |
| `mathri_cos_p9` | 30.5 / 6.91 → 24.2 / 5.83 | 31.8 / 5.91 → 24.5 / 4.32 | 37.0 / 3.35 → 29.9 / 2.59 | 46.5 / 2.33 → 36.2 / 1.87 |
| `mathri_cos_p26` | 30.2 / 5.71 → 20.4 / 4.83 | 30.9 / 4.98 → 21.8 / 4.00 | 32.9 / 2.85 → 29.8 / 2.37 | 40.8 / 2.08 → 37.5 / 1.71 |
| `mathri_cos_in` | 59.2 / 30.65 → 36.8 / 13.92 | 66.1 / 20.74 → 43.5 / 11.10 | 77.0 / 12.45 → 52.4 / 6.34 | 107.6 / 9.31 → 73.7 / 4.82 |

Up to `|x| = 2^20` the times are the same.

The proofs (`Mathri/Cos/`) reuse those of the kernels. The new part is the bound `|cos x| ≥ 2^-61` for every finite double: no double is within 17·2<sup>-65</sup> (≈ 2<sup>-60.9</sup>) of an odd multiple of π/2 (`Mathri/F64/PiDistHCert.lean`).

## Correct rounding

`mathri_cos_cr` rests on `Mathri.TMD.cos_tmd` in [`Mathri/Cos/F64/CR/TMD.lean`](../Mathri/Cos/F64/CR/TMD.lean). It states that no `cos x`, for finite `|x| ≥ 2^-27`, is within `2^-120·|cos x|` of a rounding boundary. The statement is taken from CORE-MATH's list for `cos`, audited by [`tools/tmd_cos.c`](../tools/tmd_cos.c), with about 4 bits of margin.

## Interval version

`mathri_cos_in` (`Mathri/Cos/F64/IN/`, theorem `Mathri.Cos.F64.IN.Gen.certified`) is `mathri_sin_in`'s program for `cos` ([sin.md](sin.md#interval-version), `CosSpec64In`): the kernel of `sin_in` at the table entry `k + 64`, and the accurate path of `mathri_cos_cr` truncated, behind [the same first stage](sin.md#the-first-stage-of-in) with FMA ([`Quick.lean`](../Mathri/Cos/F64/IN/Quick.lean)). Below 2<sup>-27</sup>, `cos x` lies strictly between `1 - 2^-53` and `1`, which are the ends; `±0` gives `[1, 1]`.

Its axiom `Mathri.TMD.cos_in_tmd` ([`Mathri/Cos/F64/IN/TMD.lean`](../Mathri/Cos/F64/IN/TMD.lean), `tools/tmd_cos.c in`) holds for `|x| ≥ 2^-27` with the bound 2<sup>-124</sup>·|cos x| except at 9 inputs, which the cold accurate path (`c64_cos_in_accurate`) checks first. Off them the closest is `0x1.6ac5b262ca1ffp+851`, at 2<sup>-118.78</sup>·|cos x|.

## Directed rounding modes

As for `sin` ([sin.md](sin.md#directed-rounding-modes)), with the table row `k + 64`: with FMA and `|x| < 2^29`, a program of the caller's mode ([`Mathri/Cos/F64/AnyMode/`](../Mathri/Cos/F64/AnyMode/)), faithful for the `pN` and with a rounding test for `cr`; otherwise the end of `mathri_cos_in` that the mode selects (`Mathri.Dir64.isRound`), or the `pN`'s own program in round-to-nearest.

Without FMA, as for `sin` too: the `pN`, `cr`'s first test and `_in` run in the caller's mode on every finite `x` ([`Mathri/Cos/F64/AnyMode/`](../Mathri/Cos/F64/AnyMode/), kernels in [`Mathri/Sin/F64/AnyMode/NoFma/`](../Mathri/Sin/F64/AnyMode/NoFma/)), with the same bound 336·2<sup>-69</sup>.

## Without FMA

`mathri_cos_in` has the stages of [`mathri_sin_in` without FMA](sin.md#without-fma) at the entry `k + 64`, from 2<sup>-27</sup> up ([`Mathri/Cos/F64/IN/NoFma/Fn.lean`](../Mathri/Cos/F64/IN/NoFma/Fn.lean)). In its setting, before and now (the M4 cells above are those of the former program):

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_cos_in` | 116.7 / 83.16 → 46.0 / 24.48 | 162.3 / 68.32 → 57.1 / 19.05 | 248.0 / 54.64 → 79.6 / 13.73 | 449.7 / 52.04 → 139.1 / 13.73 |


The FMA-free programs of [`mathri_sin_*`](sin.md) run at the entry `k + 64`. For `mathri_cos_cr` the accurate path takes over below 2<sup>-26</sup>. Their timings are in parentheses in the table of [Timings](#timings).

`mathri_cos_p0`, `p2`, `p9` and `p26` run the programs of [`mathri_sin_pN` without FMA](sin.md#pn-without-fma) ([`Mathri/Cos/F64/NoFma/Short.lean`](../Mathri/Cos/F64/NoFma/Short.lean), theorems `Mathri.Cos.F64.P0.NoFma.certified` and so on), the short ones from 2<sup>-27</sup> up, with `1` below; `mathri_cos_cr` the reductions of the whole programs (`nfCosFastC`), and is correctly rounded on 3.2 million inputs per class against MPFR. The largest errors of the `pN`, tested as there, are 0.679, 2.18, 64.4 and 1.2·10<sup>7</sup> ulps. In the setting of that section, before and now, for `|x| ≤ π/2`:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_cos_p0` | 32.5 / 13.34 → 29.5 / 11.10 | 36.3 / 10.11 → 34.3 / 8.91 | 43.2 / 5.43 → 42.1 / 4.78 | 67.7 / 4.00 → 63.2 / 3.50 |
| `mathri_cos_p2` | 33.8 / 10.09 → 28.7 / 7.90 | 36.0 / 8.76 → 30.3 / 6.56 | 39.1 / 4.70 → 33.7 / 3.51 | 61.7 / 3.43 → 48.8 / 2.51 |
| `mathri_cos_p9` | 28.7 / 7.48 → 26.7 / 7.03 | 30.4 / 6.20 → 26.9 / 5.40 | 35.8 / 3.32 → 30.6 / 3.00 | 46.5 / 2.36 → 40.5 / 2.11 |
| `mathri_cos_p26` | 25.9 / 6.14 → 24.5 / 5.96 | 28.0 / 5.56 → 24.9 / 4.84 | 32.7 / 3.09 → 30.3 / 2.74 | 43.2 / 2.18 → 38.7 / 1.95 |

`cr` without FMA, before and now, measured as in [sin.md](sin.md#pn-without-fma), in ns (with FMA in that session: 16.1 / 9.82):

| Function | without FMA, before | without FMA, now |
|---|---|---|
| `mathri_cos_cr` | 45.2 / 35.2* | 31.3 / 25.7 |
| `mathri_cos_cr_x8` | 211.3 / 26.0 | 186.6 / 22.6 |

