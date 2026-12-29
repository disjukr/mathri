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
| `mathri_cos_cr` | [-π/2, π/2] | 47.1 / 10.0<br>(60.6 / 20.8) | 66.5 / 14.4<br>(92.6 / 28.3) | 66.4 / 14.5<br>(92.8 / 28.4) | 66.4 / 14.5<br>(92.8 / 28.4) |
| | All (log-uniform) | 56.5 / 30.3<br>(65.9 / 32.2) | 187 / 186<br>(76.7 / 37.6) | 186 / 186<br>(77.4 / 37.6) | 192 / 191<br>(77.4 / 37.7) |
| `mathri_cos_cr_x2` | [-π/2, π/2] | 55.8 / 9.5<br>(83.6 / 19.7) | 72.7 / 12.4<br>(97.6 / 23.2) | 72.7 / 12.5<br>(97.8 / 23.2) | 72.8 / 12.5<br>(97.8 / 23.3) |
| | All (log-uniform) | 119 / 33.2<br>(137 / 38.9) | 321 / 162<br>(153 / 42.2) | 320 / 161<br>(153 / 42.2) | 323 / 161<br>(154 / 42.5) |
| `mathri_cos_cr_x4` | [-π/2, π/2] | 83.3 / 9.7<br>(128 / 20.0) | 116 / 13.9<br>(154 / 24.9) | 116 / 14.0<br>(154 / 25.0) | 116 / 14.0<br>(155 / 25.0) |
| | All (log-uniform) | 186 / 35.4<br>(216 / 41.5) | 452 / 108<br>(231 / 44.6) | 454 / 108<br>(231 / 44.6) | 462 / 109<br>(231 / 45.0) |
| `mathri_cos_cr_x8` | [-π/2, π/2] | 93.2 / 8.6<br>(182 / 19.9) | 134 / 11.7<br>(217 / 23.1) | 134 / 11.8<br>(217 / 23.1) | 134 / 11.7<br>(217 / 23.1) |
| | All (log-uniform) | 319 / 37.4<br>(353 / 39.1) | 617 / 76.0<br>(357 / 39.2) | 618 / 76.0<br>(357 / 39.2) | 629 / 75.7<br>(360 / 39.6) |
| `mathri_cos_p0` | [-π/2, π/2] | 39.3 / 6.2<br>(48.6 / 10.8) | 67.4 / 10.8<br>(78.1 / 16.9) | 68.9 / 10.8<br>(78.3 / 16.8) | 67.8 / 10.8<br>(78.1 / 16.8) |
| | All (log-uniform) | 49.1 / 26.1<br>(59.8 / 27.8) | 100 / 99.2<br>(68.1 / 29.4) | 100 / 99.2<br>(68.3 / 29.4) | 101 / 99.3<br>(68.0 / 29.5) |
| `mathri_cos_p0_x2` | [-π/2, π/2] | 46.2 / 5.1<br>(55.6 / 7.4) | 70.3 / 8.7<br>(77.3 / 12.2) | 70.3 / 8.7<br>(77.1 / 12.2) | 70.3 / 8.7<br>(77.3 / 12.2) |
| | All (log-uniform) | 116 / 30.2<br>(123 / 32.4) | 234 / 109<br>(132 / 33.5) | 234 / 109<br>(132 / 33.5) | 234 / 109<br>(132 / 33.6) |
| `mathri_cos_p0_x4` | [-π/2, π/2] | 72.8 / 6.0<br>(82.1 / 8.0) | 107 / 10.3<br>(116 / 13.7) | 107 / 10.2<br>(116 / 13.9) | 107 / 10.2<br>(116 / 13.9) |
| | All (log-uniform) | 191 / 31.9<br>(196 / 34.3) | 370 / 89.6<br>(206 / 36.6) | 370 / 89.6<br>(207 / 36.7) | 370 / 89.3<br>(206 / 36.7) |
| `mathri_cos_p0_x8` | [-π/2, π/2] | 78.9 / 5.7<br>(95.5 / 7.2) | 118 / 8.7<br>(141 / 12.7) | 118 / 8.8<br>(141 / 12.7) | 118 / 8.7<br>(141 / 12.6) |
| | All (log-uniform) | 281 / 29.4<br>(291 / 31.2) | 515 / 61.8<br>(314 / 33.2) | 515 / 61.9<br>(314 / 33.1) | 515 / 61.7<br>(314 / 33.1) |
| `mathri_cos_p2` | [-π/2, π/2] | 35.5 / 6.0<br>(44.3 / 7.2) | 68.5 / 10.8<br>(78.1 / 16.7) | 68.4 / 10.8<br>(78.1 / 16.8) | 68.3 / 10.8<br>(78.3 / 16.8) |
| | All (log-uniform) | 50.3 / 25.6<br>(60.0 / 26.7) | 104 / 102<br>(68.2 / 29.4) | 104 / 102<br>(68.8 / 29.6) | 104 / 102<br>(67.9 / 29.5) |
| `mathri_cos_p2_x2` | [-π/2, π/2] | 41.3 / 4.3<br>(45.9 / 5.4) | 70.3 / 8.7<br>(77.4 / 12.2) | 70.3 / 8.7<br>(77.3 / 12.2) | 70.3 / 8.7<br>(77.5 / 12.2) |
| | All (log-uniform) | 115 / 29.1<br>(127 / 31.5) | 230 / 107<br>(132 / 33.5) | 230 / 107<br>(132 / 33.6) | 230 / 107<br>(132 / 33.5) |
| `mathri_cos_p2_x4` | [-π/2, π/2] | 69.9 / 5.2<br>(74.1 / 6.1) | 107 / 10.2<br>(116 / 13.7) | 107 / 10.2<br>(115 / 13.8) | 107 / 10.2<br>(116 / 13.8) |
| | All (log-uniform) | 186 / 31.0<br>(194 / 33.4) | 367 / 88.2<br>(207 / 36.7) | 367 / 88.2<br>(207 / 36.7) | 366 / 87.9<br>(207 / 36.7) |
| `mathri_cos_p2_x8` | [-π/2, π/2] | 73.1 / 4.9<br>(80.1 / 5.9) | 118 / 8.7<br>(141 / 13.0) | 118 / 8.8<br>(141 / 13.0) | 118 / 8.7<br>(141 / 12.8) |
| | All (log-uniform) | 270 / 28.5<br>(297 / 33.3) | 504 / 60.2<br>(314 / 33.6) | 504 / 60.4<br>(315 / 33.5) | 504 / 60.3<br>(314 / 33.4) |
| `mathri_cos_p9` | [-π/2, π/2] | 33.5 / 5.3<br>(40.8 / 6.6) | 67.7 / 10.8<br>(78.0 / 16.8) | 68.8 / 10.8<br>(78.4 / 16.8) | 68.2 / 10.8<br>(78.2 / 16.9) |
| | All (log-uniform) | 49.0 / 25.2<br>(55.5 / 26.2) | 102 / 100<br>(68.4 / 29.4) | 102 / 100<br>(68.2 / 29.4) | 102 / 99.9<br>(68.3 / 29.4) |
| `mathri_cos_p9_x2` | [-π/2, π/2] | 37.0 / 4.0<br>(41.6 / 4.8) | 70.3 / 8.7<br>(77.3 / 12.2) | 70.3 / 8.7<br>(77.2 / 12.2) | 70.2 / 8.7<br>(77.2 / 12.2) |
| | All (log-uniform) | 113 / 27.7<br>(119 / 29.6) | 228 / 106<br>(132 / 33.5) | 228 / 107<br>(132 / 33.5) | 228 / 107<br>(132 / 33.5) |
| `mathri_cos_p9_x4` | [-π/2, π/2] | 62.9 / 4.6<br>(65.7 / 5.4) | 107 / 10.2<br>(116 / 13.9) | 107 / 10.2<br>(116 / 13.8) | 107 / 10.2<br>(116 / 13.8) |
| | All (log-uniform) | 174 / 29.5<br>(190 / 31.7) | 358 / 85.5<br>(207 / 36.8) | 359 / 85.6<br>(207 / 36.8) | 358 / 85.4<br>(207 / 36.8) |
| `mathri_cos_p9_x8` | [-π/2, π/2] | 69.5 / 4.4<br>(72.4 / 5.1) | 118 / 8.7<br>(141 / 12.8) | 118 / 8.7<br>(140 / 12.7) | 118 / 8.6<br>(140 / 12.7) |
| | All (log-uniform) | 265 / 27.4<br>(269 / 28.4) | 502 / 60.1<br>(315 / 33.1) | 502 / 60.1<br>(314 / 33.2) | 503 / 60.1<br>(315 / 33.2) |
| `mathri_cos_p26` | [-π/2, π/2] | 30.9 / 5.0<br>(37.3 / 6.0) | 68.9 / 10.8<br>(78.4 / 16.9) | 67.7 / 10.8<br>(78.2 / 16.8) | 68.0 / 10.9<br>(77.9 / 16.8) |
| | All (log-uniform) | 50.6 / 25.3<br>(56.7 / 25.5) | 104 / 102<br>(68.5 / 29.6) | 104 / 102<br>(68.3 / 29.5) | 104 / 102<br>(68.8 / 29.5) |
| `mathri_cos_p26_x2` | [-π/2, π/2] | 36.6 / 3.5<br>(38.0 / 4.2) | 70.2 / 8.7<br>(77.1 / 12.2) | 70.3 / 8.8<br>(77.3 / 12.2) | 70.3 / 8.7<br>(77.4 / 12.2) |
| | All (log-uniform) | 116 / 27.3<br>(120 / 28.9) | 230 / 108<br>(132 / 33.5) | 230 / 108<br>(132 / 33.5) | 230 / 108<br>(132 / 33.5) |
| `mathri_cos_p26_x4` | [-π/2, π/2] | 63.7 / 4.3<br>(66.6 / 4.9) | 107 / 10.2<br>(116 / 13.9) | 107 / 10.2<br>(116 / 13.9) | 107 / 10.2<br>(116 / 13.9) |
| | All (log-uniform) | 178 / 29.3<br>(183 / 30.7) | 360 / 85.7<br>(207 / 36.7) | 359 / 85.7<br>(206 / 36.8) | 360 / 85.8<br>(206 / 36.8) |
| `mathri_cos_p26_x8` | [-π/2, π/2] | 65.3 / 4.3<br>(71.3 / 4.7) | 119 / 8.8<br>(141 / 12.8) | 119 / 8.9<br>(141 / 12.7) | 119 / 8.8<br>(141 / 12.7) |
| | All (log-uniform) | 267 / 27.0<br>(272 / 28.2) | 515 / 61.5<br>(315 / 33.1) | 515 / 61.6<br>(314 / 33.2) | 514 / 61.7<br>(314 / 33.1) |
| `mathri_cos_in` | [-π/2, π/2] | 63.7 / 11.5<br>(80.6 / 25.0) | 155 / 154<br>(101 / 27.8) | 155 / 154<br>(101 / 27.9) | 153 / 153<br>(101 / 28.0) |
| | All (log-uniform) | 86.1 / 33.3<br>(93.8 / 37.1) | 172 / 172<br>(95.6 / 37.5) | 170 / 172<br>(95.6 / 37.6) | 172 / 172<br>(95.7 / 37.4) |
| `mathri_cos_in_x2` | [-π/2, π/2] | 64.6 / 12.3<br>(88.5 / 22.9) | 170 / 85.5<br>(101 / 25.0) | 170 / 85.5<br>(101 / 25.1) | 170 / 85.5<br>(101 / 25.2) |
| | All (log-uniform) | 153 / 44.0<br>(144 / 44.3) | 243 / 123<br>(153 / 44.9) | 243 / 123<br>(154 / 44.9) | 243 / 123<br>(153 / 44.8) |
| `mathri_cos_in_x4` | [-π/2, π/2] | 93.2 / 11.6<br>(140 / 23.8) | 192 / 47.8<br>(169 / 26.2) | 192 / 47.8<br>(169 / 26.3) | 192 / 47.9<br>(169 / 26.3) |
| | All (log-uniform) | 232 / 44.1<br>(222 / 45.8) | 314 / 78.3<br>(240 / 46.3) | 315 / 78.3<br>(241 / 46.4) | 315 / 78.2<br>(241 / 46.4) |
| `mathri_cos_in_x8` | [-π/2, π/2] | 108 / 10.8<br>(205 / 23.2) | 219 / 27.7<br>(231 / 24.2) | 218 / 27.8<br>(232 / 24.2) | 219 / 27.8<br>(232 / 24.3) |
| | All (log-uniform) | 371 / 43.5<br>(370 / 43.8) | 470 / 59.1<br>(381 / 44.0) | 469 / 59.0<br>(381 / 44.2) | 469 / 59.1<br>(381 / 43.9) |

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

