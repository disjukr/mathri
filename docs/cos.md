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
| `mathri_cos_cr` | [-π/2, π/2] | 46.2 / 10.0<br>(60.1 / 20.8) | 66.5 / 14.8<br>(187 / 187) | 66.5 / 14.8<br>(188 / 189) | 66.5 / 14.8<br>(188 / 191) |
| | All (log-uniform) | 56.5 / 30.3<br>(65.5 / 32.3) | 187 / 186<br>(199 / 196) | 188 / 186<br>(199 / 197) | 193 / 191<br>(205 / 204) |
| `mathri_cos_cr_x2` | [-π/2, π/2] | 58.0 / 10.4<br>(86.4 / 20.9) | 73.3 / 12.8<br>(197 / 101) | 73.2 / 12.9<br>(197 / 101) | 73.3 / 12.9<br>(200 / 100) |
| | All (log-uniform) | 120 / 33.3<br>(139 / 39.9) | 328 / 165<br>(244 / 123) | 322 / 161<br>(244 / 123) | 317 / 161<br>(245 / 123) |
| `mathri_cos_cr_x4` | [-π/2, π/2] | 85.1 / 10.2<br>(141 / 21.1) | 117 / 13.6<br>(272 / 65.5) | 117 / 13.6<br>(273 / 66.0) | 118 / 13.6<br>(282 / 67.6) |
| | All (log-uniform) | 186 / 35.5<br>(226 / 41.4) | 440 / 106<br>(350 / 84.8) | 441 / 106<br>(351 / 84.9) | 450 / 106<br>(362 / 85.9) |
| `mathri_cos_cr_x8` | [-π/2, π/2] | 103 / 9.9<br>(196 / 21.5) | 152 / 13.9<br>(347 / 42.0) | 153 / 14.0<br>(345 / 42.3) | 154 / 14.0<br>(361 / 43.4) |
| | All (log-uniform) | 318 / 37.1<br>(356 / 40.0) | 624 / 76.9<br>(524 / 64.4) | 625 / 77.0<br>(525 / 64.4) | 634 / 76.5<br>(537 / 65.7) |
| `mathri_cos_p0` | [-π/2, π/2] | 38.8 / 6.5<br>(48.0 / 10.8) | 68.1 / 10.9<br>(130 / 131) | 67.9 / 10.9<br>(130 / 132) | 68.5 / 10.9<br>(130 / 131) |
| | All (log-uniform) | 49.4 / 26.1<br>(62.9 / 27.4) | 103 / 100<br>(156 / 155) | 103 / 101<br>(156 / 155) | 103 / 100<br>(156 / 156) |
| `mathri_cos_p0_x2` | [-π/2, π/2] | 49.9 / 5.9<br>(57.5 / 8.4) | 72.8 / 9.6<br>(142 / 71.3) | 72.7 / 9.6<br>(142 / 71.9) | 72.7 / 9.6<br>(141 / 72.1) |
| | All (log-uniform) | 118 / 31.0<br>(124 / 33.0) | 232 / 109<br>(207 / 104) | 232 / 109<br>(207 / 104) | 232 / 109<br>(207 / 104) |
| `mathri_cos_p0_x4` | [-π/2, π/2] | 78.9 / 6.4<br>(84.7 / 8.5) | 110 / 10.5<br>(175 / 40.9) | 110 / 10.5<br>(175 / 40.9) | 110 / 10.5<br>(175 / 40.7) |
| | All (log-uniform) | 185 / 32.3<br>(193 / 34.6) | 365 / 87.6<br>(286 / 69.6) | 363 / 87.0<br>(286 / 69.5) | 363 / 87.1<br>(286 / 69.5) |
| `mathri_cos_p0_x8` | [-π/2, π/2] | 88.1 / 6.5<br>(102 / 8.1) | 126 / 9.9<br>(199 / 24.0) | 126 / 9.9<br>(200 / 23.9) | 126 / 10.0<br>(199 / 24.0) |
| | All (log-uniform) | 287 / 30.4<br>(303 / 32.3) | 531 / 63.7<br>(401 / 49.4) | 537 / 63.9<br>(401 / 49.4) | 538 / 64.1<br>(400 / 49.5) |
| `mathri_cos_p2` | [-π/2, π/2] | 35.4 / 6.0<br>(44.8 / 7.2) | 68.5 / 10.9<br>(126 / 127) | 67.3 / 10.9<br>(126 / 127) | 68.3 / 10.9<br>(126 / 127) |
| | All (log-uniform) | 50.7 / 25.6<br>(59.8 / 26.7) | 103 / 102<br>(156 / 156) | 103 / 102<br>(156 / 156) | 103 / 102<br>(156 / 156) |
| `mathri_cos_p2_x2` | [-π/2, π/2] | 42.5 / 4.9<br>(46.1 / 6.1) | 72.8 / 9.6<br>(129 / 65.5) | 72.7 / 9.6<br>(129 / 65.5) | 72.6 / 9.6<br>(129 / 65.6) |
| | All (log-uniform) | 115 / 29.9<br>(125 / 32.1) | 228 / 106<br>(210 / 106) | 228 / 106<br>(211 / 106) | 228 / 106<br>(210 / 106) |
| `mathri_cos_p2_x4` | [-π/2, π/2] | 72.3 / 5.5<br>(74.0 / 6.4) | 110 / 10.6<br>(161 / 37.6) | 110 / 10.6<br>(162 / 37.6) | 110 / 10.6<br>(161 / 37.6) |
| | All (log-uniform) | 185 / 31.1<br>(199 / 34.0) | 363 / 86.8<br>(291 / 70.2) | 364 / 86.9<br>(291 / 70.1) | 364 / 86.7<br>(291 / 70.3) |
| `mathri_cos_p2_x8` | [-π/2, π/2] | 78.2 / 5.3<br>(84.2 / 6.4) | 126 / 10.0<br>(194 / 23.1) | 126 / 10.0<br>(192 / 23.2) | 126 / 10.1<br>(192 / 23.2) |
| | All (log-uniform) | 284 / 29.4<br>(306 / 34.6) | 526 / 63.0<br>(438 / 53.5) | 527 / 63.1<br>(438 / 53.5) | 527 / 63.1<br>(438 / 53.5) |
| `mathri_cos_p9` | [-π/2, π/2] | 33.8 / 5.3<br>(40.8 / 6.6) | 68.4 / 10.9<br>(125 / 127) | 68.1 / 10.9<br>(124 / 126) | 68.5 / 10.9<br>(125 / 126) |
| | All (log-uniform) | 49.9 / 25.4<br>(56.3 / 25.9) | 101 / 99.9<br>(152 / 150) | 101 / 100<br>(151 / 151) | 101 / 99.8<br>(151 / 150) |
| `mathri_cos_p9_x2` | [-π/2, π/2] | 38.4 / 4.2<br>(42.2 / 5.1) | 72.7 / 9.7<br>(125 / 63.6) | 72.8 / 9.6<br>(125 / 63.5) | 72.6 / 9.6<br>(125 / 63.5) |
| | All (log-uniform) | 113 / 28.1<br>(120 / 29.8) | 227 / 106<br>(203 / 103) | 227 / 106<br>(203 / 103) | 227 / 106<br>(203 / 103) |
| `mathri_cos_p9_x4` | [-π/2, π/2] | 64.9 / 4.8<br>(66.3 / 5.6) | 110 / 10.5<br>(160 / 36.4) | 110 / 10.6<br>(160 / 36.5) | 110 / 10.6<br>(160 / 36.4) |
| | All (log-uniform) | 175 / 29.5<br>(190 / 31.6) | 356 / 85.6<br>(283 / 67.9) | 356 / 85.7<br>(282 / 67.9) | 356 / 85.8<br>(283 / 68.0) |
| `mathri_cos_p9_x8` | [-π/2, π/2] | 71.8 / 4.7<br>(74.9 / 5.4) | 126 / 9.9<br>(173 / 20.8) | 126 / 9.9<br>(173 / 20.7) | 126 / 9.9<br>(174 / 20.7) |
| | All (log-uniform) | 267 / 27.6<br>(280 / 31.6) | 519 / 62.1<br>(400 / 48.8) | 519 / 61.9<br>(401 / 48.8) | 518 / 62.0<br>(400 / 48.9) |
| `mathri_cos_p26` | [-π/2, π/2] | 30.2 / 5.0<br>(37.4 / 6.0) | 67.8 / 10.9<br>(120 / 121) | 68.0 / 10.9<br>(120 / 121) | 68.0 / 10.9<br>(120 / 120) |
| | All (log-uniform) | 50.5 / 24.9<br>(58.5 / 25.4) | 103 / 102<br>(152 / 151) | 103 / 102<br>(152 / 151) | 103 / 102<br>(152 / 151) |
| `mathri_cos_p26_x2` | [-π/2, π/2] | 38.6 / 4.0<br>(39.9 / 4.6) | 72.7 / 9.6<br>(123 / 62.1) | 72.7 / 9.6<br>(123 / 62.1) | 72.7 / 9.6<br>(123 / 62.0) |
| | All (log-uniform) | 116 / 27.6<br>(121 / 29.2) | 229 / 107<br>(203 / 103) | 229 / 107<br>(204 / 103) | 230 / 107<br>(203 / 103) |
| `mathri_cos_p26_x4` | [-π/2, π/2] | 65.6 / 4.4<br>(67.4 / 5.0) | 110 / 10.5<br>(155 / 35.7) | 110 / 10.5<br>(155 / 35.7) | 110 / 10.5<br>(155 / 35.8) |
| | All (log-uniform) | 179 / 29.1<br>(184 / 31.2) | 359 / 86.4<br>(275 / 67.6) | 358 / 86.7<br>(275 / 67.5) | 357 / 86.8<br>(275 / 67.7) |
| `mathri_cos_p26_x8` | [-π/2, π/2] | 72.6 / 4.6<br>(74.0 / 4.8) | 130 / 10.1<br>(169 / 19.9) | 130 / 10.1<br>(169 / 19.9) | 130 / 10.2<br>(169 / 19.9) |
| | All (log-uniform) | 267 / 27.3<br>(272 / 28.4) | 521 / 62.0<br>(378 / 46.7) | 519 / 61.9<br>(377 / 46.5) | 517 / 62.0<br>(378 / 46.7) |
| `mathri_cos_in` | [-π/2, π/2] | 62.9 / 12.0<br>(80.4 / 24.9) | 154 / 156<br>(172 / 172) | 154 / 156<br>(172 / 172) | 154 / 156<br>(172 / 172) |
| | All (log-uniform) | 86.0 / 34.0<br>(94.1 / 37.5) | 173 / 171<br>(182 / 182) | 173 / 171<br>(182 / 182) | 173 / 172<br>(182 / 182) |
| `mathri_cos_in_x2` | [-π/2, π/2] | 67.5 / 13.2<br>(89.5 / 23.6) | 171 / 87.6<br>(195 / 98.8) | 171 / 87.6<br>(195 / 98.7) | 171 / 87.5<br>(195 / 98.7) |
| | All (log-uniform) | 153 / 44.8<br>(144 / 45.0) | 243 / 122<br>(240 / 122) | 244 / 123<br>(240 / 121) | 244 / 123<br>(240 / 122) |
| `mathri_cos_in_x4` | [-π/2, π/2] | 96.0 / 12.3<br>(146 / 24.3) | 194 / 48.6<br>(250 / 62.5) | 193 / 48.8<br>(253 / 63.1) | 193 / 48.6<br>(253 / 62.6) |
| | All (log-uniform) | 234 / 44.2<br>(224 / 45.9) | 322 / 79.2<br>(332 / 81.8) | 321 / 80.1<br>(332 / 81.8) | 322 / 79.9<br>(332 / 81.5) |
| `mathri_cos_in_x8` | [-π/2, π/2] | 119 / 12.5<br>(208 / 23.7) | 231 / 29.1<br>(320 / 40.3) | 230 / 29.1<br>(321 / 40.3) | 230 / 29.1<br>(320 / 40.5) |
| | All (log-uniform) | 383 / 45.0<br>(376 / 44.6) | 482 / 60.7<br>(492 / 61.7) | 482 / 60.5<br>(493 / 61.6) | 482 / 60.8<br>(492 / 61.6) |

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

