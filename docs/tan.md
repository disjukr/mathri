# `mathri_tan_*`: binary64 tangent

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `tan` | [-π/2, π/2] | 77.3 / 21.2 | 77.3 / 21.2 | 77.2 / 21.1 | 77.4 / 21.1 |
| | All (log-uniform) | 87.7 / 23.6 | 87.6 / 23.4 | 87.6 / 23.4 | 87.8 / 23.5 |
| glibc `tan` | [-π/2, π/2] | 98.5 / 36.5 | 156 / 161 | 158 / 161 | 157 / 161 |
| | All (log-uniform) | 155 / 112 | 217 / 221 | 217 / 221 | 216 / 221 |
| musl `tan` | [-π/2, π/2] | 126 / 42.4 | 126 / 42.1 | 126 / 42.0 | 126 / 42.1 |
| | All (log-uniform) | 255 / 170 | 256 / 170 | 256 / 170 | 256 / 171 |
| LLVM-libc `tan` | [-π/2, π/2] | 73.7 / 20.6 | 73.7 / 20.6 | 73.7 / 20.6 | 73.8 / 20.6 |
| | All (log-uniform) | 71.1 / 28.5 | 71.2 / 28.7 | 71.3 / 28.6 | 71.3 / 28.6 |
| CORE-MATH `tan` | [-π/2, π/2] | 113 / 44.9 | 113 / 45.0 | 113 / 44.9 | 113 / 44.9 |
| | All (log-uniform) | 97.8 / 58.8 | 97.7 / 57.8 | 97.7 / 58.0 | 97.7 / 57.9 |
| Cephes `tan` | [-π/2, π/2] | 130 / 65.2 | 130 / 65.4 | 131 / 65.4 | 131 / 65.5 |
| | All (log-uniform) | 52.7 / 38.8 | 54.1 / 40.2 | 54.5 / 40.1 | 53.4 / 40.4 |
| Metallic `tan` | [-π/2, π/2] | 153 / 92.3 | 151 / 75.7 | 157 / 78.5 | 151 / 75.6 |
| | All (log-uniform) | 112 / 62.5 | 112 / 62.6 | 112 / 62.8 | 112 / 62.6 |
| pxfm `f_tan` | [-π/2, π/2] | 66.6 / 13.4 | 66.7 / 13.5 | 66.9 / 13.7 | 66.8 / 13.8 |
| | All (log-uniform) | 65.7 / 23.8 | 65.6 / 23.8 | 65.7 / 23.9 | 65.6 / 23.9 |
| `mathri_tan_cr` | [-π/2, π/2] | 54.9 / 17.5<br>(154 / 79.0) | 95.8 / 25.4<br>(153 / 58.0) | 95.8 / 25.5<br>(153 / 57.9) | 96.0 / 25.6<br>(153 / 58.8) |
| | All (log-uniform) | 78.3 / 30.8<br>(118 / 61.5) | 204 / 203<br>(118 / 47.0) | 203 / 203<br>(118 / 47.1) | 212 / 212<br>(118 / 48.0) |
| `mathri_tan_cr_x2` | [-π/2, π/2] | 64.6 / 14.9<br>(178 / 53.8) | 107 / 22.2<br>(163 / 46.5) | 107 / 22.2<br>(163 / 46.4) | 108 / 22.4<br>(163 / 47.3) |
| | All (log-uniform) | 137 / 34.9<br>(208 / 71.0) | 367 / 183<br>(194 / 58.6) | 365 / 183<br>(194 / 58.7) | 371 / 183<br>(195 / 59.7) |
| `mathri_tan_cr_x4` | [-π/2, π/2] | 97.0 / 14.7<br>(276 / 52.4) | 162 / 23.6<br>(253 / 47.0) | 162 / 23.6<br>(253 / 46.9) | 163 / 23.8<br>(254 / 47.7) |
| | All (log-uniform) | 212 / 37.7<br>(366 / 72.9) | 530 / 128<br>(321 / 65.2) | 531 / 128<br>(321 / 65.5) | 540 / 128<br>(323 / 66.3) |
| `mathri_tan_cr_x8` | [-π/2, π/2] | 127 / 13.3<br>(437 / 49.6) | 202 / 19.6<br>(372 / 40.8) | 202 / 19.6<br>(372 / 40.8) | 204 / 19.7<br>(376 / 41.6) |
| | All (log-uniform) | 346 / 38.8<br>(622 / 71.6) | 707 / 87.9<br>(501 / 59.6) | 710 / 88.1<br>(502 / 59.4) | 725 / 88.6<br>(508 / 60.4) |
| `mathri_tan_p0` | [-π/2, π/2] | 53.8 / 14.0<br>(86.2 / 22.0) | 96.6 / 18.2<br>(128 / 34.4) | 96.5 / 18.2<br>(128 / 34.4) | 96.5 / 18.2<br>(128 / 34.4) |
| | All (log-uniform) | 67.4 / 25.8<br>(85.8 / 26.7) | 112 / 109<br>(102 / 32.2) | 112 / 109<br>(102 / 32.4) | 111 / 109<br>(102 / 32.4) |
| `mathri_tan_p0_x2` | [-π/2, π/2] | 61.9 / 11.4<br>(87.6 / 16.6) | 98.7 / 14.4<br>(118 / 24.1) | 98.7 / 14.4<br>(118 / 24.1) | 98.7 / 14.5<br>(118 / 24.1) |
| | All (log-uniform) | 132 / 35.8<br>(138 / 36.3) | 260 / 124<br>(164 / 41.8) | 260 / 124<br>(164 / 41.9) | 261 / 124<br>(164 / 41.9) |
| `mathri_tan_p0_x4` | [-π/2, π/2] | 91.8 / 11.0<br>(122 / 15.6) | 144 / 16.0<br>(172 / 24.1) | 144 / 16.0<br>(172 / 24.1) | 144 / 16.0<br>(173 / 24.1) |
| | All (log-uniform) | 220 / 38.5<br>(231 / 39.6) | 428 / 103<br>(258 / 46.7) | 429 / 103<br>(258 / 47.0) | 430 / 103<br>(258 / 46.8) |
| `mathri_tan_p0_x8` | [-π/2, π/2] | 119 / 10.9<br>(159 / 14.6) | 163 / 12.9<br>(218 / 21.1) | 163 / 12.9<br>(218 / 21.1) | 163 / 12.9<br>(218 / 21.1) |
| | All (log-uniform) | 346 / 36.4<br>(342 / 36.8) | 626 / 76.0<br>(388 / 42.2) | 626 / 76.3<br>(388 / 42.3) | 627 / 76.2<br>(388 / 42.3) |
| `mathri_tan_p2` | [-π/2, π/2] | 48.4 / 6.9<br>(58.7 / 16.2) | 97.3 / 18.2<br>(128 / 34.4) | 97.3 / 18.2<br>(128 / 34.4) | 97.4 / 18.2<br>(128 / 34.4) |
| | All (log-uniform) | 60.4 / 23.4<br>(75.2 / 26.0) | 104 / 102<br>(102 / 32.4) | 104 / 102<br>(102 / 32.3) | 104 / 102<br>(102 / 32.3) |
| `mathri_tan_p2_x2` | [-π/2, π/2] | 53.6 / 5.5<br>(64.3 / 10.0) | 96.1 / 14.2<br>(118 / 24.1) | 96.1 / 14.3<br>(118 / 24.1) | 96.3 / 14.3<br>(118 / 24.1) |
| | All (log-uniform) | 124 / 32.7<br>(133 / 35.5) | 253 / 121<br>(164 / 41.6) | 254 / 121<br>(164 / 41.6) | 252 / 120<br>(164 / 41.6) |
| `mathri_tan_p2_x4` | [-π/2, π/2] | 79.3 / 5.7<br>(94.4 / 10.0) | 143 / 15.9<br>(173 / 24.2) | 143 / 16.0<br>(173 / 24.2) | 143 / 16.0<br>(173 / 24.2) |
| | All (log-uniform) | 200 / 34.6<br>(213 / 38.4) | 410 / 98.0<br>(258 / 46.5) | 411 / 97.8<br>(258 / 46.4) | 410 / 97.8<br>(258 / 46.5) |
| `mathri_tan_p2_x8` | [-π/2, π/2] | 87.2 / 5.2<br>(124 / 9.2) | 163 / 12.9<br>(219 / 21.0) | 163 / 13.0<br>(219 / 21.0) | 163 / 12.9<br>(219 / 21.0) |
| | All (log-uniform) | 309 / 32.8<br>(335 / 35.4) | 577 / 69.8<br>(388 / 42.4) | 577 / 69.7<br>(388 / 42.4) | 577 / 69.6<br>(388 / 42.5) |
| `mathri_tan_p10` | [-π/2, π/2] | 44.3 / 5.6<br>(51.2 / 8.3) | 97.3 / 18.2<br>(81.7 / 22.3) | 97.3 / 18.2<br>(81.7 / 22.2) | 97.3 / 18.2<br>(81.7 / 22.2) |
| | All (log-uniform) | 60.0 / 22.4<br>(69.7 / 23.1) | 104 / 102<br>(78.2 / 27.6) | 104 / 102<br>(78.1 / 27.9) | 104 / 102<br>(78.2 / 27.8) |
| `mathri_tan_p10_x2` | [-π/2, π/2] | 46.6 / 4.4<br>(52.2 / 5.5) | 96.2 / 14.2<br>(79.2 / 16.1) | 96.1 / 14.3<br>(79.2 / 16.1) | 96.2 / 14.2<br>(79.2 / 16.1) |
| | All (log-uniform) | 121 / 29.4<br>(128 / 31.5) | 247 / 117<br>(134 / 36.4) | 247 / 117<br>(134 / 36.4) | 247 / 117<br>(134 / 36.4) |
| `mathri_tan_p10_x4` | [-π/2, π/2] | 71.3 / 4.7<br>(74.1 / 5.6) | 143 / 16.0<br>(133 / 17.3) | 143 / 16.0<br>(133 / 17.2) | 143 / 16.0<br>(133 / 17.2) |
| | All (log-uniform) | 186 / 30.8<br>(196 / 33.3) | 397 / 94.8<br>(221 / 39.5) | 397 / 95.1<br>(220 / 39.6) | 397 / 95.1<br>(221 / 39.6) |
| `mathri_tan_p10_x8` | [-π/2, π/2] | 76.5 / 4.1<br>(84.3 / 5.0) | 163 / 12.9<br>(177 / 16.4) | 163 / 12.9<br>(178 / 16.4) | 163 / 12.9<br>(178 / 16.3) |
| | All (log-uniform) | 282 / 28.7<br>(294 / 30.0) | 546 / 66.2<br>(347 / 36.8) | 547 / 66.1<br>(347 / 36.8) | 545 / 65.9<br>(347 / 36.8) |
| `mathri_tan_p27` | [-π/2, π/2] | 40.5 / 5.0<br>(48.8 / 7.2) | 97.3 / 18.2<br>(81.7 / 22.1) | 97.3 / 18.2<br>(81.7 / 22.1) | 97.3 / 18.2<br>(81.7 / 22.1) |
| | All (log-uniform) | 61.5 / 21.8<br>(70.4 / 22.5) | 106 / 104<br>(78.4 / 27.9) | 106 / 104<br>(78.4 / 27.8) | 106 / 104<br>(78.3 / 27.8) |
| `mathri_tan_p27_x2` | [-π/2, π/2] | 46.3 / 3.8<br>(48.8 / 5.0) | 96.1 / 14.3<br>(79.2 / 16.1) | 96.2 / 14.3<br>(79.2 / 16.1) | 96.2 / 14.3<br>(79.1 / 16.1) |
| | All (log-uniform) | 125 / 28.6<br>(129 / 30.7) | 251 / 119<br>(134 / 36.5) | 251 / 119<br>(134 / 36.4) | 250 / 119<br>(135 / 36.5) |
| `mathri_tan_p27_x4` | [-π/2, π/2] | 72.0 / 4.5<br>(72.3 / 5.1) | 143 / 16.0<br>(133 / 17.2) | 143 / 16.0<br>(133 / 17.2) | 143 / 15.9<br>(133 / 17.2) |
| | All (log-uniform) | 188 / 29.6<br>(194 / 32.2) | 399 / 95.5<br>(221 / 39.6) | 400 / 95.5<br>(221 / 39.6) | 400 / 95.5<br>(221 / 39.6) |
| `mathri_tan_p27_x8` | [-π/2, π/2] | 81.4 / 4.1<br>(84.7 / 4.6) | 163 / 12.9<br>(175 / 15.8) | 163 / 12.9<br>(175 / 15.8) | 163 / 12.9<br>(175 / 15.8) |
| | All (log-uniform) | 287 / 28.2<br>(292 / 28.9) | 562 / 68.2<br>(344 / 36.5) | 562 / 68.0<br>(344 / 36.5) | 561 / 68.2<br>(344 / 36.4) |
| `mathri_tan_in` | [-π/2, π/2] | 61.3 / 17.6<br>(170 / 81.0) | 155 / 154<br>(160 / 56.8) | 155 / 154<br>(160 / 56.9) | 155 / 155<br>(160 / 56.8) |
| | All (log-uniform) | 102 / 33.7<br>(130 / 61.4) | 188 / 188<br>(123 / 46.0) | 188 / 188<br>(123 / 46.0) | 188 / 188<br>(123 / 46.0) |
| `mathri_tan_in_x2` | [-π/2, π/2] | 68.7 / 17.3<br>(170 / 53.9) | 172 / 88.3<br>(167 / 48.5) | 172 / 88.4<br>(167 / 48.5) | 172 / 88.3<br>(167 / 48.5) |
| | All (log-uniform) | 168 / 48.0<br>(204 / 75.2) | 258 / 130<br>(196 / 61.5) | 258 / 130<br>(196 / 61.5) | 258 / 131<br>(196 / 61.5) |
| `mathri_tan_in_x4` | [-π/2, π/2] | 112 / 16.7<br>(268 / 55.3) | 207 / 52.0<br>(254 / 47.2) | 206 / 52.0<br>(253 / 47.2) | 207 / 52.0<br>(253 / 47.3) |
| | All (log-uniform) | 276 / 50.1<br>(341 / 71.4) | 354 / 88.2<br>(312 / 61.1) | 354 / 88.2<br>(311 / 61.1) | 354 / 88.3<br>(311 / 61.1) |
| `mathri_tan_in_x8` | [-π/2, π/2] | 150 / 16.5<br>(429 / 50.2) | 261 / 33.1<br>(387 / 43.7) | 261 / 33.0<br>(388 / 43.7) | 261 / 33.1<br>(388 / 43.8) |
| | All (log-uniform) | 430 / 49.2<br>(573 / 68.3) | 516 / 65.0<br>(494 / 57.3) | 516 / 65.0<br>(493 / 57.3) | 518 / 65.0<br>(494 / 57.2) |

## Programs

With FMA, `mathri_tan_p0` runs [the first stage of `cr`](#the-first-stage-of-cr) without its rounding test ([`QuickUse.lean`](../Mathri/Tan/F64/CR/QuickUse.lean)): faithful with no axiom where its gates pass. Any other input goes to the slow path, the former program, described next.

The slow path, `Mathri.Tan.F64.P0.XInst.certified`, runs the reductions with FMA of [`mathri_sin_*`](sin.md): Cody–Waite below 2<sup>30</sup>, Payne–Hanek above. Its kernel, the C function `tan_fm_kernel` (`fmTanKer` in `Mathri/Tan/F64/P0/XKer.lean`), runs the FMA-free pair kernel of `mathri_sin_cr` (`sin_nf_pair`, `Mathri.NoFma.nfCRKP`) at the table entries `k` and `k + 64`. This gives two double-doubles within 41·2<sup>-64</sup> relatively of `sin x` and `cos x`. That kernel is lighter than the fast kernel of `mathri_sin_cr` with FMA, which is more precise than a faithful `tan` needs. The pair kernel asks for a reduction within 2<sup>-69</sup>, and the reductions with FMA meet it (`TanKerOK` gives 2<sup>-102</sup>). The kernel divides the two as double-doubles (`fmTanQ` in `XQuot.lean`):

* `q = sh/ch`;
* the remainder `t = fma(-q, ch, sh)`;
* `t2 = (t + sl) - q·cl` and the correction `ql = t2/(ch + cl)`;
* `RN(q + ql)`.

The quotient is within 2<sup>-56</sup>·|tan x| of `tan x` before the final rounding (`tqf_num` and `tqf_real` in `XQuotR.lean`, `tqf_spec`), so the result is faithful with no axiom (`fmTanKer_ok`). Below 2<sup>-26</sup> it returns `x`.

The proofs are in `Mathri/Tan/`, with the lower bounds on `|sin x|` and `|cos x|` of the `sin` and `cos` functions. The IR has a division (`div`, `div64`) for it.

With FMA, `mathri_tan_p2`, `p10` and `p27` run the shell of [`mathri_sin_pN`](sin.md#the-pn-programs) for `2^-26 ≤ |x| < 2^20`, and compute `RN(s/c)`, where `s` and `c` are the row of `sin` and that of `cos`, `(c, -s)`, on the same polynomials ([`Mathri/Tan/F64/Short.lean`](../Mathri/Tan/F64/Short.lean)). `p10` and `p27` take the kernels of `mathri_sin_p9` and `p26`; `p2` has a row with one rounding fewer than `mathri_sin_p2`'s, whose two results leave room for the quotient within 4 ulps ([`P2/Short.lean`](../Mathri/Tan/F64/P2/Short.lean)). Any other input goes to the former program of the same tier, by a call that is not cold (`mathri_tan_p2_full` and so on, theorems `Mathri.Tan.F64.P2.GenFull.certified` …): the reductions of the slow path of `p0` and `RN(s/c)` for the results of a `sin` kernel at `k` and `k + 64` (`Mathri/Tan/F64/Div.lean`).

Against MPFR, on 1.12 million inputs in each of nine classes, the largest errors are 0.667 (`p0`), 2.69 (`p2`), 30.9 (`p10`) and 5.3·10<sup>6</sup> (`p27`) ulps.

The times of the new programs with FMA are on a cloud virtual machine with an Intel Xeon at 2.3 GHz (AVX-512; clang 18, `-O3 -march=native`), in ticks of the time stamp counter, latency / throughput per element, before and now, the two alternating in one process, the minimum of their runs (the M4 cells above are those of the former programs). For `|x| ≤ π/2` (`mathri_tan_cr` in an earlier session):

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_tan_cr` | 41.0 / 18.37 → 40.1 / 18.22 | 46.6 / 13.97 → 45.3 / 13.99 | 57.4 / 7.72 → 55.6 / 7.53 | 81.7 / 6.48 → 75.4 / 5.87 |
| `mathri_tan_p0` | 47.0 / 19.09 → 38.6 / 15.32 | 61.7 / 15.70 → 40.1 / 11.11 | 67.0 / 8.70 → 48.1 / 6.26 | 98.7 / 6.59 → 65.8 / 4.38 |
| `mathri_tan_p2` | 39.5 / 11.93 → 38.2 / 8.19 | 56.8 / 12.21 → 39.1 / 6.43 | 62.9 / 6.91 → 44.8 / 3.73 | 88.4 / 4.95 → 61.6 / 2.77 |
| `mathri_tan_p10` | 38.1 / 8.30 → 32.9 / 6.83 | 42.2 / 7.85 → 33.0 / 4.39 | 48.5 / 4.21 → 37.0 / 2.76 | 66.2 / 3.07 → 52.1 / 1.97 |
| `mathri_tan_p27` | 39.5 / 6.86 → 28.9 / 5.78 | 41.8 / 6.99 → 29.4 / 4.06 | 43.8 / 4.12 → 37.3 / 2.37 | 60.4 / 2.88 → 53.1 / 1.78 |
| `mathri_tan_in` | 83.3 / 43.63 → 41.7 / 20.74 | 91.1 / 27.25 → 51.0 / 15.80 | 102.5 / 16.52 → 61.0 / 8.60 | 153.9 / 13.38 → 86.6 / 6.67 |

Up to `|x| = 2^20` the times are the same.

### The first stage of `cr`

`mathri_tan_cr` with FMA has two stages, as [`mathri_sin_cr`](sin.md#the-first-stage-of-cr) does. The first, on `2^-26 ≤ |x| < 2^30`, starts its quotient before the accurate `sin x` and `cos x` are ready ([`Mathri/Tan/F64/CR/QuickFn.lean`](../Mathri/Tan/F64/CR/QuickFn.lean), `Mathri.Tan.tqFn`). It takes the reduction and the polynomials of `sin`'s first stage, then:

    (sh, sl), (ch, cl) = its kernel at the rows K and K + 64
    v1  = fma(r3, A3, r)                                sin r, to 4·10^-11
    sA  = fma( C, v1, fma(S·r2, q1, S));  cA = fma(-S, v1, fma(C·r2, q1, C))
    q0  = sA/cA;  inv = fma(q0, sA, cA)                 1/c = c + s·(s/c), no second division
    rr  = fma(-q0, ch, sh) + fma(-q0, cl, sl)
    y   = fma(rr, inv, q0)                              the result

`q0` and `inv` are within `2^-33`, so correcting `q0` leaves an error of `2^-66` from them. The rest comes from the rows and from the remainder's roundings. Next to a zero or a pole only one of the two rows is small, so the errors are weighed together, relative to `|sin x·cos x|` (`tq_rows`, `tq_rem`): `q0 + rr·inv` is within `292·2^-69 ≈ 2^-60.8` of `tan x`, relatively (`tqQ_spec`); the largest error found is `2^-64.3`. The test is that of `sin` on `q0` and `rr·inv`, with `e = 1.25·2^-61` (`tq_test`). Two gates on `q0` keep the reduction precise: `|x|` below about `2^37·|q0|`, and `|q0| < 2^9` (`tq_gate`). About 0.8% of the inputs go to the second stage, the work version `mathri_tan_cr_dd`, described next.

## Correct rounding

`mathri_tan_cr_dd` fuses both table evaluations (`k` and `k + 64`) into `tanPairIR` so all `r`-only polynomials are computed once, renormalizes `(sh, sl)` and `(ch, cl)` with exact signed Fast2Sum (`f2s_signed`), and computes the quotient with one division (`inv = 1/ch'`, `q = sh'·inv`, `ql = fma(-q, cl', fma(-q, ch', sh') + sl')·inv`, `Mathri.Tan.tanQ`). The quotient adds at most `2^-96` to twice the kernel's relative error (`tq_specG`), with `|ql| ≤ 2^-48·|tan x|`. On the reductions it runs on, the kernel is within `2^-70` ([sin.md](sin.md#the-test-of-the-second-stage)), so `q + ql` is within `2^-69·|tan x|` (`tanPairT_spec`) and Ziv's test has the width `e = q·(3/2^69)`: it takes `q + (ql - e)` when that rounds as `q + (ql + e)` does. Otherwise it goes to the accurate path:

* the 224-bit reduction and kernel of the accurate path of `mathri_sin_cr`, at `j` and `j + 64`, giving `sin` and `cos` as integers `N·2^-σ`;
* both normalized to 161 bits;
* a 136-step restoring division, 8 steps per call of `c64_tan_div8`, giving the quotient within 2<sup>-126</sup>;
* rounding to nearest, as for `sin`, with the binary64 exponent `σc - σs`.

The whole error is within 2<sup>-122</sup>·|tan x|. Below 2<sup>-27</sup> it returns `x`.

The accurate path costs about three times that of `sin`: two kernels and the division. The test sends about 0.007% of the inputs there; with the width `5/2^65` it had before, about 0.17%.

It rests on `Mathri.TMD.tan_tmd` in [`Mathri/Tan/F64/CR/TMD.lean`](../Mathri/Tan/F64/CR/TMD.lean). It states that no `tan x`, for finite `|x| ≥ 2^-27`, is within `2^-122·|tan x|` of a rounding boundary, with one exception: `0x1.dffffffffff1fp-22`, within 2<sup>-132.4</sup>. Its result is stated in the axiom and returned from a comparison. The statement is taken from CORE-MATH's list for `tan`, audited by [`tools/tmd_tan.c`](../tools/tmd_tan.c), with about 5 bits of margin.

The proofs are in `Mathri/Tan/F64/CR/AccDiv.lean` (the division and its error), `C64Acc.lean` (the accurate path as a function of the word), `LinAcc.lean` (its word program) and `C64CR.lean` (Ziv's test and the program).

## Interval version

`mathri_tan_in` (`Mathri/Tan/F64/IN/`, theorem `Mathri.Tan.F64.IN.Gen.certified`) is `mathri_sin_in`'s program for `tan` ([sin.md](sin.md#interval-version), `TanSpec64In`). With FMA its first stage is that of `cr` with the neighbour test on `q0` and `rr·inv`: `lo = q0 + fma(rr, inv, -w)`, `hi = q0 + fma(rr, inv, w)` ([`QuickUse.lean`](../Mathri/Tan/F64/CR/QuickUse.lean)). The second stage:
* The fast path computes the quotient `q + ql` of `mathri_tan_cr_dd`, within `2^-69·|tan x|` of `tan x`, as in [`cr`](#correct-rounding). It is followed by `sin_in`'s test and step toward zero, as narrow as `cr`'s (`Mathri.Sin.zStep`), in place of Ziv's test.
* The accurate path truncates `cr`'s quotient instead of rounding it (`tanCoreG`, `Mathri/Tan/F64/IN/AccOut.lean`).
* Below 2<sup>-27</sup>, `tan x` lies strictly between `x` and its neighbour away from zero, which are the ends; `±0` gives `[x, x]`.

Its axiom `Mathri.TMD.tan_in_tmd` ([`Mathri/Tan/F64/IN/TMD.lean`](../Mathri/Tan/F64/IN/TMD.lean), `tools/tmd_tan.c in`) holds for `|x| ≥ 2^-27` with the bound 2<sup>-122</sup>·|tan x| except at 2 inputs, which the cold accurate path (`c64_tan_in_accurate`) checks first. The accurate quotient is within the same 2<sup>-122</sup>·|tan x| of `tan x`, and the axiom puts every binary64 strictly farther, which is enough (`Mathri.Sin.c64z_truncOKSh`). Off the exceptions the closest is `0x1.20e3e80d2b617p+990`, at 2<sup>-115.05</sup>·|tan x|.

## Directed rounding modes

With FMA and `|x| < 2^29`, `tan` runs another program in the caller's mode ([`Mathri/Tan/F64/AnyMode/`](../Mathri/Tan/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)): the reduction and the table of [`sin`'s](sin.md#directed-rounding-modes), the rows `k` and `k + 64` for the sine and the cosine as double-doubles, and their quotient as one. Every `pN` returns it faithfully rounded, and `cr` returns it if the rounding test decides, which fails on about 1.6% of the inputs. What follows is about those and the other `|x|`.

Without FMA, outside round-to-nearest, `tan` likewise runs in the caller's mode, on every finite `x` ([`Mathri/Tan/F64/AnyMode/NoFma/`](../Mathri/Tan/F64/AnyMode/NoFma/)): the quotient of the double-doubles of the sine and the cosine, within 673·2<sup>-69</sup> of `tan x`. `p0` and `p2` return it faithfully rounded, `p10` and `p27` a single division within 2<sup>-48</sup>, `cr` first tries its rounding test, and `_in` takes its ends from it.

In round-down, round-up and round-toward-zero, `mathri_tan_cr` and its SPMD versions return the end of `mathri_tan_in` that the mode selects (`Mathri.Dir64.isRound`), as `mathri_sin_cr` does ([sin.md](sin.md#directed-rounding-modes)).

On an AMD Zen 5 (x86-64, AVX-512), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD | RZ |
|---|---|---|---|
| `mathri_tan_cr` | 27.8 / 19.5 | 64.6 / 57.8 | 69.7 / 65.9 |
| `mathri_tan_cr_x8` | 124.4 / 14.2 | 330.6 / 39.7 | 331.9 / 40.0 |
| `mathri_tan_in` | 36.2 / 23.6 | 39.5 / 31.9 | 40.6 / 33.8 |
| `mathri_tan_in_x8` | 152.7 / 17.7 | 157.5 / 18.3 | 168.7 / 20.2 |

In a directed mode `mathri_tan_cr` runs the interval version alone, on top of the mode switch, with its exception flags from the ends; the times above are from when it also ran its own program first, for the flags (about twice its round-to-nearest time). The round-to-nearest path is unchanged.

## Without FMA

The FMA-free `mathri_tan_p0` divides the two parts of the FMA-free correctly rounded kernel of `mathri_sin_cr`, at `k` and `k + 64`. The product `q·ch` is split by clearing bits, as in the FMA-free kernels. It reduces as the whole program of [`mathri_sin_p0` without FMA](sin.md#pn-without-fma) does, by Cody–Waite below 64 (`Mathri.Tan.F64.P0.NoFma.certified`, through `Mathri.Tan.nfCTanG_gen`); the kernel asks `|rl| ≤ 2^-51·|rh| + 2^-76`, which `nfCW_oks` gives there. On 3.2 million inputs per class against MPFR its largest error is 0.667 ulps.

`mathri_tan_p2`, `p10` and `p27` (theorems `Mathri.Tan.F64.P2.NoFma.certified` and so on) run the short reduction of [`mathri_sin_pN` without FMA](sin.md#pn-without-fma) for `2^-26 ≤ |x| < 2^11`, and compute `RN(s/c)` of two rows on the same polynomials, as with FMA. `p2` takes the row of `mathri_sin_p0`, within 1.44·2<sup>-53</sup> relatively: the quotient is within (2·1.44 + 1)·2<sup>-53</sup>, under 4 ulps ([`P2/NoFma/Short.lean`](../Mathri/Tan/F64/P2/NoFma/Short.lean)). `p10` and `p27` take those of `mathri_sin_p9` and `p26` ([`NoFma/Short.lean`](../Mathri/Tan/F64/NoFma/Short.lean)). The largest errors, tested as there, are 1.96, 31.2 and 5.3·10<sup>6</sup> ulps. Any other input goes to the former program of the same tier (`mathri_tan_p2_nf_full` and so on, [`Mathri/Tan/F64/NoFma/FnCW.lean`](../Mathri/Tan/F64/NoFma/FnCW.lean)), one division of two whole `sin` kernels without FMA. In the setting of that section, before and now, for `|x| ≤ π/2`:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_tan_p2` | 42.0 / 18.65 → 39.7 / 15.83 | 55.6 / 15.09 → 42.6 / 10.76 | 62.5 / 8.09 → 50.1 / 5.88 | 101.8 / 6.31 → 80.7 / 4.59 |
| `mathri_tan_p10` | 37.3 / 9.45 → 35.4 / 8.32 | 40.0 / 8.36 → 35.9 / 5.74 | 46.4 / 4.49 → 38.5 / 3.10 | 66.6 / 3.27 → 54.7 / 2.22 |
| `mathri_tan_p27` | 34.6 / 7.47 → 32.9 / 7.32 | 37.3 / 7.32 → 33.8 / 5.08 | 43.3 / 3.92 → 38.2 / 2.88 | 64.1 / 2.89 → 54.2 / 2.11 |

`p0` and `cr` without FMA, before and now, measured as in [sin.md](sin.md#pn-without-fma), in ns (with FMA in that session: `p0` 19.9 / 11.9, `cr` 37.3 / 30.4):

| Function | without FMA, before | without FMA, now |
|---|---|---|
| `mathri_tan_p0` | 31.8 / 17.8* | 18.4 / 8.30* |
| `mathri_tan_p0_x8` | 74.5 / 7.70 | 35.0 / 2.86* |
| `mathri_tan_cr` | 52.6 / 47.0 | 40.5 / 33.6 |
| `mathri_tan_cr_x8` | 210.8 / 23.2* | 182.3 / 21.5 |

The quotient of `mathri_tan_p0` is within only 2<sup>-56</sup>, too loose for a useful Ziv test. `mathri_tan_cr` and the second stage of `mathri_tan_in` without FMA therefore run another fast path, as precise as the one with FMA ([`Mathri/Tan/F64/CR/NoFma.lean`](../Mathri/Tan/F64/CR/NoFma.lean), [`Mathri/Tan/F64/IN/NoFma.lean`](../Mathri/Tan/F64/IN/NoFma.lean)):

* the Payne–Hanek reduction without FMA of `mathri_sin`, on every `|x| ≥ 2^-26` (below, the fast path fails and the accurate path takes over), within 2<sup>-69</sup>·|r| + 2<sup>-126</sup>; `cr` reduces by Cody–Waite without FMA below 64 instead (`nfTanFastC`);
* the shared `(sin, cos)` pair kernel of `mathri_sin_cr` without FMA (`nfTanPairIR`), computing the `r`-only polynomials and Dekker splits once and both table entries, within `51·2^-69·|sin X|` (`Mathri.NoFma.nfFKP_ok`);
* exact Fast2Sum renormalization and the one-division quotient `Mathri.Tan.tanQN` (with `sh' - q·ch'` by Dekker's product and `(t + sl') - q·cl'` in two roundings), within `103·2^-69·|tan x|` (`tq_specN`);
* Ziv's test (`cr`) or the test and step toward zero (`in`) with width `7/2^65`. The absolute parts of the reductions without FMA are larger, and the argument that narrows the test [with FMA](#correct-rounding) would give at best about a third of this width.

Both run the same accurate paths, under the same axioms. Their timings are in parentheses in the table of [Timings](#timings).

`mathri_tan_in` without FMA first runs, for `2^-27 ≤ |x|`, [the signed reduction of `mathri_sin_in`](sin.md#without-fma), the same quotient, within `103·2^-69·|tan x|`, and the neighbour test ([`Mathri/Tan/F64/IN/NoFma/Fn.lean`](../Mathri/Tan/F64/IN/NoFma/Fn.lean)). The 0.3% of the inputs that fail it run the program above; the tiny ones, NaN and the infinities a short one. In the setting of `mathri_sin_in`, before and now (the M4 cells above are those of the former program):

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_tan_in` | 156.9 / 103.54 → 107.9 / 72.25 | 165.8 / 65.10 → 114.3 / 41.70 | 194.5 / 38.51 → 133.0 / 25.56 | 301.3 / 30.85 → 214.6 / 21.61 |
