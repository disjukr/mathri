# `mathri_exp_*`: binary64 exponential

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `exp` | [-π/2, π/2] | 64.2 / 18.2 | 64.3 / 18.2 | 64.6 / 18.1 | 64.3 / 18.1 |
| | All (log-uniform) | 47.7 / 22.9 | 47.6 / 23.2 | 47.6 / 23.0 | 47.5 / 23.0 |
| glibc `exp` | [-π/2, π/2] | 35.1 / 5.5 | 35.3 / 5.0 | 35.3 / 5.2 | 35.3 / 5.0 |
| | All (log-uniform) | 29.5 / 24.4 | 29.4 / 24.3 | 29.4 / 24.4 | 29.4 / 24.4 |
| musl `exp` | [-π/2, π/2] | 38.8 / 5.9 | 38.7 / 5.9 | 38.7 / 5.9 | 38.7 / 5.9 |
| | All (log-uniform) | 29.3 / 22.9 | 29.5 / 23.1 | 29.4 / 23.0 | 29.4 / 22.9 |
| LLVM-libc `exp` | [-π/2, π/2] | 56.6 / 10.2 | 56.6 / 10.3 | 56.7 / 10.3 | 56.7 / 10.3 |
| | All (log-uniform) | 35.8 / 30.8 | 32.2 / 27.5 | 33.2 / 28.0 | 32.3 / 27.4 |
| CORE-MATH `exp` | [-π/2, π/2] | 56.1 / 10.2 | 56.0 / 10.3 | 56.1 / 10.2 | 56.1 / 10.2 |
| | All (log-uniform) | 29.2 / 23.5 | 29.5 / 23.5 | 29.4 / 23.1 | 29.6 / 23.6 |
| GSL `gsl_sf_exp` | [-π/2, π/2] | 64.8 / 21.0 | 64.8 / 21.0 | 64.8 / 21.0 | 64.8 / 20.9 |
| | All (log-uniform) | 50.3 / 29.5 | 51.0 / 29.4 | 50.8 / 29.4 | 50.8 / 29.5 |
| Cephes `exp` | [-π/2, π/2] | 96.1 / 43.2 | 95.7 / 43.2 | 95.8 / 43.7 | 95.9 / 43.0 |
| | All (log-uniform) | 55.3 / 28.8 | 54.9 / 29.0 | 54.9 / 29.2 | 55.3 / 28.3 |
| Metallic `exp` | [-π/2, π/2] | 60.1 / 10.2 | 60.1 / 10.2 | 60.0 / 10.2 | 60.0 / 10.2 |
| | All (log-uniform) | 50.0 / 20.5 | 50.0 / 38.0 | 24.6 / 23.6 | 24.6 / 23.6 |
| pxfm `f_exp` | [-π/2, π/2] | 45.7 / 9.1 | 45.7 / 9.2 | 45.7 / 9.2 | 45.7 / 9.2 |
| | All (log-uniform) | 33.5 / 23.7 | 33.4 / 23.5 | 33.3 / 23.7 | 33.3 / 23.6 |
| `mathri_exp_cr` | [-π/2, π/2] | 31.2 / 8.7<br>(62.6 / 9.6) | 50.9 / 11.3<br>(83.9 / 15.6) | 50.9 / 11.3<br>(83.9 / 15.5) | 50.8 / 11.3<br>(83.9 / 15.7) |
| | All (log-uniform) | 24.7 / 8.7<br>(27.4 / 8.6) | 148 / 148<br>(35.5 / 26.1) | 148 / 147<br>(35.5 / 26.1) | 150 / 149<br>(35.6 / 26.1) |
| `mathri_exp_cr_x2` | [-π/2, π/2] | 43.6 / 6.9<br>(50.2 / 9.0) | 60.3 / 9.6<br>(80.8 / 13.7) | 60.4 / 9.6<br>(80.9 / 13.7) | 60.3 / 9.6<br>(81.0 / 13.7) |
| | All (log-uniform) | 23.2 / 6.0<br>(25.3 / 6.1) | 200 / 96.8<br>(74.5 / 22.5) | 196 / 96.6<br>(74.6 / 22.5) | 199 / 97.5<br>(74.6 / 22.4) |
| `mathri_exp_cr_x4` | [-π/2, π/2] | 68.3 / 7.4<br>(78.0 / 9.6) | 96.2 / 10.8<br>(116 / 14.4) | 96.3 / 10.8<br>(117 / 14.4) | 96.2 / 10.9<br>(117 / 14.5) |
| | All (log-uniform) | 51.5 / 6.0<br>(50.6 / 6.2) | 280 / 66.3<br>(112 / 19.2) | 281 / 66.7<br>(112 / 19.3) | 291 / 66.6<br>(112 / 19.2) |
| `mathri_exp_cr_x8` | [-π/2, π/2] | 77.9 / 7.3<br>(94.2 / 9.1) | 110 / 9.5<br>(135 / 12.3) | 110 / 9.5<br>(135 / 12.3) | 110 / 9.4<br>(135 / 12.3) |
| | All (log-uniform) | 73.5 / 7.5<br>(78.0 / 7.4) | 339 / 40.7<br>(144 / 15.3) | 340 / 40.6<br>(144 / 15.2) | 347 / 40.9<br>(144 / 15.2) |
| `mathri_exp_p0` | [-π/2, π/2] | 29.1 / 5.0<br>(41.1 / 5.3) | 39.2 / 7.0<br>(49.4 / 7.0) | 39.2 / 7.0<br>(49.4 / 7.0) | 39.1 / 7.0<br>(49.4 / 7.0) |
| | All (log-uniform) | 25.0 / 6.2<br>(26.9 / 6.3) | 85.5 / 73.0<br>(45.3 / 25.5) | 85.6 / 73.0<br>(45.2 / 25.6) | 85.7 / 73.0<br>(45.0 / 25.5) |
| `mathri_exp_p0_x2` | [-π/2, π/2] | 38.5 / 3.9<br>(42.8 / 4.8) | 49.1 / 5.0<br>(52.6 / 5.8) | 49.1 / 5.0<br>(52.7 / 5.9) | 49.1 / 5.0<br>(52.8 / 5.9) |
| | All (log-uniform) | 22.4 / 5.3<br>(24.6 / 5.5) | 136 / 61.4<br>(61.9 / 14.8) | 136 / 61.5<br>(61.7 / 14.7) | 136 / 61.6<br>(61.9 / 14.7) |
| `mathri_exp_p0_x4` | [-π/2, π/2] | 60.6 / 4.5<br>(66.6 / 5.3) | 78.7 / 5.8<br>(93.1 / 7.5) | 78.8 / 5.8<br>(93.1 / 7.4) | 78.7 / 5.8<br>(93.1 / 7.4) |
| | All (log-uniform) | 51.1 / 5.3<br>(53.8 / 5.4) | 215 / 47.8<br>(106 / 11.6) | 215 / 48.0<br>(106 / 11.6) | 215 / 48.0<br>(106 / 11.6) |
| `mathri_exp_p0_x8` | [-π/2, π/2] | 67.0 / 4.8<br>(76.6 / 5.1) | 83.1 / 5.4<br>(104 / 7.0) | 82.9 / 5.3<br>(104 / 6.9) | 83.1 / 5.4<br>(104 / 7.0) |
| | All (log-uniform) | 73.0 / 6.1<br>(76.0 / 6.4) | 265 / 30.3<br>(125 / 10.1) | 264 / 30.1<br>(125 / 10.2) | 264 / 30.2<br>(125 / 10.1) |
| `mathri_exp_p1` | [-π/2, π/2] | 28.8 / 5.0<br>(39.2 / 5.0) | 39.2 / 7.0<br>(49.5 / 7.0) | 39.2 / 7.0<br>(49.8 / 7.0) | 39.2 / 7.0<br>(49.5 / 7.0) |
| | All (log-uniform) | 25.1 / 6.3<br>(26.9 / 6.3) | 85.5 / 72.9<br>(45.2 / 25.0) | 85.5 / 72.9<br>(45.3 / 25.0) | 85.6 / 72.9<br>(45.1 / 25.0) |
| `mathri_exp_p1_x2` | [-π/2, π/2] | 32.8 / 3.1<br>(41.0 / 4.0) | 49.1 / 5.0<br>(52.8 / 5.9) | 49.1 / 5.0<br>(52.8 / 5.9) | 49.1 / 5.0<br>(53.0 / 5.9) |
| | All (log-uniform) | 21.9 / 5.3<br>(24.4 / 5.5) | 135 / 61.4<br>(62.0 / 14.7) | 135 / 61.3<br>(61.8 / 14.8) | 135 / 61.3<br>(61.9 / 14.7) |
| `mathri_exp_p1_x4` | [-π/2, π/2] | 53.9 / 3.9<br>(62.9 / 4.6) | 78.7 / 5.8<br>(93.1 / 7.5) | 78.8 / 5.8<br>(93.1 / 7.5) | 78.4 / 5.8<br>(93.1 / 7.4) |
| | All (log-uniform) | 49.9 / 5.2<br>(46.7 / 5.2) | 214 / 47.8<br>(106 / 11.6) | 214 / 47.8<br>(106 / 11.7) | 214 / 47.8<br>(106 / 11.6) |
| `mathri_exp_p1_x8` | [-π/2, π/2] | 56.2 / 4.2<br>(76.9 / 4.7) | 86.2 / 5.5<br>(111 / 7.5) | 86.0 / 5.5<br>(111 / 7.5) | 86.3 / 5.5<br>(111 / 7.5) |
| | All (log-uniform) | 71.4 / 6.4<br>(83.5 / 7.0) | 272 / 31.2<br>(132 / 10.5) | 272 / 31.2<br>(132 / 10.5) | 271 / 31.4<br>(132 / 10.5) |
| `mathri_exp_p4` | [-π/2, π/2] | 28.6 / 5.0<br>(35.9 / 5.0) | 39.2 / 7.0<br>(49.5 / 7.0) | 39.2 / 7.0<br>(49.5 / 7.0) | 39.2 / 7.0<br>(49.4 / 7.0) |
| | All (log-uniform) | 24.9 / 6.8<br>(26.8 / 6.3) | 86.0 / 72.5<br>(45.7 / 24.9) | 85.8 / 72.5<br>(45.6 / 24.9) | 85.6 / 72.7<br>(45.6 / 24.9) |
| `mathri_exp_p4_x2` | [-π/2, π/2] | 32.8 / 3.0<br>(37.5 / 3.7) | 49.1 / 5.0<br>(52.8 / 5.9) | 49.1 / 5.0<br>(53.0 / 5.9) | 49.1 / 5.0<br>(52.7 / 5.9) |
| | All (log-uniform) | 22.1 / 5.2<br>(24.1 / 5.4) | 136 / 61.5<br>(61.6 / 14.7) | 135 / 61.5<br>(61.8 / 14.7) | 136 / 61.6<br>(61.8 / 14.7) |
| `mathri_exp_p4_x4` | [-π/2, π/2] | 53.8 / 3.8<br>(60.0 / 4.2) | 78.5 / 5.8<br>(93.1 / 7.5) | 78.5 / 5.8<br>(93.1 / 7.5) | 78.6 / 5.8<br>(93.1 / 7.4) |
| | All (log-uniform) | 49.1 / 5.1<br>(46.0 / 5.3) | 214 / 47.6<br>(106 / 11.6) | 214 / 47.6<br>(106 / 11.6) | 214 / 47.6<br>(106 / 11.7) |
| `mathri_exp_p4_x8` | [-π/2, π/2] | 61.1 / 3.9<br>(72.0 / 4.4) | 89.3 / 5.7<br>(111 / 7.5) | 89.4 / 5.7<br>(111 / 7.4) | 89.4 / 5.6<br>(111 / 7.5) |
| | All (log-uniform) | 74.8 / 6.3<br>(83.3 / 7.0) | 273 / 31.1<br>(131 / 10.7) | 275 / 31.4<br>(131 / 10.6) | 273 / 31.4<br>(132 / 10.5) |
| `mathri_exp_p30_x2` | [-π/2, π/2] | 27.2 / 2.6<br>(36.4 / 3.3) | 49.1 / 5.0<br>(53.1 / 5.9) | 49.1 / 5.0<br>(53.0 / 5.9) | 49.1 / 5.0<br>(53.0 / 5.9) |
| | All (log-uniform) | 22.2 / 5.2<br>(24.4 / 5.4) | 135 / 61.4<br>(61.8 / 14.8) | 136 / 61.6<br>(61.9 / 14.8) | 135 / 61.3<br>(61.8 / 14.7) |
| `mathri_exp_p30_x4` | [-π/2, π/2] | 50.0 / 3.8<br>(58.5 / 4.2) | 78.7 / 5.8<br>(93.1 / 7.5) | 78.6 / 5.8<br>(93.1 / 7.5) | 78.6 / 5.8<br>(93.1 / 7.4) |
| | All (log-uniform) | 50.4 / 5.1<br>(52.6 / 5.2) | 214 / 47.5<br>(106 / 11.7) | 214 / 47.6<br>(106 / 11.6) | 214 / 47.6<br>(106 / 11.6) |
| `mathri_exp_p30_x8` | [-π/2, π/2] | 58.1 / 3.9<br>(63.6 / 4.0) | 92.2 / 5.6<br>(104 / 7.0) | 92.4 / 5.6<br>(104 / 7.0) | 92.6 / 5.6<br>(104 / 6.9) |
| | All (log-uniform) | 73.9 / 6.6<br>(75.2 / 6.2) | 271 / 30.9<br>(125 / 10.2) | 271 / 30.9<br>(125 / 10.2) | 272 / 30.8<br>(125 / 10.2) |
| `mathri_exp_p49` | [-π/2, π/2] | 22.0 / 4.0<br>(21.5 / 4.0) | 39.1 / 7.0<br>(49.4 / 8.0) | 39.1 / 7.0<br>(49.4 / 8.0) | 39.2 / 7.0<br>(49.4 / 8.0) |
| | All (log-uniform) | 24.7 / 6.1<br>(26.1 / 6.3) | 85.5 / 72.8<br>(45.1 / 25.1) | 85.5 / 72.9<br>(45.0 / 25.1) | 85.6 / 72.7<br>(45.0 / 25.2) |
| `mathri_exp_p49_x2` | [-π/2, π/2] | 14.7 / 2.5<br>(14.7 / 3.0) | 49.1 / 5.0<br>(53.4 / 5.9) | 49.1 / 5.0<br>(53.3 / 5.9) | 49.1 / 5.0<br>(53.2 / 5.9) |
| | All (log-uniform) | 18.6 / 4.1<br>(20.0 / 4.2) | 134 / 60.8<br>(62.1 / 14.8) | 134 / 60.7<br>(61.6 / 14.8) | 135 / 60.8<br>(61.9 / 14.8) |
| `mathri_exp_p49_x4` | [-π/2, π/2] | 37.1 / 3.7<br>(37.1 / 3.7) | 78.3 / 5.8<br>(93.1 / 7.4) | 78.4 / 5.8<br>(93.1 / 7.4) | 78.4 / 5.8<br>(93.1 / 7.4) |
| | All (log-uniform) | 40.4 / 3.9<br>(42.7 / 4.0) | 212 / 47.2<br>(106 / 11.7) | 212 / 47.1<br>(106 / 11.7) | 212 / 47.1<br>(106 / 11.7) |
| `mathri_exp_p49_x8` | [-π/2, π/2] | 48.5 / 3.0<br>(44.5 / 2.9) | 95.0 / 5.8<br>(104 / 7.2) | 94.9 / 5.8<br>(104 / 7.2) | 95.0 / 5.8<br>(104 / 7.2) |
| | All (log-uniform) | 65.7 / 5.7<br>(61.0 / 5.0) | 264 / 29.6<br>(128 / 10.3) | 261 / 29.4<br>(128 / 10.3) | 263 / 29.4<br>(128 / 10.3) |
| `mathri_exp_in` | [-π/2, π/2] | 48.4 / 10.6<br>(57.1 / 11.4) | 132 / 131<br>(83.0 / 18.3) | 133 / 131<br>(83.0 / 18.3) | 133 / 131<br>(83.0 / 18.4) |
| | All (log-uniform) | 31.4 / 19.7<br>(30.0 / 19.7) | 116 / 117<br>(28.5 / 22.2) | 116 / 117<br>(28.6 / 22.3) | 116 / 117<br>(28.6 / 22.2) |
| `mathri_exp_in_x2` | [-π/2, π/2] | 56.3 / 9.8<br>(55.4 / 11.1) | 155 / 77.8<br>(91.0 / 16.8) | 155 / 77.9<br>(91.0 / 16.8) | 155 / 77.8<br>(90.9 / 16.8) |
| | All (log-uniform) | 47.3 / 16.7<br>(47.6 / 17.0) | 134 / 68.2<br>(59.1 / 23.5) | 134 / 68.0<br>(59.3 / 23.5) | 134 / 68.1<br>(59.3 / 23.5) |
| `mathri_exp_in_x4` | [-π/2, π/2] | 83.4 / 10.3<br>(84.2 / 11.5) | 180 / 44.4<br>(125 / 17.6) | 181 / 44.2<br>(125 / 17.6) | 181 / 44.4<br>(125 / 17.6) |
| | All (log-uniform) | 72.7 / 10.9<br>(74.6 / 11.2) | 163 / 39.5<br>(136 / 30.6) | 163 / 39.5<br>(137 / 30.7) | 163 / 39.4<br>(137 / 30.6) |
| `mathri_exp_in_x8` | [-π/2, π/2] | 98.3 / 9.6<br>(107 / 10.9) | 209 / 26.1<br>(154 / 15.7) | 209 / 26.1<br>(155 / 15.7) | 209 / 26.1<br>(154 / 15.7) |
| | All (log-uniform) | 109 / 12.1<br>(109 / 11.8) | 209 / 26.0<br>(267 / 32.5) | 207 / 25.9<br>(267 / 32.5) | 209 / 25.9<br>(266 / 32.3) |

Against `mathri_exp2_*` the reduction takes five operations (a multiplication, an addition, a subtraction and two FMAs) where `exp2`'s takes three.

## Programs

The inputs outside the fast path whose result is trivial, tiny and huge `x`, take a [second fast path](optimizing.md#inputs-of-every-magnitude) with no unpredictable branch, in front of the slow one (`Mathri/Exp/F64/Quick.lean`, `QuickInst.lean`).

Both functions evaluate `e^x` as `2^(x/log 2)` on one fast path (`Mathri/Exp/F64/Fn.lean`). Its kernel reduces `x` by multiples of `log 2/4096` (Cody–Waite), then runs the binary64 `exp2`'s table product and the rest of its main path ([exp2.md](exp2.md)) on `x/log 2`:

    s  = x·INV + 1.5·2^52;  k = s - 1.5·2^52           k = round(4096x/log 2), INV ≈ 4096/log 2
    zh = fma(-k, L2H, x)                               exact
    z  = fma(-k, L2L, zh)                              z ≈ x - k·log 2/4096, |z| ≤ 0.7·2^-13
    th + tl ≈ T0[i0]·T1[i1]                            exp2's tables, k = 4096·ie + 64·i0 + i1
    q  = z·(C2 + z·(C3 + z·C4))                        (e^z - 1 - z)/z
    fl = fma(th·z, q, th·z) + tl,  y = th + fl         ≈ e^z·2^(i0/64 + i1/4096) = 2^(x/log 2 - ie)

The word of `s` ends in `k` as that of `exp2`'s `s` does, so the indices and `ie` are read off it the same way. `zh` is exact: `L2H` is a multiple of 2<sup>-65</sup>, and `x` one of 2<sup>-66</sup> unless `k = 0`. `INV`, `L2H`, `L2L` and the coefficients (`1/2` and the binary64 values nearest to `1/6` and `1/24`) come from [`tools/synth_exp.py`](../tools/synth_exp.py), and the kernel checks them against both ends of the 128-bit enclosure of log 2 (`Ef64Inst` in `Mathri/Exp/F64/Kernel.lean`). `th + fl` is within 44·2<sup>-69</sup> of 2<sup>x/log 2 - ie</sup>, relatively (`efKer64_spec`): the reduction adds about 2<sup>-67</sup> to the error of `exp2`'s kernel, and the main paths of `exp2` were proved for any kernel within that bound. `efKer64F` (`Mathri/Exp/F64/KernelF.lean`), the kernel of `expm1`, `sinh`, `cosh` and `tanh` with FMA, computes `s = fma(x, INV, 1.5·2^52)` and `q = z·fma(z, fma(z, C4, C3), C2)`, two FMAs on the chain in place of two products and two sums, within the same bound (`efKer64F_spec`).

The ends of the range are irrational, and the program tests `x` against the binary64 values around them: `x ≥ 0x1.62e42fefa39fp9` (the least binary64 above 1024·log 2) and `+∞` give `+∞`; `x ≤ -0x1.74910d52d3052p9` (the greatest binary64 below −1075·log 2) and `-∞` give `+0`; `|x| < 2^-56` gives `1`; NaN gives NaN. The results below 2<sup>-1022</sup> (`x < -0x1.6232bdd7abcd2p9`, about −1022·log 2) are rounded once onto the subnormal grid, as in `exp2`.

So `mathri_exp_p0` is faithful with no axiom. Both functions need an FMA (`zh`, `z`, `tl` and `fl`); see [Without FMA](#without-fma).

## `p0`, `p1` and `p4`

These three are the kernel of [`cr`'s first stage](#the-first-stage) without its rounding test, on `|x| < 700` (one comparison of the word, which also excludes NaN and ±∞), and the faithful program of [Programs](#programs), in place, elsewhere (`Mathri/Exp/F64/PnFn.lean`, `Mathri.Exp.pnEFn`; certified in `Mathri/Exp/F64/PnInst.lean`). The [timings](#timings) above are older than they are.

    s = fma(x, INV, 1.5·2^52);  k = s - 1.5·2^52       k = round(512x/log 2)
    z = fma(-k, L2H, x)                                exact
    l = fma(-k, L2L, z) + tr                           p0; p1 and p4 leave out the tail tr
    q = fma(z², p(z), l)
    y = fma(t, q, t)

* **The reduction in parallel.** The low part `k·L2L` goes only into the linear term `l`. The polynomial takes the exact `z`, one FMA earlier, so the terms of degree 2 and above miss `k·L2L·(e^z - 1)`, at most `2^-56`.
* **What each leaves out.** `p0` reads the tail `tr` of the table (each `T[j]` is within half a unit without it) and has degree 4: it is faithful. `p1` drops the tail. `p4` has a cubic besides, whose `C2 = 1/2 + 0.828·h²/24` absorbs most of the missing `z⁴/24` (the device of [`p9`](#p9)). `Mathri/Exp2/F64/PnEnd.lean` turns the error of `t + t·q` into the promise (`pnEnd_p0`, `pnEnd_p1`, `pnEnd_pN`).
* **Tiny `x`.** `p0` also leaves `|x| < 2^-54` to the program for the rest (`Mathri/Exp/F64/P0/WindowFn.lean`), by the same one comparison: there `z²` underflows, which costs an x86 core over 100 cycles, and the program returns early.
* **Without FMA** `p0` and `p4` are the same programs with products and sums and a 30-bit `L2H` (`PnInst.p0NoFma`, `.p4NoFma`). `p1` without FMA stays [the one on 256 entries](#without-fma), which is no slower.

None needs an axiom. Outside round-to-nearest they run `p0`'s program of every mode ([Directed rounding modes](#directed-rounding-modes)). On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 25 runs, before and after:

| | x1 | x2 | x4 | x8 |
|---|---|---|---|---|
| `exp_p0`, before | 17.95 / 5.63 | 19.43 / 4.25 | 23.27 / 3.04 | 38.69 / 2.54 |
| `exp_p0`, now | 11.93 / 4.00 | 14.25 / 2.44 | 18.12 / 1.96 | 25.08 / 1.57 |
| `exp_p1`, before | 14.93 / 3.70 | 14.66 / 2.43 | 21.48 / 1.82 | 22.29 / 1.27 |
| `exp_p1`, now | 11.59 / 3.72 | 12.72 / 2.13 | 17.11 / 1.82 | 22.30 / 1.21 |
| `exp_p4` | 10.77 / 3.71 | 11.98 / 2.13 | 15.74 / 1.80 | 21.92 / 1.17 |
| `exp_p0` without FMA, before | 15.73 / 5.96 | 18.34 / 4.14 | 22.54 / 2.69 | 32.69 / 2.08 |
| `exp_p0` without FMA, now | 12.58 / 3.51 | 12.84 / 2.23 | 14.63 / 1.60 | 20.60 / 1.35 |
| `exp_p4` without FMA | 11.13 / 3.14 | 10.92 / 1.79 | 12.19 / 1.39 | 16.07 / 0.92 |

## `p30`

`mathri_exp_p30` … `_p48` run a program without a table in their SPMD versions, where a table costs a gather, and `p4` in scalar code, where it is the faster of the two. The program ([`Mathri/Exp2/F64/P30/Fn.lean`](../Mathri/Exp2/F64/P30/Fn.lean), `Mathri.Exp2.p30Fn`; certified in `Mathri/Exp/F64/P30/Gen.lean`) is, on `|x| < 700`,

    s = fma(x, 1/log 2, 1.5·2^52);  k = s - 1.5·2^52
    z = fma(-k, log 2, x);  w = z²                      one constant for log 2
    p = fma(w, fma(w, fma(z, C5, C4), fma(z, C3, C2)), fma(z, C1, 1))
    y = p·2^k                                           through the exponent field

and the faithful program, in place, elsewhere. `1 + C1·z + … + C5·z^5` is the relative minimax fit of e<sup>z</sup> on `|z| ≤ 0.3466` with constant term `1`: within 9.4·10<sup>-8</sup> (`Mathri.Exp2.p30_cert`, by `interval`), which is 2<sup>29.7</sup> ulp, and the roundings and the reduction add less than 2<sup>-34</sup> (`p30F_spec`). The largest error found is 2<sup>29.4</sup> ulp. `exp2` and `exp10` run the same program with their own constants, `Cᵢ·(log b)^i`. No axiom. Without FMA every fused step is a product and a sum (`p30NoFma`, for `exp` and `exp10`). On a 2.1 GHz Xeon (AVX-512, FMA, `-O3 -march=native`), latency / throughput in ns per element, the minimum of two runs:

| | x2 | x4 | x8 |
|---|---|---|---|
| `exp_p4`, GCC | 10.4 / 1.60 | 14.2 / 1.29 | 19.8 / 1.00 |
| `exp_p30`, GCC | 10.5 / 1.37 | 12.1 / 1.06 | 15.0 / 0.73 |
| `exp_p4`, Clang | 8.5 / 1.28 | 11.6 / 0.72 | 13.7 / 0.55 |
| `exp_p30`, Clang | 9.9 / 1.18 | 9.9 / 0.77 | 12.8 / 0.55 |

## `p1`

With FMA this program is replaced by the one [above](#p0-p1-and-p4) and serves no name; its FMA-free variant is the public `p1` there.

`mathri_exp_p1` runs the reduction above with multiples of `log 2/256` where `|x| < 700`, then `exp2`'s `p1` table and last step ([exp2.md](exp2.md#p1)), and is `mathri_exp_p0` elsewhere (`Mathri/Exp/F64/P1/Fn.lean`):

    s  = fma(x, INV, 1.5·2^52);  n = s - 1.5·2^52       n = round(256x/log 2), INV ≈ 256/log 2
    zh = fma(-n, L2H, x);  z = fma(-n, L2L, zh)         z ≈ x - n·log 2/256, |z| ≤ 1.355·2^-10
    t  = 2^⌊n/256⌋·T[n mod 256]                         read from the word of s
    q  = fma(z, fma(z, fma(z, C4, C3), C2), 1)          (e^z - 1)/z, Horner
    y  = fma(t, z·q, t)

`INV`, `L2H` and `L2L` are `mathri_exp_p0`'s divided by 16, and `C2 … C4` its coefficients. `p = z·q` is within 46·2<sup>-60</sup> of `e^zt - 1`, `zt` the exact `x - n·log 2/256`: 44 for the polynomial (its missing degree-5 term), 1 for the roundings, 1 for `z - zt`. The last step of `exp2_p1` then gives 15/8 ulp (`efP1Fn_spec`): `p1`. The random tests find at most 1.33 ulp.

It uses FMA; without it, `mathri_exp_p1` runs the variant of [Without FMA](#without-fma).

## `p9`

This program is a work version: [`p4`](#p0-p1-and-p4) is as fast and more accurate, so `mathri_exp_p9` runs that.

`mathri_exp_p9` is the `p1` above with a one-step reduction and a cubic where `|x| < 700`, and `mathri_exp_p0` elsewhere (`Mathri/Exp/F64/P9/`):

    s  = fma(x, INV, 1.5·2^52);  n = s - 1.5·2^52       as in p1
    z  = fma(-n, L2H, x)                                exactly x - n·L2H, |z| ≤ 1.355·2^-10
    t  = 2^⌊n/256⌋·T[n mod 256]                         as in p1
    q  = fma(z, fma(z, C3, C2), 1)                      (e^z - 1)/z
    y  = fma(t, z·q, t)

`INV`, `L2H` and the table are `p1`'s, `C3` the binary64 value nearest to `1/6`. Without `L2L`, `z` is `x - n·L2H` exactly, within `259072·7·2^-66 ≈ 2^-45.3` of `x - n·log 2/256`. `C2` is the binary64 value nearest to `1/2 + b·h²/24`, `b = 0.828` (near `2(√2 - 1)`) and `h = 0.0013541` the bound on `|z|` ([`tools/synth_exp_p9.py`](../tools/synth_exp_p9.py)): it moves the `z⁴/24` that the cubic leaves out onto `z²`, and on `|z| ≤ h`, `|z⁴ - b·h²·z²| ≤ 0.172·h⁴` (`efP9_quart`), so the polynomial is within `2^-45.2` of `e^z - 1` instead of Taylor's `2^-42.7`. `p = z·q` is within `480·2^-53` of `e^zt - 1` (`efP9Q_round`), and `exp2_p1`'s last step, for that bound, gives under 482 ulp (`p9Fin`, `efP9Fast_spec`): `p9`. The random tests (4·10<sup>8</sup> inputs) find at most 427 ulp; with Taylor's `C2` it would be 1471 ulp (`p11`), and with `p1`'s two-step reduction 217 ulp (`p8`), for one more FMA on the critical path.

It uses FMA; without it, `mathri_exp_p9` runs the FMA-free `p1` ([Without FMA](#without-fma)).

## `p49` (Schraudolph's trick)

`mathri_exp_p49` is the binary64 form of the trick of [`mathri_exp2f_p20`](exp2f.md#p20-in-binary32-schraudolphs-trick) (`Mathri/Exp/F64/P49/Fn.lean`): where `|x| < 700` (NaN and infinities fail the test)

    s = x·A + 1.5·2^52            a product and a sum, no FMA; the word of s ends in k = round(A·x)
    y = ofBits((bits(s) << 36) + 0x3fef500000000000)       2^(k/2^16 - 11/256) in the linear interpolation

and the faithful `mathri_exp_p0` elsewhere. The word is within a factor `15/16 … 17/16` of `e^x` (the same chord argument as the binary32 `p20`, `Mathri.Exp2.e2sWord64_spec` in `Mathri/Exp2/F64/SchWord.lean`; `Mathri/Exp2/F64/SchRed.lean` reads `k` off `s`), so `y` is within 2<sup>49</sup> ulp with no axiom (the largest error found over the test inputs is 2<sup>47.5</sup> ulp). The FMA-free `p49NoFma` has the same fast path (it has no FMA) and the FMA-free `p0` as its slow path. Outside round-to-nearest the name runs the program of every mode of `mathri_exp_p1` (`Mathri.Exp.F64.AnyMode.Inst.p49`, `altModes64`), as `p1` does.

## Correct rounding

### The first stage

`mathri_exp_cr` with FMA has two stages. The first, on `2^-54 ≤ |x| < 637`, is a short kernel in plain binary64 with a rounding test; on the 0.8% of the inputs where the test fails, and outside that range, the program calls the second stage out of line: the whole program `mathri_exp_cr_dd` (a work version), described [below](#the-second-stage). The first stage ([`Mathri/Exp/F64/CR/QuickFn.lean`](../Mathri/Exp/F64/CR/QuickFn.lean), `Mathri.Exp.quickEFn`) is [`exp2`'s](exp2.md#the-first-stage), with the same table and test, on another reduction and polynomial:

    s = fma(x, INV, 1.5·2^52);  k = s - 1.5·2^52       k = round(512x/log 2)
    r = fma(-k, L2L, fma(-k, L2H, x))                  x - k·log 2/512, |r| ≤ 2^-10.52
    p = fma(r, fma(r, C4, C3), 1/2)
    q = fma(r², p, r + tr)                             (e^r - 1) + tr

`C3` is moved from `1/6` to absorb most of the missing `r⁵/120`. `t + t·q` is within `3.64·2^-63·t` of e<sup>x</sup> (`quickEQ_round`); the largest error found is `3.28·2^-63`. No axiom (`quickEFn_spec`). Timings on an x86 machine: [exp2.md](exp2.md#its-effect-on-x86).

### The second stage

`mathri_exp_cr_dd` runs the fast path of [Programs](#programs) with `exp2`'s Ziv test, and otherwise, and for every subnormal result, an accurate path: a straight-line integer program, `exp2`'s accurate path after a reduction of its own (`Mathri/Exp/F64/CR/AccRed.lean`, `LinRed.lean`):

    A  = m·2^(E-967)                                    the significand and exponent of |x|, A < 2^118
    P  = ⌊A·I/2^128⌋,  I = ⌊2^148/log 2⌋                 ≈ |x|/log 2·2^128, I from the 192-bit enclosure
    Y  = 2^139 + P  or  2^139 - 2 - P                   ≈ (x/log 2 + 2048)·2^128, from below

`Y` lies at most 2 units below `(x/log 2 + 2048)·2^128` (`ae64Red_spec`), and `exp2`'s accurate path was proved for any such `Y` (`a64AccY_spec`): it splits `Y` into `ie + i0/64 + u` and computes `2^(x/log 2)` from below, within about 2<sup>-124</sup> relatively, then rounds half up straight into the word of the result. The input sits 2<sup>-127</sup> at most below `x/log 2`, which moves `2^(x/log 2)` by less than 2<sup>-126</sup> relatively, inside the same budget. `ie` stays in range: the binary64 values above −1075·log 2 are at least 2<sup>-100</sup>·log 2 above it (`exp_lo_margin`).

It rests on `Mathri.TMD.exp_tmd` in [`Mathri/Exp/F64/CR/TMD.lean`](../Mathri/Exp/F64/CR/TMD.lean): no binary64 `x` in `(-1075·log 2, 1024·log 2)` with `|x| ≥ 2^-56` has `e^x` within 2<sup>-118</sup>·e<sup>x</sup> of a rounding boundary. CORE-MATH's hard cases of `exp` (`src/binary64/exp/exp.wc`) come no closer than 2<sup>-111.69</sup>·e<sup>x</sup>, and [`tools/tmd_exp.c`](../tools/tmd_exp.c) re-checks the list with MPFR, along with the inputs around the two crossings of tiny inputs with a midpoint and around both ends of the range.

## Interval version

`mathri_exp_in` (`Mathri/Exp/F64/IN/`, theorem `Mathri.Exp.F64.IN.Gen.certified`) returns an enclosure `[lo, hi]` of e<sup>x</sup> with no finite binary64 strictly inside (`ExpSpec64In`). With FMA and for `|x| < 700` it runs the kernel of `cr`'s first stage, `t + t·q` within 3.64·2<sup>-63</sup>·t of e<sup>x</sup>, and the neighbour test ([`Mathri/F64/Nbr.lean`](../Mathri/F64/Nbr.lean)):

    w  = 2^i·(1 - 5/512)                  2^i half a unit of t, from its exponent
    lo = t + fma(t, q, -w)
    hi = t + fma(t, q, w)

When `hi` is the next binary64 after `lo`, in the same binade, e<sup>x</sup> lies strictly between them, with no axiom (`Mathri.F64.nbr_tq`). For an `x` below 2<sup>-53</sup>, the ends are those next to 1, by the sign of `x`. When the test cannot tell (about 1% of the inputs) it calls the program below (`Mathri.Exp.F64.IN.Inst.full`), which alone rests on the axiom, one lane at a time; for the inputs out of range, that program's vector code.

The test runs on `t` scaled to `[1, 2)`, and the exponent is added to the words of the ends as an integer ([`Mathri/Exp2/F64/Scaled.lean`](../Mathri/Exp2/F64/Scaled.lean)). On `t` itself `t·q` and `w` were subnormal for the smallest results, and in a vector also in the lanes out of range, at a hundred cycles or more each on x86-64. For `t = 2^k` and `q < 0` the value lies in the binade below, and `w` is half its unit (`nbrHalfR` in [`Mathri/F64/Nbr.lean`](../Mathri/F64/Nbr.lean)).

The slow program runs the shell and the main path of `mathri_exp2_in` ([exp2.md](exp2.md#interval-version)) on `x/log 2`, around `cr`'s kernel and the accurate path above with the truncating output (`exp_accurate_in`), and a tiny path in front:

    x ≥ 0x1.62e42fefa39fp9      → [MAX, +∞]              the least binary64 above 1024·log 2
    x < -0x1.74385446d71c3p9    → [+0, 2^-1074]          the greatest binary64 up to 1074·log 2
    |x| < 2^-56                 → endsF(1, x)
    |x| < 2^-38                 → the tiny path
    otherwise                   → exp2_in's fast path from -1021·log 2 up, its accurate path else

The tiny path takes `c = RN(1 + x)` and the sign of `e^x - c` from a Taylor polynomial (`tinyF` in `Fn.lean`):

    c = 1 + x;  D = x - (c - 1)                          D = 1 + x - c, exact (Fast2Sum)
    p = |x|·|x|;  pl = fma(|x|, |x|, -p)                 pl = x² - p, exact
    m = x·(p·(C3 + x·C4))                                ≈ x³/6 + x⁴/24, within 2^-164
    e = (D + p·0.5) + (pl·0.5 + m)                       the sign of e^x - c

With `g = e^x - 1 - x - x²/2`, `e^x - c = (D + p/2) + pl/2 + g`. Either `-D` and `p/2` are within a factor of two and `D + p/2` is exact (Sterbenz), or `|D + p/2| ≥ p/4`, far above every rounding error; either way `e` has the sign of `e^x - c` once `|e^x - c| > 2^-161` (`TinyErr.lean`). `c` is a nearest binary64 to `1 + x`, within `x²` of `e^x`, and the binary64 numbers there are 2<sup>-54</sup> apart, so none lies between `c` and `e^x` (`gap_tiny`, `Tiny.lean`).

It rests on `Mathri.TMD.exp_in_tmd` in [`Mathri/Exp/F64/IN/TMD.lean`](../Mathri/Exp/F64/IN/TMD.lean), in two tiers: from `|x| ≥ 2^-38` up, no binary64 within 2<sup>-118</sup>·e<sup>x</sup> of e<sup>x</sup> (for the accurate path, which truncates); for `2^-53 ≤ |x| < 2^-38`, none within 2<sup>-160</sup>·e<sup>x</sup> (for the tiny path). Near `±2^-k`, e<sup>x</sup> comes much closer to the binary64 numbers around `1` than elsewhere. CORE-MATH's list holds the cases of every rounding mode down to 2<sup>-53</sup>; the closest are `-0x1.0000000002p-38` at 2<sup>-115.58</sup>·e<sup>x</sup> and `0x1.fffffffffffffp-53` at 2<sup>-157.58</sup>·e<sup>x</sup>, and `tools/tmd_exp.c in` re-checks the list along with the inputs around each `±2^k` for `-53 ≤ k ≤ -38`, the crossings of tiny inputs with `1 - 2^-53` and `1 + 2^-52`, and both ends of the range. Below 2<sup>-53</sup> no axiom is needed: e<sup>x</sup> lies between `1` and a neighbour of `1`, at least 2<sup>-114</sup> from both (`tiny_far`).

Without FMA, `mathri_exp_in` is this program alone, on the FMA-free kernel below, and Dekker's square for `pl` (`dkE`, `Mathri/F64/Dekker.lean`).

## Directed rounding modes

With FMA, `mathri_exp_p0`, `mathri_exp_p1` and `mathri_exp_p9` run, in round-down, round-up and round-toward-zero and on `|x| < 690` (read off the word), a program of their own in the caller's mode, with no change of mode (`Mathri.AltMode64`, `Mathri.Registry.altModes64`, `MATHRI_RM_ALT64`); every other input goes to the round-to-nearest program behind the mode switch. That program ([`Mathri/Exp/F64/AnyMode/`](../Mathri/Exp/F64/AnyMode/)) shares the 512-entry table and the last three operations of [`exp2`'s](exp2.md#directed-rounding-modes):

    s  = fma(x, INV, SH);  k = s - SH                  SH = 1.5·2^43: k = n/512, |x/log 2 - n/512| ≤ 1/511
    z  = fma(k, -L2L, fma(k, -L2H, x))                 L2H: log 2 to 34 bits
    t, tr                                              2^(n/512) ≈ t·(1 + tr), from the word of s
    q  = fma(z², fma(z², fma(z, C5, C4), fma(z, C3, C2)), z + tr)     Cᵢ ≈ 1/i!, degree 5
    y  = fma(t, q, t);  d = t - y;  e = fma(t, q, d);  result fma(2, e, y)

Without FMA, `s = x·INV + SH` and `z = (x + k·(-L2H)) + k·(-L2L)` (`k·L2H` is exact: `512k` has 19 bits), the polynomial in Estrin's form with products and sums. Every rounding is in the caller's mode: `|z| ≤ 1/736`, `z` within 2·2<sup>-60</sup> of `x - n·log 2/512`, `q` within 14·2<sup>-60</sup> of `e^z - 1 + tr`, and `V = t + t·q` within 53·2<sup>-60</sup> of `e^x` (`expTQ_spec`), which `Mathri.F64.fixR_faithful` turns into a faithful result (`expAny_spec`, `expnAny_spec`).

In round-down, round-up and round-toward-zero, `mathri_exp_cr` and its SPMD versions return the end of `mathri_exp_in` that the mode selects (`Mathri.Dir64.isRound`, entry `exp` of `Mathri.Registry.dirs64`); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h), and without FMA they take the FMA-free interval version, in the caller's mode. The round-to-nearest path is unchanged. The theorem covers every finite `x`: `mathri_exp_in` promises a strict enclosure (`ExpSpec64In`, `Mathri.F64.EnclX`): `[v, v]` exactly when v = e<sup>x</sup> is a binary64, which is at `x = ±0` (`[1, 1]`, from the shell's `endsF(1, ±0)`, `Mathri.F64.enclX_rn`), and a lower end `+0` where e<sup>x</sup> < 2<sup>-1074</sup> (`[+0, 2^-1074]` below `-1074·log 2`, `Mathri.Exp2.enclX_min`). Elsewhere e<sup>x</sup> is no binary64 (`Mathri.Exp.exp_strict`, [`Mathri/Exp/F64/IN/Strict.lean`](../Mathri/Exp/F64/IN/Strict.lean)): below 2<sup>-53</sup> in magnitude it lies strictly between `1` and a neighbour of `1` (`exp_tiny_ne`), up to `1024·log 2` the axiom `exp_in_tmd` keeps every binary64 away, and above it e<sup>x</sup> is beyond the largest finite value; and it is at least 2<sup>-1074</sup>, so neither end is a zero of the wrong sign (`Mathri.F64.enclX_of_ne`, [`Mathri/F64/EndsX.lean`](../Mathri/F64/EndsX.lean)).

With FMA, before that cold path, `mathri_exp_cr` runs a fast path of its own in the caller's mode, with no change of mode, on `|x|` from 2<sup>-54</sup> up to 708 (read off the word; `Mathri.AltDir64`, entry `expAltDir` of `Mathri.Registry.altDirs64`, `MATHRI_RM_ALTDIR64` in c/prelude.h). It is the round-to-nearest fast path ([`Mathri/Exp/F64/CR/Any…`](../Mathri/Exp/F64/CR/)) with every operation rounded in the caller's mode: the kernel gives `th + fl` within 27·th·2<sup>-66</sup> of e<sup>x</sup>·2<sup>-ie</sup> (`acKer_spec`: `exp_cr`'s reduction `z = x - k·log 2/4096` within 2<sup>-63</sup> in any mode, `acRed_spec`), and the Ziv test rounds both `th + (fl - e)` and `th + (fl + e)`, `e = th·2^-61`, in the mode. Rounding is monotone, so when the two agree they are e<sup>x</sup> rounded in the mode (`Mathri.Exp.acTest_spec`); otherwise the path returns NaN and the entry takes the cold path. The scaling by 2<sup>ie</sup> is on the word and exact, as the range keeps the result normal. On `[2^-54, 708)` the fast path raises no flag but inexact, so the flags are those of the cold path; below 2<sup>-54</sup> an intermediate could underflow, and the cold path takes those inputs. Theorem `Mathri.Exp.F64.CR.AnyInst.expAltDir` (field `anyMode`): NaN, or e<sup>x</sup> rounded in the mode, for every finite `x` below 708. The FMA-free build and the SPMD versions keep the cold path alone. It brings the scalar function in round-down, round-up and round-toward-zero from 171 / 172 cycles (latency / throughput, Apple M4, with FMA) to 54 / 13.3, against 57.5 / 12.6 in round-to-nearest in the same runs; `tools/check_c64.py` finds every result correctly rounded in each mode, hard cases and their neighbours included, and the flags unchanged.

Without FMA, outside round-to-nearest, everything runs in the caller's mode ([`Mathri/Exp/F64/AnyMode/NoFma/`](../Mathri/Exp/F64/AnyMode/NoFma/)). Every `pN` runs the program above on `|x| < 690` and the accurate path of `cr` next to the ends of the range, faithful with no axiom. `cr` first tries its rounding test on the FMA-free kernel of the mode, within 13·2<sup>-65</sup> of e<sup>x</sup>, on `|x| < 708`. `_in` has the two-ended test on that kernel below `|x| = 512`, the sign of a sum below 2<sup>-38</sup>, and the integer accurate path elsewhere, on `exp_in_tmd`.

`tools/check_c64.py` tests them in each mode against MPFR on random inputs and on CORE-MATH's hard cases with their neighbours (`tests/random_exp2_64.c`), the SPMD versions against the scalar function (`tests/rmode.c`), and the flags on sampled inputs.

On an AMD Ryzen 7 9700X (Zen 5, `-O2 -march=native`), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, the scalar throughput in ns, the minimum of two alternating runs (on a busy machine: cells vary by up to 30%): `mathri_exp_cr` 8.1 in RN, 32–38 in RD, RU, RZ; `mathri_exp_in` 9.9 in RN, 21–26 in the others. That is about the cost of `mathri_exp_in` in the same mode, which pays the mode switch, plus `cr`'s own program.

## Without FMA

Without FMA, `mathri_exp_cr` and `mathri_exp_in` too have a first stage in plain binary64 (`Mathri/Exp/F64/NoFma/QuickFn.lean`, `Mathri.Exp.quickENFn`; `CR.NoFma.cr`, `IN.NoFma.certified`): that of [cr](#the-first-stage) with products and sums. The rounding of `t·q` costs only about `2^-62·t`, as `|q| ≤ 2^-10`, so the rounding test (`quickEndN_spec`) and the neighbour test (`nbrN_spec`) work with slightly wider constants; both run on `t` scaled to `[1, 2)`, for `|x| < 700`. On the machine of [`p0`, `p1` and `p4`](#p0-p1-and-p4), `cr` goes from 20.46 / 8.77 to 16.66 / 5.65 (x8: 42.84 / 3.35 to 34.68 / 2.99) and `in` from 23.32 / 11.12 to 16.62 / 8.36 (x8: 51.17 / 4.11 to 41.60 / 3.63).

The rest of this section is the double-double program, now the slow path of `p0`, `cr` and `in`. It is that with FMA with three changes to the kernel (`efnKer64` in `Mathri/Exp/F64/NoFma/Kernel.lean`):

* The reduction splits `log 2/4096` as `L2H + L2L` with a 30-bit `L2H = N/2^42`, so `kd·L2H` is exact (`|k| < 2^23`) and `zh = x - kd·L2H` is exact as with FMA; `z = zh - RN(kd·L2L)` is within 2<sup>-67</sup> + 2<sup>-72</sup> of `x - k·log 2/4096` (`ef64n_z` in `Red.lean`). The kernel checks `L2H + L2L` against the enclosure of `log 2` (`Ef64nRedInst`).
* The table product is `exp2`'s without FMA ([exp2.md](exp2.md#without-fma)), within 2<sup>-70</sup>.
* `m = tz + RN(tz·q)` replaces `fma(tz, q, tz)`: `tz·q` is below 2<sup>-26</sup>, so its rounding adds under 2<sup>-79</sup> (`ef64nFl`).

`ef64Main_real` takes all three and still gives `44·2^-69`, so the proofs of `p0` and `cr`, which take any kernel that meets it (`efFG_spec`, `efCRFG_spec`), apply unchanged (`Mathri/Exp/F64/NoFma.lean`). The largest error measured for `p0` is 0.750 ulp, on subnormal results, as with FMA. They take 16.2 / 3.1 ns (`p0`) and 19.0 / 4.1 ns (`cr`), against 13.1 / 3.0 and 13.3 / 3.2 with FMA on the same machine.

`mathri_exp_p1` without FMA (`Mathri.Exp.F64.Inst.p1NoFma`, `Mathri/Exp/F64/P1/NoFma/`) keeps the table and coefficients of [`p1`](#p1), and replaces its FMAs (`Fn.lean`):

    s  = x·INV + 1.5·2^52;  n = s - 1.5·2^52          |x·256/log 2 - n| ≤ 1/2 + 2^-29
    zh = x - n·L2H                                    exact: L2H = N/2^38 has 30 bits, |n| < 2^18
    z  = zh - n·L2L                                   within 2^-63 + 2^-72 of x - n·log 2/256
    p  = z + z²·((C2 + z·C3) + z²·C4)                 exp2_p1's scheme without FMA, C1 = 1
    y  = t + t·p

`INV`, `L2H` and `L2L` come from [`tools/synth_exp.py`](../tools/synth_exp.py) and are checked against the enclosure of `log 2` (`Ef64P1nRedInst` in `Red.lean`). `x·INV` is rounded before the shift, so `n` may be one off the nearest integer, which widens `|z|` by 2<sup>-29</sup> relative and nothing else (`efP1_zt` takes any `n` within `1/2 + 2^-29`). The polynomial is within 2<sup>-60</sup> of its value at `z` (`Mathri.Exp2.nfEstrin_round`), and the error of `z` moves `e^z` by at most 2<sup>-60</sup> (`efP1_exp_near`): `p` is within `3·2^-56` of `e^zt - 1`, as with FMA, and the last step is `exp2_p1`'s without FMA ([exp2.md](exp2.md#without-fma)): 2 ulp (`efP1nFn_spec`). The random tests find at most 1.33 ulp, as with FMA.

On an AMD Zen 5 (as in [exp2.md](exp2.md#without-fma)), latency / throughput in ns:

| Function | without FMA | with FMA |
|---|---|---|
| `mathri_exp_p1` | 8.1 / 1.3 | 7.5 / 1.3 |
| `mathri_exp_p1_x8` | 14.9 / 0.63 | 14.0 / 0.63 |
| `mathri_exp_p0` | 15.4 / 5.1 | 13.3 / 6.1* |
| libm `exp` | 30.5 / 9.2 | |

An asterisk marks a cell whose two best runs differ by more than 15%. Before, `mathri_exp_p1` without FMA ran `p0` (14.8 / 5.2). Without FMA, `mathri_exp_p9` runs this `p1`: an FMA-free `p9` (the one-step reduction with `L2H` and `L2L`, the cubic without FMA) was 5–10% faster than the FMA-free `p1` in a C prototype on the same machine (8.3–9.2 against 8.4–10.0 ns latency, the same throughput), and `p1` is 8.2 / 1.4 here against 6.0 / 1.2 for `mathri_exp_p9` with FMA, and 14.7 / 0.69 against 14.1 / 0.60 for the `_x8` versions: too little for a second program.
