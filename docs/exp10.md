# `mathri_exp10_*`: binary64 base-10 exponential

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `__exp10` | [-π/2, π/2] | 64.3 / 18.1 | 64.3 / 18.1 | 64.3 / 18.2 | 64.4 / 18.2 |
| | All (log-uniform) | 47.5 / 23.0 | 47.6 / 23.0 | 47.7 / 22.9 | 47.5 / 23.0 |
| glibc `exp10` | [-π/2, π/2] | 36.1 / 5.3 | 36.1 / 5.3 | 36.1 / 5.3 | 36.1 / 5.3 |
| | All (log-uniform) | 30.9 / 26.0 | 30.9 / 25.9 | 30.9 / 25.9 | 30.8 / 26.0 |
| musl `exp10` | [-π/2, π/2] | 56.7 / 20.0 | 56.2 / 20.0 | 56.7 / 20.1 | 56.8 / 20.3 |
| | All (log-uniform) | 41.3 / 32.0 | 41.4 / 31.8 | 41.5 / 32.0 | 41.3 / 31.9 |
| LLVM-libc `exp10` | [-π/2, π/2] | 56.5 / 12.3 | 56.5 / 12.3 | 56.5 / 12.3 | 56.6 / 12.3 |
| | All (log-uniform) | 36.0 / 31.6 | 31.6 / 27.7 | 32.4 / 28.2 | 31.9 / 28.0 |
| CORE-MATH `exp10` | [-π/2, π/2] | 53.8 / 12.2 | 53.8 / 12.2 | 54.0 / 12.2 | 53.9 / 12.2 |
| | All (log-uniform) | 28.3 / 23.7 | 28.3 / 23.4 | 28.3 / 23.3 | 28.4 / 23.4 |
| Cephes `exp10` | [-π/2, π/2] | 113 / 45.7 | 113 / 46.5 | 113 / 46.6 | 114 / 44.9 |
| | All (log-uniform) | 64.9 / 32.8 | 65.7 / 34.1 | 65.7 / 34.1 | 65.0 / 33.0 |
| Metallic `exp10` | [-π/2, π/2] | 59.4 / 12.3 | 59.3 / 12.3 | 59.3 / 12.3 | 59.3 / 12.3 |
| | All (log-uniform) | 50.1 / 21.6 | 83.7 / 45.0 | 89.3 / 45.9 | 95.8 / 64.4 |
| pxfm `f_exp10` | [-π/2, π/2] | 45.8 / 9.1 | 45.7 / 9.1 | 45.7 / 9.1 | 45.7 / 9.1 |
| | All (log-uniform) | 33.9 / 24.9 | 33.8 / 24.9 | 33.9 / 24.8 | 33.9 / 24.8 |
| `mathri_exp10_cr` | [-π/2, π/2] | 32.0 / 8.7<br>(63.2 / 9.9) | 51.5 / 10.7<br>(84.7 / 16.0) | 51.5 / 10.7<br>(84.7 / 16.1) | 51.5 / 10.7<br>(84.7 / 16.0) |
| | All (log-uniform) | 24.7 / 9.0<br>(27.5 / 8.7) | 146 / 147<br>(35.8 / 25.9) | 146 / 145<br>(35.8 / 26.0) | 147 / 147<br>(35.6 / 26.1) |
| `mathri_exp10_cr_x2` | [-π/2, π/2] | 42.4 / 7.2<br>(49.9 / 9.1) | 61.3 / 9.6<br>(81.9 / 14.1) | 61.4 / 9.6<br>(82.0 / 14.1) | 61.5 / 9.6<br>(82.0 / 14.1) |
| | All (log-uniform) | 23.2 / 6.0<br>(25.5 / 6.1) | 199 / 98.2<br>(75.0 / 22.8) | 200 / 96.9<br>(75.0 / 22.8) | 200 / 97.8<br>(75.0 / 22.9) |
| `mathri_exp10_cr_x4` | [-π/2, π/2] | 67.4 / 7.8<br>(79.7 / 9.9) | 97.4 / 10.9<br>(118 / 14.9) | 97.4 / 10.9<br>(118 / 14.8) | 97.3 / 10.9<br>(118 / 14.9) |
| | All (log-uniform) | 51.9 / 6.0<br>(55.2 / 6.2) | 287 / 67.9<br>(113 / 19.7) | 298 / 70.1<br>(113 / 19.7) | 300 / 68.3<br>(113 / 19.6) |
| `mathri_exp10_cr_x8` | [-π/2, π/2] | 79.6 / 7.3<br>(97.3 / 9.3) | 110 / 9.5<br>(139 / 12.8) | 110 / 9.5<br>(139 / 12.8) | 110 / 9.5<br>(139 / 12.8) |
| | All (log-uniform) | 72.9 / 6.6<br>(79.7 / 6.8) | 341 / 40.7<br>(148 / 15.6) | 342 / 40.8<br>(148 / 15.6) | 348 / 41.2<br>(148 / 15.6) |
| `mathri_exp10_p0` | [-π/2, π/2] | 32.9 / 5.0<br>(40.8 / 5.5) | 39.5 / 6.0<br>(49.5 / 7.0) | 39.4 / 6.0<br>(49.2 / 7.0) | 39.5 / 6.0<br>(49.2 / 7.0) |
| | All (log-uniform) | 25.4 / 6.4<br>(27.0 / 6.4) | 85.1 / 72.1<br>(45.3 / 25.4) | 84.9 / 72.1<br>(45.1 / 25.5) | 85.0 / 72.2<br>(45.2 / 25.6) |
| `mathri_exp10_p0_x2` | [-π/2, π/2] | 42.9 / 3.9<br>(43.3 / 4.8) | 50.0 / 5.0<br>(52.7 / 6.1) | 50.0 / 5.0<br>(52.6 / 6.1) | 50.0 / 5.0<br>(52.5 / 6.0) |
| | All (log-uniform) | 22.9 / 5.5<br>(25.0 / 5.7) | 136 / 62.5<br>(61.8 / 14.9) | 137 / 62.4<br>(61.9 / 14.8) | 137 / 62.4<br>(61.9 / 14.8) |
| `mathri_exp10_p0_x4` | [-π/2, π/2] | 65.2 / 4.7<br>(67.7 / 5.4) | 79.2 / 5.9<br>(93.4 / 7.5) | 79.1 / 5.8<br>(93.4 / 7.5) | 79.2 / 5.9<br>(93.4 / 7.5) |
| | All (log-uniform) | 52.1 / 5.4<br>(49.2 / 5.5) | 222 / 49.0<br>(106 / 11.7) | 221 / 48.6<br>(106 / 11.7) | 221 / 49.0<br>(106 / 11.8) |
| `mathri_exp10_p0_x8` | [-π/2, π/2] | 69.0 / 4.5<br>(78.4 / 5.1) | 83.7 / 5.5<br>(105 / 7.0) | 83.4 / 5.5<br>(105 / 7.0) | 83.6 / 5.5<br>(105 / 7.0) |
| | All (log-uniform) | 82.2 / 6.9<br>(78.9 / 6.9) | 271 / 31.2<br>(126 / 10.2) | 271 / 31.2<br>(126 / 10.2) | 271 / 31.0<br>(126 / 10.3) |
| `mathri_exp10_p1` | [-π/2, π/2] | 28.9 / 5.0<br>(39.3 / 5.2) | 39.4 / 7.0<br>(49.1 / 8.0) | 39.4 / 7.0<br>(49.2 / 8.0) | 39.4 / 7.0<br>(49.3 / 8.0) |
| | All (log-uniform) | 25.2 / 6.4<br>(26.9 / 6.4) | 85.9 / 73.5<br>(45.1 / 25.1) | 85.7 / 73.3<br>(44.9 / 25.1) | 85.7 / 73.2<br>(45.1 / 25.1) |
| `mathri_exp10_p1_x2` | [-π/2, π/2] | 32.8 / 3.3<br>(40.5 / 4.2) | 50.0 / 5.0<br>(52.9 / 6.1) | 50.0 / 5.0<br>(52.6 / 6.1) | 50.0 / 5.0<br>(53.0 / 6.0) |
| | All (log-uniform) | 22.2 / 5.3<br>(24.4 / 5.5) | 135 / 61.6<br>(61.7 / 14.8) | 136 / 61.5<br>(61.7 / 14.9) | 136 / 61.8<br>(61.8 / 14.9) |
| `mathri_exp10_p1_x4` | [-π/2, π/2] | 53.7 / 4.1<br>(63.3 / 4.7) | 79.3 / 5.9<br>(93.1 / 7.5) | 79.3 / 5.9<br>(93.1 / 7.5) | 79.2 / 5.9<br>(93.2 / 7.5) |
| | All (log-uniform) | 50.4 / 5.2<br>(47.0 / 5.3) | 219 / 48.5<br>(106 / 11.7) | 216 / 48.1<br>(106 / 11.7) | 219 / 48.4<br>(106 / 11.8) |
| `mathri_exp10_p1_x8` | [-π/2, π/2] | 55.4 / 3.9<br>(73.6 / 4.3) | 83.3 / 5.4<br>(104 / 7.0) | 83.4 / 5.4<br>(104 / 7.0) | 83.4 / 5.4<br>(104 / 7.0) |
| | All (log-uniform) | 74.2 / 6.4<br>(74.8 / 6.2) | 269 / 30.8<br>(126 / 10.3) | 265 / 30.5<br>(126 / 10.4) | 267 / 30.9<br>(126 / 10.3) |
| `mathri_exp10_p4` | [-π/2, π/2] | 29.1 / 5.0<br>(36.8 / 5.0) | 39.4 / 7.0<br>(49.4 / 7.5) | 39.5 / 7.0<br>(49.2 / 7.5) | 39.4 / 7.0<br>(49.1 / 7.5) |
| | All (log-uniform) | 25.1 / 6.4<br>(26.7 / 6.3) | 85.0 / 72.5<br>(45.4 / 25.0) | 84.9 / 72.4<br>(45.2 / 25.0) | 85.2 / 72.3<br>(45.4 / 24.9) |
| `mathri_exp10_p4_x2` | [-π/2, π/2] | 32.9 / 3.2<br>(37.3 / 3.8) | 50.0 / 5.0<br>(52.7 / 6.1) | 50.0 / 5.0<br>(52.2 / 6.0) | 50.0 / 5.0<br>(52.8 / 6.0) |
| | All (log-uniform) | 22.0 / 5.3<br>(24.1 / 5.5) | 136 / 61.5<br>(61.8 / 14.8) | 135 / 61.9<br>(61.7 / 14.8) | 135 / 61.6<br>(61.9 / 14.9) |
| `mathri_exp10_p4_x4` | [-π/2, π/2] | 53.7 / 4.0<br>(60.3 / 4.4) | 78.9 / 5.9<br>(93.3 / 7.5) | 78.9 / 5.9<br>(93.1 / 7.5) | 79.1 / 5.9<br>(93.3 / 7.5) |
| | All (log-uniform) | 51.1 / 5.2<br>(53.4 / 5.3) | 220 / 48.7<br>(106 / 11.7) | 217 / 48.4<br>(106 / 11.7) | 219 / 48.5<br>(106 / 11.8) |
| `mathri_exp10_p4_x8` | [-π/2, π/2] | 55.0 / 3.8<br>(70.3 / 4.3) | 83.4 / 5.4<br>(107 / 7.2) | 83.5 / 5.4<br>(107 / 7.2) | 83.3 / 5.4<br>(107 / 7.2) |
| | All (log-uniform) | 73.9 / 6.4<br>(75.5 / 6.3) | 267 / 30.6<br>(127 / 10.4) | 264 / 30.4<br>(127 / 10.4) | 266 / 30.5<br>(127 / 10.4) |
| `mathri_exp10_p30_x2` | [-π/2, π/2] | 27.2 / 2.6<br>(36.6 / 3.3) | 50.0 / 5.0<br>(52.7 / 6.1) | 50.0 / 5.0<br>(52.6 / 6.1) | 50.0 / 5.0<br>(52.7 / 6.1) |
| | All (log-uniform) | 22.2 / 5.2<br>(24.4 / 5.5) | 135 / 61.9<br>(61.8 / 15.0) | 135 / 62.1<br>(61.9 / 14.9) | 135 / 61.7<br>(62.0 / 14.9) |
| `mathri_exp10_p30_x4` | [-π/2, π/2] | 50.0 / 3.8<br>(61.0 / 4.2) | 79.1 / 5.9<br>(93.4 / 7.5) | 79.1 / 5.9<br>(93.4 / 7.5) | 79.2 / 5.9<br>(93.4 / 7.5) |
| | All (log-uniform) | 49.4 / 5.1<br>(52.8 / 5.2) | 219 / 48.6<br>(106 / 11.7) | 216 / 48.2<br>(106 / 11.7) | 219 / 48.6<br>(106 / 11.8) |
| `mathri_exp10_p30_x8` | [-π/2, π/2] | 51.9 / 3.8<br>(69.8 / 4.4) | 83.8 / 5.5<br>(112 / 7.5) | 83.8 / 5.5<br>(112 / 7.5) | 83.8 / 5.5<br>(112 / 7.6) |
| | All (log-uniform) | 67.8 / 6.3<br>(82.5 / 6.7) | 272 / 31.5<br>(133 / 10.7) | 269 / 30.7<br>(133 / 10.7) | 272 / 31.5<br>(133 / 10.8) |
| `mathri_exp10_p49` | [-π/2, π/2] | 22.5 / 4.0<br>(22.6 / 4.0) | 39.4 / 7.0<br>(49.5 / 7.5) | 39.4 / 7.0<br>(49.7 / 7.5) | 39.4 / 7.0<br>(49.2 / 7.5) |
| | All (log-uniform) | 24.9 / 6.3<br>(26.1 / 6.3) | 85.0 / 72.1<br>(45.2 / 24.9) | 84.9 / 72.1<br>(45.3 / 24.8) | 84.9 / 72.4<br>(45.4 / 24.9) |
| `mathri_exp10_p49_x2` | [-π/2, π/2] | 14.7 / 2.5<br>(14.7 / 2.5) | 50.0 / 5.0<br>(52.5 / 6.0) | 50.0 / 5.0<br>(52.5 / 6.0) | 50.0 / 5.0<br>(52.5 / 6.1) |
| | All (log-uniform) | 18.5 / 4.1<br>(20.2 / 4.2) | 134 / 60.9<br>(61.6 / 14.8) | 134 / 60.8<br>(61.7 / 14.7) | 134 / 60.9<br>(61.9 / 14.8) |
| `mathri_exp10_p49_x4` | [-π/2, π/2] | 37.0 / 3.7<br>(28.8 / 3.7) | 79.2 / 5.9<br>(93.4 / 7.5) | 79.0 / 5.9<br>(93.4 / 7.5) | 79.1 / 5.9<br>(93.4 / 7.5) |
| | All (log-uniform) | 40.7 / 3.9<br>(40.2 / 4.0) | 212 / 47.2<br>(106 / 11.8) | 210 / 46.4<br>(106 / 11.7) | 212 / 47.1<br>(106 / 11.8) |
| `mathri_exp10_p49_x8` | [-π/2, π/2] | 52.2 / 2.9<br>(39.1 / 3.0) | 100 / 6.1<br>(105 / 7.5) | 100 / 6.0<br>(105 / 7.5) | 100 / 6.1<br>(105 / 7.5) |
| | All (log-uniform) | 69.7 / 5.9<br>(67.9 / 5.5) | 267 / 29.9<br>(129 / 10.7) | 264 / 29.6<br>(129 / 10.6) | 268 / 29.9<br>(129 / 10.6) |
| `mathri_exp10_in` | [-π/2, π/2] | 48.7 / 10.0<br>(57.5 / 11.4) | 133 / 130<br>(83.4 / 17.6) | 131 / 130<br>(83.4 / 17.6) | 133 / 130<br>(83.5 / 17.7) |
| | All (log-uniform) | 30.9 / 19.3<br>(29.1 / 19.5) | 115 / 116<br>(28.6 / 21.3) | 116 / 116<br>(28.6 / 21.4) | 116 / 116<br>(28.7 / 21.5) |
| `mathri_exp10_in_x2` | [-π/2, π/2] | 57.4 / 10.1<br>(55.7 / 11.1) | 156 / 78.8<br>(88.4 / 15.6) | 156 / 78.8<br>(88.4 / 15.6) | 156 / 78.7<br>(88.5 / 15.6) |
| | All (log-uniform) | 47.3 / 16.9<br>(47.5 / 16.8) | 133 / 68.4<br>(59.1 / 23.0) | 133 / 68.3<br>(57.6 / 23.1) | 133 / 68.2<br>(57.7 / 23.1) |
| `mathri_exp10_in_x4` | [-π/2, π/2] | 85.0 / 10.6<br>(86.3 / 11.7) | 181 / 44.8<br>(124 / 16.6) | 181 / 44.8<br>(124 / 16.6) | 181 / 44.8<br>(124 / 16.6) |
| | All (log-uniform) | 81.1 / 11.7<br>(74.7 / 11.1) | 170 / 41.8<br>(128 / 26.6) | 171 / 41.5<br>(128 / 27.0) | 170 / 41.5<br>(128 / 27.0) |
| `mathri_exp10_in_x8` | [-π/2, π/2] | 107 / 10.2<br>(114 / 11.3) | 221 / 27.1<br>(154 / 15.0) | 221 / 27.1<br>(154 / 15.0) | 221 / 27.2<br>(154 / 15.0) |
| | All (log-uniform) | 117 / 12.2<br>(117 / 12.5) | 221 / 26.7<br>(250 / 30.8) | 215 / 26.4<br>(251 / 30.8) | 221 / 26.8<br>(250 / 30.7) |

## Programs

The inputs outside the fast path whose result is trivial, tiny and huge `x`, take a [second fast path](optimizing.md#inputs-of-every-magnitude) with no unpredictable branch, in front of the slow one (`Mathri/Exp10/F64/Quick.lean`, `QuickInst.lean`).

Both functions evaluate `10^x` as `2^(x·log2 10)` on one fast path (`Mathri/Exp10/F64/Fn.lean`), the binary64 `exp`'s ([exp.md](exp.md#programs)) with the constants of base 10. The kernel reduces `x` by multiples of `log10 2/4096` (Cody–Waite), then runs the binary64 `exp2`'s table product and the rest of its main path ([exp2.md](exp2.md)) on `x·log2 10`:

    s  = x·INV + 1.5·2^52;  k = s - 1.5·2^52           k = round(4096·x·log2 10), INV ≈ 4096·log2 10
    zh = fma(-k, L2H, x)                               exact
    z  = fma(-k, L2L, zh)                              z ≈ x - k·log10 2/4096, |z| ≤ 3.68·10^-5
    th + tl ≈ T0[i0]·T1[i1]                            exp2's tables, k = 4096·ie + 64·i0 + i1
    p  = C1 + z·(C2 + z·(C3 + z·C4))                   (10^z - 1)/z, Ci ≈ log^i 10/i!
    fl = fma(th·z, p, tl),  y = th + fl                ≈ 10^z·2^(i0/64 + i1/4096) = 2^(x·log2 10 - ie)

As in `exp`, `zh` is exact: `L2H` is a multiple of 2<sup>-66</sup>, and `x` one of 2<sup>-67</sup> unless `k = 0` (`e10_zh_grid`). Unlike `exp`'s, the polynomial has no exact leading coefficient, so `z·C1` is one more rounding inside `p`; the bound on `|z|` is 2.3 times smaller in `x` but the same in `z·log 10`. `INV`, `L2H`, `L2L` and the coefficients `C1 … C4` (the binary64 values nearest to `log^i 10/i!`) come from [`tools/synth_exp10.py`](../tools/synth_exp10.py), and the kernel checks them against both ends of the 128-bit enclosures of log 10 (`Mathri.Exp10.ln10_mem`, `3·log 2 + log(5/4)` from FloatLib's series) and log 2 (`E10Inst64` in `Mathri/Exp10/F64/Kernel.lean`). `th + fl` is within 44·2<sup>-69</sup> of 2<sup>x·log2 10 - ie</sup>, relatively (`e10Ker64_spec`, the error in `e10Main_real`, `Mathri/Exp10/F64/Err.lean`): the bound of `exp2`'s kernels, so the main paths of `exp2` apply unchanged.

The ends of the range are irrational, and the program tests `x` against the binary64 values around them: `x ≥ 0x1.34413509f79ffp8` (the least binary64 above 1024·log10 2) and `+∞` give `+∞`; `x ≤ -0x1.439b746e36b53p8` (the greatest binary64 at or below −1075·log10 2) and `-∞` give `+0`; `|x| < 2^-56` gives `1`; NaN gives NaN. The results below 2<sup>-1022</sup> (`x < -0x1.33a7146f72a42p8`, about −1022·log10 2) are rounded once onto the subnormal grid, as in `exp2`.

So `mathri_exp10_p0` is faithful with no axiom (theorem `Mathri.Exp10.F64.P0.Gen.certified`). Its error, measured on CORE-MATH's hard cases and 10<sup>8</sup> random inputs, is at most 1.0000 ulp, on subnormal results. Both functions need an FMA; see [Without FMA](#without-fma).

## `p0`, `p1` and `p4`

They are those of `exp` ([exp.md](exp.md#p0-p1-and-p4)) with the constants of base 10, on `|x| < 304` (certified in `Mathri/Exp10/F64/PnInst.lean`), and the faithful program of [Programs](#programs), in place, elsewhere. The first coefficient is `C1 = log 10`, so the low part of the reduction enters the linear term multiplied by it, `l = fma(z, C1, fma(-k, L', tr))` with `L' = C1·LG2L`. Without FMA `p0` and `p4` are the same programs with products and sums; `p1` stays [the one on 256 entries](#p1). None needs an axiom. The [timings](#timings) above are older than they are. On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 25 runs, before and after:

| | x1 | x2 | x4 | x8 |
|---|---|---|---|---|
| `exp10_p0`, before | 18.18 / 5.79 | 19.75 / 4.27 | 26.36 / 3.38 | 38.47 / 2.48 |
| `exp10_p0`, now | 12.43 / 4.00 | 15.82 / 2.44 | 20.86 / 1.98 | 25.93 / 1.63 |
| `exp10_p1`, before | 14.84 / 4.00 | 14.65 / 2.43 | 17.57 / 1.65 | 22.25 / 1.18 |
| `exp10_p1`, now | 11.56 / 4.02 | 12.93 / 2.28 | 14.77 / 1.71 | 22.34 / 1.27 |
| `exp10_p4` | 11.06 / 4.02 | 12.20 / 2.28 | 15.50 / 1.60 | 22.13 / 1.25 |
| `exp10_p0` without FMA, before | 17.00 / 6.00 | 18.76 / 4.24 | 22.87 / 2.71 | 35.11 / 2.21 |
| `exp10_p0` without FMA, now | 13.08 / 3.57 | 13.48 / 2.27 | 14.82 / 1.74 | 21.97 / 1.49 |
| `exp10_p4` without FMA | 11.09 / 3.14 | 11.12 / 1.80 | 12.06 / 1.32 | 16.06 / 0.97 |

## `p30`

The SPMD versions of `mathri_exp10_p30` … `_p48` run the table-free program of `exp` ([exp.md](exp.md#p30)) with the constants of base 10, on `|x| < 304` (`Mathri/Exp10/F64/P30/Gen.lean`), and scalar code [`p4`](#p0-p1-and-p4).

## `p1`

With FMA this program is replaced by the one [above](#p0-p1-and-p4) and serves no name; its FMA-free variant is the public `p1` there.

`mathri_exp10_p1` is `mathri_exp_p1` ([exp.md](exp.md)) with the constants of base 10 (`Mathri/Exp10/F64/P1/`), and `mathri_exp10_p0` where `|x| ≥ 304` (read off the word, which also excludes NaN and ±∞):

    s  = fma(x, INV, 1.5·2^52);  n = s - 1.5·2^52      n = round(256·x·log2 10)
    zh = fma(-n, L2H, x)                               exact: L2H a multiple of 2^-62
    z  = fma(-n, L2L, zh)                              z ≈ x - n·log10 2/256, |z| ≤ 5.88·10^-4
    t  = 2^k·T[j]                                      exp2_p1's table, n = 256·k + j
    q  = fma(z, fma(z, fma(z, C4, C3), C2), C1)        ≈ (10^z - 1)/z, Cᵢ those of p0
    y  = fma(t, z·q, t)

One table of 256 entries in place of `p0`'s two, and no double-word tail. `z` is within 2<sup>-64</sup> + 2<sup>-97</sup> of `zt = x - n·log10 2/256` (`e10P1_red`), `z·q` within 3·2<sup>-56</sup> of 10<sup>zt</sup> - 1 (`e10P1Fast_spec`: 2<sup>-60</sup> for the roundings, 45·2<sup>-60</sup> for the polynomial, 2<sup>-60</sup> for `z - zt`), and `exp2_p1`'s last step (`Mathri.Exp2.p1Fin`) gives 2 ulp: theorem `Mathri.Exp10.F64.P1.Gen.certified`, with no axiom. The test finds at most 1.32 ulp (on 2.2·10<sup>7</sup> inputs: random words, the range, the thresholds).

Without FMA (`Mathri/Exp10/F64/P1/NoFma/`, theorem `Mathri.Exp10.F64.P1.NoFma.certified`), the reduction splits `log10 2/256` with a 33-bit `L2H = N/2^42`, so `n·L2H` and `x - n·L2H` are exact, and `z = (x - n·L2H) - RN(n·L2L)` is within 2<sup>-64</sup> + 2<sup>-72</sup> of `zt` (`e10P1n_red`); the polynomial is Estrin's scheme without FMA, `p = z·C1 + z²·((C2 + z·C3) + z²·C4)` (`e10nEstrin_round`, within 2<sup>-60</sup>), and the last step `y = t + t·p` (`Mathri.Exp2.p1nFin`): 2 ulp again, 1.32 ulp measured.

Outside round-to-nearest both run, on `|x| < 300`, `p0`'s program of every mode ([Directed rounding modes](#directed-rounding-modes); `Mathri.Exp10.F64.AnyMode.Inst.p1`, `.p1NoFma` in `Mathri.Registry.altModes64` and `altModes64NoFma`). A degree-3 program in the manner of `mathri_exp_p9` (one reduction term) would be about 12% faster in latency and no faster in throughput; it was not added. A degree-2 program was no faster still.

## `p49` (Schraudolph's trick)

`mathri_exp10_p49` is the binary64 form of the trick of [`mathri_exp2f_p20`](exp2f.md#p20-in-binary32-schraudolphs-trick) (`Mathri/Exp10/F64/P49/Fn.lean`): where `|x| < 304` (NaN and infinities fail the test)

    s = x·A + 1.5·2^52            a product and a sum, no FMA; the word of s ends in k = round(A·x)
    y = ofBits((bits(s) << 36) + 0x3fef500000000000)       2^(k/2^16 - 11/256) in the linear interpolation

and the faithful `mathri_exp10_p0` elsewhere. The word is within a factor `15/16 … 17/16` of `10^x` (the same chord argument as the binary32 `p20`, `Mathri.Exp2.e2sWord64_spec` in `Mathri/Exp2/F64/SchWord.lean`; `Mathri/Exp2/F64/SchRed.lean` reads `k` off `s`), so `y` is within 2<sup>49</sup> ulp with no axiom (the largest error found over the test inputs is 2<sup>47.5</sup> ulp). The FMA-free `p49NoFma` has the same fast path (it has no FMA) and the FMA-free `p0` as its slow path. Outside round-to-nearest the name runs the program of every mode of `mathri_exp10_p1` (`Mathri.Exp10.F64.AnyMode.Inst.p49`, `altModes64`), as `p1` does.

## Correct rounding

### The first stage

`mathri_exp10_cr` with FMA has two stages. The first, on `2^-54 ≤ |x| < 276`, is a short kernel in plain binary64 with a rounding test; on the 1% of the inputs where the test fails, and outside that range, the program calls the second stage out of line: the whole program `mathri_exp10_cr_dd` (a work version), described [below](#the-second-stage). The first stage ([`Mathri/Exp10/F64/CR/QuickFn.lean`](../Mathri/Exp10/F64/CR/QuickFn.lean), `Mathri.Exp10.quick10Fn`) is [`exp2`'s](exp2.md#the-first-stage), with the same table, on [`exp`'s reduction](exp.md#the-first-stage) with the constants of base 10 (`x - k·log10 2/512`):

    q = fma(r, fma(r², fma(r, D4, D3), fma(r, D2, D1)), tr)    (10^r - 1) + tr

The coefficients are above 2, so their roundings cost more: `t + t·q` is within `5.02·2^-63·t` of 10<sup>x</sup> (`quick10Q_round`; the largest error found is `3.81·2^-63`), and the test multiplies `d` by `1 + 21/2048`. The exact powers `10^n` pass it. No axiom (`quick10Fn_spec`). Timings on an x86 machine: [exp2.md](exp2.md#its-effect-on-x86).

### The second stage

`mathri_exp10_cr_dd` runs the fast path of [Programs](#programs) with `exp2`'s Ziv test, and otherwise, and for every subnormal result, an accurate path: `exp2`'s straight-line integer program after the binary64 `exp`'s reduction with the constant of base 10 (`Mathri/Exp10/F64/CR/`):

    A  = m·2^(E-967)                                    the significand and exponent of |x|, A < 2^117
    P  = ⌊A·I/2^128⌋,  I = ⌊2^148·log2 10⌋              ≈ |x·log2 10|·2^128
    Y  = 2^139 + P  or  2^139 - 2 - P                   ≈ (x·log2 10 + 2048)·2^128, from below

The program is `exp`'s `gRedEY` itself; only `I` changes. It has 150 bits where `exp`'s has 149, but `|x| < 2^9` keeps `A` below 2<sup>117</sup>, so `P` stays below `7·2^136` and `Y` below 2<sup>140</sup> (`gRedE10Y_spec`). `I` is checked against 256-bit enclosures of log 10 and log 2 (`AE10Inst`, `ln10_mem256`). `Y` lies at most 2 units below `(x·log2 10 + 2048)·2^128` (`ae10Red_spec`), which `exp2`'s accurate path allows (`a64AccY_spec`); `ie` stays in range, since the binary64 values with `x·log2 10 > -1075` are at least 2<sup>-45</sup> above it (`e10_lo_margin`).

It rests on `Mathri.TMD.exp10_tmd` in [`Mathri/Exp10/F64/CR/TMD.lean`](../Mathri/Exp10/F64/CR/TMD.lean): no binary64 `x` with `-1075 < x·log2 10 < 1024`, `|x| ≥ 2^-56` and `x ≠ 23` has `10^x` within 2<sup>-118</sup>·10<sup>x</sup> of a rounding boundary of round-to-nearest. The exact cases `10^n`, `1 ≤ n ≤ 22`, are binary64 numbers, half an ulp from the boundaries. `10^23` is a boundary itself: `5^23` has 54 bits, so `10^23` is the midpoint of two binary64 numbers. The axiom leaves `23` out, and the accurate path tests for it and returns `RN(10^11·10^12)`, the product of two binary64 numbers, which rounds the tie to even (`accE10` in `LinAcc.lean`). The test is on the accurate path only; the fast path is right wherever its rounding test passes. CORE-MATH's hard cases of `exp10` (`src/binary64/exp10/exp10.wc`, from Lefèvre's searches and BaCSeL's over every binade of the result) come no closer than 2<sup>-113.57</sup>·10<sup>x</sup> (`0x1.a83b1cf77989p-26`), and [`tools/tmd_exp10.c`](../tools/tmd_exp10.c) re-checks the list with MPFR, along with the inputs around the two crossings of tiny inputs with a midpoint and around both ends of the range.

`Mathri.Exp10.F64.CR.Gen.cr` proves it correctly rounded in round-to-nearest; `#print axioms` gives Lean's three and `Mathri.TMD.exp10_tmd`. At the integers `1 … 22` the result is exact but the fast path raises inexact.

## Interval version

With FMA and for `|x| < 304`, `mathri_exp10_in` runs the kernel of [`cr`'s first stage](#the-first-stage) and the neighbour test, as `mathri_exp_in` does ([exp.md](exp.md#interval-version); `Mathri/Exp10/F64/IN/Quick.lean`), and without FMA the same on the FMA-free first stage (`IN.NoFma.certified`). Below 1.734375·2<sup>-55</sup> the ends are those next to 1. Where the test cannot tell it calls the interval version of the program with an accurate path, one lane at a time, under the same axiom as before, and out of range that program's vector code.

## Directed rounding modes

With FMA, `mathri_exp10_p0` runs, in round-down, round-up and round-toward-zero and on `|x| < 300` (read off the word), a program of its own in the caller's mode, with no change of mode (`Mathri.AltMode64`, `Mathri.Registry.altModes64`, `MATHRI_RM_ALT64`); every other input goes to the round-to-nearest program behind the mode switch. That program ([`Mathri/Exp10/F64/AnyMode/`](../Mathri/Exp10/F64/AnyMode/)) is [`exp`'s](exp.md#directed-rounding-modes) with `log10 2` for `log 2`:

    s  = fma(x, LG, SH);  k = s - SH                   LG ≈ log2 10: k = n/512, |x/log10 2 - n/512| ≤ 1/511
    z  = fma(k, -L10L, fma(k, -L10H, x))               L10H: log10 2 to 32 bits
    t, tr                                              2^(n/512) ≈ t·(1 + tr), from the word of s
    q  = fma(z², fma(z², fma(z, C5, C4), fma(z, C3, C2)), fma(z, C1, tr))     Cᵢ ≈ (log 10)^i/i!
    y  = fma(t, q, t);  d = t - y;  e = fma(t, q, d);  result fma(2, e, y)

Without FMA, as `exp`'s. `|z| ≤ 1/1698`, `z` within 2<sup>-60</sup> of `x - n·log10 2/512`, `q` within 3·2<sup>-60</sup> of `10^z - 1 + tr`, and `V = t + t·q` within 53·2<sup>-60</sup> of 10<sup>x</sup> (`e10TQ_spec`), which `Mathri.F64.fixR_faithful` turns into a faithful result (`e10Any_spec`, `e10nAny_spec`).

Without FMA, outside round-to-nearest, everything runs in the caller's mode ([`Mathri/Exp10/F64/AnyMode/NoFma/`](../Mathri/Exp10/F64/AnyMode/NoFma/)). Every `pN` runs the program above on `|x| < 300` and the accurate path of `cr` next to the ends of the range, faithful with no axiom. `cr` first tries its rounding test on the FMA-free kernel of the mode, within 27·2<sup>-66</sup> relatively, on `|x| < 307`. `_in` has the two-ended test on that kernel for `2^-56 ≤ |x| < 256` and the exact cases and integer accurate path elsewhere, on `exp10_in_tmd`.

In round-down, round-up and round-toward-zero, `mathri_exp10_cr` takes the end of `mathri_exp10_in` that the mode selects (entry `exp10` of `Mathri.Registry.dirs64`), as the binary64 `exp` does ([exp.md](exp.md#directed-rounding-modes)); without FMA it takes the FMA-free interval version, in the caller's mode. `mathri_exp10_in` ([`Mathri/Exp10/F64/IN/`](../Mathri/Exp10/F64/IN)) promises a strict enclosure of `10^x` (`Exp10Spec64In`, `Mathri.F64.EnclX`; theorems `Mathri.Exp10.F64.IN.Gen.certified` and `.inNoFma`, each proved on its own). It is `mathri_exp2_in`'s shell and main path on `x·log2 10` (`Fn.lean`), around `mathri_exp10_cr`'s kernel, with one change in front:

    x an exact integer in 1 … 22:  [10^x, 10^x]
    otherwise:  exp2_in's main path, its fast path from x·log2 10 ≥ -1021 up

So the integers `1 … 22`, where `10^x` is a binary64, give `[10^x, 10^x]` without a rounding and raise no flag (`exact_enclX` in `Spec.lean`), while non-integer inputs in `[1, 22]` stay on the fast path. A pre-filter `(ux << 16) == 0` (`isExactIR`) skips the range test and table load on nearly all inputs; when the low 48 bits are zero and `1 ≤ x ≤ 22`, `j = (ux - bits(1)) >> 48` indexes the 71-entry table `e10ExTab` holding the word of `10^n` at exact integers and the sign bit elsewhere (`exactSel_eq` in `Fn.lean`, checked by `decide`). A chain of 22 comparisons would keep its masks live in the SPMD versions, past a page of stack in `x8`. Unlike `exp`, it needs no tiny path: `e^x` comes close to the binary64 numbers next to `1` at `x = ±2^-k`, but `10^x = 1 + x·log 10 + …` has no such family, so the main path serves down to `2^-56`, and below it the shell's `endsF(1, x)` (`10^x - 1` has the sign of `x`). `10^23`, a midpoint, needs nothing here.

The accurate path is `mathri_exp2_in`'s, with its truncating output, on the reduction of `mathri_exp10_cr` (`exp10_accurate_in`, `AccIn.lean`). It rests on the axiom `Mathri.TMD.exp10_in_tmd` ([`Mathri/Exp10/F64/IN/TMD.lean`](../Mathri/Exp10/F64/IN/TMD.lean)): off the integers `1 … 22`, no binary64 lies within 2<sup>-118</sup>·10<sup>x</sup> of 10<sup>x</sup>, for `-1074 ≤ x·log2 10 < 1024` and `|x| ≥ 2^-56`. Three inputs come closer, `x0 = 0x1.d7d271ab4eeb4p-2` and `x0 ± 1`, at 2<sup>-118.45</sup>·10<sup>x</sup> below the binary64 above 10<sup>x</sup>. The axiom lists them with the binary64 below 10<sup>x</sup>, and the accurate path returns that enclosure for them before its call. [`tools/tmd_exp10.c`](../tools/tmd_exp10.c) `in` checks the axiom against CORE-MATH's `exp10.wc`, the integers, the crossings of 10<sup>x</sup> with `1 + 2^-52` and `1 - 2^-53`, and both ends: OK, the closest of the others at 2<sup>-113.48</sup>·10<sup>x</sup> (`-0x1.f28e0e25574a5p-32`), and the listed three inside their cells (about 1 minute on 2 threads).

The ends are strict: `[10^n, 10^n]` at the integers, `[1, 1]` at `±0`, `[+0, 2^-1074]` below `-1074·log10 2`, `[MAX, +∞]` from `1024·log10 2` up, and elsewhere 10<sup>x</sup> is no binary64 (`e10_ne`: by the axiom, or between the listed binary64 and the next one).

Tested before the shared wiring: the ends against CORE-MATH's `cr_exp10` in round-down, round-up and round-toward-zero (MPFR on a mismatch), on 10<sup>8</sup> random inputs, the edges and `exp10.wc`, the SPMD versions against the scalar function: no difference, with FMA and without.

With FMA, before that cold path, `mathri_exp10_cr` runs a fast path of its own in the caller's mode, with no change of mode, on `|x|` from 2<sup>-54</sup> up to 307 (read off the word; `Mathri.AltDir64`, entry `exp10AltDir` of `Mathri.Registry.altDirs64`, `MATHRI_RM_ALTDIR64` in c/prelude.h). It is the round-to-nearest fast path ([`Mathri/Exp10/F64/CR/Any…`](../Mathri/Exp10/F64/CR/)) with every operation rounded in the caller's mode: the kernel gives `th + fl` within 27·th·2<sup>-66</sup> of 10<sup>x</sup>·2<sup>-ie</sup> (`a10Ker_spec`: `exp_cr`'s any-mode reduction with `exp10_cr`'s constants, `|z| ≤ 1/13590`, `a10Red_spec`; `fl = fma(th·z, p, tl)` with `p` of degree 3 in `z`), and the Ziv test rounds both `th + (fl - e)` and `th + (fl + e)`, `e = th·2^-61`, in the mode. Rounding is monotone, so when the two agree they are 10<sup>x</sup> rounded in the mode (`Mathri.Exp.acTest_spec`); otherwise the path returns NaN and the entry takes the cold path. The scaling by 2<sup>ie</sup> is on the word and exact, as the range keeps the result normal. On `[2^-54, 307)` the fast path raises no flag but inexact, so the flags are those of the cold path; below 2<sup>-54</sup> an intermediate could underflow, and the cold path takes those inputs. Theorem `Mathri.Exp10.F64.CR.AnyInst.exp10AltDir` (field `anyMode`): NaN, or 10<sup>x</sup> rounded in the mode, for every finite `x` below 307. The FMA-free build and the SPMD versions keep the cold path alone. It brings the scalar function in round-down, round-up and round-toward-zero from 178 / 178 cycles (latency / throughput, Apple M4, with FMA) to 54.4 / 12.5, against 57.1 / 12.6 in round-to-nearest in the same runs; `tools/check_c64.py` finds every result correctly rounded in each mode, hard cases and their neighbours included, and the flags unchanged.

## Without FMA

Without FMA, `mathri_exp10_cr` and `mathri_exp10_in` have a first stage in plain binary64 as with FMA (`Mathri/Exp10/F64/NoFma/QuickFn.lean`, as [`exp`'s](exp.md#without-fma)). On the machine of [`p0`, `p1` and `p4`](#p0-p1-and-p4), `cr` goes from 21.49 / 9.33 to 16.68 / 6.03 (x8: 44.55 / 3.38 to 34.75 / 3.01) and `in` from 24.77 / 11.65 to 16.56 / 8.44 (x8: 56.87 / 4.93 to 41.99 / 3.78).

The slow path of `p0`, `cr` and `in` is the double-double program. It is that with FMA with three changes to the kernel (`e10nKer64` in `Mathri/Exp10/F64/NoFma/Kernel.lean`), each proved again:

* The reduction splits `log10 2/4096` as `L2H + L2L` with a 30-bit `L2H = N/2^43`, so `kd·L2H` is exact (`|k| < 2^23`) and `zh = x - kd·L2H` is exact as with FMA; `z = zh - RN(kd·L2L)` is within 2<sup>-68</sup> + 2<sup>-72</sup> of `x - k·log10 2/4096` (`e10n_z` in `Red.lean`). The kernel checks `L2H + L2L` against the enclosures (`E10nRedInst`).
* The table product is `exp2`'s without FMA ([exp2.md](exp2.md#without-fma)), within 2<sup>-70</sup>.
* `fma(th·z, p, tl)` becomes `w = z·p; fl = th·w + (tl + tl·w)`: the low part is multiplied by `1 + w` as well, which keeps the error of the low part of the table out of the budget. `e10nMain_real` gives `44·2^-69` again.

The proofs of `p0` and `cr`, which take any kernel within that bound (`e10FG_spec`, `e10CRFG_spec`), then apply unchanged (`Mathri/Exp10/F64/NoFma.lean`, theorems `Mathri.Exp10.F64.P0.Gen.noFma` and `Mathri.Exp10.F64.CR.Gen.crNoFma`). The accurate path has no FMA. The largest error measured for `p0` without FMA is 1.0000 ulp, on subnormal results.
