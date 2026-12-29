# `mathri_log10f_*`: binary32 base-10 logarithm

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `log10f` | (0, π/2] | 40.4 / 5.0 | 40.3 / 5.0 | 40.3 / 5.0 | 40.3 / 5.0 |
| | All (log-uniform) | 40.6 / 5.1 | 40.4 / 5.1 | 40.4 / 5.1 | 40.4 / 5.1 |
| glibc `log10f` | (0, π/2] | 63.6 / 10.6 | 64.2 / 11.0 | 64.5 / 11.0 | 64.1 / 11.1 |
| | All (log-uniform) | 64.6 / 11.1 | 64.3 / 11.1 | 64.6 / 11.1 | 64.6 / 11.2 |
| musl `log10f` | (0, π/2] | 73.5 / 10.0 | 73.6 / 10.0 | 73.4 / 10.0 | 73.4 / 10.0 |
| | All (log-uniform) | 73.9 / 10.1 | 74.0 / 10.1 | 74.0 / 10.1 | 73.9 / 10.1 |
| LLVM-libc `log10f` | (0, π/2] | 41.5 / 9.5 | 41.5 / 9.4 | 41.5 / 9.4 | 41.5 / 9.4 |
| | All (log-uniform) | 54.2 / 21.0 | 54.5 / 21.0 | 54.3 / 21.0 | 54.4 / 20.9 |
| CORE-MATH `log10f` | (0, π/2] | 36.0 / 8.6 | 36.1 / 9.3 | 36.0 / 9.3 | 36.1 / 9.3 |
| | All (log-uniform) | 34.3 / 7.3 | 34.4 / 8.1 | 34.4 / 8.1 | 34.4 / 8.1 |
| Cephes `log10f` | (0, π/2] | 144 / 36.9 | 144 / 39.0 | 144 / 39.0 | 144 / 39.0 |
| | All (log-uniform) | 141 / 34.4 | 141 / 36.5 | 141 / 36.5 | 140 / 36.7 |
| Metallic `log10f` | (0, π/2] | 43.8 / 10.0 | 43.8 / 10.0 | 43.8 / 10.0 | 43.8 / 10.0 |
| | All (log-uniform) | 43.8 / 10.0 | 43.7 / 10.0 | 43.8 / 10.0 | 43.8 / 10.0 |
| pxfm `f_log10f` | (0, π/2] | 41.4 / 5.2 | 41.4 / 5.2 | 41.4 / 5.2 | 41.4 / 5.2 |
| | All (log-uniform) | 41.5 / 5.3 | 41.6 / 5.3 | 41.6 / 5.3 | 41.6 / 5.3 |
| `mathri_log10f_cr` | (0, π/2] | 36.6 / 5.1<br>(42.3 / 5.2) | 36.6 / 5.1<br>(42.3 / 5.3) | 36.6 / 5.1<br>(42.3 / 5.3) | 36.6 / 5.1<br>(42.4 / 5.3) |
| | All (log-uniform) | 36.5 / 5.0<br>(42.2 / 5.0) | 36.5 / 5.0<br>(42.1 / 5.2) | 36.5 / 5.0<br>(42.1 / 5.2) | 36.5 / 5.0<br>(42.2 / 5.2) |
| `mathri_log10f_cr_x4` | (0, π/2] | 58.7 / 4.2<br>(62.2 / 4.8) | 58.7 / 4.2<br>(62.2 / 4.7) | 58.8 / 4.2<br>(62.2 / 4.7) | 58.7 / 4.2<br>(62.2 / 4.7) |
| | All (log-uniform) | 58.2 / 4.1<br>(61.6 / 4.6) | 58.2 / 4.0<br>(61.6 / 4.6) | 58.2 / 4.1<br>(61.6 / 4.6) | 58.2 / 4.0<br>(61.6 / 4.6) |
| `mathri_log10f_cr_x8` | (0, π/2] | 82.7 / 4.2<br>(89.3 / 4.7) | 83.0 / 4.3<br>(89.3 / 4.8) | 83.8 / 4.3<br>(89.3 / 4.7) | 83.2 / 4.2<br>(89.4 / 4.8) |
| | All (log-uniform) | 81.7 / 4.0<br>(88.5 / 4.5) | 81.5 / 4.1<br>(88.7 / 4.6) | 82.8 / 4.1<br>(88.4 / 4.6) | 81.9 / 4.1<br>(88.5 / 4.6) |
| `mathri_log10f_cr_x16` | (0, π/2] | 94.0 / 3.9<br>(102 / 4.5) | 93.5 / 3.9<br>(102 / 4.5) | 93.8 / 3.9<br>(102 / 4.4) | 93.9 / 3.9<br>(102 / 4.4) |
| | All (log-uniform) | 91.8 / 3.8<br>(100 / 4.2) | 91.8 / 3.8<br>(100 / 4.2) | 92.1 / 3.8<br>(100 / 4.2) | 92.3 / 3.8<br>(100 / 4.3) |
| `mathri_log10f_p0` | (0, π/2] | 45.5 / 7.0<br>(—) | 58.9 / 8.3<br>(—) | 58.9 / 8.3<br>(—) | 58.9 / 8.3<br>(—) |
| | All (log-uniform) | 45.5 / 7.0<br>(—) | 59.0 / 8.3<br>(—) | 58.9 / 8.3<br>(—) | 59.0 / 8.3<br>(—) |
| `mathri_log10f_p0_x4` | (0, π/2] | 62.4 / 5.3<br>(—) | 76.5 / 8.1<br>(—) | 76.3 / 8.3<br>(—) | 76.4 / 8.2<br>(—) |
| | All (log-uniform) | 62.3 / 5.3<br>(—) | 76.4 / 8.1<br>(—) | 76.3 / 8.1<br>(—) | 75.8 / 8.0<br>(—) |
| `mathri_log10f_p0_x8` | (0, π/2] | 86.2 / 5.1<br>(—) | 111 / 7.8<br>(—) | 111 / 7.7<br>(—) | 111 / 7.6<br>(—) |
| | All (log-uniform) | 86.4 / 5.1<br>(—) | 111 / 7.7<br>(—) | 111 / 7.6<br>(—) | 111 / 7.6<br>(—) |
| `mathri_log10f_p0_x16` | (0, π/2] | 109 / 5.2<br>(—) | 143 / 7.2<br>(—) | 143 / 7.3<br>(—) | 143 / 7.2<br>(—) |
| | All (log-uniform) | 108 / 5.2<br>(—) | 143 / 7.2<br>(—) | 143 / 7.4<br>(—) | 143 / 7.3<br>(—) |
| `mathri_log10f_p5` | (0, π/2] | 29.7 / 5.0<br>(35.0 / 5.3) | 36.7 / 7.1<br>(41.8 / 7.1) | 36.7 / 7.1<br>(41.8 / 7.1) | 36.7 / 7.1<br>(41.8 / 7.1) |
| | All (log-uniform) | 30.0 / 5.1<br>(35.3 / 5.5) | 36.5 / 7.0<br>(41.6 / 7.0) | 36.5 / 7.0<br>(41.6 / 7.0) | 36.5 / 7.0<br>(41.6 / 7.0) |
| `mathri_log10f_p5_x4` | (0, π/2] | 42.0 / 2.3<br>(43.3 / 2.4) | 57.8 / 4.3<br>(62.5 / 4.8) | 57.8 / 4.3<br>(62.5 / 4.8) | 57.8 / 4.2<br>(62.5 / 4.8) |
| | All (log-uniform) | 42.6 / 2.5<br>(43.7 / 2.6) | 57.3 / 4.1<br>(61.9 / 4.6) | 57.5 / 4.1<br>(61.9 / 4.6) | 57.4 / 4.1<br>(62.0 / 4.6) |
| `mathri_log10f_p5_x8` | (0, π/2] | 63.7 / 2.5<br>(65.6 / 2.7) | 98.9 / 4.7<br>(105 / 5.2) | 99.0 / 4.7<br>(105 / 5.1) | 98.8 / 4.8<br>(105 / 5.1) |
| | All (log-uniform) | 66.1 / 2.7<br>(68.9 / 2.9) | 97.7 / 4.6<br>(103 / 5.0) | 97.6 / 4.6<br>(103 / 5.0) | 97.6 / 4.6<br>(103 / 5.0) |
| `mathri_log10f_p5_x16` | (0, π/2] | 68.1 / 2.4<br>(70.0 / 2.6) | 109 / 4.4<br>(118 / 4.8) | 110 / 4.4<br>(118 / 4.8) | 110 / 4.4<br>(118 / 4.9) |
| | All (log-uniform) | 74.9 / 2.8<br>(78.2 / 3.1) | 108 / 4.2<br>(116 / 4.7) | 108 / 4.3<br>(116 / 4.7) | 108 / 4.2<br>(116 / 4.7) |
| `mathri_log10f_p7_x4` | (0, π/2] | 39.3 / 1.6<br>(54.1 / 2.2) | 57.7 / 4.3<br>(62.5 / 4.8) | 57.8 / 4.3<br>(62.5 / 4.8) | 57.8 / 4.3<br>(62.5 / 4.8) |
| | All (log-uniform) | 40.7 / 1.9<br>(55.2 / 2.4) | 57.3 / 4.1<br>(61.9 / 4.6) | 57.4 / 4.1<br>(61.9 / 4.6) | 57.4 / 4.1<br>(61.9 / 4.6) |
| `mathri_log10f_p7_x8` | (0, π/2] | 62.0 / 2.2<br>(77.8 / 2.7) | 98.9 / 4.7<br>(105 / 5.1) | 98.9 / 4.8<br>(105 / 5.1) | 99.0 / 4.7<br>(105 / 5.1) |
| | All (log-uniform) | 65.3 / 2.5<br>(80.0 / 3.0) | 97.7 / 4.6<br>(103 / 5.0) | 97.5 / 4.6<br>(103 / 5.0) | 97.7 / 4.6<br>(103 / 5.0) |
| `mathri_log10f_p7_x16` | (0, π/2] | 65.8 / 2.0<br>(83.0 / 2.5) | 110 / 4.4<br>(118 / 4.8) | 110 / 4.4<br>(118 / 4.8) | 110 / 4.4<br>(118 / 4.9) |
| | All (log-uniform) | 74.3 / 2.5<br>(89.5 / 2.9) | 108 / 4.2<br>(116 / 4.7) | 108 / 4.2<br>(116 / 4.7) | 108 / 4.2<br>(116 / 4.7) |
| `mathri_log10f_p17` | (0, π/2] | 34.1 / 5.0<br>(40.0 / 5.0) | 36.7 / 7.1<br>(41.8 / 7.1) | 36.7 / 7.1<br>(41.8 / 7.1) | 36.7 / 7.1<br>(41.8 / 7.1) |
| | All (log-uniform) | 34.3 / 5.1<br>(40.3 / 5.1) | 36.6 / 7.0<br>(41.7 / 7.0) | 36.6 / 7.0<br>(41.6 / 7.0) | 36.6 / 7.0<br>(41.5 / 7.0) |
| `mathri_log10f_p17_x4` | (0, π/2] | 26.9 / 1.3<br>(33.5 / 2.0) | 57.8 / 4.3<br>(62.6 / 4.8) | 57.8 / 4.3<br>(62.5 / 4.8) | 57.8 / 4.3<br>(62.5 / 4.8) |
| | All (log-uniform) | 28.4 / 1.6<br>(35.0 / 2.1) | 57.5 / 4.1<br>(61.9 / 4.6) | 57.4 / 4.1<br>(61.9 / 4.6) | 57.5 / 4.1<br>(61.9 / 4.6) |
| `mathri_log10f_p17_x8` | (0, π/2] | 49.2 / 1.9<br>(57.0 / 2.0) | 99.1 / 4.7<br>(105 / 5.1) | 98.8 / 4.7<br>(105 / 5.2) | 99.0 / 4.7<br>(105 / 5.1) |
| | All (log-uniform) | 52.8 / 2.2<br>(59.6 / 2.2) | 97.7 / 4.6<br>(103 / 5.0) | 97.4 / 4.6<br>(103 / 5.0) | 97.8 / 4.6<br>(103 / 5.0) |
| `mathri_log10f_p17_x16` | (0, π/2] | 53.0 / 1.7<br>(60.2 / 1.8) | 110 / 4.4<br>(118 / 4.8) | 110 / 4.4<br>(118 / 4.8) | 110 / 4.4<br>(118 / 4.8) |
| | All (log-uniform) | 61.0 / 2.2<br>(67.6 / 2.2) | 108 / 4.2<br>(116 / 4.7) | 108 / 4.2<br>(116 / 4.7) | 108 / 4.2<br>(116 / 4.7) |
| `mathri_log10f_p20` | (0, π/2] | 31.5 / 4.0<br>(35.2 / 5.0) | 36.7 / 7.1<br>(41.8 / 7.1) | 36.7 / 7.1<br>(41.8 / 7.1) | 36.7 / 7.1<br>(41.8 / 7.1) |
| | All (log-uniform) | 31.7 / 4.1<br>(35.4 / 5.1) | 36.5 / 7.0<br>(41.6 / 7.0) | 36.6 / 7.0<br>(41.6 / 7.0) | 36.6 / 7.0<br>(41.6 / 7.0) |
| `mathri_log10f_p20_x4` | (0, π/2] | 24.1 / 1.3<br>(28.1 / 2.0) | 57.8 / 4.3<br>(62.5 / 4.8) | 57.8 / 4.3<br>(62.5 / 4.8) | 57.8 / 4.3<br>(62.5 / 4.8) |
| | All (log-uniform) | 25.6 / 1.5<br>(29.4 / 2.0) | 57.4 / 4.1<br>(61.9 / 4.6) | 57.4 / 4.1<br>(61.9 / 4.6) | 57.3 / 4.1<br>(61.9 / 4.6) |
| `mathri_log10f_p20_x8` | (0, π/2] | 46.3 / 1.8<br>(50.3 / 1.8) | 98.8 / 4.7<br>(105 / 5.1) | 98.9 / 4.8<br>(105 / 5.1) | 98.9 / 4.7<br>(105 / 5.1) |
| | All (log-uniform) | 49.7 / 2.1<br>(53.4 / 2.1) | 97.7 / 4.6<br>(103 / 5.0) | 97.8 / 4.6<br>(103 / 5.0) | 97.7 / 4.6<br>(103 / 5.0) |
| `mathri_log10f_p20_x16` | (0, π/2] | 49.7 / 1.6<br>(54.7 / 1.6) | 110 / 4.4<br>(118 / 4.8) | 110 / 4.4<br>(118 / 4.8) | 109 / 4.4<br>(118 / 4.8) |
| | All (log-uniform) | 58.4 / 2.1<br>(62.4 / 2.0) | 108 / 4.2<br>(116 / 4.7) | 108 / 4.2<br>(116 / 4.7) | 108 / 4.2<br>(116 / 4.7) |
| `mathri_log10f_in` | (0, π/2] | 53.8 / 8.5<br>(59.7 / 9.0) | 72.5 / 12.1<br>(90.0 / 13.3) | 72.5 / 12.0<br>(90.0 / 13.3) | 72.5 / 12.1<br>(90.1 / 13.3) |
| | All (log-uniform) | 53.2 / 8.1<br>(59.1 / 8.4) | 72.5 / 12.0<br>(90.0 / 13.3) | 72.5 / 12.0<br>(90.0 / 13.3) | 72.5 / 12.0<br>(90.0 / 13.3) |
| `mathri_log10f_in_x4` | (0, π/2] | 63.1 / 6.9<br>(69.0 / 7.7) | 87.8 / 9.7<br>(106 / 11.3) | 87.9 / 9.8<br>(106 / 11.3) | 88.1 / 9.7<br>(106 / 11.3) |
| | All (log-uniform) | 60.8 / 6.4<br>(66.0 / 7.2) | 88.0 / 9.7<br>(106 / 11.3) | 87.8 / 9.8<br>(106 / 11.3) | 87.8 / 9.7<br>(106 / 11.3) |
| `mathri_log10f_in_x8` | (0, π/2] | 87.8 / 6.4<br>(94.5 / 7.2) | 115 / 9.1<br>(145 / 10.2) | 115 / 9.1<br>(145 / 10.2) | 115 / 9.1<br>(145 / 10.3) |
| | All (log-uniform) | 83.9 / 5.9<br>(89.7 / 6.6) | 115 / 9.1<br>(145 / 10.2) | 115 / 9.1<br>(145 / 10.2) | 115 / 9.1<br>(145 / 10.2) |
| `mathri_log10f_in_x16` | (0, π/2] | 104 / 6.1<br>(112 / 6.6) | 157 / 8.6<br>(170 / 9.4) | 158 / 8.6<br>(170 / 9.5) | 156 / 8.4<br>(170 / 9.4) |
| | All (log-uniform) | 95.5 / 5.5<br>(103 / 6.1) | 157 / 8.4<br>(170 / 9.5) | 156 / 8.6<br>(170 / 9.5) | 157 / 8.7<br>(170 / 9.5) |

With FMA the scalar `mathri_log10f_cr` has a faster program since these timings were taken; [logf.md](logf.md#the-fast-path-with-fma) times it on another machine.

## Programs

`mathri_log10f_p0` is `mathri_logf_p0` ([logf.md](logf.md#programs)) with `log10 2` in place of `log 2`: the kernel of `mathri_log2f_p0` ([log2f.md](log2f.md#the-faithful-program)) times `LG2 = RN(log10 2) = 0x3fd34413509f79ff`, inside `log2f_p0`'s shell, with its last rounding (`Mathri/Log10/F32/P0/Spec.lean`). `LG2` is within 2<sup>-58</sup> of `log10 2` (`lg2S_err` in `Mathri/Log10/Err.lean`), and the product, rounded in the caller's mode, keeps the kernel within `2^-26·|log10 x| + 16η` of `log10 x` (`lgKerB_spec`): faithful in every rounding mode with no axiom and no mode switch (`Mathri.Log10.F32.P0.Gen.any`). Its FMA-free variant (`noFma`, `noFma_any`) runs the FMA-free kernel of `log2f_p0`, with the same bound. `x = 1` gives `+0` by a test of the word; the special inputs are `log2f`'s.

## Within 2<sup>7</sup> and 2<sup>17</sup> ulp

`mathri_log10f_p7` and `mathri_log10f_p17` are `mathri_log2f_p6` and `mathri_log2f_p16` ([log2f.md](log2f.md#within-26-and-216-ulp)), each whole (table-free binary32 kernel, `mathri_log2f_p0` on the other inputs), times `C = RN(log10 2) = 0x1.344136p-2` in binary32 (`lgsFn` in `Mathri/Log10/F32/PnFn.lean`):

    y = log2f_pN(x)          N = 6, 16
    return RN(y·C)

For `y` within `2^N` ulp of `log2 x`, `RN(y·C)` is within `2^(N+1)` ulp of `log10 x` with no axiom (`Mathri.Log10.lgs32_spec`, `N ≥ 2`): `log10 x = λ·log2 x` with `λ = log10 2 > 1/4`, so one ulp of `log2 x` is at most four ulps of `log10 x` (`ulp_le_four`), and

    |RN(y·C) - log10 x| ≤ u·|y·C| + C·|y - log2 x| + |log2 x|·|C - λ| ≤ (1.21·2^N + 1.9) ulp,

with `0 ≤ C - λ ≤ 2^-26`. The special results of `log2f` (`-∞`, NaN, `+∞`, and `+0` at `x = 1`) keep under the product by `C > 0`. Without FMA they scale the FMA-free `mathri_log2f_p6` and `_p16` (`p7NoFma`, `p17NoFma` in `Mathri/Log10/F32/P7/Gen.lean`, `P17/Gen.lean`), with the same bounds.

The scalar `mathri_log10f_p7` runs [`p5`](logf.md#within-25-ulp), which has the shorter latency, with FMA and without, and only its SPMD versions run `p7` (`rungAt` in `Mathri.Registry.log10f`). Outside round-to-nearest `p5`, `p7`, `p17` and `p20`, with FMA or without, return `mathri_log10f_cr`, correctly rounded in the caller's mode and so faithful, on `cr`'s axiom (`log10f_p7_any` and the like in [`Mathri/Log10/F32/CrAlt.lean`](../Mathri/Log10/F32/CrAlt.lean)), and without FMA the FMA-free `mathri_log10f_cr` (`log10f_p7_nf_any` and the like there), with no mode switch (`MATHRI_RM_ALT`).

## `p20` in binary32

`mathri_log10f_p20` is `mathri_log2f_p19` ([log2f.md](log2f.md#p19-in-binary32)) times `C = RN(log10 2)` in binary32 (`lgsFn`, `Mathri/Log10/F32/P20/Gen.lean`), within 2<sup>20</sup> ulp with no axiom by the same theorem as `p7` and `p17` (`Mathri.Log10.lgsFn_spec`); `p20NoFma` scales the FMA-free `mathri_log2f_p19`. The programs `p7` and `p17` run `p6` and `p16` of `log2f`, whose exponent is converted by the magic number of [log2f.md](log2f.md#p19-in-binary32).

## Correct rounding

`mathri_log10f_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_logf_cr` ([logf.md](logf.md#correct-rounding), [cellpoly.md](cellpoly.md)): the CellPoly kernel of `log2f` with its own coefficients (from `tools/cellpoly`, `log10f`), times `LG2`, each operation and the final conversion in the caller's mode (`lgcpFn` in `Mathri/Log10/F32/CR/Fn.lean`):

    y2 = (k + Lh[j]) + (w·(c1 + … + w·c6) + Ll[j])     as in log2f
    return (float)(LG2·y2)

Without FMA it is the program above; with FMA its tail is that of `log2f` with FMA ([log2f.md](log2f.md#correct-rounding)), `Mathri.Log10.F32.CR.GenFma.cr`. Its exceptions, tested through one perfect hash before the kernel, are the 6 words the generator could not cover, whose result is a binary64 inside the cell of `log10 x`, and the powers of ten `10^k`, `k = 1 … 10`, which return the binary64 `k` (`Mathri.Log10.exactE`): the conversion of an integer below 2<sup>24</sup> is exact in every mode, so the result is exact and raises no flag (`exact_exc` in `Mathri/Log10/F32/CR/Spec.lean`). `x = 1` gives `+0` in the shell.

The proof (`lgcpFn_spec`) follows `logf`'s. The kernel is within `12·2^-52·|log10 x|` of `log10 x` for `|x - 1| < 1/32` and `3.7·2^-52·|log10 x|` elsewhere (`lgcpKerM_err` in `Mathri/Log10/F32/CR/Err.lean`), under the margins `2^-48·|log10 x|` and `2^-50·|log10 x|` of the axiom; a binary32 `x ≠ 1` has `|log10 x| ≥ 2^-26`. The inputs of the axiom's list are covered by the rational check of `LG2·Q` (`lcpNearOK` with `lgS`), by evaluation in each mode (31 inputs), or as exceptions.

It rests on `Mathri.TMD.log10f_cell` in [`Mathri/Log10/F32/CR/TMD.lean`](../Mathri/Log10/F32/CR/TMD.lean): every positive finite binary32 `x` other than the powers of ten either has `log10 x` farther than the margin from the 25-bit grid of binary32 values and midpoints, or is one of 92 listed inputs with the cell of `log10 x`. It was decided over all positive words with MPFR (`tmd_log10f_cell.c log10f 48 50`, a variant of `tools/tmd_log2f_cell.c`). `Mathri.Log10.F32.CR.Gen` is written by `tools/gen_log10f_cr.py` from the C that `tools/cellpoly` writes.

`mathri_log10f_cr`, with FMA or without, runs this program only where the fast path of [logf.md](logf.md#the-fast-path-with-fma) does not decide the rounding: the kernel `LK` in base 10, with the table of `Mathri/Log10/F32/CR/LK/Data.lean` (`Mathri.Log10.F32.CR.LK.Gen.spec`, every mode). At a power of ten with an exact logarithm the ends lie on both sides of it: a directed mode takes the slow program there, where it is an exception.

## Interval version

`mathri_log10f_in` first tries the kernel `LK` with a neighbour test in round-to-nearest ([logf.md](logf.md#interval-version)). What follows is its slow path.

`mathri_log10f_in` returns a strict enclosure `[lo, hi]` of `log10 x` in every rounding mode (`Log10Spec32In`, theorem `Mathri.Log10.lgInCPFn_spec` in [`Mathri/Log10/F32/IN/CellSpec.lean`](../Mathri/Log10/F32/IN/CellSpec.lean), instance in [`Mathri/Log10/F32/IN/Gen.lean`](../Mathri/Log10/F32/IN/Gen.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `log10 x` is a binary32, so `lo` and `hi` are its directed roundings), with no axiom beyond that of `mathri_log10f_cr` (`Mathri.TMD.log10f_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). As `mathri_logf_in` ([logf.md](logf.md#interval-version)), it runs the kernel of `mathri_log10f_cr` (with FMA, and the FMA-free one in the FMA-free build) inside the shell of `mathri_log2f_in` and takes the binary32 ends of its binary64 in the caller's mode, here by `Mathri.F32.tailFM` (`Mathri.F32.cpTailFM`): the powers of ten `10^k`, `k = 1 … 10`, are exceptions with the binary64 `k`, which `tailFM` returns as `[k, k]` (`exact_encl`). Every other input has its binary64 strictly inside the rounding cell of `log10 x`: the kernel by the axiom's margin, the 6 exceptions of `log10f_cr` and its 31 inputs evaluated in each mode by their listed binary64 (the evaluated inputs join the exceptions, 47 words under one perfect hash).

Against `mathri_log10f_cr` it costs about 21 cycles of latency (72 against 52, 91 against 69 without FMA) and 3 of throughput, less than `mathri_logf_in` over `mathri_logf_cr` (84 against 52).

## Tests

Tested outside the shared wiring against an MPFR reference table, every one of the 2<sup>32</sup> words: `mathri_log10f_cr` bit-exact in RN, RD, RU and RZ, scalar and x16 (x4, x8 in RN), and built with `-DMATHRI_NO_FMA`; `mathri_log10f_p0` and its FMA-free variant faithful in the four modes, scalar and x16 (x4, x8 in RN). The flags of `mathri_log10f_cr` in the four modes: no flag at `10^k`, `k = 0 … 10`, divide-by-zero at `±0`, invalid for `x < 0`, `-∞` and signalling NaNs, at most inexact on sampled words.

`mathri_log10f_in` is tested by `tools/check_c.py` on every input, with FMA and without, in the four modes: the ends against the directed roundings of MPFR (`tests/exhaustive32.c`).
