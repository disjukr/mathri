# `mathri_cosf_*`: binary32 cosine

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `cosf` | [-π/2, π/2] | 45.9 / 18.4 | 45.9 / 18.4 | 45.9 / 18.4 | 45.9 / 18.4 |
| | All (log-uniform) | 47.3 / 23.5 | 47.3 / 23.5 | 47.4 / 23.6 | 47.6 / 23.6 |
| glibc `cosf` | [-π/2, π/2] | 47.4 / 17.6 | 47.3 / 17.6 | 47.5 / 17.6 | 47.5 / 17.6 |
| | All (log-uniform) | 41.2 / 28.0 | 40.8 / 28.2 | 40.8 / 28.1 | 40.8 / 28.3 |
| musl `cosf` | [-π/2, π/2] | 47.8 / 25.1 | 47.7 / 24.7 | 47.7 / 24.8 | 47.7 / 24.7 |
| | All (log-uniform) | 135 / 109 | 139 / 111 | 138 / 111 | 137 / 111 |
| LLVM-libc `cosf` | [-π/2, π/2] | 58.7 / 12.0 | 58.9 / 11.7 | 58.9 / 11.7 | 58.9 / 11.7 |
| | All (log-uniform) | 67.3 / 31.6 | 68.0 / 30.9 | 67.9 / 31.1 | 67.8 / 31.1 |
| CORE-MATH `cosf` | [-π/2, π/2] | 42.2 / 10.0 | 42.3 / 10.0 | 42.3 / 10.0 | 42.3 / 10.0 |
| | All (log-uniform) | 49.7 / 25.8 | 50.1 / 26.1 | 50.1 / 26.2 | 50.1 / 26.0 |
| Cephes `cosf` | [-π/2, π/2] | 88.8 / 13.6 | 88.8 / 13.5 | 88.7 / 13.5 | 88.8 / 13.5 |
| | All (log-uniform) | 67.2 / 23.9 | 66.4 / 23.1 | 67.3 / 23.3 | 66.8 / 23.3 |
| Metallic `cosf` | [-π/2, π/2] | 60.2 / 18.0 | 60.2 / 17.0 | 60.2 / 17.0 | 60.2 / 17.0 |
| | All (log-uniform) | 53.6 / 30.9 | 53.2 / 30.4 | 53.1 / 30.3 | 53.1 / 29.8 |
| pxfm `f_cosf` | [-π/2, π/2] | 46.0 / 10.1 | 45.9 / 10.1 | 46.0 / 10.1 | 45.9 / 10.1 |
| | All (log-uniform) | 40.1 / 21.2 | 39.9 / 21.3 | 40.1 / 21.1 | 40.0 / 21.2 |
| `mathri_cosf_cr` | [-π/2, π/2] | 36.5 / 5.5<br>(46.4 / 8.0) | 70.8 / 13.0<br>(71.5 / 10.1) | 70.8 / 13.0<br>(71.4 / 10.1) | 70.8 / 13.0<br>(71.4 / 10.2) |
| | All (log-uniform) | 44.9 / 24.1<br>(48.6 / 22.7) | 56.2 / 24.5<br>(55.9 / 22.2) | 55.8 / 24.5<br>(55.6 / 22.1) | 55.3 / 24.4<br>(56.4 / 22.1) |
| `mathri_cosf_cr_x4` | [-π/2, π/2] | 63.4 / 5.4<br>(64.0 / 5.4) | 79.8 / 8.5<br>(79.9 / 8.5) | 79.8 / 8.5<br>(79.8 / 8.4) | 79.9 / 8.5<br>(79.8 / 8.5) |
| | All (log-uniform) | 115 / 15.3<br>(115 / 15.3) | 141 / 20.5<br>(141 / 20.5) | 140 / 20.4<br>(141 / 20.5) | 140 / 20.5<br>(141 / 20.5) |
| `mathri_cosf_cr_x8` | [-π/2, π/2] | 89.1 / 5.0<br>(89.0 / 5.0) | 126 / 8.1<br>(126 / 8.2) | 126 / 8.2<br>(126 / 8.1) | 126 / 8.1<br>(126 / 8.2) |
| | All (log-uniform) | 162 / 13.6<br>(161 / 13.6) | 202 / 19.1<br>(203 / 19.1) | 203 / 19.1<br>(203 / 19.1) | 203 / 19.2<br>(202 / 19.1) |
| `mathri_cosf_cr_x16` | [-π/2, π/2] | 111 / 4.9<br>(111 / 4.9) | 159 / 8.3<br>(158 / 8.1) | 159 / 8.3<br>(158 / 8.0) | 159 / 8.3<br>(158 / 8.0) |
| | All (log-uniform) | 234 / 12.4<br>(230 / 12.3) | 325 / 18.6<br>(324 / 18.6) | 325 / 18.6<br>(324 / 18.6) | 325 / 18.6<br>(324 / 18.5) |
| `mathri_cosf_p0` | [-π/2, π/2] | 42.6 / 9.1<br>(75.2 / 11.0) | 64.8 / 11.0<br>(77.8 / 12.0) | 64.8 / 11.0<br>(77.8 / 12.0) | 64.8 / 11.0<br>(77.8 / 12.0) |
| | All (log-uniform) | 70.3 / 20.1<br>(59.6 / 23.7) | 54.3 / 24.4<br>(60.1 / 24.7) | 53.2 / 24.6<br>(59.4 / 24.7) | 53.2 / 24.7<br>(59.1 / 24.7) |
| `mathri_cosf_p0_x4` | [-π/2, π/2] | 45.9 / 3.1<br>(79.1 / 8.5) | 81.9 / 8.5<br>(92.4 / 11.0) | 81.8 / 8.5<br>(92.3 / 11.1) | 81.9 / 8.5<br>(92.5 / 11.1) |
| | All (log-uniform) | 117 / 12.9<br>(125 / 18.0) | 129 / 18.6<br>(138 / 20.5) | 130 / 18.6<br>(138 / 20.5) | 129 / 18.6<br>(138 / 20.5) |
| `mathri_cosf_p0_x8` | [-π/2, π/2] | 70.6 / 3.1<br>(111 / 7.7) | 123 / 8.5<br>(129 / 10.0) | 123 / 8.5<br>(128 / 9.9) | 123 / 8.5<br>(128 / 9.9) |
| | All (log-uniform) | 162 / 12.5<br>(184 / 17.4) | 204 / 18.3<br>(202 / 19.5) | 204 / 18.2<br>(202 / 19.6) | 204 / 18.2<br>(202 / 19.7) |
| `mathri_cosf_p0_x16` | [-π/2, π/2] | 80.7 / 3.0<br>(146 / 7.2) | 161 / 7.6<br>(182 / 9.3) | 160 / 7.6<br>(182 / 9.2) | 160 / 7.6<br>(182 / 9.2) |
| | All (log-uniform) | 218 / 10.8<br>(290 / 16.3) | 321 / 17.3<br>(329 / 18.4) | 321 / 17.3<br>(329 / 18.4) | 321 / 17.3<br>(328 / 18.4) |
| `mathri_cosf_p0_row` | [-π/2, π/2] | —<br>(39.8 / 5.1) | —<br>(69.0 / 12.0) | —<br>(69.1 / 12.0) | —<br>(69.0 / 12.0) |
| | All (log-uniform) | —<br>(42.0 / 22.6) | —<br>(56.8 / 25.1) | —<br>(54.6 / 25.1) | —<br>(56.7 / 25.0) |
| `mathri_cosf_p0_scalar` | [-π/2, π/2] | 34.5 / 4.0<br>(46.5 / 8.0) | 64.8 / 11.0<br>(69.0 / 12.0) | 64.8 / 11.0<br>(69.0 / 12.0) | 64.8 / 11.0<br>(69.0 / 12.0) |
| | All (log-uniform) | 41.9 / 22.7<br>(48.4 / 22.5) | 53.4 / 24.5<br>(55.1 / 25.0) | 54.4 / 24.5<br>(54.9 / 25.3) | 53.7 / 24.4<br>(55.5 / 24.9) |
| `mathri_cosf_p0_scalar_x4` | [-π/2, π/2] | 50.3 / 3.0<br>(60.9 / 4.9) | 81.7 / 8.5<br>(83.2 / 9.3) | 81.8 / 8.5<br>(83.2 / 9.3) | 81.8 / 8.5<br>(83.2 / 9.3) |
| | All (log-uniform) | 113 / 14.3<br>(112 / 14.6) | 129 / 18.5<br>(133 / 19.4) | 130 / 18.6<br>(133 / 19.4) | 129 / 18.6<br>(133 / 19.4) |
| `mathri_cosf_p0_scalar_x8` | [-π/2, π/2] | 76.2 / 3.6<br>(86.5 / 4.7) | 124 / 8.6<br>(129 / 9.1) | 124 / 8.7<br>(129 / 9.1) | 123 / 8.6<br>(128 / 9.1) |
| | All (log-uniform) | 162 / 12.8<br>(158 / 13.1) | 203 / 18.4<br>(209 / 19.3) | 203 / 18.5<br>(209 / 19.3) | 204 / 18.6<br>(209 / 19.3) |
| `mathri_cosf_p0_scalar_x16` | [-π/2, π/2] | 83.8 / 4.4<br>(104 / 4.7) | 161 / 7.7<br>(170 / 8.4) | 160 / 7.6<br>(171 / 8.3) | 161 / 7.7<br>(171 / 8.4) |
| | All (log-uniform) | 229 / 12.2<br>(225 / 12.3) | 321 / 17.3<br>(338 / 18.2) | 321 / 17.3<br>(337 / 18.2) | 322 / 17.3<br>(338 / 18.2) |
| `mathri_cosf_p3` | [-π/2, π/2] | 42.3 / 5.0<br>(—) | 64.8 / 11.0<br>(—) | 65.5 / 11.0<br>(—) | 64.8 / 11.0<br>(—) |
| | All (log-uniform) | 63.6 / 16.5<br>(—) | 54.4 / 24.6<br>(—) | 53.3 / 24.4<br>(—) | 54.2 / 24.7<br>(—) |
| `mathri_cosf_p3_x4` | [-π/2, π/2] | 43.2 / 1.6<br>(—) | 84.1 / 8.6<br>(—) | 83.9 / 8.6<br>(—) | 84.0 / 8.6<br>(—) |
| | All (log-uniform) | 105 / 7.3<br>(—) | 130 / 18.7<br>(—) | 131 / 18.8<br>(—) | 131 / 18.7<br>(—) |
| `mathri_cosf_p3_x8` | [-π/2, π/2] | 66.5 / 1.6<br>(—) | 124 / 8.4<br>(—) | 124 / 8.4<br>(—) | 124 / 8.4<br>(—) |
| | All (log-uniform) | 119 / 6.5<br>(—) | 203 / 18.3<br>(—) | 204 / 18.2<br>(—) | 203 / 18.5<br>(—) |
| `mathri_cosf_p3_x16` | [-π/2, π/2] | 72.0 / 1.7<br>(—) | 160 / 7.5<br>(—) | 160 / 7.6<br>(—) | 160 / 7.6<br>(—) |
| | All (log-uniform) | 142 / 5.8<br>(—) | 321 / 17.3<br>(—) | 321 / 17.3<br>(—) | 321 / 17.2<br>(—) |
| `mathri_cosf_p3_scalar` | [-π/2, π/2] | 34.4 / 4.0<br>(—) | 64.8 / 11.0<br>(—) | 65.5 / 11.0<br>(—) | 64.8 / 11.0<br>(—) |
| | All (log-uniform) | 58.5 / 16.2<br>(—) | 54.2 / 24.5<br>(—) | 53.3 / 24.5<br>(—) | 53.7 / 24.7<br>(—) |
| `mathri_cosf_p4` | [-π/2, π/2] | —<br>(55.4 / 7.2) | —<br>(69.0 / 12.0) | —<br>(69.1 / 12.0) | —<br>(69.0 / 12.0) |
| | All (log-uniform) | —<br>(79.6 / 21.5) | —<br>(55.6 / 24.9) | —<br>(56.5 / 25.0) | —<br>(56.5 / 25.1) |
| `mathri_cosf_p4_x4` | [-π/2, π/2] | —<br>(56.2 / 2.3) | —<br>(85.2 / 9.4) | —<br>(85.1 / 9.4) | —<br>(85.4 / 9.4) |
| | All (log-uniform) | —<br>(106 / 14.7) | —<br>(135 / 19.6) | —<br>(135 / 19.6) | —<br>(135 / 19.5) |
| `mathri_cosf_p4_x8` | [-π/2, π/2] | —<br>(80.7 / 2.5) | —<br>(129 / 9.1) | —<br>(129 / 9.1) | —<br>(129 / 9.1) |
| | All (log-uniform) | —<br>(159 / 13.7) | —<br>(209 / 19.3) | —<br>(209 / 19.3) | —<br>(209 / 19.4) |
| `mathri_cosf_p4_x16` | [-π/2, π/2] | —<br>(87.2 / 2.2) | —<br>(170 / 8.6) | —<br>(171 / 8.6) | —<br>(171 / 8.6) |
| | All (log-uniform) | —<br>(257 / 13.9) | —<br>(337 / 18.2) | —<br>(338 / 18.2) | —<br>(337 / 18.2) |
| `mathri_cosf_p12_x4` | [-π/2, π/2] | 37.7 / 1.4<br>(—) | 83.9 / 8.6<br>(—) | 84.0 / 8.6<br>(—) | 84.0 / 8.6<br>(—) |
| | All (log-uniform) | 93.9 / 6.7<br>(—) | 131 / 18.7<br>(—) | 131 / 18.8<br>(—) | 130 / 18.7<br>(—) |
| `mathri_cosf_p12_x8` | [-π/2, π/2] | 60.7 / 1.4<br>(—) | 124 / 8.4<br>(—) | 124 / 8.4<br>(—) | 124 / 8.4<br>(—) |
| | All (log-uniform) | 112 / 6.0<br>(—) | 203 / 18.3<br>(—) | 203 / 18.2<br>(—) | 203 / 18.3<br>(—) |
| `mathri_cosf_p12_x16` | [-π/2, π/2] | 63.5 / 1.4<br>(—) | 160 / 7.6<br>(—) | 160 / 7.6<br>(—) | 160 / 7.6<br>(—) |
| | All (log-uniform) | 134 / 5.4<br>(—) | 321 / 17.3<br>(—) | 321 / 17.3<br>(—) | 321 / 17.3<br>(—) |
| `mathri_cosf_p12_scalar` | [-π/2, π/2] | 33.4 / 4.0<br>(—) | 64.8 / 11.0<br>(—) | 64.8 / 11.0<br>(—) | 64.8 / 11.0<br>(—) |
| | All (log-uniform) | 54.7 / 16.3<br>(—) | 53.9 / 24.6<br>(—) | 53.3 / 24.5<br>(—) | 53.7 / 24.4<br>(—) |
| `mathri_cosf_in` | [-π/2, π/2] | 68.1 / 10.5<br>(68.1 / 10.5) | 86.1 / 11.9<br>(86.4 / 11.9) | 86.1 / 11.9<br>(86.4 / 12.0) | 86.1 / 11.9<br>(86.4 / 11.9) |
| | All (log-uniform) | 66.4 / 23.6<br>(66.4 / 23.5) | 72.7 / 23.1<br>(73.1 / 23.1) | 72.8 / 23.1<br>(73.0 / 23.0) | 72.8 / 23.1<br>(73.0 / 23.0) |
| `mathri_cosf_in_x4` | [-π/2, π/2] | 80.3 / 9.1<br>(80.3 / 9.1) | 89.1 / 10.1<br>(90.5 / 10.3) | 89.1 / 10.1<br>(90.5 / 10.3) | 89.2 / 10.1<br>(90.5 / 10.3) |
| | All (log-uniform) | 131 / 18.9<br>(131 / 18.8) | 150 / 21.8<br>(152 / 22.1) | 150 / 21.8<br>(152 / 22.1) | 149 / 21.9<br>(152 / 22.1) |
| `mathri_cosf_in_x8` | [-π/2, π/2] | 112 / 8.5<br>(112 / 8.5) | 139 / 9.5<br>(139 / 9.5) | 139 / 9.5<br>(139 / 9.5) | 139 / 9.5<br>(139 / 9.5) |
| | All (log-uniform) | 184 / 17.5<br>(184 / 17.6) | 213 / 20.0<br>(213 / 20.1) | 213 / 20.0<br>(213 / 20.0) | 213 / 20.0<br>(213 / 20.0) |
| `mathri_cosf_in_x16` | [-π/2, π/2] | 157 / 8.1<br>(157 / 8.1) | 175 / 9.2<br>(176 / 9.2) | 176 / 9.2<br>(176 / 9.2) | 176 / 9.2<br>(176 / 9.2) |
| | All (log-uniform) | 279 / 15.8<br>(278 / 15.7) | 343 / 19.9<br>(343 / 19.9) | 343 / 19.9<br>(342 / 19.9) | 342 / 19.8<br>(344 / 19.9) |

## Programs

* `p0` runs the reduction modulo π/2 and the two kernels of `mathri_sinf_p0` at the quadrant `k + 1` (`cos x = sin(x + π/2)`).
  * The Cody–Waite shift is `1.5·2^23 + 1` instead of `1.5·2^23`, so that the word of `t` holds `k + 1`.
  * The Payne–Hanek path adds one to its quadrant and drops the sign, since `cos` is even.
  * It needs no branch for tiny inputs, hence a slightly better throughput than `mathri_sinf_p0`.
  * Its proofs (`Mathri/Cos/F32/P0/CW.lean`) reuse those of `sinf`. The new part is the distance from binary32 values to the odd multiples of π/2: half the distance of `2x` (also a grid value) to the odd multiples of π, from the same binade rows.
* `p3` runs, below 2<sup>15</sup>, the Cody–Waite reduction and the odd kernel of `mathri_sinf_p3` around the odd multiples `m = 2j - 1` of π/2 (`Mathri/Cos/F32/CW.lean`): `j = round(x/π + 1/2)` from `fma(x, 1/π, 1/2) + 1.5·2^23`, then `m = fma(j, 2, -1)` and the constants of `sinf` halved, so that `cos x = (-1)^j sin(x - m·π/2)`. That is two more operations than `sinf`, about 1 ns of latency for the same throughput, and the same errors. Below 1 the first Cody–Waite step may round, but then `m = ±1` and the reduced argument is above 1/2, so its error is relative.
  Above 2<sup>15</sup> it takes a Payne–Hanek path (`Mathri/Cos/F32/PH.lean`), with the tables of `mathri_sinf_p3`. Its word `G` gets `2^63` added instead of `2^62`, so that the top bit is the parity of `j = ⌊|x|/π⌋ + 1` and the low 63 bits, less `2^62`, give `|x| - (2j - 1)·π/2`; the result is flipped by that bit alone, since `cos` is even. Its distance check takes the binade rows of `2x` through 2<sup>128</sup>, at half their distance.
  Its shell is that of `mathri_sinf_p3`: one test on the word of `|x|` for the common path (`Mathri/Cos/F32/WordFn.lean`).
* `p12` is the program of `p3` with the odd kernel of degree 5 of `mathri_sinf_p12` (exhaustively 2284 ulp at most).
* `cr` is the program of `mathri_sinf_cr` at the table entry `K + 64` (`Mathri/Cos/F32/CR/Fn.lean`). It returns `1` below 2<sup>-12</sup> and has its own exception list.

## Correct rounding

`mathri_cosf_cr` rests on `Mathri.TMD.cosf_tmd` in [`Mathri/Cos/F32/CR/TMD.lean`](../Mathri/Cos/F32/CR/TMD.lean). Its 52 hard inputs, and the margin around every other input, were decided for all binary32 inputs with MPFR by [`tools/tmd_cosf.c`](../tools/tmd_cosf.c).

The axiom is also proved, in the optional target `MathriTMD`, as `sinf_tmd` is ([`docs/sinf.md`](sinf.md#correct-rounding)), with the scalars `a = cos μ`, `b = -sin μ` of each block: `Mathri.TMD.cosf_tmd_proved` in [`Mathri/Cos/F32/CR/TMDProof.lean`](../Mathri/Cos/F32/CR/TMDProof.lean), restated as `MathriTMD.cosf_cr`, from the regions of [`Mathri/Cos/F32/CR/Cert/`](../Mathri/Cos/F32/CR/Cert). The default build keeps the axiom, because the proof costs about 3¾ hours of kernel time (39 minutes on 16 cores).

### The row kernel

With FMA, `mathri_cosf_cr` in scalar code and in round-to-nearest runs the [row kernel of `mathri_sinf_cr`](sinf.md#the-row-kernel) for 2<sup>-12</sup> ≤ |x| < 2<sup>10</sup>. The only change is the constant of the reduction, `1.5·2^17 + 1/2`, which moves the row by 32, a quarter of the period. The axioms are those of the former program, which runs for every other input, in the other rounding modes and in the SPMD versions.

On an Intel Xeon at 2.1 GHz (a virtual machine, GCC, `|x| ≤ π/2`, time-stamp counter cycles, the best of several runs), latency / throughput, against the former `cr` program: 33.4 / 8.8 against 38.6 / 11.2.

### The scalar `pN`

With FMA, the scalar `mathri_cosf_p0`, `p3` and `p12` run the programs of [`mathri_sinf_pN`](sinf.md#the-scalar-pn) with 1/2 more in the constant of the reduction. `p3` and `p12` take the inputs below 2<sup>-12</sup> on the same path, and run their former programs from 2<sup>20</sup> up; `p0` runs `Mathri.NoFma.cosfP0` on both. No axiom is used. Over all 2<sup>32</sup> inputs the largest errors are 0.858 (`p0`), 2.28 (`p3`) and 2265 (`p12`) ulps, the last two in the former programs. For `|x| ≤ π/2`, measured as [there](sinf.md#the-scalar-pn):

| Function | before | now |
|---|---|---|
| `mathri_cosf_p0` | 28.3 / 6.99 | 24.2 / 4.47 |
| `mathri_cosf_p3` | 31.4 / 5.02 | 25.1 / 4.29 |
| `mathri_cosf_p12` | 26.8 / 4.62 | 23.6 / 3.96 |

## Without FMA

The former program of `mathri_cosf_cr` uses no FMA. Without its exception it is faithful with no axiom, because every binary32 value is at least 2<sup>-30</sup> from the odd multiples of π/2 (the binade rows of `mathri_cosf_p0`; `Mathri/Cos/F32/CR/Faithful.lean`). Without FMA, `mathri_cosf_cr` keeps its own program, and the scalar `p0` and `p3` run that program without its exception (`mathri_cosf_p0_scalar`, `Mathri.NoFma.cosfP0` in `Mathri/Cos/F32/NoFma.lean`), faithful with no axiom and as fast there: the `p0` rung of the FMA-free ladder runs it in scalar code and the program below in the x4, x8 and x16 versions (`rungAt` in `Mathri.Registry.cosf`). The timings without FMA in parentheses in the table of [Timings](#timings) are those of the scalar program.

Below 2<sup>20</sup>, from 2<sup>-12</sup> up, the scalar `p0` and `p4` now run the cubic of the rows in products and sums instead (`mathri_cosf_p0_row`, [`Mathri/Cos/F32/P0/GenRow.lean`](../Mathri/Cos/F32/P0/GenRow.lean)), as [`sinf` does](sinf.md#without-fma), at most 0.857 ulp over all inputs. Before and now: 29.6 / 7.79 → 27.8 / 5.84 for `|x| ≤ π/2` (the same up to 2<sup>20</sup>) and 29.5 / 17.58 → 27.6 / 16.99 on uniform exponents. The SPMD versions of `p0` keep the former program, as do the M4 cells in parentheses above.

### SPMD without tables

`Mathri.Cos.F32.P0.NoFma.certified` is the `cos` of the SPMD program of [`docs/sinf.md`](sinf.md#spmd-without-tables), faithful in every rounding mode with no axiom (proofs in `Mathri/Cos/F32/P0/NoFma/Spec.lean` and `Mathri/Sin/F32/P0/NoFma/`). It runs the same kernel at the index `i + 64` (`cos x = sin(x + π/2)`, `ncKIR`), so it needs no sign on the Payne–Hanek path, and returns 1 below 2<sup>-12</sup>. No public name runs it any more: `mathri_cosf_p0_scalar` is faster in scalar code and in the SPMD versions. The checks are those of `sinf` (1.0000 ulp at most on every input, in every mode).

On the same Zen 5, as in `docs/sinf.md`:

| Function | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| this program | 14.1 / 3.66 | 18.2 / 1.93 | 20.4 / 0.96 | 24.5 / 0.89 |
| `mathri_cosf_cr` | 8.8 / 2.18 | 16.7 / 1.63 | 21.6 / 1.11 | 26.7 / 1.25 |

### `p4` without FMA

`mathri_cosf_p4` without FMA (`Mathri.Cos.F32.P4.NoFma.Gen`, generated by `tools/synth_sinf_nf.py` --cos) is within 2<sup>4</sup> ulp on every input. Below `|x| = 128` it is a three-constant Cody–Waite reduction with a product and a sum per step, the constants having few enough bits that each product is exact, and the odd degree-9 kernel, all in binary32 (`Mathri/Cos/F32/NoFma/CW.lean`). Larger arguments, NaN and infinities run the FMA-free `mathri_cosf_nofma`, chosen by a test on the word (`Cut.lean`). It is what the x4, x8 and x16 versions of the `p4` names run without FMA; the scalar function runs `mathri_cosf_p0_row`, whose latency is lower. Outside round-to-nearest it returns `mathri_cosf_p0_any` (theorem `Mathri.Registry.cosf_p4_nf_any`).

## CellPoly

A second program, `mathri_cellpoly_cosf` in [`tools/cellpoly/generated/cosf.c`](../tools/cellpoly/generated/cosf.c) (the generator in `tools/cellpoly/src/funcs/trig.rs`, see [cellpoly.md](cellpoly.md)), is correctly rounded in all six rounding modes with no rounding-mode guard and no accurate path. It is the program of the CellPoly `sinf` ([sinf.md](sinf.md#cellpoly)) on `cos x = ±sin(π(a/π + 1/2 - N))`: the same reductions with the shift by 1/2 folded into the Cody–Waite constant and the Payne–Hanek index, the same even polynomial of degree 14 by Estrin's scheme (its own coefficients, within `2^-49.8` of `sin(πu)/u`), the sign from the parity of `N` alone. Below 2<sup>-12</sup> it returns `1 - 2^-27` (`1` at `±0`), strictly inside the cell of `cos x`. There it raises inexact, which the current `mathri_cosf_cr` (returning `1` exactly) does not; its other exception flags are those of `mathri_cosf_cr`.

The axiom `Mathri.TMD.cosf_cell` ([`Mathri/Cos/F32/CR/CellPoly/TMD.lean`](../Mathri/Cos/F32/CR/CellPoly/TMD.lean), [`tools/tmd_sinf_cell.c`](../tools/tmd_sinf_cell.c) `cosf 1 48`) has the form of `sinf_cell`, with 296 listed inputs. The kernel is evaluated at them in all six modes (`CertRN` … `CertAW`); 88 signed inputs are exceptions (66 from the generator, 22 hard inputs whose kernel result lies on an end of the cell, added by `tools/gen_sinf_cr.py cosf`). The proof shares the modules of `sinf` (`Mathri/Sin/F32/CR/CellPoly/`, with `cos = true`); [`Mathri/Cos/F32/CR/CellPoly/`](../Mathri/Cos/F32/CR/CellPoly/) holds the axiom, `CosSpec32RM` and the instance. `Gen.spec` holds in every mode under `cosf_cell` alone, and `Mathri.Cos.F32.CR.CellPoly.Inst.cosf_spec` for the dual `mathri_cosf_cr` (`Mathri.F32.dualFn`: the current program in round-to-nearest-even, as for [`sinf`](sinf.md#cellpoly)) under `cosf_tmd` and `cosf_cell`; its SPMD versions run the same dual. On an AMD Ryzen 7 9700X (Zen 5) in round-to-nearest (ns, `tests/bench_table.c`, the minimum of two alternating runs), the current program is the faster scalar function, 7.9 / 1.9 (latency / throughput) against CellPoly's 13.2 / 3.5, and the SPMD versions are close (throughput x4 / x8 / x16: 1.23 / 0.87 / 1.00 against 1.57 / 0.91 / 0.84). The axiom is also proved in `MathriTMD`, as `sinf_cell` is ([sinf.md](sinf.md#cellpoly)): `Mathri.TMD.cosf_cell_proved` in [`Mathri/Cos/F32/CR/CellPoly/TMDProof.lean`](../Mathri/Cos/F32/CR/CellPoly/TMDProof.lean), from the regions of [`Mathri/Cos/F32/CR/CellPoly/Cert/`](../Mathri/Cos/F32/CR/CellPoly/Cert) (about an hour of kernel time on the M4, at most 1.5 GB a module), and `MathriTMD.cosf_cell_cr` restates `Gen.spec` with it.

The exhaustive test `tests/exhaustive_cellpoly.c` (RN, RD, RU, RZ, all 2<sup>32</sup> words) finds no wrong result.

On the M4 (latency / throughput in cycles, `|x| ≤ π/2`, as for `sinf`):

| | RN | RD | RU | RZ |
|---|---|---|---|---|
| CellPoly | 80 / 14 | 80 / 13 | 80 / 13 | 80 / 13 |
| dual | 48 / 11 | 81 / 15 | 80 / 15 | 80 / 15 |
| current `_cr` | 47 / 10 | 176 / 177 | 178 / 178 | 178 / 178 |
| Apple `cosf` | 46 / 20 | 46 / 20 | 46 / 20 | 46 / 20 |

## Interval version

`mathri_cosf_in` returns a strict enclosure `[lo, hi]` of `cos x` (`CosSpec32In`, theorem `Mathri.Cos.cosInFn_spec`, [`Mathri/Cos/F32/IN/Spec.lean`](../Mathri/Cos/F32/IN/Spec.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `cos x` is a binary32, only at `±0`, so `lo` and `hi` are its directed roundings, which `mathri_cosf_cr` returns in the directed rounding modes): the kernel of `mathri_cosf_cr` without its final rounding, in the interval shell of `mathri_sinf_in` ([sinf.md](sinf.md#interval-version)). Below 2<sup>-12</sup>, `cos x` lies strictly between `1 - 2^-24` and `1`, the ends; `±0` gives `[1, 1]`. Its strict axiom `Mathri.TMD.cosf_in_tmd` ([`Mathri/Cos/F32/IN/TMD.lean`](../Mathri/Cos/F32/IN/TMD.lean), `tools/tmd_cosf.c in`) lists 97 positive hard inputs, taken as exceptions for both signs since `cos` is even; 35 of them have `cos x` within the bound of `±1`. `cos x ≠ 0` on a binary32 because π is irrational.

That program runs in round-to-nearest-even. In the other modes `mathri_cosf_in` runs the CellPoly program of `mathri_cosf_cr` ([CellPoly](#cellpoly)) with ends in place of its rounding, so it keeps the interval promise in every mode with no rounding-mode guard (theorem `Mathri.Cos.F32.IN.Inst.spec`, listed in `Mathri.Registry.anyModesIn`; the mode is tested once, `Mathri.F32.dualInFn`; proofs in `Mathri/Sin/F32/IN/Cell*.lean`, shared with `sinf`, under `Mathri.TMD.cosf_cell`). The ends of the kernel's binary64, strictly inside the cell of `cos x`, come from one comparison and two selects (`Mathri.F32.cpTail2IR`); below 2<sup>-12</sup> they are those above.

With FMA, the scalar code runs a faster program (`Mathri.Cos.F32.IN.RowInst`), as [that of `sinf`](sinf.md#interval-version): 38.6 / 12.5 against 46.3 / 15.8. The SPMD versions keep the program above, as the other is slower at x8 and x16.

## Directed rounding modes

`mathri_cosf_p0` and `mathri_cosf_p3` return the hidden work program `mathri_cosf_p0_any` outside round-to-nearest, with no mode switch, as `mathri_sinf_p0` and `_p3` return `mathri_sinf_p0_any` ([sinf.md](sinf.md#directed-rounding-modes); theorems `Mathri.Registry.cosf_p0_any`, `cosf_p3_any` and `Mathri.Cos.F32.P0.GenAny.any`; proofs in `Mathri/Cos/F32/AnyMode/` and `Mathri/Cos/F32/P0/Any*.lean`). `mathri_cosf_p0_any` returns 1 below `2^-12` and reads the table entry `K + 64`. It runs the reduction and the kernel with FMA of `mathri_sinf_p0_any` (one test of the mode for the reduction and the last rounding, [sinf.md](sinf.md#directed-rounding-modes)), and has the FMA-free variant too (theorem `Mathri.Cos.F32.P0.GenAny.noFma_any`), which `mathri_cosf_p0_row`, the scalar `p0` without FMA, returns outside round-to-nearest (theorem `Mathri.Registry.cosf_p0_row_any`). On the M4, in round-down, before the kernel with FMA and `rndBIR`, the scalar functions were 19.7 / 8.2, where the guard's mode switch cost 30.8 / 31.0 (`_p0`) and 30.7 / 30.5 (`_p3`). The x16 versions are slower than with the guard: 62.4 / 3.4 against 47.0 / 2.7. Round-to-nearest is unchanged. The FMA-free `mathri_cosf_p0_scalar`, `p3` and `p4` return the FMA-free `mathri_cosf_p0_any` likewise (`cosf_p0_nf_any`, `cosf_p4_nf_any`).

In round-down, round-up and round-toward-zero, `mathri_cosf_cr` and its SPMD versions return the end of `mathri_cosf_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h). `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive32.c`), and their flags in the same pass.
