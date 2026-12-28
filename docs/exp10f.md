# `mathri_exp10f_*`: binary32 base-10 exponential

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). `_cr` and `_in` have an FMA core with FMA and run the core without FMA in the FMA-free build ([Correct rounding](#correct-rounding)), hence the two timings.

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `__exp10f` | [-π/2, π/2] | 40.9 / 4.0 | 40.9 / 4.0 | 40.9 / 4.0 | 40.9 / 4.0 |
| | All (log-uniform) | 44.5 / 21.8 | 44.5 / 21.9 | 44.5 / 21.9 | 44.5 / 21.9 |
| glibc `exp10f` | [-π/2, π/2] | 37.7 / 4.3 | 37.5 / 4.3 | 37.7 / 4.3 | 37.7 / 4.3 |
| | All (log-uniform) | 41.0 / 24.6 | 41.1 / 24.6 | 41.2 / 24.6 | 41.2 / 24.6 |
| musl `exp10f` | [-π/2, π/2] | 57.3 / 18.9 | 57.3 / 18.8 | 58.0 / 18.9 | 57.4 / 18.8 |
| | All (log-uniform) | 53.7 / 32.0 | 53.9 / 31.8 | 53.9 / 31.8 | 53.8 / 31.9 |
| LLVM-libc `exp10f` | [-π/2, π/2] | 44.1 / 11.1 | 44.1 / 11.1 | 44.1 / 11.1 | 44.1 / 11.1 |
| | All (log-uniform) | 37.2 / 30.9 | 33.8 / 27.9 | 34.2 / 28.2 | 33.6 / 28.0 |
| CORE-MATH `exp10f` | [-π/2, π/2] | 40.6 / 8.3 | 40.6 / 8.2 | 40.6 / 8.3 | 40.6 / 8.3 |
| | All (log-uniform) | 36.0 / 23.3 | 36.2 / 23.0 | 36.0 / 23.1 | 36.1 / 23.0 |
| Cephes `exp10f` | [-π/2, π/2] | 85.4 / 28.6 | 85.3 / 27.6 | 85.4 / 28.6 | 85.3 / 28.6 |
| | All (log-uniform) | 51.5 / 25.6 | 50.9 / 24.7 | 51.3 / 25.3 | 51.2 / 25.2 |
| Metallic `exp10f` | [-π/2, π/2] | 50.7 / 11.0 | 50.1 / 11.0 | 50.2 / 11.0 | 50.2 / 11.0 |
| | All (log-uniform) | 45.4 / 19.8 | 45.2 / 19.8 | 45.2 / 19.9 | 45.1 / 19.9 |
| pxfm `f_exp10f` | [-π/2, π/2] | 38.9 / 6.5 | 38.9 / 6.5 | 38.9 / 6.5 | 38.9 / 6.5 |
| | All (log-uniform) | 40.7 / 21.4 | 40.6 / 21.4 | 40.6 / 21.4 | 40.6 / 21.5 |
| `mathri_exp10f_cr` | [-π/2, π/2] | 33.7 / 5.1<br>(52.4 / 6.5) | 33.8 / 5.1<br>(52.4 / 6.5) | 33.8 / 5.1<br>(52.4 / 6.5) | 33.8 / 5.1<br>(52.4 / 6.5) |
| | All (log-uniform) | 30.5 / 8.7<br>(32.4 / 23.2) | 30.2 / 9.5<br>(33.5 / 24.8) | 30.1 / 9.5<br>(33.6 / 24.7) | 30.1 / 9.5<br>(33.5 / 24.7) |
| `mathri_exp10f_cr_scalar` | [-π/2, π/2] | —<br>(52.4 / 6.5) | —<br>(52.4 / 6.5) | —<br>(52.4 / 6.5) | —<br>(52.4 / 6.5) |
| | All (log-uniform) | —<br>(33.2 / 9.1) | —<br>(33.1 / 8.4) | —<br>(33.1 / 8.4) | —<br>(33.1 / 8.4) |
| `mathri_exp10f_cr_x4` | [-π/2, π/2] | 43.3 / 3.6<br>(60.8 / 5.4) | 43.4 / 3.6<br>(60.8 / 5.4) | 43.3 / 3.6<br>(60.8 / 5.4) | 43.3 / 3.6<br>(61.0 / 5.4) |
| | All (log-uniform) | 71.5 / 11.5<br>(64.3 / 10.4) | 71.3 / 11.5<br>(64.3 / 10.5) | 71.6 / 11.3<br>(64.2 / 10.5) | 71.4 / 11.4<br>(64.4 / 10.4) |
| `mathri_exp10f_cr_x8` | [-π/2, π/2] | 68.4 / 3.5<br>(91.0 / 5.3) | 68.4 / 3.6<br>(90.8 / 5.3) | 68.5 / 3.6<br>(90.7 / 5.3) | 68.3 / 3.6<br>(90.8 / 5.3) |
| | All (log-uniform) | 122 / 10.7<br>(95.6 / 7.6) | 122 / 10.7<br>(95.6 / 7.8) | 122 / 10.9<br>(95.8 / 7.8) | 122 / 10.8<br>(95.7 / 7.8) |
| `mathri_exp10f_cr_x16` | [-π/2, π/2] | 80.5 / 3.6<br>(114 / 5.3) | 80.5 / 3.6<br>(113 / 5.4) | 80.8 / 3.6<br>(113 / 5.4) | 80.3 / 3.6<br>(113 / 5.4) |
| | All (log-uniform) | 190 / 10.6<br>(144 / 7.3) | 191 / 10.7<br>(144 / 7.3) | 191 / 10.6<br>(144 / 7.2) | 190 / 10.7<br>(144 / 7.2) |
| `mathri_exp10f_cr_cp_x4` | [-π/2, π/2] | 50.8 / 4.6<br>(—) | 50.8 / 4.6<br>(—) | 50.8 / 4.6<br>(—) | 50.8 / 4.6<br>(—) |
| | All (log-uniform) | 61.3 / 10.3<br>(—) | 59.9 / 10.4<br>(—) | 60.1 / 10.4<br>(—) | 59.7 / 10.5<br>(—) |
| `mathri_exp10f_cr_cp_x8` | [-π/2, π/2] | 76.3 / 4.6<br>(—) | 76.6 / 4.7<br>(—) | 76.3 / 4.7<br>(—) | 76.3 / 4.7<br>(—) |
| | All (log-uniform) | 91.9 / 7.2<br>(—) | 92.1 / 7.3<br>(—) | 92.2 / 7.3<br>(—) | 92.2 / 7.3<br>(—) |
| `mathri_exp10f_cr_cp_x16` | [-π/2, π/2] | 95.9 / 4.5<br>(—) | 97.2 / 4.5<br>(—) | 97.0 / 4.5<br>(—) | 96.7 / 4.5<br>(—) |
| | All (log-uniform) | 138 / 6.7<br>(—) | 138 / 6.6<br>(—) | 138 / 6.7<br>(—) | 138 / 6.7<br>(—) |
| `mathri_exp10f_p0` | [-π/2, π/2] | 36.2 / 5.0<br>(—) | 40.0 / 8.0<br>(—) | 40.0 / 8.0<br>(—) | 40.1 / 8.0<br>(—) |
| | All (log-uniform) | 38.9 / 23.5<br>(—) | 34.7 / 27.4<br>(—) | 34.7 / 27.4<br>(—) | 34.7 / 27.4<br>(—) |
| `mathri_exp10f_p0_scalar` | [-π/2, π/2] | 36.5 / 5.0<br>(—) | 40.0 / 8.0<br>(—) | 40.0 / 8.0<br>(—) | 40.0 / 8.0<br>(—) |
| | All (log-uniform) | 31.6 / 8.3<br>(—) | 34.7 / 27.4<br>(—) | 34.8 / 27.4<br>(—) | 34.7 / 27.4<br>(—) |
| `mathri_exp10f_p0_x4` | [-π/2, π/2] | 41.1 / 2.4<br>(—) | 52.5 / 5.2<br>(—) | 52.4 / 5.2<br>(—) | 52.2 / 5.2<br>(—) |
| | All (log-uniform) | 55.6 / 6.8<br>(—) | 59.3 / 12.1<br>(—) | 59.2 / 12.1<br>(—) | 59.3 / 12.1<br>(—) |
| `mathri_exp10f_p0_x8` | [-π/2, π/2] | 64.3 / 2.4<br>(—) | 94.4 / 5.3<br>(—) | 94.4 / 5.3<br>(—) | 94.4 / 5.3<br>(—) |
| | All (log-uniform) | 80.2 / 4.1<br>(—) | 107 / 8.3<br>(—) | 107 / 8.3<br>(—) | 107 / 8.4<br>(—) |
| `mathri_exp10f_p0_x16` | [-π/2, π/2] | 68.6 / 2.4<br>(—) | 119 / 5.4<br>(—) | 119 / 5.4<br>(—) | 119 / 5.4<br>(—) |
| | All (log-uniform) | 84.8 / 3.5<br>(—) | 143 / 7.0<br>(—) | 143 / 7.0<br>(—) | 144 / 7.0<br>(—) |
| `mathri_exp10f_p6` | [-π/2, π/2] | —<br>(43.2 / 5.0) | —<br>(52.8 / 9.0) | —<br>(52.7 / 9.0) | —<br>(53.0 / 9.0) |
| | All (log-uniform) | —<br>(42.4 / 23.1) | —<br>(36.1 / 27.5) | —<br>(36.1 / 27.6) | —<br>(36.1 / 27.5) |
| `mathri_exp10f_p6_scalar` | [-π/2, π/2] | —<br>(42.7 / 5.2) | —<br>(52.5 / 8.0) | —<br>(52.5 / 8.0) | —<br>(52.5 / 8.0) |
| | All (log-uniform) | —<br>(32.5 / 9.3) | —<br>(36.1 / 12.0) | —<br>(36.2 / 12.0) | —<br>(36.1 / 11.9) |
| `mathri_exp10f_p6_x4` | [-π/2, π/2] | —<br>(44.3 / 1.7) | —<br>(61.6 / 6.0) | —<br>(61.6 / 6.0) | —<br>(61.6 / 6.0) |
| | All (log-uniform) | —<br>(49.1 / 6.3) | —<br>(63.9 / 12.4) | —<br>(64.0 / 12.3) | —<br>(63.9 / 12.3) |
| `mathri_exp10f_p6_x8` | [-π/2, π/2] | —<br>(66.8 / 2.2) | —<br>(108 / 6.5) | —<br>(108 / 6.5) | —<br>(108 / 6.5) |
| | All (log-uniform) | —<br>(71.6 / 3.4) | —<br>(111 / 8.8) | —<br>(111 / 8.8) | —<br>(111 / 8.8) |
| `mathri_exp10f_p6_x16` | [-π/2, π/2] | —<br>(70.6 / 2.0) | —<br>(133 / 6.4) | —<br>(133 / 6.4) | —<br>(133 / 6.4) |
| | All (log-uniform) | —<br>(81.6 / 3.0) | —<br>(161 / 8.3) | —<br>(161 / 8.9) | —<br>(161 / 8.5) |
| `mathri_exp10f_p7` | [-π/2, π/2] | 28.7 / 4.0<br>(—) | 40.1 / 8.0<br>(—) | 40.0 / 8.0<br>(—) | 40.0 / 8.0<br>(—) |
| | All (log-uniform) | 35.4 / 22.9<br>(—) | 34.7 / 27.3<br>(—) | 34.6 / 27.3<br>(—) | 34.7 / 27.4<br>(—) |
| `mathri_exp10f_p7_scalar` | [-π/2, π/2] | 29.1 / 5.0<br>(—) | 40.0 / 8.0<br>(—) | 40.0 / 8.0<br>(—) | 40.0 / 8.0<br>(—) |
| | All (log-uniform) | 30.4 / 9.2<br>(—) | 34.8 / 27.3<br>(—) | 34.7 / 27.3<br>(—) | 34.7 / 27.4<br>(—) |
| `mathri_exp10f_p7_x4` | [-π/2, π/2] | 29.5 / 1.3<br>(—) | 52.3 / 5.2<br>(—) | 52.5 / 5.2<br>(—) | 52.1 / 5.2<br>(—) |
| | All (log-uniform) | 40.3 / 6.0<br>(—) | 59.4 / 12.2<br>(—) | 59.4 / 12.2<br>(—) | 59.4 / 12.1<br>(—) |
| `mathri_exp10f_p7_x8` | [-π/2, π/2] | 51.7 / 1.9<br>(—) | 93.7 / 5.4<br>(—) | 93.5 / 5.4<br>(—) | 93.4 / 5.4<br>(—) |
| | All (log-uniform) | 59.3 / 2.9<br>(—) | 107 / 8.5<br>(—) | 107 / 8.5<br>(—) | 107 / 8.5<br>(—) |
| `mathri_exp10f_p7_x16` | [-π/2, π/2] | 54.0 / 1.6<br>(—) | 119 / 5.4<br>(—) | 118 / 5.4<br>(—) | 119 / 5.4<br>(—) |
| | All (log-uniform) | 69.4 / 2.4<br>(—) | 145 / 7.1<br>(—) | 144 / 7.1<br>(—) | 145 / 7.1<br>(—) |
| `mathri_exp10f_p16` | [-π/2, π/2] | 23.6 / 4.0<br>(33.5 / 5.0) | 40.0 / 8.0<br>(53.0 / 9.0) | 40.0 / 8.0<br>(52.6 / 9.0) | 40.0 / 8.0<br>(53.0 / 9.0) |
| | All (log-uniform) | 32.5 / 22.6<br>(37.5 / 22.8) | 34.7 / 27.4<br>(36.2 / 27.5) | 34.6 / 27.3<br>(36.1 / 27.5) | 34.7 / 27.4<br>(36.2 / 27.4) |
| `mathri_exp10f_p16_scalar` | [-π/2, π/2] | 23.7 / 4.0<br>(33.1 / 5.0) | 40.0 / 8.0<br>(52.5 / 8.0) | 40.1 / 8.0<br>(52.5 / 8.0) | 40.0 / 8.0<br>(52.5 / 8.0) |
| | All (log-uniform) | 29.9 / 9.1<br>(30.9 / 9.3) | 34.7 / 27.4<br>(36.1 / 12.0) | 34.7 / 27.3<br>(36.1 / 12.0) | 34.7 / 27.4<br>(36.1 / 12.0) |
| `mathri_exp10f_p16_x4` | [-π/2, π/2] | 23.2 / 1.3<br>(34.3 / 1.4) | 52.3 / 5.2<br>(61.6 / 6.0) | 52.3 / 5.2<br>(61.6 / 6.0) | 52.5 / 5.2<br>(61.6 / 6.0) |
| | All (log-uniform) | 35.4 / 5.9<br>(42.8 / 6.2) | 59.3 / 12.1<br>(63.9 / 12.4) | 59.3 / 12.1<br>(63.9 / 12.3) | 59.3 / 12.1<br>(64.2 / 12.3) |
| `mathri_exp10f_p16_x8` | [-π/2, π/2] | 44.7 / 1.8<br>(55.4 / 1.9) | 93.4 / 5.4<br>(108 / 6.5) | 93.6 / 5.4<br>(108 / 6.5) | 93.6 / 5.4<br>(108 / 6.5) |
| | All (log-uniform) | 53.3 / 2.7<br>(58.4 / 3.1) | 107 / 8.6<br>(111 / 8.8) | 107 / 8.5<br>(111 / 8.8) | 107 / 8.5<br>(111 / 8.8) |
| `mathri_exp10f_p16_x16` | [-π/2, π/2] | 46.8 / 1.4<br>(59.7 / 1.6) | 122 / 5.5<br>(133 / 6.4) | 123 / 5.5<br>(133 / 6.3) | 123 / 5.5<br>(133 / 6.4) |
| | All (log-uniform) | 56.7 / 2.3<br>(75.1 / 2.5) | 147 / 7.1<br>(161 / 8.9) | 146 / 7.1<br>(160 / 8.8) | 146 / 7.2<br>(161 / 8.8) |
| `mathri_exp10f_p20` | [-π/2, π/2] | 19.9 / 4.0<br>(21.9 / 4.0) | 40.0 / 8.0<br>(53.0 / 9.0) | 40.0 / 8.0<br>(53.0 / 9.0) | 40.0 / 8.0<br>(52.9 / 9.0) |
| | All (log-uniform) | 30.6 / 22.7<br>(29.6 / 20.9) | 34.7 / 27.3<br>(36.1 / 27.5) | 34.7 / 27.3<br>(36.2 / 27.6) | 34.7 / 27.3<br>(36.2 / 27.5) |
| `mathri_exp10f_p20_scalar` | [-π/2, π/2] | 20.2 / 4.0<br>(21.4 / 4.0) | 40.0 / 8.0<br>(52.5 / 8.0) | 40.0 / 8.0<br>(52.5 / 8.0) | 40.0 / 8.0<br>(52.5 / 8.0) |
| | All (log-uniform) | 29.1 / 9.1<br>(29.3 / 9.1) | 34.7 / 27.4<br>(36.1 / 12.0) | 34.8 / 27.4<br>(36.1 / 12.0) | 34.7 / 27.4<br>(36.1 / 12.0) |
| `mathri_exp10f_p20_x4` | [-π/2, π/2] | 12.2 / 1.3<br>(14.5 / 1.3) | 52.4 / 5.2<br>(61.6 / 6.0) | 52.4 / 5.2<br>(61.6 / 6.0) | 52.4 / 5.2<br>(61.6 / 6.0) |
| | All (log-uniform) | 25.7 / 5.1<br>(27.2 / 5.0) | 59.2 / 12.1<br>(63.8 / 12.4) | 59.4 / 12.1<br>(63.8 / 12.3) | 59.3 / 12.1<br>(63.8 / 12.4) |
| `mathri_exp10f_p20_x8` | [-π/2, π/2] | 37.5 / 1.8<br>(28.4 / 1.9) | 93.5 / 5.4<br>(108 / 6.5) | 93.6 / 5.4<br>(108 / 6.5) | 93.5 / 5.4<br>(108 / 6.5) |
| | All (log-uniform) | 42.3 / 2.3<br>(36.2 / 2.4) | 107 / 8.5<br>(111 / 8.8) | 107 / 8.5<br>(111 / 8.8) | 107 / 8.6<br>(111 / 8.8) |
| `mathri_exp10f_p20_x16` | [-π/2, π/2] | 34.9 / 1.2<br>(34.8 / 1.4) | 119 / 5.4<br>(136 / 6.5) | 119 / 5.4<br>(136 / 6.5) | 119 / 5.4<br>(136 / 6.5) |
| | All (log-uniform) | 50.8 / 2.0<br>(62.3 / 2.2) | 145 / 7.1<br>(163 / 8.4) | 143 / 7.1<br>(163 / 8.5) | 145 / 7.0<br>(163 / 8.3) |
| `mathri_exp10f_in` | [-π/2, π/2] | 55.1 / 7.3<br>(66.4 / 8.2) | 55.1 / 7.3<br>(66.5 / 8.2) | 55.1 / 7.3<br>(66.5 / 8.2) | 55.1 / 7.3<br>(66.2 / 8.2) |
| | All (log-uniform) | 32.8 / 24.7<br>(32.9 / 24.2) | 32.7 / 24.3<br>(34.0 / 24.3) | 32.7 / 24.3<br>(33.9 / 24.2) | 32.7 / 24.4<br>(33.9 / 24.2) |
| `mathri_exp10f_in_x4` | [-π/2, π/2] | 60.5 / 5.7<br>(71.3 / 6.7) | 60.5 / 5.7<br>(71.0 / 6.7) | 60.6 / 5.6<br>(71.1 / 6.7) | 60.7 / 5.7<br>(71.0 / 6.7) |
| | All (log-uniform) | 61.9 / 12.2<br>(66.7 / 12.3) | 61.4 / 12.1<br>(66.7 / 12.3) | 61.6 / 12.2<br>(66.7 / 12.3) | 61.2 / 12.2<br>(66.5 / 12.3) |
| `mathri_exp10f_in_x8` | [-π/2, π/2] | 88.5 / 5.8<br>(102 / 6.6) | 87.6 / 5.7<br>(101 / 6.6) | 87.6 / 5.8<br>(101 / 6.6) | 88.4 / 5.8<br>(101 / 6.6) |
| | All (log-uniform) | 94.3 / 8.3<br>(99.3 / 8.6) | 93.8 / 8.4<br>(99.5 / 8.7) | 93.2 / 8.5<br>(99.3 / 8.7) | 94.0 / 8.5<br>(99.1 / 8.8) |
| `mathri_exp10f_in_x16` | [-π/2, π/2] | 120 / 6.1<br>(133 / 6.8) | 120 / 5.8<br>(131 / 6.8) | 120 / 5.9<br>(131 / 6.8) | 120 / 5.9<br>(131 / 6.7) |
| | All (log-uniform) | 175 / 9.1<br>(176 / 9.6) | 173 / 8.9<br>(177 / 9.5) | 174 / 8.9<br>(176 / 9.5) | 174 / 9.1<br>(178 / 9.5) |

## Programs

The inputs outside the fast path whose result is trivial, tiny and huge `x`, take a [second fast path](optimizing.md#inputs-of-every-magnitude) with no unpredictable branch, in front of the slow one (`Mathri/Exp10/F32/Quick.lean`, `QuickInst.lean`; scalar code only).

The `p0` programs (`Mathri.Exp10.F32.P0.Gen`) evaluate `10^x` as `2^(x·log2 10)` in binary64 and round once to binary32 (`Mathri/Exp10/F32/Fn.lean`): the binary32 `exp`'s programs ([expf.md](expf.md#programs)) with `log2 10` in place of `1/log 2`, and the binary32 `exp2`'s core ([exp2f.md](exp2f.md)) with its table and coefficients:

    t  = x·IH                                         exact: IH has 29 significant bits
    s  = t + 1.5·2^46;  k = round(64t)                s - 1.5·2^46 = k/64
    r  = (t - (s - 1.5·2^46)) + x·IL                  the first term exact, |r| ≤ 1/63
    te = T[k mod 64]·2^⌊k/64⌋;  y = te + te·q(r)      the core of exp2f

`IH + IL` is log2 10: `IH = 0x1.a934f09p1` rounded to 27 fractional bits, `IL` the binary64 value nearest to the rest, so `IH + IL` is within 2<sup>-80</sup> of log2 10. Both come from [`tools/synth_exp10f.py`](../tools/synth_exp10f.py) and are checked by the kernel against both ends of the 128-bit enclosures of log 10 and log 2 (`E10RedInst` in `Mathri/Exp10/F32/Red.lean`; `log 10` is `3·log 2 + log(5/4)` from FloatLib's series, `Mathri.Exp10.ln10_mem`). With `|x| ≤ 46`, `r` is within 2<sup>-56</sup> of `x·log2 10 - k/64` in every rounding mode (`e10RedM`), and the core's bound gives `|y - 10^x| ≤ 2^-45·10^x` in any mode (`e10KerFmaM_spec`, `e10KerM_spec`).

The ends of the range are irrational, and the program tests `x` against the binary32 values around them: `x ≥ 0x1.344136p5` (the least binary32 above 128·log10 2) and `+∞` give `+∞`; `x ≤ -0x1.693c6cp5` (the greatest binary32 below −150·log10 2) and `-∞` give `+0`; NaN gives NaN.

So the program is faithful with no axiom, in every rounding mode and with no mode switch: the last rounding is `Mathri.F32.rndBIR`, as in `mathri_expf_p0` ([expf.md](expf.md#directed-rounding-modes)). They serve no name of their own. With FMA `mathri_exp10f_p0` … `_p6` run the program [below](#p0-with-fma); without FMA `mathri_exp10f_cr`, with its fast path, is faster in every mode, so `mathri_exp10f_p0` … `_p5` and their SPMD versions run `cr`, and `p7` and above run the programs of [`p7` and `p16`](#p7-and-p16) (`Mathri.Registry.exp10f`). With FMA the core runs `exp2f_p0`'s FMA steps (theorems `Mathri.Exp10.F32.P0.Gen.certified` and `.any`); the FMA-free variant runs the core of `exp2f`'s other programs (`.noFma`, `.noFma_any`), each proved on its own. The exhaustive test (every word, in round-to-nearest, down, up and toward zero) finds at most 0.5000 ulp, against the exact `10^x`: the result is always one of the two binary32 values around it.

## `p0` with FMA

`mathri_exp10f_p0` with FMA is the kernel of the scalar `mathri_exp10f_cr` ([exptab.md](exptab.md)), its table of 2<sup>j/256</sup> and its reduction, with a quadratic in place of the quartic, for `|x| < 45.125` (`Mathri.FastM.tail2F` in [`Mathri/Exp2/F32/P0/Tail2.lean`](../Mathri/Exp2/F32/P0/Tail2.lean); `Mathri.Exp10.F32.P0.GenTab`):

    y = fma(te·r, fma(r, C2, C1), te)                  te = 2^(k/256),  C1 = log b,  C2 = (log b)²/2

It is within 2<sup>-26</sup> relatively, half of what a faithful rounding to binary32 allows, with no axiom in round-to-nearest. That one test passes every input whose result is not 0, and some beyond `+∞`: the conversion to binary32 rounds to a subnormal number, or to `+∞`, by itself (`Mathri.FastM.p0_rnd` in [`Mathri/Exp2/F32/P0/FastAll.lean`](../Mathri/Exp2/F32/P0/FastAll.lean)). The table index comes from `x + 2^-24`, so that no subnormal `x` reaches the FMA, where it would cost a hundred cycles or more on x86-64; the reduced argument is of `x` itself (`Mathri/Exp10/F32/NearTab.lean`). The inputs beyond, NaN and the infinities run the program of [Programs](#programs), in the SPMD versions as a call with vector code of its own. Outside round-to-nearest the name runs `mathri_exp10f_p0_dir`, as the other `_pN` do (`Mathri.Registry.exp10f_p0_any`). The [timings](#timings) above are older than it is. On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 120 runs, before and after:

| | x1 | x4 | x8 | x16 |
|---|---|---|---|---|
| `exp10f_p0` (before: `cr`), before | 10.43 / 2.11 | 12.87 / 1.09 | 16.25 / 0.91 | 22.88 / 0.85 |
| `exp10f_p0` (before: `cr`), now | 9.51 / 1.92 | 11.16 / 0.84 | 15.29 / 0.74 | 20.27 / 0.74 |

## `p7` and `p16`

`mathri_exp10f_p7` and `mathri_exp10f_p16` are `mathri_expf_p6` and `_p16` ([expf.md](expf.md#p6-and-p16-in-binary32)) with the constants of base 10 (`Mathri/Exp10/F32/PnFn.lean`), and `mathri_exp10f_p0` where `|x| ≥ 37.5`:

    t = fma(x, L2T, 1.5·2^23);  n = t - 1.5·2^23     L2T ≈ log2 10: n = round(x·log2 10)
    r = fma(n, -LG2H, x)                             exact; one term of log10 2
    p = fma(r, fma(r, fma(r, fma(r, c4, c3), c2), c1), 1)   p7: degree 4, Horner's scheme
    p = fma(r, fma(r, c2, c1), 1)                            p16: degree 2
    y = p·2^n                                        exact: a normal result

`r` is within `125·|LG2H - log10 2| < 1.8·10^-6` of `x - n·log10 2` (`e10pFastL_spec` in `Mathri/Exp10/F32/PnRed.lean`), which costs `1/240000` (about 70·2<sup>-24</sup>) relatively, and `|r| ≤ 0.15052`. Both kernels keep the constant term `1`, so `10^0 = 1` exactly, and are a relative minimax fit by [`tools/synth_exp10f_pn.py`](../tools/synth_exp10f_pn.py), which also writes their certificates (`Mathri/Exp10/F32/P7/Cert.lean`, `Mathri/Exp10/F32/P16/Cert.lean`): with the rounding of each step (`e10pKL_rel` in `Mathri/Exp10/F32/PnPoly.lean`, for coefficients up to 3), degree 4 is within 56.36·2<sup>-24</sup> of 10<sup>r</sup>, degree 2 within 39534·2<sup>-24</sup>. With the reduction, the fast paths are within 2<sup>7</sup> and 2<sup>16</sup> ulp of 10<sup>x</sup>: `p7` and `p16` (`Mathri.Exp10.e10pLFn_spec`; theorems `Mathri.Exp10.F32.P7.Gen.p7`, `Mathri.Exp10.F32.P16.Gen.p16`). The exhaustive test finds at most 104.5 and 27584.5 ulp in round-to-nearest, with the SPMD versions identical lane by lane.

Without FMA (`Mathri/Exp10/F32/NoFma/`; `Mathri.Exp10.F32.P6.NoFma.certified`, `Mathri.Exp10.F32.P16.NoFma.certified`) the reduction takes two terms of `log10 2` and Horner's scheme a rounded product and a rounded sum per step:

    t = x·L2T + 1.5·2^23;  n = t - 1.5·2^23          the product rounded: n may be one off
    r = (x - n·LG2H) - n·LG2L                        LG2H = 0x1.344p-2: n·LG2H and x - n·LG2H exact

`LG2H` has 11 significant bits, so `n·LG2H` is exact for `|n| ≤ 125` and `x - n·LG2H` too; `r` is within 2<sup>-26</sup> of `x - n·log10 2` (`e10pRedN_spec`), which costs 2<sup>-24</sup> relatively. The rounded kernel is bounded by `e10pKNL_rel`: degree 4 within 59.32·2<sup>-24</sup> of 10<sup>r</sup>, so the FMA-free degree-4 program is `p6` (`Mathri/Exp10/F32/P6/NoFma/Cert.lean`), degree 2 within 39534·2<sup>-24</sup> (`p16`). The exhaustive test finds at most 43.0 and 27527 ulp in round-to-nearest. The FMA-free ladder runs `cr` for `p0` … `p5`, `p6` for `p6` … `p15`.

Outside round-to-nearest all four run `mathri_exp10f_p0_dir` (`Mathri.Exp10.F32.P0.GenDir`, with FMA or without), with no rounding-mode guard (`MATHRI_RM_ALT`; `Mathri.Registry.exp10f_p7_any`, `exp10f_p16_any` in `altModes32`, `exp10f_p6nf_any`, `exp10f_p16nf_any` in `altModes32NoFma`). That program is `mathri_exp10f_cr` inside the family's ends, the shell of the `p0` programs (`Mathri.Exp2.e2FnGC` in `Mathri/Exp2/F32/AnyMode/CREnds.lean`), with one test in front for the inputs far from the ends:

Without FMA the scalar `p16` and `p20` run `mathri_exp10f_p0_dir_scalar` there instead, the same function with the ends chosen by selects after `cr`'s slow path ([`GenDirScalar.lean`](../Mathri/Exp10/F32/P0/GenDirScalar.lean)), on `exp10f_cell`.

    |x| < 37.5:    cr(x) in the caller's mode
    x finite:      x ≥ 0x1.344136p5 → +∞,  x < -0x1.693c6ap5 → +0,  otherwise cr(x)
    x non-finite:  +∞ → +∞, -∞ → +0, NaN → NaN

`cr`'s program is printed once, as a function of its own that both branches call.

`cr` alone cannot be the fallback: correctly rounded in a directed mode, it gives `MAX` for an overflow in round-down and toward zero and the least subnormal for an underflow in round-up, where the family promises `+∞` and `+0`. Between the thresholds `10^x` is at most `MAX`, so its rounding in any direction is finite and within one ulp (`Mathri.Exp2.isRound_err_ulp`), and the shell keeps `p0`'s promise in every mode (`Mathri.Exp10.e10Dir_spec`, theorems `Mathri.Exp10.F32.P0.GenDir.any` and `.noFma_any`), on `cr`'s axiom `Mathri.TMD.exp10f_cell`. It is faster than `mathri_exp10f_p0` in every directed mode.

## `p20` in binary32 (Schraudolph's trick)

`mathri_exp10f_p20` reads `10^x` off the word of a binary32 (Schraudolph's trick, `Mathri/Exp10/F32/P20/Fn.lean`): the word of a float is `2^23·(E + φ)`, and `2^(E - 127)·(1 + φ)` is within a few percent of `2^(E + φ - 127)`. Where `|x| < 37.5` it is

    t = fma(x, a, 1.5·2^23)             the word of t ends in N = round(x·a), a = RN(256·log2 10)
    y = ofBits((bits(t) << 15) + 0x3f7a8000)       the word N·2^15 + 0x3f7a8000: 2^(N/256 - 11/256) in the linear interpolation

and `mathri_exp10f_p0` elsewhere. There is no polynomial, no reduction and no scaling by a power of two. The word `N·2^15 + 0x3f7a8000` is within a factor `15/16 … 17/16` of `2^(x·log2 10)` whenever `|N/256 - x·log2 10| ≤ 1/128` (`Mathri.Real.sch_ratio` in `Mathri/Real/Schraudolph.lean`, the shift by `-11/256` centres the chord's error; `Mathri.Exp2.e2sWord_spec` reads it off the word), so `y` is within `2^20` ulp with no axiom (the largest error over all 2<sup>32</sup> words is about 2<sup>18.6</sup> ulp). Without FMA the sum is `RN(x·a) + 1.5·2^23` (the product error is far inside the slack), the same bound. Outside round-to-nearest the name returns `mathri_exp10f_p0_dir` (`altModes32`, theorem `exp10f_p20_any`).

## Correct rounding

With FMA, the scalar `mathri_exp10f_cr` runs a kernel on a larger table for `2^-8 ≤ |x| < 37.9` (but the inputs of at most four significant bits), in every rounding mode: [exptab.md](exptab.md), `Mathri.Exp10.F32.CR.GenTab`. For every other input, and in the SPMD versions, it runs the program of this section, which is also the certified `mathri_exp10f_cr_cp`. The [timings](#timings) above are older than the table.

`mathri_exp10f_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_expf_cr` ([expf.md](expf.md#correct-rounding), [cellpoly.md](cellpoly.md)): a polynomial fitted so that the binary64 result lies in the rounding cell of `10^x` (on the 25-bit grid `Mathri.F32.g25`), which rounds as `10^x` does in every mode. It is generated by `mathri-cellpoly exp10f --deg 5` ([`tools/cellpoly/src/funcs/exp10.rs`](../tools/cellpoly/src/funcs/exp10.rs); its program, [`tools/cellpoly/generated/exp10f.c`](../tools/cellpoly/generated/exp10f.c)), and the Lean module by [`tools/gen_exp10f_cr.py`](../tools/gen_exp10f_cr.py):

    |x| < 2^-27:                 (float)(1 + x)
    x ≥ 0x1.344136p5, x ≤ -0x1.693c6cp5:  (float)2^200, (float)2^-200 in the caller's mode
    x listed:                    (float)z, z in the cell of 10^x     one input and the integers 1 … 10
    otherwise:                   the reduction above in the caller's mode,
                                 y = te + te·q, q = r·(C1 + … + C5·r^4)

The integers `1 … 10`, where `10^x` is a binary32, are among the listed inputs, with `z = 10^x` exactly, so the result is exact and raises no flag. The one other listed input is `0x417d7f60` (x ≈ 15.84), where the kernel's result lands exactly on a binary32 midpoint in round-to-nearest: ties-to-even happens to round it right, but `Mathri.Exp.efCPInM` accepts only results inside the cell, so the generator lists it with `z` the centre of its cell. The other 47 inputs the axiom lists are hard inputs, whose kernel results in each mode are evaluated by the kernel. The reduction and the table are those of `mathri_exp10f_p0`; only the five coefficients are new.

It rests on the axiom `Mathri.TMD.exp10f_cell` ([`Mathri/Exp10/F32/CR/TMD.lean`](../Mathri/Exp10/F32/CR/TMD.lean)): every binary32 `x` with `-150·log10 2 < x < 128·log10 2`, `|x| ≥ 2^-27` and none of the integers `1 … 10` has `10^x ± 2^-49·10^x` inside one cell of the 25-bit grid, but the 48 it lists with the cell of `10^x`, as [`tools/tmd_exp10f.c`](../tools/tmd_exp10f.c) `cell 1 49` decided with MPFR (35 minutes on 10 threads). Below `2^-27`, `1 + x` rounds like `10^x` in every mode (`e10CP_tiny`, `Mathri/Exp10/F32/CR/Tiny.lean`).

`Mathri.Exp10.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's six rounding modes and `Gen.cr` keeps the family's promise in round-to-nearest. The modules, under [`Mathri/Exp10/F32/CR/`](../Mathri/Exp10/F32/CR): `Fn` (the program and its model), `Tiny`, `Spec` (`|y - 10^x| ≤ 6·2^-52·10^x < 2^-49·10^x` away from the listed inputs; the listed inputs are exceptions, the exact integers, or evaluated in each mode by `float_decide`), and `Gen`. This program has no FMA; the names run the two programs built on it below, with and without FMA.

The emitted program tests one range first: for `2^-27 ≤ |x| < 0x1.344136p5` (`(ux & 0x7fffffff) - 0x32000000 < 0x101a209b`, one unsigned comparison) it runs the kernel and returns `(float)y`, or the exception's `z` by a select, and only the other inputs take the tests above. With FMA the core runs `tr = te·r; y = fma(tr, h, te)`, with `h` by Horner's scheme with FMA (`e2CoreCPFmaIR` in `Mathri/Exp2/F32/CR/CoreFma.lean`), within the same `6·2^-52·10^x` as the core without FMA; the inputs to evaluate are those whose result the new core could round differently, which `Mathri.Exp10.F32.CR.GenFma` (written by `tools/gen_exp10f_cr.py --fma`) lists and checks again. The programs are `Mathri.Exp10.F32.CR.GenFma.cr` (with FMA) and `Mathri.Exp10.F32.CR.NoFma.cr` (without; the kernel above with the fast path), both in `Mathri.Registry.crModes32` and `crModes32NoFma` for the directed modes. They are faster than `mathri_exp10f_p0` in every mode, which therefore serves no name: `mathri_exp10f_p0` runs `cr`.

## Interval version

`mathri_exp10f_in` returns a strict enclosure `[lo, hi]` of `10^x` (`Exp10Spec32In`, theorems `Mathri.Exp10.F32.IN.Gen.spec` and, for the FMA-free variant, `Gen.specNoFma`, in every rounding mode) (`Mathri.F32.EnclX`: `lo = hi` exactly when `10^x` is a binary32, so `lo` and `hi` are its directed roundings): the kernel of `mathri_exp10f_cr` ([Correct rounding](#correct-rounding); with FMA that of `Mathri.Exp10.F32.CR.GenFma`) inside its own interval shell `Mathri.Exp10.e10fInFn` ([`Mathri/Exp10/F32/IN/Fn.lean`](../Mathri/Exp10/F32/IN/Fn.lean)):

    2^-27 ≤ |x| < 0x1.344136p5:   the body       (the fast test of mathri_exp10f_cr)
    |x| < 2^-27:                  [1, 1] at ±0, [1, 1 + 2^-23] for x > 0, [1 - 2^-24, 1] for x < 0
    x ≥ 0x1.344136p5:             [0x1.fffffep127, +∞]
    x < -0x1.66d3e6p5:            [+0, 2^-149]     (the binary32 values below -149·log10 2)
    ±∞, NaN:                      [+∞, +∞], [+0, +0], [NaN, NaN]
    body: x listed ? the ends of its binary64 z : the ends of the kernel's binary64 y

The ends of a binary64 are its rounding `c` to binary32 in the caller's mode and the neighbour of `c` on the side of the binary64 (`Mathri.F32.tail2FM`: one comparison and two selects; for a listed `z`, `tailFM`, which also gives `[c, c]` when `z = c`). They are those of `10^x` in every mode wherever the binary64 lies inside the cell of `10^x` on the 25-bit grid, which the axiom of `mathri_exp10f_cr`, `Mathri.TMD.exp10f_cell`, gives with its margin 2<sup>-49</sup>·10<sup>x</sup> on every input it does not list; the kernel is within 6·2<sup>-52</sup>·10<sup>x</sup>. The 48 inputs the axiom lists are listed with the midpoint of their cell, and the integers `1 … 10`, where `10^x` is a binary32, with `10^x` itself: 58 entries behind a perfect hash of 256 slots (`Mathri/Exp10/F32/IN/Data.lean`, written by `tools/gen_in_cells.py`, and checked in `Gen.lean`). The program has no rounding-mode guard (`Mathri.Registry.anyModesIn`, which lists the FMA-free variant too) and rests on no axiom but `exp10f_cell`. It was checked on all 2<sup>32</sup> inputs in the four rounding modes, with and without FMA (`tools/check_c.py`).

The modules, under [`Mathri/Exp10/F32/IN/`](../Mathri/Exp10/F32/IN): `Fn` (the program and its model), `Spec` (`e10fInFn_spec`: listed inputs by `Mathri.F32.tailM_enclX_cell` and `tailM_exact`, the others by `Mathri.F32.enclX2_of_margin`), `Data` (generated: the table and its hash), `Gen` (the checks of the table and the two certified programs). The shell's `tailFM` for listed inputs is `Mathri.F32.cpTailXFM` ([`Mathri/F32/CellInX.lean`](../Mathri/F32/CellInX.lean)).

