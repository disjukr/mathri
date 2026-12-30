# `mathri_exp2f_*`: binary32 base-2 exponential

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `exp2f` | [-π/2, π/2] | 33.2 / 4.0 | 33.4 / 4.0 | 33.4 / 4.0 | 33.4 / 4.0 |
| | All (log-uniform) | 40.3 / 21.3 | 40.7 / 21.6 | 40.8 / 21.7 | 40.3 / 21.4 |
| glibc `exp2f` | [-π/2, π/2] | 33.6 / 4.0 | 33.6 / 4.0 | 33.6 / 4.0 | 33.6 / 4.0 |
| | All (log-uniform) | 39.1 / 23.4 | 39.1 / 23.5 | 39.2 / 23.6 | 39.2 / 23.5 |
| musl `exp2f` | [-π/2, π/2] | 33.3 / 4.0 | 33.2 / 4.0 | 33.3 / 4.0 | 33.4 / 4.0 |
| | All (log-uniform) | 39.2 / 23.2 | 39.2 / 23.2 | 39.3 / 23.0 | 39.2 / 23.1 |
| LLVM-libc `exp2f` | [-π/2, π/2] | 42.0 / 9.2 | 42.1 / 8.2 | 42.1 / 8.2 | 42.1 / 8.2 |
| | All (log-uniform) | 37.3 / 32.0 | 33.6 / 28.5 | 33.6 / 28.1 | 33.8 / 28.6 |
| CORE-MATH `exp2f` | [-π/2, π/2] | 30.5 / 6.1 | 30.4 / 6.1 | 30.5 / 6.1 | 30.4 / 6.1 |
| | All (log-uniform) | 32.8 / 24.5 | 32.8 / 24.6 | 32.9 / 24.5 | 32.8 / 24.5 |
| Cephes `exp2f` | [-π/2, π/2] | 75.2 / 27.5 | 74.6 / 27.3 | 75.8 / 27.8 | 74.6 / 27.3 |
| | All (log-uniform) | 50.6 / 24.8 | 50.5 / 24.4 | 50.0 / 24.3 | 49.9 / 24.3 |
| Metallic `exp2f` | [-π/2, π/2] | 42.6 / 11.0 | 42.4 / 11.0 | 42.6 / 10.0 | 42.6 / 10.1 |
| | All (log-uniform) | 40.1 / 19.5 | 40.3 / 19.6 | 40.1 / 19.6 | 40.2 / 19.6 |
| pxfm `f_exp2f` | [-π/2, π/2] | 36.2 / 6.5 | 36.3 / 6.5 | 36.2 / 6.5 | 36.2 / 6.5 |
| | All (log-uniform) | 34.2 / 24.4 | 34.2 / 24.3 | 34.3 / 24.4 | 34.2 / 24.3 |
| `mathri_exp2f_cr` | [-π/2, π/2] | 33.4 / 5.1<br>(47.3 / 6.0) | 33.4 / 5.1<br>(47.3 / 6.0) | 33.4 / 5.1<br>(47.3 / 6.0) | 33.4 / 5.1<br>(47.3 / 6.0) |
| | All (log-uniform) | 30.8 / 8.7<br>(33.0 / 23.9) | 30.7 / 8.8<br>(32.9 / 23.9) | 30.7 / 8.8<br>(33.0 / 23.9) | 30.8 / 8.8<br>(33.0 / 23.8) |
| `mathri_exp2f_cr_scalar` | [-π/2, π/2] | —<br>(47.3 / 6.0) | —<br>(47.8 / 6.0) | —<br>(48.0 / 6.0) | —<br>(48.0 / 6.0) |
| | All (log-uniform) | —<br>(32.1 / 8.5) | —<br>(32.1 / 8.5) | —<br>(32.2 / 8.5) | —<br>(32.2 / 8.5) |
| `mathri_exp2f_cr_x4` | [-π/2, π/2] | 38.8 / 2.8<br>(56.0 / 4.9) | 39.0 / 2.8<br>(56.0 / 4.9) | 38.9 / 2.8<br>(55.9 / 4.9) | 38.9 / 2.8<br>(55.9 / 4.9) |
| | All (log-uniform) | 68.2 / 11.0<br>(61.2 / 10.3) | 68.2 / 11.1<br>(60.6 / 10.4) | 68.2 / 11.0<br>(60.9 / 10.4) | 68.2 / 11.2<br>(60.7 / 10.5) |
| `mathri_exp2f_cr_x8` | [-π/2, π/2] | 62.1 / 2.6<br>(85.8 / 4.8) | 62.1 / 2.6<br>(85.8 / 4.8) | 62.1 / 2.6<br>(85.8 / 4.8) | 62.2 / 2.6<br>(85.8 / 4.8) |
| | All (log-uniform) | 119 / 10.2<br>(92.0 / 7.2) | 119 / 10.2<br>(91.9 / 7.2) | 119 / 10.2<br>(92.0 / 7.2) | 120 / 10.2<br>(92.0 / 7.2) |
| `mathri_exp2f_cr_x16` | [-π/2, π/2] | 74.7 / 2.7<br>(98.7 / 4.6) | 75.0 / 2.6<br>(98.6 / 4.6) | 75.1 / 2.7<br>(98.7 / 4.6) | 75.1 / 2.6<br>(98.7 / 4.6) |
| | All (log-uniform) | 175 / 9.7<br>(131 / 6.1) | 180 / 10.0<br>(131 / 6.1) | 180 / 9.9<br>(131 / 6.1) | 180 / 9.9<br>(131 / 6.1) |
| `mathri_exp2f_cr_cp_x4` | [-π/2, π/2] | 48.2 / 4.2<br>(—) | 48.2 / 4.2<br>(—) | 48.2 / 4.2<br>(—) | 48.2 / 4.2<br>(—) |
| | All (log-uniform) | 59.0 / 10.2<br>(—) | 58.4 / 10.3<br>(—) | 58.7 / 10.3<br>(—) | 58.7 / 10.3<br>(—) |
| `mathri_exp2f_cr_cp_x8` | [-π/2, π/2] | 73.9 / 4.1<br>(—) | 73.7 / 4.1<br>(—) | 73.8 / 4.1<br>(—) | 73.6 / 4.1<br>(—) |
| | All (log-uniform) | 86.5 / 6.7<br>(—) | 86.6 / 6.7<br>(—) | 86.5 / 6.7<br>(—) | 86.4 / 6.7<br>(—) |
| `mathri_exp2f_cr_cp_x16` | [-π/2, π/2] | 91.2 / 4.0<br>(—) | 91.0 / 4.0<br>(—) | 91.2 / 4.0<br>(—) | 91.1 / 4.0<br>(—) |
| | All (log-uniform) | 123 / 5.6<br>(—) | 122 / 5.7<br>(—) | 122 / 5.7<br>(—) | 122 / 5.7<br>(—) |
| `mathri_exp2f_p0` | [-π/2, π/2] | 32.9 / 4.0<br>(35.5 / 7.0) | 37.2 / 8.0<br>(48.1 / 8.0) | 37.2 / 8.0<br>(47.8 / 8.0) | 37.2 / 8.0<br>(48.1 / 8.0) |
| | All (log-uniform) | 37.3 / 23.1<br>(34.9 / 17.3) | 34.3 / 27.0<br>(42.2 / 17.9) | 34.2 / 27.0<br>(42.1 / 17.9) | 34.2 / 27.0<br>(42.2 / 17.9) |
| `mathri_exp2f_p0_scalar` | [-π/2, π/2] | 34.2 / 5.0<br>(35.1 / 7.0) | 37.2 / 8.0<br>(47.2 / 8.0) | 37.2 / 8.0<br>(47.2 / 8.0) | 37.2 / 8.0<br>(47.2 / 8.0) |
| | All (log-uniform) | 30.5 / 8.3<br>(35.1 / 17.4) | 34.2 / 27.0<br>(35.3 / 12.1) | 34.2 / 27.0<br>(35.3 / 12.1) | 34.2 / 27.0<br>(35.3 / 12.1) |
| `mathri_exp2f_p0_x4` | [-π/2, π/2] | 37.7 / 2.1<br>(50.5 / 4.6) | 50.6 / 4.8<br>(63.2 / 6.9) | 50.4 / 4.8<br>(63.3 / 6.9) | 50.5 / 4.8<br>(63.4 / 6.9) |
| | All (log-uniform) | 52.1 / 6.5<br>(50.4 / 4.9) | 58.8 / 12.2<br>(62.6 / 7.0) | 58.9 / 12.2<br>(62.5 / 7.0) | 59.0 / 12.2<br>(62.6 / 7.0) |
| `mathri_exp2f_p0_x8` | [-π/2, π/2] | 61.6 / 2.0<br>(75.4 / 4.0) | 91.8 / 4.8<br>(93.3 / 6.3) | 91.9 / 4.8<br>(93.6 / 6.3) | 91.8 / 4.8<br>(93.3 / 6.3) |
| | All (log-uniform) | 76.2 / 3.8<br>(75.4 / 4.0) | 104 / 8.1<br>(93.5 / 6.3) | 103 / 8.0<br>(93.4 / 6.3) | 104 / 8.1<br>(93.5 / 6.3) |
| `mathri_exp2f_p0_x16` | [-π/2, π/2] | 66.7 / 1.9<br>(91.5 / 3.8) | 120 / 5.5<br>(125 / 6.0) | 120 / 5.5<br>(125 / 6.1) | 120 / 5.5<br>(125 / 6.0) |
| | All (log-uniform) | 81.9 / 3.0<br>(91.6 / 3.8) | 142 / 6.7<br>(126 / 6.1) | 142 / 6.7<br>(126 / 6.0) | 142 / 6.7<br>(126 / 6.0) |
| `mathri_exp2f_p1` | [-π/2, π/2] | 29.0 / 5.0<br>(—) | 37.2 / 8.0<br>(—) | 37.2 / 8.0<br>(—) | 37.2 / 8.0<br>(—) |
| | All (log-uniform) | 35.6 / 22.8<br>(—) | 34.2 / 27.0<br>(—) | 34.1 / 27.1<br>(—) | 34.2 / 27.1<br>(—) |
| `mathri_exp2f_p1_x4` | [-π/2, π/2] | 29.1 / 1.4<br>(—) | 50.3 / 4.8<br>(—) | 50.5 / 4.8<br>(—) | 50.7 / 4.8<br>(—) |
| | All (log-uniform) | 38.5 / 6.0<br>(—) | 58.8 / 12.2<br>(—) | 58.6 / 12.2<br>(—) | 58.9 / 12.2<br>(—) |
| `mathri_exp2f_p1_x8` | [-π/2, π/2] | 50.6 / 1.8<br>(—) | 91.2 / 5.0<br>(—) | 91.1 / 5.0<br>(—) | 91.5 / 5.0<br>(—) |
| | All (log-uniform) | 59.3 / 3.0<br>(—) | 105 / 8.1<br>(—) | 105 / 8.3<br>(—) | 105 / 8.3<br>(—) |
| `mathri_exp2f_p1_x16` | [-π/2, π/2] | 54.3 / 1.4<br>(—) | 120 / 5.5<br>(—) | 120 / 5.5<br>(—) | 121 / 5.5<br>(—) |
| | All (log-uniform) | 61.9 / 2.2<br>(—) | 142 / 6.7<br>(—) | 142 / 6.7<br>(—) | 143 / 6.7<br>(—) |
| `mathri_exp2f_p6` | [-π/2, π/2] | 27.5 / 4.0<br>(35.3 / 5.0) | 37.2 / 8.0<br>(47.3 / 8.0) | 37.2 / 8.0<br>(47.3 / 8.0) | 37.2 / 8.0<br>(47.3 / 8.0) |
| | All (log-uniform) | 34.8 / 22.5<br>(38.7 / 22.9) | 34.1 / 27.0<br>(35.5 / 27.1) | 34.2 / 27.0<br>(35.6 / 27.1) | 34.2 / 27.0<br>(35.6 / 27.0) |
| `mathri_exp2f_p6_scalar` | [-π/2, π/2] | 26.8 / 4.0<br>(—) | 37.2 / 8.0<br>(—) | 37.2 / 8.0<br>(—) | 37.2 / 8.0<br>(—) |
| | All (log-uniform) | 30.6 / 8.9<br>(—) | 34.2 / 27.0<br>(—) | 34.2 / 27.0<br>(—) | 34.2 / 26.9<br>(—) |
| `mathri_exp2f_p6_x4` | [-π/2, π/2] | 27.1 / 1.3<br>(36.0 / 1.4) | 51.1 / 4.8<br>(56.8 / 5.5) | 50.6 / 4.8<br>(56.8 / 5.5) | 50.4 / 4.8<br>(56.3 / 5.5) |
| | All (log-uniform) | 37.6 / 5.8<br>(42.7 / 6.0) | 58.8 / 12.2<br>(60.6 / 12.3) | 59.1 / 12.2<br>(61.2 / 12.2) | 58.8 / 12.1<br>(60.9 / 12.3) |
| `mathri_exp2f_p6_x8` | [-π/2, π/2] | 49.3 / 1.8<br>(57.3 / 1.8) | 91.2 / 5.0<br>(104 / 5.5) | 91.5 / 5.0<br>(104 / 5.5) | 91.3 / 5.0<br>(104 / 5.5) |
| | All (log-uniform) | 58.6 / 2.7<br>(66.2 / 2.9) | 104 / 8.2<br>(108 / 8.6) | 105 / 8.3<br>(108 / 8.5) | 105 / 8.2<br>(108 / 8.6) |
| `mathri_exp2f_p6_x16` | [-π/2, π/2] | 52.7 / 1.4<br>(60.8 / 1.4) | 120 / 5.4<br>(121 / 5.3) | 120 / 5.4<br>(121 / 5.3) | 120 / 5.5<br>(121 / 5.3) |
| | All (log-uniform) | 60.2 / 2.0<br>(68.4 / 2.2) | 142 / 6.7<br>(143 / 6.7) | 141 / 6.7<br>(143 / 6.7) | 142 / 6.7<br>(142 / 6.7) |
| `mathri_exp2f_p16` | [-π/2, π/2] | 22.5 / 4.0<br>(25.0 / 4.0) | 37.2 / 8.0<br>(47.3 / 8.0) | 37.2 / 8.0<br>(47.3 / 8.0) | 37.2 / 8.0<br>(47.3 / 8.0) |
| | All (log-uniform) | 32.1 / 22.4<br>(34.0 / 22.4) | 34.2 / 27.0<br>(35.6 / 27.1) | 34.1 / 27.1<br>(35.6 / 27.1) | 34.2 / 27.0<br>(35.6 / 27.1) |
| `mathri_exp2f_p16_scalar` | [-π/2, π/2] | 22.9 / 4.0<br>(25.0 / 4.0) | 37.2 / 8.0<br>(47.2 / 8.0) | 37.2 / 8.0<br>(47.2 / 8.0) | 37.2 / 8.0<br>(47.2 / 8.0) |
| | All (log-uniform) | 29.7 / 8.6<br>(33.8 / 22.3) | 34.1 / 27.0<br>(35.3 / 12.1) | 34.2 / 27.0<br>(35.3 / 12.1) | 34.2 / 27.1<br>(35.3 / 12.1) |
| `mathri_exp2f_p16_x4` | [-π/2, π/2] | 21.3 / 1.3<br>(25.5 / 1.3) | 50.5 / 4.8<br>(56.6 / 5.5) | 50.1 / 4.8<br>(56.7 / 5.5) | 50.6 / 4.8<br>(56.9 / 5.5) |
| | All (log-uniform) | 33.6 / 5.8<br>(36.2 / 5.8) | 58.7 / 12.2<br>(61.0 / 12.3) | 58.8 / 12.2<br>(61.1 / 12.3) | 58.8 / 12.2<br>(61.1 / 12.3) |
| `mathri_exp2f_p16_x8` | [-π/2, π/2] | 42.9 / 1.8<br>(47.3 / 1.8) | 91.2 / 5.0<br>(104 / 5.5) | 91.1 / 5.0<br>(104 / 5.5) | 91.3 / 5.0<br>(104 / 5.5) |
| | All (log-uniform) | 52.0 / 2.7<br>(56.0 / 2.7) | 105 / 8.2<br>(108 / 8.6) | 105 / 8.2<br>(108 / 8.6) | 105 / 8.2<br>(108 / 8.6) |
| `mathri_exp2f_p16_x16` | [-π/2, π/2] | 45.3 / 1.3<br>(49.3 / 1.2) | 121 / 5.6<br>(121 / 5.3) | 121 / 5.5<br>(121 / 5.3) | 121 / 5.6<br>(121 / 5.3) |
| | All (log-uniform) | 56.2 / 2.0<br>(59.4 / 2.0) | 143 / 6.9<br>(144 / 6.7) | 143 / 6.9<br>(143 / 6.7) | 142 / 6.9<br>(144 / 6.7) |
| `mathri_exp2f_p20` | [-π/2, π/2] | 19.9 / 4.0<br>(22.0 / 4.0) | 37.2 / 8.0<br>(47.3 / 8.0) | 37.2 / 8.0<br>(47.3 / 8.0) | 37.2 / 8.0<br>(47.3 / 8.0) |
| | All (log-uniform) | 31.0 / 22.6<br>(31.7 / 22.4) | 34.1 / 27.0<br>(35.6 / 27.1) | 34.2 / 27.0<br>(35.6 / 27.1) | 34.2 / 27.0<br>(35.6 / 27.1) |
| `mathri_exp2f_p20_scalar` | [-π/2, π/2] | 20.1 / 4.0<br>(22.0 / 4.0) | 37.2 / 8.0<br>(47.2 / 8.0) | 37.2 / 8.0<br>(47.2 / 8.0) | 37.2 / 8.0<br>(47.2 / 8.0) |
| | All (log-uniform) | 29.2 / 8.6<br>(31.8 / 22.4) | 34.2 / 27.1<br>(35.3 / 12.1) | 34.2 / 27.0<br>(35.3 / 12.1) | 34.2 / 27.0<br>(35.3 / 12.1) |
| `mathri_exp2f_p20_x4` | [-π/2, π/2] | 12.1 / 1.2<br>(14.5 / 1.2) | 50.5 / 4.8<br>(56.9 / 5.5) | 50.4 / 4.8<br>(56.4 / 5.5) | 50.6 / 4.8<br>(56.7 / 5.5) |
| | All (log-uniform) | 25.3 / 4.9<br>(27.0 / 4.9) | 58.9 / 12.2<br>(61.0 / 12.3) | 58.9 / 12.2<br>(60.8 / 12.3) | 58.8 / 12.2<br>(61.0 / 12.3) |
| `mathri_exp2f_p20_x8` | [-π/2, π/2] | 37.5 / 1.8<br>(39.8 / 1.8) | 91.2 / 5.0<br>(104 / 5.6) | 91.3 / 5.0<br>(104 / 5.6) | 91.6 / 5.0<br>(104 / 5.6) |
| | All (log-uniform) | 42.2 / 2.2<br>(44.6 / 2.3) | 105 / 8.3<br>(109 / 8.6) | 105 / 8.3<br>(107 / 8.5) | 105 / 8.2<br>(109 / 8.6) |
| `mathri_exp2f_p20_x16` | [-π/2, π/2] | 37.4 / 1.2<br>(38.8 / 1.2) | 121 / 5.5<br>(121 / 5.3) | 120 / 5.4<br>(121 / 5.3) | 120 / 5.4<br>(121 / 5.3) |
| | All (log-uniform) | 43.1 / 1.7<br>(44.4 / 1.7) | 142 / 6.7<br>(143 / 6.7) | 142 / 6.7<br>(143 / 6.7) | 142 / 6.7<br>(143 / 6.7) |
| `mathri_exp2f_in` | [-π/2, π/2] | 50.6 / 9.0<br>(65.0 / 10.1) | 68.9 / 10.1<br>(68.9 / 10.1) | 68.9 / 10.1<br>(68.9 / 10.1) | 68.9 / 10.1<br>(68.9 / 10.1) |
| | All (log-uniform) | 39.5 / 29.2<br>(40.1 / 29.0) | 33.6 / 20.4<br>(33.5 / 20.7) | 33.7 / 20.4<br>(33.6 / 20.7) | 33.7 / 20.5<br>(33.6 / 20.6) |
| `mathri_exp2f_in_x4` | [-π/2, π/2] | 52.6 / 5.3<br>(68.3 / 7.2) | 81.5 / 9.0<br>(81.4 / 9.0) | 81.5 / 9.0<br>(81.4 / 9.0) | 81.5 / 9.0<br>(81.4 / 9.0) |
| | All (log-uniform) | 61.2 / 11.5<br>(63.4 / 11.5) | 67.4 / 9.5<br>(67.5 / 9.5) | 67.5 / 9.5<br>(67.4 / 9.5) | 67.4 / 9.5<br>(67.4 / 9.5) |
| `mathri_exp2f_in_x8` | [-π/2, π/2] | 78.1 / 5.0<br>(98.3 / 6.8) | 113 / 8.2<br>(113 / 8.3) | 113 / 8.2<br>(113 / 8.2) | 113 / 8.2<br>(113 / 8.2) |
| | All (log-uniform) | 88.4 / 7.8<br>(97.9 / 8.7) | 104 / 8.2<br>(103 / 8.2) | 104 / 8.2<br>(103 / 8.2) | 104 / 8.2<br>(104 / 8.2) |
| `mathri_exp2f_in_x16` | [-π/2, π/2] | 95.8 / 4.9<br>(121 / 6.5) | 150 / 8.0<br>(150 / 8.0) | 150 / 8.0<br>(151 / 8.0) | 150 / 8.0<br>(150 / 8.0) |
| | All (log-uniform) | 120 / 6.5<br>(149 / 8.0) | 153 / 8.2<br>(153 / 8.2) | 153 / 8.2<br>(152 / 8.2) | 152 / 8.2<br>(152 / 8.2) |

`mathri_exp2f_cr` is the one-polynomial program of [Correct rounding](#correct-rounding); the previous program, the kernel below with six exceptions, took 50.0 / 10.3 in round-to-nearest and about 178 / 179 in the directed modes, through the interval version.

## Programs

The inputs outside the fast path whose result is trivial, tiny and huge `x`, take a [second fast path](optimizing.md#inputs-of-every-magnitude) with no unpredictable branch, in front of the slow one (`Mathri/Exp2/F32/Quick.lean`, `QuickInst.lean`; scalar code only).

`mathri_exp2f_*` evaluate `2^x` in binary64 and round once to binary32 (`Mathri/Exp2/F32/Fn.lean`):

    s  = x + 1.5·2^46;  r = x - (s - 1.5·2^46)       k = round(64x), r = x - k/64 exactly, |r| ≤ 1/128
    te = T[k mod 64]·2^⌊k/64⌋                         exact: the power of two is built from the word of s
    q  = r·(C1 + r·(C2 + r·(C3 + r·(C4 + r·C5))))     ≈ 2^r - 1
    y  = te + te·q

`T[j]` is the binary64 value nearest to 2<sup>j/64</sup> and `Cᵢ` the one nearest to (ln 2)<sup>i</sup>/i!; both are produced by [`tools/synth_exp2f.py`](../tools/synth_exp2f.py) and checked by the kernel (`E2Inst` in `Mathri/Exp2/F32/Kernel.lean`: the table against 64th powers, the coefficients by a rational bound over the 128-bit enclosure of ln 2). Every 2<sup>x</sup> of the range is a normal binary64, so the kernel's error is relative: `|y - 2^x| ≤ 3·2^-53·2^x` (`e2Ker_spec`).

Outside the kernel's range the results are fixed: `x ≥ 128` and `+∞` give `+∞`, `x ≤ -150` and `-∞` give `+0` (2<sup>-150</sup> is the tie between `+0` and the least subnormal, and rounds to the even `+0`), NaN gives NaN.

So the program is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_exp2f_p0` is that program with an FMA core and a last rounding for every rounding mode ([below](#directed-rounding-modes)).

## `p0` with FMA

`mathri_exp2f_p0` with FMA is the kernel of the scalar `mathri_exp2f_cr` ([exptab.md](exptab.md)), its table of 2<sup>j/256</sup> and its reduction, with a quadratic in place of the quartic, for `|x| < 150` (`Mathri.FastM.tail2F` in [`Mathri/Exp2/F32/P0/Tail2.lean`](../Mathri/Exp2/F32/P0/Tail2.lean); `Mathri.Exp2.F32.P0.GenTab`):

    y = fma(te·r, fma(r, C2, C1), te)                  te = 2^(k/256),  C1 = log b,  C2 = (log b)²/2

It is within 2<sup>-26</sup> relatively, half of what a faithful rounding to binary32 allows, with no axiom in round-to-nearest. That one test passes every input whose result is not 0, and some beyond `+∞`: the conversion to binary32 rounds to a subnormal number, or to `+∞`, by itself (`Mathri.FastM.p0_rnd` in [`Mathri/Exp2/F32/P0/FastAll.lean`](../Mathri/Exp2/F32/P0/FastAll.lean)). The inputs beyond, NaN and the infinities run the program of [Programs](#programs), in the SPMD versions as a call with vector code of its own. Outside round-to-nearest the name runs `mathri_exp2f_p0_dir`, as the other `_pN` do (`Mathri.Registry.exp2f_p0_any`). The [timings](#timings) above are older than it is. On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 120 runs, before and after:

| | x1 | x4 | x8 | x16 |
|---|---|---|---|---|
| `exp2f_p0`, before | 13.04 / 2.27 | 15.34 / 1.31 | 18.46 / 0.96 | 23.40 / 0.96 |
| `exp2f_p0`, now | 7.44 / 1.61 | 10.39 / 0.74 | 14.18 / 0.66 | 18.73 / 0.63 |

## `p1` in binary32

This program serves the SPMD versions of `mathri_exp2f_p1`. In scalar code the [`p0`](#p0-with-fma) with FMA has less latency at about the same throughput, so the scalar `mathri_exp2f_p1` … `_p5` run that (`Mathri.Registry.rungAt`).

`mathri_exp2f_p1` computes in binary32 with FMA where `|x| < 126`, and is `mathri_exp2f_p0` elsewhere (`Mathri/Exp2/F32/P1/Fn.lean`):

    t = x + 1.5·2^23;  r = x - (t - 1.5·2^23)       k = round(x) in the word of t, r = x - k exactly, |r| ≤ 1/2
    s = r·r                                          Estrin's scheme:
    p = fma(r, fma(s, fma(s, fma(r, c6, c5), fma(r, c4, c3)), fma(r, c2, c1)), 1)   ≈ 2^r
    s = ofBits((bits(t) + 127 - bits(1.5·2^23)) << 23)   = 2^k, -126 ≤ k ≤ 126
    y = p·s                                          exact: a normal result

The coefficients are a relative least-squares fit by [`tools/synth_exp2f32.py`](../tools/synth_exp2f32.py), which also writes their certificate (`Mathri/Exp2/F32/P1/Cert.lean`, `--estrin`): with the rounding of each step, `p` is within 1.84·2<sup>-24</sup>·2<sup>r</sup> of 2<sup>r</sup> for `|r| ≤ 1/2`, checked by `interval` against the Taylor series of `exp(r·log 2)` to degree 9 and Mathlib's bound on its tail. The product is exact, as `p ≥ 1` at `k = -126` (`x > -126` is a multiple of 2<sup>-17</sup>). So the fast path is within 1.84 ulp of 2<sup>x</sup>: `p1`. The exhaustive test finds at most 1.166 ulp (Horner's scheme: 0.948).

Estrin's scheme has 3 dependent FMAs after `s` where Horner's has 6, and saves about 4 cycles of latency (33.5 → 29.6 in round-to-nearest on the M4). Its error bound is generic (`Mathri.Exp2.e2pE_spec` in [`Mathri/Exp2/F32/P1/Estrin.lean`](../Mathri/Exp2/F32/P1/Estrin.lean)): each FMA is within `u·|z| + η` of its exact argument `z`, the last one within half an ulp of `z ∈ (0, 2)`: at most `u`, and `u/2` for `r ≤ 0`, where `z ≤ 1` (`halfUlp_lt_pow`). The certificate checks the error function in `r` that it gives, with the side conditions that keep `s·d + a` within `[1/8, 3/2]`. Horner's scheme was within 1.79·2<sup>-24</sup>; `tools/synth_exp2f32.py` without `--estrin` still writes its certificate.

It uses FMA; without it, `mathri_exp2f_p1` runs the FMA-free `p0` ([Without FMA](#without-fma)).

## `p6` and `p16` in binary32

`mathri_exp2f_p6` and `mathri_exp2f_p16` are `mathri_exp2f_p1` with a lower degree, by Horner's scheme (`Mathri/Exp2/F32/PnFn.lean`), where `|x| < 125`, and `mathri_exp2f_p0` elsewhere:

    t = x + 1.5·2^23;  r = x - (t - 1.5·2^23)       as in p1
    p = fma(r, fma(r, fma(r, fma(r, c4, c3), c2), c1), 1)   p6: degree 4
    p = fma(r, fma(r, c2, c1), 1)                            p16: degree 2
    y = p·2^k                                        exact: a normal result

The bound is `125`, not `126`: then `k ≥ -125`, and `p ≥ 1/2` makes `p·2^k` a normal number for any kernel within `2^-8` of `2^r` (`e2pFastL_spec` in `Mathri/Exp2/F32/PnRed.lean`), where `p1` needs `p ≥ 1` at `k = -126`. Both kernels keep the constant term `1`, so `2^0 = 1` exactly, and are a relative minimax fit by [`tools/synth_expf32_pn.py`](../tools/synth_expf32_pn.py), which also writes their certificates (`Mathri/Exp2/F32/P6/Cert.lean`, `Mathri/Exp2/F32/P16/Cert.lean`, against Horner's error bound with coefficients up to 2, `Mathri.Exp2.e2pKL_rel`): degree 4 is within 58.86·2<sup>-24</sup> of 2<sup>r</sup> on `|r| ≤ 1/2` (49.05 on a grid; the margin keeps `interval` fast), degree 2 within 39530·2<sup>-24</sup> (32942). So the fast paths are within 58.9 and 39531 ulp of 2<sup>x</sup>: `p6` and `p16` (`Mathri.Exp2.e2pLFn_spec`). The exhaustive test finds at most 43.0 and 27524 ulp. Degree 3 would be `p11` (1345 ulp exhaustively) and was not clearly faster than degree 4.

Estrin's scheme gives degree 4 one FMA of latency less but one operation more, and lower SPMD throughput on the M4. Outside round-to-nearest both return `mathri_exp2f_p0_dir`, as `mathri_exp2f_p1` does ([Directed rounding modes](#directed-rounding-modes)). They use FMA; without it they run the programs of [`p6` and `p16` without FMA](#p6-and-p16-without-fma).

## `p20` in binary32 (Schraudolph's trick)

`mathri_exp2f_p20` reads `2^x` off the word of a binary32 (Schraudolph's trick, `Mathri/Exp2/F32/P20/Fn.lean`): the word of a float is `2^23·(E + φ)`, and `2^(E - 127)·(1 + φ)` is within a few percent of `2^(E + φ - 127)`. Where `|x| < 125` it is

    t = fma(x, 256, 1.5·2^23)             the word of t ends in N = round(x·256), a = 256
    y = ofBits((bits(t) << 15) + 0x3f7a8000)       the word N·2^15 + 0x3f7a8000: 2^(N/256 - 11/256) in the linear interpolation

and `mathri_exp2f_p0` elsewhere. There is no polynomial, no reduction and no scaling by a power of two. The word `N·2^15 + 0x3f7a8000` is within a factor `15/16 … 17/16` of `2^(x)` whenever `|N/256 - x| ≤ 1/128` (`Mathri.Real.sch_ratio` in `Mathri/Real/Schraudolph.lean`, the shift by `-11/256` centres the chord's error; `Mathri.Exp2.e2sWord_spec` reads it off the word), so `y` is within `2^20` ulp with no axiom (the largest error over all 2<sup>32</sup> words is about 2<sup>18.6</sup> ulp). Without FMA the sum is `RN(x·256) + 1.5·2^23` (`256·x` is exact), the same bound. Outside round-to-nearest the name returns `mathri_exp2f_p0_dir` (`altModes32`, theorem `exp2f_p20_any`).

## Correct rounding

With FMA, the scalar `mathri_exp2f_cr` runs a kernel on a larger table for `2^-8 ≤ |x| < 126`, in every rounding mode: [exptab.md](exptab.md), `Mathri.Exp2.F32.CR.GenTab`. For every other input, and in the SPMD versions, it runs the program of this section, which is also the certified `mathri_exp2f_cr_cp`. The [timings](#timings) above are older than the table.

`mathri_exp2f_cr` is one program for every rounding mode, with no rounding-mode guard: a polynomial fitted so that the binary64 result lies in the rounding cell of `2^x` (the open interval between two neighbouring binary32 values or midpoints), which rounds as `2^x` does in every mode. [cellpoly.md](cellpoly.md) has the method, after the RLIBM papers, the generator (`tools/cellpoly`) and the proof:

    |x| < 2^-26:        (float)(1 + x)
    x ≥ 128, x < -150:  (float)2^200, (float)2^-200   in the caller's mode: overflow, underflow
    x listed:           (float)z, z in the cell of 2^x  10 exceptions
    otherwise:          the kernel above with k = 64x rounded in the caller's mode and the
                        generator's coefficients; y = te + te·q, (float)y in the caller's mode

`Mathri.Exp2.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's six rounding modes, `Gen.cr` keeps the family's promise in round-to-nearest, and `Mathri.Registry.crModes32` prints it without the guard (`Mathri.CRMode32`). It rests on `Mathri.TMD.exp2f_cell` in [`Mathri/Exp2/F32/CR/TMD.lean`](../Mathri/Exp2/F32/CR/TMD.lean): every input in `(-150, 128)` with `|x| ≥ 2^-26` that is not an integer has `2^x` inside a cell with a margin of 2<sup>-49</sup>·2<sup>x</sup>, but the 37 it lists with their cells, as [`tools/tmd_exp2f.c`](../tools/tmd_exp2f.c) `cell 1 49` decided with MPFR. The function was checked against the reference table on all 2<sup>32</sup> words in each of the hardware's four modes, bit for bit.

The emitted program tests one range first: for `2^-26 ≤ |x| < 128` (`(ux & 0x7fffffff) - 0x32800000 < 0x10800000`, one unsigned comparison) it runs the kernel and returns `(float)y` (or the exception's `z`, by a select), and only the other inputs take the tests above. The listed inputs inside that range that are not exceptions are evaluated in each mode, as before. With FMA the core runs `tr = te·r; y = fma(tr, h, te)`, with `h` by Horner's scheme with FMA (`e2CoreCPFmaIR` in `Mathri/Exp2/F32/CR/CoreFma.lean`), within the same `6·2^-52·2^x` as the core without FMA; the inputs to evaluate are those whose result the new core could round differently, which `Mathri.Exp2.F32.CR.GenFma` (written by `tools/gen_exp2f_cr.py --fma`) lists and checks again. The programs are `Mathri.Exp2.F32.CR.GenFma.cr` (with FMA) and `Mathri.Exp2.F32.CR.NoFma.cr` (without; the kernel above with the fast path), both in `Mathri.Registry.crModes32` and `crModes32NoFma` for the directed modes.

The axiom is also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.exp2f_cell_proved` in [`Mathri/Exp2/F32/CR/TMDProof.lean`](../Mathri/Exp2/F32/CR/TMDProof.lean), restated with the function by `MathriTMD.exp2f_cr`, in about 7 minutes of kernel time.

The proof splits the inputs so that `2^x` runs along a geometric sequence `A·ρ^j` over each part:

- `x = ±2^-k·(1 + j·2^-23)`, one binade of `x` for each `k = 1…26` and sign, where `A = 2^(±2^-k)` and `ρ = 2^(±2^-(23+k))`;
- `x = n + j·2^-23` with `n ≥ -126`, where `2^x = 2^n·2^(j·2^-23)` and the 2<sup>23</sup> fractions serve every `n`;
- `x = -m + j·2^-17` for the subnormal results, the same with the cells `2^-150`.

The integers and `|x| < 2^-26` are outside the axiom. For each part, [`tools/gen_exp2f_cert.py`](../tools/gen_exp2f_cert.py) writes a module of [`Mathri/Exp2/F32/CR/Cert/`](../Mathri/Exp2/F32/CR/Cert) with outward-rounded 96-bit bounds on `A` and on `ρ^(2^i)`, which the kernel checks by repeated squaring. Its `decide +kernel` theorems then run `Mathri.LaneGeo.checkCell` ([`Mathri/F32/LaneCell.lean`](../Mathri/F32/LaneCell.lean)): 2<sup>16</sup> lanes of 197 bits in one natural number, so every big-number operation of the kernel encloses 2<sup>16</sup> values of `2^x` at once. The rows of lanes are built by doubling from the bounds on `ρ^(2^i)`, and each block of rows is scaled by the bound on `ρ^(2^16)`. Each lane checks that the interval `2^x ± 2^-49·2^x`, widened by the rounding of the lanes, contains no point of the 25-bit grid. The only lanes excepted are the 37 listed inputs, each checked with no margin inside its listed cell (`Cert.near_ok`). [`Mathri/F32/CellReal.lean`](../Mathri/F32/CellReal.lean) turns a passing check into a statement about real numbers and the cells of `g25`, and `TMDNear` and `TMDProof` decode each word into its part.

Each of the 54 certificate modules takes about 8 s and 5 GB. A search with fewer cases, Lefèvre's or SLZ, would cost more here: the kernel interprets each step about a thousand times slower than it runs one operation on a row of lanes, and at 24 bits those methods save only a factor of about 2<sup>7</sup>.

## Interval version

With FMA, for `-148.9375 < x < 127.9375` and in round-to-nearest, `mathri_exp2f_in` runs the kernel of the scalar `cr` ([exptab.md](exptab.md)) and a binary32 neighbour test ([`Mathri/F32/NbrP.lean`](../Mathri/F32/NbrP.lean)):

    lo = (float)(y - w₁);  hi = (float)(y + w₂)        w = 2^i·(1 - 2^-23), 2^i half a binary32 unit of y
    [lo, hi]   if the word of hi is that of lo plus one

With FMA each end is one operation before the conversion, as `fma(∓2^(i+24), 2^-24·(1 - 2^-23), y)`.
`w₁` takes the unit of `y·(1 - 2^-25)` and `w₂` that of `y·(1 + 2^-26)`, which differ only next to a power of two, and neither is less than `2^-150·(1 - 2^-23)`, for the subnormal results. So the test decides 2<sup>x</sup> down to `|x|` about `2^-46` on both sides of 1, and a branch gives the ends for a tiny `x`, below `2^-30` (`2^-26` without FMA). The range is one test of `|x - c|`. Where the neighbour test cannot tell (about one input in 2<sup>23</sup>, and the exact values), it calls the program below, one lane at a time; for the inputs out of range it calls that program's vector code, and in the directed modes the program runs in place (`Mathri.FastM.fastInFn` in [`Mathri/Exp2/F32/IN/FastM.lean`](../Mathri/Exp2/F32/IN/FastM.lean); `Mathri.Exp2.F32.IN.GenTab`, theorem `spec` in every rounding mode, on the same axiom). Without FMA it does the same with the kernel of the FMA-free `cr` (`Mathri.Exp2.F32.IN.NoFma`). On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 120 runs, before and after:

| | x1 | x4 | x8 | x16 |
|---|---|---|---|---|
| `exp2f_in`, before | 21.31 / 6.89 | 24.95 / 2.86 | 33.74 / 2.16 | 42.82 / 1.99 |
| `exp2f_in`, now | 13.67 / 4.57 | 16.79 / 2.08 | 21.11 / 1.23 | 27.02 / 1.10 |
| `exp2f_in` without FMA, before | 23.10 / 7.54 | 28.37 / 3.27 | 38.42 / 2.47 | 49.80 / 2.26 |
| `exp2f_in` without FMA, now | 20.22 / 6.86 | 22.26 / 2.62 | 29.38 / 1.69 | 35.84 / 1.45 |

`mathri_exp2f_in` returns a strict enclosure `[lo, hi]` of `2^x` (`Exp2Spec32In`, theorem `Mathri.Exp2.F32.IN.Gen.spec`, in every rounding mode): `lo = hi` exactly when `2^x` is a binary32, so `lo` and `hi` are `RD(2^x)` and `RU(2^x)` (`Mathri.F32.EnclX` in [`Mathri/F32/Directed.lean`](../Mathri/F32/Directed.lean)), the directed roundings of `2^x`. It runs the kernel of `mathri_exp2f_cr` ([Correct rounding](#correct-rounding)) inside a shell with both ends (`e2InMIR` in `Mathri/Exp2/F32/IN/CellFn.lean`, shared with `mathri_expf_in`):

    x ≥ 128                  [0x1.fffffep127, +∞]
    x < -149                 [+0, 2^-149]
    |x| < 2^-24              [1, 1] at ±0, [1, 1 + 2^-23] above, [1 - 2^-24, 1] below
    a listed input           the ends of its listed binary64
    otherwise                the ends of the kernel's y

The ends of a binary64 `y` (`tailFM` in [`Mathri/F32/EndsM.lean`](../Mathri/F32/EndsM.lean), `cpTailIR` in [`Mathri/F32/CellIn.lean`](../Mathri/F32/CellIn.lean)): `c = (float)y` in the caller's mode, the sign of `y - c` (rounded in that mode, it keeps the sign of the exact difference, a multiple of 2<sup>-1074</sup>), and `c`'s word stepped by one on that side, in integer arithmetic, without a branch (`[c, c]` for `y = c`). They are the ends of `2^x` in every mode whenever `y` lies strictly inside the cell of `2^x` on the 25-bit grid (the binary32 numbers and their midpoints; `tailM_enclX_cell`): the open cell holds no binary32, so every binary32 lies on the same side of `y` as of `2^x`.

The kernel of `mathri_exp2f_cr` puts `y` in that cell in every mode, as the proof of `mathri_exp2f_cr` shows (`e2InCP_body` in `Mathri/Exp2/F32/IN/CellSpec.lean`): far from the grid by its axiom `Mathri.TMD.exp2f_cell`, near it by the rational checks of `exp2f_cr`; at the integers the kernel is exact. The 10 exceptions of `exp2f_cr` and its 2 hard inputs are listed, each with the midpoint of its cell (`cpExcOK`), behind a perfect hash of 16 slots (`tools/exhash.py`); there is no other test before the ends. The proof holds in each of FloatLib's rounding modes, so the program has no rounding-mode guard (`Mathri.AnyModeIn` in [`Mathri/Promise/AnyModeIn.lean`](../Mathri/Promise/AnyModeIn.lean), `Mathri.Registry.anyModesIn`), and it rests on no axiom but `exp2f_cell`. Below `2^-24` it fails by design, as before: `2^x` lies within the bound of 1 there. `tools/check_c.py` tests every input in round-to-nearest, round-up, round-down and round-toward-zero (`tests/exhaustive32.c`), and the SPMD versions against the scalar function in those modes (`tests/driver.c modes`). `MathriTMD.exp2f_in` restates the theorem with the proved `exp2f_cell`.

The previous program ran the kernel of [Programs](#programs) behind the mode switch, with the ends `tailF` of `Mathri/F32/Ends.lean` (exact only in round-to-nearest), under the strict axiom `Mathri.TMD.exp2f_in_tmd` ([`Mathri/Exp2/F32/IN/TMD.lean`](../Mathri/Exp2/F32/IN/TMD.lean), proved in `MathriTMD` by `Mathri.TMD.exp2f_in_tmd_proved` in [`Mathri/Exp2/F32/IN/TMDProof.lean`](../Mathri/Exp2/F32/IN/TMDProof.lean) over the regions of [`tools/gen_exp2f_in_cert.py`](../tools/gen_exp2f_in_cert.py)). Neither the program nor the axiom serves a public name any more. On the Apple M4 (cycles, latency / throughput) the new program takes 70.0 / 9.1 in round-to-nearest (70.7 / 10.0 before) and 69.8 / 9.1 in round-down, where the mode switch cost 152 / 153.

## Directed rounding modes

`mathri_exp2f_p0` and its SPMD versions have no rounding-mode guard: they are faithful in every rounding mode, with FMA (theorem `Mathri.Exp2.F32.P0.Gen.any`) and without it (the program of [Without FMA](#without-fma), theorem `Mathri.Exp2.F32.P0.NoFma.any`, listed in `Mathri.Registry.anyModes32NoFma`), in `Mathri/Exp2/F32/P0/`, as `mathri_expf_p0` ([expf.md](expf.md#directed-rounding-modes)): the same FMA core (`e2CoreFmaIR` in `Mathri/Exp2/F32/P0/Core.lean`), and the same last rounding (`Mathri.F32.rndBIR`: the hardware's conversion in round-to-nearest-even, told by binary64 arithmetic on 1 behind a barrier, the rounding on the words in the other modes). In any mode `s = x + SH` lies between the multiples of `1/64` around `x + SH`, so `|x - k/64| ≤ 1/64`, and `r = x - k/64` is rounded (`e2RedM` in `Mathri/Exp2/F32/AnyMode/Red.lean`); the kernel is within `2^-45·2^x` of `2^x` (`e2KerFmaM_spec`; the FMA core's error in `Mathri/Exp2/F32/P0/Err.lean`). Before the FMA core and the test of the mode (with the rounding on the words in every mode), on the M4 the rounding cost about 2.4 ns of latency and 0.3 ns of throughput against the hardware's rounding (the scalar function was 11.2 / 1.9 with the guard); in round-down the scalar function is 13.7 / 2.2, where the guard's mode switch cost 31.3 / 31.4.

`mathri_exp2f_p1` computes in binary32 arithmetic with FMA; outside round-to-nearest it returns `mathri_exp2f_p0_dir` instead, as `mathri_expf_p1` does `mathri_expf_p0_dir` ([expf.md](expf.md#directed-rounding-modes); theorem `Mathri.Registry.exp2f_p1_any`). With `mathri_exp2f_p0` as the fallback, in round-down the scalar function was 13.9 / 2.6 ns, where the guard's mode switch cost 26.3 / 26.3.

`mathri_exp2f_p0_dir` (`Mathri.Exp2.F32.P0.GenDir`, with FMA or without) is `mathri_exp2f_cr` in the shell of `mathri_expf_p0_dir`, with the thresholds of `exp2f`: `|x| < 128` runs `cr`; otherwise a finite `x ≥ 128` gives `+∞`, `x ≤ -150` gives `+0`, and the rest runs `cr`. `Mathri.Exp2.e2FnGCD_spec` proves it faithful in every mode (theorems `Mathri.Exp2.F32.P0.GenDir.any`, `.noFma_any`), on `cr`'s axiom `Mathri.TMD.exp2f_cell`. On the M4 in the directed modes it takes `p1`, `p6` and `p16` from about 51 / 10 cycles to 38 / 8.0 with FMA, and from 48.5 / 10 to 48.3 / 8.0 without; `_x16` from about 150 / 7.0 to 119–127 / 5.1–5.3 (FMA) and 146 / 6.8 to 135 / 5.8 (FMA-free).

Without FMA the scalar `p0`, `p16` and `p20` run `mathri_exp2f_p0_dir_scalar` outside round-to-nearest instead, the same function with the ends chosen by selects after `cr`'s slow path ([`GenDirScalar.lean`](../Mathri/Exp2/F32/P0/GenDirScalar.lean)), on `exp2f_cell`.

`mathri_exp2f_cr` and its SPMD versions have no rounding-mode guard either: the same program is correctly rounded in each mode ([Correct rounding](#correct-rounding); `Mathri.Registry.crModes32`). `tools/check_c.py` tests them on every input in round-down, round-up and round-toward-zero, the scalar function and the widest SPMD version, against MPFR, and the flags (`tests/exhaustive32.c`). The exceptions are read through a perfect hash of their words (`tools/exhash.py`): a table of keys, and one of the words of their binary64 `z`, which the SPMD versions read only when a lane is an exception.

On an AMD Zen 5 (Ryzen 7 9700X, x86-64, AVX-512, GCC 15 `-O2 -march=native`), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_exp2f_cr` | 9.8 / 1.6 | 9.8 / 1.6 | 9.8 / 1.6 | 9.8 / 1.6 |
| `mathri_exp2f_cr_x16` | 26.9 / 0.94 | 26.9 / 0.95 | 26.8 / 0.94 | 27.2 / 0.95 |
| `mathri_exp2f_in` | 13.3 / 3.8 | 16.3 / 15.8 | 16.2 / 15.8 | 16.4 / 15.8 |
| libm `exp2f` | 25.4 / 6.9 | 25.4 / 7.0 | 25.4 / 6.8 | 25.4 / 6.9 |

The previous `mathri_exp2f_cr`, which took the directed modes from `mathri_exp2f_in` behind a mode switch, ran at 9.3 / 1.7 in round-to-nearest and 21.7 / 21.7 in round-down, and its `_x16` at 24.7 / 0.8 and 54.6 / 2.5: each write of MXCSR serializes, so in a directed mode the throughput fell to the latency. `mathri_exp2f_in` showed that cost in these runs: it switched to round-to-nearest and back (it no longer does, [Interval version](#interval-version)).

## Without FMA

Without FMA, `mathri_exp2f_p0` (and `mathri_exp2f_p1`, which it serves) runs a shorter kernel than the one of [Programs](#programs), in the shell and last rounding of `p0` (`e2nFn` in `Mathri/Exp2/F32/P0/NoFma/Fn.lean`; `Mathri.Exp2.F32.P0.NoFma.certified`):

    s  = x + 1.5·2^45;  r = x - (s - 1.5·2^45)      k = round(128x), |r| ≤ 1/256 in round-to-nearest
    te = T[k mod 128]·2^⌊k/128⌋                     exact: the power of two is built from the word of s
    q  = r·(C1 + r·C2)                               ≈ 2^r - 1
    y  = te + te·q

The table has twice the entries and the polynomial stops at degree 2, so `q` takes 3 dependent operations in place of 9. `T[j]` is the binary64 value nearest to 2<sup>j/128</sup>, `C1` and `C2` the binary64 values nearest to `ln 2` and `(ln 2)²/2`, written by [`tools/synth_exp2f_nf.py`](../tools/synth_exp2f_nf.py) into `Data.lean` and checked by the kernel (`E2nInst` in `Core.lean`: the table against 128th powers, the coefficients against the enclosure of ln 2). The error budget holds in every rounding mode (`Mathri/Exp2/F32/P0/NoFma/`):

* the reduction (`e2nRedM` in `Red.lean`): in any mode `s` lies between the multiples of `1/128` around `x + SH`, so `|r| ≤ 1/127`, and `r` is within 2<sup>-58</sup> of `x - k/128`;
* the polynomial (`e2nApprox` in `Poly.lean`): `r·(C1 + r·C2)` is within `2^-60 + 235·2^-33` of `2^r - 1` for `|r| ≤ 1/127` (the coefficients within 2<sup>-60</sup> of Taylor's, and Taylor's remainder through `Real.exp_bound`), and its three operations add at most 2<sup>-58</sup> in any mode (`e2nPolyM_real`);
* with the table's entries (`T[j]` within half an ulp) and the last product and sum, the core is within `240·2^-33` relative of `2^(k/128 + r)` (`e2nCoreM_spec` in `Core.lean`), and with the reduction's 2<sup>-58</sup> the kernel is within 2<sup>-25</sup>·2<sup>x</sup> of 2<sup>x</sup> on `(-150, 128)` (`e2nKerM_spec` in `Spec.lean`), which is at most half an ulp of binary32, and the last rounding `Mathri.F32.rndBF` is at least as close as round-to-nearest: faithful in every mode, with no axiom (`e2nFn_faithful`; theorem `Mathri.Exp2.F32.P0.NoFma.any`).

The previous FMA-free `p0` ran the kernel of [Programs](#programs) (degree 5, within 2<sup>-45</sup>) and stayed within about half an ulp; this one spends the budget of faithful rounding and reaches 1.0000 ulp (rounded to four digits) in the exhaustive tests, in each of the four modes.

On an AMD Zen 5 (Ryzen 7 9700X, GCC 15 `-O2 -march=native`, `tests/bench_table.c` with `-DMATHRI_BENCH_REPS=20 -DMATHRI_BENCH_PASSES=20 -DMATHRI_BENCH_SHUFFLE=0`, the minimum of four alternating runs on a loaded machine; RD: `-DMATHRI_BENCH_RM=FE_DOWNWARD -frounding-math`), latency / throughput in ns; an asterisk marks a cell whose two best runs differ by more than 15%:

| Function | RN | RD |
|---|---|---|
| `mathri_exp2f_p0` without FMA | 6.9 / 1.3 | 8.9 / 2.3 |
| `mathri_exp2f_p0_x16` without FMA | 21.8 / 0.60 | 24.3 / 0.77 |
| the previous FMA-free `p0` | 10.1 / 1.8 | 11.9 / 2.7 |
| the previous FMA-free `p0_x16` | 21.7 / 0.64 | 24.2 / 0.81 |
| `mathri_exp2f_p0` with FMA | 8.2 / 1.6 | 10.2 / 2.9* |
| `mathri_exp2f_p0_x16` with FMA | 23.6 / 0.76* | 26.0 / 1.1 |
| `mathri_exp2f_p1` with FMA | 6.0 / 1.2 | 10.2 / 2.5* |
| libm `exp2f` | 25.4 / 7.0 | 26.3 / 7.1 |

Without FMA `mathri_exp2f_p1` was not compiled before; it now runs this `p0`.

### `p6` and `p16` without FMA

Without FMA, `mathri_exp2f_p6` and `mathri_exp2f_p16` keep the fast path and degrees of [`p6` and `p16`](#p6-and-p16-in-binary32) and replace each FMA of Horner's scheme by a rounded product and a rounded sum (`hornerNF` and `e2pKN` in `Mathri/Exp2/F32/NoFma/PnPoly.lean`; `Mathri.Exp2.F32.P6.NoFma.certified`, `Mathri.Exp2.F32.P16.NoFma.certified`); the reduction and the scaling have no FMA already. `hornerNE` bounds the error of the extra roundings on `|r| ≤ 1/2` with coefficients up to 2, and `tools/synth_expf32_pn.py --nofma` fits against that bound and writes the certificates (`Mathri/Exp2/F32/P6/NoFma/Cert.lean`, `Mathri/Exp2/F32/P16/NoFma/Cert.lean`): degree 4 is within 59.46·2<sup>-24</sup> of 2<sup>r</sup> (49.55 on the grid), degree 2 within 39531·2<sup>-24</sup>. So the fast paths are within 59.5 and 39531 ulp of 2<sup>x</sup> (`Mathri.Exp2.e2pLFn_spec`, generic in the kernel). The exhaustive test finds at most 43.0 and 27524 ulp, with the SPMD versions identical lane by lane.

Outside round-to-nearest they return the FMA-free `mathri_exp2f_p0_dir`, as the programs with FMA return theirs, with no rounding-mode guard (`MATHRI_RM_ALT`; `Mathri.Registry.exp2f_p6nf_any` and `exp2f_p16nf_any` in `Mathri.Registry.altModes32NoFma`). With the guard, which runs the program again in round-to-nearest, the scalar functions took about 15 / 15 ns in round-down.

On the Zen 5 of [Without FMA](#without-fma) (the minimum of four alternating runs), latency / throughput in ns, by program (`MATHRI_IMPLS`):

| Program | RN | RD |
|---|---|---|
| the degree-2 program (`mathri_exp2f_p16`) without FMA | 5.1 / 1.3* | 9.4 / 2.5* |
| its `_x16` | 9.6 / 0.12* | 30.9 / 1.1* |
| the degree-4 program without FMA | 7.3 / 1.1* | 9.4 / 2.5* |
| its `_x16` (`mathri_exp2f_p6_x16`) | 12.6 / 0.14 | 31.4 / 1.1 |
| `mathri_exp2f_p0` without FMA (and `mathri_exp2f_p6`) | 7.3 / 1.4* | 9.4 / 2.6* |
| `mathri_exp2f_p0_x16` without FMA | 23.6 / 0.64* | 26.3 / 0.94 |
| `mathri_exp2f_p16` with FMA | 4.5 / 1.4* | 10.7 / 2.7* |
| `mathri_exp2f_p16_x16` with FMA | 9.3 / 0.11* | 32.4 / 1.3 |
| `mathri_exp2f_p6` with FMA | 6.0 / 1.4* | 11.0 / 4.5 |
| `mathri_exp2f_p6_x16` with FMA | 11.0 / 0.13* | 33.2 / 1.4 |

In scalar code the FMA-free `p0` has the latency of the FMA-free degree-4 program (in an earlier series it was faster: 6.9 against 7.7 ns), with less throughput (1.4 against 1.1 ns), and it is faithful, so `mathri_exp2f_p6` runs `p0` there and the degree-4 program only in its SPMD versions (`Mathri.Registry.rungAt`), where it is several times faster than `p0`. The degree-2 program is faster than `p0` in round-to-nearest; `mathri_exp2f_p16` runs it, in scalar code and SPMD. In round-down the SPMD versions, which test the mode on every call and then run the FMA-free `p0`'s own SPMD version, take a few ns more than that version, as those with FMA do.
