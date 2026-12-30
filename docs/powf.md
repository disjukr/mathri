# `mathri_powf_*`, `mathri_pownf_*`, `mathri_powrf_*`: binary32 powers

`powf(x, y)`, `pownf(x, n)` (`n` an `int64_t`) and `powrf(x, y)` of C23 (F.10.4.5–F.10.4.7). Each has its public names: `_cr` runs the correctly rounded program, `_pN` the faithful one.

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `x`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `powf` | (0, π/2] × [-4, 4] | 71.0 / 8.9 | 71.0 / 9.0 | 71.0 / 9.0 | 71.0 / 9.1 |
| | All (log-uniform) | 80.1 / 15.1 | 80.0 / 15.2 | 79.9 / 15.1 | 79.9 / 15.2 |
| glibc `powf` | (0, π/2] × [-4, 4] | 65.5 / 9.4 | 65.5 / 9.3 | 65.6 / 9.4 | 65.5 / 9.4 |
| | All (log-uniform) | 78.8 / 43.9 | 78.3 / 43.8 | 78.3 / 43.8 | 78.7 / 43.7 |
| musl `powf` | (0, π/2] × [-4, 4] | 69.1 / 10.7 | 69.2 / 10.7 | 69.2 / 10.7 | 69.2 / 10.7 |
| | All (log-uniform) | 85.2 / 49.4 | 85.3 / 49.1 | 85.3 / 49.3 | 85.2 / 49.3 |
| LLVM-libc `powf` | (0, π/2] × [-4, 4] | 89.0 / 18.4 | 88.8 / 18.9 | 88.8 / 18.9 | 88.8 / 18.9 |
| | All (log-uniform) | 117 / 86.8 | 226 / 169 | 225 / 168 | 226 / 170 |
| CORE-MATH `powf` | (0, π/2] × [-4, 4] | 86.1 / 35.7 | 84.3 / 34.1 | 85.4 / 34.1 | 84.4 / 34.1 |
| | All (log-uniform) | 80.7 / 60.1 | 79.4 / 58.0 | 79.4 / 58.0 | 79.4 / 57.9 |
| Cephes `powf` | (0, π/2] × [-4, 4] | 282 / 190 | 282 / 190 | 282 / 190 | 282 / 190 |
| | All (log-uniform) | 225 / 178 | 221 / 178 | 225 / 178 | 223 / 183 |
| Metallic `powf` | (0, π/2] × [-4, 4] | 93.3 / 24.3 | 93.5 / 25.2 | 93.4 / 24.4 | 93.4 / 24.3 |
| | All (log-uniform) | 94.1 / 53.0 | 94.1 / 53.7 | 93.7 / 53.3 | 93.9 / 53.2 |
| pxfm `f_powf` | (0, π/2] × [-4, 4] | 83.2 / 12.5 | 83.2 / 12.5 | 83.5 / 12.5 | 83.2 / 12.5 |
| | All (log-uniform) | 93.4 / 31.3 | 135 / 89.8 | 133 / 85.1 | 135 / 89.5 |
| `mathri_powf_cr` | (0, π/2] × [-4, 4] | 71.8 / 11.1<br>(82.5 / 13.0) | 87.3 / 15.3<br>(94.7 / 17.2) | 87.3 / 15.3<br>(94.7 / 17.2) | 87.3 / 15.3<br>(94.7 / 17.2) |
| | All (log-uniform) | 72.3 / 11.7<br>(83.0 / 13.7) | 73.3 / 23.8<br>(81.2 / 26.6) | 73.3 / 23.8<br>(81.2 / 26.7) | 73.3 / 23.9<br>(81.2 / 26.8) |
| `mathri_powf_cr_x4` | (0, π/2] × [-4, 4] | 92.0 / 10.8<br>(103 / 12.5) | 107 / 13.4<br>(115 / 15.2) | 107 / 13.4<br>(115 / 15.2) | 107 / 13.4<br>(115 / 15.2) |
| | All (log-uniform) | 94.3 / 11.5<br>(105 / 13.3) | 123 / 20.9<br>(130 / 22.5) | 123 / 20.9<br>(131 / 22.6) | 123 / 20.9<br>(131 / 22.6) |
| `mathri_powf_cr_x8` | (0, π/2] × [-4, 4] | 120 / 9.3<br>(133 / 10.8) | 145 / 11.2<br>(153 / 12.2) | 145 / 11.1<br>(153 / 12.2) | 145 / 11.1<br>(153 / 12.2) |
| | All (log-uniform) | 125 / 10.2<br>(138 / 11.7) | 171 / 16.6<br>(180 / 17.6) | 172 / 16.6<br>(180 / 17.6) | 172 / 16.6<br>(181 / 17.7) |
| `mathri_powf_cr_x16` | (0, π/2] × [-4, 4] | 150 / 8.5<br>(168 / 9.5) | 185 / 10.1<br>(198 / 10.9) | 185 / 10.1<br>(198 / 10.9) | 185 / 10.1<br>(197 / 10.9) |
| | All (log-uniform) | 171 / 9.9<br>(189 / 10.9) | 251 / 14.2<br>(263 / 15.1) | 251 / 14.2<br>(264 / 15.1) | 251 / 14.2<br>(264 / 15.1) |
| `mathri_powf_p0_f64` | (0, π/2] × [-4, 4] | 73.9 / 9.4<br>(79.8 / 11.0) | 98.9 / 15.8<br>(106 / 17.7) | 98.9 / 15.8<br>(106 / 17.7) | 98.9 / 15.8<br>(106 / 17.7) |
| | All (log-uniform) | 74.3 / 10.0<br>(80.9 / 11.6) | 99.8 / 17.6<br>(107 / 19.6) | 99.8 / 17.6<br>(107 / 19.6) | 99.8 / 17.6<br>(107 / 19.6) |
| `mathri_powf_p0_f64_x4` | (0, π/2] × [-4, 4] | 90.7 / 7.8<br>(99.5 / 9.3) | 112 / 13.1<br>(121 / 15.2) | 112 / 13.1<br>(121 / 15.2) | 112 / 13.1<br>(121 / 15.2) |
| | All (log-uniform) | 92.7 / 8.6<br>(102 / 10.2) | 120 / 15.5<br>(129 / 17.6) | 120 / 15.5<br>(129 / 17.6) | 120 / 15.5<br>(129 / 17.6) |
| `mathri_powf_p0_f64_x8` | (0, π/2] × [-4, 4] | 119 / 7.8<br>(128 / 8.4) | 152 / 11.5<br>(160 / 12.5) | 152 / 11.5<br>(160 / 12.5) | 151 / 11.5<br>(160 / 12.6) |
| | All (log-uniform) | 124 / 8.6<br>(132 / 9.3) | 166 / 13.7<br>(175 / 14.7) | 166 / 13.7<br>(175 / 14.7) | 165 / 13.7<br>(175 / 14.7) |
| `mathri_powf_p0_f64_x16` | (0, π/2] × [-4, 4] | 136 / 6.5<br>(155 / 7.5) | 186 / 9.8<br>(199 / 10.5) | 186 / 9.8<br>(199 / 10.5) | 186 / 9.8<br>(199 / 10.5) |
| | All (log-uniform) | 152 / 7.7<br>(170 / 8.9) | 215 / 12.1<br>(230 / 12.7) | 215 / 12.0<br>(230 / 12.8) | 215 / 12.1<br>(230 / 12.7) |
| `mathri_powf_p7` | (0, π/2] × [-4, 4] | 69.1 / 9.0<br>(76.7 / 10.1) | 98.9 / 15.8<br>(106 / 17.7) | 98.9 / 15.8<br>(106 / 17.7) | 98.9 / 15.8<br>(106 / 17.7) |
| | All (log-uniform) | 69.5 / 9.6<br>(77.1 / 10.7) | 99.7 / 17.6<br>(107 / 19.6) | 99.8 / 17.6<br>(107 / 19.6) | 99.8 / 17.6<br>(107 / 19.6) |
| `mathri_powf_p7_x4` | (0, π/2] × [-4, 4] | 88.0 / 7.5<br>(96.0 / 8.4) | 112 / 13.1<br>(121 / 15.2) | 112 / 13.1<br>(121 / 15.2) | 112 / 13.2<br>(121 / 15.2) |
| | All (log-uniform) | 90.1 / 8.3<br>(98.1 / 9.2) | 120 / 15.5<br>(129 / 17.6) | 120 / 15.5<br>(129 / 17.6) | 120 / 15.5<br>(129 / 17.6) |
| `mathri_powf_p7_x8` | (0, π/2] × [-4, 4] | 113 / 7.3<br>(123 / 7.8) | 151 / 11.2<br>(160 / 12.3) | 151 / 11.2<br>(160 / 12.3) | 151 / 11.2<br>(160 / 12.4) |
| | All (log-uniform) | 119 / 8.0<br>(128 / 8.8) | 165 / 13.5<br>(175 / 14.7) | 165 / 13.5<br>(175 / 14.7) | 165 / 13.5<br>(175 / 14.7) |
| `mathri_powf_p7_x16` | (0, π/2] × [-4, 4] | 131 / 6.3<br>(142 / 6.8) | 186 / 9.8<br>(198 / 10.5) | 186 / 9.9<br>(198 / 10.6) | 186 / 9.8<br>(198 / 10.6) |
| | All (log-uniform) | 147 / 7.5<br>(158 / 8.1) | 216 / 12.0<br>(230 / 12.8) | 216 / 12.0<br>(230 / 12.8) | 215 / 11.9<br>(230 / 12.8) |
| `mathri_powf_p9_x4` | (0, π/2] × [-4, 4] | 75.8 / 5.9<br>(107 / 9.7) | 114 / 13.5<br>(124 / 15.7) | 114 / 13.5<br>(124 / 15.6) | 114 / 13.5<br>(124 / 15.7) |
| | All (log-uniform) | 251 / 57.8<br>(304 / 68.5) | 122 / 15.9<br>(132 / 18.1) | 122 / 15.9<br>(132 / 18.1) | 122 / 15.9<br>(132 / 18.1) |
| `mathri_powf_p9_x8` | (0, π/2] × [-4, 4] | 103 / 5.6<br>(137 / 8.4) | 151 / 11.2<br>(160 / 12.6) | 151 / 11.2<br>(160 / 12.6) | 151 / 11.2<br>(160 / 12.6) |
| | All (log-uniform) | 451 / 53.7<br>(525 / 62.2) | 165 / 13.4<br>(175 / 14.7) | 165 / 13.4<br>(175 / 14.7) | 165 / 13.4<br>(175 / 14.7) |
| `mathri_powf_p9_x16` | (0, π/2] × [-4, 4] | 118 / 5.1<br>(159 / 7.7) | 185 / 9.8<br>(199 / 10.7) | 186 / 9.8<br>(199 / 10.7) | 185 / 9.8<br>(199 / 10.7) |
| | All (log-uniform) | 845 / 52.1<br>(981 / 60.8) | 214 / 12.0<br>(230 / 12.9) | 214 / 12.0<br>(230 / 13.0) | 214 / 12.0<br>(230 / 13.0) |
| `mathri_powf_p14_x4` | (0, π/2] × [-4, 4] | 65.9 / 4.8<br>(88.0 / 5.8) | 114 / 13.5<br>(121 / 15.2) | 114 / 13.5<br>(121 / 15.2) | 114 / 13.6<br>(121 / 15.2) |
| | All (log-uniform) | 241 / 55.6<br>(115 / 16.6) | 122 / 15.9<br>(129 / 17.6) | 122 / 15.9<br>(129 / 17.6) | 122 / 15.9<br>(129 / 17.6) |
| `mathri_powf_p14_x8` | (0, π/2] × [-4, 4] | 90.2 / 4.6<br>(114 / 5.6) | 151 / 11.2<br>(161 / 12.7) | 151 / 11.2<br>(160 / 12.5) | 151 / 11.2<br>(160 / 12.6) |
| | All (log-uniform) | 442 / 52.2<br>(156 / 13.8) | 165 / 13.4<br>(175 / 14.8) | 165 / 13.4<br>(175 / 14.8) | 165 / 13.4<br>(175 / 14.8) |
| `mathri_powf_p14_x16` | (0, π/2] × [-4, 4] | 105 / 4.1<br>(128 / 4.7) | 186 / 9.8<br>(198 / 10.6) | 186 / 9.8<br>(198 / 10.6) | 185 / 9.8<br>(198 / 10.6) |
| | All (log-uniform) | 827 / 51.9<br>(227 / 12.8) | 215 / 11.9<br>(229 / 12.8) | 214 / 12.0<br>(230 / 12.8) | 215 / 11.9<br>(230 / 12.8) |
| `mathri_powf_p14_f64` | (0, π/2] × [-4, 4] | 68.6 / 8.6<br>(74.4 / 9.2) | 101 / 16.1<br>(106 / 17.7) | 101 / 16.1<br>(106 / 17.7) | 101 / 16.1<br>(106 / 17.7) |
| | All (log-uniform) | 69.0 / 9.2<br>(74.9 / 9.9) | 102 / 17.9<br>(107 / 19.6) | 102 / 17.9<br>(107 / 19.6) | 102 / 17.9<br>(107 / 19.6) |
| `mathri_powf_in` | (0, π/2] × [-4, 4] | 75.3 / 12.3<br>(87.1 / 14.2) | 162 / 162<br>(115 / 27.1) | 162 / 162<br>(115 / 27.1) | 162 / 162<br>(115 / 27.1) |
| | All (log-uniform) | 81.4 / 53.7<br>(88.8 / 58.3) | 163 / 163<br>(91.6 / 67.6) | 163 / 163<br>(91.3 / 67.6) | 163 / 163<br>(91.3 / 67.4) |
| `mathri_powf_in_x4` | (0, π/2] × [-4, 4] | 86.0 / 11.1<br>(97.7 / 13.1) | 189 / 47.9<br>(155 / 24.4) | 189 / 47.8<br>(155 / 24.4) | 189 / 47.8<br>(155 / 24.4) |
| | All (log-uniform) | 158 / 36.6<br>(168 / 39.0) | 260 / 65.4<br>(168 / 33.5) | 260 / 65.3<br>(168 / 33.4) | 260 / 65.4<br>(168 / 33.4) |
| `mathri_powf_in_x8` | (0, π/2] × [-4, 4] | 118 / 10.2<br>(131 / 11.6) | 212 / 27.2<br>(198 / 20.1) | 211 / 27.2<br>(199 / 20.1) | 211 / 27.2<br>(199 / 20.1) |
| | All (log-uniform) | 266 / 31.8<br>(281 / 33.4) | 369 / 45.9<br>(212 / 23.2) | 368 / 46.0<br>(212 / 23.2) | 369 / 46.0<br>(212 / 23.2) |
| `mathri_powf_in_x16` | (0, π/2] × [-4, 4] | 161 / 9.3<br>(177 / 10.3) | 272 / 16.8<br>(309 / 18.5) | 272 / 16.8<br>(309 / 18.6) | 273 / 16.8<br>(309 / 18.5) |
| | All (log-uniform) | 523 / 32.3<br>(538 / 33.3) | 644 / 40.1<br>(345 / 21.0) | 643 / 40.2<br>(346 / 21.0) | 643 / 40.2<br>(345 / 21.0) |
| Cephes `powif` | (0, π/2] × {-4, …, 4} | 63.6 / 30.8 | 64.9 / 30.6 | 63.8 / 30.5 | 63.7 / 30.5 |
| `mathri_pownf_cr` | (0, π/2] × {-4, …, 4} | 73.2 / 10.6<br>(83.5 / 12.9) | 63.8 / 20.3<br>(194 / 194) | 63.8 / 20.4<br>(195 / 195) | 63.8 / 20.3<br>(194 / 196) |
| | All (log-uniform) | 73.4 / 11.1<br>(83.9 / 13.3) | 55.0 / 42.1<br>(218 / 218) | 54.9 / 42.0<br>(219 / 218) | 54.8 / 42.0<br>(222 / 222) |
| `mathri_pownf_cr_x4` | (0, π/2] × {-4, …, 4} | 93.3 / 10.5<br>(106 / 12.2) | 132 / 20.2<br>(208 / 52.7) | 132 / 20.2<br>(208 / 52.5) | 132 / 20.2<br>(210 / 53.1) |
| | All (log-uniform) | 94.9 / 11.1<br>(108 / 12.8) | 91.7 / 15.8<br>(309 / 77.4) | 91.7 / 15.8<br>(310 / 77.7) | 91.5 / 15.8<br>(312 / 78.1) |
| `mathri_pownf_cr_x8` | (0, π/2] × {-4, …, 4} | 120 / 9.1<br>(134 / 10.5) | 189 / 18.6<br>(265 / 31.4) | 189 / 18.6<br>(265 / 31.5) | 189 / 18.6<br>(274 / 32.8) |
| | All (log-uniform) | 123 / 9.7<br>(137 / 11.1) | 147 / 14.5<br>(543 / 66.4) | 147 / 14.5<br>(545 / 66.5) | 147 / 14.5<br>(554 / 67.9) |
| `mathri_pownf_cr_x16` | (0, π/2] × {-4, …, 4} | 146 / 8.2<br>(166 / 9.3) | 290 / 16.8<br>(365 / 22.6) | 290 / 16.8<br>(365 / 22.7) | 290 / 16.7<br>(373 / 23.2) |
| | All (log-uniform) | 158 / 9.1<br>(178 / 10.2) | 264 / 15.6<br>(1052 / 65.5) | 264 / 15.5<br>(1055 / 65.6) | 264 / 15.4<br>(1063 / 66.4) |
| `mathri_pownf_p0_f64` | (0, π/2] × {-4, …, 4} | 72.7 / 9.1<br>(81.0 / 10.6) | 64.7 / 16.2<br>(70.1 / 17.6) | 64.7 / 16.2<br>(70.1 / 17.6) | 64.7 / 16.2<br>(70.0 / 17.6) |
| | All (log-uniform) | 72.6 / 9.4<br>(81.1 / 11.1) | 53.7 / 40.9<br>(58.5 / 46.2) | 53.8 / 40.9<br>(58.6 / 46.2) | 53.8 / 40.9<br>(58.6 / 46.0) |
| `mathri_pownf_p0_f64_x4` | (0, π/2] × {-4, …, 4} | 92.8 / 7.7<br>(102 / 8.8) | 123 / 18.1<br>(131 / 19.4) | 123 / 18.1<br>(131 / 19.4) | 123 / 18.1<br>(131 / 19.4) |
| | All (log-uniform) | 93.5 / 8.1<br>(102 / 9.3) | 86.0 / 12.5<br>(94.3 / 13.8) | 85.9 / 12.5<br>(94.0 / 13.8) | 85.9 / 12.5<br>(94.3 / 13.8) |
| `mathri_pownf_p0_f64_x8` | (0, π/2] × {-4, …, 4} | 120 / 7.3<br>(129 / 8.3) | 170 / 14.9<br>(184 / 16.1) | 170 / 14.9<br>(184 / 16.1) | 170 / 14.9<br>(184 / 16.1) |
| | All (log-uniform) | 122 / 7.8<br>(130 / 8.8) | 134 / 11.4<br>(143 / 12.2) | 133 / 11.4<br>(143 / 12.2) | 134 / 11.4<br>(143 / 12.2) |
| `mathri_pownf_p0_f64_x16` | (0, π/2] × {-4, …, 4} | 133 / 6.4<br>(147 / 7.2) | 235 / 13.5<br>(250 / 14.1) | 234 / 13.5<br>(250 / 14.1) | 234 / 13.4<br>(249 / 14.1) |
| | All (log-uniform) | 140 / 7.0<br>(155 / 7.8) | 209 / 11.9<br>(222 / 13.1) | 209 / 11.8<br>(222 / 12.9) | 208 / 11.8<br>(222 / 13.0) |
| `mathri_pownf_p7` | (0, π/2] × {-4, …, 4} | 70.5 / 8.4<br>(77.6 / 9.6) | 64.7 / 16.2<br>(70.1 / 17.6) | 64.8 / 16.2<br>(70.0 / 17.6) | 64.7 / 16.2<br>(70.0 / 17.6) |
| | All (log-uniform) | 70.5 / 8.8<br>(77.6 / 10.0) | 53.7 / 40.9<br>(58.5 / 46.0) | 53.7 / 40.8<br>(58.4 / 46.1) | 53.7 / 40.9<br>(58.5 / 46.1) |
| `mathri_pownf_p7_x4` | (0, π/2] × {-4, …, 4} | 90.0 / 7.3<br>(98.2 / 8.2) | 123 / 18.1<br>(132 / 19.4) | 123 / 18.1<br>(131 / 19.4) | 123 / 18.1<br>(131 / 19.4) |
| | All (log-uniform) | 90.7 / 7.7<br>(99.0 / 8.6) | 85.8 / 12.5<br>(94.3 / 13.9) | 85.8 / 12.5<br>(94.3 / 14.0) | 85.6 / 12.5<br>(94.3 / 13.9) |
| `mathri_pownf_p7_x8` | (0, π/2] × {-4, …, 4} | 115 / 6.9<br>(123 / 7.6) | 170 / 14.9<br>(184 / 16.1) | 170 / 14.9<br>(184 / 16.1) | 170 / 14.9<br>(184 / 16.1) |
| | All (log-uniform) | 117 / 7.3<br>(126 / 8.1) | 134 / 11.4<br>(143 / 12.2) | 133 / 11.4<br>(143 / 12.2) | 134 / 11.4<br>(143 / 12.2) |
| `mathri_pownf_p7_x16` | (0, π/2] × {-4, …, 4} | 131 / 6.2<br>(141 / 6.8) | 231 / 12.9<br>(250 / 13.9) | 232 / 12.8<br>(250 / 13.9) | 231 / 12.9<br>(251 / 13.9) |
| | All (log-uniform) | 138 / 6.8<br>(148 / 7.4) | 206 / 11.7<br>(220 / 12.7) | 206 / 11.6<br>(220 / 12.6) | 206 / 11.6<br>(220 / 12.6) |
| `mathri_pownf_p9_x4` | (0, π/2] × {-4, …, 4} | 79.3 / 7.7<br>(—) | 129 / 18.7<br>(—) | 129 / 18.7<br>(—) | 129 / 18.7<br>(—) |
| | All (log-uniform) | 301 / 73.7<br>(—) | 89.2 / 13.0<br>(—) | 89.4 / 13.0<br>(—) | 89.3 / 12.9<br>(—) |
| `mathri_pownf_p9_x8` | (0, π/2] × {-4, …, 4} | 109 / 7.3<br>(—) | 171 / 15.1<br>(—) | 171 / 15.1<br>(—) | 171 / 15.1<br>(—) |
| | All (log-uniform) | 631 / 77.0<br>(—) | 135 / 11.4<br>(—) | 136 / 11.4<br>(—) | 136 / 11.4<br>(—) |
| `mathri_pownf_p9_x16` | (0, π/2] × {-4, …, 4} | 138 / 7.0<br>(—) | 231 / 12.9<br>(—) | 231 / 13.0<br>(—) | 231 / 12.9<br>(—) |
| | All (log-uniform) | 1253 / 78.2<br>(—) | 206 / 11.7<br>(—) | 206 / 11.7<br>(—) | 206 / 11.7<br>(—) |
| `mathri_pownf_p14_x4` | (0, π/2] × {-4, …, 4} | 69.0 / 6.6<br>(92.0 / 7.8) | 125 / 18.1<br>(131 / 19.4) | 125 / 18.1<br>(131 / 19.4) | 125 / 18.1<br>(132 / 19.4) |
| | All (log-uniform) | 295 / 71.9<br>(131 / 16.9) | 87.2 / 12.5<br>(94.5 / 14.0) | 87.1 / 12.5<br>(94.5 / 14.0) | 87.1 / 12.5<br>(94.6 / 13.9) |
| `mathri_pownf_p14_x8` | (0, π/2] × {-4, …, 4} | 96.3 / 6.2<br>(120 / 7.5) | 170 / 14.9<br>(184 / 16.1) | 170 / 14.9<br>(184 / 16.1) | 170 / 14.9<br>(184 / 16.1) |
| | All (log-uniform) | 622 / 76.5<br>(169 / 14.9) | 134 / 11.4<br>(144 / 12.3) | 134 / 11.4<br>(144 / 12.3) | 134 / 11.3<br>(144 / 12.3) |
| `mathri_pownf_p14_x16` | (0, π/2] × {-4, …, 4} | 118 / 6.0<br>(139 / 6.7) | 233 / 12.9<br>(245 / 13.8) | 233 / 13.0<br>(246 / 13.8) | 233 / 12.9<br>(246 / 13.7) |
| | All (log-uniform) | 1239 / 77.2<br>(241 / 13.8) | 208 / 11.6<br>(219 / 12.5) | 207 / 11.6<br>(218 / 12.5) | 208 / 11.6<br>(219 / 12.5) |
| `mathri_pownf_p14_f64` | (0, π/2] × {-4, …, 4} | 71.5 / 8.2<br>(75.2 / 9.0) | 64.8 / 16.2<br>(70.3 / 17.7) | 64.8 / 16.2<br>(70.3 / 17.7) | 64.7 / 16.2<br>(70.2 / 17.7) |
| | All (log-uniform) | 71.5 / 8.6<br>(75.3 / 9.4) | 53.8 / 41.0<br>(58.7 / 46.2) | 53.8 / 41.0<br>(58.6 / 46.3) | 53.9 / 41.1<br>(58.6 / 46.3) |
| `mathri_pownf_in` | (0, π/2] × {-4, …, 4} | 47.8 / 14.3<br>(55.6 / 15.5) | 158 / 158<br>(167 / 168) | 158 / 158<br>(167 / 168) | 158 / 158<br>(167 / 168) |
| | All (log-uniform) | 74.2 / 47.3<br>(79.1 / 47.9) | 169 / 168<br>(173 / 173) | 168 / 168<br>(173 / 173) | 168 / 168<br>(173 / 173) |
| `mathri_pownf_in_x4` | (0, π/2] × {-4, …, 4} | 91.3 / 12.8<br>(103 / 14.9) | 191 / 48.8<br>(203 / 51.8) | 190 / 48.7<br>(203 / 51.8) | 191 / 48.8<br>(203 / 51.9) |
| | All (log-uniform) | 207 / 51.2<br>(205 / 50.3) | 307 / 77.0<br>(306 / 76.9) | 306 / 76.9<br>(306 / 76.9) | 307 / 77.0<br>(306 / 76.9) |
| `mathri_pownf_in_x8` | (0, π/2] × {-4, …, 4} | 124 / 11.8<br>(143 / 13.5) | 226 / 27.9<br>(244 / 30.0) | 226 / 27.9<br>(245 / 30.0) | 226 / 28.0<br>(245 / 29.9) |
| | All (log-uniform) | 415 / 50.9<br>(421 / 51.6) | 514 / 63.6<br>(522 / 64.7) | 514 / 63.8<br>(524 / 64.7) | 514 / 63.7<br>(523 / 64.8) |
| `mathri_pownf_in_x16` | (0, π/2] × {-4, …, 4} | 181 / 10.6<br>(197 / 11.6) | 321 / 20.0<br>(335 / 21.1) | 320 / 19.9<br>(335 / 21.0) | 321 / 20.0<br>(335 / 21.0) |
| | All (log-uniform) | 867 / 53.9<br>(877 / 54.8) | 997 / 62.6<br>(1023 / 63.9) | 995 / 62.3<br>(1022 / 64.1) | 994 / 62.3<br>(1024 / 64.2) |
| `mathri_powrf_cr` | (0, π/2] × [-4, 4] | 70.3 / 10.4<br>(83.0 / 12.4) | 85.7 / 14.4<br>(92.8 / 16.3) | 85.7 / 14.4<br>(92.7 / 16.3) | 85.7 / 14.4<br>(92.8 / 16.3) |
| | All (log-uniform) | 70.6 / 10.7<br>(83.3 / 12.8) | 70.9 / 22.3<br>(78.2 / 24.2) | 70.9 / 22.2<br>(78.2 / 24.2) | 70.9 / 22.3<br>(78.2 / 24.2) |
| `mathri_powrf_cr_x4` | (0, π/2] × [-4, 4] | 89.8 / 10.2<br>(101 / 11.7) | 107 / 13.3<br>(114 / 14.5) | 107 / 13.3<br>(114 / 14.5) | 107 / 13.3<br>(114 / 14.6) |
| | All (log-uniform) | 91.2 / 10.6<br>(103 / 12.2) | 119 / 19.4<br>(126 / 21.1) | 119 / 19.5<br>(126 / 21.1) | 118 / 19.4<br>(126 / 21.0) |
| `mathri_powrf_cr_x8` | (0, π/2] × [-4, 4] | 117 / 9.0<br>(131 / 10.4) | 144 / 10.9<br>(153 / 11.9) | 144 / 10.9<br>(153 / 12.0) | 144 / 10.9<br>(152 / 12.0) |
| | All (log-uniform) | 119 / 9.4<br>(133 / 10.9) | 160 / 15.0<br>(169 / 16.0) | 160 / 15.1<br>(169 / 16.0) | 160 / 15.0<br>(169 / 16.1) |
| `mathri_powrf_cr_x16` | (0, π/2] × [-4, 4] | 143 / 8.2<br>(162 / 9.2) | 180 / 9.9<br>(194 / 10.7) | 180 / 9.9<br>(194 / 10.7) | 180 / 9.9<br>(194 / 10.7) |
| | All (log-uniform) | 154 / 8.8<br>(172 / 10.0) | 226 / 12.7<br>(238 / 13.6) | 225 / 12.7<br>(238 / 13.6) | 226 / 12.7<br>(238 / 13.6) |
| `mathri_powrf_p0_f64` | (0, π/2] × [-4, 4] | 70.2 / 8.6<br>(78.1 / 10.2) | 96.8 / 15.0<br>(104 / 16.9) | 96.8 / 15.0<br>(104 / 16.9) | 96.9 / 15.0<br>(104 / 16.9) |
| | All (log-uniform) | 70.5 / 8.9<br>(78.4 / 10.5) | 97.3 / 15.9<br>(105 / 17.8) | 97.3 / 15.9<br>(105 / 17.8) | 97.3 / 15.9<br>(105 / 17.8) |
| `mathri_powrf_p0_f64_x4` | (0, π/2] × [-4, 4] | 89.4 / 7.5<br>(98.2 / 8.8) | 113 / 13.3<br>(121 / 14.7) | 113 / 13.3<br>(121 / 14.7) | 113 / 13.3<br>(121 / 14.7) |
| | All (log-uniform) | 90.2 / 7.8<br>(99.3 / 9.1) | 117 / 14.4<br>(125 / 15.8) | 117 / 14.4<br>(125 / 15.7) | 117 / 14.4<br>(125 / 15.8) |
| `mathri_powrf_p0_f64_x8` | (0, π/2] × [-4, 4] | 115 / 7.3<br>(125 / 8.1) | 152 / 11.2<br>(159 / 12.2) | 152 / 11.2<br>(160 / 12.2) | 153 / 11.3<br>(160 / 12.2) |
| | All (log-uniform) | 117 / 7.5<br>(127 / 8.5) | 158 / 12.3<br>(166 / 13.2) | 158 / 12.3<br>(167 / 13.2) | 158 / 12.2<br>(166 / 13.2) |
| `mathri_powrf_p0_f64_x16` | (0, π/2] × [-4, 4] | 130 / 6.2<br>(146 / 7.2) | 181 / 9.6<br>(194 / 10.3) | 181 / 9.6<br>(194 / 10.3) | 181 / 9.6<br>(194 / 10.3) |
| | All (log-uniform) | 137 / 6.8<br>(153 / 7.8) | 195 / 10.6<br>(209 / 11.4) | 194 / 10.6<br>(208 / 11.4) | 194 / 10.6<br>(209 / 11.4) |
| `mathri_powrf_p7` | (0, π/2] × [-4, 4] | 67.4 / 8.2<br>(77.2 / 9.4) | 96.8 / 15.0<br>(104 / 16.9) | 96.9 / 15.0<br>(104 / 16.9) | 96.9 / 15.0<br>(104 / 16.8) |
| | All (log-uniform) | 67.7 / 8.5<br>(77.5 / 9.7) | 97.3 / 15.9<br>(105 / 17.8) | 97.3 / 15.9<br>(105 / 17.8) | 97.3 / 15.9<br>(105 / 17.8) |
| `mathri_powrf_p7_x4` | (0, π/2] × [-4, 4] | 86.6 / 7.1<br>(94.6 / 8.0) | 113 / 13.3<br>(121 / 14.6) | 113 / 13.3<br>(121 / 14.7) | 113 / 13.3<br>(121 / 14.6) |
| | All (log-uniform) | 87.5 / 7.4<br>(95.7 / 8.3) | 117 / 14.4<br>(125 / 15.8) | 117 / 14.4<br>(125 / 15.8) | 117 / 14.4<br>(125 / 15.8) |
| `mathri_powrf_p7_x8` | (0, π/2] × [-4, 4] | 112 / 6.6<br>(121 / 7.6) | 151 / 11.1<br>(161 / 12.4) | 150 / 11.1<br>(161 / 12.4) | 150 / 11.1<br>(161 / 12.5) |
| | All (log-uniform) | 114 / 7.0<br>(122 / 7.9) | 157 / 12.1<br>(167 / 13.3) | 157 / 12.1<br>(168 / 13.3) | 157 / 12.1<br>(167 / 13.3) |
| `mathri_powrf_p7_x16` | (0, π/2] × [-4, 4] | 127 / 6.0<br>(136 / 6.6) | 182 / 9.6<br>(194 / 10.3) | 181 / 9.6<br>(195 / 10.3) | 181 / 9.6<br>(194 / 10.3) |
| | All (log-uniform) | 132 / 6.5<br>(143 / 7.2) | 195 / 10.7<br>(209 / 11.3) | 195 / 10.7<br>(209 / 11.3) | 195 / 10.7<br>(209 / 11.3) |
| `mathri_powrf_p9_x4` | (0, π/2] × [-4, 4] | 75.8 / 5.9<br>(107 / 9.7) | 115 / 13.3<br>(124 / 15.0) | 115 / 13.3<br>(123 / 15.0) | 115 / 13.3<br>(123 / 14.9) |
| | All (log-uniform) | 232 / 52.0<br>(284 / 63.7) | 119 / 14.4<br>(127 / 16.1) | 119 / 14.4<br>(127 / 16.1) | 119 / 14.4<br>(127 / 16.1) |
| `mathri_powrf_p9_x8` | (0, π/2] × [-4, 4] | 103 / 5.6<br>(137 / 8.5) | 151 / 11.0<br>(159 / 12.5) | 151 / 11.0<br>(160 / 12.4) | 151 / 11.1<br>(160 / 12.4) |
| | All (log-uniform) | 418 / 49.0<br>(499 / 58.5) | 157 / 12.1<br>(166 / 13.2) | 157 / 12.1<br>(167 / 13.2) | 157 / 12.1<br>(166 / 13.2) |
| `mathri_powrf_p9_x16` | (0, π/2] × [-4, 4] | 119 / 5.1<br>(159 / 7.8) | 181 / 9.8<br>(194 / 10.4) | 181 / 9.7<br>(195 / 10.4) | 181 / 9.6<br>(194 / 10.4) |
| | All (log-uniform) | 767 / 47.4<br>(910 / 56.1) | 194 / 10.7<br>(209 / 11.4) | 195 / 10.6<br>(209 / 11.4) | 194 / 10.7<br>(209 / 11.4) |
| `mathri_powrf_p14_x4` | (0, π/2] × [-4, 4] | 65.7 / 4.8<br>(87.9 / 5.8) | 115 / 13.3<br>(121 / 14.6) | 115 / 13.3<br>(121 / 14.7) | 115 / 13.3<br>(121 / 14.6) |
| | All (log-uniform) | 224 / 49.7<br>(111 / 15.8) | 119 / 14.4<br>(125 / 15.7) | 119 / 14.4<br>(125 / 15.8) | 119 / 14.4<br>(125 / 15.8) |
| `mathri_powrf_p14_x8` | (0, π/2] × [-4, 4] | 89.9 / 4.6<br>(114 / 5.6) | 151 / 11.1<br>(159 / 12.2) | 151 / 11.1<br>(159 / 12.2) | 151 / 11.0<br>(159 / 12.1) |
| | All (log-uniform) | 407 / 47.7<br>(150 / 13.6) | 157 / 12.1<br>(166 / 13.2) | 157 / 12.1<br>(166 / 13.2) | 157 / 12.1<br>(167 / 13.2) |
| `mathri_powrf_p14_x16` | (0, π/2] × [-4, 4] | 105 / 4.0<br>(129 / 4.7) | 181 / 9.6<br>(194 / 10.3) | 181 / 9.6<br>(196 / 10.3) | 181 / 9.6<br>(195 / 10.3) |
| | All (log-uniform) | 751 / 46.2<br>(212 / 11.7) | 194 / 10.6<br>(209 / 11.4) | 194 / 10.6<br>(209 / 11.4) | 195 / 10.6<br>(209 / 11.4) |
| `mathri_powrf_p14_f64` | (0, π/2] × [-4, 4] | 66.7 / 8.0<br>(72.6 / 8.7) | 98.8 / 15.4<br>(104 / 17.0) | 98.8 / 15.4<br>(104 / 17.0) | 98.8 / 15.4<br>(104 / 17.0) |
| | All (log-uniform) | 67.0 / 8.3<br>(72.9 / 9.0) | 99.2 / 16.3<br>(105 / 17.8) | 99.2 / 16.3<br>(105 / 17.8) | 99.2 / 16.4<br>(105 / 17.8) |
| `mathri_powrf_in` | (0, π/2] × [-4, 4] | 75.3 / 12.2<br>(87.1 / 14.1) | 162 / 162<br>(115 / 27.0) | 162 / 162<br>(115 / 27.0) | 162 / 162<br>(115 / 27.0) |
| | All (log-uniform) | 78.5 / 48.6<br>(87.7 / 55.5) | 156 / 157<br>(83.9 / 65.1) | 157 / 157<br>(83.9 / 65.0) | 157 / 157<br>(84.0 / 65.1) |
| `mathri_powrf_in_x4` | (0, π/2] × [-4, 4] | 86.0 / 11.1<br>(97.8 / 13.1) | 189 / 47.9<br>(148 / 23.0) | 188 / 47.9<br>(148 / 22.9) | 188 / 47.9<br>(148 / 22.9) |
| | All (log-uniform) | 96.0 / 17.4<br>(106 / 19.2) | 197 / 49.7<br>(143 / 28.4) | 197 / 49.6<br>(143 / 28.4) | 197 / 49.7<br>(143 / 28.4) |
| `mathri_powrf_in_x8` | (0, π/2] × [-4, 4] | 119 / 10.2<br>(132 / 11.7) | 212 / 27.1<br>(194 / 19.0) | 212 / 27.2<br>(194 / 19.0) | 211 / 27.2<br>(194 / 19.0) |
| | All (log-uniform) | 139 / 13.8<br>(152 / 15.2) | 232 / 29.6<br>(195 / 20.3) | 232 / 29.4<br>(195 / 20.3) | 231 / 29.6<br>(195 / 20.3) |
| `mathri_powrf_in_x16` | (0, π/2] × [-4, 4] | 160 / 9.3<br>(179 / 10.7) | 272 / 16.9<br>(283 / 16.7) | 272 / 16.8<br>(283 / 16.7) | 272 / 16.8<br>(283 / 16.7) |
| | All (log-uniform) | 217 / 12.9<br>(233 / 14.2) | 340 / 21.2<br>(299 / 17.9) | 340 / 21.2<br>(299 / 17.9) | 339 / 21.2<br>(299 / 17.9) |

A cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the tables above**: `tests/bench_table.c`'s inputs and loops, clang 23 `-O3 -march=x86-64-v3`, round-to-nearest, latency / throughput in ns, the minimum of two runs.

| Function | before | now | |
|---|---|---|---|
| `mathri_powf_cr` | 35.1 / 11.3 | 24.5 / 6.9 | CORE-MATH 31.4 / 12.0, glibc 23.2 / 6.0 |
| `mathri_powf_cr_x8` | 53.3 / 5.0 | 42.5 / 4.7 | |
| `mathri_powrf_cr` | not measured | 24.5 / 6.9 | |
| `mathri_powf_p0` | 27.9 / 7.7 | unchanged | |

On a cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the tables above**, what each public name ran before the programs of [One kernel](#one-kernel) and what it runs now: the C of the emitter, clang 18 `-O3 -march=x86-64-v3`, the inputs and loops of `tests/bench_table.c`, round-to-nearest, latency / throughput in ns, both programs in one binary, the minimum of three runs. The clock drifted by up to 25% between runs, so compare within a row.

| Function | before | now | `_x8` before | `_x8` now |
|---|---|---|---|---|
| `mathri_powf_p14` | 19.8 / 4.25 | 14.7 / 4.00 | unchanged | |
| `mathri_powf_p9` | 19.8 / 4.25 | 14.8 / 3.72 | unchanged | |
| `mathri_powf_p7` | 16.8 / 5.22 | 14.8 / 3.72 | 38.8 / 3.53 | 32.1 / 3.09 |
| `mathri_powf_p0` | 16.8 / 5.22 | 15.5 / 3.97 | 38.8 / 3.53 | 32.6 / 3.16 |
| `mathri_powf_in` | 30.5 / 13.3 | 18.6 / 6.10 | 59.2 / 6.31 | 37.8 / 4.20 |
| `mathri_powf_cr` | 16.8 / 5.22 | unchanged | 35.5 / 3.87 | unchanged |
| `mathri_powrf_p14` | 19.0 / 4.10 | 14.7 / 3.64 | unchanged | |
| `mathri_powrf_p9` | 19.0 / 4.10 | 14.7 / 4.03 | unchanged | |
| `mathri_powrf_p7` | 16.9 / 5.10 | 14.7 / 4.03 | 38.8 / 3.53 | 32.6 / 3.09 |
| `mathri_powrf_p0` | 16.9 / 5.10 | 15.4 / 4.14 | 38.8 / 3.53 | 32.6 / 3.17 |
| `mathri_powrf_in` | 30.6 / 13.6 | 18.8 / 6.21 | 59.2 / 6.32 | 37.8 / 4.20 |
| `mathri_powrf_cr` | 16.9 / 5.10 | unchanged | 35.5 / 3.88 | unchanged |
| `mathri_pownf_p14` | 15.5 / 4.17 | 10.9 / 3.90 | unchanged | |
| `mathri_pownf_p9` | 14.9 / 4.17 | 11.4 / 3.97 | unchanged | |
| `mathri_pownf_p7` | 14.8 / 5.36 | 11.4 / 3.97 | 39.4 / 3.84 | 33.2 / 3.26 |
| `mathri_pownf_p0` | 14.8 / 5.36 | 12.0 / 3.91 | 39.4 / 3.84 | 34.4 / 3.40 |
| `mathri_pownf_in` | 23.0 / 12.0 | 16.1 / 7.20 | 58.8 / 6.43 | 41.6 / 4.81 |
| `mathri_pownf_cr` | 16.8 / 4.69 | unchanged | 36.0 / 4.11 | unchanged |

## What is proved

`Mathri/Pow/Spec.lean`. The real value is `powR x y`: `|x|^y` (`Real.rpow`), negated for `x < 0` and `y` an odd integer. On its domain, a `_pN` program is within `2^p` ulp of `powR x y` (`Close32`), or returns `±∞` where a value within `2^p` ulp lies beyond the largest finite binary32; a `_cr` program returns `RN(powR x y)`, or `±∞` from the overflow threshold up (`RN32`). The domain is:

* `powf`: finite `x ≠ 0` and `y`, with `x > 0` or `y` an integer (`PowDom32`);
* `pownf`: finite `x ≠ 0`, with `x^n` as a `zpow`;
* `powrf`: finite `x > 0` and `y` (`PowrDom32`).

Every other input gets the value Annex F gives (`PowEnds32`, `PownEnds32`, `PowrEnds32`). Only `_cr` promises Annex F's flags as well (see the [README](../README.md)); `tests/driver.c flags` checks them. `powr(+1, y)` is `1` for finite `y` only. So `powr(+1, NaN)` is NaN, where MPFR's `mpfr_powr` applies `pow`'s rule and returns `1`.

## Programs

`Mathri/Pow/F32/Fn.lean`. The three functions share one core, `pwMag`, which reads the word `ax` of `|x|` (finite, nonzero) and the exponent as a binary64 `yd`:

    L = log2|x|        the tables of log2f with an FMA-free Estrin degree-7 polynomial (pwLog)
    t = RN(yd·L)
    t < -151           → +0, raising underflow
    t ≥ 128            → +∞, raising overflow
    otherwise          → E ≈ 2^t from exp2f's table and an FMA-free Estrin degree-5 polynomial (pwE), then the tail on E

The faithful tail is `RN32(E)`. For `|yd| ≤ 2^128`, `|t - y·log2|x|| ≤ 2^-42` on the middle range (`pwT_specG` in `Kernel.lean`), and `E` is within `2^-41` of `|x|^y` relatively (`pwCore_specG`). Larger exponents only reach the two ends (`pwMag_bigG` in `PownBig.lean`): for `x ≠ 1`, `|log2 x| ≥ 2^-24`.

The shells (`Shell.lean`, `ShellN.lean`, `ShellR.lean`) handle the special values, the sign, and whether `y` is an integer and odd, from its word (`Word.lean`), and are kept behind a fast-path guard (`powfQIRG` / `powfQIRI`) that sends positive finite `x ≠ 1` and finite `y ≠ 0` (`n ≠ 0` handled by a select for `pownf`) straight to the core while moving the exception shell to a cold function. `pownf` converts `n` to binary64. That conversion is exact for `|n| < 2^53`. Above it, the result is `0` or `±∞` whatever the rounding (`pwMag_bigG`).

### Every exponent in one pass

`_p0_f64`, `_p7`, `_p14_f64` and `_cr` have no branch on the range of `t = y·log2|x|`, which is a coin toss on inputs of every magnitude ([optimizing.md](optimizing.md#inputs-of-every-magnitude)). They run the kernel of the next section on `|x|` and on

    tc = max(min(t, 155), -155)

`2^155` and `2^-155` round to `+∞` and `+0` as every power beyond them does, and the conversion of `E` to binary32 raises the overflow or underflow of the result. The gate is one test on words: `|x|` normal, `y` finite, and `x > 0` or `|y| ≥ 2^24`, where `y` is even (`powrf`: `x > 0`; `pownf`: every `n`). `pownf` xors the sign of `x`, for an odd `n`, into the word of `Tn`.

`_cr` goes cold where the rounding test on `E` fails, and, by one more compare on the word that holds `RN(128·tc)`, for `-151.5 ≤ t < -125`, where the result is subnormal and the test does not apply. On about 60 million pairs its overflow, underflow, invalid and divide-by-zero flags are those of the program before; it may raise inexact for `y = 0` or `n = 0`.

The proofs: `ClampRed.lean`, `ClampFns.lean`, `ClampInst.lean`, `ClampCR.lean`, `ClampCRInst.lean`; no axiom beyond those of the programs called cold, which are those of the next sections.

### One kernel

Every accuracy runs the binary64 kernel of `_cr`'s fast path ([below](#the-kernel)), with the polynomials the accuracy needs and one of three ends, in front of a whole certified program that it calls cold (`Mathri/Pow/F32/FastTier.lean`, `FastCore.lean`, `FastRed.lean`, `FastFns.lean`; instances in `FastInst.lean`):

| | `log2`, terms after `c1·w` | `2^r`, terms | end |
|---|---|---|---|
| `_cr` | 4 | 3 | `RN32(E)`, behind the rounding test |
| `_in` | 4 | 3 | the two binary32 around `E`, behind a test |
| `_p0_f64` | 3 | 2 | `RN32(E)` |
| `_p7` | 2 | 1 | `RN32(E)` |
| `_p14_f64` | 1 | 1 | `RN32(E)` |

`E` is within `120κ + 1.02ε + 2^-42` of `x^y` relatively, for a logarithm within `κ·|w|` and an exponential within `ε` (`fk_spec`); `endPN_spec` turns that into ulps. `_in` takes the ends from the word of `E`: its low 29 bits cleared, and that plus `2^29`, when they lie farther than `2^15` from both, more than the kernel's error (`ends_spec` in `CR/Fma/FastGate.lean`). An exact `x^y` never passes that test; `pownf_in` answers `n = 0` and `n = 1` first. The program behind `_in` is that of [The interval versions](#the-interval-versions-and-the-directed-modes); behind `_pN` it is the `_p0` below. None needs an axiom of its own.

The kernel of `_in`, and that of the `_pN` and `_cr` programs called cold, answers every exponent `t` (`FastEnds.lean`, `FastEndsSpec.lean`), since the cold path costs an SPMD program a call per lane:

- `_pN` computes `E` for `-153 ≤ t < 129` and rounds it once: the conversion to binary32 is right for a subnormal result and for an overflow too. Beyond, `+0` or `+∞`. Only an `x` or `y` outside the guard is left to the program behind.
- `_cr` and `_in` test `E` against the grid of the normal numbers, for `-126 ≤ t < 127`. A subnormal result `V` is tested as `V + 2^-126`: it lies in the first binade of the normal numbers, whose spacing is that of the subnormal ones, so `RN(V + 2^-126) = RN(V) + 2^-126`, and the two words differ by `2^23` (`FastSub.lean`). `_cr` returns the conversion of `E` itself, which raises the underflow of the result at no cost; an operation added for the flag took several times the program. `t < -151.5` and `t > 128.5` give `+0` and `+∞`, or their enclosures.
- For `|t| < 2^-30`, `x^y` is next to `1`, which the test of `_in` rejects: the ends are `1` and its neighbour on the side of `t`.

`rootnf` and `compoundnf` run the same kernel ([rootn.md](rootn.md), [compoundn.md](compoundn.md)).

The SPMD versions run it too, but for those of `_p14` and `_p9` (without FMA `_p9` of `powf` and `powrf` only): these compute in binary32 arithmetic, on twice the lanes (`rungAt` in `Registry.lean`), and are the last programs of the next section.

### The programs behind it, and `_p9` and `_p14` in SPMD code

The programs `powf_p0`, `pownf_p0` and `powrf_p0` of `Mathri.Pow.F32.P0.Inst` and `Mathri.Pow.F32.Inst` are faithful with no axiom. With FMA they run a cheaper core, `pqMag` (`Mathri/Pow/F32/P0/Fn.lean`), proved in `Mathri.Pow.F32.P0.Inst`:

    L = log2|x|        the tables of log2f, then w·(c1 + c2·w + c3·w² + c4·w³) with FMA   (pqLog)
    t = RN(yd·L)
    2^t                the table of exp2f, then te + (te·r)·(e1 + e2·r + e3·r²) with FMA (pqE)

The coefficients are Chebyshev fits on `|w| ≤ 2^-8` and `|r| ≤ 2^-7` (`tools/synth_powf_p0.py`, which writes the `interval` certificate `P0/Cert.lean`). `L` is within `2^-35·|log2|x|| + 8η` of `log2|x|` (`pqLog_spec` in `P0/Kernel.lean`), `t` within `2^-27` of `y·log2|x|` on the middle range, `E` within `2^-35·2^t` of `2^t` (`pqE_spec` in `P0/Core.lean`), and so within `2^-26` of `|x|^y` relatively (`pqCore_spec2` in `P0/Mag.lean`), against the `2^-25` that faithful rounding needs. For `|n| ≥ 2^53`, `pownf` reaches only the two ends as before (`pqMag_big` in `P0/MagSpec.lean`).

A fast path comes first: when `x` is positive, finite and not `1`, and `y` is finite and nonzero (`n ≠ 0` for `pownf`), one test on the words (`(ux - 1) | (|uy| - 1) | (ux == 1.0 ? ~0 : 0) < 0x7f7fffff`) sends `x` straight to the core, skipping the shell's integer and odd test on `y`. Every other input runs the shell of the FMA-free programs as a cold function (`powf_q_slow` and the like), which the SPMD versions run on the lanes that take it alone. `powfQG_eq` and the like prove the fast path the same function as the shell.

Without FMA, the three names run the earlier programs (`Mathri/Pow/F32/P0/Spec.lean`, `Mathri.Pow.F32.Inst`), on the tables and coefficients of `log2f` and `exp2f` (`Mathri.Log2.F32.Inst`, `Mathri.Exp2.F32.Inst`), with an error of `2^-41`.

The programs `powf_p9` and `powf_p14` (and the same for `pownf` and `powrf`) are within `2^9` and `2^14` ulp with no axiom, and compute in binary32 alone on their fast path (`Mathri/Pow/F32/PnFn.lean`, proved in `PnSpec.lean`, instances in `P9/Inst.lean` and `P14/Inst.lean`):

    if x is positive, normal and not 1, and 2^-100 ≤ |y| < 2^120   (|n| < 2^24, n ≠ 0 for pownf)
      L = log2 x            p9: the fast path of log2f_p1 (tables, within 2 ulp)
                            p14: that of log2f_p6 (no table, degree 6, within 2^6 ulp)
      t = RN32(y·L)
      if |t| < 125          2^t by the fast path of exp2f_p6 (degree 4)
    otherwise               the faithful p0 program on (x, y), as a cold function

The bounds on `y` keep `y·L` normal, so the fast path raises no spurious overflow or underflow. Since `|t|` reaches 125, the relative error `ρ` of `L` grows into `2^(126ρ) - 1` in the result (`pz_real` in `PnErr.lean`): with `ρ = 2^-22` that is about `2^8.8` ulp, with `ρ = 2^-17` about `2^13.5`. Measured (`10^9` pairs aimed at large `|y·log2 x|` and `x` near 1), the largest errors are `2^7.4` and `2^10.8` ulp. Their FMA-free variants follow.

### The kernel

`mathri_powf_cr`, `mathri_pownf_cr` and `mathri_powrf_cr` (`Mathri.Pow.F32.CR.Fma.Inst`, `Mathri.Pow.F32.NoFma`) first run a kernel of relative error below `2^-38` in binary64 (`Mathri.Pow.F32.Fast`, `CR/Fma/Fast*.lean`), on a positive normal `x ≠ 1` and a finite `y ≠ 0` (`|n| ≤ 2^53` for `pownf`, `n = 0` included):

    x = 2^k·z, w = z·R[j] - 1       exact, |w| ≤ 1/256: the 128 cells of the binary64 log2
    g ≈ log2 x                      (k + T[j]) + w·(c1 + … + c5·w⁴), T = RN(Lh + Ll)
    t = RN(y·g), n = RN(128·t)      r = t - n/128, exact
    E ≈ 2^t                         Tn + Tn·r·(e1 + e2·r + e3·r²), Tn = 2^(n/128) from a table

`E` is converted to binary32 once. One integer test on its low 29 bits asks that it lie farther than `2^15` of its units from every midpoint of binary32; that is more than `2^-38·E`, so `RN32(E)` is `RN32(x^y)` (`gate_spec`, `fkRun_spec`). This uses no axiom. `g` is within `1.4·2^-46·|log2 x|` of `log2 x`, also around `1` (`fkLog_spec`), and `E` within `0.67·2^-40·E` of `2^t` for `-125 ≤ t < 127` (`fkE_spec`). A test on `n` before the exponential leaves the other `t` out (`fkRange`): their table word could be that of an infinity or a NaN, and its operations would raise flags. About 0.012% of the inputs of `tests/bench_table.c` fail the tests.

The cold call (`powf_cr_acc`, `pownf_cr_acc`, `powrf_cr_acc`, also the work versions `powf_cr_d`, `pownf_cr_d` and `powrf_cr_d`) runs the core `pgMag` (`Mathri/Pow/F32/CR/Fma/`): the Estrin tail of `log2` is seven `fma`s ending in `fma(w, a1, Ll)` (`pgLog`, the bound of `pwLog`: `7·2^-53·|log2 x| + 8η`), and `2^t` is the core of `exp2f` with FMA (`Mathri.Exp2.e2CoreCPFmaM`: `te·r` off the chain, Horner one `fma` per step, then `fma(te·r, h, te)`), within `2^-50·2^t` (`pgE_spec`). `E` stays within `2^-41·|x|^y`, so the rounding test (`pw_ziv`), the accurate path and the axioms are those of the FMA-free core. The directed modes run `_in`.

### Without FMA

Without FMA every accuracy runs the kernel of [One kernel](#one-kernel) too (`Mathri/Pow/F32/NoFma.lean`), in front of the FMA-free program behind it, with the same promises and tests: the definitions take `nf`, and the FMA programs are those for `false`. `w = z·R[j] - 1` stays exact: `z` has the 24 bits of a binary32 and `R` 28, so their product is a binary64. The other FMAs are a product and a sum (`Mathri.Pow.F64.ma`), whose second rounding fits in the bounds (`InK`, `TierOK`: `tCRn`, `t0n`, `t7n` in `FastTier.lean`). `_p9` runs the program of `_p7`, but for the SPMD versions of `powf_p9` and `powrf_p9` (below). On a cloud x86-64 machine (clang, `-march=x86-64-v2`, the inputs of `tests/bench_table.c`) the scalar functions take 0.43 to 0.79 of the time of the programs before, and the x4 versions of the kernel 0.60 to 0.84. Inputs with a result near overflow or underflow, or with a tiny `|y|`, can take longer than before, up to about 1.6 times.

Only the SPMD versions of `_p14`, `powf_p9` and `powrf_p9` run other programs, in binary32 arithmetic on twice the lanes (`Mathri.Pow.F32.P14.NoFma`, `Mathri.Pow.F32.P9.NoFma`; `pownf_p9` of the latter is proved but serves no name): at x4, `_p9` as compiled by gcc has a better throughput than `_p7`. They run the same fast path as the program with FMA (`pzG`, `pznG`) with other kernels, and the FMA-free faithful programs (`Mathri.Pow.F32.Inst`) as the cold function:

    L ≈ log2 x          log2f_p6's fast path, each Horner step a product and a sum,
                        then RN(RN(f·H) + k) for fma(f, H, k)              (Mathri.Pow.lgM)
    2^t                 exp2f_p6's coefficients, each Horner step a product and a sum (Mathri.Pow.e2mK)

`Mathri.Pow.hornerM` (`Mathri/Pow/F32/NoFma/Horner.lean`) is Horner's rule without FMA, and `hornerME` bounds its error as a real function of the argument. `tools/synth_powf_nf.py` writes two `interval` certificates on it:

* `2^r` (`NoFma/ExpCert.lean`): within `59.46·2^-24` relatively on `|r| ≤ 1/2`, against `58.86` with FMA.
* `log2` (`P14/NoFma/LogCert.lean`): on `f ∈ [-153/512, 103/256]`, the error of the steps and the rounding of `f·H` stay within `4.94·2^-24`. `lgM_rel` writes the result as `RN(f·Ph + k)` with `Ph = RN(f·H)/f`, which is within `2^-21` of `P(f)` when that error is below `7·2^-24`. Then `lp32_zero_real` and `lp32_k_real`, the lemmas of the FMA kernel, give the same bound, `2^6·2^-24`, but relative to `log2 x` rather than in ulp.

With `ρ = 2^-18` for `L`, the error budget (`PzBound`) is below `5740·2^-24`, within `2^13` ulp; with FMA the kernel's bound in ulp becomes the relative `ρ` with a factor of 2.

`pownf` is the only function of a float and an `int64_t` (`IR.Fn2N`, `Kind.f32n`). Its body reads `n` as a 64-bit word, which the C function copies from its `int64_t` parameter. Its SPMD versions take `n` as `mathri_i64xL`, the vector of `L` `int64_t`, whatever the lanes of the float.

## Correct rounding

`mathri_powf_cr`, `mathri_pownf_cr` and `mathri_powrf_cr` (`Mathri/Pow/F32/CR/`, axiom `Mathri.TMD.powf_tmd`, and `Mathri.TMD.pownf_tmd` for `pownf`) run the same core and shells with another tail:

    lo = RN32(E·(1 - 2^-40)),  hi = RN32(E·(1 + 2^-40))      (products in binary64)
    lo = hi     → hi
    otherwise   → powf_accurate((double)|x|, (double)y)

`E` is within `2^-41` of `|x|^y` relatively, so the two products lie below and above `|x|^y`, and when their roundings agree, that is `RN(|x|^y)` (`pw_ziv` in `Ziv.lean`). The two ends of the core are correctly rounded already: below `2^-150` the result rounds to `+0`, and from the overflow threshold up to `+∞`.

### The accurate path

`powf_accurate` is a cold straight-line program on 32-bit limbs (`LinQ.lean`, `LinOut.lean`, `LinAcc.lean`), modelled in `Acc.lean`, `AccExp.lean`, `AccOut.lean` and `AccWord.lean`. It runs the accurate paths of the binary64 `log2` and `exp2`, unchanged, with a product in between:

1. `log2`: the reduction and kernel of the binary64 `log2` (`Mathri.Log2.gRed`, `gKer`) on the word of `(double)|x|` give `S1`, `S2` with `S1 - S2` within `2^-120` of `log2|x|·2^256` relatively (`l64AccKer_err`). `T = |S1 - S2|`.
2. `Q = ⌊T·M·2^(E - 851)/2^352⌋`, with `M` the 53-bit significand of `(double)y` and `E` its biased exponent: within `2^16 + 1` of `|t|·2^128`, `t = y·log2|x|` (`pfQ_err`).
3. `Y = 2^139 ± Q`, the sign from those of `S1 - S2` and `y`: within `2^17` of `(t + 2048)·2^128` (`pfY_spec`).
4. `exp2`: the split and kernel of the binary64 `exp2` (`Mathri.Exp2.gSplit`, `gKer`) on `Y` give `N = 2^128 + R` within `2^23` units of `2^t`, a unit being `2^(ie - 2176)`, `ie = ⌊Y/2^128⌋` (`pf_expY`).
5. The output (`pfOut`): `N` is rounded at `s = 105 + a` bits, `a` the extra shift of subnormal results, from both ends of its interval, `N - 2^24` and `N + 2^24`. When the two agree, that is the rounding of `2^t`. Otherwise `2^t` lies within the error of a midpoint, which by `PowFar` makes it that midpoint, and the result is the even neighbour (`pf_round`). The word is the significand plus the exponent field, `+∞` at the top (`pfOut_spec`).

Where the accurate path is reached, `|t| ≤ 152`, `y`'s exponent field lies in `[851, 1171)` and `Q < 2^139`, which the word program needs (`pf_pre`). On these inputs `(double)|x|` is normal, so the word `log2` takes is the word of `(double)|x|` itself (`l64AccW_normal`). `pfAcc_spec` (`AccSpec.lean`) puts the steps together, and `pwMag_crG` (`Spec.lean`) the core, on any binary64 exponent `yd` with `2^-149 ≤ |yd| ≤ 2^128` where `|x|^yd` satisfies `PowFar`.

### The axiom

`PowFar v` (`Far.lean`): everything within `2^-100·v` of `v` rounds one way, or `v` is the midpoint of the two roundings. `powf_tmd` (`CR/TMD.lean`) states it for `x^y ∈ [2^-151, 2^128]` and `y` in the ranges of CORE-MATH's exhaustive search (`src/binary32/pow/worst.c`, logged in `powf.wc`), which lists every pair with 44 or more identical bits after the round bit: every inexact `x^y` there is at least `2^-92·x^y` from every midpoint. Two edges of the search are checked by `tools/tmd_powf_edge.c`, with none within `2^-90`: the results just below `2^-150` (the closest at `2^-47.58`), and `y = -0x1.715478p-32` (`2^-59.62`). Outside the ranges, `PowFar` is proved (`powf_far`): below them `x^y` rounds to `1` from strictly between the midpoints around it, and above them `x^y` lies outside `[2^-151, 2^128]` or far below `2^-150`. `tools/powf_wc.py` prints the ranges and the deepest case of `powf.wc`.

The axiom covers `powrf` too: on its domain (`x > 0`), `powrf(x, y)` is `powf(x, y)`.

### `pownf`

`pownf` runs the same core on `(double)n` (`SpecN.lean`). For `|n| < 2^24`, `n` is a binary32 and `powf_far` gives `PowFar`. For `|n| ≥ 2^53`, `x^n` is `1` (for `|x| = 1`) or out of range, and the core says so (`pwMag_big`). In between, `PowFar` comes from the axiom `pownf_tmd`, decided by `tools/tmd_pownf.c`: for `|n| ≥ 2^24`, `x^n` lies in `[2^-151, 2^128]` only for `x = 1 + k·2^-23` with `k ≤ 52` or `x = 1 - k·2^-24` with `k ≤ 105`, and `|n|` below about `2^30/k`. That makes 19,116,767,980 pairs. The tool computes each `x^n` in double-double, multiplying by `x` from one `n` to the next and restarting from MPFR every `2^16` steps, and checks with MPFR whatever its filter puts within `2^-64` of a midpoint. None is that close: the closest, `2^-61.40`, is `x = 0x1.00001p+0`, `n = 19339151`. It runs in 30 s on 10 threads. Widened to `2^-40`, the filter agrees with MPFR within `2^-40.9` relatively on the 375,581 pairs that pass. None of these `x^n` is exact, so `pownf_tmd` states only the first case of `PowFar`.

## The interval versions and the directed modes

Outside round-to-nearest, `powf`, `powrf` and `pownf` first run another program in the caller's mode ([`Mathri/Pow/F32/AnyMode/`](../Mathri/Pow/F32/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)), in binary64: `log2 x` within 200·2<sup>-53</sup> relatively (`logM_spec`), its product with `y`, and `2^t` within 2<sup>-45</sup> (`expM_spec`). The `pN` round the result on its word, with FMA or without; `cr` returns it if `(1 ± 2^-37)` times it round to one value (`pownf_cr` only with FMA). `powf` and `powrf` clamp `t = y·log2 |x|` to `[-152, 128]` instead of branching on the size of the result, and `cr` rounds the two ends for `2^-30 ≤ |t| < 125` ([`Clamp.lean`](../Mathri/Pow/F32/AnyMode/Clamp.lean)). For `powf` and `powrf` it covers normal `x > 0` other than 1, for `pownf` the negative `x` too. The other arguments, and one in some thousands where the test of `cr` fails, are what follows.

`mathri_powf_in`, `mathri_pownf_in` and `mathri_powrf_in` (`Mathri/Pow/F32/IN/`, axioms `Mathri.TMD.powf_in_tmd` and, for `pownf`, `Mathri.TMD.pownf_in_tmd`) return `[lo, hi]` with `lo ≤ x^y ≤ hi`, `lo = hi` exactly when `x^y` is a binary32, and no finite binary32 strictly between (`PowSpec32In`, `PownSpec32In`, `PowrSpec32In` with `Mathri.F32.EnclX`); above the largest finite value the ends are `[0x1.fffffep127, +∞]`, below the least subnormal `[+0, 0x1p-149]`, negated and swapped for a negative `x^y`. Every other input gives Annex F's value at both ends. In round-down, round-up and round-toward-zero, `mathri_powf_cr`, `mathri_powrf_cr` (`Mathri.Dir32Of2`) and `mathri_pownf_cr` (`Mathri.Dir32N`) return the end the mode selects, with the exception flags taken from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h).

The kernel of [One kernel](#one-kernel) answers first. The program behind it: the core is `pwMag` with the tail `pwTailIn`, which returns the ends of `|x|^y` as one word `m` (`InN`): `[m, m + 1]`, or `[L, L]` for `m = L + 2^31`, or `[largest finite, +∞]` for `m = 0x7f800000` (`Fn.lean`):

    y = 1                    → [|x|, |x|]
    |y| ≤ 0x1.715476p-32     → [1, 1] for |x| = 1; else [1, 1⁺] or [1⁻, 1] by the sign of y·log|x|
    E < 2^-149·(1 - 2^-30)    → [0, 2^-149]
    E ≥ 2^128 - 2^103        → [largest finite, +∞]
    E farther than 2^-39·E from c = RN32(E) (a test on words, pwGate)
                             → [c⁻, c] or [c, c⁺] by the sign of E - c
    otherwise                → powf_in_accurate((double)|x|, (double)y)

The gate never passes on an exact `x^y`, which then takes the accurate path (about 270 ns); `y = 1`, which `pownf(x, 1)` makes common, is answered first. The core's own `+0` and `+∞` (`t < -151`, `t ≥ 128`) mean `[0, 2^-149]` and `[largest finite, +∞]`. `pwMag_inG` (`Mag.lean`) proves the word encloses `|x|^y` strictly. Near `1`, `|y·log|x|| < 0.6·2^-24` keeps `|x|^y` strictly between `1` and its neighbour. Where the gate passes, every binary32 is more than `2^-39·E` from `E`, so more than `2^-41·|x|^y` from `|x|^y` (`pw_gate_enclX`, `Gate.lean`). The accurate path is `powf_accurate` with a truncating output (`AccOut.lean`, `LinOut.lean`): `N = 2^128 + R` is truncated at `s` bits from `N - 2^24` and from `N + 2^24`; the same word means `|x|^y` lies strictly inside its cell, two words mean a binary32 lies within the error, which `PowNear` makes `|x|^y` itself (`pfOutIn_spec`).

`PowNear v` (`Ends.lean`): `v` is a binary32, or every binary32 lies more than `2^-100·v` from it. The axioms state it for the searched pairs (`powf_in_tmd`) and for `2^24 ≤ |n|` (`pownf_in_tmd`); `IN/TMD.lean` records the searches (`tools/tmd_powf_edge.c in`, `tools/tmd_pownf.c in`). Outside the searched ranges, `|y| > 0x1.715476p-32` leaves only the huge `|y|`, where `x^y` is `1` or below `2^-150` (`powf_near`, from `powf_unsearched` and `powf_huge` in `CR/Far.lean`).

The shells are those of `powf`, `pownf` and `powrf` run around each end (`powfGI = swapE (powfG lo) (powfG hi)`, `IN/Shell.lean`): `powfG_dom2` and its siblings carry a property of the two results, here the strict enclosure of `x^y` or of `-x^y` with the ends swapped.

## Tests and timings

`tests/random_powf.c` (`-DPOWR` for `powrf`) checks the programs against MPFR on random and aimed pairs, exact results, subnormals and special words, and, given CORE-MATH's `powf.wc`, its 460,475 hard pairs. `mathri_powf_cr` and `mathri_powrf_cr` returned `RN(x^y)` bit for bit on each of 3,682,817 pairs. Their SPMD versions agree with the scalar functions (`tests/driver.c spmd`), and the flags (`tests/driver.c flags`) and the rounding-mode guard (`tests/driver.c modes`) pass. `tests/random_pownf.c` does the same for `pownf`, with pairs aimed at `pownf_tmd`'s range and the closest pair of `tools/tmd_pownf.c`: `mathri_pownf_cr` returned `RN(x^n)` on each of 3,600,257 pairs (`mathri_pownf_p0` misses that closest pair).

In the directed modes, `mathri_powf_cr` and `mathri_powrf_cr` returned the rounding of `x^y` in each of RD, RU and RZ on 1,000,000 random pairs and the 460,475 hard pairs of `powf.wc` with their neighbours (9,908,085 checks each, 0 wrong), and `mathri_pownf_cr` on 12,000,257 pairs; before, their guard ran the round-to-nearest program in every mode (963,153 wrong of 678,196 checks for `powf`). The SPMD versions agree with the scalar functions in every mode, and so do those of the interval versions with round-to-nearest (`tests/driver.c modes`); the flags hold in every mode (`tests/driver.c flags -DMATHRI_TEST_DIR`).

On an AMD Zen 5 (Ryzen 7 9700X, x86-64, AVX-512, MinGW gcc 15 `-O2 -march=native -ffp-contract=off -frounding-math`), `tests/bench_table.c`, latency / throughput in ns, the minimum of four alternating runs against the previous program (whose guard reran the round-to-nearest program); RU and RZ are within 3% of RD:

| Function | RN | RD before | RD |
|---|---|---|---|
| `mathri_powf_cr` | 25.4 / 8.3 | 28.7 / 16.9 | 31.7 / 24.8 |
| `mathri_powf_cr_x4` / `_x8` / `_x16` | 35.5 / 5.1, 41.0 / 2.9, 48.0 / 2.2 | 42.4 / 6.8, 51.1 / 4.2, 59.7 / 2.8 | 69.7 / 15.6, 80.1 / 8.3, 107 / 5.8 |
| `mathri_powf_in` | 27.6 / 9.8 | — | 30.7 / 17.6 |
| `mathri_powf_in_x4` / `_x8` / `_x16` | 45.5 / 7.2, 49.9 / 3.7, 61.2 / 2.7 | — | 53.8 / 9.0, 57.8 / 4.8, 68.5 / 3.5 |
| `mathri_pownf_cr` | 19.6 / 6.9 | 23.3 / 16.1 | 27.8 / 23.7 |
| `mathri_pownf_cr_x4` / `_x8` / `_x16` | 33.7 / 4.2, 37.0 / 2.3, 44.3 / 1.9 | 61.7 / 16.7, 46.6 / 3.4, 57.3 / 2.6 | 67.1 / 13.1, 74.3 / 7.2, 134 / 8.3 |
| `mathri_pownf_in` | 19.6 / 9.1 | — | 23.5 / 16.7 |
| `mathri_powrf_cr` | 23.8 / 7.5 | 27.3 / 16.4 | 32.7 / 23.9 |
| `mathri_powrf_cr_x4` / `_x8` / `_x16` | 34.4 / 4.6, 40.3 / 2.7, 47.5 / 2.1 | 41.5 / 6.5, 50.9 / 3.9, 59.9 / 2.8 | 66.9 / 15.0, 77.8 / 7.9, 106 / 5.6 |
| `mathri_powrf_in` | 28.9 / 9.2 | — | 31.9 / 16.9 |

Round-to-nearest is unchanged. In a directed mode `_cr` runs the interval version of the same width, and takes its exception flags from the ends; the SPMD versions take about twice the previous time (measured when it also ran its own program for the flags).

With the fast path in front of `_cr`, on the C of the emitter compiled for x86-64 with FMA: `mathri_powf_cr` on 14,351,896 tests against MPFR (the pairs of `powf.wc` included), `mathri_powrf_cr` on 9,392,944 and `mathri_pownf_cr` on 12,000,257 pairs, no result wrong; `mathri_powf_cr` equal to CORE-MATH's `cr_powf` on 20,000,000 random pairs and on `powf.wc`; the x4 and x8 versions equal to the scalar functions on 36,000,504 and 72,000,504 lanes. `tests/proto/powf.c` and `check_powf.c` are the C prototype of the design and its test.

On the generated `c/` (clang, AVX-512), all three pass `tests/random_powf.c` and `random_pownf.c` (round-down, round-up and round-toward-zero too), `tests/driver.c modes`, `tests/driver.c flags`, and `tests/driver.c spmd` at x4, x8 and x16.

The programs of [One kernel](#one-kernel), on the C of the emitter compiled for x86-64 with FMA: `_in` of the three functions equal to the program behind it on 4,500,000 adversarial inputs each, special values included; against MPFR, on 225,000 each, `_p0_f64` within 0.514 ulp, `_p7` within 63.8 and `_p14_f64` within 9,480. The x4 and x8 versions return the scalar bits; all pass `tests/driver.c modes`. `_pN` and `_in` leave out the overflow or underflow flag of a result their kernel takes as beyond the range, which only `_cr` promises, so `tests/driver.c flags` reports it. Without FMA (x86-64-v2): `_cr` and `_in` equal to the programs behind them on 12,000,000 inputs each, flags included; against MPFR, 0 bad of over 1,200,000 for every accuracy; `tests/driver.c modes` passes, and `_cr` passes `tests/driver.c flags` and the directed modes.
