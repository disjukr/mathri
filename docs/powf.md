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
| `mathri_powf_cr` | (0, π/2] × [-4, 4] | 74.2 / 11.2<br>(83.0 / 13.0) | 87.3 / 15.1<br>(94.7 / 17.1) | 87.3 / 15.1<br>(94.7 / 17.1) | 87.3 / 15.1<br>(94.7 / 17.1) |
| | All (log-uniform) | 74.7 / 12.0<br>(83.5 / 13.8) | 73.2 / 24.0<br>(80.9 / 26.9) | 73.3 / 23.9<br>(80.9 / 27.0) | 73.3 / 23.9<br>(80.9 / 27.0) |
| `mathri_powf_cr_x4` | (0, π/2] × [-4, 4] | 92.0 / 11.4<br>(103 / 13.7) | 104 / 14.8<br>(112 / 16.0) | 104 / 14.8<br>(112 / 16.1) | 104 / 14.8<br>(112 / 16.1) |
| | All (log-uniform) | 94.4 / 12.1<br>(105 / 14.4) | 121 / 21.4<br>(131 / 23.4) | 121 / 21.4<br>(131 / 23.4) | 121 / 21.4<br>(131 / 23.4) |
| `mathri_powf_cr_x8` | (0, π/2] × [-4, 4] | 121 / 10.3<br>(131 / 11.9) | 145 / 12.7<br>(153 / 13.4) | 145 / 12.7<br>(153 / 13.5) | 144 / 12.7<br>(153 / 13.4) |
| | All (log-uniform) | 125 / 11.2<br>(137 / 13.0) | 172 / 17.2<br>(180 / 18.1) | 171 / 17.1<br>(180 / 18.1) | 172 / 17.2<br>(181 / 18.0) |
| `mathri_powf_cr_x16` | (0, π/2] × [-4, 4] | 161 / 9.2<br>(176 / 9.9) | 200 / 11.1<br>(207 / 11.7) | 199 / 11.2<br>(204 / 11.7) | 199 / 11.2<br>(206 / 11.6) |
| | All (log-uniform) | 182 / 10.5<br>(197 / 11.3) | 264 / 15.3<br>(276 / 15.9) | 265 / 15.3<br>(275 / 16.0) | 264 / 15.4<br>(275 / 15.9) |
| `mathri_powf_p0_f64` | (0, π/2] × [-4, 4] | 72.4 / 9.4<br>(80.0 / 10.9) | 99.0 / 15.8<br>(106 / 17.6) | 99.0 / 15.8<br>(106 / 17.6) | 99.0 / 15.7<br>(107 / 17.6) |
| | All (log-uniform) | 72.7 / 10.1<br>(80.5 / 11.6) | 99.8 / 17.6<br>(107 / 19.6) | 99.9 / 17.5<br>(107 / 19.5) | 99.8 / 17.6<br>(107 / 19.6) |
| `mathri_powf_p0_f64_x4` | (0, π/2] × [-4, 4] | 92.7 / 8.3<br>(100 / 9.6) | 113 / 15.0<br>(122 / 16.6) | 113 / 15.0<br>(122 / 16.6) | 112 / 15.1<br>(122 / 16.6) |
| | All (log-uniform) | 92.9 / 9.0<br>(102 / 10.4) | 120 / 17.3<br>(130 / 19.0) | 120 / 17.2<br>(130 / 19.0) | 120 / 17.3<br>(130 / 19.0) |
| `mathri_powf_p0_f64_x8` | (0, π/2] × [-4, 4] | 114 / 7.9<br>(126 / 8.8) | 150 / 13.1<br>(159 / 13.9) | 150 / 13.1<br>(159 / 13.9) | 150 / 13.1<br>(159 / 13.9) |
| | All (log-uniform) | 119 / 8.7<br>(131 / 9.7) | 164 / 15.2<br>(175 / 16.1) | 164 / 15.2<br>(175 / 16.1) | 164 / 15.1<br>(175 / 16.1) |
| `mathri_powf_p0_f64_x16` | (0, π/2] × [-4, 4] | 144 / 7.3<br>(160 / 8.0) | 190 / 10.5<br>(201 / 11.1) | 190 / 10.4<br>(200 / 11.2) | 189 / 10.4<br>(200 / 11.1) |
| | All (log-uniform) | 158 / 8.3<br>(176 / 9.1) | 220 / 12.6<br>(234 / 13.2) | 219 / 12.6<br>(234 / 13.4) | 219 / 12.6<br>(235 / 13.3) |
| `mathri_powf_p7` | (0, π/2] × [-4, 4] | 69.3 / 9.0<br>(76.7 / 10.0) | 99.0 / 15.8<br>(107 / 17.6) | 99.0 / 15.8<br>(107 / 17.6) | 99.0 / 15.7<br>(107 / 17.6) |
| | All (log-uniform) | 69.7 / 9.7<br>(77.2 / 10.7) | 99.9 / 17.6<br>(107 / 19.6) | 99.9 / 17.6<br>(107 / 19.6) | 99.8 / 17.6<br>(107 / 19.6) |
| `mathri_powf_p7_x4` | (0, π/2] × [-4, 4] | 87.9 / 7.8<br>(95.3 / 8.9) | 113 / 15.1<br>(122 / 16.6) | 112 / 15.0<br>(122 / 16.6) | 112 / 15.1<br>(122 / 16.6) |
| | All (log-uniform) | 90.2 / 8.5<br>(97.6 / 9.7) | 120 / 17.3<br>(130 / 19.0) | 120 / 17.2<br>(130 / 19.0) | 120 / 17.3<br>(130 / 19.0) |
| `mathri_powf_p7_x8` | (0, π/2] × [-4, 4] | 113 / 7.5<br>(121 / 8.1) | 150 / 13.1<br>(159 / 13.9) | 150 / 13.1<br>(160 / 13.9) | 150 / 13.2<br>(159 / 13.9) |
| | All (log-uniform) | 117 / 8.3<br>(126 / 9.0) | 164 / 15.2<br>(175 / 16.1) | 164 / 15.2<br>(175 / 16.1) | 164 / 15.1<br>(174 / 16.1) |
| `mathri_powf_p7_x16` | (0, π/2] × [-4, 4] | 134 / 7.1<br>(147 / 7.6) | 189 / 10.4<br>(200 / 11.1) | 189 / 10.4<br>(200 / 11.1) | 189 / 10.4<br>(199 / 11.2) |
| | All (log-uniform) | 150 / 8.1<br>(163 / 8.7) | 220 / 12.6<br>(236 / 13.5) | 220 / 12.5<br>(237 / 13.5) | 220 / 12.6<br>(235 / 13.5) |
| `mathri_powf_p9_x4` | (0, π/2] × [-4, 4] | 75.5 / 5.8<br>(107 / 9.9) | 114 / 15.2<br>(124 / 16.7) | 115 / 15.2<br>(124 / 16.7) | 114 / 15.2<br>(124 / 16.7) |
| | All (log-uniform) | 248 / 57.4<br>(302 / 68.7) | 122 / 17.4<br>(132 / 19.0) | 122 / 17.4<br>(132 / 19.0) | 122 / 17.4<br>(132 / 19.1) |
| `mathri_powf_p9_x8` | (0, π/2] × [-4, 4] | 102 / 6.0<br>(137 / 9.0) | 149 / 13.1<br>(159 / 14.0) | 149 / 13.1<br>(159 / 14.0) | 149 / 13.0<br>(159 / 13.9) |
| | All (log-uniform) | 443 / 53.0<br>(517 / 61.6) | 163 / 15.0<br>(174 / 16.1) | 163 / 15.0<br>(174 / 16.1) | 163 / 15.0<br>(174 / 16.1) |
| `mathri_powf_p9_x16` | (0, π/2] × [-4, 4] | 117 / 5.6<br>(162 / 8.1) | 189 / 10.6<br>(200 / 11.1) | 189 / 10.6<br>(199 / 11.2) | 190 / 10.5<br>(200 / 11.1) |
| | All (log-uniform) | 828 / 51.8<br>(953 / 60.1) | 219 / 12.6<br>(234 / 13.6) | 219 / 12.7<br>(234 / 13.5) | 219 / 12.6<br>(234 / 13.5) |
| `mathri_powf_p14_x4` | (0, π/2] × [-4, 4] | 65.8 / 4.7<br>(88.0 / 5.8) | 114 / 15.2<br>(124 / 16.7) | 115 / 15.3<br>(124 / 16.7) | 115 / 15.2<br>(124 / 16.7) |
| | All (log-uniform) | 242 / 55.2<br>(114 / 17.1) | 122 / 17.4<br>(132 / 19.1) | 122 / 17.4<br>(132 / 19.0) | 122 / 17.5<br>(132 / 19.1) |
| `mathri_powf_p14_x8` | (0, π/2] × [-4, 4] | 90.7 / 4.8<br>(116 / 6.2) | 150 / 13.0<br>(159 / 13.9) | 150 / 13.1<br>(159 / 13.9) | 150 / 13.0<br>(159 / 13.9) |
| | All (log-uniform) | 434 / 51.5<br>(155 / 14.6) | 164 / 15.0<br>(175 / 16.1) | 164 / 15.0<br>(175 / 16.1) | 164 / 15.0<br>(175 / 16.1) |
| `mathri_powf_p14_x16` | (0, π/2] × [-4, 4] | 102 / 4.6<br>(125 / 5.3) | 189 / 10.4<br>(204 / 11.2) | 189 / 10.5<br>(203 / 11.2) | 190 / 10.4<br>(205 / 11.3) |
| | All (log-uniform) | 811 / 50.6<br>(240 / 13.8) | 219 / 12.6<br>(238 / 13.5) | 218 / 12.5<br>(236 / 13.5) | 219 / 12.6<br>(236 / 13.6) |
| `mathri_powf_p14_f64` | (0, π/2] × [-4, 4] | 68.8 / 8.7<br>(74.6 / 9.2) | 101 / 16.1<br>(107 / 17.6) | 101 / 16.1<br>(107 / 17.6) | 101 / 16.1<br>(106 / 17.5) |
| | All (log-uniform) | 69.2 / 9.4<br>(75.1 / 10.0) | 102 / 17.8<br>(107 / 19.6) | 102 / 18.0<br>(107 / 19.6) | 102 / 17.9<br>(107 / 19.6) |
| `mathri_powf_in` | (0, π/2] × [-4, 4] | 75.3 / 12.7<br>(86.5 / 14.4) | 162 / 161<br>(116 / 27.6) | 162 / 162<br>(116 / 27.4) | 162 / 161<br>(116 / 27.6) |
| | All (log-uniform) | 82.1 / 55.3<br>(88.0 / 59.4) | 164 / 163<br>(91.7 / 67.9) | 164 / 163<br>(91.5 / 68.0) | 164 / 163<br>(91.6 / 68.0) |
| `mathri_powf_in_x4` | (0, π/2] × [-4, 4] | 86.4 / 12.3<br>(97.7 / 14.3) | 186 / 47.3<br>(152 / 25.4) | 186 / 47.3<br>(152 / 25.5) | 186 / 47.3<br>(152 / 25.5) |
| | All (log-uniform) | 158 / 37.0<br>(167 / 39.0) | 256 / 64.5<br>(168 / 33.4) | 256 / 64.5<br>(167 / 33.4) | 256 / 64.5<br>(167 / 33.5) |
| `mathri_powf_in_x8` | (0, π/2] × [-4, 4] | 125 / 11.4<br>(138 / 12.5) | 213 / 26.9<br>(197 / 20.6) | 213 / 26.9<br>(198 / 20.6) | 212 / 26.9<br>(198 / 20.7) |
| | All (log-uniform) | 280 / 33.0<br>(286 / 33.7) | 375 / 46.6<br>(214 / 23.8) | 374 / 46.7<br>(214 / 23.8) | 374 / 46.7<br>(214 / 23.8) |
| `mathri_powf_in_x16` | (0, π/2] × [-4, 4] | 180 / 10.7<br>(204 / 11.7) | 286 / 17.8<br>(327 / 20.1) | 286 / 17.8<br>(329 / 20.1) | 286 / 17.7<br>(329 / 20.3) |
| | All (log-uniform) | 531 / 33.4<br>(548 / 34.3) | 641 / 40.2<br>(368 / 22.8) | 643 / 40.2<br>(368 / 22.9) | 638 / 40.2<br>(367 / 22.8) |
| Cephes `powif` | (0, π/2] × {-4, …, 4} | 63.6 / 30.8 | 64.9 / 30.6 | 63.8 / 30.5 | 63.7 / 30.5 |
| `mathri_pownf_cr` | (0, π/2] × {-4, …, 4} | 73.4 / 10.6<br>(85.3 / 12.8) | 63.8 / 20.4<br>(196 / 195) | 63.9 / 20.4<br>(196 / 195) | 63.8 / 20.4<br>(196 / 195) |
| | All (log-uniform) | 73.5 / 11.1<br>(85.6 / 13.4) | 55.0 / 41.9<br>(218 / 217) | 55.1 / 41.8<br>(220 / 219) | 55.3 / 42.0<br>(223 / 222) |
| `mathri_pownf_cr_x4` | (0, π/2] × {-4, …, 4} | 93.7 / 11.0<br>(104 / 13.2) | 133 / 20.6<br>(207 / 52.2) | 133 / 20.6<br>(208 / 52.3) | 133 / 20.5<br>(209 / 52.4) |
| | All (log-uniform) | 95.1 / 11.5<br>(106 / 13.8) | 90.8 / 16.1<br>(315 / 79.0) | 90.9 / 16.0<br>(317 / 79.3) | 90.8 / 16.1<br>(318 / 79.3) |
| `mathri_pownf_cr_x8` | (0, π/2] × {-4, …, 4} | 122 / 9.9<br>(133 / 11.5) | 188 / 19.5<br>(270 / 32.3) | 188 / 19.4<br>(271 / 32.2) | 188 / 19.6<br>(281 / 33.6) |
| | All (log-uniform) | 125 / 10.5<br>(136 / 12.0) | 147 / 15.4<br>(555 / 68.2) | 147 / 15.4<br>(555 / 68.3) | 147 / 15.4<br>(565 / 69.5) |
| `mathri_pownf_cr_x16` | (0, π/2] × {-4, …, 4} | 152 / 9.0<br>(168 / 9.7) | 302 / 18.1<br>(376 / 23.1) | 303 / 18.1<br>(378 / 23.2) | 302 / 18.0<br>(388 / 23.7) |
| | All (log-uniform) | 162 / 9.5<br>(180 / 10.5) | 274 / 16.4<br>(1046 / 66.6) | 274 / 16.4<br>(1048 / 66.6) | 275 / 16.4<br>(1059 / 67.1) |
| `mathri_pownf_p0_f64` | (0, π/2] × {-4, …, 4} | 72.6 / 9.0<br>(81.1 / 10.5) | 64.9 / 16.2<br>(70.2 / 17.6) | 64.8 / 16.2<br>(70.2 / 17.6) | 64.8 / 16.2<br>(70.1 / 17.6) |
| | All (log-uniform) | 72.7 / 9.4<br>(81.1 / 10.9) | 53.8 / 41.3<br>(58.3 / 46.4) | 53.9 / 41.4<br>(58.4 / 46.5) | 53.9 / 41.4<br>(58.5 / 46.5) |
| `mathri_pownf_p0_f64_x4` | (0, π/2] × {-4, …, 4} | 92.5 / 7.9<br>(102 / 9.6) | 124 / 18.3<br>(133 / 19.8) | 125 / 18.3<br>(133 / 19.8) | 124 / 18.3<br>(133 / 19.8) |
| | All (log-uniform) | 93.2 / 8.3<br>(102 / 9.9) | 85.8 / 12.7<br>(95.7 / 14.0) | 85.7 / 12.7<br>(95.8 / 14.0) | 85.7 / 12.6<br>(95.7 / 14.0) |
| `mathri_pownf_p0_f64_x8` | (0, π/2] × {-4, …, 4} | 117 / 7.8<br>(127 / 8.5) | 172 / 15.4<br>(186 / 16.3) | 172 / 15.4<br>(186 / 16.3) | 172 / 15.4<br>(186 / 16.3) |
| | All (log-uniform) | 119 / 8.2<br>(129 / 9.0) | 133 / 11.9<br>(143 / 12.8) | 134 / 11.9<br>(143 / 12.8) | 133 / 11.9<br>(143 / 12.8) |
| `mathri_pownf_p0_f64_x16` | (0, π/2] × {-4, …, 4} | 137 / 7.0<br>(151 / 7.7) | 239 / 13.9<br>(252 / 14.6) | 238 / 14.1<br>(251 / 14.7) | 239 / 13.8<br>(253 / 14.6) |
| | All (log-uniform) | 143 / 7.4<br>(158 / 8.3) | 211 / 12.9<br>(226 / 13.5) | 211 / 12.8<br>(227 / 13.5) | 210 / 12.8<br>(228 / 13.4) |
| `mathri_pownf_p7` | (0, π/2] × {-4, …, 4} | 70.4 / 8.4<br>(77.6 / 9.4) | 64.7 / 16.2<br>(70.3 / 17.8) | 64.7 / 16.2<br>(70.3 / 17.8) | 64.7 / 16.2<br>(70.2 / 17.8) |
| | All (log-uniform) | 70.5 / 8.8<br>(77.7 / 9.8) | 53.9 / 41.2<br>(58.2 / 46.6) | 54.0 / 41.3<br>(58.2 / 46.7) | 53.9 / 41.3<br>(58.3 / 46.6) |
| `mathri_pownf_p7_x4` | (0, π/2] × {-4, …, 4} | 90.4 / 7.4<br>(98.3 / 8.7) | 124 / 18.4<br>(133 / 19.8) | 124 / 18.3<br>(133 / 19.8) | 124 / 18.4<br>(133 / 19.8) |
| | All (log-uniform) | 90.8 / 7.8<br>(98.9 / 9.0) | 86.0 / 12.7<br>(95.8 / 14.0) | 86.0 / 12.7<br>(95.6 / 14.0) | 86.1 / 12.6<br>(95.7 / 14.0) |
| `mathri_pownf_p7_x8` | (0, π/2] × {-4, …, 4} | 113 / 7.4<br>(122 / 8.0) | 177 / 15.9<br>(186 / 16.4) | 181 / 16.2<br>(186 / 16.5) | 183 / 16.3<br>(186 / 16.4) |
| | All (log-uniform) | 115 / 7.8<br>(124 / 8.4) | 133 / 12.0<br>(144 / 12.9) | 133 / 12.0<br>(143 / 12.9) | 133 / 12.0<br>(144 / 12.9) |
| `mathri_pownf_p7_x16` | (0, π/2] × {-4, …, 4} | 132 / 6.6<br>(144 / 7.3) | 237 / 13.8<br>(251 / 14.6) | 240 / 13.8<br>(249 / 14.7) | 239 / 13.9<br>(250 / 14.6) |
| | All (log-uniform) | 139 / 7.2<br>(150 / 7.8) | 213 / 12.7<br>(227 / 13.3) | 212 / 12.7<br>(227 / 13.3) | 213 / 12.8<br>(227 / 13.3) |
| `mathri_pownf_p9_x4` | (0, π/2] × {-4, …, 4} | 78.6 / 7.7<br>(—) | 126 / 18.1<br>(—) | 127 / 18.1<br>(—) | 126 / 18.2<br>(—) |
| | All (log-uniform) | 294 / 72.0<br>(—) | 87.4 / 12.8<br>(—) | 87.5 / 12.8<br>(—) | 87.5 / 12.7<br>(—) |
| `mathri_pownf_p9_x8` | (0, π/2] × {-4, …, 4} | 113 / 7.9<br>(—) | 172 / 15.5<br>(—) | 172 / 15.5<br>(—) | 172 / 15.5<br>(—) |
| | All (log-uniform) | 631 / 77.7<br>(—) | 133 / 11.9<br>(—) | 134 / 11.9<br>(—) | 133 / 12.0<br>(—) |
| `mathri_pownf_p9_x16` | (0, π/2] × {-4, …, 4} | 141 / 7.3<br>(—) | 239 / 14.0<br>(—) | 238 / 14.1<br>(—) | 238 / 14.0<br>(—) |
| | All (log-uniform) | 1250 / 78.9<br>(—) | 211 / 12.7<br>(—) | 211 / 12.7<br>(—) | 211 / 12.6<br>(—) |
| `mathri_pownf_p14_x4` | (0, π/2] × {-4, …, 4} | 69.0 / 6.6<br>(92.2 / 7.7) | 126 / 18.2<br>(134 / 19.6) | 126 / 18.2<br>(135 / 19.6) | 125 / 18.2<br>(134 / 19.6) |
| | All (log-uniform) | 291 / 71.5<br>(130 / 17.3) | 87.5 / 12.8<br>(96.8 / 14.1) | 87.5 / 12.8<br>(96.6 / 14.1) | 87.6 / 12.8<br>(96.6 / 14.1) |
| `mathri_pownf_p14_x8` | (0, π/2] × {-4, …, 4} | 102 / 6.9<br>(122 / 7.8) | 172 / 15.5<br>(186 / 16.4) | 172 / 15.5<br>(186 / 16.4) | 172 / 15.6<br>(186 / 16.4) |
| | All (log-uniform) | 627 / 77.5<br>(167 / 15.3) | 133 / 12.0<br>(144 / 12.8) | 133 / 11.9<br>(144 / 12.8) | 133 / 12.0<br>(144 / 12.8) |
| `mathri_pownf_p14_x16` | (0, π/2] × {-4, …, 4} | 124 / 6.4<br>(141 / 7.1) | 238 / 14.1<br>(253 / 14.6) | 237 / 13.9<br>(253 / 14.8) | 238 / 13.9<br>(253 / 14.7) |
| | All (log-uniform) | 1237 / 78.0<br>(251 / 14.5) | 210 / 12.8<br>(226 / 13.3) | 211 / 12.7<br>(227 / 13.4) | 210 / 12.7<br>(227 / 13.5) |
| `mathri_pownf_p14_f64` | (0, π/2] × {-4, …, 4} | 69.5 / 8.0<br>(75.3 / 8.7) | 64.7 / 16.2<br>(70.2 / 17.6) | 64.7 / 16.2<br>(70.2 / 17.6) | 64.7 / 16.2<br>(70.2 / 17.6) |
| | All (log-uniform) | 69.5 / 8.5<br>(75.3 / 9.3) | 53.8 / 41.3<br>(58.3 / 46.4) | 53.9 / 41.3<br>(58.1 / 46.5) | 53.9 / 41.4<br>(58.2 / 46.5) |
| `mathri_pownf_in` | (0, π/2] × {-4, …, 4} | 47.8 / 14.4<br>(55.4 / 15.7) | 159 / 157<br>(167 / 167) | 159 / 157<br>(167 / 167) | 160 / 158<br>(167 / 167) |
| | All (log-uniform) | 73.8 / 48.8<br>(78.8 / 49.7) | 171 / 169<br>(173 / 173) | 171 / 169<br>(173 / 174) | 171 / 169<br>(173 / 174) |
| `mathri_pownf_in_x4` | (0, π/2] × {-4, …, 4} | 91.2 / 13.5<br>(104 / 15.3) | 196 / 48.9<br>(207 / 52.6) | 193 / 48.8<br>(206 / 52.6) | 196 / 49.4<br>(207 / 52.7) |
| | All (log-uniform) | 210 / 51.9<br>(212 / 52.3) | 311 / 77.9<br>(313 / 78.4) | 311 / 77.8<br>(312 / 78.3) | 311 / 77.9<br>(312 / 78.3) |
| `mathri_pownf_in_x8` | (0, π/2] × {-4, …, 4} | 125 / 12.3<br>(138 / 13.8) | 223 / 27.5<br>(246 / 30.5) | 223 / 27.6<br>(246 / 30.3) | 223 / 27.6<br>(246 / 30.6) |
| | All (log-uniform) | 422 / 52.8<br>(432 / 53.1) | 529 / 65.7<br>(528 / 65.8) | 527 / 65.8<br>(529 / 65.9) | 527 / 65.7<br>(529 / 65.9) |
| `mathri_pownf_in_x16` | (0, π/2] × {-4, …, 4} | 213 / 12.3<br>(223 / 12.8) | 326 / 20.6<br>(342 / 21.2) | 327 / 20.7<br>(340 / 21.2) | 327 / 20.6<br>(341 / 21.3) |
| | All (log-uniform) | 872 / 55.5<br>(885 / 56.3) | 1001 / 63.7<br>(1016 / 64.5) | 999 / 63.7<br>(1015 / 64.7) | 1001 / 63.7<br>(1015 / 64.5) |
| `mathri_powrf_cr` | (0, π/2] × [-4, 4] | 70.5 / 10.4<br>(82.6 / 12.4) | 85.6 / 14.4<br>(92.7 / 16.0) | 85.6 / 14.3<br>(92.7 / 16.0) | 85.6 / 14.4<br>(92.7 / 16.0) |
| | All (log-uniform) | 70.9 / 10.7<br>(82.9 / 12.7) | 70.8 / 22.4<br>(78.6 / 24.7) | 70.8 / 22.4<br>(78.6 / 24.7) | 70.8 / 22.3<br>(78.6 / 24.7) |
| `mathri_powrf_cr_x4` | (0, π/2] × [-4, 4] | 90.1 / 10.7<br>(101 / 13.1) | 106 / 14.5<br>(115 / 16.2) | 106 / 14.5<br>(115 / 16.3) | 106 / 14.5<br>(116 / 16.3) |
| | All (log-uniform) | 91.6 / 11.1<br>(102 / 13.4) | 118 / 20.0<br>(127 / 21.8) | 117 / 19.9<br>(127 / 21.8) | 118 / 19.8<br>(127 / 21.8) |
| `mathri_powrf_cr_x8` | (0, π/2] × [-4, 4] | 118 / 9.9<br>(130 / 11.3) | 142 / 12.4<br>(152 / 13.2) | 142 / 12.4<br>(152 / 13.2) | 142 / 12.4<br>(152 / 13.2) |
| | All (log-uniform) | 120 / 10.3<br>(132 / 11.8) | 160 / 15.6<br>(170 / 16.3) | 160 / 15.5<br>(170 / 16.4) | 160 / 15.5<br>(170 / 16.3) |
| `mathri_powrf_cr_x16` | (0, π/2] × [-4, 4] | 149 / 8.8<br>(165 / 9.6) | 194 / 10.9<br>(198 / 11.3) | 193 / 11.2<br>(196 / 11.3) | 193 / 10.9<br>(198 / 11.3) |
| | All (log-uniform) | 160 / 9.4<br>(175 / 10.3) | 238 / 14.0<br>(250 / 14.5) | 239 / 13.9<br>(251 / 14.6) | 239 / 13.9<br>(249 / 14.5) |
| `mathri_powrf_p0_f64` | (0, π/2] × [-4, 4] | 70.2 / 8.7<br>(78.4 / 10.1) | 97.3 / 14.9<br>(107 / 17.1) | 97.3 / 14.9<br>(106 / 17.1) | 97.3 / 14.9<br>(107 / 17.2) |
| | All (log-uniform) | 70.5 / 9.0<br>(78.6 / 10.4) | 97.3 / 15.8<br>(107 / 18.2) | 97.3 / 15.8<br>(107 / 18.2) | 97.3 / 15.8<br>(107 / 18.2) |
| `mathri_powrf_p0_f64_x4` | (0, π/2] × [-4, 4] | 89.3 / 7.8<br>(97.7 / 9.3) | 113 / 14.8<br>(121 / 16.4) | 113 / 14.8<br>(122 / 16.4) | 113 / 14.8<br>(121 / 16.4) |
| | All (log-uniform) | 90.1 / 8.1<br>(99.2 / 9.6) | 116 / 15.8<br>(125 / 17.5) | 116 / 15.8<br>(125 / 17.5) | 116 / 15.8<br>(125 / 17.5) |
| `mathri_powrf_p0_f64_x8` | (0, π/2] × [-4, 4] | 112 / 7.6<br>(123 / 8.5) | 152 / 13.0<br>(161 / 13.8) | 152 / 12.9<br>(161 / 13.8) | 151 / 12.9<br>(161 / 13.8) |
| | All (log-uniform) | 114 / 7.9<br>(125 / 8.9) | 158 / 13.9<br>(169 / 14.8) | 158 / 13.8<br>(169 / 14.8) | 158 / 13.9<br>(169 / 14.8) |
| `mathri_powrf_p0_f64_x16` | (0, π/2] × [-4, 4] | 133 / 6.9<br>(148 / 7.7) | 184 / 10.2<br>(199 / 11.1) | 184 / 10.1<br>(200 / 11.1) | 184 / 10.2<br>(198 / 11.0) |
| | All (log-uniform) | 139 / 7.3<br>(157 / 8.3) | 198 / 11.2<br>(210 / 11.9) | 198 / 11.2<br>(211 / 12.1) | 198 / 11.2<br>(212 / 11.9) |
| `mathri_powrf_p7` | (0, π/2] × [-4, 4] | 67.5 / 8.3<br>(75.6 / 9.2) | 97.3 / 14.9<br>(105 / 16.9) | 97.3 / 14.9<br>(105 / 16.9) | 97.3 / 14.9<br>(105 / 16.9) |
| | All (log-uniform) | 67.5 / 8.5<br>(74.8 / 9.5) | 97.3 / 15.8<br>(105 / 17.8) | 97.3 / 15.8<br>(105 / 17.8) | 97.3 / 15.8<br>(105 / 17.8) |
| `mathri_powrf_p7_x4` | (0, π/2] × [-4, 4] | 86.8 / 7.3<br>(94.7 / 8.5) | 113 / 14.9<br>(122 / 16.4) | 112 / 14.9<br>(122 / 16.4) | 113 / 14.9<br>(122 / 16.4) |
| | All (log-uniform) | 87.3 / 7.6<br>(95.5 / 8.8) | 116 / 15.9<br>(125 / 17.5) | 116 / 15.9<br>(125 / 17.5) | 116 / 15.8<br>(125 / 17.5) |
| `mathri_powrf_p7_x8` | (0, π/2] × [-4, 4] | 111 / 7.4<br>(119 / 7.8) | 152 / 12.9<br>(161 / 14.0) | 151 / 12.9<br>(161 / 13.9) | 152 / 12.9<br>(161 / 14.0) |
| | All (log-uniform) | 112 / 7.5<br>(122 / 8.2) | 158 / 13.9<br>(169 / 14.8) | 158 / 13.8<br>(169 / 14.8) | 158 / 13.8<br>(169 / 14.8) |
| `mathri_powrf_p7_x16` | (0, π/2] × [-4, 4] | 128 / 6.6<br>(137 / 7.2) | 185 / 10.2<br>(194 / 10.8) | 184 / 10.2<br>(194 / 10.7) | 184 / 10.2<br>(194 / 10.8) |
| | All (log-uniform) | 133 / 7.1<br>(145 / 7.7) | 198 / 11.2<br>(210 / 12.0) | 198 / 11.2<br>(210 / 12.0) | 198 / 11.2<br>(210 / 12.0) |
| `mathri_powrf_p9_x4` | (0, π/2] × [-4, 4] | 75.4 / 5.8<br>(108 / 10.0) | 115 / 15.0<br>(125 / 16.5) | 115 / 15.0<br>(125 / 16.5) | 115 / 15.0<br>(125 / 16.5) |
| | All (log-uniform) | 231 / 51.6<br>(287 / 64.0) | 118 / 16.0<br>(129 / 17.6) | 118 / 16.0<br>(129 / 17.6) | 118 / 15.9<br>(129 / 17.6) |
| `mathri_powrf_p9_x8` | (0, π/2] × [-4, 4] | 102 / 6.0<br>(137 / 9.0) | 153 / 13.2<br>(161 / 13.8) | 154 / 12.9<br>(161 / 13.8) | 151 / 12.9<br>(161 / 13.8) |
| | All (log-uniform) | 412 / 48.4<br>(491 / 57.5) | 158 / 13.8<br>(168 / 14.9) | 158 / 13.8<br>(168 / 14.9) | 158 / 13.7<br>(168 / 14.9) |
| `mathri_powrf_p9_x16` | (0, π/2] × [-4, 4] | 116 / 5.6<br>(163 / 8.2) | 184 / 10.2<br>(198 / 11.1) | 184 / 10.3<br>(198 / 11.0) | 184 / 10.2<br>(197 / 11.0) |
| | All (log-uniform) | 742 / 46.5<br>(883 / 55.4) | 198 / 11.2<br>(211 / 12.1) | 198 / 11.2<br>(212 / 12.1) | 197 / 11.2<br>(210 / 12.0) |
| `mathri_powrf_p14_x4` | (0, π/2] × [-4, 4] | 65.8 / 4.8<br>(88.1 / 5.8) | 115 / 14.9<br>(125 / 16.5) | 115 / 15.0<br>(125 / 16.5) | 115 / 15.0<br>(125 / 16.5) |
| | All (log-uniform) | 224 / 49.7<br>(112 / 16.3) | 118 / 15.9<br>(129 / 17.6) | 118 / 16.0<br>(128 / 17.6) | 118 / 16.0<br>(129 / 17.6) |
| `mathri_powrf_p14_x8` | (0, π/2] × [-4, 4] | 91.1 / 4.8<br>(116 / 6.1) | 154 / 12.9<br>(161 / 13.9) | 153 / 12.9<br>(161 / 13.8) | 155 / 13.0<br>(162 / 13.8) |
| | All (log-uniform) | 403 / 47.0<br>(148 / 13.9) | 158 / 13.7<br>(169 / 14.8) | 158 / 13.8<br>(169 / 14.8) | 158 / 13.8<br>(169 / 14.8) |
| `mathri_powrf_p14_x16` | (0, π/2] × [-4, 4] | 102 / 4.6<br>(125 / 5.4) | 184 / 10.2<br>(199 / 11.1) | 184 / 10.3<br>(197 / 11.0) | 184 / 10.2<br>(198 / 11.0) |
| | All (log-uniform) | 730 / 45.2<br>(225 / 12.9) | 197 / 11.1<br>(212 / 12.0) | 197 / 11.2<br>(212 / 12.0) | 197 / 11.2<br>(211 / 12.0) |
| `mathri_powrf_p14_f64` | (0, π/2] × [-4, 4] | 68.8 / 8.0<br>(74.7 / 8.7) | 98.9 / 15.3<br>(105 / 16.8) | 98.8 / 15.3<br>(105 / 16.8) | 98.9 / 15.3<br>(105 / 16.8) |
| | All (log-uniform) | 69.2 / 8.3<br>(75.0 / 9.1) | 99.3 / 16.2<br>(105 / 17.8) | 99.3 / 16.2<br>(105 / 17.8) | 99.3 / 16.2<br>(105 / 17.8) |
| `mathri_powrf_in` | (0, π/2] × [-4, 4] | 75.4 / 12.7<br>(87.2 / 14.5) | 162 / 161<br>(115 / 28.0) | 162 / 161<br>(115 / 28.0) | 162 / 161<br>(115 / 28.1) |
| | All (log-uniform) | 78.0 / 49.5<br>(87.6 / 56.5) | 157 / 156<br>(84.1 / 66.9) | 157 / 156<br>(84.1 / 66.9) | 157 / 156<br>(83.9 / 66.9) |
| `mathri_powrf_in_x4` | (0, π/2] × [-4, 4] | 86.7 / 12.3<br>(97.8 / 14.3) | 186 / 47.3<br>(147 / 23.3) | 186 / 47.4<br>(147 / 23.3) | 186 / 47.2<br>(147 / 23.3) |
| | All (log-uniform) | 95.3 / 18.2<br>(107 / 20.4) | 194 / 48.7<br>(144 / 28.7) | 193 / 48.7<br>(144 / 28.7) | 194 / 48.7<br>(144 / 28.7) |
| `mathri_powrf_in_x8` | (0, π/2] × [-4, 4] | 125 / 11.4<br>(138 / 12.5) | 211 / 27.1<br>(194 / 19.2) | 212 / 27.2<br>(194 / 19.1) | 212 / 27.0<br>(194 / 19.1) |
| | All (log-uniform) | 155 / 14.9<br>(162 / 16.0) | 243 / 30.7<br>(195 / 20.4) | 242 / 30.6<br>(195 / 20.4) | 243 / 30.6<br>(195 / 20.4) |
| `mathri_powrf_in_x16` | (0, π/2] × [-4, 4] | 177 / 10.7<br>(204 / 11.7) | 285 / 17.8<br>(298 / 18.5) | 285 / 17.8<br>(296 / 18.3) | 285 / 17.8<br>(297 / 18.2) |
| | All (log-uniform) | 248 / 15.3<br>(277 / 16.2) | 358 / 22.3<br>(316 / 19.4) | 358 / 22.3<br>(317 / 19.4) | 358 / 22.3<br>(316 / 19.4) |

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
