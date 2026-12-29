# `mathri_sinpi_*`, `mathri_cospi_*`, `mathri_tanpi_*`: binary64 sin(πx), cos(πx), tan(πx)

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `__sinpi` | [-π/2, π/2] | 46.3 / 19.3 | 46.4 / 19.4 | 46.4 / 19.6 | 46.4 / 19.4 |
| | All (log-uniform) | 42.7 / 17.8 | 42.6 / 17.8 | 42.7 / 17.7 | 42.6 / 17.8 |
| CORE-MATH `sinpi` | [-π/2, π/2] | 70.3 / 17.5 | 70.4 / 17.6 | 70.3 / 17.5 | 70.3 / 17.6 |
| | All (log-uniform) | 30.5 / 21.6 | 30.6 / 21.6 | 30.6 / 21.6 | 30.6 / 21.6 |
| GSL `gsl_sf_sin_pi` | [-π/2, π/2] | 104 / 57.9 | 104 / 57.3 | 104 / 57.4 | 104 / 56.3 |
| | All (log-uniform) | 74.3 / 32.4 | 73.7 / 31.6 | 74.4 / 32.2 | 74.0 / 31.3 |
| Metallic `sinpi` | [-π/2, π/2] | 73.8 / 21.3 | 74.1 / 21.7 | 74.2 / 21.6 | 74.3 / 21.7 |
| | All (log-uniform) | 29.7 / 19.9 | 29.7 / 19.8 | 29.7 / 19.9 | 29.7 / 19.9 |
| pxfm `f_sinpi` | [-π/2, π/2] | 51.0 / 11.0 | 51.9 / 12.4 | 51.9 / 12.4 | 51.8 / 12.4 |
| | All (log-uniform) | 31.4 / 19.2 | 31.4 / 19.1 | 31.3 / 19.2 | 31.4 / 19.2 |
| `mathri_sinpi_cr` | [-π/2, π/2] | 39.7 / 8.1<br>(46.2 / 13.4) | 70.7 / 17.2<br>(113 / 33.8) | 70.6 / 17.2<br>(113 / 33.8) | 70.7 / 17.3<br>(113 / 34.3) |
| | All (log-uniform) | 37.4 / 24.5<br>(37.2 / 24.4) | 147 / 144<br>(70.5 / 39.8) | 148 / 144<br>(70.4 / 39.9) | 156 / 153<br>(70.2 / 40.1) |
| `mathri_sinpi_cr_x2` | [-π/2, π/2] | 51.4 / 8.6<br>(55.2 / 12.0) | 81.2 / 16.2<br>(110 / 27.0) | 81.2 / 16.3<br>(110 / 27.0) | 81.5 / 16.3<br>(110 / 27.4) |
| | All (log-uniform) | 72.2 / 27.5<br>(71.5 / 27.4) | 246 / 123<br>(114 / 28.0) | 248 / 123<br>(114 / 27.9) | 248 / 123<br>(115 / 28.1) |
| `mathri_sinpi_cr_x4` | [-π/2, π/2] | 81.6 / 8.9<br>(88.4 / 11.9) | 129 / 17.3<br>(163 / 27.4) | 129 / 17.3<br>(163 / 27.4) | 129 / 17.4<br>(164 / 27.9) |
| | All (log-uniform) | 139 / 28.6<br>(144 / 29.5) | 378 / 88.8<br>(155 / 26.4) | 380 / 89.0<br>(155 / 26.2) | 386 / 90.1<br>(156 / 26.4) |
| `mathri_sinpi_cr_x8` | [-π/2, π/2] | 91.1 / 8.3<br>(118 / 11.7) | 162 / 15.2<br>(230 / 24.2) | 162 / 15.2<br>(229 / 24.2) | 163 / 15.3<br>(232 / 24.6) |
| | All (log-uniform) | 276 / 32.5<br>(273 / 32.3) | 547 / 65.8<br>(205 / 22.8) | 546 / 65.9<br>(205 / 22.9) | 555 / 66.3<br>(206 / 23.1) |
| `mathri_sinpi_p0` | [-π/2, π/2] | 39.1 / 6.2<br>(44.0 / 9.3) | 69.3 / 11.0<br>(109 / 24.3) | 69.5 / 11.0<br>(109 / 24.2) | 70.0 / 11.0<br>(109 / 24.2) |
| | All (log-uniform) | 25.4 / 19.0<br>(26.7 / 21.5) | 78.7 / 68.9<br>(62.3 / 42.5) | 78.7 / 68.9<br>(62.4 / 42.5) | 78.8 / 68.8<br>(62.1 / 42.6) |
| `mathri_sinpi_p0_x2` | [-π/2, π/2] | 50.1 / 6.6<br>(50.1 / 8.4) | 74.1 / 10.2<br>(96.7 / 16.4) | 74.1 / 10.2<br>(96.7 / 16.4) | 74.1 / 10.2<br>(96.8 / 16.4) |
| | All (log-uniform) | 56.0 / 22.9<br>(57.5 / 24.2) | 171 / 74.3<br>(130 / 29.3) | 171 / 74.1<br>(130 / 29.4) | 171 / 74.1<br>(130 / 29.4) |
| `mathri_sinpi_p0_x4` | [-π/2, π/2] | 81.1 / 6.9<br>(80.8 / 8.4) | 112 / 11.1<br>(131 / 16.6) | 112 / 11.3<br>(131 / 16.6) | 112 / 11.2<br>(131 / 16.6) |
| | All (log-uniform) | 123 / 25.2<br>(126 / 26.3) | 324 / 72.0<br>(171 / 30.4) | 324 / 72.0<br>(171 / 30.4) | 324 / 72.0<br>(171 / 30.5) |
| `mathri_sinpi_p0_x8` | [-π/2, π/2] | 86.6 / 6.7<br>(97.8 / 7.9) | 130 / 10.1<br>(164 / 14.5) | 130 / 10.2<br>(164 / 14.6) | 130 / 10.1<br>(164 / 14.7) |
| | All (log-uniform) | 238 / 27.9<br>(246 / 29.0) | 548 / 64.2<br>(284 / 33.3) | 549 / 64.2<br>(284 / 33.3) | 548 / 64.3<br>(284 / 33.4) |
| `mathri_sinpi_p2` | [-π/2, π/2] | 45.2 / 5.5<br>(54.4 / 7.7) | 128 / 128<br>(109 / 24.2) | 128 / 128<br>(109 / 24.2) | 128 / 128<br>(109 / 24.2) |
| | All (log-uniform) | 25.8 / 18.9<br>(26.2 / 18.9) | 109 / 109<br>(62.1 / 42.7) | 109 / 108<br>(62.1 / 42.6) | 109 / 109<br>(62.3 / 42.7) |
| `mathri_sinpi_p2_x2` | [-π/2, π/2] | 37.3 / 3.8<br>(46.5 / 5.0) | 124 / 62.6<br>(94.7 / 16.3) | 124 / 62.6<br>(94.7 / 16.3) | 124 / 62.1<br>(94.7 / 16.3) |
| | All (log-uniform) | 47.8 / 16.4<br>(42.1 / 14.7) | 127 / 63.9<br>(129 / 29.4) | 127 / 64.0<br>(129 / 29.4) | 127 / 63.9<br>(129 / 29.4) |
| `mathri_sinpi_p2_x4` | [-π/2, π/2] | 63.2 / 4.5<br>(71.2 / 5.8) | 154 / 35.2<br>(131 / 16.5) | 154 / 35.2<br>(131 / 16.6) | 154 / 35.2<br>(131 / 16.6) |
| | All (log-uniform) | 68.6 / 8.8<br>(66.0 / 8.6) | 159 / 36.5<br>(171 / 30.4) | 159 / 36.6<br>(171 / 30.4) | 159 / 36.6<br>(171 / 30.5) |
| `mathri_sinpi_p2_x8` | [-π/2, π/2] | 64.3 / 4.4<br>(80.8 / 6.0) | 165 / 19.3<br>(163 / 14.6) | 164 / 19.1<br>(163 / 14.7) | 165 / 19.4<br>(163 / 14.7) |
| | All (log-uniform) | 85.8 / 7.3<br>(90.6 / 7.5) | 186 / 22.1<br>(284 / 33.4) | 186 / 22.0<br>(284 / 33.3) | 186 / 22.1<br>(285 / 33.4) |
| `mathri_sinpi_p2_row` | [-π/2, π/2] | 33.0 / 5.5<br>(—) | 70.0 / 11.0<br>(—) | 70.2 / 11.0<br>(—) | 70.4 / 11.0<br>(—) |
| | All (log-uniform) | 25.2 / 19.0<br>(—) | 78.6 / 69.3<br>(—) | 78.5 / 69.4<br>(—) | 78.4 / 69.3<br>(—) |
| `mathri_sinpi_p3` | [-π/2, π/2] | 42.4 / 5.0<br>(46.7 / 6.6) | 125 / 125<br>(109 / 24.2) | 125 / 125<br>(109 / 24.3) | 126 / 125<br>(109 / 24.2) |
| | All (log-uniform) | 25.4 / 19.2<br>(25.9 / 19.5) | 109 / 108<br>(62.1 / 42.2) | 109 / 108<br>(62.1 / 42.2) | 109 / 107<br>(62.2 / 42.2) |
| `mathri_sinpi_p3_x2` | [-π/2, π/2] | 33.8 / 3.5<br>(39.3 / 4.5) | 120 / 60.5<br>(94.7 / 16.3) | 120 / 60.1<br>(94.7 / 16.3) | 120 / 60.5<br>(94.7 / 16.4) |
| | All (log-uniform) | 46.4 / 16.5<br>(41.2 / 14.8) | 129 / 64.7<br>(130 / 29.6) | 129 / 64.6<br>(129 / 29.6) | 129 / 64.8<br>(129 / 29.5) |
| `mathri_sinpi_p3_x4` | [-π/2, π/2] | 58.0 / 4.3<br>(63.4 / 5.1) | 149 / 34.5<br>(131 / 16.6) | 149 / 34.5<br>(131 / 16.6) | 149 / 34.6<br>(131 / 16.6) |
| | All (log-uniform) | 68.3 / 8.8<br>(64.7 / 8.5) | 159 / 36.4<br>(171 / 30.4) | 159 / 36.4<br>(171 / 30.4) | 159 / 36.4<br>(171 / 30.5) |
| `mathri_sinpi_p3_x8` | [-π/2, π/2] | 60.6 / 4.1<br>(67.8 / 5.1) | 161 / 19.0<br>(164 / 14.5) | 161 / 18.9<br>(164 / 14.6) | 161 / 19.1<br>(164 / 14.6) |
| | All (log-uniform) | 84.8 / 7.2<br>(85.9 / 7.2) | 185 / 21.8<br>(284 / 33.3) | 186 / 22.0<br>(284 / 33.3) | 186 / 21.9<br>(284 / 33.3) |
| `mathri_sinpi_p7_row` | [-π/2, π/2] | 32.2 / 5.0<br>(—) | 69.9 / 11.0<br>(—) | 70.0 / 11.0<br>(—) | 70.2 / 11.0<br>(—) |
| | All (log-uniform) | 24.8 / 19.1<br>(—) | 78.4 / 69.6<br>(—) | 78.5 / 69.5<br>(—) | 78.5 / 69.6<br>(—) |
| `mathri_sinpi_p25_row` | [-π/2, π/2] | 32.2 / 5.0<br>(—) | 69.9 / 11.0<br>(—) | 69.9 / 11.0<br>(—) | 70.3 / 11.0<br>(—) |
| | All (log-uniform) | 24.8 / 19.1<br>(—) | 78.7 / 69.8<br>(—) | 78.7 / 69.7<br>(—) | 78.6 / 69.7<br>(—) |
| `mathri_sinpi_p26` | [-π/2, π/2] | 40.3 / 5.0<br>(44.5 / 5.0) | 123 / 123<br>(109 / 24.2) | 123 / 123<br>(109 / 24.2) | 123 / 123<br>(109 / 24.3) |
| | All (log-uniform) | 25.5 / 19.6<br>(25.7 / 18.8) | 109 / 109<br>(62.2 / 42.3) | 109 / 109<br>(62.2 / 42.3) | 109 / 109<br>(62.1 / 42.3) |
| `mathri_sinpi_p26_x2` | [-π/2, π/2] | 32.3 / 3.0<br>(35.6 / 3.5) | 117 / 59.0<br>(94.7 / 16.3) | 117 / 59.0<br>(94.7 / 16.3) | 117 / 59.1<br>(94.8 / 16.3) |
| | All (log-uniform) | 40.7 / 14.6<br>(40.9 / 14.7) | 123 / 61.2<br>(129 / 29.5) | 122 / 61.3<br>(129 / 29.7) | 122 / 61.1<br>(129 / 29.6) |
| `mathri_sinpi_p26_x4` | [-π/2, π/2] | 56.0 / 3.7<br>(60.9 / 4.2) | 150 / 34.3<br>(131 / 16.5) | 149 / 33.9<br>(131 / 16.5) | 150 / 33.9<br>(131 / 16.5) |
| | All (log-uniform) | 63.1 / 8.1<br>(63.4 / 8.1) | 152 / 34.6<br>(171 / 30.2) | 152 / 34.6<br>(172 / 30.3) | 151 / 34.4<br>(171 / 30.3) |
| `mathri_sinpi_p26_x8` | [-π/2, π/2] | 59.1 / 3.6<br>(64.0 / 4.0) | 156 / 18.6<br>(164 / 14.7) | 156 / 18.6<br>(164 / 14.7) | 156 / 18.6<br>(163 / 14.7) |
| | All (log-uniform) | 79.7 / 6.5<br>(82.5 / 6.8) | 175 / 20.6<br>(285 / 33.3) | 177 / 20.6<br>(285 / 33.3) | 175 / 20.6<br>(284 / 33.4) |
| `mathri_sinpi_in` | [-π/2, π/2] | 47.2 / 13.7<br>(55.0 / 18.5) | 137 / 137<br>(120 / 33.9) | 138 / 137<br>(120 / 33.8) | 138 / 137<br>(120 / 33.9) |
| | All (log-uniform) | 44.7 / 27.5<br>(45.5 / 27.2) | 132 / 132<br>(46.8 / 23.7) | 132 / 132<br>(46.8 / 23.7) | 132 / 132<br>(46.8 / 23.8) |
| `mathri_sinpi_in_x2` | [-π/2, π/2] | 63.3 / 14.2<br>(68.3 / 18.0) | 164 / 82.6<br>(114 / 29.6) | 164 / 82.5<br>(114 / 29.6) | 164 / 82.8<br>(114 / 29.6) |
| | All (log-uniform) | 81.4 / 29.6<br>(81.4 / 29.1) | 167 / 84.6<br>(92.4 / 28.6) | 167 / 84.6<br>(92.2 / 28.5) | 167 / 84.6<br>(92.2 / 28.6) |
| `mathri_sinpi_in_x4` | [-π/2, π/2] | 104 / 14.4<br>(112 / 18.4) | 196 / 48.2<br>(166 / 28.8) | 196 / 48.3<br>(166 / 28.8) | 196 / 48.0<br>(166 / 28.9) |
| | All (log-uniform) | 151 / 31.8<br>(154 / 32.0) | 243 / 60.2<br>(176 / 35.7) | 243 / 60.2<br>(176 / 35.8) | 243 / 60.3<br>(175 / 35.9) |
| `mathri_sinpi_in_x8` | [-π/2, π/2] | 132 / 13.8<br>(165 / 18.4) | 246 / 30.4<br>(247 / 27.3) | 245 / 30.1<br>(247 / 27.3) | 244 / 30.1<br>(246 / 27.4) |
| | All (log-uniform) | 291 / 35.1<br>(294 / 35.2) | 397 / 49.0<br>(293 / 33.7) | 398 / 49.1<br>(293 / 33.8) | 397 / 49.2<br>(293 / 33.8) |
| Apple `__cospi` | [-π/2, π/2] | 47.0 / 19.9 | 46.9 / 19.9 | 47.0 / 19.9 | 47.0 / 20.0 |
| | All (log-uniform) | 33.3 / 17.7 | 33.3 / 17.6 | 33.2 / 17.7 | 33.2 / 17.6 |
| CORE-MATH `cospi` | [-π/2, π/2] | 71.7 / 18.4 | 71.9 / 18.4 | 71.8 / 18.4 | 71.9 / 18.4 |
| | All (log-uniform) | 22.6 / 19.7 | 22.4 / 19.6 | 22.5 / 19.7 | 22.4 / 19.6 |
| GSL `gsl_sf_cos_pi` | [-π/2, π/2] | 116 / 60.2 | 116 / 59.5 | 117 / 59.5 | 117 / 59.7 |
| | All (log-uniform) | 69.0 / 33.4 | 68.9 / 32.8 | 68.7 / 33.9 | 68.6 / 33.1 |
| Metallic `cospi` | [-π/2, π/2] | 73.0 / 20.6 | 73.1 / 20.8 | 73.0 / 20.8 | 73.0 / 20.8 |
| | All (log-uniform) | 21.0 / 18.3 | 21.1 / 18.3 | 21.0 / 18.3 | 21.1 / 18.3 |
| pxfm `f_cospi` | [-π/2, π/2] | 50.9 / 10.9 | 51.9 / 11.7 | 52.0 / 11.6 | 52.0 / 11.7 |
| | All (log-uniform) | 23.0 / 17.6 | 22.9 / 17.3 | 23.0 / 17.4 | 22.9 / 17.4 |
| `mathri_cospi_cr` | [-π/2, π/2] | 43.1 / 8.3<br>(49.2 / 13.2) | 70.8 / 17.1<br>(111 / 33.2) | 70.9 / 17.1<br>(111 / 33.1) | 71.0 / 17.2<br>(112 / 33.6) |
| | All (log-uniform) | 26.3 / 21.2<br>(27.0 / 21.9) | 82.4 / 78.3<br>(66.4 / 44.2) | 82.5 / 79.4<br>(66.4 / 44.2) | 81.8 / 79.3<br>(66.5 / 44.2) |
| `mathri_cospi_cr_x2` | [-π/2, π/2] | 54.4 / 8.7<br>(57.3 / 11.8) | 83.0 / 16.8<br>(111 / 25.1) | 82.9 / 16.8<br>(111 / 25.1) | 83.2 / 16.9<br>(111 / 25.5) |
| | All (log-uniform) | 59.5 / 23.1<br>(61.1 / 23.6) | 178 / 88.3<br>(119 / 26.0) | 181 / 88.7<br>(119 / 26.0) | 181 / 88.5<br>(119 / 26.0) |
| `mathri_cospi_cr_x4` | [-π/2, π/2] | 85.3 / 9.0<br>(92.2 / 11.7) | 129 / 18.0<br>(161 / 27.1) | 129 / 17.9<br>(162 / 27.0) | 129 / 18.0<br>(162 / 27.3) |
| | All (log-uniform) | 120 / 24.6<br>(134 / 27.7) | 343 / 81.5<br>(151 / 22.7) | 345 / 81.7<br>(151 / 22.7) | 352 / 81.3<br>(151 / 22.7) |
| `mathri_cospi_cr_x8` | [-π/2, π/2] | 108 / 8.8<br>(122 / 11.9) | 168 / 16.6<br>(226 / 23.7) | 167 / 16.7<br>(226 / 23.7) | 168 / 16.8<br>(228 / 24.0) |
| | All (log-uniform) | 237 / 27.8<br>(259 / 30.6) | 596 / 73.2<br>(188 / 18.7) | 597 / 73.4<br>(187 / 18.7) | 607 / 73.7<br>(188 / 18.7) |
| `mathri_cospi_p0` | [-π/2, π/2] | 42.2 / 6.5<br>(47.1 / 9.3) | 70.4 / 11.0<br>(111 / 24.9) | 70.3 / 11.0<br>(111 / 24.8) | 70.5 / 11.0<br>(111 / 24.9) |
| | All (log-uniform) | 26.2 / 19.0<br>(27.5 / 21.1) | 69.6 / 67.5<br>(78.8 / 39.7) | 69.5 / 67.7<br>(78.8 / 39.7) | 69.4 / 67.5<br>(78.8 / 39.8) |
| `mathri_cospi_p0_x2` | [-π/2, π/2] | 53.0 / 6.8<br>(53.1 / 8.5) | 75.2 / 9.9<br>(97.0 / 16.4) | 75.2 / 9.9<br>(97.0 / 16.4) | 75.3 / 9.9<br>(97.1 / 16.4) |
| | All (log-uniform) | 59.1 / 22.0<br>(60.2 / 23.3) | 163 / 73.4<br>(117 / 22.9) | 163 / 73.3<br>(117 / 22.9) | 163 / 73.2<br>(117 / 22.9) |
| `mathri_cospi_p0_x4` | [-π/2, π/2] | 83.9 / 7.2<br>(84.5 / 8.4) | 114 / 11.0<br>(131 / 17.1) | 114 / 11.0<br>(130 / 17.2) | 114 / 11.0<br>(130 / 17.2) |
| | All (log-uniform) | 123 / 24.7<br>(126 / 26.0) | 307 / 69.7<br>(151 / 20.5) | 306 / 69.8<br>(151 / 20.5) | 307 / 69.5<br>(151 / 20.6) |
| `mathri_cospi_p0_x8` | [-π/2, π/2] | 90.6 / 7.2<br>(99.3 / 8.1) | 126 / 10.0<br>(163 / 14.4) | 126 / 10.1<br>(163 / 14.4) | 126 / 10.0<br>(163 / 14.4) |
| | All (log-uniform) | 239 / 28.0<br>(248 / 29.0) | 479 / 56.8<br>(184 / 17.2) | 479 / 56.4<br>(184 / 17.2) | 481 / 56.3<br>(184 / 17.1) |
| `mathri_cospi_p2` | [-π/2, π/2] | 48.9 / 6.1<br>(58.5 / 8.2) | 130 / 130<br>(111 / 24.8) | 129 / 130<br>(111 / 24.8) | 130 / 129<br>(111 / 24.8) |
| | All (log-uniform) | 22.4 / 19.0<br>(22.7 / 19.1) | 107 / 106<br>(78.8 / 39.7) | 108 / 106<br>(78.7 / 39.7) | 108 / 106<br>(78.7 / 39.7) |
| `mathri_cospi_p2_x2` | [-π/2, π/2] | 41.1 / 3.8<br>(50.4 / 5.2) | 123 / 62.6<br>(96.8 / 16.4) | 123 / 62.5<br>(96.9 / 16.4) | 123 / 62.5<br>(96.8 / 16.4) |
| | All (log-uniform) | 47.0 / 16.3<br>(41.5 / 15.0) | 127 / 63.7<br>(118 / 22.9) | 127 / 63.6<br>(118 / 22.9) | 127 / 63.5<br>(118 / 22.9) |
| `mathri_cospi_p2_x4` | [-π/2, π/2] | 63.5 / 4.6<br>(73.8 / 6.0) | 153 / 35.2<br>(130 / 17.2) | 153 / 35.4<br>(130 / 17.2) | 153 / 35.2<br>(130 / 17.2) |
| | All (log-uniform) | 69.4 / 8.6<br>(65.7 / 8.4) | 159 / 36.5<br>(150 / 20.5) | 159 / 36.3<br>(150 / 20.4) | 159 / 36.6<br>(151 / 20.5) |
| `mathri_cospi_p2_x8` | [-π/2, π/2] | 65.1 / 4.4<br>(80.3 / 5.6) | 171 / 20.2<br>(162 / 14.4) | 171 / 19.8<br>(162 / 14.3) | 170 / 20.3<br>(162 / 14.3) |
| | All (log-uniform) | 87.2 / 7.6<br>(87.2 / 7.3) | 187 / 21.9<br>(184 / 17.2) | 187 / 21.9<br>(184 / 17.2) | 187 / 22.0<br>(184 / 17.1) |
| `mathri_cospi_p2_row` | [-π/2, π/2] | 35.6 / 6.0<br>(—) | 70.4 / 11.0<br>(—) | 70.3 / 11.0<br>(—) | 70.1 / 11.0<br>(—) |
| | All (log-uniform) | 21.9 / 19.2<br>(—) | 64.6 / 64.0<br>(—) | 64.8 / 64.2<br>(—) | 64.6 / 64.0<br>(—) |
| `mathri_cospi_p3` | [-π/2, π/2] | 46.5 / 5.3<br>(53.7 / 7.1) | 127 / 127<br>(111 / 24.8) | 127 / 127<br>(111 / 24.8) | 127 / 127<br>(111 / 24.8) |
| | All (log-uniform) | 22.3 / 19.1<br>(22.6 / 19.1) | 107 / 106<br>(78.7 / 39.7) | 107 / 106<br>(78.7 / 39.7) | 107 / 106<br>(78.8 / 39.7) |
| `mathri_cospi_p3_x2` | [-π/2, π/2] | 38.8 / 3.5<br>(44.8 / 4.6) | 122 / 61.1<br>(96.7 / 16.4) | 122 / 60.6<br>(96.6 / 16.4) | 121 / 61.1<br>(96.8 / 16.4) |
| | All (log-uniform) | 46.9 / 16.3<br>(40.8 / 14.7) | 127 / 63.5<br>(117 / 22.9) | 127 / 63.6<br>(117 / 23.0) | 127 / 63.5<br>(117 / 22.9) |
| `mathri_cospi_p3_x4` | [-π/2, π/2] | 59.3 / 4.1<br>(68.2 / 5.0) | 151 / 35.0<br>(130 / 17.2) | 150 / 34.7<br>(130 / 17.2) | 150 / 35.0<br>(130 / 17.2) |
| | All (log-uniform) | 68.5 / 8.5<br>(64.5 / 8.3) | 159 / 36.5<br>(150 / 20.5) | 158 / 36.4<br>(150 / 20.6) | 159 / 36.2<br>(150 / 20.5) |
| `mathri_cospi_p3_x8` | [-π/2, π/2] | 61.1 / 4.0<br>(74.4 / 4.7) | 160 / 18.6<br>(162 / 14.4) | 161 / 18.6<br>(162 / 14.4) | 159 / 18.6<br>(162 / 14.3) |
| | All (log-uniform) | 87.4 / 7.4<br>(87.7 / 7.2) | 187 / 22.2<br>(184 / 17.1) | 187 / 22.1<br>(184 / 17.2) | 187 / 22.3<br>(184 / 17.1) |
| `mathri_cospi_p7_row` | [-π/2, π/2] | 35.3 / 5.0<br>(—) | 70.3 / 11.0<br>(—) | 70.3 / 11.0<br>(—) | 70.5 / 11.0<br>(—) |
| | All (log-uniform) | 22.0 / 19.0<br>(—) | 64.9 / 64.2<br>(—) | 64.6 / 63.9<br>(—) | 64.5 / 63.9<br>(—) |
| `mathri_cospi_p9` | [-π/2, π/2] | —<br>(38.9 / 6.0) | —<br>(111 / 24.8) | —<br>(111 / 24.8) | —<br>(111 / 24.8) |
| | All (log-uniform) | —<br>(26.0 / 19.0) | —<br>(78.7 / 39.7) | —<br>(78.7 / 39.8) | —<br>(78.8 / 39.6) |
| `mathri_cospi_p9_x2` | [-π/2, π/2] | —<br>(42.9 / 6.0) | —<br>(96.8 / 16.4) | —<br>(96.9 / 16.4) | —<br>(97.0 / 16.4) |
| | All (log-uniform) | —<br>(58.0 / 21.8) | —<br>(117 / 22.9) | —<br>(117 / 22.9) | —<br>(117 / 22.8) |
| `mathri_cospi_p9_x4` | [-π/2, π/2] | —<br>(70.7 / 6.1) | —<br>(131 / 17.2) | —<br>(130 / 17.1) | —<br>(131 / 17.1) |
| | All (log-uniform) | —<br>(122 / 24.1) | —<br>(150 / 20.5) | —<br>(150 / 20.5) | —<br>(150 / 20.5) |
| `mathri_cospi_p9_x8` | [-π/2, π/2] | —<br>(82.8 / 6.4) | —<br>(163 / 14.4) | —<br>(163 / 14.3) | —<br>(163 / 14.4) |
| | All (log-uniform) | —<br>(237 / 27.7) | —<br>(183 / 17.1) | —<br>(183 / 17.2) | —<br>(184 / 17.2) |
| `mathri_cospi_p25_row` | [-π/2, π/2] | 36.0 / 5.0<br>(—) | 70.5 / 11.0<br>(—) | 70.2 / 11.0<br>(—) | 70.1 / 11.0<br>(—) |
| | All (log-uniform) | 22.0 / 19.1<br>(—) | 64.7 / 64.2<br>(—) | 64.6 / 64.2<br>(—) | 64.6 / 64.0<br>(—) |
| `mathri_cospi_p26` | [-π/2, π/2] | 44.9 / 5.0<br>(34.2 / 6.0) | 126 / 128<br>(111 / 24.9) | 125 / 128<br>(111 / 24.8) | 126 / 126<br>(111 / 24.8) |
| | All (log-uniform) | 22.5 / 19.8<br>(25.7 / 19.1) | 108 / 106<br>(78.7 / 39.7) | 108 / 106<br>(78.7 / 39.7) | 108 / 107<br>(78.7 / 39.8) |
| `mathri_cospi_p26_x2` | [-π/2, π/2] | 36.1 / 2.8<br>(38.2 / 5.3) | 120 / 60.1<br>(96.9 / 16.4) | 119 / 60.6<br>(96.9 / 16.4) | 119 / 60.5<br>(96.9 / 16.4) |
| | All (log-uniform) | 39.8 / 14.6<br>(57.7 / 21.9) | 123 / 61.4<br>(117 / 22.9) | 123 / 61.5<br>(117 / 22.9) | 123 / 61.4<br>(117 / 22.9) |
| `mathri_cospi_p26_x4` | [-π/2, π/2] | 57.6 / 3.5<br>(70.0 / 5.4) | 148 / 33.5<br>(130 / 17.0) | 148 / 33.5<br>(130 / 17.1) | 148 / 33.6<br>(130 / 17.1) |
| | All (log-uniform) | 61.9 / 7.7<br>(121 / 23.7) | 154 / 35.2<br>(150 / 20.5) | 153 / 35.0<br>(150 / 20.5) | 152 / 34.9<br>(150 / 20.5) |
| `mathri_cospi_p26_x8` | [-π/2, π/2] | 59.8 / 3.7<br>(79.7 / 6.0) | 154 / 17.9<br>(163 / 14.4) | 155 / 18.2<br>(163 / 14.4) | 154 / 17.9<br>(163 / 14.4) |
| | All (log-uniform) | 84.5 / 6.8<br>(238 / 28.1) | 177 / 20.9<br>(184 / 17.2) | 177 / 21.0<br>(184 / 17.2) | 177 / 21.0<br>(184 / 17.2) |
| `mathri_cospi_p26_poly` | [-π/2, π/2] | —<br>(51.7 / 5.4) | —<br>(111 / 24.8) | —<br>(111 / 24.8) | —<br>(111 / 24.8) |
| | All (log-uniform) | —<br>(22.5 / 19.1) | —<br>(78.8 / 39.8) | —<br>(78.8 / 39.8) | —<br>(78.8 / 39.7) |
| `mathri_cospi_p26_poly_x2` | [-π/2, π/2] | —<br>(42.0 / 3.6) | —<br>(96.8 / 16.4) | —<br>(96.8 / 16.4) | —<br>(96.8 / 16.3) |
| | All (log-uniform) | —<br>(40.2 / 14.6) | —<br>(118 / 23.0) | —<br>(118 / 23.0) | —<br>(118 / 23.0) |
| `mathri_cospi_p26_poly_x4` | [-π/2, π/2] | —<br>(65.7 / 4.1) | —<br>(130 / 17.1) | —<br>(131 / 17.1) | —<br>(131 / 17.2) |
| | All (log-uniform) | —<br>(64.0 / 7.9) | —<br>(150 / 20.5) | —<br>(150 / 20.6) | —<br>(150 / 20.5) |
| `mathri_cospi_p26_poly_x8` | [-π/2, π/2] | —<br>(69.5 / 4.1) | —<br>(162 / 14.4) | —<br>(162 / 14.4) | —<br>(163 / 14.4) |
| | All (log-uniform) | —<br>(86.4 / 7.0) | —<br>(184 / 17.2) | —<br>(184 / 17.2) | —<br>(184 / 17.2) |
| `mathri_cospi_in` | [-π/2, π/2] | 50.0 / 13.3<br>(58.0 / 18.2) | 138 / 139<br>(119 / 33.6) | 140 / 138<br>(119 / 33.5) | 141 / 138<br>(119 / 33.6) |
| | All (log-uniform) | 45.3 / 35.5<br>(46.7 / 37.1) | 131 / 131<br>(44.0 / 31.6) | 134 / 135<br>(44.1 / 31.6) | 134 / 135<br>(44.0 / 31.5) |
| `mathri_cospi_in_x2` | [-π/2, π/2] | 64.9 / 14.0<br>(70.7 / 18.1) | 164 / 82.6<br>(113 / 29.8) | 164 / 82.5<br>(113 / 29.9) | 164 / 82.6<br>(114 / 29.9) |
| | All (log-uniform) | 89.8 / 38.7<br>(92.8 / 40.1) | 176 / 89.6<br>(89.5 / 33.9) | 176 / 89.6<br>(89.4 / 33.7) | 176 / 89.6<br>(89.4 / 33.9) |
| `mathri_cospi_in_x4` | [-π/2, π/2] | 104 / 14.2<br>(112 / 18.1) | 195 / 48.4<br>(168 / 29.3) | 195 / 48.4<br>(168 / 29.4) | 195 / 48.3<br>(168 / 29.4) |
| | All (log-uniform) | 189 / 41.7<br>(198 / 44.0) | 274 / 67.8<br>(148 / 28.1) | 275 / 67.8<br>(149 / 28.2) | 274 / 67.8<br>(148 / 28.2) |
| `mathri_cospi_in_x8` | [-π/2, π/2] | 137 / 13.6<br>(169 / 18.4) | 245 / 30.1<br>(247 / 28.0) | 245 / 29.8<br>(246 / 27.4) | 244 / 30.0<br>(246 / 27.9) |
| | All (log-uniform) | 374 / 45.7<br>(397 / 48.3) | 473 / 58.8<br>(263 / 29.9) | 475 / 58.9<br>(263 / 30.0) | 472 / 58.7<br>(263 / 29.9) |
| Apple `__tanpi` | [-π/2, π/2] | 55.3 / 19.4 | 55.3 / 19.4 | 55.3 / 19.4 | 55.3 / 19.3 |
| | All (log-uniform) | 48.0 / 17.7 | 48.0 / 17.8 | 48.0 / 17.8 | 48.0 / 17.9 |
| CORE-MATH `tanpi` | [-π/2, π/2] | 87.4 / 17.7 | 87.4 / 17.9 | 87.4 / 17.9 | 87.4 / 17.8 |
| | All (log-uniform) | 33.2 / 21.1 | 33.2 / 21.1 | 33.2 / 21.2 | 33.2 / 21.3 |
| Metallic `tanpi` | [-π/2, π/2] | 86.0 / 18.6 | 85.9 / 18.6 | 85.9 / 18.6 | 86.9 / 18.7 |
| | All (log-uniform) | 32.0 / 19.6 | 32.1 / 19.4 | 32.1 / 19.3 | 32.1 / 19.6 |
| pxfm `f_tanpi` | [-π/2, π/2] | 68.9 / 13.2 | 69.3 / 13.1 | 69.2 / 13.1 | 69.3 / 13.1 |
| | All (log-uniform) | 37.0 / 18.2 | 37.2 / 18.4 | 37.2 / 18.3 | 37.2 / 18.4 |
| `mathri_tanpi_cr` | [-π/2, π/2] | 50.8 / 14.6<br>(110 / 37.7) | 104 / 30.8<br>(176 / 65.6) | 105 / 30.8<br>(176 / 65.6) | 105 / 31.0<br>(176 / 66.4) |
| | All (log-uniform) | 39.1 / 24.8<br>(42.2 / 25.6) | 148 / 146<br>(79.5 / 49.0) | 148 / 146<br>(79.8 / 48.9) | 157 / 156<br>(79.9 / 49.4) |
| `mathri_tanpi_cr_x2` | [-π/2, π/2] | 60.3 / 12.0<br>(121 / 31.3) | 120 / 28.2<br>(180 / 50.8) | 120 / 28.2<br>(179 / 50.9) | 121 / 28.4<br>(180 / 51.8) |
| | All (log-uniform) | 72.0 / 27.2<br>(77.5 / 28.8) | 273 / 136<br>(153 / 41.0) | 274 / 136<br>(153 / 41.1) | 275 / 136<br>(153 / 41.4) |
| `mathri_tanpi_cr_x4` | [-π/2, π/2] | 90.8 / 11.9<br>(185 / 31.5) | 186 / 29.4<br>(264 / 51.2) | 186 / 29.4<br>(264 / 51.1) | 187 / 29.7<br>(266 / 51.8) |
| | All (log-uniform) | 143 / 29.6<br>(152 / 31.5) | 413 / 97.8<br>(218 / 39.5) | 414 / 98.1<br>(218 / 39.5) | 423 / 98.0<br>(218 / 39.8) |
| `mathri_tanpi_cr_x8` | [-π/2, π/2] | 114 / 11.6<br>(270 / 29.4) | 245 / 26.2<br>(391 / 44.7) | 246 / 26.2<br>(391 / 44.7) | 248 / 26.6<br>(395 / 45.4) |
| | All (log-uniform) | 268 / 31.8<br>(299 / 35.6) | 586 / 71.9<br>(308 / 35.5) | 587 / 71.9<br>(308 / 35.5) | 602 / 72.3<br>(310 / 35.8) |
| `mathri_tanpi_p0` | [-π/2, π/2] | 49.3 / 12.1<br>(99.9 / 25.2) | 99.0 / 18.6<br>(163 / 44.3) | 99.0 / 18.8<br>(163 / 44.4) | 99.0 / 18.7<br>(163 / 44.3) |
| | All (log-uniform) | 27.7 / 19.2<br>(30.4 / 19.4) | 82.5 / 72.0<br>(76.0 / 58.0) | 82.5 / 72.0<br>(76.0 / 57.9) | 82.5 / 71.9<br>(76.0 / 57.9) |
| `mathri_tanpi_p0_x2` | [-π/2, π/2] | 58.5 / 10.0<br>(84.3 / 17.3) | 104 / 16.6<br>(143 / 28.7) | 104 / 16.6<br>(143 / 28.7) | 104 / 16.6<br>(143 / 28.7) |
| | All (log-uniform) | 58.1 / 23.0<br>(61.3 / 23.6) | 192 / 83.3<br>(177 / 42.4) | 192 / 83.3<br>(177 / 42.4) | 192 / 83.2<br>(177 / 42.3) |
| `mathri_tanpi_p0_x4` | [-π/2, π/2] | 91.5 / 9.7<br>(128 / 17.2) | 150 / 17.7<br>(190 / 28.6) | 150 / 17.7<br>(190 / 28.6) | 150 / 17.7<br>(190 / 28.6) |
| | All (log-uniform) | 125 / 25.4<br>(133 / 27.1) | 364 / 81.4<br>(230 / 46.1) | 364 / 81.5<br>(230 / 46.1) | 364 / 81.4<br>(230 / 46.1) |
| `mathri_tanpi_p0_x8` | [-π/2, π/2] | 118 / 9.4<br>(172 / 16.5) | 172 / 15.5<br>(243 / 24.2) | 172 / 15.4<br>(243 / 24.2) | 172 / 15.5<br>(243 / 24.2) |
| | All (log-uniform) | 246 / 29.0<br>(260 / 30.4) | 590 / 69.4<br>(372 / 44.5) | 590 / 69.7<br>(372 / 44.5) | 590 / 69.5<br>(372 / 44.6) |
| `mathri_tanpi_p2` | [-π/2, π/2] | 39.1 / 5.8<br>(45.0 / 7.5) | 99.1 / 18.8<br>(163 / 44.3) | 99.0 / 18.9<br>(163 / 44.4) | 99.0 / 19.0<br>(163 / 44.3) |
| | All (log-uniform) | 25.4 / 19.0<br>(25.8 / 18.9) | 79.8 / 70.2<br>(76.0 / 57.7) | 79.6 / 70.4<br>(76.3 / 57.8) | 79.8 / 70.3<br>(76.0 / 57.8) |
| `mathri_tanpi_p2_x2` | [-π/2, π/2] | 39.1 / 4.2<br>(44.9 / 5.1) | 101 / 16.5<br>(141 / 28.5) | 101 / 16.5<br>(141 / 28.5) | 101 / 16.4<br>(141 / 28.5) |
| | All (log-uniform) | 41.4 / 14.7<br>(41.5 / 14.8) | 181 / 78.4<br>(178 / 42.3) | 181 / 78.4<br>(178 / 42.4) | 181 / 78.4<br>(178 / 42.4) |
| `mathri_tanpi_p2_x4` | [-π/2, π/2] | 60.7 / 4.7<br>(67.9 / 5.7) | 150 / 17.7<br>(191 / 28.5) | 150 / 17.7<br>(190 / 28.6) | 150 / 17.6<br>(190 / 28.6) |
| | All (log-uniform) | 64.3 / 8.6<br>(66.5 / 8.8) | 335 / 74.3<br>(232 / 46.0) | 335 / 74.4<br>(232 / 46.1) | 335 / 74.2<br>(232 / 46.1) |
| `mathri_tanpi_p2_x8` | [-π/2, π/2] | 65.4 / 5.0<br>(74.0 / 5.5) | 172 / 15.4<br>(171 / 20.0) | 172 / 15.4<br>(171 / 20.3) | 172 / 15.4<br>(171 / 20.2) |
| | All (log-uniform) | 89.0 / 8.1<br>(92.6 / 8.3) | 499 / 58.2<br>(189 / 22.2) | 499 / 58.4<br>(189 / 22.3) | 500 / 58.1<br>(188 / 22.2) |
| `mathri_tanpi_p19` | [-π/2, π/2] | 36.6 / 5.0<br>(40.8 / 5.5) | 99.1 / 18.9<br>(163 / 44.4) | 99.0 / 18.9<br>(163 / 44.4) | 99.0 / 18.9<br>(163 / 44.4) |
| | All (log-uniform) | 25.4 / 18.9<br>(25.6 / 18.9) | 79.7 / 70.2<br>(75.8 / 57.7) | 79.6 / 70.3<br>(76.1 / 57.7) | 79.6 / 70.3<br>(75.8 / 57.8) |
| `mathri_tanpi_p19_x2` | [-π/2, π/2] | 36.3 / 3.7<br>(40.9 / 4.3) | 101 / 16.5<br>(141 / 28.5) | 101 / 16.5<br>(141 / 28.5) | 101 / 16.5<br>(141 / 28.5) |
| | All (log-uniform) | 41.0 / 14.7<br>(41.1 / 14.7) | 181 / 78.3<br>(178 / 42.4) | 181 / 78.3<br>(178 / 42.4) | 181 / 78.3<br>(178 / 42.4) |
| `mathri_tanpi_p19_x4` | [-π/2, π/2] | 57.3 / 4.2<br>(62.9 / 4.6) | 150 / 17.6<br>(191 / 28.1) | 150 / 17.6<br>(190 / 28.0) | 150 / 17.6<br>(190 / 28.0) |
| | All (log-uniform) | 64.2 / 8.3<br>(64.4 / 8.3) | 333 / 73.9<br>(231 / 45.9) | 333 / 73.9<br>(231 / 46.0) | 333 / 73.8<br>(231 / 46.0) |
| `mathri_tanpi_p19_x8` | [-π/2, π/2] | 60.8 / 4.5<br>(66.2 / 4.7) | 172 / 15.5<br>(164 / 19.1) | 172 / 15.5<br>(164 / 19.3) | 172 / 15.6<br>(164 / 19.2) |
| | All (log-uniform) | 88.0 / 7.7<br>(89.5 / 7.9) | 501 / 58.0<br>(186 / 22.1) | 500 / 58.1<br>(185 / 22.1) | 500 / 58.2<br>(186 / 22.0) |
| `mathri_tanpi_in` | [-π/2, π/2] | 63.6 / 20.9<br>(114 / 38.5) | 152 / 153<br>(178 / 63.0) | 152 / 153<br>(178 / 63.0) | 152 / 153<br>(178 / 63.0) |
| | All (log-uniform) | 48.0 / 24.7<br>(50.8 / 25.7) | 131 / 134<br>(51.3 / 24.9) | 131 / 134<br>(51.4 / 24.9) | 131 / 134<br>(51.3 / 24.9) |
| `mathri_tanpi_in_x2` | [-π/2, π/2] | 77.5 / 19.4<br>(126 / 35.1) | 176 / 89.5<br>(176 / 52.9) | 175 / 89.5<br>(176 / 52.9) | 176 / 89.5<br>(176 / 52.9) |
| | All (log-uniform) | 81.2 / 27.1<br>(86.1 / 28.2) | 166 / 84.0<br>(100 / 30.2) | 166 / 83.9<br>(100 / 30.4) | 166 / 83.6<br>(100 / 30.4) |
| `mathri_tanpi_in_x4` | [-π/2, π/2] | 121 / 19.6<br>(194 / 34.6) | 215 / 53.8<br>(263 / 51.4) | 214 / 53.9<br>(263 / 51.4) | 215 / 53.9<br>(263 / 51.4) |
| | All (log-uniform) | 151 / 30.4<br>(160 / 32.5) | 242 / 60.1<br>(185 / 38.1) | 242 / 60.1<br>(186 / 37.8) | 241 / 59.9<br>(185 / 37.9) |
| `mathri_tanpi_in_x8` | [-π/2, π/2] | 170 / 18.9<br>(284 / 32.2) | 282 / 35.0<br>(412 / 47.5) | 281 / 35.1<br>(413 / 47.4) | 282 / 35.0<br>(413 / 47.5) |
| | All (log-uniform) | 293 / 35.0<br>(318 / 38.3) | 388 / 48.6<br>(336 / 39.4) | 388 / 48.6<br>(336 / 39.3) | 388 / 48.6<br>(337 / 39.2) |

## What is promised

Off the zeros and poles, `p0` is faithful, `pN` is within 2<sup>N</sup> ulps, and `cr` is correctly rounded to nearest-even. At the zeros and poles the result is the word IEEE 754-2019 (9.2.1) gives, as for the [binary32 functions](pif.md):

* `sinpi(n)` is a zero with the sign of `x`;
* `cospi(n + ½)` is `+0`;
* `tanpi(+n)` is `+0` for even `n` and `-0` for odd `n`, and `tanpi(-n) = -tanpi(n)`;
* `tanpi(n + ½)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Pi.SinPiSpec64`, `CosPiSpec64` and `TanPiSpec64` in [`Mathri/Pi/Spec.lean`](../Mathri/Pi/Spec.lean). `p0` and the `pN` use no axiom.

`cr` rests on the axioms in [`Mathri/Pi/F64/CR/TMD.lean`](../Mathri/Pi/F64/CR/TMD.lean): `sinpi_tmd`, `cospi_tmd` and `tanpi_tmd` say that `sin(πa)`, `cos(πa)` and `tan(πa)`, for `2^-60 ≤ a < 2^52`, are never within `2^-120` relative of a rounding boundary, and `pix_tmd` says the same of `πa` below `2^-60` with `2^-110`. `sinpi` and `cospi` use `sinpi_tmd`, `cospi_tmd` and `pix_tmd`, since they share the accurate path; `tanpi` uses `tanpi_tmd` and `pix_tmd`. They are taken from CORE-MATH's lists of hard-to-round inputs (`sinpi.wc`, `cospi.wc`, `tanpi.wc`) with about ten and four bits of margin; [`tools/tmd_pi64.c`](../tools/tmd_pi64.c) checks the lists against the bounds with MPFR.

## Programs

Every tier has a program of its own on `2^-60 ≤ |x| < 2^43`, with FMA:

| Tiers | `sinpi`, `cospi` | `tanpi` |
|---|---|---|
| `cr`, `p0`, `in` | [one kernel](#the-kernel-of-cr-p0-and-in) on a table row | [one kernel](#the-kernel-of-cr-p0-and-in) on two table entries |
| `pN`, scalar | [the same rows, short polynomials](#pn-on-the-rows-of-cr): `p2`, `p7`, `p25` | [no table](#pn): one quotient, `p2`, `p19` |
| `pN`, SPMD | [no table](#pn): one polynomial, `p2`, `p3`, `p26` | the same |

Elsewhere `pN` runs [a light program on its own kernel](#far-arguments). `cr`, `p0` and `in` call there, and where a test fails, cold, the older program described next. [Without FMA](#without-fma) `cr`, `p0` and `in` have the same kernel with split products.

That program runs on `a = |x|` and, for `sinpi` and `tanpi`, put the sign bit of `x` back at the end.

* At `a ≥ 2^52`, `x` is an integer. Below `2^53` its parity is the last bit of its word; above, it is even. `sinpi` and `tanpi` return the signed zero above, and `cospi` returns ±1.
* At `a < 2^-60`, `sinpi` and `tanpi` return `RN(x·RN(π))`, and `cospi` returns 1. The first is faithful down to the subnormals: `RN(π)` is within 2<sup>-54.5</sup> relative of π.
* Otherwise the reduction is exact: `a' = a - 2·round(a/2)` in [-1, 1], `y = 128·a'`, `K = round(y)`, `t = y - K`. So `t·π/128` is the reduced argument, and `|t| ≤ ½`.
* `rh + rl = t·(π/128)` as a double-double, with `π/128` as two doubles and one FMA for the error of `t·P1`. It is within 2<sup>-102</sup> relative (`Mathri.Pi.ppDD_spec`).
* At `t = 0` and `K ≡ 0 (mod 64)`, i.e. `2a` an integer, the result is a word of a four-entry table, indexed by `K mod 256 / 64`.
* Elsewhere the faithful kernel of [`mathri_sin_p0`](sin.md) runs at the table entry `K` (`sinpi`) or `K + 64` (`cospi`). `tanpi` divides the double-doubles of the fast kernel of `mathri_sin_cr` at the two entries, as [`mathri_tan_p0`](tan.md) does.

Without FMA, that program of `p0` and `cr` of the three functions and `in` of `sinpi` and `cospi` first takes a fast path on `2^-60 ≤ |x| < 2^43`, one unsigned comparison of the word (`Mathri/Pi/F64/Fast.lean`). It works on the signed `x`, with one shifter: `kf = x + 1.5·2^45` rounds `x` to a multiple `K/128`, `t = x - (kf - 1.5·2^45)` is exact and `|t| ≤ 1/256` (`ppRed45_spec`), and `K mod 256` is the low word of `kf`. Then `rh + rl = t·π` (`ppnDD128_spec`, bit for bit the double-double above on `128·t`), the exact cases come from the table, and the kernel runs at `K` or `K + 64` with no absolute value and no final sign. For `tanpi` (`Mathri/Pi/F64/FastTan.lean`) the `tan` kernel runs at `K`; at `x = n/2` the result is the zero of sign `sign(x) xor (n/2 mod 2)` for even `n`, and for odd `n` the infinity of sign `(K >> 7) & 1` with divide-by-zero, both from the low word of `kf`. The second stage of `cr` with FMA has the same fast path.

### The kernel of `cr`, `p0` and `in`

With FMA the three share the reduction above (`K` and the exact `t`, with no double-double of `t·π`), and one kernel, which gives `h + l`; `p0` returns `RN(h + l)`, and `cr` and `in` test it first.

`sinpi` and `cospi` (`Mathri/Pi/F64/RowKernel.lean`) take a row of four doubles, `S + S' ≈ sin a` and `P + P' ≈ π·cos a` at `a = Kπ/128` (`Mathri/Pi/F64/RowsData.lean`, written by [`tools/synth_pi_rows.py`](../tools/synth_pi_rows.py)). As the table holds `π·cos a`, the argument stays in half-turns, where it is one exact double:

    s = t·t
    c = fma(s, fma(s, C2, C1), C0)       (cos(πt) - 1)/t²
    d = fma(s, fma(s, D2, D1), D0)       (sin(πt)/(πt) - 1)/t²
    u = P·t;  u' = fma(P, t, -u)
    h = S + u;  h' = (S - h) + u
    l = fma(s, fma(u, d, S·c), (h' + S') + fma(P', t, u'))

`h + l` is within `168·2^-69` of the value, relatively.

`tanpi` (`Mathri/Pi/F64/TauKernel.lean`) takes `S + S' ≈ sin a` and `C + C' ≈ cos a` from the table of `sin`, and `τ = tan(πt)`:

    tan(a + πt) = (S + C·τ)/(C - S·τ)

with one polynomial and one division, whose quotient `q0` is corrected once by its remainder: `q0 + rr·inv` is within `47·2^-69`. The former kernel had two polynomials, of `sin` and `cos`.

* `p0` (`rowP0Fn_spec`, `tauP0Fn_spec`) rounds the pair once: 0.5 ulp and a little, off the subnormals.
* `cr` (`rowCRFn_spec`, `tauCRFn_spec`) returns it where `h + (l ± w·h)` agree, `w = 192/2^69` (`tanpi`: `68/2^69`). Elsewhere the second stage runs ([below](#cr)).
* `in` (`rowInFn_spec`, `tauInFn_spec`) returns `h` and the neighbour on the side of `l` where the value is clear of the binary64 numbers and of the midpoints between them by a margin (`Mathri.F64.NbrS`), `3/512` ulp for `sinpi` and `cospi` and `25/2^14` for `tanpi`. No axiom is needed there. Elsewhere the [interval program](#interval-versions) runs.

The certified functions are in [`Mathri/Pi/F64/RowInst.lean`](../Mathri/Pi/F64/RowInst.lean).

### `pN` on the rows of `cr`

In scalar code, `pN` of `sinpi` and `cospi` with FMA (`mathri_{sin,cos}pi_p2_row`, `_p7_row` and `_p25_row`, [`Mathri/Pi/F64/RowLow.lean`](../Mathri/Pi/F64/RowLow.lean)) takes the reduction, the row and the leading coefficients of the kernel above, and rounds once at the end without error-free sums:

    y = S + fma(s, fma(u, d, S·c), m)

| | `c`, `d` | `m` | Proved, in units of 2<sup>-53</sup> relative |
|---|---|---|---|
| `p2` | `C0`…`C2`, `D0`…`D2` | `fma(P, t, S')` | 3.91 |
| `p7` | `C0`, `C1`, `D0`, `D1` | `u` | 122 |
| `p25` | `C0`, `D0` | `u` | 2·10<sup>7</sup> |

In `p2` four roundings of the size of a unit are left: of `P` in the table, of `m`, of the sum with `s·(…)` and of the last sum. The first three are relative to `|πt|`, at most 1.02 times the result. The polynomials are at the end of the dependence chain in the table-free programs and off it here, where they multiply `s ≤ 2^-16`, so the latency is below that of `p0`, which a table-free `p2` does not reach on the M4 by the estimate of [`tools/m4est.py`](optimizing.md). The SPMD versions keep the table-free programs, as a row is a gather in each lane.

### `pN`

The table-free `pN` programs have no table and no branch but the range test and `t = 0`: one shifted sum rounds `x` to a multiple of 1 (`tanpi`: of ½), and one polynomial, or one quotient, covers the whole remainder.

    sinpi:  kf = x + C;  t = x - (kf - C)                       |t| ≤ ½,  ±sin(πt)
    cospi:  kf = x + C;  r = x - (kf - C);  t = ½ - |r|          ±sin(πt)
    tanpi:  kf = x + 1.5·2^51;  t = x - (kf - 1.5·2^51)          |t| ≤ ¼,  n/d or -d/n

`t` is exact in each, and the sign (for `tanpi` the parity of `K` too) is in the low bits of `kf`. The range is again `2^-60 ≤ |x| < 2^43`; [elsewhere](#far-arguments) the kernel runs behind another reduction. With `s = t²`:

| | Kernel | Bound |
|---|---|---|
| `mathri_sinpi_p2`, `mathri_cospi_p2` | `2t + t·(c0 + c1·s + … + c8·s^8)`, `c0 = RN(π - 2)` | 3.85·2<sup>-53</sup> |
| `mathri_sinpi_p3`, `mathri_cospi_p3` | `t·(c0 + … + c7·s^7)` | 7.88·2<sup>-53</sup> |
| `mathri_sinpi_p26`, `mathri_cospi_p26` | `t·(c0 + … + c4·s^4)` | 0.99·2<sup>-27</sup> |
| `mathri_tanpi_p2` | `n/d`, `n = 4t + t·(p0 + … + p3·s^3)`, `d` of degree 3 in `s` | 3.95·2<sup>-53</sup> |
| `mathri_tanpi_p19` | `n/d`, `n = t·(p0 + p1·s + p2·s²)`, `d` of degree 2 in `s` | 2<sup>-34</sup> |

Bounds are relative, `2^-53` relative being at most one ulp. In `p2` the exact `2t` (`4t`) carries most of the result, so that the last addition rounds nearly alone. The names in between run the next stronger program.

The shells take the kernel as a parameter with its promise (`Mathri.Pi.Mod1D.SinKer`, `CosKer`, `TanKer`, in `Mathri/Pi/F64/Mod1/`), and the kernels (`Mathri/Pi/F64/P2/Kernel.lean`, `TanKernel.lean` and the like) bound the polynomials piece by piece in `s` against the series of `sin(πt)/t` and `tan(πt)` with rational enclosures of the powers of π ([`Mathri/Real/PiSeries.lean`](../Mathri/Real/PiSeries.lean)).

On random and targeted inputs against MPFR the largest errors with FMA are 1.92, 3.91 and 4.79·10<sup>7</sup> ulps for `sinpi` and `cospi` (`p2` of `cospi` 2.11, `p3` 3.98), and 2.11 and 1.99·10<sup>5</sup> for `tanpi`.

### Far arguments

Outside `2^-60 ≤ |x| < 2^43` the `pN` programs call one of their own kernel (`Mathri.Pi.Mod1D.farFn`, [`Mathri/Pi/F64/Mod1/Far.lean`](../Mathri/Pi/F64/Mod1/Far.lean)). It has no table and no loop, and its choices are selects, so that the SPMD versions run it once for all lanes and not once for each lane out of the range:

* below `2^-60`, `x·RN(π)` (`cospi`: 1);
* below `2^53`, `x - 4m` for an integer `m`, exact, then the kernel;
* from `2^53` on, where `x` is an even integer, the zero with the sign of `x` (`cospi`: 1);
* for NaN and infinities, NaN.

### Kernel lower bounds

The kernels ask for `|sin(πa)|` and `|cos(πa)|` of at least 2<sup>-61</sup> when `2a` is not an integer. Near 0, `|sin(πa)| ≥ 2a ≥ 2^-59`. At `a ≥ ¼` a binary64 is a multiple of 2<sup>-54</sup>, so `a` is at least that far from the nearest multiple of ½, and both are at least 2<sup>-53</sup> (`Mathri.Pi.sin_pi_lower64`, `cos_pi_lower64`). The proofs are in `Mathri/Pi/F64*.lean`.

### `cr`

With FMA, `cr` has two stages. On `2^-60 ≤ |x| < 2^43`, off the exact points, the first runs [the kernel above](#the-kernel-of-cr-p0-and-in) and its rounding test. Where the test fails, and outside that range, the second stage is the program below, a work version named `mathri_sinpi_cr_dd` and so on.

The second stage shares the reduction, the table of exact points, the large inputs and the special values of `p0`. It differs in two places:

* Elsewhere on `[2^-60, 2^52)` the kernel is that of `mathri_sin_cr_dd` ([sin.md](sin.md)), with its Ziv test, at `K` or `K + 64`. If the test fails, the result is infinite and the accurate path (`c64_sinpi_accurate` or `c64_cospi_accurate`) runs on the word of `x`. That path is the integer reduction and the kernel of the accurate path of `mathri_sin_cr`, with `2^1258` in place of `⌊2^1258/π⌋`. The reduction is then exact: `128a = K + φ` with `φ` a multiple of `2^-224`. The kernel is within `2^-126` relative, under the `2^-120` of the axiom ([`Mathri/Pi/F64/CR/Acc.lean`](../Mathri/Pi/F64/CR/Acc.lean)).

  `tanpi` runs the kernel of `mathri_tan_cr_dd` ([tan.md](tan.md)) instead: the shared pair and one-division quotient at `K` and `K + 64`, with its Ziv test (`tan_cr_kernel`, width `3/2^69`). Its accurate path (`c64_tanpi_accurate`) is that of `mathri_tan_cr` on the exact reduction above: both integer kernels, each within `2^-126` of `sin(πa)` and `cos(πa)`, and their quotient by restoring division, rounded once. The result is within `2^-122` relative of `tan(πa)`, under the `2^-120` of `tanpi_tmd`, so unlike `tan` it needs no exception ([`Mathri/Pi/F64/CR/AccTan.lean`](../Mathri/Pi/F64/CR/AccTan.lean)). The test fails on about 0.007% of the inputs (0.002% for `sinpi`; [why](sin.md#the-test-of-the-second-stage)).
* Below `2^-60`, `cospi` returns 1, since `cos(πa)` is within `2^-116` of 1 and never reaches the midpoint `1 - 2^-54`. `sinpi` and `tanpi` compute `RN(πx)` in integers (`c64_pix_tiny`): `P = m·⌊π·2^126⌋` for the significand `m`, and the odd `2P + 1` scaled to the exponent of `x` is within `2^-126` relative of `πm` and never a tie. Shifting it with its round bit and sticky bit gives `RN(πx)`, subnormals included ([`Mathri/Pi/F64/CR/LinTiny*.lean`](../Mathri/Pi/F64/CR/LinTiny.lean)). `sin(πa)` and `tan(πa)` are within `2^-118` relative of `πa`, so `pix_tmd` makes `RN(sin(πa)) = RN(tan(πa)) = RN(πa)`.

The proofs are `Mathri.Pi.ppCRFn_spec` and `ppTanCRFn_spec` in [`Mathri/Pi/F64/CR/Spec.lean`](../Mathri/Pi/F64/CR/Spec.lean).

### Without FMA

`sinpi` and `cospi` of `cr`, `p0` and `in` run [the shell and the rows](#the-kernel-of-cr-p0-and-in) of the programs with FMA (`Mathri/Pi/F64/NoFma/RowKernel.lean`, `RowInst.lean`). `u = hi(P, 27)·hi(t, 26)` is exact, where `hi(a, k)` clears the low `k` bits of the word of `a`, and `u' = hi(P, 27)·(t - hi(t, 26)) + (P - hi(P, 27))·t` is the rest of `P·t` within 2<sup>-73</sup>; then

    h = S + u;  h' = (S - h) + u
    l = s·((P·t)·d + S·c) + ((h' + S') + (P'·t + u'))

`h + l` is within `109·2^-69` of the value (`rowKerN_spec`). `cr` tests it with the ends `h + (l ∓ 2^-62·h)`: `2^-62·h` is exact, so that they are what an FMA gives (`ends_nf`).

`tanpi` of `cr` and `in` runs that kernel at `K` and `K + 64`, `sin` and `cos` with one evaluation of `c` and `d`, and [the quotient of `tan` without FMA](tan.md#without-fma) (`Mathri/Pi/F64/NoFma/TauRow.lean`, `tanKerN_spec`): within `219·2^-69`, with a test `2^-61` wide in `cr` and a margin of `7/2^10` ulp in `in`. `p0` of `tanpi` keeps the older program, whose kernel is less accurate and faster.

Where a test fails, outside the range, and for `tanpi_p0`, the older programs run. They have the shell of the older program with FMA, reduction, table of exact points, large inputs and path below 2<sup>-60</sup>, with two changes:

* The double-double is computed without FMA (`Mathri.Pi.ppnDD`, [`Mathri/Pi/F64/NoFma/Red.lean`](../Mathri/Pi/F64/NoFma/Red.lean)). `p = hi(P1, 27)·hi(t, 26)` is exact, where `hi(a, k)` clears the low `k` bits of the word of `a`. `l = (hi(P1, 27)·(t - hi(t, 26)) + (P1 - hi(P1, 27))·t) + t·P2` carries the rest, and the Fast2Sum `rh = p + l`, `rl = (p - rh) + l` is exact. `rh + rl` is within 2<sup>-71</sup> relative of `t·π/128` (`ppnDD_spec`).
* The kernels are those of `sin` and `tan` without FMA ([sin.md](sin.md), [tan.md](tan.md)), which ask the reduction for 2<sup>-62</sup> (`sin` `p0`) and 2<sup>-69</sup> (`tan` `p0`, `sin` `cr`):
  * `p0` runs the faithful kernel of `sin` at `K` or `K + 64`, and for `tanpi` the quotient kernel of `tan` (`ppnSinFn_spec`, `ppnCosFn_spec`, `ppnTanFn_spec` in [`Mathri/Pi/F64/NoFma.lean`](../Mathri/Pi/F64/NoFma.lean)).
  * `pN` has its own programs, below.
  * `cr` of `sinpi` and `cospi` runs the two correctly rounded kernels of `sin` without FMA ([sin.md](sin.md#without-fma)), with their Ziv tests, and the same accurate path when both fail (`ppnCRFn_spec` in [`Mathri/Pi/F64/CR/NoFma.lean`](../Mathri/Pi/F64/CR/NoFma.lean)), under the same axioms.
  * `cr` of `tanpi` runs the quotient kernel of `tan` without FMA ([tan.md](tan.md#without-fma)), with its Ziv test, and the same accurate path when the test fails (`ppnTanCRFn_spec`).

The proofs take the double-double as a parameter with its promise (`PPDDOK dd ε δ`), and each kernel with its promise at that error (`PPKerOKe`, `SinCRKerOKe`, `TanKerOKe`), so the FMA programs and the FMA-free ones share them.

Their timings are in parentheses in the table of [Timings](#timings).

The largest errors measured for `p0` are those with FMA: 0.85 ulp, at the product `x·RN(π)` below 2<sup>-60</sup>.

#### `pN` without FMA

The [table-free programs](#pn) without FMA (`…NoFma` in `Mathri/Pi/F64/P*/Inst.lean`) are those with FMA, each `fma(a, b, c)` a product and a sum. Their roundings are small next to the last one, or next to the polynomial's distance, so the same bounds hold: the kernels are proved once, for `nf` true or false. The largest errors measured are 2.47, 4.16 and 4.79·10<sup>7</sup> ulps for `sinpi` and `cospi`, and 2.16 and 1.99·10<sup>5</sup> for `tanpi`.

Without FMA, but on the Apple M4 (`Registry.cospi.ladderNoFmaM4`), `cospi` keeps two programs on the table of `sin` in scalar code, 10–12% faster on x86 than the table-free ones: `mathri_cospi_p26` for `p26` and up, and `mathri_cospi_p9` for `p9` to `p25` ([`Mathri/Pi/F64/NoFma/Inst.lean`](../Mathri/Pi/F64/NoFma/Inst.lean)). They take the shell of `p0` without FMA with `rh = RN(t·P1)` and no `rl` (`Mathri.Pi.ppn1DD`, [`Mathri/Pi/F64/NoFma/Short.lean`](../Mathri/Pi/F64/NoFma/Short.lean)), within 1.35·2<sup>-53</sup> of `t·π/128`, and the kernels `d5nKer` and `d3nKer` of [`mathri_sin_p26` and `p9`](sin.md#without-fma), within 15·2<sup>-31</sup> and 227·2<sup>-52</sup>. The table-free `mathri_cospi_p26_poly` and `mathri_cospi_p3` run in the SPMD versions.

The errors of those two kernels, which the FMA-free `sin`, `cos` and `tan` use too, are dominated by the truncation, as with FMA; the looser reduction costs 2·2<sup>-52</sup> of the 227. Their third, `d2nKer` ([`Mathri/Sin/F64/P2/NoFma/Kernel.lean`](../Mathri/Sin/F64/P2/NoFma/Kernel.lean)), is the kernel of `mathri_sin_p2` with its two products split. The leading product `ch·rh` now rounds on its own, before `a5 = ch·rh + a4`: the tail is within 2<sup>-58</sup>·|sin a| + (2<sup>-52</sup> + 2<sup>-57</sup>)·|rh| of `sin(a + rh + rl)`, twice the `|rh|` term with FMA. `d1_rel` bounds `|rh|` by 2·|sin x|, which would give 4.3·2<sup>-53</sup> before the last rounding and 5.3 after. Near `kπ/128` the nearest multiple of π is at least 0.99·|r| away, where `sin` is at least 0.985·|r| (`sin_ge_sharp`), so `|rh| ≤ 1.02·|sin x|`: 2.33·2<sup>-53</sup> before the last rounding, 3.5·2<sup>-53</sup> after (`d2nKer_rel`), within 4 ulps.

## Interval versions

`mathri_sinpi_in`, `mathri_cospi_in` and `mathri_tanpi_in` (`Mathri/Pi/F64/IN/`, theorems `Mathri.Pi.F64.IN.Inst.sinpi_in`, `cospi_in`, `tanpi_in`) return a strict enclosure `[lo, hi]` of `f(x)` (`PiSpec64In`, `Mathri.F64.EnclX`), so that `lo` and `hi` are its directed roundings. At the zeros and poles both ends are the IEEE word of `cr` above. They first run [the kernel of `cr` and `p0`](#the-kernel-of-cr-p0-and-in), or [that without FMA](#without-fma), with a neighbour test (`Mathri.Pi.F64.RowInst.sinpi_in`, `Mathri.Pi.F64.NoFma.RowInst.sinpi_in` and so on). Where that fails runs the second stage of `cr`, or `cr` without FMA, with three changes:

* At the exact points of the table (`2a ∈ ℤ`, and for `tanpi` also `4a ∈ ℤ`, where `tan(πa) = ±1`) both ends are the table's value. `tanpi` tests `4a` (mask 31) with an 8-entry table instead of 4.
* Elsewhere on `[2^-60, 2^52)` the kernel is that of [`mathri_sin_in`](sin.md#interval-version) (`sin_in_kernel`) or [`mathri_tan_in`](tan.md) (`tan_in_kernel`): the double-double of `cr` and a test that needs no axiom, which gives `z = RZ(f(x))`. The ends are `z` and its neighbour away from zero (`endsSF(z, bits z)`). If the test fails, the accurate path of `cr` runs truncating instead of rounding (`c64_sinpi_in_accurate`, `c64_cospi_in_accurate`, `c64_tanpi_in_accurate`): `RZ(f(x))` when no binary64 lies within 2<sup>-124</sup>·|f(x)| (`tanpi`: 2<sup>-122</sup>) of `f(x)`.
* Below `2^-60`, `cospi` gives `[1⁻, 1]` (`[1, 1]` at `±0`), and `sinpi` and `tanpi` compute `RZ(πx)` in integers (`c64_pix_in_tiny`, `Mathri/Pi/F64/IN/LinTiny.lean`): the same `2P + 1` as `cr`, shifted without its round bit.

The axioms are `Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd` and `tanpi_in_tmd` (the accurate paths, `|f(x)|/2^124`, tan `/2^122`, off the exact points of each table) and `pix_in_tmd` (`|πx|/2^118` for `0 < x < 2^-60`), in [`Mathri/Pi/F64/IN/TMD.lean`](../Mathri/Pi/F64/IN/TMD.lean), with no exception. `tools/tmd_pi64.c in` re-checks CORE-MATH's lists against them. Without FMA (`…NoFma`), `sinpi_in` and `cospi_in` take the double-double of `cr` without FMA and the kernel of [`mathri_sin_in`](sin.md#without-fma) without FMA (`sin_in_nf_kernel`), whose test needs no axiom either (`Mathri.Pi.inNfFastFn_spec` in [`Mathri/Pi/F64/IN/NoFma.lean`](../Mathri/Pi/F64/IN/NoFma.lean)); `tanpi_in` the kernel of [`mathri_tan_in`](tan.md#without-fma) without FMA (`tan_in_nf_kernel`, `Mathri.Pi.inNfTanFn_spec`). The proofs are `Mathri.Pi.inFn_spec` and `inTanFn_spec` in [`Mathri/Pi/F64/IN/Spec.lean`](../Mathri/Pi/F64/IN/Spec.lean), on the rest of `tanpi_in` for any double-double and kernel (`inTanRestD_ok`). `tests/random_pi64.c` checks them.

## Directed rounding modes

With FMA and `|x| < 2^27`, `sinpi`, `cospi` and `tanpi` run another program in the caller's mode ([`Mathri/Pi/F64/AnyMode/`](../Mathri/Pi/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)). `r = x - k/128` is exact but for a tail, `π·r` is a double-double, and the rows of the table are those of [`sin`](sin.md#directed-rounding-modes) and [`tan`](tan.md#directed-rounding-modes). The `pN` return it faithfully rounded, with their exact values at the zeros and poles; below 2<sup>-60</sup>, `sinpi` and `tanpi` are `RZ(πx)` in integers, proved here without an axiom, from the continued fraction of π (`pix_far`). `cr` returns it if the rounding test decides: about 1% of the inputs (`tanpi` 1.6%) fail, and so does every exact value. Those, and the other `|x|`, take the end of the interval version that the mode selects (`Mathri.Dir64.isRound`), in round-to-nearest. The programs that run only in the SPMD versions of `sinpi` and `cospi` (`p26`, `p3`) still set round-to-nearest.

Without FMA, outside round-to-nearest, they run in the caller's mode on every finite `x`, `|x| ≥ 2^27` reduced exactly mod 2 first ([`Mathri/Pi/F64/AnyMode/NoFma/`](../Mathri/Pi/F64/AnyMode/NoFma/)). The `pN` return the double-double faithfully rounded, `cr` first tries its rounding test (below 2<sup>-60</sup> on `π·x·2^560`), and `_in` takes its ends from it; none of this needs an axiom. On the Apple M4 the x8 versions of the FMA-free `tanpi_p2` and `p19` change the mode instead, so outside round-to-nearest their results may differ in the last place from those of the narrower widths.


## Tests

[`tests/random_pi64.c`](../tests/random_pi64.c) checks random and targeted inputs against MPFR's `sinpi`, `cospi` and `tanpi`. The targeted inputs are near multiples of `1/2^j`, tiny, huge, and exact multiples of 1/128. It checks the zeros and poles against the rules above, computed apart from MPFR. It also runs CORE-MATH's hard-to-round inputs of `sinpi`, `cospi` and `tanpi` (both signs) against MPFR. `tools/check_c64.py` runs both, the latter with `SINPI_WC`, `COSPI_WC` and `TANPI_WC` naming `sinpi.wc`, `cospi.wc` and `tanpi.wc`.
