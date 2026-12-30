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
| `mathri_sinpi_cr` | [-π/2, π/2] | 40.1 / 8.1<br>(46.5 / 13.4) | 70.7 / 17.3<br>(113 / 33.9) | 70.6 / 17.2<br>(113 / 33.8) | 70.8 / 17.4<br>(113 / 34.3) |
| | All (log-uniform) | 37.3 / 24.2<br>(37.2 / 24.7) | 147 / 144<br>(70.0 / 39.6) | 148 / 144<br>(70.1 / 39.6) | 156 / 154<br>(70.2 / 39.8) |
| `mathri_sinpi_cr_x2` | [-π/2, π/2] | 51.5 / 8.6<br>(55.3 / 12.0) | 81.3 / 16.4<br>(110 / 27.1) | 81.3 / 16.3<br>(110 / 27.1) | 81.6 / 16.4<br>(111 / 27.6) |
| | All (log-uniform) | 72.4 / 27.6<br>(71.5 / 27.5) | 246 / 123<br>(114 / 27.9) | 248 / 123<br>(114 / 27.9) | 248 / 123<br>(115 / 28.1) |
| `mathri_sinpi_cr_x4` | [-π/2, π/2] | 80.6 / 8.5<br>(88.7 / 11.8) | 128 / 16.8<br>(165 / 26.8) | 128 / 16.8<br>(165 / 26.8) | 129 / 16.9<br>(165 / 27.2) |
| | All (log-uniform) | 141 / 30.1<br>(138 / 29.7) | 383 / 89.6<br>(157 / 25.2) | 385 / 90.3<br>(157 / 25.1) | 394 / 90.4<br>(157 / 25.4) |
| `mathri_sinpi_cr_x8` | [-π/2, π/2] | 92.7 / 7.9<br>(121 / 11.3) | 165 / 14.8<br>(230 / 23.8) | 165 / 14.8<br>(230 / 23.7) | 166 / 14.9<br>(232 / 24.1) |
| | All (log-uniform) | 264 / 31.0<br>(266 / 31.1) | 556 / 67.6<br>(203 / 21.4) | 558 / 67.5<br>(203 / 21.4) | 565 / 67.2<br>(205 / 21.6) |
| `mathri_sinpi_p0` | [-π/2, π/2] | 38.8 / 6.2<br>(44.3 / 9.4) | 70.6 / 11.0<br>(109 / 24.2) | 70.5 / 11.0<br>(109 / 24.2) | 70.5 / 11.0<br>(109 / 24.2) |
| | All (log-uniform) | 25.6 / 19.0<br>(26.7 / 21.1) | 78.9 / 69.3<br>(62.1 / 42.4) | 79.0 / 69.2<br>(62.1 / 42.5) | 78.9 / 69.2<br>(62.1 / 42.3) |
| `mathri_sinpi_p0_x2` | [-π/2, π/2] | 50.7 / 6.6<br>(50.2 / 8.4) | 74.1 / 10.3<br>(96.8 / 16.5) | 74.1 / 10.3<br>(96.8 / 16.5) | 74.1 / 10.3<br>(96.8 / 16.5) |
| | All (log-uniform) | 56.3 / 22.9<br>(57.4 / 23.9) | 171 / 74.2<br>(130 / 29.3) | 171 / 74.4<br>(130 / 29.3) | 171 / 74.3<br>(130 / 29.4) |
| `mathri_sinpi_p0_x4` | [-π/2, π/2] | 78.7 / 6.7<br>(80.5 / 8.3) | 110 / 11.2<br>(130 / 16.3) | 110 / 11.2<br>(130 / 16.3) | 110 / 11.1<br>(130 / 16.3) |
| | All (log-uniform) | 119 / 25.6<br>(123 / 26.6) | 332 / 76.9<br>(165 / 30.0) | 332 / 77.0<br>(165 / 29.8) | 332 / 76.9<br>(165 / 29.9) |
| `mathri_sinpi_p0_x8` | [-π/2, π/2] | 86.2 / 6.4<br>(101 / 7.8) | 132 / 9.8<br>(166 / 14.4) | 132 / 9.8<br>(166 / 14.3) | 132 / 9.8<br>(166 / 14.3) |
| | All (log-uniform) | 224 / 26.2<br>(233 / 27.4) | 514 / 61.1<br>(292 / 34.3) | 514 / 61.0<br>(293 / 34.2) | 513 / 60.9<br>(293 / 34.3) |
| `mathri_sinpi_p2` | [-π/2, π/2] | 45.5 / 5.5<br>(54.4 / 7.7) | 128 / 129<br>(109 / 24.2) | 128 / 129<br>(109 / 24.2) | 128 / 129<br>(109 / 24.2) |
| | All (log-uniform) | 25.6 / 18.7<br>(26.2 / 18.8) | 110 / 109<br>(62.3 / 42.1) | 110 / 109<br>(62.2 / 42.1) | 110 / 109<br>(62.2 / 42.1) |
| `mathri_sinpi_p2_x2` | [-π/2, π/2] | 37.2 / 3.9<br>(46.5 / 5.0) | 124 / 62.6<br>(94.8 / 16.4) | 124 / 62.6<br>(94.8 / 16.4) | 124 / 62.6<br>(94.9 / 16.4) |
| | All (log-uniform) | 47.6 / 16.4<br>(42.1 / 14.7) | 128 / 64.2<br>(129 / 29.6) | 128 / 64.1<br>(129 / 29.6) | 128 / 64.0<br>(129 / 29.6) |
| `mathri_sinpi_p2_x4` | [-π/2, π/2] | 61.1 / 4.0<br>(71.6 / 5.3) | 152 / 35.1<br>(130 / 16.2) | 152 / 35.1<br>(130 / 16.2) | 152 / 35.0<br>(130 / 16.2) |
| | All (log-uniform) | 68.1 / 8.6<br>(64.9 / 8.4) | 156 / 35.8<br>(165 / 29.6) | 156 / 35.8<br>(165 / 29.6) | 156 / 35.9<br>(165 / 29.6) |
| `mathri_sinpi_p2_x8` | [-π/2, π/2] | 65.2 / 3.7<br>(74.0 / 5.0) | 167 / 19.8<br>(164 / 14.2) | 167 / 19.8<br>(164 / 14.2) | 167 / 19.9<br>(164 / 14.2) |
| | All (log-uniform) | 86.1 / 6.8<br>(87.8 / 7.1) | 184 / 21.5<br>(291 / 33.6) | 184 / 21.5<br>(291 / 33.6) | 184 / 21.5<br>(291 / 33.6) |
| `mathri_sinpi_p2_row` | [-π/2, π/2] | 33.2 / 5.5<br>(—) | 70.5 / 11.0<br>(—) | 70.5 / 11.0<br>(—) | 70.5 / 11.0<br>(—) |
| | All (log-uniform) | 25.2 / 18.8<br>(—) | 78.8 / 69.6<br>(—) | 78.6 / 69.5<br>(—) | 78.5 / 69.5<br>(—) |
| `mathri_sinpi_p3` | [-π/2, π/2] | 42.1 / 5.0<br>(46.9 / 6.6) | 126 / 127<br>(109 / 24.2) | 126 / 125<br>(109 / 24.2) | 126 / 127<br>(109 / 24.2) |
| | All (log-uniform) | 25.3 / 19.0<br>(25.9 / 19.4) | 109 / 108<br>(62.3 / 42.5) | 109 / 108<br>(62.3 / 42.5) | 109 / 108<br>(62.3 / 42.5) |
| `mathri_sinpi_p3_x2` | [-π/2, π/2] | 33.9 / 3.7<br>(39.3 / 4.5) | 119 / 60.1<br>(94.7 / 16.4) | 119 / 60.1<br>(94.7 / 16.4) | 119 / 60.1<br>(94.7 / 16.4) |
| | All (log-uniform) | 46.2 / 16.8<br>(41.0 / 14.6) | 127 / 63.8<br>(129 / 29.4) | 127 / 63.8<br>(129 / 29.4) | 127 / 63.9<br>(129 / 29.4) |
| `mathri_sinpi_p3_x4` | [-π/2, π/2] | 57.0 / 3.7<br>(62.9 / 4.6) | 148 / 33.9<br>(130 / 16.2) | 148 / 33.9<br>(130 / 16.2) | 148 / 33.9<br>(130 / 16.2) |
| | All (log-uniform) | 67.8 / 8.7<br>(63.4 / 8.4) | 156 / 35.7<br>(165 / 29.5) | 156 / 35.7<br>(165 / 29.6) | 156 / 35.6<br>(165 / 29.6) |
| `mathri_sinpi_p3_x8` | [-π/2, π/2] | 60.5 / 3.5<br>(66.0 / 4.4) | 162 / 19.2<br>(164 / 14.2) | 162 / 18.8<br>(164 / 14.2) | 162 / 18.9<br>(164 / 14.2) |
| | All (log-uniform) | 84.9 / 6.9<br>(87.2 / 6.8) | 186 / 21.6<br>(291 / 33.8) | 184 / 21.5<br>(291 / 33.8) | 184 / 21.6<br>(290 / 33.8) |
| `mathri_sinpi_p7_row` | [-π/2, π/2] | 32.3 / 5.0<br>(—) | 70.5 / 11.0<br>(—) | 70.5 / 11.0<br>(—) | 70.5 / 11.0<br>(—) |
| | All (log-uniform) | 24.8 / 19.0<br>(—) | 78.8 / 69.5<br>(—) | 78.6 / 69.5<br>(—) | 78.6 / 69.6<br>(—) |
| `mathri_sinpi_p25_row` | [-π/2, π/2] | 32.1 / 5.0<br>(—) | 70.5 / 11.0<br>(—) | 70.5 / 11.0<br>(—) | 70.5 / 11.0<br>(—) |
| | All (log-uniform) | 24.8 / 19.1<br>(—) | 79.0 / 69.8<br>(—) | 78.9 / 69.8<br>(—) | 78.9 / 69.8<br>(—) |
| `mathri_sinpi_p26` | [-π/2, π/2] | 40.3 / 5.0<br>(44.2 / 5.0) | 125 / 126<br>(109 / 24.2) | 125 / 126<br>(109 / 24.2) | 125 / 126<br>(109 / 24.2) |
| | All (log-uniform) | 25.6 / 19.3<br>(25.7 / 18.8) | 110 / 108<br>(62.2 / 42.5) | 110 / 108<br>(62.2 / 42.6) | 110 / 108<br>(62.2 / 42.6) |
| `mathri_sinpi_p26_x2` | [-π/2, π/2] | 32.4 / 3.1<br>(35.6 / 3.6) | 118 / 58.6<br>(94.8 / 16.3) | 118 / 59.6<br>(94.8 / 16.3) | 118 / 59.6<br>(94.8 / 16.3) |
| | All (log-uniform) | 40.6 / 14.6<br>(40.9 / 14.6) | 123 / 62.0<br>(129 / 29.5) | 123 / 62.0<br>(129 / 29.4) | 123 / 61.9<br>(129 / 29.5) |
| `mathri_sinpi_p26_x4` | [-π/2, π/2] | 55.8 / 3.4<br>(60.0 / 3.7) | 148 / 33.6<br>(130 / 16.2) | 149 / 33.6<br>(130 / 16.2) | 148 / 33.6<br>(130 / 16.2) |
| | All (log-uniform) | 62.0 / 8.0<br>(63.0 / 8.2) | 152 / 34.9<br>(165 / 29.4) | 152 / 34.9<br>(165 / 29.4) | 152 / 34.9<br>(165 / 29.4) |
| `mathri_sinpi_p26_x8` | [-π/2, π/2] | 60.8 / 3.1<br>(65.9 / 3.6) | 159 / 18.5<br>(164 / 14.1) | 159 / 18.5<br>(164 / 14.2) | 159 / 18.8<br>(164 / 14.1) |
| | All (log-uniform) | 82.3 / 6.3<br>(84.4 / 6.7) | 177 / 20.8<br>(291 / 34.0) | 177 / 20.8<br>(291 / 34.0) | 177 / 20.8<br>(291 / 33.9) |
| `mathri_sinpi_in` | [-π/2, π/2] | 47.2 / 13.6<br>(55.1 / 18.7) | 137 / 137<br>(120 / 34.1) | 137 / 137<br>(120 / 34.1) | 137 / 137<br>(120 / 34.1) |
| | All (log-uniform) | 44.8 / 27.4<br>(45.4 / 27.1) | 133 / 132<br>(46.8 / 23.6) | 133 / 132<br>(46.8 / 23.6) | 133 / 132<br>(46.9 / 23.6) |
| `mathri_sinpi_in_x2` | [-π/2, π/2] | 63.4 / 14.3<br>(68.6 / 18.2) | 164 / 83.4<br>(114 / 29.9) | 164 / 83.4<br>(114 / 29.8) | 164 / 83.5<br>(114 / 29.9) |
| | All (log-uniform) | 80.8 / 29.8<br>(80.4 / 29.1) | 168 / 84.8<br>(92.1 / 28.9) | 169 / 85.1<br>(92.2 / 29.0) | 169 / 84.6<br>(92.5 / 28.9) |
| `mathri_sinpi_in_x4` | [-π/2, π/2] | 103 / 14.4<br>(113 / 18.1) | 192 / 48.4<br>(166 / 28.0) | 193 / 48.4<br>(166 / 28.0) | 192 / 48.4<br>(166 / 28.0) |
| | All (log-uniform) | 158 / 32.7<br>(155 / 32.7) | 250 / 62.1<br>(180 / 34.5) | 250 / 62.1<br>(180 / 34.4) | 249 / 62.0<br>(172 / 34.3) |
| `mathri_sinpi_in_x8` | [-π/2, π/2] | 133 / 13.3<br>(168 / 17.9) | 239 / 30.3<br>(245 / 26.4) | 239 / 30.2<br>(245 / 26.5) | 240 / 30.1<br>(245 / 26.5) |
| | All (log-uniform) | 293 / 34.9<br>(295 / 35.4) | 395 / 49.5<br>(287 / 32.7) | 396 / 49.6<br>(287 / 32.8) | 396 / 49.6<br>(287 / 32.8) |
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
| `mathri_cospi_cr` | [-π/2, π/2] | 43.2 / 8.3<br>(49.4 / 13.3) | 70.9 / 17.2<br>(112 / 33.2) | 70.9 / 17.2<br>(112 / 33.2) | 71.0 / 17.3<br>(112 / 33.6) |
| | All (log-uniform) | 26.3 / 21.1<br>(26.9 / 21.4) | 82.4 / 78.6<br>(66.4 / 43.9) | 82.5 / 79.0<br>(66.2 / 43.9) | 81.9 / 79.5<br>(66.4 / 43.9) |
| `mathri_cospi_cr_x2` | [-π/2, π/2] | 54.4 / 8.8<br>(57.4 / 11.8) | 83.1 / 16.9<br>(111 / 25.3) | 83.1 / 16.9<br>(111 / 25.3) | 83.3 / 17.0<br>(112 / 25.7) |
| | All (log-uniform) | 59.5 / 23.2<br>(62.0 / 23.6) | 177 / 88.3<br>(119 / 26.0) | 179 / 88.3<br>(119 / 26.0) | 178 / 88.5<br>(119 / 26.0) |
| `mathri_cospi_cr_x4` | [-π/2, π/2] | 86.5 / 8.7<br>(92.5 / 11.7) | 129 / 17.4<br>(162 / 26.0) | 129 / 17.4<br>(162 / 26.1) | 130 / 17.5<br>(163 / 26.4) |
| | All (log-uniform) | 124 / 26.1<br>(130 / 27.2) | 339 / 79.7<br>(150 / 22.5) | 340 / 80.0<br>(150 / 22.5) | 347 / 80.2<br>(150 / 22.5) |
| `mathri_cospi_cr_x8` | [-π/2, π/2] | 94.9 / 8.2<br>(119 / 11.1) | 166 / 15.1<br>(225 / 23.2) | 166 / 15.1<br>(225 / 23.2) | 167 / 15.1<br>(227 / 23.6) |
| | All (log-uniform) | 235 / 27.7<br>(248 / 29.1) | 580 / 70.2<br>(185 / 18.0) | 580 / 70.2<br>(185 / 18.0) | 588 / 70.6<br>(186 / 18.0) |
| `mathri_cospi_p0` | [-π/2, π/2] | 42.3 / 6.5<br>(47.1 / 9.4) | 71.0 / 11.0<br>(111 / 24.8) | 71.0 / 11.0<br>(111 / 24.8) | 70.9 / 11.0<br>(111 / 24.8) |
| | All (log-uniform) | 26.0 / 19.0<br>(27.6 / 21.2) | 70.0 / 67.8<br>(78.6 / 39.5) | 69.8 / 67.8<br>(78.7 / 39.6) | 69.9 / 67.9<br>(78.6 / 39.6) |
| `mathri_cospi_p0_x2` | [-π/2, π/2] | 52.6 / 6.9<br>(53.0 / 8.6) | 75.3 / 9.9<br>(97.0 / 16.4) | 75.3 / 9.9<br>(97.0 / 16.4) | 75.4 / 9.9<br>(97.0 / 16.4) |
| | All (log-uniform) | 59.5 / 22.1<br>(60.2 / 23.1) | 162 / 72.8<br>(117 / 22.9) | 162 / 72.8<br>(117 / 22.9) | 162 / 72.7<br>(117 / 22.9) |
| `mathri_cospi_p0_x4` | [-π/2, π/2] | 82.6 / 6.8<br>(85.2 / 8.8) | 110 / 10.7<br>(131 / 16.6) | 110 / 10.7<br>(131 / 16.6) | 110 / 10.7<br>(131 / 16.6) |
| | All (log-uniform) | 121 / 25.5<br>(125 / 26.6) | 304 / 69.7<br>(151 / 20.7) | 303 / 69.3<br>(151 / 20.7) | 303 / 69.5<br>(151 / 20.7) |
| `mathri_cospi_p0_x8` | [-π/2, π/2] | 89.0 / 6.7<br>(99.8 / 7.9) | 131 / 9.3<br>(164 / 14.1) | 130 / 9.3<br>(165 / 14.1) | 131 / 9.3<br>(165 / 14.1) |
| | All (log-uniform) | 225 / 26.2<br>(232 / 27.1) | 452 / 53.4<br>(184 / 17.4) | 451 / 53.3<br>(183 / 17.4) | 452 / 53.4<br>(183 / 17.4) |
| `mathri_cospi_p2` | [-π/2, π/2] | 49.1 / 6.1<br>(58.5 / 8.2) | 130 / 130<br>(111 / 24.8) | 130 / 130<br>(111 / 24.8) | 130 / 130<br>(111 / 24.8) |
| | All (log-uniform) | 22.3 / 19.1<br>(22.6 / 18.9) | 108 / 107<br>(78.4 / 39.5) | 108 / 107<br>(78.5 / 39.5) | 108 / 107<br>(78.6 / 39.5) |
| `mathri_cospi_p2_x2` | [-π/2, π/2] | 41.1 / 3.8<br>(50.5 / 5.3) | 123 / 62.6<br>(96.9 / 16.4) | 123 / 62.6<br>(96.9 / 16.4) | 123 / 62.7<br>(96.9 / 16.4) |
| | All (log-uniform) | 47.1 / 16.4<br>(41.3 / 14.8) | 129 / 64.4<br>(118 / 22.9) | 129 / 64.5<br>(118 / 22.9) | 127 / 63.7<br>(118 / 22.9) |
| `mathri_cospi_p2_x4` | [-π/2, π/2] | 62.8 / 4.0<br>(74.3 / 5.4) | 154 / 35.6<br>(130 / 16.1) | 154 / 35.6<br>(130 / 16.1) | 154 / 35.5<br>(130 / 16.1) |
| | All (log-uniform) | 68.3 / 8.3<br>(64.5 / 8.2) | 156 / 35.9<br>(150 / 20.0) | 156 / 35.9<br>(150 / 20.0) | 156 / 35.9<br>(150 / 20.0) |
| `mathri_cospi_p2_x8` | [-π/2, π/2] | 65.5 / 3.8<br>(82.2 / 4.9) | 163 / 19.1<br>(164 / 14.1) | 163 / 19.0<br>(164 / 14.1) | 162 / 19.0<br>(164 / 14.1) |
| | All (log-uniform) | 87.9 / 6.9<br>(88.9 / 7.0) | 184 / 21.6<br>(182 / 16.7) | 185 / 21.7<br>(182 / 16.7) | 185 / 21.7<br>(182 / 16.7) |
| `mathri_cospi_p2_row` | [-π/2, π/2] | 35.5 / 6.0<br>(—) | 71.0 / 11.0<br>(—) | 71.0 / 11.0<br>(—) | 70.9 / 11.0<br>(—) |
| | All (log-uniform) | 22.0 / 19.1<br>(—) | 64.8 / 64.7<br>(—) | 64.8 / 64.6<br>(—) | 64.8 / 64.7<br>(—) |
| `mathri_cospi_p3` | [-π/2, π/2] | 46.2 / 5.3<br>(53.4 / 7.1) | 127 / 128<br>(111 / 24.8) | 127 / 128<br>(111 / 24.8) | 127 / 128<br>(111 / 24.8) |
| | All (log-uniform) | 22.2 / 18.9<br>(22.5 / 19.0) | 108 / 107<br>(78.6 / 39.5) | 108 / 107<br>(78.6 / 39.5) | 108 / 107<br>(78.6 / 39.5) |
| `mathri_cospi_p3_x2` | [-π/2, π/2] | 38.2 / 3.5<br>(44.8 / 4.6) | 121 / 61.5<br>(96.9 / 16.4) | 121 / 61.3<br>(96.9 / 16.4) | 121 / 61.5<br>(96.9 / 16.4) |
| | All (log-uniform) | 46.4 / 16.4<br>(40.7 / 14.7) | 129 / 64.9<br>(118 / 22.9) | 129 / 64.9<br>(118 / 22.9) | 128 / 64.0<br>(118 / 22.9) |
| `mathri_cospi_p3_x4` | [-π/2, π/2] | 57.9 / 3.5<br>(68.2 / 4.7) | 149 / 34.1<br>(130 / 16.2) | 149 / 34.0<br>(130 / 16.1) | 149 / 34.1<br>(130 / 16.1) |
| | All (log-uniform) | 67.8 / 8.2<br>(63.5 / 8.3) | 156 / 35.9<br>(150 / 20.1) | 156 / 35.9<br>(150 / 20.1) | 156 / 35.9<br>(150 / 20.0) |
| `mathri_cospi_p3_x8` | [-π/2, π/2] | 60.8 / 3.4<br>(77.1 / 4.3) | 160 / 18.7<br>(164 / 14.1) | 160 / 18.9<br>(164 / 14.1) | 160 / 18.9<br>(164 / 14.1) |
| | All (log-uniform) | 87.0 / 6.8<br>(85.0 / 6.8) | 185 / 21.5<br>(182 / 16.7) | 186 / 21.7<br>(182 / 16.7) | 185 / 21.6<br>(182 / 16.7) |
| `mathri_cospi_p7_row` | [-π/2, π/2] | 35.0 / 5.0<br>(—) | 70.9 / 11.0<br>(—) | 70.9 / 10.9<br>(—) | 71.0 / 11.0<br>(—) |
| | All (log-uniform) | 22.0 / 19.0<br>(—) | 64.7 / 64.7<br>(—) | 64.8 / 64.7<br>(—) | 64.8 / 64.8<br>(—) |
| `mathri_cospi_p9` | [-π/2, π/2] | —<br>(38.8 / 6.0) | —<br>(111 / 24.8) | —<br>(111 / 24.8) | —<br>(111 / 24.8) |
| | All (log-uniform) | —<br>(26.0 / 18.9) | —<br>(78.7 / 39.6) | —<br>(78.7 / 39.6) | —<br>(78.7 / 39.6) |
| `mathri_cospi_p9_x2` | [-π/2, π/2] | —<br>(42.9 / 6.1) | —<br>(96.9 / 16.4) | —<br>(96.9 / 16.4) | —<br>(96.9 / 16.4) |
| | All (log-uniform) | —<br>(58.3 / 22.0) | —<br>(117 / 23.2) | —<br>(117 / 23.1) | —<br>(117 / 23.1) |
| `mathri_cospi_p9_x4` | [-π/2, π/2] | —<br>(71.4 / 6.0) | —<br>(130 / 16.1) | —<br>(130 / 16.1) | —<br>(130 / 16.1) |
| | All (log-uniform) | —<br>(120 / 23.9) | —<br>(150 / 20.0) | —<br>(150 / 20.0) | —<br>(150 / 20.0) |
| `mathri_cospi_p9_x8` | [-π/2, π/2] | —<br>(82.7 / 5.7) | —<br>(164 / 14.0) | —<br>(164 / 14.1) | —<br>(164 / 14.1) |
| | All (log-uniform) | —<br>(222 / 25.8) | —<br>(183 / 16.7) | —<br>(182 / 16.7) | —<br>(183 / 16.8) |
| `mathri_cospi_p25_row` | [-π/2, π/2] | 36.0 / 5.0<br>(—) | 70.9 / 11.0<br>(—) | 70.9 / 11.0<br>(—) | 70.9 / 11.0<br>(—) |
| | All (log-uniform) | 22.4 / 19.9<br>(—) | 64.7 / 64.7<br>(—) | 64.8 / 64.7<br>(—) | 64.8 / 64.6<br>(—) |
| `mathri_cospi_p26` | [-π/2, π/2] | 44.6 / 5.0<br>(34.4 / 6.0) | 126 / 127<br>(111 / 24.8) | 126 / 127<br>(111 / 24.8) | 126 / 127<br>(111 / 24.8) |
| | All (log-uniform) | 22.4 / 19.4<br>(25.7 / 19.0) | 108 / 107<br>(78.8 / 39.8) | 108 / 107<br>(78.8 / 39.8) | 108 / 106<br>(78.7 / 39.8) |
| `mathri_cospi_p26_x2` | [-π/2, π/2] | 36.2 / 2.9<br>(38.2 / 5.4) | 120 / 61.1<br>(96.9 / 16.4) | 120 / 61.0<br>(96.9 / 16.4) | 120 / 61.3<br>(96.9 / 16.4) |
| | All (log-uniform) | 39.9 / 14.4<br>(57.7 / 21.8) | 123 / 61.6<br>(117 / 22.9) | 123 / 61.5<br>(117 / 22.9) | 123 / 61.5<br>(117 / 22.9) |
| `mathri_cospi_p26_x4` | [-π/2, π/2] | 57.1 / 3.1<br>(69.0 / 5.3) | 149 / 34.6<br>(130 / 16.1) | 149 / 34.3<br>(130 / 16.1) | 149 / 34.6<br>(130 / 16.1) |
| | All (log-uniform) | 61.5 / 7.7<br>(120 / 24.1) | 151 / 34.5<br>(150 / 20.0) | 151 / 34.6<br>(150 / 20.0) | 151 / 34.6<br>(150 / 20.0) |
| `mathri_cospi_p26_x8` | [-π/2, π/2] | 61.2 / 3.1<br>(78.5 / 5.1) | 156 / 18.5<br>(168 / 14.4) | 156 / 18.5<br>(167 / 14.4) | 156 / 18.4<br>(169 / 14.4) |
| | All (log-uniform) | 78.1 / 5.9<br>(222 / 26.0) | 171 / 20.1<br>(187 / 17.1) | 171 / 20.0<br>(187 / 17.1) | 170 / 20.0<br>(187 / 17.1) |
| `mathri_cospi_p26_poly` | [-π/2, π/2] | —<br>(51.4 / 5.4) | —<br>(111 / 24.7) | —<br>(111 / 24.7) | —<br>(111 / 24.7) |
| | All (log-uniform) | —<br>(22.4 / 19.0) | —<br>(78.4 / 39.5) | —<br>(78.5 / 39.6) | —<br>(78.5 / 39.5) |
| `mathri_cospi_p26_poly_x2` | [-π/2, π/2] | —<br>(42.1 / 3.6) | —<br>(96.9 / 16.4) | —<br>(96.9 / 16.4) | —<br>(96.9 / 16.4) |
| | All (log-uniform) | —<br>(40.4 / 14.6) | —<br>(117 / 22.9) | —<br>(117 / 22.8) | —<br>(117 / 22.8) |
| `mathri_cospi_p26_poly_x4` | [-π/2, π/2] | —<br>(65.0 / 3.6) | —<br>(130 / 16.1) | —<br>(130 / 16.1) | —<br>(130 / 16.1) |
| | All (log-uniform) | —<br>(61.8 / 7.7) | —<br>(150 / 20.0) | —<br>(150 / 20.0) | —<br>(150 / 20.0) |
| `mathri_cospi_p26_poly_x8` | [-π/2, π/2] | —<br>(71.1 / 3.6) | —<br>(164 / 14.1) | —<br>(164 / 14.1) | —<br>(164 / 14.1) |
| | All (log-uniform) | —<br>(82.3 / 6.3) | —<br>(182 / 16.7) | —<br>(182 / 16.7) | —<br>(182 / 16.7) |
| `mathri_cospi_in` | [-π/2, π/2] | 50.1 / 13.2<br>(58.2 / 18.4) | 140 / 140<br>(119 / 33.5) | 140 / 140<br>(119 / 33.5) | 140 / 140<br>(119 / 33.5) |
| | All (log-uniform) | 45.5 / 35.5<br>(47.2 / 37.5) | 133 / 134<br>(44.0 / 31.3) | 133 / 134<br>(44.0 / 31.4) | 134 / 134<br>(44.0 / 31.3) |
| `mathri_cospi_in_x2` | [-π/2, π/2] | 64.9 / 14.1<br>(70.8 / 18.2) | 164 / 82.5<br>(114 / 30.0) | 164 / 82.6<br>(114 / 30.0) | 164 / 82.5<br>(114 / 30.1) |
| | All (log-uniform) | 90.0 / 38.6<br>(93.5 / 40.7) | 176 / 89.8<br>(89.0 / 33.7) | 176 / 89.7<br>(89.0 / 33.7) | 177 / 89.7<br>(89.1 / 33.8) |
| `mathri_cospi_in_x4` | [-π/2, π/2] | 103 / 14.1<br>(113 / 17.9) | 197 / 49.0<br>(168 / 28.6) | 201 / 51.2<br>(168 / 28.6) | 197 / 49.1<br>(169 / 28.7) |
| | All (log-uniform) | 191 / 42.0<br>(196 / 44.1) | 272 / 67.6<br>(148 / 27.5) | 275 / 69.2<br>(148 / 27.6) | 272 / 67.3<br>(148 / 27.5) |
| `mathri_cospi_in_x8` | [-π/2, π/2] | 131 / 13.1<br>(164 / 17.6) | 235 / 29.7<br>(245 / 26.4) | 235 / 29.7<br>(246 / 26.4) | 234 / 29.9<br>(246 / 26.5) |
| | All (log-uniform) | 366 / 44.7<br>(386 / 47.4) | 465 / 58.4<br>(259 / 28.5) | 466 / 58.6<br>(259 / 28.4) | 466 / 58.5<br>(260 / 28.5) |
| Apple `__tanpi` | [-π/2, π/2] | 55.3 / 19.4 | 55.3 / 19.4 | 55.3 / 19.4 | 55.3 / 19.3 |
| | All (log-uniform) | 48.0 / 17.7 | 48.0 / 17.8 | 48.0 / 17.8 | 48.0 / 17.9 |
| CORE-MATH `tanpi` | [-π/2, π/2] | 87.4 / 17.7 | 87.4 / 17.9 | 87.4 / 17.9 | 87.4 / 17.8 |
| | All (log-uniform) | 33.2 / 21.1 | 33.2 / 21.1 | 33.2 / 21.2 | 33.2 / 21.3 |
| Metallic `tanpi` | [-π/2, π/2] | 86.0 / 18.6 | 85.9 / 18.6 | 85.9 / 18.6 | 86.9 / 18.7 |
| | All (log-uniform) | 32.0 / 19.6 | 32.1 / 19.4 | 32.1 / 19.3 | 32.1 / 19.6 |
| pxfm `f_tanpi` | [-π/2, π/2] | 68.9 / 13.2 | 69.3 / 13.1 | 69.2 / 13.1 | 69.3 / 13.1 |
| | All (log-uniform) | 37.0 / 18.2 | 37.2 / 18.4 | 37.2 / 18.3 | 37.2 / 18.4 |
| `mathri_tanpi_cr` | [-π/2, π/2] | 50.7 / 14.6<br>(110 / 38.0) | 104 / 30.9<br>(176 / 65.7) | 105 / 30.8<br>(176 / 65.8) | 105 / 31.1<br>(176 / 66.5) |
| | All (log-uniform) | 39.2 / 24.4<br>(42.0 / 25.9) | 148 / 146<br>(79.4 / 48.7) | 148 / 147<br>(79.6 / 48.7) | 157 / 156<br>(79.6 / 49.0) |
| `mathri_tanpi_cr_x2` | [-π/2, π/2] | 60.3 / 12.1<br>(121 / 31.5) | 120 / 28.4<br>(180 / 51.2) | 120 / 28.4<br>(180 / 51.3) | 120 / 28.6<br>(180 / 52.0) |
| | All (log-uniform) | 72.5 / 27.2<br>(77.9 / 29.1) | 273 / 135<br>(153 / 41.1) | 274 / 135<br>(153 / 41.1) | 278 / 136<br>(153 / 41.4) |
| `mathri_tanpi_cr_x4` | [-π/2, π/2] | 91.3 / 11.8<br>(186 / 31.0) | 186 / 29.4<br>(266 / 51.0) | 185 / 29.4<br>(266 / 51.0) | 187 / 29.6<br>(267 / 51.7) |
| | All (log-uniform) | 142 / 30.4<br>(150 / 32.2) | 419 / 97.3<br>(218 / 39.1) | 420 / 97.6<br>(218 / 39.1) | 423 / 98.1<br>(218 / 39.5) |
| `mathri_tanpi_cr_x8` | [-π/2, π/2] | 119 / 11.1<br>(267 / 29.1) | 247 / 25.4<br>(394 / 43.5) | 248 / 25.5<br>(395 / 43.5) | 249 / 25.7<br>(398 / 44.2) |
| | All (log-uniform) | 265 / 31.2<br>(293 / 34.5) | 587 / 71.3<br>(300 / 33.6) | 589 / 71.7<br>(300 / 33.6) | 599 / 71.7<br>(302 / 33.9) |
| `mathri_tanpi_p0` | [-π/2, π/2] | 49.2 / 12.1<br>(99.7 / 25.2) | 99.0 / 18.9<br>(163 / 44.4) | 98.9 / 18.8<br>(163 / 44.4) | 99.0 / 18.9<br>(163 / 44.4) |
| | All (log-uniform) | 27.6 / 19.1<br>(30.5 / 19.5) | 82.6 / 71.8<br>(75.8 / 57.6) | 82.7 / 71.8<br>(75.7 / 57.6) | 82.6 / 71.8<br>(75.6 / 57.6) |
| `mathri_tanpi_p0_x2` | [-π/2, π/2] | 58.3 / 10.0<br>(81.4 / 17.3) | 104 / 16.8<br>(143 / 28.8) | 104 / 16.7<br>(143 / 28.8) | 104 / 16.8<br>(143 / 28.8) |
| | All (log-uniform) | 58.3 / 23.1<br>(61.4 / 23.5) | 191 / 82.7<br>(178 / 42.5) | 191 / 82.6<br>(177 / 42.6) | 191 / 82.5<br>(178 / 42.4) |
| `mathri_tanpi_p0_x4` | [-π/2, π/2] | 94.6 / 9.8<br>(127 / 16.7) | 152 / 17.5<br>(189 / 28.0) | 152 / 17.5<br>(189 / 28.0) | 152 / 17.5<br>(189 / 27.9) |
| | All (log-uniform) | 124 / 26.4<br>(127 / 26.9) | 377 / 85.2<br>(227 / 45.1) | 376 / 85.4<br>(227 / 45.1) | 376 / 85.6<br>(227 / 45.1) |
| `mathri_tanpi_p0_x8` | [-π/2, π/2] | 114 / 9.1<br>(170 / 16.4) | 182 / 15.3<br>(237 / 23.1) | 182 / 15.2<br>(238 / 23.1) | 182 / 15.3<br>(236 / 22.9) |
| | All (log-uniform) | 230 / 27.0<br>(253 / 29.6) | 569 / 67.9<br>(374 / 43.9) | 569 / 68.0<br>(375 / 44.0) | 569 / 68.1<br>(374 / 44.0) |
| `mathri_tanpi_p2` | [-π/2, π/2] | 38.9 / 5.8<br>(45.7 / 7.5) | 98.9 / 19.0<br>(162 / 44.4) | 99.0 / 19.0<br>(163 / 44.4) | 99.0 / 19.0<br>(163 / 44.4) |
| | All (log-uniform) | 25.4 / 18.8<br>(25.8 / 18.8) | 79.6 / 70.4<br>(75.8 / 57.6) | 79.6 / 70.4<br>(75.7 / 57.6) | 79.7 / 70.5<br>(75.8 / 57.5) |
| `mathri_tanpi_p2_x2` | [-π/2, π/2] | 38.6 / 4.2<br>(44.8 / 5.1) | 101 / 16.6<br>(141 / 28.6) | 101 / 16.6<br>(141 / 28.6) | 101 / 16.6<br>(141 / 28.6) |
| | All (log-uniform) | 42.4 / 14.6<br>(42.6 / 14.4) | 180 / 79.3<br>(178 / 42.5) | 180 / 79.3<br>(178 / 42.6) | 180 / 79.2<br>(177 / 42.5) |
| `mathri_tanpi_p2_x4` | [-π/2, π/2] | 59.9 / 4.4<br>(66.8 / 5.3) | 149 / 17.3<br>(191 / 28.9) | 149 / 17.3<br>(191 / 29.1) | 149 / 17.4<br>(191 / 29.0) |
| | All (log-uniform) | 63.7 / 8.5<br>(65.1 / 8.7) | 355 / 80.7<br>(229 / 45.6) | 355 / 80.9<br>(229 / 45.7) | 355 / 80.7<br>(229 / 45.6) |
| `mathri_tanpi_p2_x8` | [-π/2, π/2] | 67.2 / 4.0<br>(77.8 / 4.9) | 182 / 15.3<br>(175 / 20.6) | 181 / 15.2<br>(174 / 20.7) | 181 / 15.2<br>(174 / 20.7) |
| | All (log-uniform) | 89.4 / 7.0<br>(94.1 / 7.5) | 510 / 61.0<br>(188 / 22.2) | 510 / 61.0<br>(189 / 22.2) | 510 / 61.0<br>(188 / 22.1) |
| `mathri_tanpi_p19` | [-π/2, π/2] | 36.3 / 5.1<br>(41.0 / 5.5) | 98.9 / 19.0<br>(163 / 44.4) | 98.9 / 19.0<br>(163 / 44.4) | 99.0 / 19.0<br>(163 / 44.4) |
| | All (log-uniform) | 25.3 / 18.8<br>(25.5 / 19.0) | 79.6 / 70.4<br>(76.0 / 57.5) | 79.7 / 70.4<br>(75.9 / 57.6) | 79.6 / 70.4<br>(75.9 / 57.6) |
| `mathri_tanpi_p19_x2` | [-π/2, π/2] | 36.6 / 3.7<br>(40.7 / 4.3) | 101 / 16.6<br>(141 / 28.6) | 101 / 16.6<br>(141 / 28.6) | 101 / 16.6<br>(141 / 28.6) |
| | All (log-uniform) | 42.0 / 14.4<br>(41.3 / 14.8) | 181 / 78.2<br>(178 / 42.5) | 180 / 78.4<br>(178 / 42.5) | 180 / 78.5<br>(178 / 42.6) |
| `mathri_tanpi_p19_x4` | [-π/2, π/2] | 56.8 / 4.0<br>(61.5 / 4.4) | 149 / 17.4<br>(189 / 27.9) | 149 / 17.4<br>(190 / 27.6) | 149 / 17.4<br>(189 / 27.9) |
| | All (log-uniform) | 63.2 / 8.3<br>(63.8 / 8.4) | 355 / 80.7<br>(227 / 45.1) | 354 / 80.7<br>(227 / 45.1) | 354 / 80.6<br>(227 / 45.2) |
| `mathri_tanpi_p19_x8` | [-π/2, π/2] | 61.9 / 3.6<br>(68.8 / 4.1) | 181 / 16.1<br>(163 / 19.1) | 181 / 16.0<br>(163 / 19.1) | 181 / 16.1<br>(164 / 19.2) |
| | All (log-uniform) | 86.7 / 7.0<br>(88.0 / 7.1) | 510 / 61.1<br>(179 / 21.3) | 510 / 61.0<br>(179 / 21.3) | 510 / 61.0<br>(179 / 21.2) |
| `mathri_tanpi_in` | [-π/2, π/2] | 63.6 / 20.9<br>(115 / 39.2) | 152 / 153<br>(179 / 63.8) | 152 / 153<br>(179 / 63.9) | 152 / 153<br>(179 / 63.9) |
| | All (log-uniform) | 47.9 / 24.4<br>(50.8 / 25.5) | 133 / 134<br>(51.5 / 24.2) | 133 / 134<br>(51.5 / 24.2) | 134 / 134<br>(51.5 / 24.2) |
| `mathri_tanpi_in_x2` | [-π/2, π/2] | 77.5 / 19.5<br>(126 / 35.3) | 176 / 89.4<br>(176 / 53.0) | 176 / 89.6<br>(176 / 53.1) | 176 / 90.0<br>(176 / 53.0) |
| | All (log-uniform) | 81.2 / 26.9<br>(86.2 / 28.5) | 166 / 83.8<br>(100 / 31.0) | 166 / 83.9<br>(100 / 31.1) | 166 / 84.0<br>(100 / 31.0) |
| `mathri_tanpi_in_x4` | [-π/2, π/2] | 121 / 19.6<br>(193 / 34.0) | 214 / 53.2<br>(263 / 51.1) | 214 / 53.2<br>(263 / 51.1) | 214 / 53.1<br>(263 / 51.1) |
| | All (log-uniform) | 152 / 31.0<br>(160 / 32.4) | 240 / 59.1<br>(191 / 36.4) | 240 / 59.1<br>(191 / 36.4) | 240 / 58.9<br>(192 / 36.4) |
| `mathri_tanpi_in_x8` | [-π/2, π/2] | 176 / 18.7<br>(284 / 31.8) | 287 / 35.9<br>(403 / 45.9) | 287 / 35.9<br>(404 / 45.8) | 287 / 35.7<br>(404 / 45.8) |
| | All (log-uniform) | 287 / 34.2<br>(307 / 36.7) | 390 / 48.9<br>(324 / 37.1) | 390 / 49.0<br>(325 / 37.2) | 390 / 49.0<br>(325 / 37.2) |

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
