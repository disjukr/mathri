# `mathri_asinpi_*`: binary64 `asinpi`

`asinpi(x) = arcsin(x)/π` (C23 7.12.4.9, F.10.1.9): odd on `[-1, 1]`, `±0` give `±0`, `±1` give `±1/2`, every other input (and NaN) gives NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), see [Directed rounding modes](#directed-rounding-modes).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| LLVM-libc `asinpi` | [-1, 1] | 85.6 / 27.1 | 85.5 / 27.4 | 85.4 / 27.4 | 85.5 / 27.4 |
| | All (log-uniform) | 338 / 293 | 329 / 285 | 336 / 293 | 333 / 288 |
| CORE-MATH `asinpi` | [-1, 1] | 92.4 / 35.7 | 91.0 / 34.1 | 91.4 / 34.5 | 91.3 / 34.3 |
| | All (log-uniform) | 27.8 / 12.3 | 27.8 / 12.4 | 27.8 / 12.3 | 27.8 / 12.4 |
| Metallic `asinpi` | [-1, 1] | 81.5 / 28.9 | 85.0 / 31.8 | 85.6 / 32.1 | 85.1 / 31.8 |
| | All (log-uniform) | 34.3 / 13.4 | 34.3 / 13.4 | 38.8 / 17.8 | 34.4 / 13.3 |
| pxfm `f_asinpi` | [-1, 1] | 64.8 / 15.6 | 64.8 / 15.6 | 64.8 / 15.7 | 64.8 / 15.6 |
| | All (log-uniform) | 41.0 / 7.8 | 41.0 / 7.8 | 41.0 / 7.8 | 41.0 / 7.8 |
| `mathri_asinpi_cr` | [-1, 1] | 57.6 / 20.7<br>(128 / 64.4) | 127 / 32.9<br>(165 / 62.8) | 127 / 32.9<br>(165 / 62.8) | 127 / 33.0<br>(165 / 63.0) |
| | All (log-uniform) | 53.5 / 18.2<br>(63.5 / 18.4) | 49.5 / 24.4<br>(49.7 / 14.1) | 49.6 / 24.8<br>(49.7 / 14.0) | 49.6 / 24.7<br>(49.8 / 14.1) |
| `mathri_asinpi_cr_x2` | [-1, 1] | 76.4 / 16.7<br>(123 / 36.9) | 130 / 26.7<br>(161 / 43.7) | 130 / 26.7<br>(161 / 43.6) | 130 / 26.7<br>(161 / 43.8) |
| | All (log-uniform) | 64.2 / 18.8<br>(68.2 / 19.2) | 97.0 / 25.0<br>(78.4 / 17.6) | 97.0 / 25.0<br>(78.4 / 17.9) | 97.1 / 25.1<br>(78.6 / 17.9) |
| `mathri_asinpi_cr_x4` | [-1, 1] | 120 / 17.2<br>(194 / 38.2) | 175 / 26.2<br>(222 / 39.9) | 175 / 26.2<br>(222 / 40.0) | 175 / 26.2<br>(222 / 40.1) |
| | All (log-uniform) | 119 / 19.3<br>(125 / 20.5) | 147 / 23.3<br>(142 / 21.0) | 147 / 23.4<br>(142 / 21.0) | 147 / 23.4<br>(143 / 21.2) |
| `mathri_asinpi_cr_x8` | [-1, 1] | 165 / 17.4<br>(312 / 34.7) | 234 / 23.5<br>(305 / 33.4) | 234 / 23.5<br>(305 / 33.4) | 235 / 23.5<br>(307 / 33.5) |
| | All (log-uniform) | 191 / 21.1<br>(214 / 22.9) | 208 / 22.2<br>(210 / 22.4) | 208 / 22.2<br>(211 / 22.3) | 209 / 22.3<br>(212 / 22.6) |
| `mathri_asinpi_p0` | [-1, 1] | 64.1 / 13.8<br>(84.7 / 20.7) | 127 / 27.0<br>(68.9 / 13.8) | 127 / 27.0<br>(68.8 / 13.8) | 127 / 27.0<br>(68.9 / 13.8) |
| | All (log-uniform) | 16.9 / 4.8<br>(17.5 / 5.0) | 50.5 / 21.4<br>(41.6 / 11.3) | 50.5 / 21.4<br>(41.6 / 11.2) | 50.4 / 21.3<br>(41.6 / 11.3) |
| `mathri_asinpi_p0_x2` | [-1, 1] | 58.5 / 7.8<br>(71.4 / 10.9) | 120 / 19.1<br>(88.3 / 13.8) | 120 / 19.1<br>(88.3 / 13.8) | 121 / 19.1<br>(88.3 / 13.8) |
| | All (log-uniform) | 21.3 / 3.6<br>(22.0 / 3.7) | 91.9 / 22.0<br>(63.8 / 14.2) | 91.9 / 22.0<br>(63.8 / 14.2) | 91.8 / 22.0<br>(63.9 / 14.3) |
| `mathri_asinpi_p0_x4` | [-1, 1] | 83.3 / 7.8<br>(95.3 / 10.4) | 155 / 19.4<br>(137 / 14.8) | 155 / 19.4<br>(137 / 14.8) | 155 / 19.4<br>(137 / 14.9) |
| | All (log-uniform) | 50.9 / 5.2<br>(51.4 / 5.4) | 139 / 20.0<br>(126 / 17.8) | 139 / 20.0<br>(126 / 17.7) | 139 / 20.0<br>(126 / 17.8) |
| `mathri_asinpi_p0_x8` | [-1, 1] | 99.9 / 7.1<br>(119 / 10.1) | 198 / 17.7<br>(166 / 13.9) | 199 / 17.7<br>(166 / 13.9) | 199 / 17.7<br>(166 / 13.9) |
| | All (log-uniform) | 64.0 / 5.0<br>(73.8 / 5.6) | 196 / 19.4<br>(185 / 18.3) | 196 / 19.4<br>(185 / 18.2) | 196 / 19.4<br>(185 / 18.3) |
| `mathri_asinpi_p2` | [-1, 1] | 51.3 / 10.0<br>(—) | 127 / 27.0<br>(—) | 127 / 27.0<br>(—) | 127 / 27.0<br>(—) |
| | All (log-uniform) | 16.6 / 4.8<br>(—) | 50.4 / 21.5<br>(—) | 50.4 / 21.5<br>(—) | 50.4 / 21.4<br>(—) |
| `mathri_asinpi_p2_x2` | [-1, 1] | 45.2 / 5.7<br>(—) | 120 / 19.1<br>(—) | 120 / 19.1<br>(—) | 121 / 19.1<br>(—) |
| | All (log-uniform) | 20.6 / 3.6<br>(—) | 92.0 / 21.9<br>(—) | 92.0 / 21.9<br>(—) | 92.0 / 21.9<br>(—) |
| `mathri_asinpi_p2_x4` | [-1, 1] | 68.8 / 5.8<br>(—) | 155 / 19.5<br>(—) | 156 / 19.4<br>(—) | 155 / 19.5<br>(—) |
| | All (log-uniform) | 48.4 / 4.6<br>(—) | 139 / 20.0<br>(—) | 139 / 20.0<br>(—) | 139 / 20.0<br>(—) |
| `mathri_asinpi_p2_x8` | [-1, 1] | 81.5 / 5.5<br>(—) | 198 / 17.6<br>(—) | 198 / 17.6<br>(—) | 198 / 17.6<br>(—) |
| | All (log-uniform) | 59.3 / 4.5<br>(—) | 195 / 19.3<br>(—) | 195 / 19.3<br>(—) | 195 / 19.3<br>(—) |
| `mathri_asinpi_p3` | [-1, 1] | 52.0 / 10.7<br>(52.4 / 14.0) | 127 / 27.0<br>(68.8 / 14.0) | 127 / 27.0<br>(68.9 / 14.0) | 127 / 27.0<br>(68.8 / 14.0) |
| | All (log-uniform) | 16.7 / 4.3<br>(16.7 / 4.3) | 50.3 / 21.9<br>(41.2 / 11.9) | 50.4 / 22.2<br>(41.2 / 11.9) | 50.3 / 22.2<br>(41.2 / 11.9) |
| `mathri_asinpi_p3_x2` | [-1, 1] | 54.0 / 6.9<br>(55.0 / 8.6) | 121 / 19.1<br>(88.8 / 13.9) | 120 / 19.1<br>(88.7 / 13.9) | 120 / 19.1<br>(88.8 / 13.9) |
| | All (log-uniform) | 19.2 / 4.0<br>(19.1 / 4.0) | 92.1 / 21.9<br>(64.1 / 14.3) | 92.1 / 21.9<br>(64.1 / 14.3) | 92.1 / 21.9<br>(64.0 / 14.3) |
| `mathri_asinpi_p3_x4` | [-1, 1] | 76.9 / 6.7<br>(81.3 / 8.4) | 155 / 19.4<br>(137 / 14.8) | 155 / 19.4<br>(138 / 14.8) | 155 / 19.4<br>(137 / 14.8) |
| | All (log-uniform) | 46.2 / 4.7<br>(46.0 / 4.8) | 139 / 20.0<br>(126 / 18.1) | 139 / 20.0<br>(127 / 18.1) | 139 / 20.0<br>(125 / 18.1) |
| `mathri_asinpi_p3_x8` | [-1, 1] | 96.2 / 6.6<br>(105 / 8.2) | 199 / 17.6<br>(177 / 14.2) | 199 / 17.6<br>(177 / 14.2) | 198 / 17.6<br>(177 / 14.2) |
| | All (log-uniform) | 59.9 / 4.2<br>(73.5 / 5.2) | 195 / 19.2<br>(194 / 18.7) | 195 / 19.2<br>(194 / 18.8) | 195 / 19.2<br>(193 / 18.8) |
| `mathri_asinpi_p26` | [-1, 1] | 47.4 / 7.3<br>(—) | 127 / 27.0<br>(—) | 127 / 27.0<br>(—) | 127 / 27.0<br>(—) |
| | All (log-uniform) | 16.4 / 4.8<br>(—) | 50.5 / 21.6<br>(—) | 50.5 / 21.5<br>(—) | 50.5 / 21.6<br>(—) |
| `mathri_asinpi_p26_x2` | [-1, 1] | 41.3 / 4.1<br>(—) | 120 / 19.1<br>(—) | 121 / 19.1<br>(—) | 120 / 19.1<br>(—) |
| | All (log-uniform) | 20.4 / 3.5<br>(—) | 92.1 / 21.9<br>(—) | 92.1 / 21.9<br>(—) | 92.1 / 21.9<br>(—) |
| `mathri_asinpi_p26_x4` | [-1, 1] | 63.4 / 4.3<br>(—) | 157 / 19.4<br>(—) | 157 / 19.4<br>(—) | 157 / 19.4<br>(—) |
| | All (log-uniform) | 45.7 / 3.4<br>(—) | 144 / 20.5<br>(—) | 144 / 20.6<br>(—) | 144 / 20.6<br>(—) |
| `mathri_asinpi_p26_x8` | [-1, 1] | 69.2 / 4.1<br>(—) | 200 / 17.6<br>(—) | 200 / 17.7<br>(—) | 200 / 17.6<br>(—) |
| | All (log-uniform) | 56.5 / 4.1<br>(—) | 195 / 19.2<br>(—) | 195 / 19.2<br>(—) | 195 / 19.1<br>(—) |
| `mathri_asinpi_p27` | [-1, 1] | 51.9 / 8.2<br>(51.0 / 10.0) | 127 / 27.0<br>(45.3 / 7.2) | 127 / 27.0<br>(45.4 / 7.2) | 127 / 27.0<br>(45.4 / 7.2) |
| | All (log-uniform) | 16.8 / 4.3<br>(16.8 / 4.2) | 50.4 / 22.0<br>(16.9 / 11.0) | 50.3 / 21.9<br>(16.9 / 11.0) | 50.4 / 22.1<br>(16.9 / 11.0) |
| `mathri_asinpi_p27_x2` | [-1, 1] | 54.0 / 5.9<br>(53.7 / 6.4) | 121 / 19.1<br>(61.5 / 7.6) | 121 / 19.1<br>(61.6 / 7.7) | 121 / 19.1<br>(61.5 / 7.6) |
| | All (log-uniform) | 19.3 / 4.0<br>(19.1 / 4.0) | 91.9 / 22.0<br>(50.0 / 12.2) | 91.9 / 22.0<br>(50.0 / 12.1) | 92.0 / 22.1<br>(50.1 / 12.1) |
| `mathri_asinpi_p27_x4` | [-1, 1] | 78.0 / 5.7<br>(77.6 / 6.4) | 156 / 19.4<br>(103 / 8.5) | 156 / 19.4<br>(103 / 8.6) | 156 / 19.3<br>(103 / 8.5) |
| | All (log-uniform) | 45.7 / 3.7<br>(44.8 / 3.7) | 139 / 19.9<br>(110 / 15.3) | 139 / 19.9<br>(110 / 15.3) | 139 / 19.9<br>(110 / 15.3) |
| `mathri_asinpi_p27_x8` | [-1, 1] | 83.6 / 5.3<br>(89.8 / 6.2) | 198 / 17.6<br>(119 / 9.1) | 198 / 17.6<br>(119 / 9.1) | 198 / 17.6<br>(120 / 9.0) |
| | All (log-uniform) | 57.0 / 4.0<br>(56.9 / 4.2) | 198 / 19.8<br>(165 / 16.1) | 199 / 19.8<br>(165 / 16.1) | 198 / 19.8<br>(165 / 16.0) |
| `mathri_asinpi_in` | [-1, 1] | 61.7 / 21.6<br>(145 / 65.5) | 148 / 151<br>(183 / 65.0) | 148 / 151<br>(183 / 65.0) | 148 / 151<br>(183 / 65.0) |
| | All (log-uniform) | 60.6 / 17.8<br>(63.2 / 20.0) | 143 / 143<br>(65.3 / 22.4) | 143 / 143<br>(65.4 / 22.5) | 143 / 143<br>(65.4 / 22.4) |
| `mathri_asinpi_in_x2` | [-1, 1] | 78.2 / 18.1<br>(138 / 41.6) | 181 / 90.2<br>(171 / 46.6) | 182 / 90.5<br>(171 / 46.5) | 178 / 89.4<br>(171 / 46.5) |
| | All (log-uniform) | 57.4 / 17.3<br>(65.4 / 19.4) | 157 / 79.3<br>(76.5 / 21.3) | 157 / 79.3<br>(76.5 / 21.3) | 156 / 78.5<br>(76.6 / 21.3) |
| `mathri_asinpi_in_x4` | [-1, 1] | 119 / 18.1<br>(208 / 39.7) | 220 / 55.3<br>(232 / 42.2) | 219 / 55.6<br>(232 / 42.1) | 220 / 55.3<br>(232 / 42.1) |
| | All (log-uniform) | 108 / 18.4<br>(122 / 20.9) | 200 / 49.3<br>(139 / 23.1) | 200 / 49.3<br>(139 / 23.1) | 200 / 49.3<br>(139 / 23.1) |
| `mathri_asinpi_in_x8` | [-1, 1] | 160 / 17.5<br>(336 / 38.6) | 277 / 35.9<br>(323 / 36.4) | 277 / 35.5<br>(323 / 36.3) | 278 / 35.4<br>(323 / 36.4) |
| | All (log-uniform) | 186 / 19.8<br>(215 / 24.0) | 286 / 35.7<br>(226 / 24.7) | 288 / 35.7<br>(226 / 24.7) | 296 / 37.1<br>(226 / 24.7) |

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.py` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `asinpi` | 30.6 / 18.1 | 30.7 / 20.2 | 20.1 / 8.8 |

The SPMD versions of `_cr` with FMA run the new program as well.

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0`, before | 19.0 / 8.20 | 22.6 / 6.29 | 23.2 / 3.18 | 36.2 / 2.57 |
| `_p0` | 17.6 / 5.57 | 17.4 / 2.91 | 17.8 / 1.52 | 26.4 / 1.45 |
| `_p3`, before | 15.9 / 4.46 | 15.8 / 2.42 | 15.8 / 1.32 | 24.8 / 1.44 |
| `_p2` | 13.6 / 3.98 | 13.4 / 2.09 | 14.6 / 1.18 | 18.7 / 0.88 |
| `_p27`, before | 15.8 / 3.45 | 15.9 / 2.02 | 15.9 / 1.31 | 24.9 / 1.43 |
| `_p26` | 12.4 / 2.72 | 11.9 / 1.55 | 11.8 / 0.85 | 17.6 / 0.86 |
| `_in`, before | 30.7 / 18.28 | 32.4 / 10.31 | 36.3 / 6.20 | 59.4 / 5.28 |
| `_in` | 19.4 / 9.56 | 27.4 / 8.06 | 34.7 / 5.74 | 55.2 / 5.43 |

The programs without FMA beside those before them, on the same machine, `-march=x86-64-v2` (SSE4.1, the minimum of 24 runs), nanoseconds, latency / throughput per element:

| Function | scalar | `_x2` |
|---|---|---|
| `_p0`, before | 29.4 / 21.03 | 27.4 / 11.14 |
| `_p0` | 21.2 / 8.02 | 20.7 / 5.01 |

## `mathri_asinpi_p0`, `_p2`, `_p26`

With FMA `_p0`, `_p2` and `_p26` share one shape (`Mathri/Atanpi/F64/ArcFn.lean`, `ArcKer.lean`, `ArcSpec.lean`), for scalar and SPMD code alike, on `2^-26 ≤ |x| < 1`. The two arcs are chosen by selects, `1/π` is in the coefficients, and `g`, `F` are polynomials of `asin_p0` and `asin_p26` over `π` (`tools/gen_asinpi64_poly.py`):

    a < 1/2:  w = a·a,        m = a,  C = 0      (the sign of x at the end)
    a ≥ 1/2:  w = (1 - a)/2,  m = -√(2(1 - a)),  C = 1/2
    _p26:  fma(m, F(w), C)
    _p2:   fma(m, g(w), fma(m, K, C))                 K = RN(1/π)
    _p0:   the same with the error of m·K + C and that of the square root added

They are within 2<sup>26</sup>, 2<sup>2</sup> and 1 ulp, with no axiom (`Mathri.Atanpi.F64.P<N>.AsinGen`, `P0.AsinArcGen`). Elsewhere the program gives `x/RN(π)`, `±1/2` or NaN itself (`asinpiOutIR`), without a call, which in SPMD code would run once per lane. The `_p3` and `_p27` with FMA before them are work versions.

### Without FMA

`mathri_asinpi_p0` without FMA (`Mathri/Atanpi/F64/P0/NoFma/ArcFn.lean`, `ArcKer.lean`) has the same reduction and shell, with exact products by bits: `Kn` the 27 leading bits of `1/π`, `mh` the 26 leading bits of `m`, `g(w) ≈ S(w) - Kn` for `S(w) = arcsin(√w)/(π·√w)`,

    p = mh·Kn,  s = C + p
    s + (((C - s) + p) + ((m - mh) + ml)·Kn + m·g(w))

`ml` corrects the square root `m0` of `q = 2(1 - a)`: `((q - h·h) - (m0 - h)·(m0 + h))/(2·m0)`, `h` the 26 leading bits of `m0`, within `2^-73` relative (`sqOK_nofma`). All but the last sum is of terms below `|m|/60`, so the result is faithful (`akN_ok`, `p0n_gok`, no axiom).

## `mathri_asinpi_p3`, `_p27`

Within 2<sup>3</sup> and 2<sup>27</sup> ulp, with FMA: the core of `asin_p2` and `_p26` ([atan.md](atan.md)) times `RN(1/π)` (`Mathri/Atanpi/F64/PnArcFn.lean`, `PnAsinShell.lean`). As for `atanpi_p4`, the product by `RN(1/π)` costs one power of two (`pn_mulpi`), and the shell is one of its own (tiny arguments, `±1`, `|x| > 1` as NaN). Written by `tools/gen_atanpi64_pn.py` (`Mathri.Atanpi.F64.P<N>.AsinGen`). Without FMA (`p<N>NoFma`) the same tiers run on the FMA-free polynomial (`AsinPolyNf`) and tail ([atan.md](atan.md)), at the same proved bounds. A `p11` tier on `asin_p10` was built and dropped: it gained 1–8% on `p3` (M4 and Zen 5).

## `mathri_asinpi_cr`

`mathri_asinpi_cr` (`Mathri/Atanpi/F64/CR/AsinFn.lean`) is correctly rounded under the axiom `Mathri.TMD.asinpi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 118`):

    |x| < 2^-26:          x/π as in atanpi_cr on 2^-1018 ≤ |x| < 2^-32,
                          else the accurate path (cold function asinpi_accurate)
    2^-26 ≤ |x| < 1:      (p, s) = ap64MulZ(sqAsinCRF(a));
                          ±RN(p + s) when p + (s ∓ p·2^-62) agree, else the accurate path
    |x| = 1:              ±1/2
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

The fast path is `atanpi_cr`'s ([atanpi.md](atanpi.md)) on `asin`'s pair: `Mathri.Atanpi.mulZ_ziv` takes `(H, L)` within `37·2^-69` of `arcsin a` (`Mathri.Atan.sqAsinCRF_ziv`) to a pair within `37·2^-68` of `asinpi a`, and Ziv's test at `2^-62` gives `RN(asinpi a)`. The fast path has no branch, so the SPMD versions run the same program.

The scalar program with FMA runs the first stage of `asin_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) before these, on `2^-26 ≤ |x| < 1`. Its rows hold the coefficients of `arcsin(√w)/√w` over `π`, and the constants `π/2` and `π` become `1/2` and `1`, so no product by `1/π` is left: it runs the operations of `asin`, with the same constants of the test, which 1.6% of the inputs fail. The theorem is `Mathri.Atanpi.F64.CR.RowGen.asinpi_cr`. The SPMD versions run the same program; the lanes outside its range run the program above together, as a vector function out of line (`Mathri.Emit.Vec.vecRest`), not one by one.

The accurate path (`Mathri/Atanpi/F64/LinAsin.lean`, a straight-line word program) has two parts:

- From `2^-60`: `asin`'s accurate value `V` (`Mathri.Atan.F64.CR.LinAsin`, within `2^-130·arcsin|x|·2^190 + 10`), times `IP = ⌊2^192/π⌋` and shifted, gives `N` within `2^-120` relative of `asinpi|x|·2^224` (`Mathri.Atanpi.pi_out_N130`, `Mathri/Atanpi/F64/AccSpecSin.lean`), which `c64Bits` rounds to nearest. `asin`'s own accurate path starts at `2^-26`; its bounds hold down to `2^-60` (`Mathri.Atanpi.arcPreSin_of60`, `Mathri/Atanpi/F64/AccSin.lean`).
- Below `2^-60`: the tiny path of `atanpi_cr` (`Mathri.Atanpi.tiny_rn`), since `asinpi x` is within `2^-121` relative of `x/π` there (`Mathri.Atanpi.asinpi_tiny`).

The proof is `Mathri.Atanpi.asinpi64CRF_spec` (`Mathri/Atanpi/F64/CR/AsinSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.CR.AsinGen.cr` and `crNoFma`.

## Directed rounding modes

With FMA, `asinpi` runs another program in the caller's mode for `|x| < 1` ([`Mathri/Atanpi/F64/AnyMode/`](../Mathri/Atanpi/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)): the double-double that [`asin`](atan.md#directed-rounding-modes) has there, times `1/π`. The `pN` return the faithful product, `cr` the rounded one from 2<sup>-1019</sup> on if its test decides, which fails on about 0.4% of the inputs. These and the other `x` take the end of the interval version that the mode selects, in round-to-nearest.

Without FMA, outside round-to-nearest, `asinpi` runs in the caller's mode ([`Mathri/Atanpi/F64/AnyMode/NoFma/`](../Mathri/Atanpi/F64/AnyMode/NoFma/)): the FMA-free double-double of [`asin`](atan.md#directed-rounding-modes) times `1/π`, within 122·2<sup>-69</sup> of the result. The `pN` of `asinpi` are those of `asin` times `1/π`, faithful (`p0`, `p3`) or within 2<sup>20</sup> ulp (`p27`), `cr` first tries its rounding test, and `_in` takes its ends from it, with a double-double of its own for `2^-1018 ≤ |x| < 2^-32`, where `asinpi x` is `x/π` to 2<sup>-65</sup>, and its integer accurate path where that does not decide.

## `mathri_asinpi_in`

With FMA the fast path (`Mathri/Atanpi/F64/IN/RowKer.lean`, `RowNear.lean`, `AsinRowGen.lean`) is the first stage of `mathri_asinpi_cr`, `s + L`, on `2^-26 ≤ |x| < 1`, and one test: with `w = h·(1 - 2^-12) - c·|m|`, `h` half an ulp of `s` and `m` the argument of the row (`|x|` below `1/2`, `√(2(1 - |x|))` from there), `lo = s + (L - w)` and `hi = s + (L + w)` enclose strictly when they are neighbours in one binade. The margin is a multiple of `|m|`, as the kernel's error is: a constant one sent 2 to 3% of the inputs to the slow path. That is the program below, called cold, which alone needs the axiom; for a tiny `x` [`x/π`](atanpi.md#mathri_atanpi_cr) comes before it.


`mathri_asinpi_in` (`Mathri/Atanpi/F64/IN/AsinFn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.asinpi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-117·|asinpi x|`). In the directed modes `mathri_asinpi_cr` returns the end the mode selects (the `dirs64` entry `"asinpi"`).

    0 < |x| < 4·2^-1074:      [+0, 2^-1074] or [-2^-1074, -0];  ±0: [x, x]
    4·2^-1074 ≤ |x| < 2^-26:  the truncating accurate path (asinpi_accurate_in), ends from c and bits(c)
    2^-26 ≤ |x| < 1:          atan_in's selection on the pair of cr with the sign of x, else the accurate path
    |x| = 1:                  [±1/2, ±1/2]
    |x| > 1, NaN:             [NaN, NaN]

The truncating accurate path is `cr`'s with `Mathri.Log2.gOutZ` on `N` (`Mathri.Atanpi.asinpiAccIn_spec`) and `Mathri.Atanpi.tiny_in` below `2^-60`; strictness is `Mathri.Atanpi.asinpi_strict` (`Mathri/Atanpi/F64/IN/AsinSpec.lean`).
