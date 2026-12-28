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
| `mathri_asinpi_cr` | [-1, 1] | 57.9 / 20.6<br>(128 / 64.3) | 126 / 32.9<br>(164 / 62.6) | 126 / 32.9<br>(164 / 62.4) | 126 / 32.9<br>(165 / 62.8) |
| | All (log-uniform) | 53.3 / 18.1<br>(63.4 / 18.2) | 49.6 / 24.9<br>(49.4 / 14.0) | 49.6 / 24.9<br>(48.0 / 14.1) | 49.7 / 24.9<br>(49.5 / 14.3) |
| `mathri_asinpi_cr_x2` | [-1, 1] | 101 / 24.1<br>(124 / 37.2) | 132 / 26.9<br>(162 / 43.2) | 132 / 26.9<br>(162 / 43.2) | 132 / 27.0<br>(162 / 43.3) |
| | All (log-uniform) | 60.0 / 16.9<br>(67.7 / 19.2) | 97.9 / 25.0<br>(77.2 / 17.6) | 97.9 / 24.9<br>(76.9 / 17.4) | 98.0 / 24.9<br>(77.0 / 17.9) |
| `mathri_asinpi_cr_x4` | [-1, 1] | 149 / 24.7<br>(194 / 37.4) | 174 / 26.4<br>(216 / 39.5) | 174 / 26.4<br>(216 / 39.6) | 174 / 26.6<br>(217 / 39.7) |
| | All (log-uniform) | 112 / 17.6<br>(125 / 20.5) | 153 / 24.3<br>(143 / 21.1) | 154 / 24.4<br>(142 / 21.3) | 154 / 24.4<br>(143 / 21.4) |
| `mathri_asinpi_cr_x8` | [-1, 1] | 213 / 23.4<br>(319 / 35.9) | 228 / 23.2<br>(308 / 34.3) | 229 / 23.3<br>(308 / 34.3) | 229 / 23.2<br>(309 / 34.5) |
| | All (log-uniform) | 183 / 20.7<br>(213 / 23.8) | 208 / 23.0<br>(213 / 23.2) | 208 / 22.9<br>(213 / 23.2) | 209 / 23.1<br>(213 / 23.4) |
| `mathri_asinpi_p0` | [-1, 1] | 64.0 / 13.8<br>(85.4 / 20.7) | 127 / 27.0<br>(69.0 / 13.9) | 127 / 27.0<br>(68.9 / 13.9) | 127 / 27.0<br>(68.9 / 13.9) |
| | All (log-uniform) | 16.9 / 4.8<br>(17.5 / 5.0) | 50.4 / 21.7<br>(41.2 / 12.8) | 50.4 / 21.8<br>(41.2 / 12.8) | 50.4 / 21.8<br>(41.1 / 12.8) |
| `mathri_asinpi_p0_x2` | [-1, 1] | 58.4 / 7.8<br>(71.3 / 10.9) | 120 / 19.1<br>(88.3 / 13.8) | 120 / 19.1<br>(88.4 / 13.8) | 120 / 19.1<br>(88.5 / 13.8) |
| | All (log-uniform) | 21.2 / 3.6<br>(21.9 / 3.7) | 91.6 / 21.7<br>(64.0 / 14.4) | 91.6 / 21.6<br>(63.9 / 14.3) | 91.5 / 21.6<br>(64.0 / 14.2) |
| `mathri_asinpi_p0_x4` | [-1, 1] | 84.4 / 8.3<br>(95.4 / 10.8) | 157 / 19.7<br>(136 / 15.1) | 158 / 19.7<br>(136 / 15.1) | 157 / 19.7<br>(136 / 15.1) |
| | All (log-uniform) | 49.7 / 4.8<br>(50.7 / 5.0) | 144 / 20.6<br>(128 / 18.0) | 144 / 20.4<br>(128 / 18.0) | 152 / 20.6<br>(128 / 18.1) |
| `mathri_asinpi_p0_x8` | [-1, 1] | 98.7 / 7.9<br>(119 / 10.7) | 186 / 16.9<br>(164 / 14.1) | 187 / 16.9<br>(164 / 14.1) | 187 / 17.0<br>(164 / 14.1) |
| | All (log-uniform) | 63.8 / 5.3<br>(68.0 / 5.7) | 196 / 20.0<br>(189 / 19.0) | 196 / 20.0<br>(189 / 19.2) | 196 / 20.1<br>(189 / 19.1) |
| `mathri_asinpi_p2` | [-1, 1] | 51.7 / 10.0<br>(—) | 127 / 27.0<br>(—) | 127 / 27.0<br>(—) | 127 / 27.0<br>(—) |
| | All (log-uniform) | 16.5 / 4.8<br>(—) | 50.4 / 21.8<br>(—) | 50.3 / 21.9<br>(—) | 50.3 / 21.6<br>(—) |
| `mathri_asinpi_p2_x2` | [-1, 1] | 45.4 / 5.6<br>(—) | 120 / 19.1<br>(—) | 120 / 19.1<br>(—) | 120 / 19.1<br>(—) |
| | All (log-uniform) | 20.5 / 3.5<br>(—) | 91.6 / 21.6<br>(—) | 91.5 / 21.6<br>(—) | 91.7 / 21.6<br>(—) |
| `mathri_asinpi_p2_x4` | [-1, 1] | 70.2 / 6.3<br>(—) | 157 / 19.6<br>(—) | 157 / 19.7<br>(—) | 157 / 19.7<br>(—) |
| | All (log-uniform) | 47.9 / 4.6<br>(—) | 144 / 20.4<br>(—) | 144 / 20.4<br>(—) | 144 / 20.4<br>(—) |
| `mathri_asinpi_p2_x8` | [-1, 1] | 81.8 / 6.8<br>(—) | 186 / 17.1<br>(—) | 186 / 17.1<br>(—) | 185 / 17.1<br>(—) |
| | All (log-uniform) | 62.1 / 5.1<br>(—) | 196 / 20.1<br>(—) | 196 / 20.1<br>(—) | 196 / 20.0<br>(—) |
| `mathri_asinpi_p3` | [-1, 1] | 52.0 / 10.4<br>(52.5 / 14.0) | 127 / 27.0<br>(69.1 / 14.0) | 127 / 27.0<br>(69.2 / 14.0) | 127 / 27.0<br>(69.1 / 14.0) |
| | All (log-uniform) | 16.7 / 4.3<br>(16.7 / 4.3) | 50.3 / 22.4<br>(41.4 / 11.2) | 50.2 / 22.4<br>(41.4 / 11.2) | 50.3 / 22.2<br>(41.5 / 11.2) |
| `mathri_asinpi_p3_x2` | [-1, 1] | 54.1 / 6.8<br>(55.0 / 8.3) | 120 / 19.1<br>(88.5 / 13.8) | 120 / 19.1<br>(88.3 / 13.8) | 120 / 19.1<br>(88.5 / 13.8) |
| | All (log-uniform) | 19.1 / 3.6<br>(19.1 / 4.0) | 91.7 / 21.7<br>(64.8 / 14.2) | 91.7 / 21.6<br>(64.7 / 14.3) | 91.7 / 21.6<br>(64.9 / 14.3) |
| `mathri_asinpi_p3_x4` | [-1, 1] | 77.7 / 7.6<br>(87.3 / 8.7) | 157 / 19.7<br>(136 / 15.1) | 157 / 19.7<br>(136 / 15.2) | 157 / 19.7<br>(137 / 15.1) |
| | All (log-uniform) | 46.0 / 4.7<br>(46.3 / 4.8) | 144 / 20.4<br>(128 / 18.0) | 144 / 20.4<br>(128 / 18.1) | 144 / 20.4<br>(128 / 18.0) |
| `mathri_asinpi_p3_x8` | [-1, 1] | 89.5 / 7.6<br>(96.8 / 9.5) | 186 / 16.9<br>(164 / 14.1) | 186 / 16.9<br>(164 / 14.1) | 185 / 17.0<br>(164 / 14.1) |
| | All (log-uniform) | 59.6 / 4.6<br>(61.5 / 4.7) | 196 / 20.1<br>(190 / 19.1) | 196 / 20.1<br>(189 / 19.1) | 196 / 20.1<br>(189 / 19.1) |
| `mathri_asinpi_p26` | [-1, 1] | 47.4 / 7.3<br>(—) | 127 / 27.0<br>(—) | 127 / 27.1<br>(—) | 127 / 27.0<br>(—) |
| | All (log-uniform) | 16.4 / 4.7<br>(—) | 50.4 / 21.9<br>(—) | 50.4 / 21.9<br>(—) | 50.4 / 21.9<br>(—) |
| `mathri_asinpi_p26_x2` | [-1, 1] | 41.3 / 4.1<br>(—) | 120 / 19.1<br>(—) | 120 / 19.1<br>(—) | 120 / 19.1<br>(—) |
| | All (log-uniform) | 20.4 / 3.5<br>(—) | 91.7 / 21.7<br>(—) | 91.7 / 21.7<br>(—) | 91.7 / 21.6<br>(—) |
| `mathri_asinpi_p26_x4` | [-1, 1] | 64.0 / 4.4<br>(—) | 157 / 19.7<br>(—) | 157 / 19.7<br>(—) | 157 / 19.7<br>(—) |
| | All (log-uniform) | 45.5 / 3.4<br>(—) | 144 / 20.3<br>(—) | 144 / 20.3<br>(—) | 144 / 20.3<br>(—) |
| `mathri_asinpi_p26_x8` | [-1, 1] | 76.4 / 4.8<br>(—) | 186 / 17.0<br>(—) | 185 / 16.9<br>(—) | 185 / 17.0<br>(—) |
| | All (log-uniform) | 58.4 / 4.5<br>(—) | 196 / 20.1<br>(—) | 196 / 20.1<br>(—) | 195 / 20.0<br>(—) |
| `mathri_asinpi_p27` | [-1, 1] | 51.9 / 8.2<br>(51.0 / 10.1) | 127 / 27.0<br>(44.8 / 7.2) | 127 / 27.0<br>(44.7 / 7.2) | 127 / 27.0<br>(44.8 / 7.2) |
| | All (log-uniform) | 16.8 / 4.3<br>(16.8 / 4.2) | 50.3 / 22.2<br>(16.9 / 11.0) | 50.3 / 22.4<br>(16.8 / 11.0) | 50.3 / 22.3<br>(16.9 / 11.1) |
| `mathri_asinpi_p27_x2` | [-1, 1] | 54.1 / 5.5<br>(53.8 / 6.3) | 120 / 19.1<br>(61.8 / 7.5) | 120 / 19.1<br>(61.6 / 7.5) | 120 / 19.1<br>(61.8 / 7.5) |
| | All (log-uniform) | 19.2 / 3.5<br>(19.1 / 4.0) | 91.8 / 21.6<br>(50.2 / 12.3) | 91.8 / 21.6<br>(50.4 / 12.2) | 91.8 / 21.7<br>(50.4 / 12.2) |
| `mathri_asinpi_p27_x4` | [-1, 1] | 77.1 / 6.1<br>(76.2 / 6.6) | 156 / 19.6<br>(105 / 8.7) | 156 / 19.6<br>(105 / 8.7) | 156 / 19.6<br>(105 / 8.8) |
| | All (log-uniform) | 45.4 / 3.8<br>(45.3 / 3.8) | 143 / 20.4<br>(116 / 15.5) | 141 / 20.3<br>(117 / 15.5) | 143 / 20.4<br>(117 / 15.6) |
| `mathri_asinpi_p27_x8` | [-1, 1] | 88.8 / 6.4<br>(82.2 / 7.0) | 185 / 17.0<br>(118 / 9.2) | 186 / 16.9<br>(118 / 9.2) | 185 / 17.0<br>(118 / 9.1) |
| | All (log-uniform) | 57.9 / 4.2<br>(58.4 / 4.2) | 196 / 20.1<br>(167 / 16.5) | 196 / 20.1<br>(167 / 16.6) | 196 / 20.1<br>(167 / 16.7) |
| `mathri_asinpi_in` | [-1, 1] | 61.2 / 21.1<br>(145 / 65.5) | 148 / 152<br>(183 / 64.0) | 148 / 152<br>(183 / 64.1) | 148 / 152<br>(183 / 64.0) |
| | All (log-uniform) | 59.6 / 18.5<br>(63.0 / 20.4) | 143 / 141<br>(65.0 / 22.2) | 143 / 141<br>(65.2 / 22.2) | 143 / 140<br>(65.1 / 22.2) |
| `mathri_asinpi_in_x2` | [-1, 1] | 85.7 / 21.9<br>(137 / 42.0) | 183 / 92.8<br>(171 / 46.3) | 185 / 92.8<br>(171 / 46.1) | 183 / 92.7<br>(171 / 46.2) |
| | All (log-uniform) | 57.5 / 17.4<br>(65.0 / 19.1) | 156 / 78.3<br>(75.9 / 20.4) | 156 / 78.2<br>(75.9 / 20.4) | 156 / 78.4<br>(75.9 / 20.4) |
| `mathri_asinpi_in_x4` | [-1, 1] | 130 / 21.9<br>(211 / 41.3) | 232 / 58.1<br>(227 / 41.0) | 232 / 58.0<br>(227 / 40.9) | 232 / 57.9<br>(226 / 40.8) |
| | All (log-uniform) | 110 / 18.8<br>(121 / 21.2) | 203 / 50.7<br>(137 / 22.5) | 203 / 50.6<br>(137 / 22.4) | 203 / 50.8<br>(137 / 22.4) |
| `mathri_asinpi_in_x8` | [-1, 1] | 192 / 20.9<br>(348 / 39.7) | 310 / 38.4<br>(331 / 37.6) | 310 / 38.3<br>(330 / 37.6) | 309 / 38.4<br>(330 / 37.6) |
| | All (log-uniform) | 185 / 20.8<br>(223 / 25.2) | 296 / 36.2<br>(237 / 26.0) | 296 / 36.2<br>(237 / 25.9) | 296 / 36.2<br>(237 / 26.0) |

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `asinpi` | 30.6 / 18.1 | 30.7 / 20.2 | 20.1 / 8.8 |

The SPMD versions of `_cr` run the program before, at its speed.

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

The scalar program with FMA runs the first stage of `asin_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) before these, on `2^-26 ≤ |x| < 1`. Its rows hold the coefficients of `arcsin(√w)/√w` over `π`, and the constants `π/2` and `π` become `1/2` and `1`, so no product by `1/π` is left: it runs the operations of `asin`, with the same constants of the test, which 1.6% of the inputs fail. The theorem is `Mathri.Atanpi.F64.CR.RowGen.asinpi_cr`; the SPMD versions run the program above.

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
