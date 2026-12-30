# `mathri_acospi_*`: binary64 `acospi`

`acospi(x) = arccos(x)/π` (C23 7.12.4.7, F.10.1.7), on `[-1, 1]`: `1` gives `+0`, `-1` gives `1`, every other input off `[-1, 1]` (and NaN) gives NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), see [Directed rounding modes](#directed-rounding-modes).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `acospi` | [-1, 1] | 78.5 / 30.5 | 78.4 / 30.2 | 78.4 / 30.2 | 78.4 / 30.2 |
| | All (log-uniform) | 13.3 / 6.6 | 13.3 / 6.6 | 13.3 / 6.6 | 13.3 / 6.6 |
| Metallic `acospi` | [-1, 1] | 80.1 / 26.9 | 81.1 / 28.5 | 81.1 / 28.5 | 81.1 / 28.5 |
| | All (log-uniform) | 53.8 / 12.0 | 4293 / 4146 | 4289 / 4127 | 4296 / 4175 |
| pxfm `f_acospi` | [-1, 1] | 62.0 / 16.2 | 61.9 / 16.1 | 62.0 / 16.1 | 62.0 / 16.1 |
| | All (log-uniform) | 6.3 / 6.0 | 6.3 / 6.0 | 6.3 / 6.0 | 6.2 / 6.0 |
| `mathri_acospi_cr` | [-1, 1] | 56.4 / 21.9<br>(125 / 66.2) | 125 / 34.4<br>(165 / 64.7) | 125 / 34.4<br>(165 / 64.8) | 125 / 34.4<br>(165 / 64.8) |
| | All (log-uniform) | 8.2 / 7.9<br>(8.2 / 7.6) | 24.1 / 8.9<br>(15.4 / 9.4) | 24.1 / 8.9<br>(15.4 / 9.4) | 24.1 / 8.9<br>(15.4 / 9.4) |
| `mathri_acospi_cr_x2` | [-1, 1] | 71.6 / 15.7<br>(123 / 37.3) | 127 / 24.7<br>(158 / 41.9) | 127 / 24.7<br>(158 / 41.9) | 126 / 24.7<br>(158 / 41.9) |
| | All (log-uniform) | 25.9 / 7.7<br>(16.5 / 7.6) | 25.9 / 7.5<br>(34.4 / 9.2) | 25.8 / 7.5<br>(34.5 / 9.2) | 25.8 / 7.5<br>(34.4 / 9.3) |
| `mathri_acospi_cr_x4` | [-1, 1] | 112 / 16.6<br>(194 / 36.3) | 170 / 24.9<br>(214 / 38.7) | 170 / 24.9<br>(214 / 38.7) | 170 / 24.9<br>(214 / 38.8) |
| | All (log-uniform) | 72.8 / 9.6<br>(48.1 / 10.6) | 72.4 / 9.4<br>(84.6 / 11.9) | 72.1 / 9.3<br>(84.5 / 12.0) | 72.3 / 9.4<br>(84.6 / 11.9) |
| `mathri_acospi_cr_x8` | [-1, 1] | 155 / 16.1<br>(319 / 35.3) | 212 / 21.4<br>(300 / 32.7) | 212 / 21.4<br>(300 / 32.7) | 212 / 21.4<br>(301 / 32.8) |
| | All (log-uniform) | 102 / 9.3<br>(126 / 14.6) | 102 / 9.0<br>(134 / 12.7) | 102 / 9.1<br>(133 / 12.7) | 102 / 9.1<br>(133 / 12.7) |
| `mathri_acospi_p0` | [-1, 1] | 64.0 / 16.2<br>(85.8 / 22.5) | 126 / 29.1<br>(72.4 / 15.2) | 126 / 29.1<br>(72.5 / 15.2) | 126 / 29.1<br>(72.3 / 15.2) |
| | All (log-uniform) | 6.1 / 5.8<br>(7.3 / 6.9) | 29.2 / 8.4<br>(12.4 / 8.6) | 29.2 / 8.4<br>(12.4 / 8.6) | 29.2 / 8.4<br>(12.3 / 8.6) |
| `mathri_acospi_p0_x2` | [-1, 1] | 59.0 / 8.3<br>(71.6 / 11.2) | 116 / 17.9<br>(92.0 / 14.7) | 116 / 17.9<br>(92.1 / 14.7) | 116 / 17.9<br>(92.1 / 14.7) |
| | All (log-uniform) | 22.0 / 4.8<br>(23.4 / 5.0) | 35.5 / 5.3<br>(28.8 / 7.0) | 35.4 / 5.3<br>(28.8 / 7.0) | 35.5 / 5.3<br>(29.1 / 7.0) |
| `mathri_acospi_p0_x4` | [-1, 1] | 81.9 / 8.2<br>(94.1 / 10.7) | 150 / 18.1<br>(140 / 15.7) | 150 / 18.1<br>(140 / 15.7) | 150 / 18.1<br>(140 / 15.7) |
| | All (log-uniform) | 54.5 / 6.5<br>(57.0 / 6.6) | 76.2 / 7.7<br>(76.2 / 9.8) | 76.2 / 7.7<br>(76.0 / 9.8) | 76.3 / 7.7<br>(76.2 / 9.8) |
| `mathri_acospi_p0_x8` | [-1, 1] | 106 / 7.7<br>(127 / 10.7) | 181 / 15.5<br>(167 / 14.4) | 180 / 15.5<br>(167 / 14.4) | 180 / 15.4<br>(167 / 14.4) |
| | All (log-uniform) | 76.8 / 6.5<br>(87.3 / 7.7) | 94.9 / 6.9<br>(116 / 9.9) | 94.9 / 6.9<br>(116 / 9.9) | 94.7 / 6.9<br>(116 / 9.9) |
| `mathri_acospi_p2` | [-1, 1] | 50.5 / 11.1<br>(—) | 126 / 29.1<br>(—) | 126 / 29.1<br>(—) | 126 / 29.1<br>(—) |
| | All (log-uniform) | 6.0 / 5.6<br>(—) | 29.2 / 8.4<br>(—) | 29.2 / 8.4<br>(—) | 29.2 / 8.4<br>(—) |
| `mathri_acospi_p2_x2` | [-1, 1] | 44.6 / 5.9<br>(—) | 116 / 17.9<br>(—) | 116 / 17.9<br>(—) | 116 / 17.9<br>(—) |
| | All (log-uniform) | 20.5 / 4.7<br>(—) | 35.5 / 5.3<br>(—) | 35.5 / 5.3<br>(—) | 35.3 / 5.3<br>(—) |
| `mathri_acospi_p2_x4` | [-1, 1] | 67.8 / 6.0<br>(—) | 150 / 18.0<br>(—) | 150 / 18.0<br>(—) | 150 / 18.0<br>(—) |
| | All (log-uniform) | 51.6 / 5.9<br>(—) | 75.8 / 7.8<br>(—) | 75.7 / 7.7<br>(—) | 75.9 / 7.7<br>(—) |
| `mathri_acospi_p2_x8` | [-1, 1] | 81.9 / 6.0<br>(—) | 180 / 15.5<br>(—) | 180 / 15.4<br>(—) | 180 / 15.4<br>(—) |
| | All (log-uniform) | 70.5 / 5.8<br>(—) | 94.5 / 6.9<br>(—) | 94.7 / 6.8<br>(—) | 94.4 / 6.9<br>(—) |
| `mathri_acospi_p3` | [-1, 1] | 53.6 / 12.2<br>(53.1 / 15.4) | 126 / 29.1<br>(72.4 / 15.4) | 126 / 29.1<br>(72.4 / 15.4) | 126 / 29.1<br>(72.4 / 15.4) |
| | All (log-uniform) | 6.1 / 5.7<br>(6.1 / 5.8) | 29.3 / 8.4<br>(12.4 / 7.7) | 29.3 / 8.4<br>(12.4 / 7.7) | 29.3 / 8.4<br>(12.4 / 7.7) |
| `mathri_acospi_p3_x2` | [-1, 1] | 56.9 / 7.1<br>(56.3 / 8.7) | 116 / 17.9<br>(91.9 / 14.7) | 116 / 17.9<br>(92.0 / 14.7) | 116 / 17.9<br>(92.1 / 14.7) |
| | All (log-uniform) | 10.2 / 4.6<br>(10.3 / 4.7) | 35.4 / 5.3<br>(28.9 / 7.0) | 35.3 / 5.3<br>(28.8 / 7.0) | 35.3 / 5.3<br>(28.8 / 7.0) |
| `mathri_acospi_p3_x4` | [-1, 1] | 80.3 / 7.4<br>(85.0 / 8.7) | 153 / 18.6<br>(140 / 15.7) | 153 / 18.6<br>(140 / 15.7) | 153 / 18.6<br>(140 / 15.7) |
| | All (log-uniform) | 28.2 / 5.8<br>(28.1 / 5.8) | 76.2 / 7.7<br>(76.4 / 9.8) | 76.1 / 7.8<br>(76.3 / 9.8) | 76.2 / 7.8<br>(76.2 / 9.8) |
| `mathri_acospi_p3_x8` | [-1, 1] | 91.2 / 7.0<br>(108 / 8.2) | 180 / 15.5<br>(171 / 14.6) | 180 / 15.5<br>(170 / 14.5) | 181 / 15.4<br>(171 / 14.6) |
| | All (log-uniform) | 55.6 / 5.7<br>(59.9 / 6.3) | 94.3 / 6.9<br>(120 / 10.2) | 94.7 / 6.9<br>(119 / 10.2) | 94.7 / 6.9<br>(119 / 10.1) |
| `mathri_acospi_p26` | [-1, 1] | 47.1 / 10.2<br>(—) | 126 / 29.1<br>(—) | 126 / 29.1<br>(—) | 126 / 29.1<br>(—) |
| | All (log-uniform) | 5.8 / 5.5<br>(—) | 29.1 / 8.4<br>(—) | 29.2 / 8.4<br>(—) | 29.2 / 8.4<br>(—) |
| `mathri_acospi_p26_x2` | [-1, 1] | 41.2 / 4.5<br>(—) | 116 / 17.9<br>(—) | 116 / 17.9<br>(—) | 116 / 17.9<br>(—) |
| | All (log-uniform) | 20.0 / 4.6<br>(—) | 35.5 / 5.3<br>(—) | 35.5 / 5.3<br>(—) | 35.4 / 5.3<br>(—) |
| `mathri_acospi_p26_x4` | [-1, 1] | 61.1 / 4.6<br>(—) | 150 / 18.3<br>(—) | 150 / 18.3<br>(—) | 150 / 18.3<br>(—) |
| | All (log-uniform) | 51.0 / 5.1<br>(—) | 75.7 / 7.4<br>(—) | 75.5 / 7.4<br>(—) | 75.6 / 7.4<br>(—) |
| `mathri_acospi_p26_x8` | [-1, 1] | 72.0 / 4.2<br>(—) | 181 / 15.5<br>(—) | 180 / 15.5<br>(—) | 180 / 15.5<br>(—) |
| | All (log-uniform) | 67.9 / 5.4<br>(—) | 94.5 / 6.8<br>(—) | 94.8 / 6.8<br>(—) | 94.5 / 6.9<br>(—) |
| `mathri_acospi_p27` | [-1, 1] | 53.8 / 9.9<br>(53.3 / 11.7) | 126 / 29.1<br>(50.7 / 8.2) | 126 / 29.1<br>(50.6 / 8.2) | 126 / 29.1<br>(50.6 / 8.2) |
| | All (log-uniform) | 6.0 / 5.6<br>(6.0 / 5.7) | 29.3 / 8.4<br>(11.0 / 7.5) | 29.3 / 8.4<br>(11.0 / 7.5) | 29.3 / 8.4<br>(11.0 / 7.5) |
| `mathri_acospi_p27_x2` | [-1, 1] | 56.1 / 6.1<br>(55.5 / 6.8) | 116 / 17.9<br>(66.5 / 7.8) | 116 / 17.9<br>(66.5 / 7.8) | 116 / 17.9<br>(66.5 / 7.8) |
| | All (log-uniform) | 10.2 / 4.5<br>(10.2 / 4.6) | 35.5 / 5.3<br>(27.0 / 6.4) | 35.5 / 5.3<br>(26.9 / 6.4) | 35.4 / 5.3<br>(26.9 / 6.4) |
| `mathri_acospi_p27_x4` | [-1, 1] | 81.3 / 6.3<br>(80.3 / 6.8) | 150 / 18.0<br>(107 / 8.4) | 150 / 18.0<br>(107 / 8.4) | 150 / 18.0<br>(107 / 8.4) |
| | All (log-uniform) | 25.8 / 5.2<br>(25.7 / 5.2) | 75.7 / 7.4<br>(69.4 / 7.5) | 75.5 / 7.4<br>(69.3 / 7.5) | 75.8 / 7.4<br>(69.3 / 7.6) |
| `mathri_acospi_p27_x8` | [-1, 1] | 84.3 / 5.9<br>(94.6 / 6.5) | 180 / 15.4<br>(124 / 9.2) | 180 / 15.5<br>(123 / 9.2) | 180 / 15.4<br>(124 / 9.2) |
| | All (log-uniform) | 52.8 / 5.3<br>(55.3 / 5.5) | 94.3 / 6.9<br>(99.8 / 7.8) | 94.2 / 6.9<br>(99.8 / 7.7) | 94.5 / 6.9<br>(99.5 / 7.7) |
| `mathri_acospi_in` | [-1, 1] | 61.2 / 22.5<br>(147 / 67.9) | 148 / 151<br>(187 / 68.8) | 148 / 151<br>(187 / 68.7) | 148 / 151<br>(187 / 68.7) |
| | All (log-uniform) | 21.9 / 6.9<br>(26.3 / 8.8) | 104 / 105<br>(27.5 / 9.2) | 104 / 105<br>(27.5 / 9.2) | 104 / 105<br>(27.5 / 9.3) |
| `mathri_acospi_in_x2` | [-1, 1] | 71.9 / 16.4<br>(131 / 40.9) | 175 / 87.9<br>(169 / 45.9) | 175 / 87.8<br>(169 / 46.0) | 175 / 87.8<br>(169 / 45.9) |
| | All (log-uniform) | 23.4 / 6.7<br>(31.2 / 9.4) | 116 / 56.9<br>(39.1 / 12.1) | 116 / 56.9<br>(39.1 / 12.1) | 116 / 56.9<br>(39.1 / 12.1) |
| `mathri_acospi_in_x4` | [-1, 1] | 109 / 16.8<br>(204 / 39.3) | 212 / 53.3<br>(225 / 40.1) | 212 / 53.2<br>(225 / 40.1) | 212 / 53.5<br>(225 / 40.2) |
| | All (log-uniform) | 60.7 / 8.7<br>(79.5 / 12.5) | 150 / 36.5<br>(91.9 / 14.2) | 150 / 36.4<br>(92.1 / 14.2) | 150 / 36.4<br>(91.9 / 14.2) |
| `mathri_acospi_in_x8` | [-1, 1] | 151 / 16.1<br>(332 / 38.0) | 265 / 33.2<br>(317 / 34.9) | 265 / 33.2<br>(317 / 34.9) | 264 / 33.2<br>(317 / 35.0) |
| | All (log-uniform) | 98.1 / 9.3<br>(156 / 16.9) | 199 / 24.6<br>(152 / 16.4) | 199 / 24.6<br>(152 / 16.3) | 199 / 24.6<br>(151 / 16.4) |

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.py` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `acospi` | 22.7 / 11.0 | 30.5 / 20.4 | 20.3 / 9.9 |

The SPMD versions of `_cr` with FMA run the new program as well.

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0`, before | 18.9 / 8.45 | 22.3 / 6.51 | 23.2 / 3.27 | 35.7 / 2.55 |
| `_p0` | 17.4 / 5.65 | 16.5 / 2.97 | 16.9 / 1.52 | 26.0 / 1.45 |
| `_p3`, before | 15.4 / 4.67 | 16.1 / 2.64 | 16.1 / 1.42 | 25.0 / 1.11 |
| `_p2` | 13.1 / 3.97 | 13.0 / 2.19 | 14.1 / 1.23 | 17.8 / 0.92 |
| `_p27`, before | 15.5 / 3.76 | 15.8 / 2.25 | 15.8 / 1.24 | 24.6 / 0.94 |
| `_p26` | 12.0 / 2.75 | 11.3 / 1.60 | 12.1 / 0.88 | 16.9 / 0.86 |
| `_in`, before | 31.2 / 18.10 | 32.4 / 10.34 | 37.4 / 6.21 | 60.4 / 5.42 |
| `_in` | 18.7 / 9.04 | 26.0 / 7.40 | 31.4 / 5.00 | 47.0 / 4.41 |

On log-uniform `|x| ≤ 1` the SPMD `_p0`, `_p2` and `_p26` have a longer latency than before (`_x4` 5.1 to 7.2) and a much better throughput: the values near `1/2` for tiny `x` are computed with the others.

The programs without FMA beside those before them, on the same machine, `-march=x86-64-v2` (SSE4.1, the minimum of 24 runs), nanoseconds, latency / throughput per element:

| Function | scalar | `_x2` |
|---|---|---|
| `_p0`, before | 29.7 / 21.28 | 28.0 / 11.56 |
| `_p0` | 21.1 / 8.34 | 20.9 / 5.63 |

## `mathri_acospi_p0`, `_p2`, `_p26`

With FMA `_p0`, `_p2` and `_p26` share one shape (`Mathri/Atanpi/F64/ArcFn.lean`, `ArcKer.lean`, `ArcSpec.lean`), for scalar and SPMD code alike, on `2^-55 ≤ |x| < 1`. The two arcs are chosen by selects, `1/π` is in the coefficients, and `g`, `F` are polynomials of `asin_p0` and `asin_p26` over `π` (`tools/gen_asinpi64_poly.py`):

    a < 1/2:  w = a·a,        m = -x,  C = 1/2
    a ≥ 1/2:  w = (1 - a)/2,  m = ∓√(2(1 - a)),  C = 1 for x < 0, 0 for x > 0
    _p26:  fma(m, F(w), C)
    _p2:   fma(m, g(w), fma(m, K, C))                 K = RN(1/π)
    _p0:   the same with the error of m·K + C and that of the square root added

They are within 2<sup>26</sup>, 2<sup>2</sup> and 1 ulp, with no axiom (`Mathri.Atanpi.F64.P<N>.AcosGen`, `P0.AcosArcGen`). Elsewhere the program gives `1/2`, `0`, `1` or NaN itself (`acospiOutIR`), without a call, which in SPMD code would run once per lane. The `_p3` and `_p27` with FMA before them are work versions.

### Without FMA

`mathri_acospi_p0` without FMA (`Mathri/Atanpi/F64/P0/NoFma/ArcFn.lean`, `ArcKer.lean`) has the same reduction and shell, with exact products by bits: `Kn` the 27 leading bits of `1/π`, `mh` the 26 leading bits of `m`, `g(w) ≈ S(w) - Kn` for `S(w) = arcsin(√w)/(π·√w)`,

    p = mh·Kn,  s = C + p
    s + (((C - s) + p) + ((m - mh) + ml)·Kn + m·g(w))

`ml` corrects the square root `m0` of `q = 2(1 - a)`: `((q - h·h) - (m0 - h)·(m0 + h))/(2·m0)`, `h` the 26 leading bits of `m0`, within `2^-73` relative (`sqOK_nofma`). All but the last sum is of terms below `|m|/60`, so the result is faithful (`akN_ok`, `p0n_gok`, no axiom).

## `mathri_acospi_p3`, `_p27`

Within 2<sup>3</sup> and 2<sup>27</sup> ulp, with FMA: the core of `acos_p2` and `_p26` ([atan.md](atan.md)) times `RN(1/π)` (`Mathri/Atanpi/F64/PnArcFn.lean`, `PnAcosShell.lean`). As for `atanpi_p4`, the product by `RN(1/π)` costs one power of two (`pn_mulpi`), and the shell is one of its own (tiny arguments, `±1`, `|x| > 1` as NaN). Written by `tools/gen_atanpi64_pn.py` (`Mathri.Atanpi.F64.P<N>.AcosGen`). Without FMA (`p<N>NoFma`) the same tiers run on the FMA-free polynomial (`AsinPolyNf`) and tail ([atan.md](atan.md)), at the same proved bounds. A `p11` tier on `acos_p10` was built and dropped: it gained 1–8% on `p3` (M4 and Zen 5).

## `mathri_acospi_cr`

`mathri_acospi_cr` (`Mathri/Atanpi/F64/CR/AsinFn.lean`) is correctly rounded under the axiom `Mathri.TMD.acospi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 120`):

    |x| < 2^-55:          1/2
    2^-55 ≤ |x| < 1:      (p, s) = ap64MulZ(sqAcosCRF(a, x < 0));
                          RN(p + s) when p + (s ∓ p·2^-62) agree, else the accurate path (acospi_accurate)
    x = 1, x = -1:        +0, 1
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

Below `2^-55`, `acospi x` is within `2^-55` of `1/2`, so it rounds to `1/2` with no axiom (`Mathri.Atanpi.rn_acospi_tiny`). The fast path is `asinpi_cr`'s ([asinpi.md](asinpi.md)) on `acos`'s pair (`Mathri.Atan.sqAcosCRF_ziv`), which needs `arccos x ≥ 2^-59`: below `1`, `arccos x ≥ 2^-27` (`Mathri.Atanpi.arccos_low27`). The accurate path multiplies `acos`'s accurate value `V` (within `2^-130·arccos x·2^190 + 10`) by `IP = ⌊2^192/π⌋` as `asinpi`'s does; `Mathri.Atanpi.pi_out_N130` takes `φ` up to `16/5`, past `π`.

The scalar program with FMA runs the first stage of `acos_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) before these, on `2^-55 ≤ |x| < 1`. Its rows hold the coefficients of `arcsin(√w)/√w` over `π`, and the constants `π/2` and `π` become `1/2` and `1`, so no product by `1/π` is left: it runs the operations of `acos`, with the same constants of the test, which 0.68% of the inputs fail. The theorem is `Mathri.Atanpi.F64.CR.RowGen.acospi_cr`. The SPMD versions run the same program; the lanes outside its range run the program above together, as a vector function out of line (`Mathri.Emit.Vec.vecRest`), not one by one.

The proof is `Mathri.Atanpi.acospi64CRF_spec` (`Mathri/Atanpi/F64/CR/AcosSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.CR.AcosGen.cr` and `crNoFma`. The fast path has no branch, so the SPMD versions run the same program.

## Directed rounding modes

With FMA, `acospi` runs another program in the caller's mode for `|x| < 1` ([`Mathri/Atanpi/F64/AnyMode/`](../Mathri/Atanpi/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)): the double-double that [`acos`](atan.md#directed-rounding-modes) has there, times `1/π`. The `pN` return the faithful product, `cr` the rounded one if its test decides, which fails on about 0.4% of the inputs. These and the other `x` take the end of the interval version that the mode selects, in round-to-nearest.

Without FMA, outside round-to-nearest, `acospi` runs in the caller's mode ([`Mathri/Atanpi/F64/AnyMode/NoFma/`](../Mathri/Atanpi/F64/AnyMode/NoFma/)): the FMA-free double-double of [`acos`](atan.md#directed-rounding-modes) times `1/π`, within 122·2<sup>-69</sup> of the result. The `pN` of `acospi` are those of `acos` times `1/π`, faithful (`p0`, `p3`) or within 2<sup>20</sup> ulp (`p27`), `cr` first tries its rounding test, and `_in` takes its ends from it, and its integer accurate path where that does not decide.

## `mathri_acospi_in`

With FMA the fast path (`Mathri/Atanpi/F64/IN/RowKer.lean`, `RowNear.lean`, `AcosRowGen.lean`) is the first stage of `mathri_acospi_cr`, `s + L`, on `3·2^-54 ≤ |x| < 1`, and one test: with `w = h·(1 - 2^-12) - c·|m|`, `h` half an ulp of `s` and `m` the argument of the row (`|x|` below `1/2`, `√(2(1 - |x|))` from there), `lo = s + (L - w)` and `hi = s + (L + w)` enclose strictly when they are neighbours in one binade. The margin is a multiple of `|m|`, as the kernel's error is: a constant one sent 2 to 3% of the inputs to the slow path. Below `3·2^-54` the ends are the constants `[1/2 - 2^-54, 1/2]` or `[1/2, 1/2 + 2^-53]` (`Mathri/Atanpi/F64/IN/ConstSpec.lean`). The slow path is the program below, called cold, which alone needs the axiom.


`mathri_acospi_in` (`Mathri/Atanpi/F64/IN/AsinFn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.acospi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-119·acospi x` for `2^-60 ≤ |x| < 1`). In the directed modes `mathri_acospi_cr` returns the end the mode selects (the `dirs64` entry `"acospi"`).

    x = ±0:               [1/2, 1/2]
    0 < x < 2^-55:        [1/2 - 2^-54, 1/2]
    -2^-55 < x < 0:       [1/2, 1/2 + 2^-53]
    2^-55 ≤ |x| < 1:      atan_in's selection on the pair of cr, else the truncating accurate path (acospi_accurate_in)
    x = 1, x = -1:        [+0, +0], [1, 1]
    |x| > 1, NaN:         [NaN, NaN]

Below `2^-55` the ends are strict with no axiom: `acospi x` lies strictly between them and no binary64 does. The proof is `Mathri.Atanpi.acospi64InF_spec` (`Mathri/Atanpi/F64/IN/AcosSpec.lean`).
