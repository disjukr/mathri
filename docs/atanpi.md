# `mathri_atanpi_*`: binary64 `atanpi`

`atanpi(x) = arctan(x)/π` (C23 7.12.4.11, F.10.1.11): `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `atanpi` | [-π/2, π/2] | 120 / 38.6 | 120 / 38.8 | 120 / 38.8 | 120 / 38.8 |
| | All (log-uniform) | 35.6 / 20.7 | 35.6 / 20.9 | 35.6 / 20.8 | 35.6 / 20.8 |
| Metallic `atanpi` | [-π/2, π/2] | 121 / 41.4 | 121 / 41.1 | 121 / 41.1 | 121 / 41.1 |
| | All (log-uniform) | 35.6 / 21.9 | 36.1 / 22.8 | 36.0 / 22.8 | 36.2 / 22.7 |
| pxfm `f_atanpi` | [-π/2, π/2] | 64.4 / 11.6 | 64.4 / 11.6 | 64.3 / 11.6 | 64.4 / 11.6 |
| | All (log-uniform) | 36.0 / 19.3 | 36.0 / 19.3 | 36.0 / 19.3 | 36.0 / 19.4 |
| `mathri_atanpi_cr` | [-π/2, π/2] | 55.7 / 10.3<br>(134 / 34.7) | 72.8 / 14.3<br>(109 / 27.6) | 72.8 / 14.3<br>(109 / 27.6) | 72.9 / 14.3<br>(109 / 27.8) |
| | All (log-uniform) | 43.4 / 22.8<br>(50.5 / 22.9) | 42.0 / 22.7<br>(55.7 / 31.4) | 42.0 / 22.6<br>(55.8 / 31.2) | 42.0 / 22.7<br>(55.9 / 31.4) |
| `mathri_atanpi_cr_x2` | [-π/2, π/2] | 153 / 31.4<br>(153 / 32.5) | 81.0 / 14.9<br>(116 / 26.1) | 81.1 / 14.9<br>(116 / 26.2) | 81.1 / 15.0<br>(116 / 26.3) |
| | All (log-uniform) | 58.1 / 14.8<br>(63.2 / 15.8) | 95.1 / 26.1<br>(112 / 29.1) | 95.0 / 26.2<br>(112 / 29.1) | 95.1 / 26.1<br>(113 / 29.0) |
| `mathri_atanpi_cr_x4` | [-π/2, π/2] | 181 / 25.8<br>(185 / 27.8) | 118 / 16.8<br>(158 / 26.0) | 118 / 16.8<br>(157 / 25.9) | 118 / 16.9<br>(157 / 26.1) |
| | All (log-uniform) | 95.4 / 13.3<br>(102 / 15.0) | 140 / 24.4<br>(163 / 27.0) | 140 / 24.5<br>(163 / 26.9) | 140 / 24.4<br>(163 / 27.1) |
| `mathri_atanpi_cr_x8` | [-π/2, π/2] | 228 / 23.2<br>(235 / 24.3) | 148 / 15.0<br>(220 / 22.9) | 148 / 15.0<br>(220 / 22.9) | 149 / 15.0<br>(221 / 23.1) |
| | All (log-uniform) | 148 / 14.8<br>(162 / 16.4) | 217 / 23.8<br>(264 / 28.0) | 217 / 23.8<br>(264 / 28.0) | 218 / 23.8<br>(265 / 28.1) |
| `mathri_atanpi_p0` | [-π/2, π/2] | 54.1 / 7.1<br>(67.6 / 9.0) | 76.4 / 11.3<br>(110 / 23.3) | 76.4 / 11.3<br>(110 / 23.4) | 76.4 / 11.3<br>(111 / 23.4) |
| | All (log-uniform) | 29.6 / 18.1<br>(30.2 / 17.6) | 44.6 / 20.8<br>(91.5 / 27.2) | 44.6 / 20.7<br>(91.4 / 27.3) | 44.5 / 20.7<br>(91.4 / 27.3) |
| `mathri_atanpi_p0_x2` | [-π/2, π/2] | 58.4 / 6.2<br>(65.1 / 7.0) | 76.2 / 11.3<br>(109 / 20.8) | 76.2 / 11.3<br>(109 / 20.8) | 76.1 / 11.3<br>(109 / 20.8) |
| | All (log-uniform) | 34.9 / 9.9<br>(34.6 / 9.5) | 91.8 / 24.2<br>(112 / 26.6) | 91.6 / 24.3<br>(112 / 27.0) | 91.7 / 24.3<br>(112 / 26.9) |
| `mathri_atanpi_p0_x4` | [-π/2, π/2] | 81.7 / 6.9<br>(87.9 / 7.4) | 109 / 12.6<br>(144 / 20.0) | 109 / 12.6<br>(144 / 20.0) | 109 / 12.6<br>(144 / 20.0) |
| | All (log-uniform) | 63.3 / 7.5<br>(62.2 / 7.0) | 139 / 22.0<br>(163 / 24.9) | 139 / 22.2<br>(163 / 25.0) | 139 / 22.1<br>(162 / 24.9) |
| `mathri_atanpi_p0_x8` | [-π/2, π/2] | 88.4 / 7.1<br>(96.9 / 7.4) | 134 / 12.8<br>(188 / 18.2) | 134 / 12.8<br>(188 / 18.2) | 134 / 12.8<br>(188 / 18.2) |
| | All (log-uniform) | 91.5 / 7.7<br>(86.3 / 7.1) | 210 / 22.0<br>(251 / 26.0) | 210 / 22.1<br>(251 / 26.1) | 210 / 22.0<br>(251 / 26.0) |
| `mathri_atanpi_p4` | [-π/2, π/2] | 60.4 / 12.9<br>(—) | 76.3 / 11.4<br>(—) | 76.4 / 11.4<br>(—) | 76.3 / 11.4<br>(—) |
| | All (log-uniform) | 26.7 / 18.1<br>(—) | 44.6 / 21.2<br>(—) | 44.6 / 21.2<br>(—) | 44.6 / 21.2<br>(—) |
| `mathri_atanpi_p4_x2` | [-π/2, π/2] | 64.3 / 9.4<br>(—) | 76.1 / 11.3<br>(—) | 76.2 / 11.3<br>(—) | 76.3 / 11.3<br>(—) |
| | All (log-uniform) | 33.5 / 8.0<br>(—) | 91.8 / 24.3<br>(—) | 92.2 / 24.3<br>(—) | 91.8 / 24.3<br>(—) |
| `mathri_atanpi_p4_x4` | [-π/2, π/2] | 88.2 / 11.8<br>(—) | 109 / 12.7<br>(—) | 109 / 12.7<br>(—) | 109 / 12.7<br>(—) |
| | All (log-uniform) | 61.0 / 6.7<br>(—) | 139 / 22.1<br>(—) | 139 / 22.2<br>(—) | 138 / 22.2<br>(—) |
| `mathri_atanpi_p4_x8` | [-π/2, π/2] | 103 / 11.0<br>(—) | 135 / 12.8<br>(—) | 135 / 12.8<br>(—) | 134 / 12.7<br>(—) |
| | All (log-uniform) | 81.7 / 6.7<br>(—) | 210 / 22.0<br>(—) | 211 / 22.1<br>(—) | 210 / 22.1<br>(—) |
| `mathri_atanpi_p13` | [-π/2, π/2] | 53.3 / 10.1<br>(—) | 76.3 / 11.4<br>(—) | 76.3 / 11.4<br>(—) | 76.3 / 11.4<br>(—) |
| | All (log-uniform) | 26.6 / 17.9<br>(—) | 44.5 / 21.3<br>(—) | 44.6 / 21.2<br>(—) | 44.5 / 21.3<br>(—) |
| `mathri_atanpi_p13_x2` | [-π/2, π/2] | 57.6 / 7.7<br>(—) | 76.1 / 11.3<br>(—) | 76.2 / 11.3<br>(—) | 76.2 / 11.3<br>(—) |
| | All (log-uniform) | 33.0 / 7.9<br>(—) | 91.8 / 24.3<br>(—) | 92.1 / 24.3<br>(—) | 91.8 / 24.3<br>(—) |
| `mathri_atanpi_p13_x4` | [-π/2, π/2] | 85.5 / 8.7<br>(—) | 109 / 12.7<br>(—) | 109 / 12.7<br>(—) | 109 / 12.7<br>(—) |
| | All (log-uniform) | 57.7 / 6.0<br>(—) | 138 / 22.1<br>(—) | 139 / 22.0<br>(—) | 139 / 22.2<br>(—) |
| `mathri_atanpi_p13_x8` | [-π/2, π/2] | 99.7 / 10.0<br>(—) | 135 / 12.8<br>(—) | 135 / 12.8<br>(—) | 135 / 12.8<br>(—) |
| | All (log-uniform) | 78.0 / 6.4<br>(—) | 210 / 22.0<br>(—) | 211 / 22.1<br>(—) | 211 / 22.1<br>(—) |
| `mathri_atanpi_p27` | [-π/2, π/2] | 56.2 / 7.2<br>(—) | 76.4 / 11.4<br>(—) | 76.5 / 11.4<br>(—) | 76.5 / 11.4<br>(—) |
| | All (log-uniform) | 29.6 / 17.5<br>(—) | 44.8 / 21.0<br>(—) | 44.7 / 20.9<br>(—) | 44.7 / 20.9<br>(—) |
| `mathri_atanpi_p27_x2` | [-π/2, π/2] | 49.6 / 4.5<br>(—) | 76.3 / 11.3<br>(—) | 76.2 / 11.3<br>(—) | 76.2 / 11.3<br>(—) |
| | All (log-uniform) | 33.0 / 9.4<br>(—) | 92.5 / 24.3<br>(—) | 92.0 / 24.3<br>(—) | 91.8 / 24.3<br>(—) |
| `mathri_atanpi_p27_x4` | [-π/2, π/2] | 72.9 / 5.2<br>(—) | 109 / 12.5<br>(—) | 109 / 12.5<br>(—) | 109 / 12.7<br>(—) |
| | All (log-uniform) | 59.5 / 6.6<br>(—) | 139 / 22.3<br>(—) | 139 / 22.2<br>(—) | 140 / 22.6<br>(—) |
| `mathri_atanpi_p27_x8` | [-π/2, π/2] | 84.6 / 6.0<br>(—) | 135 / 12.8<br>(—) | 134 / 12.8<br>(—) | 135 / 12.8<br>(—) |
| | All (log-uniform) | 81.8 / 6.6<br>(—) | 210 / 22.0<br>(—) | 210 / 22.0<br>(—) | 211 / 22.0<br>(—) |
| `mathri_atanpi_p28` | [-π/2, π/2] | 51.8 / 8.7<br>(—) | 76.2 / 11.4<br>(—) | 76.2 / 11.4<br>(—) | 76.3 / 11.4<br>(—) |
| | All (log-uniform) | 26.7 / 18.3<br>(—) | 44.8 / 20.4<br>(—) | 44.8 / 20.4<br>(—) | 44.7 / 20.4<br>(—) |
| `mathri_atanpi_p28_x2` | [-π/2, π/2] | 55.6 / 7.0<br>(—) | 76.3 / 11.3<br>(—) | 76.2 / 11.3<br>(—) | 76.2 / 11.3<br>(—) |
| | All (log-uniform) | 33.0 / 7.8<br>(—) | 91.6 / 24.3<br>(—) | 92.2 / 24.2<br>(—) | 92.0 / 24.2<br>(—) |
| `mathri_atanpi_p28_x4` | [-π/2, π/2] | 80.2 / 7.7<br>(—) | 109 / 12.6<br>(—) | 109 / 12.6<br>(—) | 109 / 12.6<br>(—) |
| | All (log-uniform) | 56.9 / 5.7<br>(—) | 139 / 22.1<br>(—) | 139 / 22.2<br>(—) | 139 / 22.1<br>(—) |
| `mathri_atanpi_p28_x8` | [-π/2, π/2] | 88.9 / 7.5<br>(—) | 135 / 12.9<br>(—) | 134 / 12.8<br>(—) | 134 / 12.8<br>(—) |
| | All (log-uniform) | 72.1 / 5.7<br>(—) | 211 / 22.1<br>(—) | 210 / 22.1<br>(—) | 211 / 22.1<br>(—) |
| `mathri_atanpi_in` | [-π/2, π/2] | 61.3 / 14.7<br>(152 / 38.0) | 146 / 145<br>(125 / 29.7) | 146 / 145<br>(125 / 29.7) | 146 / 145<br>(125 / 29.8) |
| | All (log-uniform) | 46.1 / 22.4<br>(65.9 / 40.2) | 129 / 128<br>(65.2 / 40.8) | 129 / 128<br>(65.2 / 40.8) | 129 / 128<br>(65.3 / 40.9) |
| `mathri_atanpi_in_x2` | [-π/2, π/2] | 63.1 / 13.2<br>(157 / 40.5) | 166 / 84.6<br>(119 / 26.7) | 166 / 84.5<br>(119 / 26.7) | 166 / 84.6<br>(119 / 26.7) |
| | All (log-uniform) | 54.8 / 19.6<br>(114 / 44.0) | 147 / 74.5<br>(116 / 44.4) | 147 / 74.6<br>(115 / 44.6) | 147 / 74.6<br>(116 / 44.5) |
| `mathri_atanpi_in_x4` | [-π/2, π/2] | 89.3 / 13.2<br>(215 / 39.7) | 186 / 47.9<br>(162 / 25.5) | 186 / 48.0<br>(162 / 25.5) | 186 / 48.0<br>(162 / 25.4) |
| | All (log-uniform) | 90.6 / 15.2<br>(225 / 49.0) | 181 / 45.7<br>(242 / 53.3) | 182 / 45.7<br>(242 / 53.3) | 181 / 45.8<br>(242 / 53.3) |
| `mathri_atanpi_in_x8` | [-π/2, π/2] | 121 / 13.7<br>(316 / 37.5) | 234 / 29.7<br>(210 / 22.9) | 234 / 29.7<br>(210 / 22.9) | 233 / 29.8<br>(210 / 22.8) |
| | All (log-uniform) | 155 / 16.5<br>(405 / 49.1) | 252 / 31.6<br>(442 / 53.9) | 252 / 31.5<br>(442 / 53.9) | 251 / 31.5<br>(443 / 53.9) |

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.py` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `atanpi` | 35.6 / 32.7 | 35.7 / 16.3 | 17.0 / 5.7 |

The SPMD versions of `_cr` with FMA run the new program as well.

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0`, before | 16.4 / 4.79 | 28.9 / 6.57 | 31.7 / 3.81 | 54.1 / 3.47 |
| `_p0` | 15.4 / 3.05 | 14.7 / 1.79 | 14.9 / 1.08 | 20.0 / 0.83 |
| `_p28`, before | 16.9 / 3.88 | 17.7 / 2.67 | 18.9 / 1.39 | 25.8 / 1.23 |
| `_p27` | 15.6 / 3.22 | 15.3 / 1.64 | 16.6 / 0.94 | 20.4 / 0.70 |
| `_in`, before | 37.0 / 18.40 | 41.8 / 12.78 | 44.0 / 7.99 | 76.9 / 7.09 |
| `_in` | 17.0 / 7.07 | 18.4 / 4.31 | 20.6 / 2.59 | 29.1 / 2.11 |

The programs without FMA beside those before them, on the same machine, `-march=x86-64-v2` (SSE4.1, the minimum of 24 runs), nanoseconds, latency / throughput per element:

| Function | scalar | `_x2` |
|---|---|---|
| `_p0`, before | 25.7 / 8.25 | 32.0 / 9.30 |
| `_p13`, before | 18.8 / 6.60 | 20.4 / 4.53 |
| `_p28`, before | 16.2 / 4.81 | 17.6 / 3.71 |
| `_p0` | 17.2 / 3.92 | 18.1 / 3.12 |

## `mathri_atanpi_p0`

`mathri_atanpi_p0` is one table step in plain binary64, on the table of `mathri_atanpi_cr`'s first stage (`Th + Tl ≈ arctan(t)/π`), with `K = RN(1/π)`. Every operation it needs is on the way: no input takes another program, which in SPMD code would run once per lane.

With FMA (`Mathri/Atanpi/F64/P0/ZFn.lean`, `ZGen.lean`), on `2^-80 ≤ a = |x| < 2^54`:

    below the table:  fma(a, K, fma(a·S, P(S), a·Kl)),   S = a·a
    a < 255:          z = (a - t)/fma(a, t, 1),  Th[j] + fma(z, Q(z²), Tl[j])
    a ≥ 255:          z = -1/a,                  1/2 + z·Q(z²)
    a < 2^-80:  x/RN(π);   a ≥ 2^54, ±∞:  ±1/2;   NaN

`z` is at most `2^-6.9·arctan a`, so only the last rounding counts and the result is faithful (`ap64W_ok`, `ap64U_ok` in `P0/ZKerF.lean`, no axiom). The scalar program branches for the first range (`p0`); the SPMD one chooses the three by selects and divides once (`p0V`).

Without FMA (`Mathri/Atanpi/F64/P0/NoFma/AtanFn.lean`, `AtanKer.lean`), on `2^-60 ≤ a < 2^54`, one path with selects for scalar and SPMD code:

    t the point of the table next to a, t = 254 (its last) from 255 on, t = 0 below the table
    z = (a - t)/(a·t + 1)
    y = h + (l + z·(k + z²·(C3 + z²·C5 + z⁴·C7)))

On the table `h + l` is its entry and `k = K`. Below it `k = 1/π - Kn`, `Kn` the 27 leading bits of `1/π`, and `h = ah·Kn`, `l = (a - ah)·Kn`, `ah` the 26 leading bits of `a`: the head product is exact, and `y` is rounded once. The theorem is `Mathri.Atanpi.atanN_ok`. It replaces the FMA-free `_p13` and `_p28` too.

## `mathri_atanpi_p27`

Within 2<sup>27</sup> ulp, with FMA: one division, one polynomial and no table (`Mathri/Atanpi/F64/P27/Fold.lean`, `Gen.lean`), on `2^-60 ≤ a < 2^54`:

    a ≤ 1:  z = a,     C = 0
    a > 1:  z = -1/a,  C = 1/2
    fma(z, F(z²), C)

`-1/a` is computed for every `a` and then chosen or not, so the division does not wait for the comparison. `_p0` in scalar code is as fast on the inputs of the tables but not where `a` is as often below its table as on it: there its branch is mispredicted, and `_p27` has none.

`F` is the polynomial of `atan_p27` with `1/π` in the coefficients, written by [`tools/gen_asinpi64_poly.py`](../tools/gen_asinpi64_poly.py) (`foldK_ok`, no axiom). The `_p4`, `_p13` and `_p28` with FMA before it, `atan`'s cores times `RN(1/π)` (`Mathri/Atanpi/F64/PnFn.lean`, `PnMul.lean`, `tools/gen_atanpi64_pn.py`), are work versions: `_p0` is faster than the first two in every cell.

## `mathri_atanpi_cr`

`mathri_atanpi_cr` (`Mathri/Atanpi/F64/CR/Fn.lean`) is correctly rounded under the axiom `Mathri.TMD.atanpi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 119`):

    |x| < 2^-27:          x/π by a double-double and Ziv's test on 2^-1018 ≤ |x| < 2^-32,
                          else the accurate path (cold function atanpi_accurate)
    2^-27 ≤ |x| < 2^54:   (p, s) = ap64MulZ(K'(a)), K' the fast pair of atan_cr;
                          ±RN(p + s) when p + (s ∓ p·2^-62) agree, else the accurate path
    |x| ≥ 2^54, ±∞:       ±1/2
    NaN:                  NaN

The fast pair `(H, L)` of `atan_cr` (`Mathri.Atan.a64AtanF`, within `37·2^-69` of `arctan a`) is first made canonical (`a64F2S`), then multiplied by `1/π` (`ap64MulS`); `Mathri.Atanpi.mulZ_ziv` (`Mathri/Atanpi/F64/MulZ.lean`) bounds the pair within `37·2^-68` of `atanpi a`, and Ziv's test at `2^-62` (`Mathri.Atanpi.ziv62`) then gives `RN(atanpi a)`.

The scalar program with FMA runs the first stage of `atan_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) before these, on `2^-27 ≤ |x| < 255`, with `1/π` folded into the table and the coefficients. Only the quotient still needs a product by `1/π ≈ K + Kl`:

    ph = zh·K,  pl = fma(zh, K, -ph),  (s, e) = Fast2Sum(Th[j], ph)
    L = fma(zh·S, P(S), fma(R·K, res, fma(zh, Kl, Tl[j]) + pl)) + e

The error bounds and the constants of the test are `atan`'s, and so is the share of the inputs that fail it (0.012%). [`tools/gen_atanpi64_z.py`](../tools/gen_atanpi64_z.py) writes the table, which Lean checks against `atan`'s times a rational within `2^-128` of `1/π` (`Mathri/Atanpi/F64/CR/ZTab.lean`). The theorem is `Mathri.Atanpi.F64.CR.ZGen.cr`. The SPMD versions run the same program; the lanes outside its range run the program above together, as a vector function out of line (`Mathri.Emit.Vec.vecRest`), not one by one.

Nearly half of the binary64 numbers are tiny, and in SPMD code the accurate path is called lane by lane. So for `2^-1018 ≤ |x| < 2^-32` `x/π` comes first (`Mathri/Atanpi/F64/TnFn.lean`, `TnSpec.lean`), in the branch of the tiny inputs alone:

    X = x·2^K, 1 ≤ |X| < 2, by the word;   h = RN(X·K0),  l = (X·K0 - h) + X·K1,   K0 + K1 ≈ 1/π
    RN(h + l) by Ziv's test, else the accurate path;   times 2^-K by the word

`atanpi x` is `x/π` within `2^-65`, relatively. Nothing underflows, as `X` is near 1, and the last step is exact, as the results are normal. `asinpi_cr` runs the same steps, and so do the FMA-free programs, with an exact product by splitting. The interval versions with FMA take the neighbour test for Ziv's (`Mathri.Atanpi.tnSlowF`). On tiny inputs SPMD code takes a third of its former time or less.

The accurate path (`Mathri/Atanpi/F64/LinAcc.lean`, a straight-line word program) has two parts:

- From `2^-60`: `atan`'s accurate value `V` (within `2^-138·arctan|x|·2^190 + 10`), times `IP = ⌊2^192/π⌋` and shifted, gives `N` within `2^-124` relative of `atanpi|x|·2^224`. `c64Bits` rounds it to nearest (`Mathri.Atanpi.pi_out_round`, `Mathri/Atanpi/F64/AccSpec.lean`), inside the axiom's `2^-119`.
- Below `2^-60` (`Mathri/Atanpi/F64/LinTiny.lean`, `TinySpec.lean`): `atanpi x` is within `2^-121` relative of `x/π`. The program computes the index of the cell of the 54-bit grid (binary64 numbers and midpoints, `Mathri.F64.g54`) that holds `K·IP`, `K` the integer significand of `x`. `x/π` lies strictly inside that cell, and so, by the axiom, does `atanpi x`; the word of the cell's rounding is the result (`Mathri.Atanpi.tiny_rn`). This covers the subnormal results, and sets the underflow flag.

## Directed rounding modes

With FMA, `atanpi` runs another program in the caller's mode for every finite `x` ([`Mathri/Atanpi/F64/AnyMode/`](../Mathri/Atanpi/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)): the double-double that [`atan`](atan.md#directed-rounding-modes) has there, times `1/π`. The `pN` return the faithful product, `cr` the rounded one from 2<sup>-1019</sup> on if its test decides, which fails on about 0.4% of the inputs. These and the other `x` take the end of the interval version that the mode selects, in round-to-nearest.

Without FMA, outside round-to-nearest, `atanpi` runs in the caller's mode ([`Mathri/Atanpi/F64/AnyMode/NoFma/`](../Mathri/Atanpi/F64/AnyMode/NoFma/)): the FMA-free double-double of [`atan`](atan.md#directed-rounding-modes) times `1/π`, within 122·2<sup>-69</sup> of the result. The `pN` return the faithful product, `cr` first tries its rounding test, and `_in` takes its ends from it, and its integer accurate path where that does not decide.

## `mathri_atanpi_in`

With FMA the fast path (`Mathri/Atanpi/F64/IN/Quick.lean`, `ZGen.lean`) is the first stage of `mathri_atanpi_cr`, `s + L`, and one test, on `2^-122 ≤ |x| < 2^54/π`. From `|x| = 255` on, beyond the table, it takes the same steps on `-1/|x|` over `1/2` (`ap64KY`, `ZWideFn.lean`, `ZWideSpec.lean`), chosen by selects. With `w` a little less than half an ulp of `s`, `lo = s + (L - w)` and `hi = s + (L + w)`: when they are neighbours in one binade, `atanpi x` is strictly between them (`Mathri/F64/NbrS.lean`). From `2^54/π` on the ends are `[1/2 - 2^-54, 1/2]` (`Const.lean`, `ConstSpec.lean`). About 0.1% of the inputs fail the test and take the program below, called cold, which alone needs the axiom and is the one without FMA. An `x` below `2^-122` tries [`x/π`](#mathri_atanpi_cr) before it.


`mathri_atanpi_in` (`Mathri/Atanpi/F64/IN/Fn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.atanpi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-118·|atanpi x|`). In the directed modes `mathri_atanpi_cr` returns the end the mode selects (the `dirs64` entry `"atanpi"`).

    0 < |x| < 4·2^-1074:  [+0, 2^-1074] or [-2^-1074, -0];  ±0: [x, x]
    4·2^-1074 ≤ |x| < 2^-27:  the truncating accurate path (atanpi_accurate_in), ends from c and bits(c)
    |x| = 1:              [±1/4, ±1/4]
    2^-27 ≤ |x| < 2^54:   atan_in's selection on the pair of cr (l64InFast_encl), else the accurate path
    |x| ≥ 2^54:           [1/2 - 2^-54, 1/2], negated for x < 0;  ±∞: [±1/2, ±1/2]

The accurate path is `cr`'s with truncating outputs: `Mathri.Log2.gOutZ` on `N` (`Mathri.Atanpi.pi_out_trunc`), and the cell index rounded down on the tiny path (`Mathri.Atanpi.tiny_in`). Strictness (`Mathri.Atanpi.atanpi_strict`, `Mathri/Atanpi/F64/IN/Ends.lean`) comes from the axiom below `2^60` and, above, from `atanpi x` lying strictly between `1/2 - 2^-54` and `1/2`.
