# `mathri_acospif_*`: binary32 `acospi`

`acospi(x) = arccos(x)/π` (C23 7.12.4.7, F.10.1.7): `±0` give `1/2`, `1` gives `+0`, `-1` gives `1`, every other input outside `[-1, 1]`, `±∞` and NaN give NaN (invalid).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| LLVM-libc `acospif` | [-1, 1] | 63.3 / 25.7 | 62.7 / 26.1 | 62.7 / 26.1 | 62.7 / 26.1 |
| | All (log-uniform) | 39.3 / 10.8 | 39.3 / 11.3 | 39.3 / 11.3 | 39.3 / 11.3 |
| CORE-MATH `acospif` | [-1, 1] | 40.6 / 7.8 | 40.6 / 7.9 | 40.6 / 7.9 | 40.6 / 7.9 |
| | All (log-uniform) | 37.8 / 6.0 | 38.2 / 6.8 | 38.2 / 6.8 | 38.3 / 6.8 |
| Metallic `acospif` | [-1, 1] | 41.9 / 8.5 | 42.0 / 8.5 | 42.0 / 8.5 | 42.0 / 8.5 |
| | All (log-uniform) | 38.1 / 6.8 | 38.2 / 6.8 | 38.1 / 6.8 | 38.0 / 6.8 |
| pxfm `f_acospif` | [-1, 1] | 44.6 / 8.0 | 44.6 / 8.0 | 44.6 / 8.0 | 44.6 / 8.0 |
| | All (log-uniform) | 39.6 / 9.7 | 39.6 / 9.7 | 39.6 / 9.6 | 39.6 / 9.7 |
| `mathri_acospif_cr` | [-1, 1] | 45.5 / 6.8<br>(105 / 11.4) | 105 / 11.7<br>(105 / 11.3) | 105 / 11.7<br>(105 / 11.3) | 105 / 11.7<br>(105 / 11.3) |
| | All (log-uniform) | 37.3 / 12.4<br>(41.7 / 12.7) | 40.3 / 15.2<br>(41.7 / 12.6) | 40.2 / 15.2<br>(41.6 / 12.6) | 40.2 / 15.2<br>(41.7 / 12.6) |
| `mathri_acospif_cr_x4` | [-1, 1] | 126 / 9.4<br>(126 / 9.4) | 126 / 9.4<br>(126 / 9.4) | 126 / 9.4<br>(126 / 9.4) | 126 / 9.4<br>(126 / 9.4) |
| | All (log-uniform) | 100 / 10.1<br>(100 / 10.1) | 99.9 / 10.1<br>(99.9 / 10.1) | 100 / 10.1<br>(99.9 / 10.1) | 100 / 10.1<br>(100 / 10.1) |
| `mathri_acospif_cr_x8` | [-1, 1] | 152 / 9.0<br>(152 / 9.0) | 153 / 8.9<br>(152 / 8.9) | 153 / 9.0<br>(152 / 8.9) | 153 / 8.9<br>(152 / 8.9) |
| | All (log-uniform) | 143 / 9.3<br>(143 / 9.3) | 144 / 9.3<br>(143 / 9.3) | 144 / 9.3<br>(143 / 9.2) | 144 / 9.3<br>(143 / 9.3) |
| `mathri_acospif_cr_x16` | [-1, 1] | 178 / 8.4<br>(179 / 8.4) | 179 / 8.5<br>(179 / 8.4) | 179 / 8.4<br>(179 / 8.5) | 179 / 8.4<br>(179 / 8.4) |
| | All (log-uniform) | 185 / 9.4<br>(185 / 9.4) | 185 / 9.4<br>(185 / 9.4) | 185 / 9.4<br>(185 / 9.4) | 185 / 9.3<br>(185 / 9.3) |
| `mathri_acospif_p0` | [-1, 1] | 53.4 / 9.7<br>(59.1 / 12.5) | 105 / 13.0<br>(105 / 11.7) | 105 / 13.0<br>(105 / 11.7) | 105 / 13.0<br>(105 / 11.7) |
| | All (log-uniform) | 28.0 / 17.9<br>(24.0 / 6.9) | 39.7 / 17.0<br>(40.8 / 14.1) | 39.7 / 17.0<br>(40.8 / 14.1) | 39.7 / 17.0<br>(40.8 / 14.1) |
| `mathri_acospif_p0_x4` | [-1, 1] | 50.7 / 4.7<br>(68.9 / 7.9) | 126 / 9.4<br>(126 / 9.4) | 126 / 9.4<br>(126 / 9.4) | 126 / 9.4<br>(126 / 9.4) |
| | All (log-uniform) | 53.0 / 6.2<br>(50.2 / 5.8) | 99.8 / 10.2<br>(99.8 / 10.2) | 99.8 / 10.2<br>(100 / 10.2) | 100 / 10.2<br>(99.9 / 10.2) |
| `mathri_acospif_p0_x8` | [-1, 1] | 81.5 / 4.4<br>(119 / 7.9) | 169 / 9.5<br>(169 / 9.5) | 168 / 9.5<br>(169 / 9.5) | 169 / 9.5<br>(169 / 9.5) |
| | All (log-uniform) | 81.4 / 5.1<br>(103 / 7.2) | 161 / 9.8<br>(160 / 9.8) | 160 / 9.8<br>(160 / 9.8) | 160 / 9.8<br>(160 / 9.8) |
| `mathri_acospif_p0_x16` | [-1, 1] | 109 / 5.4<br>(167 / 8.7) | 195 / 8.7<br>(194 / 8.7) | 194 / 8.7<br>(193 / 8.7) | 192 / 8.7<br>(192 / 8.7) |
| | All (log-uniform) | 125 / 6.3<br>(152 / 7.8) | 200 / 9.5<br>(200 / 9.5) | 199 / 9.5<br>(200 / 9.5) | 200 / 9.5<br>(199 / 9.5) |
| `mathri_acospif_p0_v_x4` | [-1, 1] | —<br>(66.2 / 6.6) | —<br>(126 / 9.4) | —<br>(126 / 9.4) | —<br>(126 / 9.4) |
| | All (log-uniform) | —<br>(64.6 / 7.2) | —<br>(99.8 / 10.2) | —<br>(99.9 / 10.2) | —<br>(99.8 / 10.2) |
| `mathri_acospif_p0_v_x8` | [-1, 1] | —<br>(101 / 6.8) | —<br>(169 / 9.5) | —<br>(169 / 9.5) | —<br>(169 / 9.5) |
| | All (log-uniform) | —<br>(100 / 6.8) | —<br>(160 / 9.8) | —<br>(160 / 9.8) | —<br>(160 / 9.8) |
| `mathri_acospif_p0_v_x16` | [-1, 1] | —<br>(142 / 7.5) | —<br>(194 / 8.7) | —<br>(192 / 8.7) | —<br>(195 / 8.7) |
| | All (log-uniform) | —<br>(142 / 7.5) | —<br>(200 / 9.5) | —<br>(200 / 9.5) | —<br>(200 / 9.5) |
| `mathri_acospif_p3` | [-1, 1] | 33.1 / 6.6<br>(56.9 / 11.2) | 105 / 13.1<br>(105 / 11.7) | 105 / 13.1<br>(105 / 11.7) | 105 / 13.1<br>(105 / 11.7) |
| | All (log-uniform) | 10.9 / 9.3<br>(12.9 / 10.1) | 39.8 / 17.0<br>(40.8 / 14.2) | 39.7 / 17.0<br>(40.8 / 14.2) | 39.7 / 17.0<br>(40.8 / 14.2) |
| `mathri_acospif_p3_x4` | [-1, 1] | 33.2 / 2.0<br>(66.2 / 6.0) | 126 / 9.4<br>(127 / 9.5) | 126 / 9.4<br>(127 / 9.5) | 126 / 9.4<br>(127 / 9.5) |
| | All (log-uniform) | 41.5 / 5.4<br>(52.3 / 6.3) | 99.9 / 10.2<br>(100 / 10.2) | 99.8 / 10.2<br>(100 / 10.2) | 100 / 10.2<br>(100 / 10.2) |
| `mathri_acospif_p3_x8` | [-1, 1] | 53.6 / 1.9<br>(96.2 / 5.7) | 168 / 9.4<br>(169 / 9.5) | 168 / 9.4<br>(169 / 9.6) | 168 / 9.4<br>(169 / 9.5) |
| | All (log-uniform) | 61.7 / 2.9<br>(90.0 / 5.8) | 159 / 9.7<br>(160 / 9.8) | 159 / 9.7<br>(161 / 9.8) | 160 / 9.7<br>(160 / 9.8) |
| `mathri_acospif_p3_x16` | [-1, 1] | 57.0 / 1.8<br>(132 / 5.8) | 192 / 8.7<br>(195 / 8.7) | 194 / 8.7<br>(194 / 8.7) | 193 / 8.7<br>(193 / 8.7) |
| | All (log-uniform) | 64.2 / 2.1<br>(131 / 5.9) | 200 / 9.5<br>(200 / 9.5) | 199 / 9.5<br>(200 / 9.5) | 200 / 9.5<br>(200 / 9.5) |
| `mathri_acospif_p3_v_x4` | [-1, 1] | 35.2 / 1.9<br>(—) | 126 / 9.4<br>(—) | 126 / 9.4<br>(—) | 126 / 9.4<br>(—) |
| | All (log-uniform) | 35.2 / 1.9<br>(—) | 99.9 / 10.2<br>(—) | 99.8 / 10.2<br>(—) | 99.8 / 10.2<br>(—) |
| `mathri_acospif_p3_v_x8` | [-1, 1] | 57.3 / 1.9<br>(—) | 168 / 9.4<br>(—) | 168 / 9.4<br>(—) | 168 / 9.4<br>(—) |
| | All (log-uniform) | 57.3 / 1.9<br>(—) | 160 / 9.7<br>(—) | 160 / 9.7<br>(—) | 160 / 9.7<br>(—) |
| `mathri_acospif_p3_v_x16` | [-1, 1] | 65.2 / 1.8<br>(—) | 194 / 8.7<br>(—) | 193 / 8.7<br>(—) | 193 / 8.7<br>(—) |
| | All (log-uniform) | 65.4 / 1.8<br>(—) | 200 / 9.5<br>(—) | 199 / 9.5<br>(—) | 200 / 9.5<br>(—) |
| `mathri_acospif_in` | [-1, 1] | 59.2 / 10.4<br>(73.4 / 18.4) | 122 / 15.8<br>(122 / 15.8) | 122 / 15.8<br>(122 / 15.9) | 122 / 15.8<br>(122 / 15.9) |
| | All (log-uniform) | 29.6 / 10.8<br>(34.0 / 11.7) | 56.4 / 18.9<br>(56.5 / 18.1) | 56.2 / 18.9<br>(56.5 / 18.1) | 56.4 / 18.9<br>(56.5 / 18.1) |
| `mathri_acospif_in_x4` | [-1, 1] | 82.0 / 10.7<br>(79.8 / 11.8) | 152 / 15.3<br>(153 / 15.4) | 152 / 15.3<br>(153 / 15.4) | 152 / 15.3<br>(153 / 15.4) |
| | All (log-uniform) | 58.9 / 9.3<br>(66.9 / 10.7) | 125 / 17.5<br>(126 / 16.3) | 125 / 17.5<br>(126 / 16.3) | 126 / 17.6<br>(126 / 16.3) |
| `mathri_acospif_in_x8` | [-1, 1] | 122 / 10.4<br>(128 / 11.7) | 189 / 15.7<br>(189 / 15.6) | 189 / 15.7<br>(190 / 15.6) | 189 / 15.7<br>(190 / 15.6) |
| | All (log-uniform) | 97.7 / 8.3<br>(122 / 11.5) | 177 / 17.4<br>(177 / 16.4) | 177 / 17.4<br>(177 / 16.6) | 176 / 17.4<br>(177 / 16.5) |
| `mathri_acospif_in_x16` | [-1, 1] | 188 / 10.1<br>(203 / 12.2) | 252 / 15.6<br>(254 / 15.6) | 252 / 15.5<br>(254 / 15.6) | 252 / 15.5<br>(254 / 15.7) |
| | All (log-uniform) | 167 / 9.0<br>(213 / 12.2) | 283 / 17.4<br>(270 / 16.6) | 284 / 17.3<br>(271 / 16.5) | 284 / 17.4<br>(270 / 16.5) |

The M4 rows of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions, the other rounding modes and the build without FMA still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `acospif` | 25.8 / 6.0 | 63.8 / 14.5 | 27.0 / 7.7 |

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x4` | `_x8` | `_x16` |
|---|---|---|---|---|
| `_p7`, before | 12.8 / 2.87 | 13.9 / 0.86 | 13.9 / 0.49 | 18.8 / 0.39 |
| `_p3`, before | 13.4 / 2.98 | 13.8 / 1.00 | 13.9 / 0.57 | 18.8 / 0.43 |
| `_p3` | 9.5 / 2.45 | 10.1 / 0.65 | 10.9 / 0.40 | 13.7 / 0.31 |
| `_p0`, before (`_cr`) | as `_cr` | 37.9 / 2.84 | 55.0 / 2.68 | 72.2 / 2.61 |
| `_p0` | as `_cr` | 14.8 / 0.98 | 20.8 / 0.86 | 29.9 / 0.86 |
| `_in`, before | 35.2 / 10.45 | 42.0 / 3.50 | 60.3 / 3.02 | 78.1 / 2.88 |
| `_in` | 16.5 / 5.22 | 23.6 / 3.00 | 30.8 / 2.24 | 45.0 / 2.05 |

The programs without FMA beside those before them, on the same machine, `-march=x86-64-v2` (SSE4.1, the minimum of 24 runs), nanoseconds, latency / throughput per element:

| Function | scalar | `_x4` |
|---|---|---|
| `_p3` | 17.6 / 4.85 | 21.6 / 2.93 |
| `_p0`, before (`_cr`) | 31.5 / 6.16 | 38.8 / 5.07 |
| `_p0` | 16.4 / 5.19 | 20.3 / 2.92 |
| `_in`, before | 35.0 / 10.21 | 42.5 / 5.75 |
| `_in` | 20.0 / 9.23 | 26.9 / 5.04 |

## The program

`mathri_acospif_cr` (`Mathri/Atanpi/F32/CR/AcosFn.lean`) works in binary64 and rounds once to binary32, every operation in the caller's rounding mode:

    if 2^-25 ≤ |x| < 1                    (bits(x) & 0x7fffffff) - 0x33000000 < 0x0c800000, unsigned
      y = acosK(x) · RN(1/π)              acosK: mathri_acosf_cr's kernel without FMA
      return exception(x) or round(y)     3 exceptions, found by a perfect hash
    |x| < 2^-25:  round(1/2) for ±0, round(1/2 - 2^-28) for x > 0, round(1/2 + 2^-27) for x < 0
    x = ±1:       round(0) = +0 for 1, round(1) = 1 for -1
    else:         NaN, raising invalid

`acosK` is the FMA-free `CellPoly` kernel of `mathri_acosf_cr` ([atanf.md](atanf.md)): `t = √(1 - x²)/|x|`, `arctan t` from a table and a polynomial, and for `x < 0` the table `Tn[i] = RN(π - atan C[i])` with the sign of the reduced part flipped, within `2^-49` relative of `arccos x` on `0 < |x| < 1` (`Mathri.Atan.acosKer_acc`). With `RN(1/π)` (within `2^-55` of `1/π`) and one rounding of the product, normal since `arccos x ≥ 2^-150` below `1 - 2^-24`, the result is within `10·2^-52·acospi x` (`Mathri.Atanpi.aqpKer_acc`, `Mathri/Atanpi/F32/CR/AcosKer.lean`).

Below `2^-25`, `acospi x = 1/2 - arcsin(x)/π` lies within `2^-26` of `1/2` (`|arcsin x| < 1.5·2^-25`, `Mathri.Real.arcsin_taylor3`): for `x > 0` in the cell `(1/2 - 2^-26, 1/2)` of the 25-bit grid, for `x < 0` in `(1/2, 1/2 + 2^-25)`, and `1/2 - 2^-28`, `1/2 + 2^-27` lie in the same cells (`aqp_tiny`).

The program above has no FMA: it is the FMA-free `cr`, and with FMA the SPMD one (the scalar one tries a table of cells first). Every name without a `_pN` program below runs `cr` (`Mathri.Registry.acospif`).

## The `_pN` programs

With FMA `mathri_acospif_p3` (`Mathri/Atanpi/F32/ArcFn.lean`, `ArcInst.lean`) serves scalar and SPMD code from `_p3` on. It works in binary32 on every `a = |x| ≤ 1`, chooses the two arcs by selects and has `1/π` in the coefficients; scalar code has a branch for a tiny `x`, SPMD code (`…V`) a select:

    a < 1/2:  w = a·a,        m = -x,  C = 1/2
    a ≥ 1/2:  w = 1/2 - a/2,  m = ∓√(2 - 2a),  C = 1 for x < 0, 0 for x > 0
    fma(m, G(w), C)

`G ≈ arcsin(√w)/(π·√w)` has degree 4 ([`tools/gen_asinpif_poly.py`](../tools/gen_asinpif_poly.py) writes it with the check of its distance from the polynomial of `asin_p0`). In units of `2^-24` the value before the last rounding is within `1.7·|m|`, which is below 8 ulp of the result with that rounding (`Mathri/Atanpi/F32/ArcSpec.lean`). Over every input the largest difference from `_cr` is 4 ulp.

`mathri_acospif_p0` (`Mathri/Atanpi/F32/P0/Cast.lean`) is the binary64 `mathri_acospi_p26` ([acospi.md](acospi.md)) at the binary32 input, rounded: 2<sup>26</sup> ulp of binary64 is less than half an ulp of binary32, so it is faithful. It serves the SPMD versions of `_p0` to `_p2`; in scalar code `_cr` is as fast.

Neither uses an axiom. Outside round-to-nearest they run `mathri_acospif_cr` (`MATHRI_RM_ALT`, `Mathri/Atanpi/F32/CrAlt.lean`), faithful in every mode, and so do the tiers without FMA:

| name | kernel | proved | FMA |
|---|---|---|---|
| `mathri_acospif_p3` | the FMA-free `mathri_acosf_p0` kernel in binary64, rounded to binary32, times `RN(1/π)` (`Mathri/Atanpi/F32/P3/NoFma.lean`, `NoFmaShell.lean`) | 3 | no |
| `mathri_acospif_p0` | the FMA-free binary64 `mathri_acospi_p27` ([acospi.md](acospi.md)), rounded to binary32; in scalar code with a branch for `|x| < 2^-12`, `1/2 - x·RN(1/π)` (`Mathri/Atanpi/F32/P0/NoFma.lean`, `CastTiny.lean`) | 0 | no |

## Correct rounding in every mode

`acospi` is not odd, so the scheme of [atanpif.md](atanpif.md) runs on signed words (`Mathri.Atanpi.F32.CR.Pos`): the axiom `Mathri.TMD.acospif_cell` (`Mathri/Atanpi/F32/CR/AcosTMD.lean`) says that for every binary32 `x` with `2^-25 ≤ |x| < 1`, `acospi x` is at least `2^-48·acospi x` away from the 25-bit grid, but for 76 listed `x`, for which it gives the cell of the grid that holds `acospi x`. The kernel's `10·2^-52` is below `2^-48`, so its result lies in the cell of `acospi x` and rounds as `acospi x` in every mode. The listed inputs are hard inputs: the kernel's results on each, evaluated in the six modes (`Mathri/Atanpi/F32/CR/AcosRun/`), round as the cell, or the input is an exception whose binary64, the centre of the cell, does: 3 words (`Mathri/Atanpi/F32/CR/AcosData.lean`, `AcosGen.lean`, written by [`tools/gen_atanpif_cr.py`](../tools/gen_atanpif_cr.py)` acospif`). `Mathri.Atanpi.aqpFn_spec` (`Mathri/Atanpi/F32/CR/AcosSpec.lean`) gives the rounding of `acospi x` in every mode, and in round-to-nearest the family's promise `cr`.

The axiom was decided by [`tools/tmd_atanpif.c`](../tools/tmd_atanpif.c) over every word with `2^-25 ≤ |x| < 1`, both signs: CORE-MATH's correctly rounded binary64 `cr_acospi` filters the inputs far from the grid (in 2 s on 3 threads), MPFR decides the 150 others at 128 bits:

    CM=../core-math/src/binary64
    cc -O2 -DNT=3 -o tmd_atanpif tools/tmd_atanpif.c $CM/atanpi/atanpi.c $CM/asinpi/asinpi.c \
      $CM/acospi/acospi.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atanpif acospif 1 48 | diff - <(sed -n '/^-- BEGIN acospifCellNear/,/^-- END acospifCellNear/p' \
      Mathri/Atanpi/F32/CR/AcosTMD.lean)

## Rows

With FMA, `mathri_acospif_cr` in scalar code and in round-to-nearest runs the row program of `mathri_acosf_cr` ([atanf.md](atanf.md#rows)) on 2<sup>-6</sup> ≤ |x| < 1, with the 96 rows of `arcsin/π` (`Mathri/Atanpi/F32/CR/ArcRow/`): one square root and one polynomial of degree 5. The program above is its slow path, called for the other inputs and in the other rounding modes, and what the SPMD versions and the build without FMA run. The axiom is the same, `Mathri.TMD.acospif_cell`: the rows are within its margin of 2<sup>-48</sup>, relatively. Checked against CORE-MATH on all 2<sup>32</sup> words in the four rounding modes: 0 wrong.

## Interval version

With FMA, in round-to-nearest, `mathri_acospif_in` (`Mathri/Atanpi/F32/IN/WideFn.lean`, `WideSpec.lean`, `RowInst.lean`) takes `y` in binary64 on `1.5·2^-24 ≤ |x| < 1`: from `2^-6` on the kernel of the rows ([Rows](#rows)), below it a polynomial of degree 3 in `x²`. With `w` a little less than half a binary32 unit of `y`, `[(float)(y - w), (float)(y + w)]` is the answer when its ends are neighbours in one binade (`Mathri/F32/Nbr.lean`), with no axiom. Below `1.5·2^-24` the ends are the constants `[1/2 - 2^-25, 1/2]` or `[1/2, 1/2 + 2^-24]`. The program below is the slow path, called cold, and runs in the other rounding modes, so the promise holds in every mode. Without FMA `y` is the FMA-free binary64 `mathri_acospi_p3` ([acospi.md](acospi.md)) at the binary32 input (`NoFma.lean`), with the same test and constants. Checked against it over every input in the four modes of the hardware.

The program before:

`mathri_acospif_in` returns a strict enclosure `[lo, hi]` of `acospi x` in every rounding mode (`AcospiSpec32In` in `Mathri/Atanpi/Spec.lean`; theorem `Mathri.Atanpi.aqpInFn_spec` in [`Mathri/Atanpi/F32/IN/AcosSpec.lean`](../Mathri/Atanpi/F32/IN/AcosSpec.lean), instance in [`Mathri/Atanpi/F32/IN/AcosGen.lean`](../Mathri/Atanpi/F32/IN/AcosGen.lean)), with no axiom beyond that of `mathri_acospif_cr` (`Mathri.TMD.acospif_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_acospif_cr`, or the binary64 that `acospif_cr` lists for an exception, with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. The rational checks of `acospif_cr` allow a kernel value on a cell end in some mode, which rounds right but is no strict enclosure: such hard inputs (`0x36fce5f1`, `0x3976b694` and `0xbad51373`) are extra exceptions of the interval version, with the centre of their cell. The shell ([`Mathri/Atanpi/F32/IN/Shell.lean`](../Mathri/Atanpi/F32/IN/Shell.lean)): `±0` give `[1/2, 1/2]`, `+1` `[+0, +0]` and `-1` `[1, 1]`; below 2<sup>-25</sup> the ends are those of `1/2 - 2^-28` or `1/2 + 2^-27` by the sign of `x`; NaN outside `[-1, 1]`.
