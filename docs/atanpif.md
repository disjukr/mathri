# `mathri_atanpif_*`: binary32 `atanpi`

`atanpi(x) = arctan(x)/π` (C23 7.12.4.11, F.10.1.11): `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `atanpif` | [-π/2, π/2] | 58.8 / 20.3 | 58.9 / 20.3 | 59.0 / 20.3 | 58.9 / 20.3 |
| | All (log-uniform) | 36.8 / 21.2 | 36.8 / 21.3 | 36.9 / 21.3 | 36.9 / 21.3 |
| Metallic `atanpif` | [-π/2, π/2] | 60.6 / 21.7 | 60.6 / 21.7 | 60.7 / 21.7 | 60.6 / 21.6 |
| | All (log-uniform) | 65.6 / 25.0 | 65.5 / 25.0 | 65.5 / 25.0 | 65.5 / 25.0 |
| pxfm `f_atanpif` | [-π/2, π/2] | 49.7 / 6.0 | 49.8 / 6.0 | 49.8 / 6.0 | 49.7 / 6.0 |
| | All (log-uniform) | 33.0 / 18.9 | 32.9 / 18.9 | 33.0 / 18.9 | 32.9 / 18.8 |
| `mathri_atanpif_cr` | [-π/2, π/2] | 50.2 / 6.8<br>(72.3 / 8.0) | 72.4 / 10.0<br>(72.3 / 8.0) | 72.4 / 10.0<br>(72.3 / 8.0) | 72.4 / 10.0<br>(72.3 / 8.0) |
| | All (log-uniform) | 63.6 / 20.9<br>(64.3 / 19.2) | 63.0 / 20.6<br>(64.4 / 19.2) | 63.3 / 20.5<br>(64.3 / 19.3) | 63.4 / 20.9<br>(64.2 / 19.2) |
| `mathri_atanpif_cr_x4` | [-π/2, π/2] | 89.8 / 6.9<br>(90.0 / 6.9) | 89.8 / 6.9<br>(89.9 / 6.9) | 89.9 / 6.9<br>(89.8 / 6.9) | 90.0 / 6.9<br>(89.9 / 6.9) |
| | All (log-uniform) | 107 / 13.4<br>(107 / 13.5) | 107 / 13.5<br>(107 / 13.5) | 107 / 13.5<br>(107 / 13.5) | 107 / 13.5<br>(107 / 13.4) |
| `mathri_atanpif_cr_x8` | [-π/2, π/2] | 119 / 6.6<br>(119 / 6.6) | 119 / 6.6<br>(119 / 6.6) | 118 / 6.6<br>(119 / 6.6) | 119 / 6.6<br>(119 / 6.6) |
| | All (log-uniform) | 142 / 10.3<br>(142 / 10.4) | 141 / 10.4<br>(143 / 10.4) | 141 / 10.4<br>(143 / 10.4) | 141 / 10.3<br>(143 / 10.5) |
| `mathri_atanpif_cr_x16` | [-π/2, π/2] | 140 / 6.5<br>(141 / 6.5) | 138 / 6.5<br>(141 / 6.6) | 140 / 6.6<br>(139 / 6.5) | 139 / 6.6<br>(140 / 6.5) |
| | All (log-uniform) | 161 / 8.0<br>(161 / 8.0) | 160 / 8.0<br>(160 / 8.0) | 160 / 8.0<br>(160 / 8.0) | 160 / 8.0<br>(160 / 8.0) |
| `mathri_atanpif_p0_x4` | [-π/2, π/2] | 64.7 / 5.0<br>(—) | 90.4 / 7.0<br>(—) | 90.2 / 7.0<br>(—) | 90.1 / 7.0<br>(—) |
| | All (log-uniform) | 64.8 / 5.0<br>(—) | 106 / 13.7<br>(—) | 106 / 13.6<br>(—) | 106 / 13.6<br>(—) |
| `mathri_atanpif_p0_x8` | [-π/2, π/2] | 89.4 / 4.8<br>(—) | 132 / 6.9<br>(—) | 132 / 6.9<br>(—) | 132 / 6.9<br>(—) |
| | All (log-uniform) | 89.3 / 4.8<br>(—) | 157 / 11.0<br>(—) | 157 / 11.0<br>(—) | 157 / 10.9<br>(—) |
| `mathri_atanpif_p0_x16` | [-π/2, π/2] | 113 / 4.4<br>(—) | 154 / 6.8<br>(—) | 153 / 6.8<br>(—) | 154 / 6.8<br>(—) |
| | All (log-uniform) | 113 / 4.5<br>(—) | 174 / 8.1<br>(—) | 174 / 8.1<br>(—) | 175 / 8.0<br>(—) |
| `mathri_atanpif_p3` | [-π/2, π/2] | 44.5 / 6.8<br>(—) | 72.4 / 12.0<br>(—) | 72.4 / 12.0<br>(—) | 72.4 / 12.0<br>(—) |
| | All (log-uniform) | 44.5 / 6.8<br>(—) | 62.3 / 22.5<br>(—) | 62.4 / 22.5<br>(—) | 62.3 / 22.5<br>(—) |
| `mathri_atanpif_p3_x4` | [-π/2, π/2] | 46.3 / 2.1<br>(—) | 90.1 / 7.0<br>(—) | 90.2 / 7.0<br>(—) | 90.1 / 7.0<br>(—) |
| | All (log-uniform) | 46.3 / 2.1<br>(—) | 106 / 13.7<br>(—) | 106 / 13.6<br>(—) | 106 / 13.7<br>(—) |
| `mathri_atanpif_p3_x8` | [-π/2, π/2] | 68.7 / 2.1<br>(—) | 133 / 6.8<br>(—) | 133 / 6.8<br>(—) | 133 / 6.8<br>(—) |
| | All (log-uniform) | 68.7 / 2.1<br>(—) | 156 / 10.8<br>(—) | 156 / 10.8<br>(—) | 156 / 10.8<br>(—) |
| `mathri_atanpif_p3_x16` | [-π/2, π/2] | 73.0 / 2.0<br>(—) | 154 / 6.9<br>(—) | 154 / 6.9<br>(—) | 154 / 6.9<br>(—) |
| | All (log-uniform) | 73.0 / 2.0<br>(—) | 174 / 8.1<br>(—) | 174 / 8.1<br>(—) | 174 / 8.0<br>(—) |
| `mathri_atanpif_p5` | [-π/2, π/2] | 38.3 / 5.5<br>(—) | 72.4 / 12.0<br>(—) | 72.4 / 12.0<br>(—) | 72.4 / 12.0<br>(—) |
| | All (log-uniform) | 33.0 / 18.6<br>(—) | 62.5 / 22.6<br>(—) | 62.4 / 22.5<br>(—) | 62.6 / 22.5<br>(—) |
| `mathri_atanpif_p5_x4` | [-π/2, π/2] | 38.5 / 1.9<br>(—) | 90.2 / 7.0<br>(—) | 90.0 / 7.0<br>(—) | 89.9 / 7.0<br>(—) |
| | All (log-uniform) | 51.0 / 6.8<br>(—) | 106 / 13.7<br>(—) | 106 / 13.6<br>(—) | 106 / 13.7<br>(—) |
| `mathri_atanpif_p5_x8` | [-π/2, π/2] | 60.5 / 1.9<br>(—) | 133 / 6.9<br>(—) | 133 / 6.9<br>(—) | 133 / 6.9<br>(—) |
| | All (log-uniform) | 79.1 / 4.6<br>(—) | 156 / 10.8<br>(—) | 156 / 10.9<br>(—) | 156 / 10.9<br>(—) |
| `mathri_atanpif_p5_x16` | [-π/2, π/2] | 64.1 / 1.9<br>(—) | 154 / 6.8<br>(—) | 154 / 6.8<br>(—) | 154 / 6.8<br>(—) |
| | All (log-uniform) | 80.7 / 3.2<br>(—) | 174 / 8.1<br>(—) | 175 / 8.1<br>(—) | 175 / 8.0<br>(—) |
| `mathri_atanpif_p5_v_x4` | [-π/2, π/2] | 44.0 / 1.9<br>(—) | 90.3 / 7.0<br>(—) | 90.0 / 7.0<br>(—) | 90.1 / 6.9<br>(—) |
| | All (log-uniform) | 44.0 / 1.9<br>(—) | 106 / 13.6<br>(—) | 106 / 13.7<br>(—) | 106 / 13.7<br>(—) |
| `mathri_atanpif_p5_v_x8` | [-π/2, π/2] | 66.0 / 1.9<br>(—) | 133 / 6.8<br>(—) | 133 / 6.8<br>(—) | 132 / 6.8<br>(—) |
| | All (log-uniform) | 66.0 / 1.9<br>(—) | 156 / 10.8<br>(—) | 157 / 10.8<br>(—) | 156 / 10.7<br>(—) |
| `mathri_atanpif_p5_v_x16` | [-π/2, π/2] | 68.7 / 1.8<br>(—) | 154 / 6.9<br>(—) | 154 / 6.9<br>(—) | 154 / 6.9<br>(—) |
| | All (log-uniform) | 68.7 / 1.8<br>(—) | 174 / 8.1<br>(—) | 174 / 8.1<br>(—) | 174 / 8.1<br>(—) |
| `mathri_atanpif_p13` | [-π/2, π/2] | 35.0 / 5.0<br>(60.1 / 7.8) | 72.4 / 12.0<br>(72.4 / 10.0) | 72.4 / 12.0<br>(72.4 / 10.0) | 72.4 / 12.0<br>(72.4 / 10.0) |
| | All (log-uniform) | 30.5 / 18.7<br>(33.1 / 19.9) | 62.5 / 22.5<br>(63.7 / 20.2) | 62.5 / 22.5<br>(63.5 / 20.1) | 62.5 / 22.5<br>(63.6 / 20.1) |
| `mathri_atanpif_p13_x4` | [-π/2, π/2] | 34.1 / 1.6<br>(66.4 / 4.6) | 90.2 / 7.0<br>(90.0 / 6.9) | 90.1 / 7.0<br>(90.0 / 7.0) | 90.1 / 7.0<br>(90.3 / 7.0) |
| | All (log-uniform) | 47.7 / 7.5<br>(57.8 / 7.0) | 106 / 13.6<br>(106 / 13.6) | 106 / 13.6<br>(106 / 13.7) | 106 / 13.6<br>(106 / 13.6) |
| `mathri_atanpif_p13_x8` | [-π/2, π/2] | 56.1 / 1.5<br>(92.7 / 4.5) | 133 / 6.8<br>(132 / 7.0) | 133 / 6.8<br>(132 / 7.0) | 133 / 6.8<br>(132 / 6.9) |
| | All (log-uniform) | 66.6 / 3.7<br>(90.0 / 5.4) | 156 / 10.8<br>(159 / 11.0) | 156 / 10.8<br>(159 / 11.0) | 157 / 10.8<br>(159 / 11.0) |
| `mathri_atanpif_p13_x16` | [-π/2, π/2] | 60.3 / 1.6<br>(103 / 4.2) | 154 / 6.7<br>(154 / 6.9) | 154 / 6.8<br>(154 / 6.9) | 154 / 6.8<br>(154 / 6.8) |
| | All (log-uniform) | 71.0 / 2.6<br>(107 / 4.5) | 174 / 8.0<br>(175 / 8.2) | 174 / 8.1<br>(175 / 8.2) | 175 / 8.1<br>(176 / 8.2) |
| `mathri_atanpif_p13_v_x4` | [-π/2, π/2] | 40.1 / 1.5<br>(—) | 90.2 / 7.0<br>(—) | 90.3 / 7.0<br>(—) | 90.3 / 7.0<br>(—) |
| | All (log-uniform) | 40.0 / 1.5<br>(—) | 106 / 13.6<br>(—) | 106 / 13.6<br>(—) | 106 / 13.7<br>(—) |
| `mathri_atanpif_p13_v_x8` | [-π/2, π/2] | 62.0 / 1.6<br>(—) | 133 / 6.8<br>(—) | 133 / 6.8<br>(—) | 133 / 6.8<br>(—) |
| | All (log-uniform) | 61.9 / 1.6<br>(—) | 156 / 10.8<br>(—) | 157 / 10.8<br>(—) | 156 / 10.8<br>(—) |
| `mathri_atanpif_p13_v_x16` | [-π/2, π/2] | 65.2 / 1.6<br>(—) | 154 / 6.8<br>(—) | 154 / 6.8<br>(—) | 154 / 6.8<br>(—) |
| | All (log-uniform) | 65.2 / 1.6<br>(—) | 174 / 8.1<br>(—) | 175 / 8.1<br>(—) | 174 / 8.1<br>(—) |
| `mathri_atanpif_in` | [-π/2, π/2] | 69.1 / 9.9<br>(87.1 / 9.5) | 89.8 / 13.0<br>(88.0 / 9.5) | 89.8 / 13.1<br>(88.0 / 9.4) | 89.8 / 13.0<br>(88.0 / 9.4) |
| | All (log-uniform) | 62.0 / 18.9<br>(79.3 / 20.3) | 81.0 / 24.0<br>(79.5 / 20.3) | 81.3 / 24.3<br>(79.4 / 20.4) | 81.0 / 24.3<br>(79.4 / 20.1) |
| `mathri_atanpif_in_x4` | [-π/2, π/2] | 62.3 / 6.0<br>(105 / 9.1) | 117 / 11.0<br>(104 / 9.1) | 117 / 11.0<br>(105 / 9.1) | 117 / 10.9<br>(104 / 9.1) |
| | All (log-uniform) | 70.5 / 8.8<br>(124 / 16.9) | 156 / 22.5<br>(122 / 16.9) | 156 / 22.5<br>(122 / 17.0) | 156 / 22.5<br>(121 / 16.9) |
| `mathri_atanpif_in_x8` | [-π/2, π/2] | 87.4 / 5.7<br>(135 / 8.7) | 152 / 11.4<br>(133 / 8.7) | 152 / 11.4<br>(133 / 8.7) | 152 / 11.4<br>(133 / 8.7) |
| | All (log-uniform) | 105 / 8.4<br>(157 / 13.7) | 210 / 23.8<br>(162 / 14.2) | 209 / 23.9<br>(161 / 14.3) | 210 / 23.7<br>(162 / 14.3) |
| `mathri_atanpif_in_x16` | [-π/2, π/2] | 106 / 5.4<br>(164 / 8.2) | 186 / 11.2<br>(166 / 8.2) | 185 / 11.2<br>(166 / 8.2) | 185 / 11.2<br>(166 / 8.2) |
| | All (log-uniform) | 151 / 8.6<br>(213 / 11.6) | 384 / 23.6<br>(211 / 11.5) | 383 / 23.3<br>(212 / 11.5) | 383 / 23.5<br>(211 / 11.5) |

The M4 rows of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions, the other rounding modes and the build without FMA still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `atanpif` | 22.4 / 5.8 | 40.2 / 7.6 | 31.5 / 9.0 |

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x4` | `_x8` | `_x16` |
|---|---|---|---|---|
| `_p14`, before | 11.7 / 2.31 | 12.9 / 0.70 | 12.9 / 0.41 | 17.4 / 0.31 |
| `_p13` | 10.3 / 1.96 | 12.0 / 0.56 | 12.1 / 0.33 | 15.2 / 0.26 |
| `_p5`, before | 12.8 / 2.93 | 14.3 / 0.85 | 14.5 / 0.49 | 18.8 / 0.37 |
| `_p5` | 11.2 / 2.40 | 13.1 / 0.68 | 13.1 / 0.39 | 16.8 / 0.31 |
| `_p3`, before | as `_cr` | 16.8 / 1.16 | 16.7 / 0.61 | 21.9 / 0.46 |
| `_p3` | as `_cr` | 14.0 / 0.77 | 14.1 / 0.44 | 17.5 / 0.35 |
| `_p0`, before (`_cr`) | as `_cr` | 26.6 / 1.75 | 37.3 / 1.24 | 43.9 / 1.22 |
| `_p0` | as `_cr` | 20.1 / 1.12 | 27.3 / 0.85 | 33.3 / 0.84 |
| `_in`, before | 24.2 / 6.31 | 30.6 / 2.46 | 42.0 / 1.81 | 49.5 / 1.40 |
| `_in` | 19.0 / 6.13 | 19.6 / 1.57 | 25.9 / 1.11 | 32.1 / 1.01 |

Outside the inputs of the tables the programs no longer call another program in each lane, and every SPMD version is as fast or faster on them. One cell is slower: `_in` in scalar code on `|x| ≤ 1000`, 20.9 / 5.49 before and 19.0 / 6.13 now.

## The program

`mathri_atanpif_cr` (`Mathri/Atanpi/F32/CR/Fn.lean`) runs the binary64 kernel of `mathri_atanf_cr` ([atanf.md](atanf.md)) on `|x|`, multiplies by `RN(1/π)`, puts the sign of `x` back and rounds once to binary32, every operation in the caller's rounding mode:

    if 0 < |x| < 2^25                     (bits(x) & 0x7fffffff) - 1 < 0x4bffffff, unsigned
      y = ±(atanK(|x|) · RN(1/π))        atanK: mathri_atanf_cr's kernel, within 2^-50 relative
      return exception(x) or round(y)     13 exceptions, found by a perfect hash
    x = ±0:   x
    |x| ≥ 2^25 finite:   round(±(1/2 - 2^-28))
    ±∞:   round(±1/2) = ±1/2
    NaN:  NaN

The product is within `6·2^-52·atanpi|x|` of `atanpi|x|` (`Mathri.Atanpi.atpAbs_acc`, `Mathri/Atanpi/F32/CR/Ker.lean`): `2^-50` from the kernel (`Mathri.Atan.acpKer_acc`; on the subnormals and the words below `0x39800000`, which the kernel's proof leaves out, the reduction is exact and the table entry `0`, `acpKer_tiny`), `2^-55` from `RN(1/π)`, and one rounding of the product, which is normal: `atanpi|x| ≥ 2^-150/π` keeps it above `2^-1022`.

From `2^25` on, `atanpi|x|` lies in `(1/2 - 2^-26, 1/2)`, the cell of the 25-bit grid just below `1/2` (`atanpiR_big`), and so does `1/2 - 2^-28`: it rounds as `atanpi x` in every mode.

The program above has no FMA: it is the FMA-free `cr`, and with FMA the SPMD one (the scalar one tries a table of cells first). Every name without a `_pN` program below runs `cr`. The scalar FMA-free `_p13` runs it as well, but on the Apple M4.

## The `_pN` programs

`mathri_atanpif_p13` and `_p5` with FMA, and `_p3` in SPMD code, take one division and no table in binary32, for every `a = |x|` (`Mathri/Atanpi/F32/FoldFn.lean`, `FoldSpec.lean`):

    a ≤ 1:  t = a,    m = t,   C = 0
    a > 1:  t = 1/a,  m = -t,  C = 1/2
    fma(m, G(t²), C)          with the sign of x

| name | degree of `G` | proved | largest difference from `_cr` over every input |
|---|---|---|---|
| `mathri_atanpif_p13` | 3 | 2<sup>13</sup> ulp | 3561 ulp |
| `mathri_atanpif_p5` | 6 | 2<sup>5</sup> ulp | 14 ulp |
| `mathri_atanpif_p3` | 8 | 2<sup>3</sup> ulp | 3 ulp |

`G ≈ arctan(√w)/(π·√w)` has `1/π` in the coefficients ([`tools/gen_asinpif_poly.py`](../tools/gen_asinpif_poly.py) writes it with the check of its error). In SPMD code every choice is a select (`…V`); scalar code has a branch for a tiny and one for a huge `a`. `1/a` is computed for every `a` and then chosen or not, so the division does not wait for the comparison.

`mathri_atanpif_p0` in SPMD code is the binary64 `mathri_atanpi_p27` ([atanpi.md](atanpi.md)) at the binary32 input, rounded (`Mathri/Atanpi/F32/P0/Cast.lean`, `CastInst.lean`): 2<sup>27</sup> ulp of binary64 is at most half an ulp of binary32, so it is faithful. In scalar code `_cr` is as fast, and `_p0` to `_p3` run it.

The FMA-free `mathri_atanpif_p13` (`Mathri/Atanpi/F32/P13/NoFma.lean`) is the kernel of the FMA-free `mathri_atanf_p13` in binary64, rounded to binary32, times `RN(1/π)` (`Mathri/Atanpi/F32/NoFmaShell.lean`, `Scale.lean`).

None of them uses an axiom. Outside round-to-nearest they run `mathri_atanpif_cr` (`MATHRI_RM_ALT`, `Mathri/Atanpi/F32/CrAlt.lean`), faithful in every mode.

## Correct rounding in every mode

The proof is the scheme of the binary32 `CellPoly` functions ([atanf.md](atanf.md)): the axiom `Mathri.TMD.atanpif_cell` (`Mathri/Atanpi/F32/CR/TMD.lean`) says that for every binary32 `0 < x < 2^25`, `x ≠ 1`, `atanpi x` is at least `2^-49·atanpi x` away from the 25-bit grid (the binary32 values and the midpoints between them), but for 142 listed `x`, for which it gives the cell of the grid that holds `atanpi x`. A binary64 within `2^-49` relative of `atanpi x` then lies in the same cell and rounds to binary32 as `atanpi x` in every mode (`Mathri.F32.isRound_of_cell_signed`). The listed inputs are hard inputs: the kernel's results on each, evaluated in the six modes (`Mathri/Atanpi/F32/CR/Run/`), round as the cell for each sign (`cpInCellMS`), or the signed input is an exception whose binary64, the centre of the cell, does: 11 signed words, and `±1` with `±1/4` (`Mathri/Atanpi/F32/CR/Data.lean`, `Gen.lean`, written by [`tools/gen_atanpif_cr.py`](../tools/gen_atanpif_cr.py)). `Mathri.Atanpi.atpFn_spec` (`Mathri/Atanpi/F32/CR/Spec.lean`) gives the rounding of `atanpi x` in every mode, and in round-to-nearest the family's promise `cr`.

The axiom was decided by [`tools/tmd_atanpif.c`](../tools/tmd_atanpif.c) over every word of `(0, 2^25)`: CORE-MATH's correctly rounded binary64 `cr_atanpi` filters the inputs far from the grid (in 4 s on 3 threads), MPFR decides the 338 others at 128 bits:

    CM=../core-math/src/binary64
    cc -O2 -DNT=3 -o tmd_atanpif tools/tmd_atanpif.c $CM/atanpi/atanpi.c $CM/asinpi/asinpi.c \
      $CM/acospi/acospi.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atanpif atanpif 1 49 | diff - <(sed -n '/^-- BEGIN atanpifCellNear/,/^-- END atanpifCellNear/p' \
      Mathri/Atanpi/F32/CR/TMD.lean)

## Rows

With FMA, `mathri_atanpif_cr` in scalar code and in round-to-nearest runs the row program of `mathri_atanf_cr` ([atanf.md](atanf.md#rows)) on 2<sup>-5</sup> ≤ |x| < 4, with the 112 rows of `arctan/π` (`Mathri/Atanpi/F32/CR/Row/`): one polynomial of degree 7 and one rounding. The program above is its slow path, called for the other inputs and in the other rounding modes, and what the SPMD versions and the build without FMA run. The axiom is the same, `Mathri.TMD.atanpif_cell`: the rows are within 2<sup>-49</sup> of `atanpi x` relatively. Checked against CORE-MATH on all 2<sup>32</sup> words in the four rounding modes: 0 wrong.

## Interval version

With FMA, in round-to-nearest, `mathri_atanpif_in` (`Mathri/Atanpi/F32/IN/WideFn.lean`, `WideSpec.lean`, `RowInst.lean`) takes `y` in binary64 on `2^-122 ≤ |x| < 2^25/π`, within `2^-48` of `atanpi x`: the table step of `mathri_atanpi_p0` ([atanpi.md](atanpi.md)) without the low words, with `t` at the last point of the table, 254, from 255 on. With `w` a little less than half a binary32 unit of `y`, `[(float)(y - w), (float)(y + w)]` is the answer when its ends are neighbours in one binade (`Mathri/F32/Nbr.lean`), with no axiom. From `2^25/π` on the ends are `[1/2 - 2^-25, 1/2]`. The rows of `_cr` would take less in scalar code, but an interval version has one program for scalar and SPMD code, whose lanes would read eight coefficients each. The program below is the slow path, for the rejected, the special and the smallest inputs; it runs in the other rounding modes, so the promise holds in every mode, and it is the program without FMA. Checked against it over every input in the four modes of the hardware.

The program before:

`mathri_atanpif_in` returns a strict enclosure `[lo, hi]` of `atanpi x` in every rounding mode (`AtanpiSpec32In` in `Mathri/Atanpi/Spec.lean`; theorem `Mathri.Atanpi.atpInFn_spec` in [`Mathri/Atanpi/F32/IN/Spec.lean`](../Mathri/Atanpi/F32/IN/Spec.lean), instance in [`Mathri/Atanpi/F32/IN/Gen.lean`](../Mathri/Atanpi/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_atanpif_cr` (`Mathri.TMD.atanpif_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_atanpif_cr`, or the binary64 that `atanpif_cr` lists for an exception, with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. The rational checks of `atanpif_cr` allow a kernel value on a cell end in some mode, which rounds right but is no strict enclosure: such hard inputs (`0x332332e9`) are extra exceptions of the interval version, with the centre of their cell. The shell ([`Mathri/Atanpi/F32/IN/Shell.lean`](../Mathri/Atanpi/F32/IN/Shell.lean)): `±0` give `[x, x]`, `±1` give `[±1/4, ±1/4]` and `±∞` `[±1/2, ±1/2]`; the three smallest positive words give `[+0, 2^-149]` (with the sign of `x`), and `|x| ≥ 2^25` the ends of `±(1/2 - 2^-28)`; NaN gives NaN.
