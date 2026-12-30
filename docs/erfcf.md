# `mathri_erfcf_*`: binary32 `erfc`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `erfcf` | [-π/2, π/2] | 89.5 / 32.8 | 89.3 / 32.3 | 89.1 / 32.8 | 89.6 / 32.7 |
| | All (log-uniform) | 49.1 / 28.2 | 49.4 / 28.1 | 49.4 / 28.1 | 48.9 / 28.4 |
| glibc `erfcf` | [-π/2, π/2] | 76.0 / 34.4 | 76.1 / 34.4 | 76.1 / 34.5 | 76.0 / 34.5 |
| | All (log-uniform) | 33.0 / 26.2 | 33.1 / 26.1 | 33.1 / 26.1 | 33.1 / 26.1 |
| musl `erfcf` | [-π/2, π/2] | 92.5 / 41.3 | 92.5 / 40.2 | 93.1 / 40.0 | 93.1 / 40.1 |
| | All (log-uniform) | 41.3 / 25.9 | 41.7 / 26.2 | 41.3 / 25.8 | 41.5 / 25.8 |
| CORE-MATH `erfcf` | [-π/2, π/2] | 65.8 / 12.9 | 65.5 / 12.9 | 65.5 / 12.9 | 65.5 / 12.9 |
| | All (log-uniform) | 30.1 / 19.0 | 30.0 / 19.1 | 30.1 / 19.1 | 30.1 / 19.0 |
| Cephes `erfcf` | [-π/2, π/2] | 75.5 / 30.8 | 75.5 / 30.8 | 75.0 / 31.2 | 74.5 / 31.5 |
| | All (log-uniform) | 39.0 / 24.8 | 39.1 / 24.8 | 39.0 / 24.8 | 38.9 / 24.8 |
| Metallic `erfcf` | [-π/2, π/2] | 63.7 / 16.3 | 63.9 / 16.5 | 63.8 / 16.4 | 63.9 / 16.4 |
| | All (log-uniform) | 39.2 / 20.1 | 39.3 / 20.3 | 39.4 / 20.3 | 39.3 / 20.3 |
| pxfm `f_erfcf` | [-π/2, π/2] | 65.1 / 12.8 | 65.0 / 12.8 | 65.1 / 12.8 | 65.0 / 12.8 |
| | All (log-uniform) | 32.1 / 19.9 | 32.2 / 19.9 | 32.2 / 19.9 | 32.2 / 19.8 |
| `mathri_erfcf_cr` | [-π/2, π/2] | 36.2 / 5.0<br>(41.1 / 5.6) | 70.6 / 27.6<br>(89.6 / 28.6) | 70.4 / 27.6<br>(90.2 / 28.2) | 70.4 / 27.6<br>(89.4 / 28.7) |
| | All (log-uniform) | 37.5 / 24.9<br>(40.1 / 25.0) | 32.8 / 24.6<br>(33.7 / 24.5) | 32.8 / 24.6<br>(33.7 / 24.5) | 32.6 / 24.6<br>(33.8 / 24.6) |
| `mathri_erfcf_cr_x4` | [-π/2, π/2] | 52.5 / 3.7<br>(54.6 / 4.6) | 175 / 32.4<br>(201 / 35.9) | 175 / 32.5<br>(200 / 35.9) | 175 / 32.5<br>(200 / 35.9) |
| | All (log-uniform) | 55.2 / 8.7<br>(67.7 / 9.7) | 80.2 / 14.4<br>(87.1 / 14.4) | 80.4 / 14.3<br>(87.1 / 14.4) | 80.4 / 14.4<br>(87.0 / 14.4) |
| `mathri_erfcf_cr_x8` | [-π/2, π/2] | 78.1 / 6.5<br>(82.1 / 6.5) | 267 / 28.8<br>(323 / 32.2) | 267 / 28.8<br>(321 / 32.2) | 265 / 28.6<br>(322 / 32.2) |
| | All (log-uniform) | 93.9 / 8.0<br>(108 / 8.2) | 136 / 12.5<br>(150 / 13.0) | 136 / 12.5<br>(151 / 13.0) | 136 / 12.6<br>(150 / 12.9) |
| `mathri_erfcf_cr_x16` | [-π/2, π/2] | 101 / 5.0<br>(118 / 5.3) | 435 / 25.6<br>(479 / 28.5) | 435 / 25.6<br>(477 / 28.5) | 435 / 25.6<br>(477 / 28.4) |
| | All (log-uniform) | 140 / 6.7<br>(156 / 7.7) | 219 / 12.2<br>(233 / 13.1) | 218 / 12.1<br>(233 / 13.1) | 217 / 12.1<br>(233 / 13.1) |
| `mathri_erfcf_p5` | [-π/2, π/2] | 30.9 / 4.0<br>(36.3 / 4.0) | 70.5 / 29.2<br>(88.6 / 30.3) | 70.3 / 29.1<br>(88.8 / 29.8) | 69.9 / 29.2<br>(88.6 / 30.2) |
| | All (log-uniform) | 35.5 / 24.1<br>(38.3 / 24.1) | 33.6 / 26.7<br>(34.6 / 26.7) | 33.5 / 26.6<br>(34.6 / 26.6) | 33.5 / 26.8<br>(34.7 / 26.7) |
| `mathri_erfcf_p5_x4` | [-π/2, π/2] | 42.9 / 2.4<br>(48.9 / 2.4) | 175 / 32.5<br>(201 / 36.1) | 175 / 32.4<br>(201 / 36.1) | 175 / 32.6<br>(201 / 36.1) |
| | All (log-uniform) | 48.2 / 7.0<br>(53.3 / 7.0) | 79.7 / 14.5<br>(86.4 / 14.6) | 79.7 / 14.4<br>(86.3 / 14.7) | 79.7 / 14.4<br>(86.2 / 14.6) |
| `mathri_erfcf_p5_x8` | [-π/2, π/2] | 68.4 / 3.2<br>(75.4 / 3.2) | 282 / 29.5<br>(334 / 33.0) | 282 / 29.7<br>(335 / 33.0) | 283 / 29.6<br>(335 / 33.0) |
| | All (log-uniform) | 72.8 / 4.3<br>(78.0 / 4.5) | 151 / 13.5<br>(167 / 14.0) | 152 / 13.5<br>(167 / 13.9) | 152 / 13.5<br>(167 / 14.0) |
| `mathri_erfcf_p5_x16` | [-π/2, π/2] | 71.9 / 3.4<br>(78.0 / 3.4) | 448 / 26.2<br>(494 / 29.4) | 447 / 26.2<br>(493 / 29.4) | 447 / 26.2<br>(493 / 29.4) |
| | All (log-uniform) | 95.6 / 4.0<br>(99.2 / 3.9) | 234 / 12.8<br>(248 / 13.8) | 234 / 12.8<br>(248 / 13.7) | 234 / 12.9<br>(248 / 13.8) |
| `mathri_erfcf_p16` | [-π/2, π/2] | 27.5 / 4.0<br>(31.7 / 4.0) | 70.1 / 29.4<br>(88.5 / 30.4) | 70.0 / 29.3<br>(88.7 / 30.4) | 69.9 / 30.3<br>(88.3 / 30.4) |
| | All (log-uniform) | 34.2 / 24.1<br>(35.8 / 24.0) | 33.5 / 26.7<br>(34.6 / 26.6) | 33.4 / 26.8<br>(34.7 / 26.6) | 33.3 / 26.7<br>(34.6 / 26.7) |
| `mathri_erfcf_p16_x4` | [-π/2, π/2] | 39.6 / 2.1<br>(43.2 / 2.0) | 175 / 32.6<br>(201 / 36.0) | 175 / 32.6<br>(201 / 36.1) | 175 / 32.6<br>(201 / 36.1) |
| | All (log-uniform) | 46.3 / 6.7<br>(49.2 / 6.8) | 79.5 / 14.5<br>(86.1 / 14.6) | 79.8 / 14.5<br>(86.3 / 14.6) | 79.7 / 14.5<br>(86.3 / 14.6) |
| `mathri_erfcf_p16_x8` | [-π/2, π/2] | 64.5 / 2.6<br>(68.7 / 2.7) | 283 / 29.6<br>(335 / 32.9) | 283 / 29.6<br>(335 / 33.0) | 281 / 29.6<br>(335 / 32.9) |
| | All (log-uniform) | 70.0 / 4.0<br>(73.3 / 4.1) | 153 / 13.6<br>(167 / 14.0) | 152 / 13.5<br>(167 / 14.0) | 152 / 13.5<br>(168 / 14.0) |
| `mathri_erfcf_p16_x16` | [-π/2, π/2] | 66.9 / 2.5<br>(70.7 / 2.6) | 450 / 26.2<br>(494 / 29.4) | 451 / 26.2<br>(492 / 29.3) | 450 / 26.3<br>(493 / 29.4) |
| | All (log-uniform) | 78.3 / 3.4<br>(83.4 / 3.4) | 234 / 12.8<br>(248 / 13.9) | 234 / 12.8<br>(249 / 13.9) | 234 / 12.9<br>(250 / 13.9) |
| `mathri_erfcf_in` | [-π/2, π/2] | 50.3 / 7.0<br>(55.6 / 8.2) | 87.5 / 30.9<br>(106 / 32.3) | 87.0 / 30.8<br>(105 / 32.2) | 86.9 / 30.9<br>(105 / 32.6) |
| | All (log-uniform) | 32.3 / 26.1<br>(32.8 / 26.1) | 34.0 / 26.0<br>(35.4 / 26.1) | 34.0 / 26.1<br>(35.2 / 26.0) | 34.1 / 26.1<br>(35.3 / 26.2) |
| `mathri_erfcf_in_x4` | [-π/2, π/2] | 60.2 / 6.1<br>(61.6 / 7.1) | 198 / 35.9<br>(233 / 40.9) | 198 / 35.8<br>(233 / 40.8) | 198 / 35.8<br>(233 / 40.8) |
| | All (log-uniform) | 75.8 / 14.0<br>(77.2 / 14.3) | 90.9 / 15.4<br>(95.5 / 15.7) | 90.7 / 15.3<br>(95.4 / 15.8) | 91.0 / 15.4<br>(95.3 / 15.7) |
| `mathri_erfcf_in_x8` | [-π/2, π/2] | 88.3 / 7.3<br>(91.2 / 7.0) | 293 / 31.6<br>(336 / 35.9) | 292 / 31.6<br>(335 / 36.0) | 292 / 31.7<br>(337 / 36.0) |
| | All (log-uniform) | 121 / 11.1<br>(120 / 11.0) | 150 / 14.3<br>(157 / 14.6) | 150 / 14.3<br>(158 / 14.6) | 150 / 14.2<br>(157 / 14.6) |
| `mathri_erfcf_in_x16` | [-π/2, π/2] | 116 / 6.0<br>(124 / 6.6) | 475 / 28.5<br>(541 / 33.0) | 476 / 28.6<br>(541 / 32.9) | 476 / 28.4<br>(541 / 33.0) |
| | All (log-uniform) | 194 / 10.4<br>(201 / 10.9) | 257 / 14.9<br>(273 / 15.8) | 256 / 14.8<br>(273 / 15.9) | 259 / 15.0<br>(273 / 15.9) |

The two runs of libm's `erfcf` in RZ with FMA differ by 28% in throughput (40.6 and 52.1).

`mathri_erfcf_p0` to `_p4` run this program; `_p5` to `_p15` and `_p16` up run the [binary32 cells](#the-pn-programs). The timings above are of `cr`.

## The program

`mathri_erfcf_cr` evaluates `erfc x` in binary64 and rounds once to binary32 (`Mathri/Erfc/F32/Fn.lean`), on `a = |x|`:

    0 < a < 2^-26:             y = 1 - 2^-40 (x > 0), 1 + 2^-40 (x < 0)
    x ≥ 0, a < 7/16:           y = 1 - K(a)                 K: erff's kernel (docs/erff.md)
    7/16 ≤ x < 10.0625:        X = -(a·a)                   exact
                               E = t + t·q ≈ e^X            exp's table and polynomial of every mode
                               i = ⌊16a⌋ - 7,  h = a - (2i + 15)/32      exact, |h| ≤ 1/32
                               y = E·P_i(h)                 P_i ≈ erfcx, degree 8, Horner's scheme
    x ≥ 10.0625:               y = 2^-200
    -0x1.f64p1 < x < 0:        y = 1 + K(a)
    x ≤ -0x1.f64p1:            y = 2 - 2^-39

`erfcx x = e^(x²)·erfc x` is smooth and slowly varying, so the cells `[(i + 7)/16, (i + 8)/16)`, `i = 0 … 153`, of `erfc` for `x ≥ 7/16` are cells of `erfcx` times `e^(-x²)`. `P_i` is the interpolant of `erfcx(c_i + h)` at 9 Chebyshev nodes of `|h| ≤ 1/32`, `c_i = (2i + 15)/32`, each coefficient rounded to binary64: 9 tables of 256 entries (154 used), one per degree, and the centers a tenth, from [`tools/gen_erfcf.py`](../tools/gen_erfcf.py) (`Mathri/Erfc/F32/Data.lean`). `e^X` is `exp`'s FMA-free program of every rounding mode up to its table value `t` and polynomial `q` (`Mathri.Exp.expTQ`, [exp.md](exp.md)), then `t + t·q` (`Mathri.Exp.expE`, `Mathri/Exp/F64/AnyMode/Sum.lean`). The program has no FMA: the same code serves both ladders.

Every binary64 operation rounds in the caller's mode, and the proof bounds it in any mode. For a binary32 `x ≠ 0` with `2^-26 ≤ |x|` and `-0x1.f64p1 < x < 10.0625`, `y` is within `2^-49·erfc x` of `erfc x` (`Mathri.Erfc.small_spec`, `pos_spec`, `neg_spec` in `Mathri/Erfc/F32/Kernel.lean`):

- `1 ∓ K`: `K` within `2^-50·erf a` (`Mathri.Erf.ker_spec`), `erf a < 1/2` below `7/16` (from `|erf a| ≤ 2a/√π`), one rounding;
- `E·P`: `a·a` is exact (`a = m·2^e` with `|m| < 2^24`), `E` within `5·2^-54·e^X` (`Mathri.Exp.expE_spec`: `t·q + t` within `53·2^-60·e^X`, `|q| ≤ 1/499`, two roundings), `P_i(h)` within `2^-50·erfcx a` (`Mathri.Erfc.XCell.ok_spec`), one rounding: `6.25·2^-52` in all, and `erfcx a ≥ 1/64` keeps the subnormal-range error terms negligible.

The cells' bounds are certificates on rationals that the kernel checks (`decide +kernel`, `Mathri/Erfc/F32/Cert.lean` and `Cert/Cells<k>.lean`, 4 cells each, 20–60 s per module), on `Mathri/Real/Erfcx.lean`:

- `erfcx (c + h) = e^(2ch + h²)·(erfcx c - 2/√π·∫₀ʰ e^(-2cs - s²) ds)` (`Mathri.Real.erfcx_add`); both exponentials are replaced by Taylor polynomials of degree `M` (`V^M/M! ≤ 2^-66`) with their remainders, `erfcx c` and `2/√π` by FloatLib's enclosures, and the difference to `P_i` (truncated at degree 20) is bounded on 4 pieces of `[-1/32, 1/32]` (`erfcxCellErr`, `abs_sub_erfcx_le_cellErr`). `Enclosure.erfcx c n` is `e^(c²)·erfc c`, which loses `c²·log2 e` bits, below `c = 7` (`n = 66 + ⌈c²·log2 e⌉`, at least 100), and the asymptotic expansion from `c = 7` on (`n = 5⌊c²⌋/4 - 7`); `2/√π` is taken at `n + 64`. The worst cell is at `2^-51.2` of the `2^-50` budget.

Beyond the kernel (`Mathri/Erfc/F32/Range.lean`): `erfc x < 2^-150` from `10.0625` on (`erfc_tiny32`, from `erfc x ≤ e^(-x²)/(x√π)`), the first cell; `erfc x ∈ (2 - 2^-25, 2)` up to `-0x1.f64p1` (`Mathri.Erf.erf_big32`); and for `0 < |x| < 2^-26`, `erfc x` lies in `(1 - 2^-25, 1)` or `(1, 1 + 2^-24)` (`erfc_near0`, from `|erf x| ≤ 2|x|/√π`). There `erfc x` is within `1.13·|x|` of `1`, a grid point, so no relative margin separates it from the grid: the program returns a binary64 inside the cell instead. `+∞` gives `+0`, `-∞` gives `2`, `±0` give `1`, NaN NaN.

With FMA, `mathri_erfcf_cr` runs `Mathri.Erfc.F32.CR.GenFma`: `1 ∓ K` takes the FMA kernel of `erff`, the cells' polynomial one `fma` per Horner step (`Mathri.Exp10m1.hornerFM`), and `E = t + t·q` the single `fma(t, q, t)` (`expEF`, within the same `5·2^-54`). `t` and `q` are those of `expf`'s FMA-free polynomial (`Mathri.Exp.expTQ`). The certificates, the exceptions and the axiom `Mathri.TMD.erfcf_cell` are those of the FMA-free program, and the variant is correctly rounded in every mode as well.

## The cells of `_cr`

`mathri_erfcf_cr` in round-to-nearest runs the scheme of `mathri_erff_cr` ([erff.md](erff.md#the-cells-of-_cr)) on 221 cells of width `1/32`, for `-3.921875 < x < 2.984375` (`Mathri.Erfc.F32.CR.Estrin.Gen` with FMA, `Estrin.NoFma` without; written by [`tools/gen_erfcf_estrin.py`](../tools/gen_erfcf_estrin.py)): `s = x + 1.5·2^18`, and one polynomial of degree 7 of `erfc` around the centre. The other inputs and the other modes go to the function `erfcf_cr_shell` (`Mathri.Erfc.erfcfShellFn`), which rounds a constant where the result is next to `0`, `1` or `2` and runs the program above (`erfcf_cr_slow`) elsewhere.

The kernel is within `2^-49` of `erfc x`, relative, for `|x| ≥ 2^-26`, inside the margin of `Mathri.TMD.erfcf_cell`, and the inputs which that axiom lists are checked one by one. The constant term of the cell around `0` is `1 - 2^-53`: the tiny inputs, whose results are `1` or the binary32 below it, then round the right way.

Its effect, on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18.1.3, `-O3 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; round-to-nearest, `|x| ≤ π/2`, latency / throughput. Each cell is the minimum of ten runs, five in each of two link orders. The latencies vary by up to 19% between runs; three to five of the ten throughputs of each program were between 1.15 and 2.03 times the minimum. The new program was timed as printed from Lean, before `c/` had it.

| Function | CORE-MATH | `cr`, before (`cr_all`) | `cr` |
| --- | ---: | ---: | ---: |
| `erfcf` | 57.5 / 17.9 | 64.8 / 24.6 | 29.2 / 7.4 |

With FMA the SPMD versions run the same program. The lanes past `x = 191/64` run the program for every input together, as a vector function out of line (`Mathri.Emit.Vec.vecRest`), not one by one, and so do all lanes in the other rounding modes.

The printed C agrees with CORE-MATH on all 2<sup>32</sup> inputs in round-to-nearest.

## `_p5`, `_p16` and `_in`

`mathri_erfcf_p5` and `mathri_erfcf_p16` (`Mathri.Erfc.F32.P5.Row.Gen` and `P16.Row.Gen` with FMA, `Row.NoFma` without; written by [`tools/gen_erfcf_row32.py`](../tools/gen_erfcf_row32.py)) are rows of binary32 coefficients, as those of `mathri_erff_p2` ([erff.md](erff.md#_p2-_p16-and-_in)), on one table: 775 cells of width `1/64` for `-501/128 < x < 1049/128`, four words each. `p5` evaluates the degree 3, `p16` the degree 2 on the first three words. The cells are narrow because `erfc` falls by `e^(-2x·h)` over `h`: at `x = 8` a wider cell of so low a degree loses the relative accuracy. Past them the programs [below](#the-pn-programs) run, as `mathri_erfcf_p5_full` and `mathri_erfcf_p16_full`, but for `0`, `1` and `2` where they are the results (`Mathri.Erfc.erfcfShellFn`).

A certificate (`Mathri.Erfc.erfcfCellOK`, [`Mathri/Erfc/F32/Row/Cell.lean`](../Mathri/Erfc/F32/Row/Cell.lean)) serves both, with FMA and without: a polynomial for `erf` on the cell in as many bits as `erfc` needs there (up to 143), checked against an enclosure of `erf` at the centre, and then for each degree the rounding errors and the distance of the polynomials, below `2^-19·erfc x` and `2^-8·erfc x`. No axiom.

`mathri_erfcf_in` (`Mathri.Erfc.F32.IN.Row.Gen`) takes the kernel value of `_cr` in round-to-nearest and the neighbour test, as `mathri_erff_in`, for `|x| ≥ 2^-26`. Where the ends are those next to `0`, `1` or `2` they are constants (`Mathri.Erfc.erfcfInShellFn`); the other inputs and the other modes take the interval program [below](#interval-version), `mathri_erfcf_in_full`.

## The pN programs

`mathri_erfcf_p5` (`2^5` ulp) and `mathri_erfcf_p16` (`2^16` ulp) evaluate `erfc` in binary32 alone (`Mathri.Erfc.pnFn`, `Mathri/Erfc/F32/PnFn.lean`):

    x >= 10.0625 (+inf too):   y = 0
    x <= -0x1.f64p1:           y = 2
    otherwise:                 j = floor(16·|x| + 1/2),  k = j (x >= 0) or 162 + j (x < 0)
                               h = x - c_k                exact, |h| <= 1/32
                               y = G_k(h)                 Horner's scheme in binary32

The 226 cells are centred at `c_k = j/16` (`j <= 161`) and `-j/16` (`j <= 63`). `G_k` has degree 6 (`p5`) or 3 (`p16`), its coefficients are binary32 tables from [`tools/gen_erfcf_pn.py`](../tools/gen_erfcf_pn.py) (`Mathri/Erfc/F32/P5/Data.lean`, `P16/Data.lean`). Each step of Horner's scheme is one `fma` with FMA, a product and a sum without. `±0` give `1`, NaN gives NaN.

Every cell has a certificate (`decide +kernel`, `P5/Cert/`, `P16/Cert/`), checked without FMA, whose rounding errors are the larger ones (`Mathri.Erfc.PnOK.any`): on pieces of `[-1/32, 1/32]`, `G_k` is compared with `erf` (`erfc = 1 - erf`, `Mathri.Real.abs_sub_erf_le_cellErrK`), and its error with Horner's rounding errors is within `ρ·erfc x + t·2^-150` (`Mathri.Erfc.PCell.spec`); `t·2^-150` absorbs the errors where `erfc x` is subnormal. `ρ·2^24 + t/2 <= 2^p` gives the bound in ulps.

In the other rounding modes `p5` and `p16` run `mathri_erfcf_cr` (`Mathri.Erfc.altErfcf`).

## Interval version

`mathri_erfcf_in` returns a strict enclosure `[lo, hi]` of `erfc x` in every rounding mode (`ErfcSpec32In` in `Mathri/Erfc/Spec.lean`; theorem `Mathri.Erfc.erfcInFn_spec` in [`Mathri/Erfc/F32/IN/CellSpec.lean`](../Mathri/Erfc/F32/IN/CellSpec.lean), instances in [`Mathri/Erfc/F32/IN/Gen.lean`](../Mathri/Erfc/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_erfcf_cr` (`Mathri.TMD.erfcf_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_erfcf_cr` (with FMA, or the FMA-free one: one proof, generic in the Horner scheme and in `e^X`), or the binary64 that `erfcf_cr` lists for an exception, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. Where that binary64 is below 2<sup>-149</sup> the ends are `[+0, 2^-149]`: from about `x = 10.02` `erfc x` lies in `[2^-150, 2^-149)`, below the cells the tail covers, and a lower bound of `erfc` that would move the test off the hot path is not proved (one more comparison and two selects). `±0` give `[1, 1]`, `0 < |x| < 2^-26` the ends `[1 - 2^-24, 1]` or `[1, 1 + 2^-23]` by the sign of `x`; `+∞` gives `[+0, +0]`, `-∞` `[2, 2]`, NaN NaN.

## Correct rounding

`mathri_erfcf_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_erff_cr` ([erff.md](erff.md#correct-rounding)): the axiom `Mathri.TMD.erfcf_cell` (`Mathri/Erfc/F32/CR/TMD.lean`) says that `[erfc x - 2^-49·erfc x, erfc x + 2^-49·erfc x]` lies in one cell of the 25-bit grid, which rounds as `erfc x` does in every mode (`Mathri.CellPoly.isRound_of_cell`), except at 40 listed inputs (26 positive, 14 negative). These are exceptions returning a binary64 inside the cell, read through a perfect hash of the word (`tools/exhash.py`).

`Mathri.Erfc.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`ErfcSpec32RM`), `Gen.cr` keeps the family's promise in round-to-nearest (`erfcSpec32CR_of_RM`), and `Gen.isRound` states every finite input, `±0` included, in every mode, as `Mathri.CRMode32` does. `#print axioms` gives Lean's three and `Mathri.TMD.erfcf_cell`.

The axiom comes from [`tools/tmd_erfcf_cell.c`](../tools/tmd_erfcf_cell.c) `49`: every binary32 with `2^-26 ≤ |x|` and `-0x1.f64p1 < x < 0x1.42p3` with MPFR (`erfc` rounded down and up at 64 bits, then at 160 bits for the inputs whose enclosure, widened by `2^-49·erfc x`, meets the grid), 479993856 inputs, 40 listed, in 1123 s on 3 threads of an Apple M4.
