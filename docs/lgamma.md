# `mathri_lgammaf_*`: binary32 `lgamma`

ISO C's `lgamma`: `log |Γ(x)|`, with no `signgam` (mathri keeps no global state; for `x > 0`, `Γ(x) > 0`, and for `x < 0` its sign is that of `(-1)^⌈-x⌉`, which needs no `lgamma_r`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `lgammaf` | [-π/2, π/2] | 139 / 71.3 | 139 / 68.9 | 138 / 68.8 | 138 / 69.0 |
| | All (log-uniform) | 113 / 54.7 | 113 / 52.0 | 113 / 51.9 | 113 / 51.8 |
| glibc `lgammaf` | [-π/2, π/2] | 110 / 61.4 | 110 / 61.5 | 110 / 61.4 | 109 / 61.1 |
| | All (log-uniform) | 70.3 / 44.8 | 70.0 / 44.8 | 70.2 / 45.5 | 69.8 / 44.8 |
| musl `lgammaf` | [-π/2, π/2] | 124 / 70.8 | 124 / 69.0 | 124 / 68.9 | 124 / 68.8 |
| | All (log-uniform) | 77.8 / 47.7 | 77.8 / 46.0 | 77.8 / 45.9 | 77.8 / 45.8 |
| CORE-MATH `lgammaf` | [-π/2, π/2] | 87.4 / 52.9 | 87.6 / 53.0 | 87.8 / 53.0 | 87.7 / 52.9 |
| | All (log-uniform) | 74.9 / 52.7 | 74.9 / 52.3 | 74.8 / 52.3 | 74.8 / 52.1 |
| Cephes `lgamf` | [-π/2, π/2] | 235 / 93.4 | 234 / 92.5 | 234 / 92.4 | 234 / 92.2 |
| | All (log-uniform) | 180 / 96.9 | 180 / 95.2 | 197 / 101 | 180 / 95.2 |
| Metallic `lgammaf` | [-π/2, π/2] | 81.2 / 32.9 | 81.2 / 32.8 | 81.1 / 32.9 | 81.2 / 32.9 |
| | All (log-uniform) | 76.2 / 34.8 | 76.2 / 34.8 | 76.2 / 34.8 | 76.3 / 34.8 |
| pxfm `f_lgammaf` | [-π/2, π/2] | 96.1 / 39.9 | 95.8 / 39.9 | 96.1 / 40.0 | 96.0 / 39.8 |
| | All (log-uniform) | 78.0 / 38.7 | 78.2 / 38.8 | 78.4 / 38.8 | 77.9 / 38.7 |
| `mathri_lgammaf_cr` | [-π/2, π/2] | 56.1 / 11.1<br>(84.4 / 19.3) | 210 / 82.8<br>(84.7 / 19.2) | 210 / 82.7<br>(84.7 / 19.2) | 210 / 83.1<br>(84.0 / 19.2) |
| | All (log-uniform) | 97.1 / 48.2<br>(94.8 / 37.6) | 104 / 44.2<br>(94.8 / 38.1) | 104 / 44.2<br>(94.9 / 38.2) | 104 / 44.1<br>(94.8 / 38.1) |
| `mathri_lgammaf_cr_x4` | [-π/2, π/2] | 69.8 / 8.9<br>(104 / 15.3) | 368 / 75.6<br>(104 / 15.3) | 368 / 75.6<br>(104 / 15.3) | 368 / 75.6<br>(104 / 15.3) |
| | All (log-uniform) | 347 / 72.6<br>(212 / 38.1) | 327 / 62.6<br>(214 / 38.5) | 327 / 62.5<br>(214 / 38.5) | 327 / 62.5<br>(214 / 38.5) |
| `mathri_lgammaf_cr_x8` | [-π/2, π/2] | 120 / 9.5<br>(162 / 14.3) | 558 / 61.4<br>(161 / 14.2) | 558 / 61.4<br>(160 / 14.3) | 558 / 61.3<br>(161 / 14.1) |
| | All (log-uniform) | 642 / 73.5<br>(357 / 37.2) | 600 / 67.1<br>(360 / 37.3) | 600 / 67.1<br>(361 / 37.5) | 599 / 67.2<br>(360 / 37.4) |
| `mathri_lgammaf_cr_x16` | [-π/2, π/2] | 177 / 9.3<br>(250 / 13.4) | 920 / 55.2<br>(250 / 13.3) | 919 / 55.2<br>(250 / 13.4) | 918 / 55.2<br>(250 / 13.4) |
| | All (log-uniform) | 1410 / 85.9<br>(613 / 36.4) | 1322 / 79.9<br>(617 / 36.6) | 1320 / 79.9<br>(618 / 36.6) | 1320 / 79.9<br>(618 / 36.7) |
| `mathri_lgammaf_p0` | [-π/2, π/2] | 187 / 56.7<br>(193 / 60.7) | 225 / 85.7<br>(225 / 86.2) | 225 / 85.8<br>(225 / 86.2) | 225 / 85.8<br>(225 / 86.2) |
| | All (log-uniform) | 90.5 / 40.9<br>(94.7 / 44.6) | 116 / 46.3<br>(116 / 46.8) | 116 / 46.3<br>(116 / 46.9) | 116 / 46.3<br>(116 / 46.8) |
| `mathri_lgammaf_p0_x4` | [-π/2, π/2] | 193 / 32.6<br>(205 / 35.6) | 371 / 79.7<br>(385 / 82.1) | 371 / 79.8<br>(385 / 82.0) | 371 / 79.8<br>(385 / 82.1) |
| | All (log-uniform) | 272 / 56.0<br>(281 / 58.8) | 330 / 63.8<br>(338 / 66.6) | 330 / 63.8<br>(338 / 66.3) | 330 / 63.9<br>(338 / 66.5) |
| `mathri_lgammaf_p0_x8` | [-π/2, π/2] | 258 / 26.5<br>(266 / 28.6) | 584 / 65.0<br>(588 / 67.2) | 583 / 65.0<br>(589 / 67.2) | 584 / 65.1<br>(589 / 67.2) |
| | All (log-uniform) | 481 / 54.3<br>(509 / 57.9) | 615 / 69.4<br>(646 / 73.8) | 615 / 69.4<br>(646 / 73.8) | 615 / 69.4<br>(645 / 73.9) |
| `mathri_lgammaf_p0_x16` | [-π/2, π/2] | 405 / 23.2<br>(432 / 25.3) | 976 / 59.0<br>(999 / 60.8) | 976 / 59.1<br>(1000 / 60.9) | 976 / 59.0<br>(999 / 60.8) |
| | All (log-uniform) | 1076 / 65.5<br>(1144 / 70.3) | 1372 / 83.7<br>(1392 / 85.7) | 1367 / 83.5<br>(1392 / 85.6) | 1371 / 83.9<br>(1393 / 85.5) |
| `mathri_lgammaf_in` | [-π/2, π/2] | 70.5 / 14.9<br>(233 / 70.2) | 231 / 87.1<br>(227 / 84.6) | 231 / 87.5<br>(226 / 84.4) | 231 / 87.3<br>(227 / 84.6) |
| | All (log-uniform) | 111 / 51.1<br>(118 / 44.9) | 120 / 47.2<br>(118 / 45.3) | 121 / 47.3<br>(118 / 45.3) | 121 / 47.2<br>(118 / 45.3) |
| `mathri_lgammaf_in_x4` | [-π/2, π/2] | 79.2 / 12.7<br>(366 / 77.0) | 488 / 87.6<br>(367 / 77.0) | 488 / 87.9<br>(367 / 77.0) | 489 / 87.9<br>(366 / 77.0) |
| | All (log-uniform) | 294 / 56.4<br>(325 / 63.3) | 278 / 47.4<br>(325 / 63.2) | 279 / 47.4<br>(325 / 63.2) | 278 / 47.5<br>(325 / 63.2) |
| `mathri_lgammaf_in_x8` | [-π/2, π/2] | 133 / 12.4<br>(552 / 61.8) | 724 / 89.4<br>(553 / 61.9) | 723 / 89.2<br>(552 / 61.9) | 727 / 89.7<br>(552 / 61.9) |
| | All (log-uniform) | 563 / 64.4<br>(596 / 68.4) | 409 / 49.6<br>(596 / 68.5) | 407 / 49.5<br>(597 / 68.3) | 407 / 49.6<br>(598 / 68.5) |
| `mathri_lgammaf_in_x16` | [-π/2, π/2] | 220 / 12.8<br>(940 / 56.9) | 1432 / 88.7<br>(948 / 57.5) | 1432 / 88.8<br>(947 / 57.4) | 1436 / 88.9<br>(948 / 57.5) |
| | All (log-uniform) | 1171 / 71.4<br>(1331 / 81.3) | 795 / 49.1<br>(1340 / 81.6) | 797 / 49.2<br>(1338 / 81.8) | 796 / 49.1<br>(1335 / 81.6) |

The names of `mathri_lgammaf_p0` run `cr`, which is faster. The rows of `_p0` above are of [the fast p0](#the-fast-p0), a work version.

## Programs

Both programs compute `log |Γ(x)|` in binary64 and round once to binary32 (`Mathri/Lgamma/F32/Model.lean`, its MathriIR program in `Mathri/Lgamma/F32/Fn.lean`). On `z = (double)x`, every operation rounding in the caller's mode:

    -42.5 ≤ x < 0x1.18522p5     log |y|, y the kernel of tgammaf            (lkerM)
    0x1.18522p5 ≤ x < x₀        Stirling's series                           (stirM)
    x = x₀ = 0x1.895f1cp121     2^128 - 2^102
    x > x₀                      2^200, the overflow
    x < -42.5                   the reflection                              (reflM)

- **The logarithm** (`logM`, `Mathri/Lgamma/F32/Log.lean`) is `asinhf`'s CellPoly logarithm `L(u) ≈ log(1 + u)` (`Mathri.Asinh.cpLogM`, [cellpoly.md](cellpoly.md)), stretched to every binary64 `2^-190 ≤ v ≤ 2^191`: `w = 1/v` below 1, `w·2^-64` above `2^128`, `w + w` below 2 (which keeps `w - 1` away from `L`'s lower limit `2^-13`), then `L(w - 1)` plus `64·ln 2` or minus `ln 2`, negated for `v < 1`. `logM_err`: within `(9·|log v| + 16)·2^-52`.
- **The kernel's path** (`Mathri/Lgamma/F32/Ker.lean`): `y` is `tgammaf`'s binary64 kernel ([tgamma.md](tgamma.md#programs), relative error `2^-50`, `2^-48` or `2^-46` by region), called as a function (`lgammaf_gamma`), and the result `logM(|y|)`. On this domain `2^-176 ≤ |Γ(x)| ≤ 2^150` (`abs_gamma_ge`), inside the logarithm's.
- **Stirling's series** (`Mathri/Lgamma/F32/Stir.lean`, `StirTail.lean`), for `35 ≤ y ≤ 2^123`: `(y - 1/2)·(log y - 1) + (C0 + s)`, `C0 ≈ (log 2π - 1)/2`, `s = iy·(S1 + i2·(S3 + i2·(S5 + i2·S7)))` with `iy = 1/y`, `i2 = iy²` (Horner's scheme). The remainder of the series is bounded in `Mathri/Real/Stirling.lean` (`Mathri.Real.abs_stirE_le`, from Binet's formula), `log 2π` in `Mathri/Real/Log2Pi.lean`. `stir_err`: within `16·2^-52·log Γ(y)`.
- **The reflection** (`Mathri/Lgamma/F32/Refl.lean`), for `x < -42.5`: with `a = -z`, `i` the integer next to `a` (`(a + 1.5·2^52) - 1.5·2^52`), `f = |a - i|` and `g = 1 - f` (both exact multiples of `2^-18`), `P = Γ(f)·Γ(g) = π/|sin πx|` from the kernel of `tgammaf` twice, and the result `log P - S(1 - z)`, since `|Γ(x)|·Γ(1 - x) = π/|sin πx|`. `refl_err`: within `32·2^-52·|log |Γ(x)||`.
- **The overflow** (`Mathri/Lgamma/F32/Ovf.lean`): `x₀ = 0x1.895f1cp121` is the first binary32 with `log Γ(x)` past the overflow threshold `2^128 - 2^103` (`lgam_ovf`); at its predecessor `0x1.895f1ap121`, `log Γ(x) ≤ maxR - 2^102` (`lgam_le_top`), from Stirling's bounds (`logGamma_near`) and FloatLib's interval logarithm. Stirling's path stays finite up to there. `log Γ(x₀) ≈ (1 - 1.5·2^-26)·2^128` itself lies below `2^128`: rounding down or toward zero gives the largest binary32 without overflow, so at `x₀` the program rounds `2^128 - 2^102`, which rounds the same way in every mode and raises overflow only in the modes that round to infinity; above `x₀`, `2^200` raises it in every mode (`core_ovf`).

`Mathri.Lgamma.core_err` (`Mathri/Lgamma/F32/Err.lean`) puts the paths together into one bound `lgB(x, l) = (A·|l| + B)·2^-52` on `|y - l|`, `l = log |Γ(x)|`:

| `x` | `(A, B)` | path |
|---|---|---|
| `x ≥ 0x1.18522p5` | `(16, 0)` | Stirling's series |
| `x < -42.5` | `(32, 0)` | the reflection |
| `|x| < 2^-18` | `(9, 21)` | `log` of the kernel, its small path |
| `-2.5 ≤ x < 6.5` | `(9, 33)` | `log` of the kernel, its balanced products |
| elsewhere | `(9, 81)` | `log` of the kernel, its blocked products |

The absolute part `B` comes from the kernel's relative error, which the logarithm turns into an absolute one. It matters only near the zeros of `log |Γ|`: at `1` and `2`, and two in each interval `(-n-1, -n)` for `n ≥ 2` while `|Γ|` there still reaches 1 (to `n = 9` or so for binary32 inputs).

`±0` and the negative integers give `+∞` (divide-by-zero), `1` and `2` give `+0`, `±∞` give `+∞`, NaN gives NaN (`endsF`, `Mathri/Lgamma/F32/Ends.lean`). Neither program has an FMA.

## The fast p0

The `mathri_lgammaf_p0` before `cr` had its cells, now a work version (`Mathri/Lgamma/F32/P0/FastFn.lean`, `FastSpec.lean`, `GenFast.lean`) keeps the kernel's path of `mathri_lgammaf_cr` but takes the logarithm of `|y|` from the binary64 `mathri_log_p26` ([log.md](log.md)) in place of the CellPoly one, which is most of the cost: no tables of cells, no stretching to `2^-190 ≤ v ≤ 2^191`. For `|x|` in the kernel's domain (`-42.5 ≤ x < 0x1.18522p5`, `Mathri.Lgamma.lgRegionB`) the result is `l' = log_p26(|y|)`. The error of `y` and `Mathri.Real.log_rel` put `l' ` within `2^-25·|log |Γ(x)||` of `log |Γ(x)|` once `|l'| ≥ 2^-16` (`fast_real`), and rounding `l'` on its words then lands within an ulp (`lgFastF_close`). Where `|l'| < 2^-16` (near `1` and `2`, whose relative error is absolute-sized) and outside the kernel's domain, the program is the slow `mathri_lgammaf_p0_any`: Stirling, the reflection, the overflow and the specials are its. The promise is `±2^0` ulp in round-to-nearest; the other modes run `mathri_lgammaf_p0_any` (`Mathri.Registry.altModes32`). The FMA-free build runs the cells below instead, and this program, with `mathri_log_p26`'s FMA-free variant, is a work version there.

## The cells of `_cr` with FMA

With FMA, `mathri_lgammaf_cr` in round-to-nearest takes the 44 cells and the reduction of `mathri_tgammaf_cr` ([tgamma.md](tgamma.md#the-cells-of-_cr-with-fma)) on `-2.4375 < x < 3.0625` (`Mathri.Lgamma.F32.CR.Estrin.Gen`, written by [`tools/gen_lgammaf_estrin.py`](../tools/gen_lgammaf_estrin.py)):

    L = c0 + c1·h + … + c11·h^11        log |Γ(x)·(x - n)| next to a pole n, log Γ(x) elsewhere
    v = i < 24 ? |x - n| : 1            a select
    (float)(L - log v)

`log v` comes from the word of `v` and a table of 32 pairs `(c, -log c)`: `v = 2^k·z`, `r = z·c - 1` exact with `|r| ≤ 1/63`, and `log v = k·log 2 - log c + r + r²·q(r)` with `q` of degree 5. It runs beside the polynomial. The interval around `1` has `c = 1`, so `v = 1` gives exactly `0` and one path serves both sides. The other inputs and the other modes run the program above as a cold function (`lgammaf_cr_slow`).

The result is within `(5·|l| + 49)·2^-53` of `l = log |Γ(x)|`, less than the `(9·|l| + 33)·2^-52` of `Mathri.TMD.lgammaf_cell` there. The 991 inputs which that axiom lists are checked one by one against the binary64 that decides them in the program above, and need no exception here. The proof: `Log`, `LogErr` (the logarithm), `Check` (a cell, against one Taylor model of `log Γ(3 + t)` and the logarithms of the factors `t + a`), `Fn`, `Spec`.

## The cells without FMA

In the other rounding modes `mathri_lgammaf_cr` with FMA runs the FMA-free program below, which is right in all of them (`Mathri.Lgamma.F32.CR.Estrin.GenDual`): its fused operations are proved in round-to-nearest alone.

Without FMA, `mathri_lgammaf_cr` and `mathri_lgammaf_p0` are the same cells in the four rounding modes of C (`Mathri.Lgamma.F32.CR.Estrin.NoFma`), with the same tables and each product and sum rounded on its own. Only the cell's index changes, since the addend above would round it differently in each mode:

    s = x + 1.5·2^19                          a multiple of 1/16 within 1/16 of x, in any mode
    k = bits(s) - base,  i = (k + (s - 1.5·2^19 < x)) >> 1        the cell centred on (i - 19)/8, |h| ≤ 1/16
    n = (i - 19)/8 rounded to an integer, on the word of i
    (float)(L - log v)

A cell runs down to the smallest normal `|x - n|` (with FMA: `2^-18`), so tiny `x` stays in the cells, and the logarithm's `r` and `k` stay exact there. The schemes' bounds in any mode (`Mathri.Erf.Tr.specM`, `Mathri.Lgamma.lcellMOK`) and the certificates of the cells above give a result within `(11·|l| + 58)·2^-53` of `l`, less than the axiom's `(9·|l| + 33)·2^-52`. So one program is correctly rounded in each mode, without a test of the mode. The 991 listed inputs are checked in each (`NoFma/Cert/Same*.lean`); five tiny ones which the binary64 sum does not decide are sent to the program of every input by their words (`lgmHard`). A word test comes before any operation on floats, for `|x| ≥ 2^19` and NaN: in C the index's comparison raises invalid on a NaN, and `(x + M) - M` overflows at `x = -FLT_MAX` rounding down. Among these, `x ≤ -2^23` is a negative integer and gives `+inf` with divide-by-zero in place. The other inputs run the program of every input as a cold function (`lgammaf_cr_nf_slow`).

Its effect, on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18.1.3, `-O3 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; round-to-nearest, `|x| ≤ π/2`, latency / throughput. Each cell is the minimum of ten runs, five in each of two link orders. The latencies vary by up to 19% between runs; three to five of the ten throughputs of each program were between 1.15 and 2.03 times the minimum. The new program was timed as printed from Lean, before `c/` had it.

| Function | CORE-MATH | `cr`, before (`cr_all`) | `cr` |
| --- | ---: | ---: | ---: |
| `lgammaf` | 86.4 / 51.2 | 187.7 / 89.5 | 43.0 / 17.1 |

The SPMD versions run the same program. The lanes that leave it run the program for every input together, as a vector function out of line (`Mathri.Emit.Vec.vecRest`), not one by one. With FMA `mathri_lgammaf_p0` runs `cr` too, which is faster than [its own program](#the-fast-p0), now a work version.

The printed C agrees with CORE-MATH on all 2<sup>32</sup> inputs in round-to-nearest.

## Correct rounding

`mathri_lgammaf_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_tgammaf_cr`: the axiom `Mathri.TMD.lgammaf_cell` (`Mathri/Lgamma/F32/CR/TMD.lean`) says that the interval of radius `lgB(x, l)` around `|l|` lies in one cell of the 25-bit grid (binary32 values and their midpoints), which rounds as `l` does in every mode (`Mathri.F32.isRound_of_cell_signed`), except at 991 listed inputs. These are exceptions that return the binary64 midpoint of the listed cell, of the listed sign, read through a two-level perfect hash of the word (`Mathri.Lgamma.ExHash2`, `Mathri/Lgamma/F32/Hash2.lean`): the bucket `(w·m1 mod 2^32) >> 24` picks a displacement `D` (256 of them, 16 bits), the slot is `((w·m2 mod 2^32) >> 22) xor D`, and two tables of 1024 slots hold the keys and the binary64 words (13 KB in all). A single multiplicative perfect hash (`tools/exhash.py`) of 991 keys needs `2^15` slots. The tables are data in `Mathri/Lgamma/F32/CR/Exc.lean`, checked against the list in 16 parts (`CR/ExcCert/Slots<c>.lean`, joined by `CR/ExcCert/Slots.lean`) so that the kernel checks them in parallel.

`Mathri.Lgamma.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`LgammaSpec32RM`: within the binary32 range, rounded as `log |Γ(x)|`; past it, the overflow of the mode), and `Gen.cr` keeps the family's promise in round-to-nearest. The directed modes are in `Mathri.Registry.crModes32`. `#print axioms` gives Lean's three and `Mathri.TMD.lgammaf_cell`.

The bound is relative plus an absolute floor, `(A·|l| + B)·2^-52`, rather than the purely relative `2^-49·|l|` of the precedents: near the zeros of `log |Γ|` the result is tiny and the program's error there is absolute (about `2^-46`), which no relative bound covers. The axiom comes from [`tools/tmd_lgammaf_cell.c`](../tools/tmd_lgammaf_cell.c) `reg`: every binary32 below `x₀`, first in double-double (within `2^-90 + 2^-110·|l|`), then with MPFR for the inputs whose double-double value, widened by `lgB` and the double-double's own error, meets the grid. 991 inputs listed (992 sent to MPFR), in 7778 s on 3 threads of an Apple M4. By path: 494 with `-2.5 ≤ x < 6.5` (most of them near the zeros `1` and `2`, by the absolute part), 209 with `|x| < 2^-18`, 142 on Stirling's series, 90 elsewhere on the kernel (among them the negative zeros) and 56 on the reflection.

The scan's output is the list between the markers, byte for byte (the audit command is in the header of `TMD.lean`). [`tools/gen_lgammaf.py`](../tools/gen_lgammaf.py) checks each listed cell and sign against mpmath and writes the exceptions and both `Gen` modules.

## Interval version

`mathri_lgammaf_in` returns a strict enclosure `[lo, hi]` of `log |Γ(x)|` in every rounding mode (`LgammaSpec32In` in `Mathri/Lgamma/Spec.lean`; theorem `Mathri.Lgamma.lgInFn_spec` in [`Mathri/Lgamma/F32/IN/Spec.lean`](../Mathri/Lgamma/F32/IN/Spec.lean), instance in [`Mathri/Lgamma/F32/IN/Gen.lean`](../Mathri/Lgamma/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_lgammaf_cr` (`Mathri.TMD.lgammaf_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the paths of `mathri_lgammaf_cr`, whose error bound is proved in every mode, or the binary64 that `lgammaf_cr` lists for one of its 991 exceptions, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. Every listed cell lies above 2<sup>-149</sup> (`lgNearBig`, decided by the kernel), and so does every unlisted result, by the absolute part of the bound or `lgam_rel_ge`. `1` and `2` give `[+0, +0]`; from `x = 0x1.895f1cp121` the ends are `[max finite, +∞]`; `±0`, the negative integers and `±∞` give `[+∞, +∞]`, NaN NaN.

With FMA and to nearest `mathri_lgammaf_in` runs the kernel of [the cells of `_cr`](#the-cells-of-_cr-with-fma) and the neighbour test `Mathri.F32.nbrF32` (`K = 24·2^52 + 2^44`) where the kernel's value is above `2^-13` in magnitude (`Mathri/Lgamma/F32/IN/Quick.lean`, `lgQuickIn_spec`, in every mode); the program above, a cold function, takes the other inputs and the other modes, and is the FMA-free variant.

## The `p0` program

A work version, which no public name runs: the same binary64 with the last rounding `Mathri.F32.rndBIR` (a binary32 at least as close to `y` as `RN(y)`, with no rounding-mode guard), so within an ulp of `l` wherever `|y - l| ≤ ulp(l)/2` (`Mathri.F32.faithful_of_le`). That holds for every input the axiom does not list (`y` and `l` then share a cell of the 25-bit grid, half an ulp wide) and for a listed input with `|l| ≥ 81/(2^27 - 32)` by its cell, where `lgB ≤ (32·|l| + 81)·2^-52 ≤ 2^-25·|l|`. The other listed inputs, near the zeros of `log |Γ|`, are its exceptions (44 of them, `Mathri/Lgamma/F32/P0/Exc.lean`). `Mathri.Lgamma.F32.P0.Gen.any` proves it within an ulp in every mode (`lgP0Fn_spec`, `Mathri/Lgamma/F32/P0/Spec.lean`); unlike `mathri_tgammaf_p0` it depends on the axiom `Mathri.TMD.lgammaf_cell`, as `mathri_exp2m1f_p0` does on its own.

# `mathri_lgamma_*`: binary64 `lgamma`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing. Outside round-to-nearest the binary64 programs are those of [Directed modes](#interval-version-binary64).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `lgamma` | [-π/2, π/2] | 132 / 69.0 | 132 / 66.8 | 131 / 66.5 | 131 / 65.7 |
| | All (log-uniform) | 77.3 / 43.1 | 77.3 / 40.9 | 77.3 / 40.6 | 77.3 / 40.7 |
| glibc `lgamma` | [-π/2, π/2] | 126 / 67.0 | 159 / 123 | 159 / 123 | 159 / 122 |
| | All (log-uniform) | 67.5 / 40.5 | 69.7 / 43.1 | 69.8 / 43.4 | 69.6 / 43.1 |
| musl `lgamma` | [-π/2, π/2] | 131 / 75.5 | 130 / 73.7 | 130 / 73.6 | 129 / 73.4 |
| | All (log-uniform) | 69.3 / 40.9 | 69.0 / 39.4 | 69.1 / 39.3 | 69.0 / 39.3 |
| CORE-MATH `lgamma` | [-π/2, π/2] | 138 / 52.5 | 137 / 51.1 | 137 / 51.2 | 137 / 51.0 |
| | All (log-uniform) | 84.7 / 40.0 | 84.6 / 38.9 | 84.6 / 38.9 | 84.7 / 38.9 |
| GSL `gsl_sf_lngamma` | [-π/2, π/2] | 140 / 64.7 | 141 / 63.7 | 141 / 63.4 | 141 / 63.5 |
| | All (log-uniform) | 108 / 51.2 | 108 / 50.0 | 108 / 50.0 | 108 / 50.0 |
| Cephes `lgam` | [-π/2, π/2] | 133 / 97.7 | 132 / 96.9 | 132 / 96.2 | 132 / 96.4 |
| | All (log-uniform) | 111 / 70.4 | 115 / 78.3 | 113 / 75.8 | 115 / 76.6 |
| Metallic `lgamma` | [-π/2, π/2] | 166 / 84.0 | — | — | — |
| | All (log-uniform) | 2652 / 2583 | — | — | — |
| pxfm `f_lgamma` | [-π/2, π/2] | 136 / 55.8 | 136 / 55.3 | 137 / 55.4 | 137 / 55.2 |
| | All (log-uniform) | 114 / 52.9 | 114 / 52.1 | 114 / 52.1 | 114 / 52.0 |
| `mathri_lgamma_cr` | [-π/2, π/2] | 84.2 / 32.2<br>(97.8 / 47.1) | 199 / 200<br>(167 / 86.0) | 200 / 202<br>(166 / 86.2) | 204 / 206<br>(167 / 87.0) |
| | All (log-uniform) | 111 / 51.3<br>(131 / 58.1) | 243 / 240<br>(94.2 / 52.5) | 241 / 241<br>(94.2 / 52.7) | 247 / 243<br>(94.2 / 52.6) |
| `mathri_lgamma_cr_x2` | [-π/2, π/2] | 104 / 32.9<br>(122 / 41.6) | 213 / 110<br>(245 / 85.8) | 213 / 110<br>(246 / 86.0) | 214 / 109<br>(247 / 86.4) |
| | All (log-uniform) | 233 / 75.6<br>(260 / 84.1) | 330 / 167<br>(146 / 54.2) | 330 / 167<br>(146 / 54.3) | 332 / 167<br>(146 / 54.3) |
| `mathri_lgamma_cr_x4` | [-π/2, π/2] | 174 / 32.4<br>(199 / 39.7) | 301 / 73.1<br>(370 / 80.7) | 302 / 73.4<br>(370 / 80.5) | 314 / 76.0<br>(374 / 81.5) |
| | All (log-uniform) | 399 / 78.4<br>(451 / 89.2) | 514 / 125<br>(257 / 54.0) | 509 / 125<br>(256 / 54.1) | 522 / 128<br>(257 / 54.1) |
| `mathri_lgamma_cr_x8` | [-π/2, π/2] | 267 / 30.2<br>(326 / 37.8) | 438 / 53.6<br>(588 / 71.6) | 439 / 53.9<br>(588 / 71.5) | 452 / 54.9<br>(595 / 72.4) |
| | All (log-uniform) | 775 / 91.2<br>(877 / 104) | 951 / 118<br>(459 / 54.9) | 954 / 118<br>(459 / 55.0) | 966 / 119<br>(458 / 54.9) |
| `mathri_lgamma_p0` | [-π/2, π/2] | 78.8 / 28.2<br>(94.3 / 42.4) | 162 / 169<br>(155 / 56.6) | 163 / 169<br>(155 / 56.6) | 164 / 169<br>(155 / 56.6) |
| | All (log-uniform) | 78.6 / 36.1<br>(91.5 / 46.3) | 170 / 168<br>(82.8 / 45.4) | 170 / 168<br>(83.1 / 45.4) | 170 / 168<br>(83.0 / 45.4) |
| `mathri_lgamma_p0_x2` | [-π/2, π/2] | 95.6 / 29.0<br>(113 / 36.8) | 183 / 92.9<br>(198 / 56.3) | 183 / 93.5<br>(198 / 56.4) | 183 / 93.0<br>(198 / 56.3) |
| | All (log-uniform) | 130 / 40.1<br>(146 / 49.1) | 219 / 113<br>(127 / 44.2) | 220 / 113<br>(127 / 44.1) | 219 / 112<br>(127 / 44.1) |
| `mathri_lgamma_p0_x4` | [-π/2, π/2] | 161 / 29.2<br>(184 / 35.9) | 254 / 62.0<br>(271 / 51.2) | 254 / 62.0<br>(272 / 51.1) | 254 / 62.1<br>(271 / 51.2) |
| | All (log-uniform) | 203 / 38.1<br>(254 / 52.4) | 299 / 72.9<br>(212 / 41.9) | 299 / 73.0<br>(212 / 42.1) | 298 / 72.9<br>(212 / 41.9) |
| `mathri_lgamma_p0_x8` | [-π/2, π/2] | 243 / 26.8<br>(298 / 34.2) | 357 / 43.5<br>(388 / 44.2) | 357 / 43.4<br>(387 / 44.3) | 357 / 43.5<br>(387 / 44.4) |
| | All (log-uniform) | 369 / 40.8<br>(496 / 57.1) | 476 / 58.2<br>(367 / 43.4) | 476 / 58.2<br>(368 / 43.5) | 475 / 58.2<br>(367 / 43.3) |
| `mathri_lgamma_in` | [-π/2, π/2] | 86.8 / 35.6<br>(101 / 49.6) | 179 / 180<br>(185 / 91.0) | 179 / 180<br>(185 / 90.9) | 179 / 180<br>(185 / 90.9) |
| | All (log-uniform) | 125 / 52.8<br>(144 / 59.8) | 217 / 215<br>(107 / 58.8) | 217 / 215<br>(107 / 58.8) | 216 / 215<br>(107 / 58.9) |
| `mathri_lgamma_in_x2` | [-π/2, π/2] | 110 / 36.6<br>(127 / 44.7) | 211 / 107<br>(249 / 91.3) | 210 / 107<br>(249 / 91.4) | 210 / 107<br>(249 / 91.5) |
| | All (log-uniform) | 246 / 81.8<br>(273 / 90.7) | 329 / 166<br>(157 / 57.7) | 329 / 166<br>(157 / 57.7) | 328 / 166<br>(157 / 57.8) |
| `mathri_lgamma_in_x4` | [-π/2, π/2] | 182 / 35.6<br>(209 / 43.1) | 277 / 69.2<br>(361 / 80.7) | 276 / 69.3<br>(361 / 80.7) | 277 / 69.2<br>(361 / 80.7) |
| | All (log-uniform) | 413 / 84.4<br>(466 / 95.6) | 486 / 121<br>(256 / 55.3) | 486 / 121<br>(256 / 55.4) | 486 / 121<br>(256 / 55.5) |
| `mathri_lgamma_in_x8` | [-π/2, π/2] | 307 / 37.0<br>(369 / 45.0) | 417 / 52.5<br>(581 / 72.4) | 418 / 52.6<br>(581 / 72.5) | 418 / 52.6<br>(581 / 72.5) |
| | All (log-uniform) | 825 / 99.5<br>(935 / 113) | 932 / 117<br>(462 / 56.7) | 931 / 117<br>(462 / 56.6) | 932 / 117<br>(462 / 56.6) |

`mathri_lgamma_cr` is [correctly rounded](#correct-rounding-binary64) and `mathri_lgamma_in` a [strict enclosure](#interval-version-binary64), both on the axiom `Mathri.TMD.lgamma_tmd`.

## The quick kernel

On `-51/32 ≤ x < 77/32` `_cr`, `_in` and `_p0` run the reduction of [`tgamma`'s](tgamma.md#the-quick-kernel), `log |Γ(x)| = log Γ(y) - log |D + Dl|`, and out of it one more C function: for `_cr` the program for every input of [Correct rounding](#correct-rounding-binary64), for `_in` that of [Interval version](#interval-version-binary64), for `_p0` [the program with no axiom](#the-program-with-no-axiom).

- **The table** (`lgT` in `Mathri/Lgamma/F64/QuickData.lean`, [`tools/gen_gammaq.py`](../tools/gen_gammaq.py)): 64 rows of 16 words, a cell of `log Γ(y)` of width `1/32` and degree 10 as in `tgT`, a bound `E_i` of the kernel's error, here absolute, and a threshold `t_i ≥ 2^56·E_i`; certified as `tgT` is (`Mathri.Lgamma.F64.QuickOK.ok`).
- **The logarithm** (`Mathri/Lgamma/F64/QuickLn.lean`, `qLn`): the 256-entry table of the program for every input, `W = m·R - 1` exactly, a polynomial to `W^10` by Estrin's scheme, the high parts summed by two 2Sums: within `2^-66` absolutely on `2^-60 ≤ |D| ≤ 4` (`qLn_spec`).
- **The kernel** (`Mathri/Lgamma/F64/Quick.lean`): the cell less the logarithm by a 2Sum: `q + o` within `E_i` of `log |Γ(x)|`, `E_i` from `2^-59.4` at `y = 13/32` to `2^-62.8` at the other end (`lgQK_spec`).
- **`_cr`** (`lgQCr_spec` in `QuickFn.lean`): `q + (o - E_i)` and `q + (o + E_i)` have the same word; or cold. The bound is absolute, so the test fails oftener as `log |Γ(x)|` gets small, and always at `1` and `2`, whose `+0` the cold program returns.
- **`_in`** (`lgQIn_spec` in `IN/Quick.lean`): for `|q| > t_i`, the ends `q + (o ∓ w)`, `w` half an ulp of `q` less `E_i`, when they are neighbours; or cold.
- **`_p0`** (`lgQP0_spec`): `q + o` for `|q| > t_i`; or cold.

Out of the domain each program calls another one that is not cold, so that SPMD code runs it on its lanes together; the inputs of the domain that fail a test go to a cold copy, lane by lane. For `_p0` it is [`P0.GenFree`](#the-program-with-no-axiom), so that `_p0` rests on no axiom.

## The program with no axiom

`Mathri.Lgamma.F64.P0.GenFree` (the shell `lgIR` in `Mathri/Lgamma/F64/Fn.lean`) is faithful in round-to-nearest with no axiom, with FMA and without. `mathri_lgamma_p0` runs it behind [the quick kernel](#the-quick-kernel). Its programs are in `FnMid.lean` (the middle path), `FnZero.lean` (the zero cells) and `FnBig.lean` beside the shell, on the C functions of `FnPiece.lean`. It shares the cells, the products and Stirling's series of the binary64 `tgamma` and the logarithm kernel of `log2_cr` (`Mathri.Log2.l64KerN`, times `log 2` in double-double: `Mathri.Lgamma.lnK`). Its paths, by `x`:

    |x| < 2^-56:            -log |x|
    -17.5 < x < 8.5:        n = round(x), t = x - n; a zero cell near a zero of log |Γ|, else
                            log Γ(1 + t) from a cell ± log |Π|, Π the product to Γ(x)
    8.5 ≤ x ≤ 184:          log 2 · log2 Γ(x), Stirling's series of tgamma
    184 < x < 2^1015:       Stirling's series in natural logarithm          (+∞ from 2^1015)
    -184 < x ≤ -17.5:       log 2 · log2 |Γ(x)|, the reflection of tgamma
    x ≤ -184:               the reflection in natural logarithm

- **Below `2^-56`** (`Mathri/Lgamma/F64/Tiny.lean`): `|log |Γ(x)| + log |x|| ≤ 4|x|` (`tiny_real`), far below an ulp of `log |x| ≥ 38`: `-log |x|` from `lnK` is within an ulp (`lgTiny_spec`).
- **The middle path** (`-17.5 < x < 8.5`, `Mathri/Lgamma/F64/MidFn.lean`, `Mid*.lean`): `n = RN(x + 1.5·2^52) - 1.5·2^52`, `t = x - n` (exact). The index `2·(n + 17) + [x < n]` picks a zero cell (`Mathri/Lgamma/F64/ZTab.lean`); when `|x - c| ≤ ρ` for its center `c`, a polynomial in `x - c` (`c` a double-double, the first difference exact) gives `log |Γ(x)|` with an error relative to it (`zEv`, `ZCell.lean`, `ZEval.lean`): 28 cells cover the negative zeros from `-2.457` to `-15.99999`, 4 the zeros `1` and `2`. Outside them `|log |Γ(x)|| ≥ 1/64` (`Mathri/Lgamma/F64/Lower.lean`, by certificates of `log |Γ|` at the cells' ends, `Cert/Low.lean`), so an ulp of the result is at least `2^-58`, and an absolute error of `2^-59` suffices. There `log |Γ(x)| = log Γ(1 + t) + σ·log |Π|`: `log Γ(1 + t)` from one of 33 cells of width `1/32` (`Mathri/Lgamma/F64/L1.lean`, within `2^-60`; `(0, 0)` at `t = 0`), and `Π = (x - 1)…(x - n + 1)` for `n ≥ 1` (`σ = 1`, 7 slots) or `t·x·(x + 1)…(x - n - 1)` for `n ≤ 0` (`σ = -1`, 17 slots), as double-double products (`Mathri.Tgamma.ddChain`), then `log |Π| = lnK(|ph|) + pl/ph`. The two Fast2Sums put the larger term first by a comparison of magnitudes (`f2sS`), since the order of the terms is not known. `lgMid_spec`: within an ulp, on every input of the range with `|x| ≥ 2^-56` and no pole, `1` and `2` excepted (the shell returns `+0` there).
- **Stirling's series and the reflection to `±184`** (`Mathri/Lgamma/F64/Wrap.lean`): the double-double `log2 Γ(x)` of `tgamma`'s Stirling path (`tgStir_spec`, within `34·2^-60`) or `log2 |Γ(x)|` of its reflection (`tgX_spec`) times `log 2` in double-double, then rounded (`lgPos_spec`, `lgNeg_spec`).
- **From `184` up** (`Mathri/Lgamma/F64/BigFn.lean`, `Big.lean`, `BigSpec.lean`): `Φ = (y - 1/2)·log y - y + log(2π)/2 + 1/(12y) - 1/(360y³)` with `log y` from `lnK`, the products scaled by `2^-520` above `2^500` and back by `2^520` at the end; within `5·2^-50` of `log Γ(y)` from `184` on (`bg_stir`), and the result faithful (`lgBig_pos`). From `2^1015` on `log Γ(x)` is about `702x > 2^1024` (`lg_ovf`): `+∞` with the overflow flag.
- **From `-184` down** (`Mathri/Lgamma/F64/BigNeg.lean`): `log |Γ(x)| = -(Φ'(y) + E)`, `y = -x`, with `Φ'` the same series with `(y + 1/2)·log y` and `E = log |t| - log Γ(1 + t) - log Γ(1 - t) = log |sin πt| - log π` from the cells at `t` and `-t` (`t = x - round(x)`, or `1/2` from `2^51` on, where every non-integer binary64 is a half-integer); `lgBigN_spec`.

`±0` and the negative integers give `+∞` (divide-by-zero), `1` and `2` give `+0`, `±∞` give `+∞`, NaN gives NaN (ISO C Annex F, F.10.5.3; the integer test is `Mathri.Pow.yNotIntD` on the magnitude word). `Mathri.Lgamma.lgW_spec` (`Mathri/Lgamma/F64/P0/Spec.lean`) proves `LgammaSpec64 _ 0`: within an ulp of `log |Γ(x)|` on every input without a pole, or `+∞` where a value within an ulp of it lies past the largest finite binary64 (`Mathri.F64.Close64`), and the ends. `#print axioms` gives Lean's three.

Without FMA the chain for `n ≤ 0` is in two C functions, `lgamma_chainn_frame_nofma` holding the first 8 of its 17 factors: together they take a stack frame past a page on 8 lanes with AVX-512. `lgamma_cr` and `lgamma_in` split their chain in the same way. The tests (`tests/random_cm64.c`, `-DMATHRI_TEST_LGAMMA`, against CORE-MATH's `cr_lgamma` and MPFR's `mpfr_lgamma`) add inputs around the paths' bounds and within 50 ulp of each zero above; the largest error found is 0.557 ulp.

## Correct rounding (binary64)

`mathri_lgamma_cr` is `log |Γ(x)|` correctly rounded to nearest-even (`LgammaSpec64CR` in `Mathri/Lgamma/Spec.lean`), with the special values of `p0`, and `+∞` above `0x1.754d9278b51a7p+1014`, where `log Γ(x) > 2^1024`. The theorems are `Mathri.Lgamma.F64.CR.Gen.cr` and `crNoFma`, on the axiom `Mathri.TMD.lgamma_tmd`. Neither program has a `fail` node, so no run fails (`CertifiedLgammaCR.noFail`).

Behind [the quick kernel](#the-quick-kernel), the program for every input (`Mathri/Lgamma/F64/CR/Fn.lean`) returns the special values, then runs a fast path in double-doubles with Ziv's test, and an integer accurate path, called cold, where the test fails.

**The fast path** (`Fast.lean`, `FastPDef.lean`) computes `h + l ≈ log |Γ(x)|`, within `2^-66·|log |Γ(x)||` (in a zero cell plus `2^-73·|a₀|`, `a₀ = log |Γ(c)|`), and rounds it when `RN(h + (l - e))` and `RN(h + (l + e))` agree for `e = |h|·2^-65` (in a zero cell `|h|·2^-65 + |a₀|·2^-72`):

    |x| < 2^-56:                -log |x| - γ·x
    -17.5 < x < 8.5, x in one of 30 zero cells:  a₀ + u·H(u), u = x - c (exact)
    -17.5 < x < 8.5 else:       n = round(x), t = x - n, a cell of log Γ(1 + t),
                                ± the logarithm of the product to Γ(x)
    8.5 ≤ x < 2^52:             Stirling's series, 16 terms
    2^52 ≤ x:                   x·(log x - 1) - log x/2 + log(2π)/2, in units of 2^520
    x ≤ -17.5:                  the reflection: the cells at t and -t, log |t|, log y, Stirling at y = -x

The kernels (`FastKer.lean`) are 33 cells of `log Γ(1 + t)` of degree 12 with double-double leading coefficients (Estrin's scheme on the upper ones, then four double-double steps without renormalisation and one Fast2Sum), a logarithm with a 256-entry table (`2^-e` from the exponent bits, its terms summed by 2Sums and one Fast2Sum), and Stirling's series on it. The product of the middle path (`lgFastMid`) is taken only as far as `n` needs: none for `n = 1` (and `log |t|` alone for `n = 0`, `x - 1` for `n = 2`), one multiplication for `n = -1`, and all the slots of the chain (6 for `n ≥ 3`, 17 for `n ≤ -2`) beyond. The cells and zero cells are checked against Taylor models by the kernel (`FastCert`, `FastCheck.lean`), their data from `tools/gen_gamma64fast.py`. On a C prototype the test fails on about 0.037% of the inputs.

**The accurate path** (`lgamma_cell`; `Acc.lean` and `AccCell.lean`, `AccZero.lean`, `AccRel.lean`) is integer arithmetic: `L = log |Γ(x)|` in signed fixed point `2^-192`, by Taylor cells of `log Γ` (49 on `[1/2, 34]`), Stirling's series (19 terms, `1/y` by Newton's iteration) from 32 on, `log Γ(1 + x) - log |x|` on `|x| < 1/2`, the reflection below `-1/2`, and 28 cells around the negative zeros, with `pow`'s accurate logarithm. Every cell is a polynomial in a variable scaled to `[-1, 1]`, so its coefficients get smaller with the degree, and the tables (`LinPack.lean`) hold each in only the limbs it needs, sign-extended when read: 32 KB for the 49 cells and 16 KB for the 28. `L` is within `2^-124·|log |Γ(x)||` (`lgL_spec`), so it names the cell of the grid of binary64 values and midpoints (`Mathri.F64.g54`) holding `|L|`, which the axiom keeps the value away from; `_cr` rounds that cell to nearest. The certificates (`AccCert/`, `decide +kernel`) and data are generated by `tools/gen_gamma64cr.py`.

**The axiom** `Mathri.TMD.lgamma_tmd` (`Mathri/Lgamma/F64/CR/TMD.lean`): for a finite binary64 `x` that is no pole, other than `1` and `2`, with `x ≤ 0x1.754d9278b51a7p+1014`, no point of that grid lies within `2^-122·|log |Γ(x)||` of `|log |Γ(x)||`. It rests on CORE-MATH's list of hard-to-round cases (`lgamma.wc`), complete to about `2^-97`. `tools/tmd_gamma64.c` recomputes the 1,618,151 listed inputs of the domain with MPFR: the closest is at `2^-118.05`, 3.9 bits from the bound.

**Without FMA** (`crNoFma`) the fast path takes its exact products by Dekker's algorithm; the accurate path is the same integer program.

## Interval version (binary64)

`mathri_lgamma_in` returns a strict enclosure `[lo, hi]` of `log |Γ(x)|` (`LgammaSpec64In`; `Mathri.Lgamma.F64.IN.Gen.lgamma_in` and `lgamma_inNoFma`, on the same axiom, proved in `Mathri/Lgamma/F64/IN/Spec.lean`), and never fails (`lgInW_nofail`). `1` and `2` give `[+0, +0]`, the poles and `±∞` `[+∞, +∞]`, NaN NaN, and `x` above the overflow threshold `[max finite, +∞]`. Behind [the quick kernel](#the-quick-kernel), it is the program of `_cr` for every input with the fast path's test replaced by one that the whole interval `h + l ± e` lies between two neighbouring binary64s, and the accurate path's cell giving both ends (`Mathri.F64.cellInW`).

**Directed modes.** In round-down, round-up and round-toward-zero `mathri_lgamma_cr` returns the end of `mathri_lgamma_in` the mode selects (`Mathri.Dir64` in `Mathri.Registry.dirs64`), with the overflow flag above `0x1.754d9278b51a7p+1014` (`Mathri.Emit.Library.dirOverflow`).

Without FMA, `_cr`, `_p0` and `_in` first run a program of the caller's mode there, with no axiom ([`Mathri/Lgamma/F64/AnyMode/NoFma/`](../Mathri/Lgamma/F64/AnyMode/NoFma/)): `-log |x|` for `2^-1022 ≤ |x| < 2^-70` and `x·(log x - 1)` for `2^70 ≤ x < 2^880`, as `h + l` within 2<sup>-63</sup> relatively, and for `|x| < 4` the logarithm of the double-double of [`tgamma`'s quick kernel](tgamma.md#the-quick-kernel). `_p0` returns it faithfully rounded, `_cr` tries its rounding test and `_in` a two-ended one. Elsewhere, and where a test fails, they go on behind the mode switch.

