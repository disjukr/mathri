# `mathri_tgammaf_*`: binary32 `tgamma`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `tgammaf` | [-π/2, π/2] | 154 / 56.5 | 154 / 56.6 | 154 / 56.4 | 154 / 56.5 |
| | All (log-uniform) | 80.0 / 40.7 | 80.0 / 40.7 | 80.1 / 40.8 | 79.9 / 40.7 |
| glibc `tgammaf` | [-π/2, π/2] | 165 / 81.0 | 248 / 240 | 249 / 239 | 249 / 241 |
| | All (log-uniform) | 76.2 / 53.2 | 120 / 114 | 124 / 115 | 120 / 115 |
| musl `tgammaf` | [-π/2, π/2] | 152 / 85.7 | 152 / 85.7 | 152 / 86.3 | 152 / 85.7 |
| | All (log-uniform) | 77.0 / 48.4 | 76.7 / 47.5 | 76.6 / 47.6 | 76.8 / 47.7 |
| CORE-MATH `tgammaf` | [-π/2, π/2] | 62.7 / 36.0 | 62.7 / 36.1 | 62.6 / 36.0 | 62.6 / 36.0 |
| | All (log-uniform) | 41.9 / 31.0 | 41.8 / 30.9 | 41.7 / 31.0 | 41.6 / 31.1 |
| Cephes `gammaf` | [-π/2, π/2] | 106 / 64.4 | 106 / 63.6 | 106 / 64.0 | 106 / 63.7 |
| Metallic `tgammaf` | [-π/2, π/2] | 106 / 51.6 | 106 / 52.2 | 106 / 52.2 | 106 / 52.2 |
| | All (log-uniform) | 61.2 / 48.8 | 61.6 / 49.0 | 61.4 / 48.8 | 58.4 / 44.0 |
| pxfm `f_tgammaf` | [-π/2, π/2] | 98.0 / 32.3 | 97.8 / 32.4 | 97.7 / 32.6 | 97.9 / 32.4 |
| | All (log-uniform) | 64.3 / 30.4 | 63.9 / 30.5 | 64.3 / 30.4 | 64.3 / 30.4 |
| `mathri_tgammaf_cr` | [-π/2, π/2] | 43.6 / 8.8<br>(156 / 48.4) | 105 / 42.3<br>(144 / 42.9) | 105 / 42.2<br>(144 / 42.7) | 105 / 42.2<br>(144 / 42.9) |
| | All (log-uniform) | 50.7 / 40.8<br>(52.4 / 35.2) | 48.8 / 35.5<br>(51.9 / 35.1) | 48.8 / 35.4<br>(51.9 / 35.0) | 48.9 / 35.5<br>(51.9 / 35.1) |
| `mathri_tgammaf_cr_x4` | [-π/2, π/2] | 124 / 18.4<br>(158 / 23.7) | 124 / 18.5<br>(158 / 23.7) | 124 / 18.5<br>(158 / 23.7) | 124 / 18.5<br>(158 / 23.7) |
| | All (log-uniform) | 131 / 25.7<br>(141 / 26.6) | 131 / 25.9<br>(141 / 26.5) | 131 / 25.8<br>(141 / 26.6) | 131 / 26.0<br>(141 / 26.5) |
| `mathri_tgammaf_cr_x8` | [-π/2, π/2] | 190 / 16.4<br>(219 / 19.4) | 185 / 16.3<br>(219 / 19.4) | 185 / 16.3<br>(219 / 19.3) | 181 / 16.3<br>(219 / 19.4) |
| | All (log-uniform) | 202 / 20.0<br>(213 / 21.2) | 200 / 20.0<br>(214 / 21.1) | 200 / 20.0<br>(213 / 21.2) | 200 / 20.0<br>(213 / 21.2) |
| `mathri_tgammaf_cr_x16` | [-π/2, π/2] | 296 / 16.0<br>(329 / 18.3) | 297 / 16.1<br>(329 / 18.4) | 297 / 16.1<br>(330 / 18.3) | 297 / 16.1<br>(329 / 18.3) |
| | All (log-uniform) | 374 / 21.6<br>(403 / 23.4) | 376 / 21.6<br>(407 / 23.4) | 374 / 21.6<br>(403 / 23.3) | 377 / 21.6<br>(407 / 23.2) |
| `mathri_tgammaf_p0` | [-π/2, π/2] | 91.8 / 45.7<br>(110 / 46.2) | 96.8 / 41.2<br>(112 / 41.8) | 96.9 / 41.3<br>(112 / 42.0) | 96.7 / 41.2<br>(112 / 41.8) |
| | All (log-uniform) | 46.9 / 34.2<br>(48.2 / 34.2) | 52.5 / 34.5<br>(53.9 / 34.5) | 52.7 / 34.5<br>(53.8 / 34.5) | 52.8 / 34.6<br>(53.8 / 34.5) |
| `mathri_tgammaf_p0_x4` | [-π/2, π/2] | 101 / 15.9<br>(120 / 17.4) | 115 / 18.2<br>(135 / 20.0) | 115 / 18.2<br>(135 / 20.0) | 115 / 18.2<br>(135 / 20.0) |
| | All (log-uniform) | 112 / 22.1<br>(117 / 22.4) | 123 / 23.9<br>(128 / 23.9) | 123 / 23.8<br>(128 / 24.0) | 124 / 23.7<br>(128 / 24.1) |
| `mathri_tgammaf_p0_x8` | [-π/2, π/2] | 158 / 14.5<br>(165 / 15.4) | 178 / 16.8<br>(184 / 17.7) | 178 / 16.8<br>(184 / 17.7) | 178 / 16.7<br>(184 / 17.7) |
| | All (log-uniform) | 190 / 19.1<br>(190 / 19.3) | 206 / 20.9<br>(208 / 21.3) | 206 / 20.9<br>(209 / 21.2) | 206 / 20.9<br>(209 / 21.4) |
| `mathri_tgammaf_p0_x16` | [-π/2, π/2] | 266 / 14.5<br>(270 / 15.0) | 306 / 16.8<br>(315 / 17.3) | 306 / 16.9<br>(316 / 17.3) | 306 / 16.8<br>(315 / 17.3) |
| | All (log-uniform) | 370 / 20.9<br>(366 / 21.1) | 406 / 23.0<br>(402 / 23.3) | 406 / 23.0<br>(402 / 23.4) | 406 / 23.0<br>(404 / 23.2) |
| `mathri_tgammaf_in` | [-π/2, π/2] | 135 / 48.2<br>(172 / 49.8) | 123 / 42.3<br>(160 / 44.0) | 123 / 42.7<br>(160 / 43.9) | 123 / 42.3<br>(160 / 44.0) |
| | All (log-uniform) | 61.1 / 36.0<br>(63.8 / 36.5) | 60.6 / 35.6<br>(63.4 / 36.0) | 60.7 / 35.7<br>(63.3 / 35.8) | 60.7 / 35.7<br>(63.4 / 35.9) |
| `mathri_tgammaf_in_x4` | [-π/2, π/2] | 133 / 19.9<br>(168 / 25.4) | 133 / 19.9<br>(168 / 25.4) | 133 / 19.9<br>(167 / 25.4) | 133 / 19.9<br>(168 / 25.5) |
| | All (log-uniform) | 141 / 26.8<br>(151 / 27.5) | 141 / 26.8<br>(151 / 27.3) | 141 / 26.8<br>(150 / 27.4) | 141 / 26.7<br>(151 / 27.3) |
| `mathri_tgammaf_in_x8` | [-π/2, π/2] | 185 / 17.4<br>(226 / 20.6) | 185 / 17.4<br>(226 / 20.6) | 185 / 17.4<br>(226 / 20.6) | 185 / 17.4<br>(226 / 20.6) |
| | All (log-uniform) | 202 / 20.9<br>(220 / 22.6) | 202 / 20.9<br>(220 / 22.6) | 204 / 21.0<br>(218 / 22.6) | 202 / 21.0<br>(219 / 22.6) |
| `mathri_tgammaf_in_x16` | [-π/2, π/2] | 304 / 17.3<br>(341 / 19.5) | 299 / 17.1<br>(340 / 19.4) | 299 / 17.1<br>(340 / 19.4) | 299 / 17.1<br>(340 / 19.4) |
| | All (log-uniform) | 389 / 22.7<br>(417 / 24.4) | 386 / 22.5<br>(418 / 24.5) | 384 / 22.5<br>(417 / 24.6) | 383 / 22.6<br>(418 / 24.5) |

`mathri_tgammaf_cr` runs this program (`p0` to `p22` run the shorter one of [The `p0` program](#the-p0-program)) in the table above.

## Programs

Both programs compute `Γ(x)` in binary64 and round once to binary32 (`Mathri/Tgamma/F32/Fn.lean`). On the kernel's domain, `2^-128 < |x|`, `-42.5 ≤ x < 0x1.18522p5` (`35.04…`, the first `x` with `Γ(x)` above the largest binary32), the kernel (`kerM`) has two paths:

    |x| < 2^-18:  y = 1/x + (A·x - γ)                            A = γ²/2 + π²/12
    otherwise:    k = ⌊x - 5/2⌋,  t = x - k - 3                   exact, |t| ≤ 1/2
                  p = P(t) ≈ Γ(3 + t)                              P of degree 16, Horner's scheme
                  y = p·N/D

with `N = ∏_{j<k} (x - j - 1)` (for `k > 0`) and `D = ∏_{j<-k} (x + j)` (for `k < 0`), the other one `1`: `Γ(x)·D = Γ(3 + t)·N` (`Mathri.Tgamma.gamma_chain`). Every factor is exact (`x` is a multiple of `2^-41` there and each factor below 64 in magnitude). Where `-5 ≤ k ≤ 3` (`-2.5 ≤ x < 6.5`), `N` and `D` are balanced trees of 3 and 5 factors, each `1` past `k`. Otherwise one product `P` of the `|k|` factors serves as `N` or `D` by the sign of `k` (`prodBM`): with `c = |k| = 8q + r`, `q ≤ 5` blocks of 8 factors and `r ≤ 7` factors taken in reverse order, one test per block and per remainder factor. That keeps the masks of the SPMD versions few, and their stack frames under one page (2.8 KB at most, `x16`).

`P(t) = 2 + t·Q(t)`, `Q` the interpolant of `(Γ(3 + t) - 2)/t` at the 16 Chebyshev nodes of `[-1/2, 1/2]`, each coefficient rounded to binary64, from [`tools/gen_tgammaf.py`](../tools/gen_tgammaf.py) (`Mathri/Tgamma/F32/Data.lean`).

Every binary64 operation rounds in the caller's mode, and the proof bounds it in any mode: `Mathri.Tgamma.ker_spec` gives `|y - Γ(x)| ≤ 2^-48·|Γ(x)|` for `-2.5 ≤ x < 6.5` and `2^-46·|Γ(x)|` elsewhere on the domain, `2^-50·|Γ(x)|` on the small path:

- `P` lies within `2^-57` of `Γ(3 + t)` on `|t| ≤ 1/2`. The bound is a certificate on rationals that the kernel checks (`decide +kernel`, `Mathri/Tgamma/F32/Cert.lean`, `Cert/E<k>.lean`, `Cert/L.lean`, `Cert/G.lean`) against a Taylor model of `Γ(3 + h) = Γ(3)·exp(log Γ(3 + h) - log Γ(3))` on `|h| ≤ 1/2` (`Mathri.Tgamma.g3`): the model of `log Γ(c + h) - log Γ(c)` comes from its expansion in `ψ(c)` and the Hurwitz `ζ(k, c)` with FloatLib's enclosures (`Mathri/Real/LogGammaTM.lean`), the exponential from Taylor's polynomial (`Mathri/Real/TaylorModel.lean`); the difference to `P` is bounded on 32 pieces of `[-1/2, 1/2]`.
- Each product of `n` factors is a node of `n` leaves (`Mathri.Tgamma.ONode`, `Mathri/Tgamma/F32/Chain.lean`): relative error `(1 + 2u)^(n-1) - 1`, with an absolute term for the subnormal range that never applies. `Mathri.Tgamma.treeP_err` bounds any tree of them, `prodB_spec` (`Mathri/Tgamma/F32/Block.lean`) the blocked product, and `assemble` (`Mathri/Tgamma/F32/Err.lean`) the last product and quotient.
- The small path (`Mathri/Tgamma/F32/Tiny.lean`): `Γ(x) = Γ(3 + x)/(x(1 + x)(2 + x))` and the same Taylor model give `|Γ(x) - (1/x - γ + A·x)| ≤ 2^-53/|x|` for `|x| < 2^-18`.

With FMA, `mathri_tgammaf_cr` runs `Mathri.Tgamma.F32.CR.GenFma`, the same program with the 16 Horner steps of `P` one `fma` each (`Mathri.Exp10m1.hornerFM`; `TgWords.fma`). The bound of `hornerFM_err` is that of the two-rounding scheme, so `ker_spec`, the certificates, the exceptions and the axiom are shared, and the variant is correctly rounded in every mode as well. There is no product to split: the factors of `N` and `D` are exact.

Off the kernel's domain the result is a binary64 that rounds as `Γ(x)` does in every mode:

- `±2^200` (overflow) from `0x1.18522p5` on and for `0 < |x| < 2^-128`;
- `±2^-160`, of the sign of `Γ(x)`, below `-42.5`, where `|Γ(x)| < 2^-170`;
- the powers of two `±2^-k`, `40 < k ≤ 128`, where `1/x` is exact and the correction below half an ulp (`pow2M`). At `±2^-128`, `Γ(x) = ±2^128 - γ + …` lies just inside the largest cell: `pow2M` rounds there as `±2^200` does in every mode (`other_subR`, `Mathri/Tgamma/F32/Path.lean`), but raises no overflow where the mode rounds to `±maxR` (RD and RZ at `2^-128`).

`±0` give `±∞` (divide-by-zero), `+∞` gives `+∞`, NaN gives NaN, `-∞` and the negative integers give NaN (invalid) (`endsF`, `Mathri/Tgamma/F32/Ends.lean`). The test for a negative integer comes before the kernel, which would divide by zero there. Neither program has an FMA: the same program serves the ladder with FMA and the FMA-free one.

## The `p0` program

`mathri_tgammaf_p0` (`Mathri.Tgamma.F32.P0.Gen`; with FMA `Mathri.Tgamma.F32.P0.GenFma`, one `fma` per Horner step) is the kernel of `cr` with a shorter polynomial and the last rounding `Mathri.F32.rndBIR` (as in `mathri_erff_p0`, [erff.md](erff.md#the-p0-program)): `P(t) = 2 + t·Q(t)` with `Q` of 8 coefficients instead of 16 (`Mathri/Tgamma/F32/P0/Data.lean`, written by `tools/gen_tgammaf_q.py`), within `2^-26.7` of `Γ(3 + t)` on `|t| ≤ 1/2`. The kernel then lies within `2^-46 + 2·ep` of `Γ(x)`, with `ep = 2^-27` the relative error of the polynomial (`PolyOKe`, `ker_spec_gen` in `Mathri/Tgamma/F32/Core.lean`), which is below `2^-25`, so rounding it is within an ulp (`tgP0Fn_spec` in `Mathri/Tgamma/F32/P0/Spec.lean`). It is faithful in every rounding mode with no axiom and no rounding-mode guard (`Mathri.Tgamma.F32.P0.Gen.any`), and has no exceptions' hash lookup. Where `|Γ(x)|` exceeds the largest binary32 its promise is the overflow of the mode (`Mathri.Tgamma.Ovf`). The names `mathri_tgammaf_p0` to `p22` run it, with FMA and without; the longer polynomial stays in `cr`.

## The cells of `_cr` with FMA

With FMA, `mathri_tgammaf_cr` in round-to-nearest takes 44 cells of width `1/8` on `-2.4375 < x < 3.0625` (`Mathri.Tgamma.F32.CR.Estrin.Gen`, written by [`tools/gen_tgammaf_estrin.py`](../tools/gen_tgammaf_estrin.py)):

    s = x + 1.5·2^20,  i = word(s) - (word(1.5·2^20) - 19)      the cell centred on (i - 19)/8, i < 44
    n = (s + 1.5·2^23) - 13.5·2^20,  t = x - n                  the integer nearest to the centre
    g = c0 + c1·h + … + c13·h^13                                Estrin's scheme with FMA, h = x - (s - 1.5·2^20)
    d = i < 24 ? t : 1
    (float)(g·(1/d))

Next to a pole `n ≤ 0` the polynomial is that of `Γ(x)·(x - n)`, elsewhere that of `Γ(x)`. The choice of `d` is a select, and the reciprocal runs beside the polynomial. The inputs with `|t| ≤ 2^-18` (the integers, their neighbours and the tiny inputs), those outside the cells and the other modes run the program above as a cold function (`tgammaf_cr_slow`).

The result is within `2^-48` of `Γ(x)`, relative, the margin of `Mathri.TMD.tgammaf_cell` there, and the inputs which that axiom lists are checked one by one: no exceptions. The checks compare the coefficients, times the factors `t + a` of the recurrence, with one Taylor model of `Γ(3 + t)` on `|t| ≤ 9/16` (`Wide`, `Check`; the literal in `G`). `mathri_lgammaf_cr` shares the reduction (`Red`; [lgamma.md](lgamma.md#the-cells-of-_cr-with-fma)).

Its effect, on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18.1.3, `-O3 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; round-to-nearest, `|x| ≤ π/2`, latency / throughput. Each cell is the minimum of ten runs, five in each of two link orders. The latencies vary by up to 19% between runs; three to five of the ten throughputs of each program were between 1.15 and 2.03 times the minimum. The new program was timed as printed from Lean, before `c/` had it.

| Function | CORE-MATH | `cr`, before (`cr_all`) | `cr` |
| --- | ---: | ---: | ---: |
| `tgammaf` | 61.3 / 38.0 | 114.5 / 46.6 | 39.5 / 13.1 |

The SPMD versions run the program for every input alone: a lane that leaves the new path would run it by itself, and outside round-to-nearest every lane would.

The printed C agrees with CORE-MATH on all 2<sup>32</sup> inputs in round-to-nearest.

## Correct rounding

`mathri_tgammaf_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_erff_cr` ([erff.md](erff.md#correct-rounding), [cellpoly.md](cellpoly.md)): the kernel's value lies within `b(x)` of `Γ(x)`, `b(x) = 2^-50|Γ(x)|` for `|x| < 2^-18`, `2^-48|Γ(x)|` for `-2.5 ≤ x < 6.5` and `2^-46|Γ(x)|` elsewhere, and the axiom `Mathri.TMD.tgammaf_cell` (`Mathri/Tgamma/F32/CR/TMD.lean`) says that this interval lies in one cell of the 25-bit grid (binary32 values and their midpoints), which rounds as `Γ(x)` does in every mode (`Mathri.F32.isRound_of_cell_signed`), except at 138 listed inputs. These, and the integers `1 … 14` (where `Γ(x) = (x - 1)!` is a binary32), are exceptions (152) that return a binary64 inside the cell, of the sign of `Γ(x)` (the integers exactly), read through a perfect hash of the word (`tools/exhash.py`).

`Mathri.Tgamma.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`TgammaSpec32RM`: within the binary32 range, rounded as `Γ(x)`; past it, the overflow of the mode), and `Gen.cr` keeps the family's promise in round-to-nearest. The directed modes are in `Mathri.Registry.crModes32`. `#print axioms` gives Lean's three and `Mathri.TMD.tgammaf_cell`.

The axiom comes from [`tools/tmd_tgammaf_cell.c`](../tools/tmd_tgammaf_cell.c) `50 48 46`: every binary32 of the kernel's domain, first in double-double (the kernel's algorithm with a polynomial of degree 32, within `2^-100`), then with MPFR (`Γ` enclosed at 64 bits, then at 160 bits) for the inputs whose double-double value, widened by `b(x)`, meets the grid. 138 inputs listed, all of them sent to MPFR, in 393 s on 10 threads of an Apple M4.

## Interval version

`mathri_tgammaf_in` returns a strict enclosure `[lo, hi]` of `Γ(x)` in every rounding mode (`TgammaSpec32In` in `Mathri/Tgamma/Spec.lean`; theorem `Mathri.Tgamma.tgInFn_spec` in [`Mathri/Tgamma/F32/IN/Spec.lean`](../Mathri/Tgamma/F32/IN/Spec.lean), instances in [`Mathri/Tgamma/F32/IN/Gen.lean`](../Mathri/Tgamma/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_tgammaf_cr` (`Mathri.TMD.tgammaf_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_tgammaf_cr` (with FMA, or the FMA-free one: one proof over `TgWords`), or the binary64 that `tgammaf_cr` lists for one of its 152 exceptions, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. The integers 1 to 14 are exceptions with exact values: their arm takes the ends by `tail3IR` (two comparisons), which gives `[(n-1)!, (n-1)!]`. The kernel reaches results below 2<sup>-150</sup> (`x < -38`): the two lowest cells give `[+0, 2^-149]` or `[-2^-149, -0]` ([`Mathri/Tgamma/F32/IN/Tail.lean`](../Mathri/Tgamma/F32/IN/Tail.lean)), as does `x < -42.5` by the sign of `Γ`. Overflow (`x ≥ 0x1.18522p5`, `0 < x ≤ 2^-128`) gives `[max finite, +∞]`, `-2^-128 ≤ x < 0` `[-∞, -max finite]`; `±0` give `[±∞, ±∞]`, the negative integers, `-∞` and NaN NaN, `+∞` `[+∞, +∞]`.

**The cells of `_cr`** (`Mathri.Tgamma.F32.IN.Gen.certified`, `Mathri/Tgamma/F32/IN/Quick.lean`): to nearest, with FMA, the kernel of [the cells of `_cr`](#the-cells-of-_cr-with-fma), within `2^-48` relatively (`tgKer_spec`), and the neighbour test `Mathri.F32.nbrF32` with `K = 24·2^52 + 2^32`; the program above, a cold function, takes the inputs outside the cells, those that fail the test and the other modes (`tgQuickIn_spec`, in every mode). In scalar code it takes 0.23 times the cycles on `[-π/2, π/2]` (over all bit patterns, most of them outside the cells, 1.18 times). In an SPMD version each lane would read a row of 14 coefficients, so those run the program above, `certifiedFull` (`Mathri.Registry.inSpmd`).

# `mathri_tgamma_*`: binary64 `tgamma`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing. Outside round-to-nearest the `p0` programs run behind the rounding-mode guard, without FMA only where [the quick kernel](#the-quick-kernel) does not decide, and `_cr` takes the ends of `_in`.

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `tgamma` | [-π/2, π/2] | 153 / 58.2 | 153 / 58.0 | 153 / 58.1 | 153 / 58.1 |
| | All (log-uniform) | 33.2 / 22.2 | 33.2 / 22.1 | 33.2 / 22.2 | 33.2 / 22.2 |
| glibc `tgamma` | [-π/2, π/2] | 185 / 88.1 | 268 / 260 | 268 / 260 | 268 / 260 |
| | All (log-uniform) | 59.6 / 48.1 | 101 / 96.3 | 104 / 98.9 | 101 / 96.2 |
| musl `tgamma` | [-π/2, π/2] | 145 / 84.5 | 145 / 84.5 | 145 / 84.5 | 146 / 83.7 |
| | All (log-uniform) | 39.4 / 28.9 | 39.1 / 28.1 | 39.1 / 28.0 | 39.1 / 28.0 |
| CORE-MATH `tgamma` | [-π/2, π/2] | 131 / 70.2 | 130 / 70.1 | 130 / 70.2 | 130 / 70.0 |
| | All (log-uniform) | 39.4 / 29.3 | 39.0 / 28.8 | 39.2 / 28.9 | 39.1 / 28.7 |
| GSL `gsl_sf_gamma` | [-π/2, π/2] | 193 / 67.4 | 195 / 67.2 | 193 / 67.2 | 195 / 67.5 |
| | All (log-uniform) | 86.8 / 42.5 | 113 / 47.7 | 86.8 / 42.2 | 113 / 47.5 |
| Cephes `gamma` | [-π/2, π/2] | 74.5 / 51.4 | 74.7 / 51.8 | 74.7 / 51.8 | 74.2 / 51.7 |
| | All (log-uniform) | 133 / 97.6 | 132 / 94.7 | 133 / 97.2 | 131 / 94.9 |
| Metallic `tgamma` | [-π/2, π/2] | 168 / 99.5 | — | — | — |
| | All (log-uniform) | 100 / 66.7 | — | — | — |
| pxfm `f_tgamma` | [-π/2, π/2] | 130 / 46.2 | 130 / 45.9 | 131 / 46.2 | 130 / 46.1 |
| | All (log-uniform) | 44.0 / 35.2 | 43.9 / 35.0 | 43.9 / 35.2 | 44.1 / 35.1 |
| `mathri_tgamma_cr` | [-π/2, π/2] | 69.8 / 19.9<br>(84.5 / 30.3) | 179 / 180<br>(107 / 53.0) | 180 / 180<br>(107 / 53.2) | 186 / 185<br>(107 / 53.5) |
| | All (log-uniform) | 51.8 / 31.9<br>(53.3 / 32.7) | 167 / 163<br>(74.5 / 67.5) | 167 / 164<br>(75.0 / 67.7) | 167 / 168<br>(74.8 / 68.3) |
| `mathri_tgamma_cr_x2` | [-π/2, π/2] | 97.1 / 22.6<br>(105 / 29.4) | 210 / 107<br>(159 / 54.5) | 210 / 108<br>(159 / 54.4) | 212 / 108<br>(160 / 54.9) |
| | All (log-uniform) | 90.8 / 32.4<br>(92.6 / 33.4) | 186 / 95.2<br>(144 / 69.2) | 186 / 95.3<br>(144 / 69.4) | 187 / 95.3<br>(143 / 69.4) |
| `mathri_tgamma_cr_x4` | [-π/2, π/2] | 147 / 22.8<br>(163 / 28.0) | 279 / 67.0<br>(260 / 53.8) | 280 / 67.1<br>(261 / 54.1) | 290 / 69.6<br>(262 / 54.4) |
| | All (log-uniform) | 158 / 29.1<br>(165 / 30.6) | 263 / 63.3<br>(275 / 64.1) | 263 / 63.4<br>(275 / 64.2) | 274 / 66.0<br>(280 / 64.6) |
| `mathri_tgamma_cr_x8` | [-π/2, π/2] | 201 / 20.8<br>(245 / 26.4) | 352 / 44.3<br>(423 / 50.0) | 352 / 44.2<br>(424 / 49.9) | 365 / 45.3<br>(426 / 50.4) |
| | All (log-uniform) | 271 / 29.9<br>(296 / 32.7) | 408 / 50.4<br>(500 / 61.2) | 409 / 50.4<br>(503 / 61.3) | 421 / 51.6<br>(508 / 61.3) |
| `mathri_tgamma_p0` | [-π/2, π/2] | 63.6 / 15.2<br>(76.8 / 23.7) | 145 / 145<br>(94.4 / 27.8) | 145 / 145<br>(94.4 / 27.8) | 145 / 145<br>(94.4 / 27.8) |
| | All (log-uniform) | 35.0 / 29.2<br>(36.9 / 29.9) | 127 / 124<br>(67.7 / 59.1) | 126 / 124<br>(67.8 / 59.2) | 127 / 124<br>(67.8 / 59.1) |
| `mathri_tgamma_p0_x2` | [-π/2, π/2] | 83.4 / 14.4<br>(92.0 / 22.1) | 160 / 82.2<br>(120 / 30.1) | 161 / 82.2<br>(120 / 30.1) | 160 / 82.3<br>(120 / 30.1) |
| | All (log-uniform) | 86.1 / 33.0<br>(86.8 / 33.4) | 163 / 82.3<br>(129 / 61.6) | 163 / 82.1<br>(129 / 61.9) | 163 / 82.3<br>(129 / 61.7) |
| `mathri_tgamma_p0_x4` | [-π/2, π/2] | 123 / 14.9<br>(138 / 20.3) | 211 / 50.6<br>(176 / 28.2) | 211 / 50.7<br>(176 / 28.2) | 211 / 50.7<br>(177 / 28.2) |
| | All (log-uniform) | 120 / 22.8<br>(125 / 23.9) | 205 / 48.1<br>(233 / 52.8) | 205 / 48.1<br>(233 / 52.8) | 204 / 48.0<br>(233 / 52.8) |
| `mathri_tgamma_p0_x8` | [-π/2, π/2] | 157 / 14.4<br>(194 / 19.7) | 254 / 30.7<br>(294 / 36.2) | 254 / 30.7<br>(293 / 36.1) | 254 / 30.7<br>(293 / 36.0) |
| | All (log-uniform) | 172 / 18.8<br>(181 / 20.0) | 276 / 33.1<br>(285 / 34.9) | 276 / 33.1<br>(286 / 34.9) | 276 / 33.2<br>(286 / 34.9) |
| `mathri_tgamma_p3` | [-π/2, π/2] | 60.3 / 13.6<br>(66.5 / 13.6) | 138 / 139<br>(94.4 / 27.8) | 138 / 139<br>(94.4 / 27.8) | 138 / 139<br>(94.4 / 27.8) |
| | All (log-uniform) | 34.7 / 28.9<br>(36.5 / 29.7) | 126 / 124<br>(67.9 / 59.2) | 126 / 124<br>(67.8 / 59.4) | 126 / 124<br>(67.8 / 59.3) |
| `mathri_tgamma_p3_x2` | [-π/2, π/2] | 82.2 / 11.1<br>(89.3 / 12.5) | 156 / 78.9<br>(120 / 29.7) | 156 / 78.8<br>(120 / 29.8) | 155 / 78.9<br>(120 / 29.8) |
| | All (log-uniform) | 85.6 / 33.0<br>(86.5 / 33.1) | 163 / 82.1<br>(129 / 61.5) | 163 / 82.1<br>(128 / 61.7) | 163 / 82.1<br>(129 / 61.5) |
| `mathri_tgamma_p3_x4` | [-π/2, π/2] | 115 / 11.3<br>(124 / 13.0) | 203 / 48.6<br>(181 / 28.6) | 204 / 48.6<br>(183 / 28.4) | 203 / 48.5<br>(182 / 28.6) |
| | All (log-uniform) | 119 / 22.4<br>(121 / 22.9) | 204 / 47.8<br>(232 / 52.8) | 204 / 47.8<br>(233 / 52.8) | 204 / 47.7<br>(232 / 53.0) |
| `mathri_tgamma_p3_x8` | [-π/2, π/2] | 138 / 11.6<br>(144 / 12.3) | 230 / 27.8<br>(236 / 28.6) | 230 / 27.7<br>(235 / 28.6) | 230 / 27.8<br>(235 / 28.6) |
| | All (log-uniform) | 161 / 17.6<br>(165 / 18.1) | 266 / 32.4<br>(270 / 32.8) | 265 / 32.4<br>(269 / 32.8) | 266 / 32.3<br>(271 / 32.8) |
| `mathri_tgamma_in` | [-π/2, π/2] | 72.0 / 21.8<br>(86.8 / 32.0) | 161 / 162<br>(128 / 56.8) | 161 / 162<br>(128 / 56.8) | 161 / 162<br>(128 / 56.7) |
| | All (log-uniform) | 51.3 / 31.5<br>(52.9 / 32.2) | 143 / 142<br>(75.4 / 65.6) | 143 / 141<br>(77.7 / 65.8) | 143 / 142<br>(136 / 131) |
| `mathri_tgamma_in_x2` | [-π/2, π/2] | 101 / 25.9<br>(109 / 32.3) | 208 / 107<br>(173 / 60.9) | 208 / 107<br>(173 / 61.0) | 208 / 106<br>(173 / 60.9) |
| | All (log-uniform) | 92.6 / 33.3<br>(94.0 / 34.3) | 184 / 95.0<br>(143 / 69.0) | 184 / 94.9<br>(145 / 69.5) | 184 / 94.9<br>(227 / 115) |
| `mathri_tgamma_in_x4` | [-π/2, π/2] | 154 / 25.5<br>(170 / 30.9) | 258 / 64.4<br>(255 / 55.6) | 258 / 64.3<br>(255 / 55.9) | 258 / 64.2<br>(255 / 55.7) |
| | All (log-uniform) | 164 / 30.6<br>(169 / 32.2) | 242 / 60.3<br>(264 / 63.1) | 242 / 60.4<br>(266 / 63.8) | 242 / 60.3<br>(359 / 87.1) |
| `mathri_tgamma_in_x8` | [-π/2, π/2] | 217 / 23.8<br>(257 / 29.1) | 335 / 43.1<br>(426 / 52.1) | 334 / 43.0<br>(426 / 52.2) | 334 / 43.0<br>(425 / 52.1) |
| | All (log-uniform) | 286 / 32.3<br>(306 / 35.3) | 383 / 47.8<br>(504 / 62.8) | 384 / 47.6<br>(512 / 63.5) | 384 / 47.7<br>(623 / 77.3) |

`mathri_tgamma_cr` is [correctly rounded](#correct-rounding-binary64) and `mathri_tgamma_in` a [strict enclosure](#interval-version-binary64), both on the axiom `Mathri.TMD.tgamma_tmd`.

## The quick kernel

On `-51/32 ≤ x < 77/32` (`|x| ≤ π/2` included) `_cr`, `_in`, `_p0` and `_p3` run one reduction and one table, with no branch on the integer part, and out of it one more C function: for `_cr` the program for every input of [Correct rounding](#correct-rounding-binary64), for `_in` that of [Interval version](#interval-version-binary64), for `_p0` and `_p3` [the program with no axiom](#the-program-with-no-axiom). The reduction (`Mathri/Lgamma/F64/QuickRed.lean`, shared with [`lgamma`](lgamma.md#the-quick-kernel)):

    s = x + 1.5·2^47,  j = word(s) - (word(1.5·2^47) - 51)     j < 128, or cold
    z = x - (s - 1.5·2^47)                                     exact, |z| ≤ 1/64
    d₁ = j < 64 ? x : 1,   d₂ = j < 32 ? x + 1 : 1             D + Dl = d₁·d₂ exactly; |D| > 2^-60, or cold
    y = x, x + 1 or x + 2, in the cell i = j mod 32 or j - 64  Γ(y) = Γ(x)·(D + Dl), 13/32 ≤ y < 77/32

- **The table** (`tgT` in `Mathri/Lgamma/F64/QuickData.lean`, [`tools/gen_gammaq.py`](../tools/gen_gammaq.py)): 64 rows of 16 words, one row a cell of width `1/32`: a polynomial of degree 10, its two leading coefficients double-doubles, a bound `E_i` of the kernel's error and the word `K_i` of the neighbour test. The kernel certifies each cell against `Γ` by Taylor models of `log Γ` (`QuickCert/`, `Mathri.Lgamma.qTgOK`), and the rounding errors, `E_i` and `K_i` in rational arithmetic (`Mathri.Tgamma.F64.QuickOK.ok`).
- **The kernel** (`Mathri/Tgamma/F64/Quick.lean`): the cell `h + l` (`Mathri.Lgamma.qCell`: Estrin's scheme on the upper coefficients, one Fast2Sum), then `q = h·r`, `r = RN(1/D)`, and `o = ((h - q·D) - q·Dl + l)·r` (`qDiv`). `q + o` is within `E_i·|q|` of `Γ(x)`, `E_i` from `2^-57.8` at `y = 13/32` to `2^-62.2` from `y = 1.5` on (`tgQK_spec`).
- **`_cr`** (`tgQCr_spec` in `QuickFn.lean`): `q + (o - e)` and `q + (o + e)`, `e = |q|·E_i`, have the same word, which is then `RN(Γ(x))` (`Mathri.Lgamma.quick_rn`); or cold.
- **`_in`** (`tgQIn_spec`): the ends `q + (o ∓ w)`, `w` half an ulp of `q` less `K_i`'s share, when they are neighbours (`Mathri/F64/NbrS.lean`); or cold.
- **`_p0`** (`tgQP0_spec`): `q + o`, within an ulp.
- **`_p3`** (`Mathri/Tgamma/F64/P3/Fn.lean`): the high parts of the same coefficients in plain binary64, one division by `D`: within `4·2^-53` for the cell and `7.1·2^-53` in all, `2^3` ulp (`tgP3K_spec`).

Without FMA the exact products are Dekker's and the proofs are the same (`nf`). Out of the domain each program calls another one that is not cold, so that SPMD code runs it on its lanes together: `_cr` and `_in` theirs for every input, `_p0` and `_p3` [`P0.GenFree`](#the-program-with-no-axiom), so that they rest on no axiom. Only the inputs of the domain that fail a test go to a cold copy, lane by lane.

## The program with no axiom

`Mathri.Tgamma.F64.P0.GenFree` (the shell `tgIR` in `Mathri/Tgamma/F64/Fn.lean`) is faithful in round-to-nearest with no axiom, with FMA and without. `mathri_tgamma_p0` and `mathri_tgamma_p3` run it behind [the quick kernel](#the-quick-kernel). Its programs are in `FnMid.lean` (the middle path) and `FnEnds.lean` beside the shell; the cell, the logarithm, the series and the chain step are C functions (`tgCellIR`, `tgL2kIR`, `tgStirIR`, `ddStepIR`), each printed once. It has four paths, by `|x|`:

    |x| < 2^-56:          RN(1/x)                                       (±∞ for |x| ≤ 2^-1024)
    2^-56 ≤ |x| < 8.5:    n = round(x), t = x - n;  Γ(1 + t) from a cell, then the chain to Γ(x)
    8.5 ≤ x < 172:        2^(log2 Γ(x)), Stirling's series                (+∞ from 172)
    -184 < x ≤ -8.5:      ±2^(log2 |Γ(x)|), the reflection                (±0 below -184)

- **Below `2^-56`** (`Mathri/Tgamma/F64/Tiny.lean`): `1/x - 2 ≤ Γ(x) < 1/x` for `0 < x ≤ 1/4` (and its mirror, `Mathri.Real.gamma_small_pos`, `gamma_small_neg`), and `|Γ(x)| > 2^55` there, where an ulp is at least 4: `RN(1/x)` is within an ulp (`tgDiv_spec`). From `|x| ≤ 2^-1024` on (`x` subnormal, the magnitude word at most `2^50`), `|Γ(x)| > 2^1024 - 2` and the program returns `±∞` with the overflow flag (`tgInf_spec`).
- **The middle path** (`2^-56 ≤ |x| < 8.5`, `Mathri/Tgamma/F64/MidFn.lean`, `Mid.lean`): `n = RN(x + 1.5·2^52) - 1.5·2^52`, `t = x - n` (exact, `|t| ≤ 1/2`), `Γ(1 + t)` as a double-double from one of 33 cells of width `1/32` (`k = round(32t)`, `z = 32t - k`, a polynomial of degree 11 in `z` whose two leading coefficients are double-doubles, within `2^-57·Γ(1 + t)`; [`tools/gen_tgamma64.py`](../tools/gen_tgamma64.py), certificates `Mathri/Tgamma/F64/Cert/C<j>.lean`), then `Γ(x) = Γ(1 + t)·(x - 1)…(x - n + 1)` for `n ≥ 1`, or `Γ(1 + t)/(t·x·(x + 1)…(x - n - 1))` for `n ≤ 0`, as double-double products over 8 slots (`Mathri.Tgamma.ddChain`) and a double-double quotient (`ddDiv`). `tgMid_spec`: within an ulp.
- **Stirling's series** (`8.5 ≤ x < 172`, `Mathri/Tgamma/F64/Stir*.lean`): `log2 Γ(x) ≈ (x - 1/2)·log2 x - x/ln 2 + log2(2π)/2 + S(4/x)/ln 2`, with `log2 x` from the kernel of `log2_cr` (`Mathri.Log2.l64KerN`) and `S(q)`, `q = 4/x`, the first 11 terms of the correction `Σ B_2k/(2k(2k-1)x^(2k-1))` (an odd polynomial of degree 21 in `q`, its coefficients rounded to binary64; `Mathri/Real/StirlingK.lean` bounds the remainder, and `stir_log2` puts the series within `2^-59` from `x = 8.5` on). The sum `th + tl` lies within `34·2^-60` of `log2 Γ(x)` (`tgStir_spec`), and the power of two of `rootn` (`Mathri.Pow.pdScale`, the kernel of `exp2`) is within an ulp of `2^(th + tl)` (`tgExp_spec`, from `Mathri.Pow.pd_main`). `Γ(172) = 171! > 2^1024` (`gamma_ge_172`): `+∞` with the overflow flag from `172` on.
- **The reflection** (`-184 < x ≤ -8.5`, `Mathri/Tgamma/F64/Neg*.lean`): with `x = n + t`, `y = -x`, `Γ(x) = (-1)^n·Γ(1 + t)Γ(1 - t)/(t·y·Γ(y))` (`gamma_refl`). `Γ(1 + t)` and `Γ(1 - t)` come from the cells at `t` and `-t` (no second reduction), their product as a double-double, divided by `|t|·y`: `Q`, within `(2^-56 + 2^-82)·Q` (`tgQ_spec`). `log2 |Γ(x)| = log2 Q - log2 Γ(y)`, with `log2 Q` from the same logarithm kernel and `log2 Γ(y)` from the Stirling path, within `63·2^-60` (`tgX_spec`); then the same power of two, with the sign of `(-1)^n·t` (the last bit of `RN(x + 1.5·2^52)` is the parity of `n`). Below `-184` a non-integer binary64 is at least `2^-45` from an integer, so `|Γ(x)| ≤ π/(2^-44·Γ(1 - x)) < 2^-1074` (`Mathri.Real.abs_gamma_le_refl`, `184! > 2^1123`): `+0` with the underflow flag.

`±0` give `±∞` (divide-by-zero), `+∞` gives `+∞`, NaN gives NaN, `-∞` and the negative integers give NaN (invalid) (ISO C Annex F, F.10.5.4; the integer test is `Mathri.Pow.yNotIntD` on the magnitude word). `Mathri.Tgamma.tgW_spec` (`Mathri/Tgamma/F64/P0/Spec.lean`) proves `TgammaSpec64 _ 0`: within an ulp of `Γ(x)` on every input without a pole, or `±∞` where a value within an ulp of it lies past the largest finite binary64 (`Mathri.F64.Close64`), and the ends. `#print axioms` gives Lean's three.

## The first `p4` program

`Mathri.Tgamma.F64.P4.Gen` (FMA and FMA-free) is within `2^4` ulp in round-to-nearest, with no axiom; `mathri_tgamma_p4` runs `_p3` now, and this program is no longer printed as C. It is the shell of `p0` (`tgIRm` in `Mathri/Tgamma/F64/Fn.lean`, the same paths below `2^-56` and from `8.5` on) with another middle path (`Mathri/Tgamma/F64/P4/Fn.lean`, `tgMidD`): the double-double cell of `p0` (`tgGc`, `Γ(1 + t)` within `2^-57`) is rounded to a double `gh = RN(g₁ + g₂)` (within `2^-51·Γ(1 + t)`), the chain of at most eight factors is plain doubles (`dChain`: `gh·(x - 1)…(x - (n - 1))` for `n ≥ 1`, `t·x…(x + (-n - 1))` for `n ≤ 0`), and below `1/2` one division `RN(gh/den)`. No `fma`, no error-free transformation, so both ladders run the same middle path. Each rounding costs `2^-53` relative: the cell `4`, the chain up to `8`, the quotient `1`, so `13·2^-53·|Γ| ≤ 16 ulp` (`tgMidD_spec`, `Mathri/Tgamma/F64/P4/Spec.lean`, the chain by `dChain_spec`). The shell is generic over the middle path (`tgWm_spec`), so the other paths keep their proofs. In the other rounding modes the name keeps the default guard of `p0`. Its SPMD versions run `mathri_tgamma_cr`, which is faster there.

## Correct rounding (binary64)

`mathri_tgamma_cr` is `Γ(x)` correctly rounded to nearest-even (`TgammaSpec64CR` in `Mathri/Tgamma/Spec.lean`), with the special values of `p0`, `±∞` from the overflow threshold on. The theorems are `Mathri.Tgamma.F64.CR.Gen.cr` and `crNoFma`, on the axiom `Mathri.TMD.tgamma_tmd`. Neither program has a `fail` node, so no run fails (`CertifiedTgammaCR.noFail`).

Behind [the quick kernel](#the-quick-kernel), the program for every input (`Mathri/Tgamma/F64/CR/Fn.lean`), by the cases of `x`:

    NaN, ±∞, ±0:                as p0
    x ≥ 0x1.573fae561f648p+7:   +∞                                (gamma_overflow)
    integers:                   NaN below 0; above, the cell of (n - 1)! from a table (tgInt_spec)
    |x| < 2^-106:               the cell of |Γ(x)| from the quotient 1/|x| (tgTiny_spec)
    x ≤ -184:                   the signed zero                    (gamma_underflow)
    else:                       the fast path with Ziv's test, and the accurate path, cold

Below `2^-106`, `Γ(x) = 1/x - γ + O(x)` and `1/x` is at least `2^-106·|1/x|` from every binary64 and midpoint unless `x = ±2^k`, where the sign of `x` says on which side of `2^-k` `Γ(x)` lies. None of these cases uses the axiom.

**The fast path** (`Fast.lean`, `FastIR.lean`) computes `2^ie·(h + l) ≈ Γ(x)` in double-doubles, within `2^-66` relatively, and Ziv's test has the width `|h|·2^-65`:

    |x| < 8.5:           n = round(x), t = x - n; a cell of Γ(1 + t), then the chain to Γ(x)
    8.5 ≤ x:             e^L, L = Stirling's log Γ(x)
    -184 < x ≤ -8.5:     e^L, L = log(G(t)·G(-t)/(|t|·y)) - log Γ(y), y = -x, G(t) ≈ Γ(1 + t)

The chain is taken only as far as `n` needs: none for `n = 1`, one product for `n = 2`; for `n ≥ 3` the product `(x - 1)…(x - n + 1)` from `1`, beside the cell, then one double-double product; for `n ≤ 0` the divisor `t`, `t·x`, or the whole chain below `-1`, and the quotient with one reciprocal of the divisor's high part, also beside the cell (`ddDivR`, `FastDivR.lean`: `2^-85` relatively, as `p0`'s `ddDiv`). Results outside the normal range go to the accurate path, as does a failed test. The kernels are those of [`lgamma`](lgamma.md#correct-rounding-binary64): 33 cells of `Γ(1 + t)` of degree 12 (Estrin's scheme, then double-double steps without renormalisation), the logarithm, `exp` on the double-double tables of `exp2`, and Stirling's series of 16 terms. On a C prototype the test fails on about 0.035% of the inputs.

**The accurate path** (`tgamma_cell`; `Acc.lean`) is `lgamma`'s integer `L = log |Γ(x)|`, here within `2^-130` absolutely (`lgL_abs_spec`), then `|Γ(x)| = 2^(L/log 2)` by `pow`'s accurate exponential and the cell of the grid of binary64 values and midpoints (`Mathri.F64.g54`) holding it, with the sign of `Γ(x)`. `_cr` rounds that cell to nearest. It is one C function, shared by `_cr`, `_in` and both ladders (its Horner steps, products and the engine of `log Γ` are cold C functions of their own, `lg_estep`, `lg_lstep`, `lg_hstep`, `lg_engine`).

**The axiom** `Mathri.TMD.tgamma_tmd` (`Mathri/Tgamma/F64/CR/TMD.lean`): for a non-integer finite binary64 `x` with `2^-106 ≤ |x|` and `-184 < x < 0x1.573fae561f648p+7`, no point of that grid lies within `2^-121·|Γ(x)|` of `|Γ(x)|`. It rests on CORE-MATH's list of hard-to-round cases (`tgamma.wc`), complete to about `2^-95`. `tools/tmd_gamma64.c` recomputes the 539,762 listed inputs of the domain with MPFR: the closest is at `2^-117.19`, 3.8 bits from the bound.

**Without FMA** (`crNoFma`) the fast path takes its exact products by Dekker's algorithm; the accurate path is the same integer program.

## Interval version (binary64)

`mathri_tgamma_in` returns a strict enclosure `[lo, hi]` of `Γ(x)` (`TgammaSpec64In`; `Mathri.Tgamma.F64.IN.Gen.tgamma_in` and `tgamma_inNoFma`, on the same axiom, proved in `Mathri/Tgamma/F64/IN/Spec.lean`), with no `fail` node. Behind [the quick kernel](#the-quick-kernel), the program for every input follows the cases of `_cr`: overflow gives `[max finite, +∞]` or `[-∞, -max finite]`, `x = 1 … 23` give `[(x - 1)!, (x - 1)!]`, the other cases give the ends of the cell of `|Γ(x)|`, and the fast path's test is replaced by one that the whole interval `h + l ± e` lies between two neighbouring binary64s. `±0` give `[±∞, ±∞]`, `+∞` gives `[+∞, +∞]`, the negative integers, `-∞` and NaN NaN.

**Directed modes.** In round-down, round-up and round-toward-zero `mathri_tgamma_cr` returns the end of `mathri_tgamma_in` the mode selects (`Mathri.Dir64` in `Mathri.Registry.dirs64`). The overflow flag is raised above `0x1.573fae561f647p+7` and for `-2^-1024 ≤ x < 2^-1024` (`Mathri.Emit.Library.dirOverflow`).

Without FMA, outside round-to-nearest, [the quick kernel](#the-quick-kernel) runs first in the caller's mode on `-1.59 < x < 2.4` (`|z| ≤ 1/64` there), with `1/x` below 2<sup>-110</sup> and the overflow from 256 on, for `_cr`, `_p0`, `_p3` and `_in` ([`Mathri/Tgamma/F64/AnyMode/NoFma/`](../Mathri/Tgamma/F64/AnyMode/NoFma/)); elsewhere, and where a test fails, they go on as above, behind the mode switch. On the Apple M4 the x8 versions of the FMA-free `tgamma_p0` and `p3` change the mode at once, so outside round-to-nearest their results may differ in the last place from the narrower widths'.

