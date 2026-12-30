# `mathri_cotf_*`, `mathri_cscf_*`, `mathri_secf_*`: binary32 `cot`, `csc`, `sec`

`cot(x) = cos(x)/sin(x)`, `csc(x) = 1/sin(x)`, `sec(x) = 1/cos(x)`, correctly rounded for every finite binary32 in every rounding mode, with their interval versions. `cot` and `csc` have a pole at 0: ±0 give ±∞ (division by zero), and `0 < |x| ≤ 2^-128` overflows. `sec(±0) = 1`, and `|sec x| < 2^61` at every binary32. NaN and ±∞ give NaN. The binary64 functions are in [cot.md](cot.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `cotf` | [-π/2, π/2] | 89.7 / 25.5 | 89.9 / 25.6 | 89.9 / 25.8 | 89.9 / 25.8 |
| | All (log-uniform) | 48.5 / 23.6 | 48.4 / 23.5 | 48.3 / 23.7 | 49.1 / 23.5 |
| pxfm `f_cotf` | [-π/2, π/2] | 48.2 / 7.0 | 48.2 / 7.0 | 48.1 / 7.0 | 48.1 / 7.0 |
| | All (log-uniform) | 64.1 / 21.6 | 64.0 / 21.5 | 64.0 / 21.6 | 64.0 / 21.5 |
| `mathri_cotf_cr` | [-π/2, π/2] | 57.6 / 10.1<br>(57.6 / 10.1) | 179 / 181<br>(181 / 181) | 180 / 180<br>(180 / 180) | 191 / 192<br>(192 / 192) |
| | All (log-uniform) | 72.0 / 24.1<br>(71.9 / 24.0) | 195 / 192<br>(195 / 192) | 195 / 192<br>(195 / 192) | 203 / 203<br>(205 / 203) |
| `mathri_cotf_cr_x4` | [-π/2, π/2] | 82.6 / 10.1<br>(82.8 / 10.0) | 188 / 48.6<br>(188 / 48.6) | 188 / 48.6<br>(188 / 48.7) | 189 / 48.4<br>(189 / 48.5) |
| | All (log-uniform) | 157 / 24.3<br>(155 / 24.3) | 256 / 64.9<br>(256 / 64.8) | 256 / 64.8<br>(256 / 64.9) | 257 / 64.9<br>(257 / 64.8) |
| `mathri_cotf_cr_x8` | [-π/2, π/2] | 125 / 9.6<br>(125 / 9.6) | 243 / 29.3<br>(242 / 29.1) | 244 / 29.3<br>(244 / 29.3) | 254 / 30.5<br>(254 / 30.5) |
| | All (log-uniform) | 236 / 22.6<br>(235 / 22.5) | 371 / 44.5<br>(369 / 44.7) | 367 / 44.8<br>(369 / 44.9) | 378 / 46.0<br>(379 / 45.7) |
| `mathri_cotf_cr_x16` | [-π/2, π/2] | 184 / 9.5<br>(186 / 9.6) | 317 / 19.2<br>(313 / 18.9) | 317 / 19.3<br>(313 / 18.9) | 328 / 19.7<br>(324 / 19.4) |
| | All (log-uniform) | 381 / 21.4<br>(383 / 21.4) | 518 / 31.8<br>(510 / 31.2) | 517 / 31.6<br>(511 / 31.2) | 528 / 32.1<br>(519 / 31.6) |

## The program

The three functions are one quotient `N/D` (`Mathri.Special.Cot.Kind`), and share their programs and proofs (`Mathri/Special/Cot/F32/CR`). Each computes a binary64 `y` in round-to-nearest without FMA (`coreIR`):

    ax = bits(|x|)
    ax listed               the listed binary64, with the sign of x for cot and csc
    |x| ≤ 2^-128            ±2^200                                  (cot, csc)
    |x| < 2^-12             r = 1/x;  r - (x/3 + 2^-50·r)           (cot)
                                      r + (x/6 + 2^-50·r)           (csc)
                            1 + 2^-30                               (sec)
    otherwise               crKer(t, i + 64) / crKer(t, i)          (cot)
                            1 / crKer(t, i)                         (csc)
                            1 / crKer(t, i + 64)                    (sec)

`t` and `i` come from the reductions of [`mathri_sinf_cr`](sinf.md) (Cody–Waite below `2^20`, 128-bit Payne–Hanek above), and `crKer` is its table kernel, `sin x` at the entry `i` and `cos x` at `i + 64`. `_cr` returns `round(y)`; `_in` returns the ends of `y`, by one comparison and two selects. The directed modes of `_cr` take the end of `_in` that the mode selects.

## The proof

Take the 25-bit grid: the binary32 values and their midpoints. When `y` and `f(x)` lie strictly inside the same cell of the grid, `y` rounds like `f(x)` in every mode, and has its ends (`Mathri.F32.Cell`). `coreF_out` proves that they do.

* **From `2^-12` on**, `y` is within `b(x) = 2^-48·|f(x)| + 2·h(x)·(1 + |f(x)|)/|D(x)|` of `f(x)`, with `h` the error of the reductions (`ndMain_spec`, by the bound of a quotient behind `mathri_tanf_cr`). The axiom says that the cell of `f(x)` holds everything within `b(x)`, or lists `x`.
* **Between `2^-128` and `2^-12`**, `1/x - x/3 - x³/8 ≤ cot x ≤ 1/x - x/3` and `1/x + x/6 ≤ csc x ≤ 1/x + x/6 + x³/8` (`Mathri.Special.Cot.F32.CR.Small`). At a power of two `1/x` is itself a binary32, so an error to either side is not harmless: the term `2^-50·r` puts `y` on the side of `1/x` where the function is, within `2^-49` of it. The axiom's margin is one-sided there, `[cot x - 2^-49·cot x, cot x]` and `[csc x, csc x + 2^-49·csc x]`.
* **`sec` below `2^-12`** needs no axiom: `1 < sec x < 1 + 2^-24`, one cell.

## The axioms

`Mathri.TMD.cotf_cell`, `Mathri.TMD.cscf_cell` and `Mathri.TMD.secf_cell`. `tools/tmd_rcptrigf_cell.c` decides them for every binary32 above `2^-128` (`sec`: from `2^-12` on) with MPFR: 2 136 997 887 inputs of `cot` and of `csc`, of which 221 and 264 are listed, and 1 174 405 120 of `sec`, 248 listed. It takes about 28 minutes of CPU time. Within a run of 4096 words it steps `sin` and `cos` by the addition formulas at 256 bits, and decides again from scratch, with directed 700-bit enclosures, every input whose distance from the grid is not clearly above the margin. Negative inputs follow by parity.

A listed input takes the middle of its cell. `tools/gen_rcptrigf_cr.py` writes these exceptions with a perfect hash, and Lean checks them against the axiom's list.

## Tests

`tests/ext_cot.c`, `tests/ext_csc.c` and `tests/ext_sec.c` compare the public names with MPFR (`tools/check_ext.py`).
