# `mathri_erfcxf_*`: binary32 `erfcx`

`erfcx x = e^(x²)·erfc x`, the scaled complementary error function: `erfc` without its underflow. It decreases from `+∞` to `0`, like `2·e^(x²)` for `x → -∞` and like `1/(x√π)` for `x → +∞`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_erfcx` | [-π/2, π/2] | 121 / 45.1 | 121 / 44.6 | 121 / 44.6 | 121 / 44.7 |
| | All (log-uniform) | 77.6 / 37.0 | 77.6 / 36.7 | 78.1 / 36.7 | 77.8 / 36.6 |
| pxfm `f_erfcxf` | [-π/2, π/2] | 53.1 / 21.5 | 53.4 / 21.3 | 53.2 / 21.4 | 53.3 / 21.5 |
| | All (log-uniform) | 43.8 / 25.3 | 44.0 / 25.3 | 44.0 / 25.4 | 43.9 / 25.3 |
| `mathri_erfcxf_cr` | [-π/2, π/2] | 90.4 / 28.9<br>(90.2 / 29.3) | 90.5 / 29.2<br>(90.4 / 29.4) | 90.5 / 29.2<br>(90.5 / 29.4) | 90.5 / 28.9<br>(90.4 / 29.4) |
| | All (log-uniform) | 54.5 / 26.6<br>(54.6 / 26.6) | 54.5 / 26.6<br>(54.5 / 26.6) | 54.6 / 26.6<br>(54.4 / 26.6) | 54.6 / 26.6<br>(54.4 / 26.6) |
| `mathri_erfcxf_cr_x4` | [-π/2, π/2] | 181 / 31.6<br>(182 / 31.7) | 181 / 32.0<br>(181 / 31.8) | 181 / 31.8<br>(181 / 31.8) | 182 / 31.9<br>(181 / 31.9) |
| | All (log-uniform) | 149 / 22.8<br>(150 / 22.9) | 149 / 22.9<br>(149 / 22.9) | 149 / 22.7<br>(149 / 22.8) | 149 / 22.9<br>(149 / 22.8) |
| `mathri_erfcxf_cr_x8` | [-π/2, π/2] | 288 / 29.8<br>(288 / 29.8) | 287 / 29.9<br>(287 / 30.0) | 288 / 29.9<br>(288 / 30.0) | 286 / 29.9<br>(289 / 30.2) |
| | All (log-uniform) | 219 / 20.6<br>(220 / 20.6) | 218 / 20.6<br>(219 / 20.6) | 219 / 20.6<br>(219 / 20.6) | 219 / 20.5<br>(218 / 20.7) |
| `mathri_erfcxf_cr_x16` | [-π/2, π/2] | 481 / 28.0<br>(480 / 28.0) | 481 / 28.2<br>(481 / 28.2) | 479 / 28.1<br>(479 / 28.1) | 480 / 28.0<br>(478 / 28.1) |
| | All (log-uniform) | 394 / 22.9<br>(391 / 22.9) | 393 / 22.9<br>(391 / 23.0) | 393 / 23.0<br>(393 / 23.1) | 392 / 23.0<br>(392 / 22.9) |

## What it promises

`mathri_erfcxf_cr` is correctly rounded, in every rounding mode, for every finite binary32 (`Mathri.Special.Erfcx.F32.CR.Gen.spec`), and `mathri_erfcxf_in` gives the strict enclosure (`Mathri.Special.Erfcx.F32.IN.Gen.spec`). `±0` give `1`, `+∞` gives `+0`, `-∞` gives `+∞`, NaN gives NaN. From `x = -0x1.2c3cbep+3` (`-9.38245…`) down, `erfcx x ≥ 2^128`: the result overflows, to `+∞` in round-to-nearest. No result is below `2^-130`, but those from about `x = 2^125` on are subnormal. Every name `mathri_erfcxf_p0`, `_p1`, … runs `mathri_erfcxf_cr`.

Besides Lean's three axioms, the theorems use `Mathri.TMD.erfcxf_cell` ([below](#correct-rounding)).

## The program

The program evaluates `erfcx x` in binary64 and rounds once to binary32 (`Mathri/Special/Erfcx/F32/Fn.lean`), on `a = |x|`:

    a < 2^-26:                  y = 1 - 2^-40 (x > 0), 1 + 2^-40 (x < 0), 1 (±0)
    a < 7/16:                   y = E·(1 ∓ K(a))              K: erff's kernel (docs/erff.md)
    7/16 ≤ x < 10.0625:         y = P_i(a - c_i)              the cells of erfcf (docs/erfcf.md)
    x ≥ 10.0625:                y = (C/a)·Q(32/a²)            C ≈ 1/√π
    -0x1.2c3cbep+3 < x ≤ -7/16: y = 2E - P_i(a - c_i)
    x ≤ -0x1.2c3cbep+3:         y = 2^200

`E ≈ e^(a²)` is `exp`'s program of every rounding mode with `t + t·q` (`Mathri.Exp.expE`), at `a·a`, which is exact. The kernels of `erfcf` already hold `erfcx`: its cells are polynomials for `erfcx` itself, certified within `2^-50`, which `erfcf` multiplies by `e^(-a²)`. For `x < 0`, `erfcx(-a) = 2·e^(a²) - erfcx a`, a subtraction without cancellation, as `erfcx a ≤ 1 ≤ e^(a²)`.

`Q` is the first 13 terms of the asymptotic expansion `√π·x·erfcx x ~ Σ_k (-1)^k (2k-1)!!/(2x²)^k`, as a polynomial in `32/x²`: its coefficients are exact in binary64. The expansion errs by less than the first term left out (`FloatLib.Numerics.erfcx_asymptotic`), below `2^-56` from `x = 10.0625` on.

Every binary64 operation rounds in the caller's mode, and the proof bounds it in any mode: for `2^-26 ≤ |x|` and `x > -0x1.2c3cbep+3`, `y` is within `2^-49·erfcx x` of `erfcx x` (`Mathri.Special.Erfcx.val_spec`):

| Range | Error of `y`, in `2^-50·erfcx x` | |
| --- | --- | --- |
| `a < 7/16` | 1.83 | `E` 5/16, `1 ∓ K` 5/4, the product 1/4 |
| `7/16 ≤ x < 10.0625` | 1 | the cells |
| `x ≥ 10.0625` | below 1.4 | `C/a`, `Q` and the product, `2^-52` each and a little more |
| `x ≤ -7/16` | 15/8 | `2E` 5/8 of `e^(a²)`, `P_i`, the difference 1/4 |

The program has no FMA: the same code serves both ladders. It runs without the rounding-mode guard.

## Interval version

`mathri_erfcxf_in` runs the same kernel and exceptions and takes the binary32 ends of the binary64 in the caller's mode (`Mathri.Erfc.erfcEnds`, as `mathri_erfcf_in`). `±0` give `[1, 1]`, `x ≤ -0x1.2c3cbep+3` gives the largest finite binary32 and `+∞`, `+∞` gives `[+0, +0]`, `-∞` `[+∞, +∞]`, NaN NaN.

## Correct rounding

The axiom `Mathri.TMD.erfcxf_cell` (`Mathri/Special/Erfcx/F32/CR/TMD.lean`) says that `[erfcx x - 2^-49·erfcx x, erfcx x + 2^-49·erfcx x]` lies in one cell of the 25-bit grid (binary32's values and their midpoints), which rounds as `erfcx x` does in every mode, except at 66 listed inputs. These are exceptions returning a binary64 inside the cell, read through a perfect hash of the word ([`tools/gen_erfcxf.py`](../tools/gen_erfcxf.py)).

It comes from [`tools/tmd_erfcxf_cell.c`](../tools/tmd_erfcxf_cell.c) `49`, which decides every binary32 of that range with MPFR: 1536564831 inputs, 66 listed, in 465 s on a cloud virtual machine with 4 cores (shared with a build). An input is enclosed at 64 bits, by a Taylor polynomial of `erfcx` around the centre of its block of 512 neighbours (`x < 12`; the remainder is bounded by Cauchy's estimate) or by the asymptotic expansion, and at 400 bits where that enclosure, widened by the margin, meets the grid (67 inputs). The first input of every block is enclosed at 400 bits too, and compared.

## Tests

`tests/ext_erfcx.c` compares the printed C with MPFR on random inputs, on every input the axiom lists and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/leanw.py python3 tools/mini_emit.py build/mini Erfcx && tools/check_ext.py --c build/mini erfcx
