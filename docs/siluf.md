# `mathri_siluf_*`: binary32 `silu`

`silu(x) = x/(1 + e^-x)`, the sigmoid linear unit, also called swish: `±0` give `±0`, `+∞` gives
`+∞`, `-∞` gives `-0` (`silu(x) → 0` from below), NaN gives NaN. No input overflows (`|silu(x)| < |x|`).
The left tail underflows: `silu(x)` is subnormal from `x ≈ -92` down, and `|silu(x)| < 2^-150` from
`x ≈ -108.7` down, where `-0` or `-2^-149` is returned, by the rounding mode.

Public names: `mathri_siluf_cr`, `mathri_siluf_pN` (which run it), `mathri_siluf_in`, and their SPMD
versions.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_siluf_cr` | [-π/2, π/2] | 69.0 / 9.2<br>(68.3 / 9.2) | 68.8 / 9.2<br>(68.5 / 9.2) | 68.8 / 9.2<br>(68.5 / 9.2) | 68.8 / 9.2<br>(68.5 / 9.2) |
| | All (log-uniform) | 35.1 / 9.2<br>(35.1 / 9.2) | 35.1 / 9.2<br>(35.2 / 9.2) | 35.1 / 9.3<br>(35.2 / 9.2) | 35.1 / 9.3<br>(35.2 / 9.2) |
| `mathri_siluf_cr_x4` | [-π/2, π/2] | 78.4 / 7.9<br>(77.7 / 7.7) | 79.5 / 7.9<br>(77.8 / 7.8) | 79.4 / 8.0<br>(77.7 / 7.7) | 79.4 / 7.9<br>(77.8 / 7.8) |
| | All (log-uniform) | 79.4 / 11.8<br>(79.6 / 11.8) | 79.5 / 12.0<br>(79.5 / 11.7) | 79.6 / 11.8<br>(79.2 / 11.9) | 79.6 / 11.8<br>(79.4 / 11.8) |
| `mathri_siluf_cr_x8` | [-π/2, π/2] | 114 / 7.5<br>(116 / 7.6) | 114 / 7.5<br>(114 / 7.7) | 114 / 7.5<br>(114 / 7.7) | 114 / 7.5<br>(114 / 7.7) |
| | All (log-uniform) | 119 / 10.0<br>(125 / 10.3) | 118 / 10.1<br>(126 / 10.5) | 119 / 10.0<br>(126 / 10.6) | 119 / 10.0<br>(127 / 10.7) |
| `mathri_siluf_cr_x16` | [-π/2, π/2] | 152 / 7.3<br>(151 / 7.4) | 152 / 7.2<br>(151 / 7.5) | 152 / 7.2<br>(151 / 7.4) | 152 / 7.2<br>(151 / 7.4) |
| | All (log-uniform) | 169 / 8.6<br>(169 / 8.6) | 169 / 8.6<br>(169 / 8.6) | 169 / 8.6<br>(170 / 8.7) | 169 / 8.6<br>(170 / 8.6) |

## The program

`mathri_siluf_cr` (`Mathri/Special/Silu/F32/Fn.lean`, the shell `Mathri/Special/Silu/F32/Gate.lean`, which `geluf`
shares) computes `x·S(x)`, `S(x) = 1/(1 + e^-x)`, in binary64, every operation in the caller's
rounding mode, and rounds once to binary32. With `a = |x|`:

    2^-26 ≤ a, -109 < x < 18:   E = e^-a                 exp's table and polynomial of every mode
                                S = 1/(1 + E)  (x > 0),  E/(1 + E)  (x < 0)
    a < 2^-26:                  S = 1/2 + 2^-28 (x ≥ 0),  1/2 - 2^-28 (x < 0)
    x ≥ 18:                     S = 1 - 2^-28
    x ≤ -109:                   S = 2^-400
    return round(x·S)           or the binary64 of one of 175 exceptions, by a perfect hash on x's word

One exponential and one division. The two ladders differ only in the exponential: with FMA
(`Mathri.Exp.expFE`, the core `Mathri/Special/Silu/F32/Fma.lean`) or without (`Mathri.Exp.expE`). Both are
correctly rounded in every mode without a guard, on the same exceptions and axiom.

**The core** is within `5·2^-51` of `S(x)`, relatively (`Mathri.Special.Silu.siluC_err`): `e^-a` within
`5·2^-54` (`Mathri.Exp.expE_spec`, `expFE_spec`), a sum and a quotient. With the last product, `x·S` is within
`2^-48·|silu(x)|`.

**The sides** need no search (`Mathri.Special.Silu.gate_side`): near `0`, `silu(x) = x/2 + x²/4 - …` lies just
above `x/2`, a point of the grid of binary32 values and midpoints (a midpoint for an odd subnormal
`x`), so the product with `1/2 ± 2^-28` lies in the same cell; from `18` on, `silu(x)` lies in the
cell below `x`.

## The axiom

`Mathri.TMD.siluf_cell` (`Mathri/Special/Silu/F32/CR/TMD.lean`) states, for every binary32 `x` with
`2^-26 ≤ |x|` and `-109 < x < 18`, the cell of the 25-bit grid that holds `|silu(x)|`, when some point
of the grid lies within `2^-48·|silu(x)|`, and that none does otherwise. `tools/tmd_gatef_cell.c`
decided it with MPFR for all 527,040,512 inputs, of which 175 are listed (111 s on 3 threads of a
cloud x86 machine).

## `mathri_siluf_in`

The same core and exceptions, and the ends of the binary64 instead of its rounding
(`Mathri.Special.Silu.gateInF`): below `2^-149`, `[+0, 2^-149]` or `[-2^-149, -0]`, by comparisons. The
enclosure is strict in every rounding mode, on the same axiom.
