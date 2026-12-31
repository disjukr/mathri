# `mathri_geluf_*`: binary32 `gelu`

`gelu(x) = x·Φ(x) = x·erfc(-x/√2)/2`, the Gaussian error linear unit in its exact form (not the
approximation by `tanh`), `Φ` the distribution function of the standard normal law: `±0` give `±0`,
`+∞` gives `+∞`, `-∞` gives `-0` (`gelu(x) → 0` from below), NaN gives NaN. No input overflows
(`|gelu(x)| < |x|`). The left tail underflows: `|gelu(x)| < 2^-150` from `x ≈ -14.36` down, where
`-0` or `-2^-149` is returned, by the rounding mode.

Public names: `mathri_geluf_cr`, `mathri_geluf_pN` (which run it), `mathri_geluf_in`, and their SPMD
versions.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_geluf_cr` | [-π/2, π/2] | 90.6 / 17.1<br>(90.5 / 17.1) | 90.2 / 17.3<br>(90.2 / 17.1) | 90.2 / 17.3<br>(90.1 / 17.1) | 90.2 / 17.3<br>(90.2 / 17.1) |
| | All (log-uniform) | 37.2 / 9.7<br>(37.4 / 9.7) | 37.5 / 9.7<br>(37.5 / 9.9) | 37.5 / 9.8<br>(37.5 / 9.9) | 37.4 / 9.7<br>(37.5 / 9.9) |
| `mathri_geluf_cr_x4` | [-π/2, π/2] | 115 / 14.8<br>(115 / 14.8) | 115 / 14.8<br>(116 / 14.8) | 115 / 14.8<br>(116 / 14.8) | 115 / 14.8<br>(116 / 14.8) |
| | All (log-uniform) | 91.0 / 14.2<br>(91.2 / 14.1) | 91.6 / 14.2<br>(91.4 / 14.2) | 91.4 / 14.1<br>(91.2 / 14.1) | 91.4 / 14.2<br>(91.6 / 14.1) |
| `mathri_geluf_cr_x8` | [-π/2, π/2] | 162 / 14.3<br>(162 / 14.3) | 162 / 14.3<br>(162 / 14.4) | 162 / 14.3<br>(162 / 14.3) | 162 / 14.3<br>(162 / 14.7) |
| | All (log-uniform) | 154 / 13.9<br>(154 / 13.9) | 153 / 13.9<br>(153 / 13.8) | 154 / 13.8<br>(153 / 13.9) | 153 / 13.9<br>(153 / 13.9) |
| `mathri_geluf_cr_x16` | [-π/2, π/2] | 231 / 12.9<br>(228 / 12.7) | 229 / 12.8<br>(229 / 12.7) | 229 / 12.8<br>(229 / 12.7) | 229 / 12.8<br>(229 / 12.7) |
| | All (log-uniform) | 241 / 13.2<br>(239 / 13.1) | 240 / 13.2<br>(239 / 13.1) | 240 / 13.2<br>(238 / 13.1) | 240 / 13.2<br>(239 / 13.1) |

## The program

`mathri_geluf_cr` (`Mathri/Special/Gelu/F32/Fn.lean`) is `siluf`'s shell (`Mathri/Special/Silu/F32/Gate.lean`,
[siluf.md](siluf.md)) around `S(x) = Φ(x)`: `x·S(x)` in binary64, every operation in the caller's
rounding mode, rounded once to binary32. With `a = |x|`:

    2^-26 ≤ a, -14.375 < x < 6:   E = e^(-a²/2)          exp's table and polynomial of every mode,
                                                         on an exact argument
                                  t = a·(1/√2),  i = ⌊16t⌋,  h = t - C[i]
                                  K = E·P_i(h)/2 ≈ Φ(-a)
                                  S = K  (x < 0),  1 - K  (x > 0)
    a < 2^-26:                    S = 1/2 + 2^-28 (x ≥ 0),  1/2 - 2^-28 (x < 0)
    x ≥ 6:                        S = 1 - 2^-28
    x ≤ -14.375:                  S = 2^-400

`P_i` is a polynomial of degree 8 for the scaled function `erfcx(t) = e^(t²)·erfc(t)` on the cell
`[i/16, (i + 1)/16)`, `i = 0 … 162` (`tools/gen_geluf.py`, after `tools/gen_erfcf.py`), certified
within `2^-50` relatively by the kernel (`Mathri.Special.Gelu.F32.Cert`). The two ladders differ in the
exponential and in Horner's scheme of `P_i`, with FMA (`Mathri/Special/Gelu/F32/Fma.lean`) or without;
both are correctly rounded in every mode without a guard, on the same exceptions and axiom.

**The rounded argument.** `t` is within `6.5·2^-54` of `a/√2`, relatively. `erfcx(t)` decreases and
`t·erfcx(t)` increases, so `erfcx` changes by no more than that (`Mathri.Special.Gelu.erfcx_rel`); the factor
`e^(-t²)`, which would amplify it by `2t²`, is computed from `a` instead, exactly up to `E`.

**The core** is within `5·2^-51` of `Φ(x)`, relatively (`Mathri.Special.Gelu.geluC_err`), and `x·S` within
`2^-48·|gelu(x)|`.

## The axiom

`Mathri.TMD.geluf_cell` (`Mathri/Special/Gelu/F32/CR/TMD.lean`) states, for every binary32 `x` with
`2^-26 ≤ |x|` and `-14.375 < x < 6`, the cell of the grid of binary32 values and midpoints that holds
`|gelu(x)|`, when some point of the grid lies within `2^-48·|gelu(x)|`, and that none does otherwise.
`tools/tmd_gatef_cell.c` decided it with MPFR for all 489,029,632 inputs, of which 96 are listed (1395 s on
2 threads of a cloud x86 machine).

## `mathri_geluf_in`

The same core and exceptions, and the ends of the binary64 instead of its rounding, as in
[siluf.md](siluf.md): a strict enclosure in every rounding mode, on the same axiom.
