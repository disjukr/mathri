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
| `mathri_geluf_cr` | [-π/2, π/2] | 90.3 / 17.2<br>(90.3 / 17.1) | 90.1 / 17.2<br>(90.3 / 17.0) | 90.2 / 17.3<br>(90.3 / 17.0) | 90.4 / 17.2<br>(90.4 / 17.0) |
| | All (log-uniform) | 37.2 / 9.8<br>(37.0 / 9.8) | 37.2 / 9.8<br>(37.0 / 9.7) | 37.2 / 9.8<br>(37.1 / 9.7) | 37.1 / 9.8<br>(37.1 / 9.8) |
| `mathri_geluf_cr_x4` | [-π/2, π/2] | 116 / 15.0<br>(116 / 15.1) | 115 / 14.9<br>(115 / 15.0) | 116 / 15.0<br>(115 / 15.0) | 116 / 15.0<br>(116 / 15.0) |
| | All (log-uniform) | 93.7 / 14.2<br>(94.0 / 14.1) | 93.7 / 14.2<br>(93.7 / 14.1) | 93.8 / 14.2<br>(93.6 / 14.2) | 93.3 / 14.2<br>(93.5 / 14.2) |
| `mathri_geluf_cr_x8` | [-π/2, π/2] | 164 / 15.4<br>(163 / 15.4) | 164 / 15.4<br>(163 / 15.5) | 163 / 15.3<br>(163 / 15.3) | 163 / 15.3<br>(163 / 15.3) |
| | All (log-uniform) | 158 / 14.7<br>(158 / 14.5) | 157 / 14.7<br>(159 / 14.6) | 158 / 14.6<br>(159 / 14.5) | 158 / 14.4<br>(158 / 14.5) |
| `mathri_geluf_cr_x16` | [-π/2, π/2] | 237 / 13.2<br>(237 / 13.1) | 237 / 13.3<br>(236 / 13.3) | 237 / 13.2<br>(237 / 13.2) | 236 / 13.2<br>(237 / 13.3) |
| | All (log-uniform) | 248 / 13.7<br>(248 / 13.6) | 247 / 13.6<br>(248 / 13.7) | 247 / 13.8<br>(248 / 13.7) | 249 / 13.8<br>(249 / 13.9) |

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
within `2^-50` relatively by the kernel (`Mathri.Special.Gelu.F32.Cert`). No FMA: the same program serves
targets with and without it, correctly rounded in every mode without a guard.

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
