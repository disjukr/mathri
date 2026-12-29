# `mathri_gelu_*`: binary64 `gelu`

`gelu(x) = x·Φ(x) = x·erfc(-x/√2)/2`, the Gaussian error linear unit in its exact form (not the
approximation by `tanh`): `±0` give `±0`, `+∞` gives `+∞`, `-∞` gives `-0`, NaN gives NaN. No input
overflows; the left tail underflows from `x ≈ -37.6` down, and `-0` is returned from `-38.5` down.

`mathri_gelu_p5` is within `2^5` ulp on every finite input, with no axiom
(`Mathri.Special.Gelu.F64.geluD_spec`). There is no more accurate program: that needs `x/√2` and the product
beyond binary64, and `_cr` and `_in` a search of the inputs hardest to round.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_gelu_p5` | [-π/2, π/2] | 111 / 37.3<br>(110 / 37.3) | 192 / 192<br>(192 / 192) | 192 / 192<br>(192 / 192) | 192 / 192<br>(192 / 192) |
| | All (log-uniform) | 27.6 / 18.9<br>(27.6 / 19.0) | 111 / 113<br>(111 / 112) | 111 / 113<br>(111 / 113) | 112 / 113<br>(111 / 112) |
| `mathri_gelu_p5_x2` | [-π/2, π/2] | 146 / 38.2<br>(145 / 38.1) | 237 / 120<br>(236 / 120) | 236 / 120<br>(236 / 120) | 236 / 120<br>(236 / 120) |
| | All (log-uniform) | 31.6 / 9.2<br>(31.6 / 9.1) | 115 / 57.8<br>(114 / 57.8) | 114 / 57.6<br>(114 / 57.6) | 114 / 57.5<br>(114 / 57.6) |
| `mathri_gelu_p5_x4` | [-π/2, π/2] | 245 / 47.4<br>(245 / 47.4) | 346 / 83.9<br>(346 / 83.9) | 346 / 83.9<br>(346 / 84.2) | 346 / 83.9<br>(347 / 84.0) |
| | All (log-uniform) | 61.4 / 7.9<br>(61.5 / 8.0) | 152 / 34.7<br>(152 / 34.6) | 152 / 34.7<br>(152 / 34.6) | 152 / 34.7<br>(152 / 34.6) |
| `mathri_gelu_p5_x8` | [-π/2, π/2] | 445 / 49.8<br>(445 / 50.2) | 552 / 68.4<br>(553 / 68.1) | 553 / 68.3<br>(552 / 68.2) | 552 / 68.4<br>(552 / 68.1) |
| | All (log-uniform) | 94.6 / 9.5<br>(95.0 / 9.5) | 198 / 23.8<br>(199 / 23.9) | 198 / 23.9<br>(200 / 24.0) | 198 / 23.8<br>(199 / 23.9) |

## The program

`Mathri/Special/Gelu/F64/P5/Fn.lean`, with `a = |x|`, `E(t) ≈ e^t` by `exp`'s table and polynomial of every
mode (`Mathri.Exp.expE`):

    a < 2^-55:            x/2
    2^-55 ≤ a < 7/8:      K = geluf's kernel, E(-a²/2)·P(a/√2)/2 ≈ Φ(-a)
                          x·K (x < 0), x·(1 - K) (x > 0)
    7/8 ≤ a < 38.5:       (a/2)² = Xh + Xl, Xh exact (Mathri.Erfc.c64Sq)
                          v = (((s·p)·E(-2Xl))·E(-Xh))·E(-Xh),  p ≈ erfcx(a/√2), erfc_p0's cells
                          v with s = x/2 (x < 0), x·(1 - v) with s = 1/2 (x > 0)
    a ≥ 38.5:             -0 (x < 0), x (x > 0)

`e^(-a²/2)` would lose up to `a²/2` ulp to the rounding of its argument; the split square avoids it,
and the exponential in two halves keeps every product but the last away from the underflow. The
rounded `a/√2` costs `erfcx` no more than its own relative error (`Mathri.Special.Gelu.erfcx_rel`).

In units of `2^-54`, of which an ulp is at least 2, the big path loses 12 in `erfcx`, 6 and twice 5
in the exponentials and 4.5 in each of the four products: 46. The complement and the last product
add at most 9.5, and the underflow of the last product at most an ulp.
