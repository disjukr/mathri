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
| `mathri_gelu_p5` | [-π/2, π/2] | 111 / 37.0<br>(110 / 36.9) | 192 / 191<br>(192 / 191) | 192 / 191<br>(192 / 191) | 192 / 191<br>(192 / 191) |
| | All (log-uniform) | 27.5 / 19.0<br>(27.5 / 18.9) | 111 / 112<br>(111 / 112) | 111 / 112<br>(111 / 112) | 111 / 112<br>(111 / 112) |
| `mathri_gelu_p5_x2` | [-π/2, π/2] | 145 / 38.0<br>(145 / 38.0) | 236 / 120<br>(236 / 120) | 236 / 120<br>(237 / 120) | 236 / 120<br>(237 / 120) |
| | All (log-uniform) | 31.5 / 9.1<br>(31.2 / 9.4) | 114 / 57.7<br>(114 / 57.6) | 114 / 57.6<br>(115 / 57.6) | 114 / 57.8<br>(114 / 57.7) |
| `mathri_gelu_p5_x4` | [-π/2, π/2] | 239 / 45.4<br>(239 / 45.3) | 338 / 82.2<br>(339 / 82.2) | 339 / 82.2<br>(338 / 82.0) | 339 / 82.2<br>(339 / 82.2) |
| | All (log-uniform) | 64.5 / 7.7<br>(64.6 / 7.7) | 154 / 35.4<br>(154 / 35.4) | 154 / 35.3<br>(154 / 35.3) | 154 / 35.3<br>(154 / 35.3) |
| `mathri_gelu_p5_x8` | [-π/2, π/2] | 431 / 48.5<br>(436 / 49.1) | 536 / 66.1<br>(544 / 67.0) | 536 / 66.3<br>(543 / 66.9) | 536 / 66.1<br>(542 / 66.9) |
| | All (log-uniform) | 94.0 / 8.7<br>(94.0 / 8.7) | 195 / 23.5<br>(196 / 23.5) | 195 / 23.5<br>(196 / 23.5) | 195 / 23.5<br>(199 / 23.9) |

## The program

`Mathri/Special/Gelu/F64/P5/Fn.lean`, with `a = |x|`, `E(t) ≈ e^t` by `exp`'s table and polynomial of every
mode (`Mathri.Exp.expC`):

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

With FMA, the two exponentials and the small path's polynomial use it; the cells of `erfc_p0` are the
same in both ladders.

In RD, RU and RZ, `mathri_gelu_p5` runs the FMA-free program in the caller's mode on every finite input,
with no change of the rounding mode (`Mathri.Special.Gelu.F64.AnyMode.p5`); `±∞` and NaN run in
round-to-nearest.
