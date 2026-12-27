# `mathri_erfi_*`: binary64 `erfi`

`erfi(x) = 2/√π·∫₀ˣ e^(t²) dt = -i·erf(ix)`, the imaginary error function: odd and increasing, `±0`
give `±0`, `±∞` give `±∞`, NaN gives NaN. It overflows from `|x| ≈ 26.71` on, where the result is `±∞`.

`mathri_erfi_p5` is within `2^5` ulp on every finite input, with no axiom
(`Mathri.Special.Erfi.F64.erfiD_spec`); `±∞` is returned only where a value within `2^5` ulp of `erfi(x)` lies
beyond the largest finite one (`Mathri.F64.Close64`). There is no more accurate program: that needs
the exponential and its products beyond binary64, and `_cr` and `_in` a search of the inputs hardest
to round.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_erfi_p5` | [-π/2, π/2] | 86.6 / 23.1<br>(86.8 / 22.7) | 167 / 168<br>(167 / 172) | 167 / 168<br>(167 / 172) | 167 / 169<br>(167 / 172) |
| | All (log-uniform) | 60.6 / 18.7<br>(60.5 / 18.5) | 139 / 140<br>(140 / 141) | 140 / 140<br>(140 / 141) | 140 / 140<br>(140 / 141) |
| `mathri_erfi_p5_x2` | [-π/2, π/2] | 121 / 26.4<br>(121 / 26.4) | 208 / 106<br>(209 / 107) | 208 / 106<br>(209 / 106) | 208 / 106<br>(208 / 107) |
| | All (log-uniform) | 71.9 / 12.0<br>(71.9 / 12.0) | 154 / 78.1<br>(154 / 77.7) | 155 / 77.9<br>(154 / 77.7) | 154 / 77.9<br>(154 / 77.9) |
| `mathri_erfi_p5_x4` | [-π/2, π/2] | 167 / 25.4<br>(167 / 25.4) | 264 / 63.3<br>(262 / 63.4) | 262 / 63.3<br>(262 / 63.2) | 264 / 63.3<br>(262 / 63.2) |
| | All (log-uniform) | 102 / 9.0<br>(102 / 9.1) | 195 / 46.4<br>(195 / 46.5) | 195 / 46.5<br>(195 / 46.4) | 195 / 46.5<br>(195 / 46.5) |
| `mathri_erfi_p5_x8` | [-π/2, π/2] | 234 / 25.6<br>(234 / 25.4) | 351 / 43.5<br>(351 / 43.5) | 351 / 43.5<br>(352 / 43.6) | 350 / 43.6<br>(351 / 43.5) |
| | All (log-uniform) | 114 / 8.0<br>(114 / 8.0) | 216 / 26.2<br>(218 / 26.2) | 216 / 26.3<br>(217 / 26.2) | 216 / 26.2<br>(217 / 26.2) |

## The program

`Mathri/Special/Erfi/F64/P5/Fn.lean`, with `a = |x|`, `E(t) ≈ e^t` by `exp`'s table and polynomial of every
mode (`Mathri.Exp.expE`):

    a < 7/16:             x·Q(x²)                          erfif's series
    7/16 ≤ a < 26.75:     a² = Xh + Xl, Xh exact           (Mathri.Erfc.c64Sq)
                          K = ((P_i(a - C[i])·E(Xl))·E(Xh/2))·E(Xh/2),  i = ⌊16a⌋ - 7
                          with the sign of x
    beyond:               ±∞

`P_i` is a polynomial of degree 8 for `g(a) = e^(-a²)·erfi(a)` on a cell of width 1/16, certified as in
[erfif.md](erfif.md): the chain of finer polynomials, which the equation `g' = 2/√π - 2x·g` ties to
`g(0) = 0`, runs over 428 cells up to `26.75` (`tools/gen_erfif.py data64`).

`e^(a²)` would lose up to `a²` ulp to the rounding of its argument; the split square avoids it. The
exponential in two halves keeps every product but the last away from the overflow, which matters as
`e^(a²)` exceeds `2^1024` before `erfi(a) ≈ e^(a²)/(√π·a)` does.

In units of `2^-54`, of which an ulp is at least 2, the program loses 16 in `P_i`, 6 and twice 5 in
the exponentials and 4.5 in each of the three products: 46.
