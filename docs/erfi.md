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
| `mathri_erfi_p5` | [-π/2, π/2] | 86.8 / 22.7<br>(86.8 / 22.7) | 167 / 169<br>(167 / 169) | 167 / 169<br>(167 / 169) | 168 / 169<br>(167 / 169) |
| | All (log-uniform) | 60.5 / 18.5<br>(60.6 / 18.5) | 140 / 140<br>(140 / 141) | 140 / 140<br>(140 / 140) | 139 / 140<br>(140 / 140) |
| `mathri_erfi_p5_x2` | [-π/2, π/2] | 119 / 25.3<br>(119 / 25.3) | 208 / 106<br>(208 / 106) | 208 / 106<br>(208 / 106) | 208 / 106<br>(208 / 106) |
| | All (log-uniform) | 71.3 / 11.8<br>(71.4 / 11.8) | 153 / 78.4<br>(153 / 78.2) | 152 / 78.3<br>(153 / 78.3) | 153 / 78.3<br>(153 / 78.4) |
| `mathri_erfi_p5_x4` | [-π/2, π/2] | 163 / 24.7<br>(163 / 24.6) | 256 / 61.9<br>(257 / 61.9) | 257 / 62.0<br>(257 / 61.9) | 257 / 62.0<br>(256 / 62.0) |
| | All (log-uniform) | 102 / 9.1<br>(102 / 9.1) | 193 / 46.4<br>(193 / 46.4) | 193 / 46.5<br>(193 / 46.5) | 193 / 46.4<br>(193 / 46.5) |
| `mathri_erfi_p5_x8` | [-π/2, π/2] | 230 / 23.9<br>(230 / 24.1) | 339 / 41.7<br>(340 / 41.9) | 340 / 41.7<br>(339 / 42.0) | 339 / 41.8<br>(340 / 41.8) |
| | All (log-uniform) | 122 / 8.2<br>(122 / 8.2) | 223 / 27.3<br>(223 / 27.0) | 223 / 27.1<br>(222 / 27.4) | 222 / 27.2<br>(223 / 27.1) |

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
