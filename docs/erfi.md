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
| `mathri_erfi_p5` | [-π/2, π/2] | 86.8 / 22.7<br>(86.8 / 22.7) | 169 / 171<br>(167 / 168) | 169 / 171<br>(167 / 168) | 169 / 171<br>(167 / 168) |
| | All (log-uniform) | 60.9 / 18.4<br>(60.8 / 18.4) | 140 / 140<br>(140 / 140) | 140 / 140<br>(140 / 140) | 140 / 140<br>(140 / 140) |
| `mathri_erfi_p5_x2` | [-π/2, π/2] | 118 / 25.4<br>(118 / 25.4) | 208 / 106<br>(208 / 105) | 208 / 106<br>(208 / 105) | 208 / 106<br>(208 / 105) |
| | All (log-uniform) | 71.4 / 12.0<br>(71.2 / 12.0) | 153 / 78.4<br>(153 / 78.5) | 153 / 78.5<br>(153 / 78.4) | 153 / 78.5<br>(153 / 78.4) |
| `mathri_erfi_p5_x4` | [-π/2, π/2] | 173 / 25.5<br>(174 / 25.8) | 266 / 63.5<br>(260 / 62.2) | 265 / 63.5<br>(260 / 62.2) | 266 / 63.4<br>(260 / 62.2) |
| | All (log-uniform) | 102 / 8.6<br>(102 / 8.6) | 194 / 46.5<br>(193 / 46.1) | 194 / 46.6<br>(193 / 46.2) | 194 / 46.5<br>(193 / 46.2) |
| `mathri_erfi_p5_x8` | [-π/2, π/2] | 230 / 22.6<br>(229 / 22.9) | 344 / 41.7<br>(335 / 41.2) | 346 / 41.8<br>(334 / 41.3) | 344 / 41.6<br>(337 / 41.4) |
| | All (log-uniform) | 117 / 7.2<br>(116 / 7.2) | 214 / 25.3<br>(214 / 25.4) | 214 / 25.2<br>(214 / 25.4) | 212 / 25.3<br>(214 / 25.4) |

## The program

`Mathri/Special/Erfi/F64/P5/Fn.lean`, with `a = |x|`, `E(t) ≈ e^t` by `exp`'s table and polynomial of every
mode (`Mathri.Exp.expC`):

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

With FMA, the exponentials and both polynomials use it.

In RD, RU and RZ, `mathri_erfi_p5` changes no rounding mode: it runs the FMA-free program in the caller's
mode (`Mathri.Special.Erfi.F64.AnyMode.try_spec`), but for `26.5 ≤ |x| < 26.75`, where the last
product could round down to the largest finite value, and for `±∞` and NaN. These run in
round-to-nearest.
