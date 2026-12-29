# `mathri_silu_*`: binary64 `silu`

`silu(x) = x/(1 + e^-x)`, the sigmoid linear unit, also called swish: `±0` give `±0`, `+∞` gives
`+∞`, `-∞` gives `-0`, NaN gives NaN. No input overflows; the left tail underflows from `x ≈ -715`
down, to `-0` from `x ≈ -752` down.

`mathri_silu_p3` is within `2^3` ulp on every finite input, with no axiom (`Mathri.Special.Silu.F64.siluD_spec`).
There is no more accurate program: `mathri_silu_p0` … `p2` need `e^-x` beyond binary64, and `_cr` and
`_in` a search of the inputs hardest to round.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_silu_p3` | [-π/2, π/2] | 55.8 / 7.5<br>(55.6 / 7.5) | 136 / 138<br>(136 / 138) | 136 / 137<br>(136 / 136) | 136 / 136<br>(136 / 138) |
| | All (log-uniform) | 46.7 / 18.0<br>(46.8 / 18.2) | 125 / 127<br>(126 / 126) | 126 / 127<br>(127 / 127) | 126 / 127<br>(127 / 127) |
| `mathri_silu_p3_x2` | [-π/2, π/2] | 63.9 / 7.4<br>(63.8 / 7.4) | 152 / 77.0<br>(152 / 76.4) | 152 / 77.0<br>(152 / 76.5) | 151 / 77.0<br>(152 / 76.5) |
| | All (log-uniform) | 79.2 / 17.2<br>(79.1 / 17.2) | 159 / 80.4<br>(159 / 80.6) | 159 / 80.4<br>(159 / 80.5) | 159 / 80.5<br>(160 / 80.6) |
| `mathri_silu_p3_x4` | [-π/2, π/2] | 89.0 / 7.9<br>(89.1 / 7.9) | 180 / 42.3<br>(180 / 42.4) | 180 / 42.3<br>(180 / 42.5) | 180 / 42.4<br>(180 / 42.4) |
| | All (log-uniform) | 106 / 11.9<br>(106 / 12.0) | 196 / 47.0<br>(196 / 46.9) | 196 / 47.0<br>(196 / 46.8) | 196 / 47.0<br>(196 / 46.8) |
| `mathri_silu_p3_x8` | [-π/2, π/2] | 97.0 / 8.1<br>(97.1 / 8.2) | 213 / 25.6<br>(213 / 25.7) | 213 / 25.7<br>(213 / 25.7) | 213 / 25.7<br>(213 / 25.5) |
| | All (log-uniform) | 106 / 9.2<br>(106 / 9.2) | 221 / 26.9<br>(221 / 26.9) | 221 / 26.9<br>(221 / 27.0) | 221 / 26.9<br>(221 / 26.8) |

## The program

`Mathri/Special/Silu/F64/P3/Fn.lean`, with `E(t) ≈ e^t` by `exp`'s table and polynomial of every mode
(`Mathri.Exp.expE`, within `5·2^-54` relatively for `|t| < 690`):

    |x| ≤ 689:            x/(1 + E(-x))
    x > 689, ±0:          x
    -760 ≤ x < -689:      (x·E(x/2))·E(x/2)      ≈ x·e^x; only the last product can underflow
    x < -760:             -0

In units of `2^-54`, of which an ulp is at least 2, the first path loses 5 in `e^-x` and at most 9 in
the sum and the quotient; the tail loses 5 twice and 4 in the products. The underflow of the last
operation adds at most an ulp. No FMA.
