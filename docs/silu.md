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
| `mathri_silu_p3` | [-π/2, π/2] | 55.8 / 7.5<br>(55.8 / 7.5) | 135 / 136<br>(135 / 136) | 135 / 136<br>(135 / 136) | 135 / 136<br>(135 / 136) |
| | All (log-uniform) | 46.7 / 18.1<br>(46.5 / 18.4) | 126 / 125<br>(126 / 125) | 126 / 125<br>(126 / 125) | 126 / 125<br>(126 / 125) |
| `mathri_silu_p3_x2` | [-π/2, π/2] | 63.4 / 7.5<br>(63.5 / 7.5) | 153 / 76.6<br>(152 / 76.1) | 153 / 76.6<br>(152 / 76.1) | 152 / 76.6<br>(152 / 76.6) |
| | All (log-uniform) | 79.2 / 17.1<br>(78.9 / 17.2) | 161 / 80.9<br>(161 / 81.0) | 161 / 81.1<br>(161 / 81.2) | 160 / 80.5<br>(161 / 81.2) |
| `mathri_silu_p3_x4` | [-π/2, π/2] | 89.2 / 7.4<br>(89.3 / 7.4) | 180 / 41.8<br>(180 / 41.8) | 180 / 41.8<br>(180 / 41.8) | 180 / 41.9<br>(180 / 41.8) |
| | All (log-uniform) | 105 / 11.3<br>(105 / 11.3) | 196 / 46.6<br>(196 / 46.6) | 196 / 46.6<br>(196 / 46.5) | 195 / 46.5<br>(196 / 46.5) |
| `mathri_silu_p3_x8` | [-π/2, π/2] | 96.4 / 7.3<br>(96.5 / 7.3) | 211 / 25.8<br>(212 / 25.7) | 212 / 25.8<br>(213 / 25.8) | 212 / 25.8<br>(213 / 25.8) |
| | All (log-uniform) | 107 / 8.2<br>(107 / 8.2) | 217 / 26.7<br>(218 / 26.6) | 217 / 26.7<br>(218 / 26.7) | 217 / 26.7<br>(217 / 26.6) |

## The program

`Mathri/Special/Silu/F64/P3/Fn.lean`, with `E(t) ≈ e^t` by `exp`'s table and polynomial of every mode
(`Mathri.Exp.expC`, within `5·2^-54` relatively for `|t| < 690`), with FMA or without:

    |x| ≤ 689:            x/(1 + E(-x))
    x > 689, ±0:          x
    -760 ≤ x < -689:      (x·E(x/2))·E(x/2)      ≈ x·e^x; only the last product can underflow
    x < -760:             -0

In units of `2^-54`, of which an ulp is at least 2, the first path loses 5 in `e^-x` and at most 9 in
the sum and the quotient; the tail loses 5 twice and 4 in the products. The underflow of the last
operation adds at most an ulp. The two ladders differ only in the exponential.

In RD, RU and RZ, `mathri_silu_p3` changes no rounding mode: it runs the FMA-free program in the caller's
mode (`Mathri.Special.Silu.F64.AnyMode.try_spec`), but for `-760 ≤ x < -689`, where the bound above
has no room for two products of a full ulp each, and for `±∞` and NaN. These run in
round-to-nearest.
