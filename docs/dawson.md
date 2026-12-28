# `mathri_dawson_*`: binary64 `dawson`

`dawson x = F(x) = e^(-x²)·∫₀ˣ e^(t²) dt`, Dawson's integral. The binary32 function is in [dawsonf.md](dawsonf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_dawson` | [-π/2, π/2] | 186 / 80.4 | 186 / 80.2 | 186 / 80.2 | 186 / 80.2 |
| | All (log-uniform) | 40.2 / 24.2 | 40.2 / 24.4 | 40.1 / 24.4 | 40.3 / 24.3 |
| Cephes `dawsn` | [-π/2, π/2] | 61.5 / 31.1 | 61.0 / 25.0 | 61.6 / 31.0 | 61.0 / 25.0 |
| | All (log-uniform) | 61.6 / 31.8 | 61.8 / 30.7 | 61.9 / 30.7 | 61.8 / 30.6 |
| `mathri_dawson_p4` | [-π/2, π/2] | 84.6 / 16.0<br>(84.7 / 16.1) | 84.6 / 16.9<br>(84.1 / 17.0) | 84.6 / 16.9<br>(84.2 / 17.0) | 84.5 / 16.9<br>(84.2 / 16.9) |
| | All (log-uniform) | 30.8 / 18.6<br>(30.8 / 18.6) | 31.6 / 19.6<br>(31.1 / 19.4) | 31.5 / 19.6<br>(31.1 / 19.4) | 31.4 / 19.7<br>(31.1 / 19.5) |
| `mathri_dawson_p4_x2` | [-π/2, π/2] | 113 / 19.7<br>(114 / 19.9) | 114 / 20.5<br>(114 / 20.5) | 114 / 20.6<br>(114 / 20.6) | 114 / 20.7<br>(114 / 20.5) |
| | All (log-uniform) | 40.9 / 9.5<br>(40.9 / 9.6) | 42.1 / 10.7<br>(42.2 / 10.7) | 42.2 / 10.7<br>(42.2 / 10.8) | 42.1 / 10.7<br>(42.2 / 10.7) |
| `mathri_dawson_p4_x4` | [-π/2, π/2] | 144 / 18.3<br>(145 / 18.3) | 154 / 20.2<br>(154 / 20.2) | 154 / 20.2<br>(154 / 20.3) | 154 / 20.2<br>(154 / 20.1) |
| | All (log-uniform) | 77.7 / 7.6<br>(77.7 / 7.6) | 89.6 / 9.3<br>(89.7 / 9.3) | 89.5 / 9.3<br>(89.6 / 9.3) | 89.6 / 9.4<br>(89.6 / 9.3) |
| `mathri_dawson_p4_x8` | [-π/2, π/2] | 160 / 15.5<br>(161 / 15.5) | 172 / 15.4<br>(172 / 15.5) | 172 / 15.5<br>(171 / 15.5) | 172 / 15.5<br>(172 / 15.5) |
| | All (log-uniform) | 97.2 / 8.6<br>(97.3 / 8.6) | 106 / 9.4<br>(106 / 9.3) | 106 / 9.4<br>(106 / 9.4) | 106 / 9.4<br>(106 / 9.4) |

## What it promises

`mathri_dawson_p4(x)` is within 16 ulp of `F(x)` for every finite binary64 `x`, subnormal results included (`Mathri.Special.Dawson.F64.P4.Gen.p4`). `±0` give `±0`, `±∞` give `±0`, NaN gives NaN. There is no axiom. The public names start at `_p4`: no program is proved more accurate, and no search of the hardest cases was made for a `_cr`.

## The program

One program (`Mathri/Special/Dawson/F64/Fn.lean`), without FMA, serves every target. It is proved in round-to-nearest; outside it, `_p4` runs the same program in the caller's mode, within 16 ulp with no axiom ([`Mathri/Special/Dawson/F64/AnyMode/NoFma.lean`](../Mathri/Special/Dawson/F64/AnyMode/NoFma.lean)). It is the kernel of `dawsonf` with the same tables, on `a = |x|`:

    a < 2^-27:              y = x
    2^-27 ≤ a < 7/16:       y = a·Q(a·a)               13 terms of the series
    7/16 ≤ a < 10.0625:     y = P_i(a - c_i)           154 cells of degree 8, i = ⌊16a⌋ - 7
    10.0625 ≤ a < 2^30:     y = (1/2)/a·A(32/(a·a))    13 terms of the asymptotic expansion
    2^30 ≤ a:               y = (1/2)/a

The index of the cell comes from `a` cut to 24 bits, as the word of a binary32; `a - c_i` is exact.

## The proof

The certificates of `dawsonf` hold for every binary64 offset in a cell, so that the cells are within `2^-50·F(a)` here too (`cells64_spec`). What is new is the rounding of `a·a`, exact in `dawsonf`: `small64_spec` and `far64_spec` give `2^-49·F(a)`, hence `_p4`. From `2^30` on, `2a·F(a)` is within `2^-54` of 1 (`huge64_spec`).

## Tests

`tests/ext_dawson.c` compares it with MPFR over the whole range, next to every branch and for subnormal results, in the scalar and SPMD versions and the four rounding modes.
