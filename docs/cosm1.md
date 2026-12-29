# `mathri_cosm1f_*` and `mathri_cosm1_*`: `cosm1(x) = cos(x) - 1`

`cos x - 1 = -2·sin²(x/2)`, in `[-2, 0]`, accurate relatively however small `x` is (`-x²/2` near `0`), where the
subtraction of a computed `cos x` would lose every bit. `±0` give `+0`, as `cos x - 1` does; `±∞` and NaN give NaN. A
nonzero `x` whose `x²/2` is below the least subnormal may give a zero.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `cosm1` | [-π/2, π/2] | 94.1 / 48.2 | 94.3 / 47.0 | 93.5 / 49.3 | 94.4 / 47.5 |
| | All (log-uniform) | 38.8 / 29.2 | 38.5 / 29.0 | 39.0 / 29.4 | 38.6 / 29.4 |
| pxfm `f_cosm1` | [-π/2, π/2] | 83.1 / 20.9 | 83.1 / 20.9 | 83.1 / 20.9 | 83.1 / 20.9 |
| | All (log-uniform) | 76.4 / 24.4 | 76.7 / 24.6 | 76.8 / 24.6 | 76.8 / 24.6 |
| `mathri_cosm1_p0` | [-π/2, π/2] | 74.7 / 19.6<br>(74.1 / 19.5) | 154 / 155<br>(154 / 155) | 154 / 155<br>(154 / 155) | 154 / 155<br>(154 / 155) |
| | All (log-uniform) | 87.5 / 31.6<br>(87.5 / 31.5) | 170 / 171<br>(171 / 171) | 170 / 171<br>(170 / 171) | 170 / 171<br>(171 / 171) |
| `mathri_cosm1_p0_x2` | [-π/2, π/2] | 72.5 / 13.9<br>(72.5 / 13.9) | 155 / 80.0<br>(155 / 79.0) | 155 / 78.9<br>(155 / 79.8) | 155 / 80.0<br>(155 / 79.7) |
| | All (log-uniform) | 135 / 37.4<br>(135 / 37.4) | 219 / 111<br>(218 / 110) | 220 / 111<br>(217 / 110) | 219 / 110<br>(218 / 110) |
| `mathri_cosm1_p0_x4` | [-π/2, π/2] | 104 / 13.6<br>(104 / 13.6) | 195 / 47.1<br>(193 / 48.2) | 195 / 48.4<br>(193 / 47.5) | 195 / 47.7<br>(198 / 46.5) |
| | All (log-uniform) | 198 / 37.1<br>(198 / 37.1) | 289 / 71.5<br>(289 / 71.2) | 289 / 71.0<br>(289 / 71.1) | 290 / 71.5<br>(289 / 71.3) |
| `mathri_cosm1_p0_x8` | [-π/2, π/2] | 136 / 13.0<br>(137 / 13.0) | 234 / 28.0<br>(233 / 28.1) | 233 / 28.0<br>(233 / 28.1) | 233 / 28.1<br>(233 / 28.1) |
| | All (log-uniform) | 314 / 34.5<br>(314 / 34.5) | 418 / 51.7<br>(418 / 51.6) | 416 / 51.7<br>(418 / 51.7) | 417 / 51.6<br>(417 / 51.7) |
| pxfm `f_cosm1f` | [-π/2, π/2] | 58.8 / 10.2 | 58.8 / 10.2 | 58.8 / 10.2 | 58.8 / 10.2 |
| | All (log-uniform) | 71.5 / 27.8 | 71.3 / 27.8 | 71.5 / 27.7 | 71.6 / 27.8 |
| `mathri_cosm1f_p0` | [-π/2, π/2] | 50.1 / 8.0<br>(57.4 / 9.0) | 78.9 / 12.0<br>(78.9 / 11.0) | 78.9 / 12.0<br>(78.9 / 11.0) | 78.9 / 12.0<br>(78.9 / 11.0) |
| | All (log-uniform) | 74.7 / 30.8<br>(85.6 / 30.9) | 75.9 / 26.8<br>(75.8 / 26.6) | 75.9 / 26.8<br>(75.9 / 26.6) | 76.0 / 26.8<br>(75.9 / 26.7) |
| `mathri_cosm1f_p0_x4` | [-π/2, π/2] | 59.8 / 6.0<br>(67.5 / 6.9) | 90.4 / 10.0<br>(90.3 / 10.0) | 90.3 / 10.0<br>(90.3 / 10.0) | 90.2 / 10.0<br>(90.4 / 10.0) |
| | All (log-uniform) | 195 / 35.5<br>(204 / 37.1) | 164 / 25.4<br>(164 / 25.4) | 164 / 25.5<br>(164 / 25.4) | 164 / 25.4<br>(164 / 25.5) |
| `mathri_cosm1f_p0_x8` | [-π/2, π/2] | 86.7 / 5.9<br>(96.8 / 6.9) | 136 / 9.8<br>(136 / 9.7) | 136 / 9.7<br>(136 / 9.8) | 136 / 9.8<br>(136 / 9.8) |
| | All (log-uniform) | 319 / 33.1<br>(326 / 34.0) | 253 / 24.4<br>(252 / 24.2) | 253 / 24.3<br>(253 / 24.3) | 252 / 24.3<br>(252 / 24.3) |
| `mathri_cosm1f_p0_x16` | [-π/2, π/2] | 141 / 6.9<br>(144 / 7.2) | 184 / 9.2<br>(183 / 8.9) | 183 / 8.9<br>(183 / 8.9) | 183 / 9.2<br>(183 / 8.9) |
| | All (log-uniform) | 591 / 35.4<br>(607 / 36.6) | 403 / 22.8<br>(402 / 22.9) | 403 / 22.8<br>(402 / 23.0) | 404 / 22.9<br>(402 / 23.0) |

## The binary32 program

`mathri_cosm1f_p0` (`Mathri/Special/Cosm1/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Cosm1.F32.cfFn_spec`):

    |x| < 2^-75     +0                                      x²/2 is below 2^-151
    otherwise       S = sin(X/2), X = x in binary64         X/2 is exact
                    round((-2·S)·S)

`sin` is the body of `mathri_sin_p9` (with FMA, or its FMA-free variant), called as a C function of its own: within
`2^9` binary64 ulp on every finite input, however large. The product is then within `2^-38` relatively, and the
one rounding to binary32 gives one of the two neighbours (`Mathri.F64.rnd_p0`), subnormal results included.

Outside round-to-nearest, `mathri_cosm1f_p0` runs `mathri_cosm1f_p0_any`: `-2 sin²(x/2)` in binary64 in the caller's mode (`-x²/2` for tiny `x`), rounded to nearest on its words, within an ulp in every mode with no axiom ([`Mathri/Special/Cosm1/F32/P0/Any.lean`](../Mathri/Special/Cosm1/F32/P0/Any.lean)).

## The binary64 program

`mathri_cosm1_p0` (`Mathri/Special/Cosm1/F64/Fn.lean`) is within an ulp on every finite input, with no axiom and no FMA
(`Mathri.Special.Cosm1.F64.cdFn_spec`), so that both ladders run it:

    x = ±0          +0
    |x| < 2^-26     (-x/2)·x                                -x/2 is exact, or everything underflows
    otherwise       h + l ≈ sin(|x|/2)
                    w = -2h, p = w·h, e = w·h - p           Dekker's product, exact
                    p + (e + 2l·(w - l))

* Below `2^-26`, `cos x - 1` is within `2^-55` relatively of `-x²/2` (`Mathri.Special.Cosm1.cosm1_small`).
* The pair `h + l` is `Mathri.NoFma.sinAP`, within `41·2^-64` relatively, as for `sinc` ([sinc.md](sinc.md)).
* `-2(h + l)² = w·h + 2l·(w - l)`, so that the last sum is within `2^-55` relatively before it rounds, half of what a
  result within an ulp allows (`Mathri.Special.Cosm1.sqPair_spec`).

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_cosm1.c` compares with MPFR (`cos x - 1` with the cancelled bits added to the precision) in the four
rounding modes, scalar and SPMD, on random inputs of every magnitude (`tools/check_ext.py`).
