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
| `mathri_cosm1_p0` | [-π/2, π/2] | 75.3 / 19.5<br>(75.3 / 19.5) | 154 / 155<br>(154 / 155) | 154 / 155<br>(154 / 155) | 154 / 155<br>(154 / 155) |
| | All (log-uniform) | 84.2 / 27.1<br>(84.1 / 27.0) | 164 / 165<br>(165 / 165) | 165 / 165<br>(165 / 165) | 165 / 165<br>(165 / 165) |
| `mathri_cosm1_p0_x2` | [-π/2, π/2] | 72.5 / 13.9<br>(72.5 / 13.9) | 155 / 80.0<br>(155 / 80.2) | 155 / 78.9<br>(155 / 79.9) | 155 / 79.1<br>(155 / 80.0) |
| | All (log-uniform) | 135 / 37.2<br>(135 / 37.3) | 220 / 110<br>(218 / 110) | 219 / 110<br>(218 / 110) | 219 / 110<br>(218 / 110) |
| `mathri_cosm1_p0_x4` | [-π/2, π/2] | 108 / 13.5<br>(108 / 13.3) | 201 / 48.6<br>(200 / 48.1) | 201 / 48.4<br>(200 / 48.2) | 200 / 48.6<br>(200 / 48.2) |
| | All (log-uniform) | 203 / 36.8<br>(202 / 36.9) | 297 / 73.0<br>(296 / 73.3) | 297 / 73.0<br>(296 / 73.2) | 297 / 73.3<br>(296 / 73.3) |
| `mathri_cosm1_p0_x8` | [-π/2, π/2] | 142 / 13.1<br>(139 / 12.9) | 236 / 29.3<br>(234 / 28.8) | 237 / 29.2<br>(234 / 28.9) | 237 / 29.3<br>(234 / 28.8) |
| | All (log-uniform) | 313 / 34.1<br>(313 / 34.1) | 416 / 51.3<br>(417 / 51.3) | 416 / 51.3<br>(416 / 51.3) | 416 / 51.3<br>(416 / 51.3) |
| pxfm `f_cosm1f` | [-π/2, π/2] | 58.8 / 10.2 | 58.8 / 10.2 | 58.8 / 10.2 | 58.8 / 10.2 |
| | All (log-uniform) | 71.5 / 27.8 | 71.3 / 27.8 | 71.5 / 27.7 | 71.6 / 27.8 |
| `mathri_cosm1f_p0` | [-π/2, π/2] | 50.1 / 8.0<br>(57.4 / 9.0) | 78.8 / 12.0<br>(79.0 / 11.0) | 78.8 / 12.0<br>(79.0 / 11.0) | 78.8 / 12.0<br>(79.0 / 11.0) |
| | All (log-uniform) | 71.1 / 28.1<br>(81.9 / 28.0) | 76.2 / 26.7<br>(75.9 / 26.0) | 76.3 / 26.8<br>(75.9 / 26.0) | 76.3 / 26.8<br>(75.8 / 26.0) |
| `mathri_cosm1f_p0_x4` | [-π/2, π/2] | 60.6 / 5.4<br>(67.1 / 6.8) | 89.2 / 9.8<br>(89.3 / 9.8) | 89.4 / 9.8<br>(89.3 / 9.8) | 89.2 / 9.8<br>(89.2 / 9.8) |
| | All (log-uniform) | 194 / 34.8<br>(207 / 36.2) | 161 / 25.2<br>(161 / 25.2) | 162 / 25.2<br>(162 / 25.2) | 162 / 25.2<br>(162 / 25.2) |
| `mathri_cosm1f_p0_x8` | [-π/2, π/2] | 88.1 / 5.1<br>(97.5 / 6.3) | 136 / 9.2<br>(135 / 9.1) | 136 / 9.2<br>(135 / 9.1) | 136 / 9.2<br>(135 / 9.1) |
| | All (log-uniform) | 317 / 32.5<br>(316 / 32.6) | 260 / 24.8<br>(251 / 23.5) | 261 / 24.9<br>(252 / 23.5) | 261 / 24.9<br>(253 / 23.6) |
| `mathri_cosm1f_p0_x16` | [-π/2, π/2] | 140 / 5.7<br>(150 / 6.7) | 176 / 8.4<br>(175 / 8.4) | 176 / 8.4<br>(176 / 8.4) | 176 / 8.4<br>(175 / 8.4) |
| | All (log-uniform) | 586 / 33.7<br>(598 / 35.4) | 393 / 21.6<br>(395 / 21.5) | 393 / 21.5<br>(393 / 21.5) | 393 / 21.5<br>(393 / 21.6) |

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

`mathri_cosm1_p0` (`Mathri/Special/Cosm1/F64/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Cosm1.F64.cdFn_spec`). With FMA and without it, the program is the same but for the sine as a pair and
the exact product (`Mathri.F64.FmaChoice`):

    x = ±0          +0
    |x| < 2^-26     (-x/2)·x                                -x/2 is exact, or everything underflows
    otherwise       h + l ≈ sin(|x|/2)
                    w = -2h, p = w·h, e = w·h - p           the product by an FMA or Dekker's, exact
                    p + (e + 2l·(w - l))

* Below `2^-26`, `cos x - 1` is within `2^-55` relatively of `-x²/2` (`Mathri.Special.Cosm1.cosm1_small`).
* The pair `h + l` is `Mathri.Special.Sin.sinAPC`, within `41·2^-64` relatively, as for `sinc` ([sinc.md](sinc.md)).
* `-2(h + l)² = w·h + 2l·(w - l)`, so that the last sum is within `2^-55` relatively before it rounds, half of what a
  result within an ulp allows (`Mathri.Special.Cosm1.sqPair_spec`).

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_cosm1.c` compares with MPFR (`cos x - 1` with the cancelled bits added to the precision) in the four
rounding modes, scalar and SPMD, on random inputs of every magnitude (`tools/check_ext.py`).
