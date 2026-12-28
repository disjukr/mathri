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
| `mathri_cosm1_p0` | [-π/2, π/2] | 74.5 / 19.4<br>(74.6 / 19.4) | 152 / 156<br>(152 / 154) | 152 / 155<br>(152 / 154) | 152 / 155<br>(152 / 155) |
| | All (log-uniform) | 86.3 / 31.9<br>(86.4 / 31.8) | 170 / 170<br>(169 / 170) | 169 / 171<br>(170 / 171) | 170 / 171<br>(171 / 170) |
| `mathri_cosm1_p0_x2` | [-π/2, π/2] | 74.8 / 14.8<br>(74.8 / 14.7) | 158 / 80.8<br>(158 / 81.4) | 158 / 80.7<br>(158 / 81.2) | 157 / 81.6<br>(158 / 81.3) |
| | All (log-uniform) | 134 / 37.9<br>(134 / 38.0) | 216 / 109<br>(220 / 111) | 216 / 109<br>(218 / 110) | 216 / 110<br>(220 / 111) |
| `mathri_cosm1_p0_x4` | [-π/2, π/2] | 107 / 14.3<br>(106 / 14.4) | 199 / 48.6<br>(199 / 48.4) | 199 / 48.5<br>(198 / 48.5) | 198 / 48.3<br>(198 / 49.0) |
| | All (log-uniform) | 202 / 37.7<br>(202 / 37.7) | 291 / 71.8<br>(291 / 71.8) | 291 / 71.8<br>(291 / 71.7) | 291 / 71.8<br>(291 / 71.8) |
| `mathri_cosm1_p0_x8` | [-π/2, π/2] | 145 / 14.2<br>(145 / 14.2) | 244 / 29.2<br>(244 / 29.5) | 245 / 29.2<br>(245 / 29.5) | 244 / 29.2<br>(245 / 29.5) |
| | All (log-uniform) | 324 / 35.6<br>(324 / 35.6) | 428 / 53.0<br>(427 / 52.9) | 428 / 53.0<br>(427 / 53.0) | 427 / 52.8<br>(427 / 52.9) |
| pxfm `f_cosm1f` | [-π/2, π/2] | 58.8 / 10.2 | 58.8 / 10.2 | 58.8 / 10.2 | 58.8 / 10.2 |
| | All (log-uniform) | 71.5 / 27.8 | 71.3 / 27.8 | 71.5 / 27.7 | 71.6 / 27.8 |
| `mathri_cosm1f_p0` | [-π/2, π/2] | 50.6 / 9.0<br>(57.0 / 9.1) | 79.0 / 13.0<br>(79.0 / 13.0) | 79.0 / 13.0<br>(79.0 / 13.0) | 79.0 / 13.0<br>(79.0 / 13.0) |
| | All (log-uniform) | 75.0 / 31.0<br>(86.1 / 30.9) | 75.9 / 26.9<br>(75.8 / 26.8) | 75.9 / 26.9<br>(75.8 / 26.9) | 75.8 / 26.8<br>(75.9 / 26.8) |
| `mathri_cosm1f_p0_x4` | [-π/2, π/2] | 61.6 / 6.1<br>(67.0 / 7.2) | 89.9 / 10.0<br>(90.1 / 9.9) | 90.0 / 10.0<br>(90.0 / 10.0) | 90.0 / 9.9<br>(90.0 / 10.0) |
| | All (log-uniform) | 197 / 35.8<br>(208 / 37.2) | 163 / 25.5<br>(164 / 25.5) | 163 / 25.4<br>(164 / 25.5) | 163 / 25.5<br>(163 / 25.5) |
| `mathri_cosm1f_p0_x8` | [-π/2, π/2] | 92.0 / 6.2<br>(99.0 / 7.2) | 136 / 9.7<br>(136 / 9.7) | 136 / 9.7<br>(136 / 9.7) | 136 / 9.7<br>(136 / 9.7) |
| | All (log-uniform) | 323 / 33.6<br>(333 / 36.9) | 251 / 24.3<br>(253 / 24.3) | 251 / 24.2<br>(252 / 24.3) | 252 / 24.1<br>(252 / 24.1) |
| `mathri_cosm1f_p0_x16` | [-π/2, π/2] | 145 / 7.1<br>(150 / 7.5) | 180 / 8.9<br>(180 / 8.8) | 181 / 8.8<br>(181 / 8.9) | 180 / 8.9<br>(180 / 8.9) |
| | All (log-uniform) | 602 / 35.9<br>(588 / 35.1) | 401 / 22.6<br>(400 / 22.5) | 402 / 22.6<br>(400 / 22.6) | 401 / 22.6<br>(401 / 22.5) |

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
