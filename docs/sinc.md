# `mathri_sincf_*` and `mathri_sinc_*`: `sinc(x) = sin(x)/x`

The unnormalized `sinc` (Mathlib's `Real.sinc`), which is also the spherical Bessel function `j0`. `±0` give `1`,
`±∞` the limit `+0`, NaN gives NaN. It has a zero at every nonzero multiple of `π`, none of which is a
value of either format, so that no finite input gives an exact zero; for a large `|x|` the result may be subnormal or
round to `±0`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_sinc` | [-π/2, π/2] | 90.6 / 18.2 | 90.4 / 18.2 | 90.4 / 18.2 | 90.4 / 18.2 |
| | All (log-uniform) | 337 / 305 | 333 / 300 | 333 / 300 | 335 / 294 |
| `mathri_sinc_p0` | [-π/2, π/2] | 90.8 / 18.9<br>(90.8 / 18.9) | 113 / 24.2<br>(113 / 24.3) | 113 / 24.3<br>(113 / 24.3) | 113 / 24.3<br>(113 / 24.3) |
| | All (log-uniform) | 84.7 / 37.3<br>(84.0 / 37.3) | 88.6 / 49.4<br>(88.8 / 49.3) | 88.2 / 49.5<br>(88.4 / 49.2) | 88.6 / 49.5<br>(88.5 / 49.2) |
| `mathri_sinc_p0_x2` | [-π/2, π/2] | 88.0 / 14.9<br>(87.9 / 14.9) | 102 / 16.8<br>(102 / 16.8) | 102 / 16.7<br>(102 / 16.8) | 102 / 16.8<br>(102 / 16.8) |
| | All (log-uniform) | 160 / 44.5<br>(160 / 44.5) | 187 / 58.1<br>(187 / 58.0) | 187 / 58.2<br>(187 / 58.1) | 187 / 58.1<br>(187 / 57.9) |
| `mathri_sinc_p0_x4` | [-π/2, π/2] | 116 / 14.5<br>(116 / 14.4) | 141 / 17.6<br>(140 / 17.4) | 140 / 17.5<br>(140 / 17.5) | 140 / 17.6<br>(141 / 17.4) |
| | All (log-uniform) | 286 / 55.4<br>(285 / 55.2) | 331 / 67.3<br>(331 / 67.2) | 331 / 67.6<br>(331 / 67.3) | 331 / 67.2<br>(331 / 67.3) |
| `mathri_sinc_p0_x8` | [-π/2, π/2] | 152 / 14.0<br>(152 / 13.9) | 172 / 16.5<br>(172 / 16.8) | 172 / 16.7<br>(172 / 16.8) | 172 / 16.6<br>(172 / 17.0) |
| | All (log-uniform) | 532 / 60.2<br>(531 / 60.2) | 622 / 71.9<br>(621 / 71.8) | 623 / 72.3<br>(622 / 72.0) | 623 / 71.8<br>(622 / 71.9) |
| pxfm `f_sincf` | [-π/2, π/2] | 56.1 / 9.1 | 56.2 / 9.1 | 56.2 / 9.1 | 56.2 / 9.0 |
| | All (log-uniform) | 68.4 / 24.6 | 68.6 / 24.6 | 68.3 / 24.7 | 68.6 / 24.6 |
| `mathri_sincf_p0` | [-π/2, π/2] | 50.2 / 8.4<br>(57.2 / 9.0) | 78.3 / 11.0<br>(78.3 / 11.0) | 78.3 / 11.1<br>(78.3 / 11.0) | 78.3 / 11.0<br>(78.3 / 11.0) |
| | All (log-uniform) | 63.0 / 28.2<br>(73.1 / 28.6) | 60.9 / 25.4<br>(60.9 / 25.5) | 61.6 / 25.4<br>(61.4 / 25.4) | 60.9 / 25.5<br>(61.0 / 25.4) |
| `mathri_sincf_p0_x4` | [-π/2, π/2] | 61.0 / 5.8<br>(69.0 / 6.8) | 86.7 / 9.3<br>(86.8 / 9.3) | 86.8 / 9.3<br>(86.4 / 9.3) | 86.6 / 9.3<br>(86.8 / 9.4) |
| | All (log-uniform) | 193 / 34.4<br>(194 / 35.1) | 138 / 19.8<br>(138 / 19.9) | 138 / 19.9<br>(137 / 19.9) | 138 / 19.9<br>(137 / 19.9) |
| `mathri_sincf_p0_x8` | [-π/2, π/2] | 86.4 / 5.6<br>(96.7 / 6.6) | 131 / 9.4<br>(131 / 9.4) | 131 / 9.4<br>(131 / 9.4) | 131 / 9.4<br>(131 / 9.3) |
| | All (log-uniform) | 322 / 33.1<br>(330 / 34.0) | 210 / 19.6<br>(210 / 19.7) | 211 / 19.6<br>(210 / 19.6) | 211 / 19.8<br>(211 / 19.6) |
| `mathri_sincf_p0_x16` | [-π/2, π/2] | 144 / 7.3<br>(144 / 6.8) | 168 / 8.2<br>(169 / 8.3) | 168 / 8.1<br>(168 / 8.3) | 168 / 8.2<br>(168 / 8.1) |
| | All (log-uniform) | 594 / 35.6<br>(612 / 36.7) | 325 / 18.5<br>(325 / 18.6) | 325 / 18.6<br>(324 / 18.3) | 325 / 18.5<br>(325 / 18.7) |

## The binary32 program

`mathri_sincf_p0` (`Mathri/Special/Sinc/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sinc.F32.sfFn_spec`):

    |x| < 2^-14     1
    otherwise       round(sin(X)/X), X = x in binary64

* Below `2^-14`, `|sinc x - 1| ≤ x²/5 < 2^-30` (`Mathri.Special.Sinc.sinc_small`).
* `sin(X)` is the body of `mathri_sin_p9` (with FMA, or its FMA-free variant), called as a C function of its
  own: within `2^9` binary64 ulp on every finite input, however large. The quotient is then within `2^-41`
  of `sinc x` relatively, and the one rounding to binary32 gives one of the two neighbours
  (`Mathri.F64.rnd_p0`), subnormal results included.

Outside round-to-nearest, `mathri_sincf_p0` runs `mathri_sincf_p0_any`: `sin x / x` in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Sinc/F32/P0/Any.lean)).

## The binary64 program

`mathri_sinc_p0` (`Mathri/Special/Sinc/F64/Fn.lean`) is within an ulp on every finite input, with no axiom and no FMA
(`Mathri.Special.Sinc.F64.sdFn_spec`), so that both ladders run it. With `a = |x|`:

    a < 2^-26       1
    a < 2^400       (h + l)/a                               h + l ≈ sin a
    otherwise       ((h + l)/(a·2^-640))·2^-640

* **`sin a` as a pair** (`Mathri.NoFma.sinAP`, `Mathri/Special/Sin/F64/NoFma/AbsPair.lean`, written by
  `tools/gen_sinabspair.py`): the reductions of the FMA-free `mathri_sin_p0` (Cody–Waite below 64, Payne–Hanek
  from there on) and the pair kernel of the FMA-free `mathri_sin_cr`, within `41·2^-64` relatively.
* **The quotient** (`Mathri.Special.Sinc.dqPair`): `q = h/d`, the exact residual of `q·d` by Dekker's product, and
  `q + ((h - q·d) + l)/d`. Before its last addition rounds, it is within `2^-55` relatively, half of what a result
  within an ulp allows.
* **The scaling** keeps `q` and the residual in range for a large `a`. The last product by `2^-640` is exact where
  the result is normal; a subnormal result is rounded twice, and still within an ulp
  (`Mathri.Special.Sinc.scale_spec`).

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

Outside round-to-nearest, for `|x| < 2^900`, `_p0` runs the double-double of `sin` in the caller's mode divided by `x`, within an ulp with no axiom ([`Mathri/Special/Sinc/F64/AnyMode/`](../Mathri/Special/Sinc/F64/AnyMode/)).

## Tests

`tests/ext_sinc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude and, in binary64, at the values nearest to random multiples of `π` (`tools/check_ext.py`).
