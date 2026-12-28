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
| `mathri_sinc_p0` | [-π/2, π/2] | 90.6 / 18.9<br>(90.6 / 18.9) | 113 / 24.7<br>(113 / 24.7) | 113 / 24.7<br>(113 / 24.6) | 113 / 24.7<br>(113 / 24.6) |
| | All (log-uniform) | 83.6 / 37.3<br>(83.9 / 37.5) | 88.7 / 49.6<br>(88.5 / 49.5) | 88.7 / 49.6<br>(88.5 / 49.5) | 88.4 / 49.6<br>(89.0 / 49.5) |
| `mathri_sinc_p0_x2` | [-π/2, π/2] | 90.0 / 15.6<br>(90.0 / 15.8) | 103 / 17.5<br>(103 / 17.4) | 103 / 17.4<br>(103 / 17.6) | 103 / 17.6<br>(103 / 17.3) |
| | All (log-uniform) | 160 / 45.2<br>(160 / 45.3) | 188 / 59.2<br>(188 / 59.1) | 189 / 59.2<br>(188 / 59.1) | 189 / 59.3<br>(188 / 59.2) |
| `mathri_sinc_p0_x4` | [-π/2, π/2] | 122 / 15.6<br>(122 / 15.7) | 145 / 18.0<br>(145 / 17.9) | 145 / 18.0<br>(144 / 17.9) | 146 / 18.1<br>(144 / 17.9) |
| | All (log-uniform) | 291 / 56.1<br>(290 / 56.2) | 335 / 67.6<br>(336 / 67.9) | 335 / 67.6<br>(336 / 67.6) | 335 / 67.7<br>(335 / 67.8) |
| `mathri_sinc_p0_x8` | [-π/2, π/2] | 159 / 15.5<br>(158 / 15.6) | 177 / 17.1<br>(178 / 16.5) | 177 / 17.1<br>(178 / 16.5) | 177 / 17.2<br>(178 / 16.5) |
| | All (log-uniform) | 545 / 62.4<br>(545 / 62.3) | 636 / 73.6<br>(636 / 73.8) | 635 / 73.7<br>(637 / 73.8) | 636 / 73.6<br>(636 / 73.8) |
| pxfm `f_sincf` | [-π/2, π/2] | 56.1 / 9.1 | 56.2 / 9.1 | 56.2 / 9.1 | 56.2 / 9.0 |
| | All (log-uniform) | 68.4 / 24.6 | 68.6 / 24.6 | 68.3 / 24.7 | 68.6 / 24.6 |
| `mathri_sincf_p0` | [-π/2, π/2] | 50.4 / 9.0<br>(57.3 / 9.1) | 79.0 / 10.5<br>(79.1 / 10.5) | 79.0 / 10.5<br>(79.1 / 10.5) | 79.0 / 10.5<br>(79.1 / 10.5) |
| | All (log-uniform) | 63.8 / 28.0<br>(72.3 / 28.6) | 61.5 / 25.3<br>(62.2 / 25.5) | 62.3 / 25.6<br>(62.2 / 25.4) | 62.0 / 25.4<br>(61.8 / 25.5) |
| `mathri_sincf_p0_x4` | [-π/2, π/2] | 62.1 / 5.9<br>(67.2 / 7.1) | 87.2 / 9.4<br>(87.3 / 9.4) | 86.6 / 9.4<br>(86.8 / 9.4) | 87.3 / 9.4<br>(86.6 / 9.4) |
| | All (log-uniform) | 195 / 34.4<br>(201 / 35.2) | 137 / 19.9<br>(137 / 19.9) | 137 / 19.9<br>(137 / 19.9) | 137 / 19.8<br>(137 / 19.9) |
| `mathri_sincf_p0_x8` | [-π/2, π/2] | 92.8 / 6.0<br>(99.3 / 7.0) | 131 / 9.3<br>(131 / 9.4) | 131 / 9.4<br>(131 / 9.4) | 131 / 9.3<br>(131 / 9.3) |
| | All (log-uniform) | 326 / 33.4<br>(340 / 36.9) | 209 / 19.6<br>(209 / 19.6) | 209 / 19.6<br>(210 / 19.7) | 209 / 19.6<br>(209 / 19.7) |
| `mathri_sincf_p0_x16` | [-π/2, π/2] | 148 / 7.3<br>(150 / 7.4) | 168 / 8.1<br>(168 / 8.4) | 168 / 8.1<br>(168 / 8.1) | 168 / 8.2<br>(168 / 8.1) |
| | All (log-uniform) | 601 / 36.3<br>(592 / 35.1) | 326 / 18.6<br>(325 / 18.4) | 326 / 18.6<br>(326 / 18.6) | 326 / 18.6<br>(325 / 18.6) |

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
