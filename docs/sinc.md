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
| `mathri_sinc_p0` | [-π/2, π/2] | 90.8 / 19.0<br>(90.8 / 19.0) | 112 / 24.3<br>(112 / 24.3) | 112 / 24.3<br>(112 / 24.3) | 112 / 24.3<br>(112 / 24.3) |
| | All (log-uniform) | 80.9 / 32.4<br>(80.7 / 32.5) | 83.3 / 45.3<br>(83.1 / 45.4) | 83.5 / 45.3<br>(83.7 / 45.5) | 83.8 / 45.3<br>(83.3 / 45.5) |
| `mathri_sinc_p0_x2` | [-π/2, π/2] | 87.6 / 14.9<br>(87.6 / 14.9) | 102 / 16.8<br>(102 / 16.8) | 102 / 16.8<br>(102 / 16.9) | 102 / 16.8<br>(102 / 16.8) |
| | All (log-uniform) | 160 / 44.2<br>(159 / 44.2) | 187 / 58.3<br>(187 / 58.3) | 187 / 58.2<br>(187 / 58.2) | 187 / 58.2<br>(187 / 58.2) |
| `mathri_sinc_p0_x4` | [-π/2, π/2] | 116 / 14.1<br>(116 / 14.2) | 141 / 16.9<br>(140 / 16.9) | 140 / 16.9<br>(140 / 16.9) | 140 / 16.9<br>(140 / 16.9) |
| | All (log-uniform) | 277 / 53.6<br>(277 / 53.8) | 328 / 65.6<br>(328 / 65.3) | 328 / 65.5<br>(328 / 65.2) | 328 / 65.6<br>(328 / 65.2) |
| `mathri_sinc_p0_x8` | [-π/2, π/2] | 156 / 13.6<br>(157 / 13.9) | 176 / 15.3<br>(179 / 16.0) | 176 / 15.3<br>(178 / 15.9) | 177 / 15.4<br>(178 / 16.0) |
| | All (log-uniform) | 527 / 59.5<br>(527 / 59.3) | 614 / 70.8<br>(617 / 70.5) | 612 / 70.8<br>(616 / 70.6) | 614 / 71.1<br>(617 / 70.6) |
| pxfm `f_sincf` | [-π/2, π/2] | 56.1 / 9.1 | 56.2 / 9.1 | 56.2 / 9.1 | 56.2 / 9.0 |
| | All (log-uniform) | 68.4 / 24.6 | 68.6 / 24.6 | 68.3 / 24.7 | 68.6 / 24.6 |
| `mathri_sincf_p0` | [-π/2, π/2] | 50.2 / 8.2<br>(57.2 / 8.4) | 78.3 / 11.0<br>(78.2 / 11.0) | 78.2 / 11.0<br>(78.3 / 11.0) | 78.3 / 11.0<br>(78.2 / 11.0) |
| | All (log-uniform) | 59.3 / 25.4<br>(67.5 / 25.2) | 60.1 / 24.9<br>(60.6 / 25.0) | 59.6 / 24.9<br>(60.5 / 25.0) | 59.9 / 25.0<br>(60.7 / 24.9) |
| `mathri_sincf_p0_x4` | [-π/2, π/2] | 60.2 / 5.2<br>(67.2 / 6.6) | 85.7 / 9.0<br>(85.7 / 9.0) | 85.8 / 9.0<br>(86.1 / 9.0) | 85.7 / 9.0<br>(85.8 / 9.0) |
| | All (log-uniform) | 193 / 33.7<br>(203 / 34.7) | 136 / 19.5<br>(136 / 19.6) | 136 / 19.5<br>(136 / 19.6) | 136 / 19.5<br>(136 / 19.5) |
| `mathri_sincf_p0_x8` | [-π/2, π/2] | 88.4 / 5.1<br>(98.0 / 6.2) | 130 / 8.7<br>(130 / 8.7) | 130 / 8.7<br>(130 / 8.7) | 130 / 8.7<br>(130 / 8.7) |
| | All (log-uniform) | 319 / 32.6<br>(320 / 32.8) | 211 / 18.9<br>(210 / 18.7) | 211 / 18.8<br>(211 / 18.8) | 210 / 18.8<br>(211 / 18.9) |
| `mathri_sincf_p0_x16` | [-π/2, π/2] | 140 / 6.1<br>(152 / 7.3) | 169 / 8.0<br>(169 / 8.1) | 169 / 8.1<br>(169 / 8.1) | 169 / 8.0<br>(169 / 8.1) |
| | All (log-uniform) | 590 / 34.3<br>(603 / 35.9) | 319 / 17.6<br>(319 / 17.9) | 319 / 17.9<br>(319 / 17.9) | 319 / 18.0<br>(319 / 18.0) |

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

`mathri_sinc_p0` (`Mathri/Special/Sinc/F64/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sinc.F64.sdFn_spec`). With FMA and without it, the program is the same but for the sine as a pair and
the quotient's residual (`Mathri.F64.FmaChoice`). With `a = |x|`:

    a < 2^-26       1
    a < 2^400       (h + l)/a                               h + l ≈ sin a
    otherwise       ((h + l)/(a·2^-640))·2^-640

* **`sin a` as a pair** (`Mathri.Special.Sin.sinAPC`, `Mathri/Special/Sin/F64/AbsPair.lean`), within `41·2^-64`
  relatively. With FMA: the reductions of `mathri_sin_cr` (Cody–Waite below `2^30`, Payne–Hanek from there on) and
  the kernel of its first stage. Without (`Mathri/Special/Sin/F64/NoFma/AbsPair.lean`, written by
  `tools/gen_sinabspair.py`): the reductions of the FMA-free `mathri_sin_p0` (Cody–Waite below 64, Payne–Hanek
  from there on) and the pair kernel of the FMA-free `mathri_sin_cr`.
* **The quotient** (`Mathri.Special.Sinc.dqPair`): `q = h/d`, the exact residual of `q·d` by an FMA or by Dekker's product, and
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
