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
| `mathri_sinc_p0` | [-π/2, π/2] | 90.7 / 18.9<br>(90.7 / 18.9) | 171 / 177<br>(171 / 176) | 171 / 177<br>(171 / 175) | 171 / 175<br>(171 / 175) |
| | All (log-uniform) | 84.0 / 37.5<br>(83.9 / 37.3) | 184 / 184<br>(184 / 184) | 184 / 184<br>(185 / 184) | 185 / 184<br>(185 / 184) |
| `mathri_sinc_p0_x2` | [-π/2, π/2] | 89.9 / 15.8<br>(89.9 / 15.8) | 176 / 90.0<br>(176 / 89.4) | 176 / 89.3<br>(176 / 89.6) | 176 / 89.7<br>(176 / 89.7) |
| | All (log-uniform) | 160 / 45.3<br>(160 / 45.3) | 245 / 124<br>(245 / 124) | 245 / 124<br>(245 / 124) | 245 / 124<br>(244 / 124) |
| `mathri_sinc_p0_x4` | [-π/2, π/2] | 118 / 15.3<br>(118 / 15.4) | 206 / 49.6<br>(206 / 49.7) | 206 / 49.6<br>(206 / 49.7) | 206 / 49.7<br>(206 / 49.7) |
| | All (log-uniform) | 290 / 56.1<br>(291 / 56.2) | 381 / 94.2<br>(381 / 94.0) | 384 / 94.5<br>(381 / 94.1) | 382 / 94.4<br>(381 / 93.8) |
| `mathri_sinc_p0_x8` | [-π/2, π/2] | 159 / 15.3<br>(159 / 15.4) | 263 / 31.8<br>(264 / 32.1) | 263 / 31.8<br>(264 / 32.0) | 263 / 32.0<br>(264 / 31.9) |
| | All (log-uniform) | 545 / 62.2<br>(545 / 62.5) | 657 / 81.5<br>(658 / 81.5) | 658 / 81.5<br>(658 / 81.5) | 658 / 81.5<br>(658 / 81.5) |
| pxfm `f_sincf` | [-π/2, π/2] | 56.1 / 9.1 | 56.2 / 9.1 | 56.2 / 9.1 | 56.2 / 9.0 |
| | All (log-uniform) | 68.4 / 24.6 | 68.6 / 24.6 | 68.3 / 24.7 | 68.6 / 24.6 |
| `mathri_sincf_p0` | [-π/2, π/2] | 50.4 / 8.4<br>(57.3 / 9.1) | 133 / 131<br>(137 / 138) | 133 / 133<br>(137 / 139) | 133 / 132<br>(137 / 138) |
| | All (log-uniform) | 63.9 / 28.1<br>(72.7 / 28.7) | 150 / 150<br>(161 / 161) | 151 / 150<br>(161 / 161) | 150 / 150<br>(162 / 161) |
| `mathri_sincf_p0_x4` | [-π/2, π/2] | 62.0 / 5.9<br>(67.4 / 7.1) | 146 / 37.1<br>(154 / 39.2) | 146 / 37.2<br>(154 / 39.2) | 146 / 37.1<br>(154 / 39.1) |
| | All (log-uniform) | 194 / 34.5<br>(200 / 35.2) | 278 / 70.6<br>(286 / 72.5) | 277 / 70.5<br>(285 / 72.3) | 278 / 70.3<br>(285 / 72.3) |
| `mathri_sincf_p0_x8` | [-π/2, π/2] | 92.8 / 5.9<br>(99.4 / 6.9) | 186 / 22.1<br>(191 / 22.8) | 185 / 22.1<br>(191 / 22.7) | 186 / 22.1<br>(191 / 22.8) |
| | All (log-uniform) | 327 / 33.6<br>(338 / 36.6) | 418 / 51.4<br>(442 / 54.6) | 419 / 51.4<br>(440 / 54.3) | 419 / 51.4<br>(440 / 54.6) |
| `mathri_sincf_p0_x16` | [-π/2, π/2] | 147 / 7.3<br>(150 / 7.4) | 255 / 15.3<br>(253 / 15.2) | 256 / 15.3<br>(254 / 15.2) | 255 / 15.2<br>(253 / 15.2) |
| | All (log-uniform) | 602 / 36.2<br>(591 / 35.0) | 719 / 44.5<br>(709 / 43.9) | 717 / 44.4<br>(707 / 43.6) | 718 / 44.4<br>(707 / 43.8) |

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

## Tests

`tests/ext_sinc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude and, in binary64, at the values nearest to random multiples of `π` (`tools/check_ext.py`).
