# `mathri_rgammaf_*` and `mathri_rgamma_*`: the reciprocal gamma function, `rgamma(x) = 1/Γ(x)`

Entire: `0` at `0` and the negative integers, the poles of `Γ`. `±0` give `±0`, the negative integers and `+∞` give
`+0`, `-∞` and NaN give NaN. Between the negative integers `1/Γ` leaves the finite range from `x ≈ -33.4` (binary32),
`≈ -169.5` (binary64) down: there the result is `±∞`, of the sign of `1/Γ(x)`, only where a value within the stated ulps
is beyond the largest finite one (`Close32`, `Close64`, as for `rootn` and `tgamma`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_gammainv` | [-π/2, π/2] | 218 / 68.8 | 217 / 68.4 | 218 / 68.8 | 218 / 68.4 |
| | All (log-uniform) | 118 / 43.5 | 118 / 43.2 | 118 / 43.0 | 118 / 42.9 |
| Cephes `rgamma` | [-π/2, π/2] | 148 / 45.1 | 148 / 45.6 | 149 / 45.4 | 148 / 45.6 |
| | All (log-uniform) | 70.1 / 37.0 | 94.2 / 40.7 | 69.9 / 35.8 | 93.9 / 40.2 |
| `mathri_rgamma_p2` | [-π/2, π/2] | 225 / 92.9<br>(225 / 93.2) | 123 / 35.5<br>(123 / 35.5) | 123 / 35.5<br>(122 / 35.6) | 122 / 35.4<br>(122 / 35.5) |
| | All (log-uniform) | 43.6 / 32.3<br>(43.6 / 32.2) | 55.2 / 51.7<br>(55.1 / 51.6) | 55.3 / 51.8<br>(55.1 / 51.7) | 55.1 / 51.7<br>(55.2 / 51.7) |
| `mathri_rgamma_p2_x2` | [-π/2, π/2] | 278 / 96.7<br>(278 / 96.9) | 141 / 31.8<br>(142 / 31.8) | 142 / 32.0<br>(142 / 31.7) | 142 / 31.9<br>(141 / 31.8) |
| | All (log-uniform) | 97.8 / 35.0<br>(97.6 / 34.5) | 97.5 / 46.4<br>(97.7 / 46.3) | 97.4 / 46.3<br>(97.8 / 46.4) | 97.5 / 46.3<br>(97.6 / 46.4) |
| `mathri_rgamma_p2_x4` | [-π/2, π/2] | 451 / 97.7<br>(451 / 97.6) | 202 / 32.7<br>(203 / 32.7) | 203 / 32.9<br>(202 / 32.6) | 202 / 32.7<br>(203 / 32.7) |
| | All (log-uniform) | 153 / 28.6<br>(152 / 28.8) | 199 / 45.1<br>(199 / 45.1) | 199 / 45.9<br>(198 / 45.0) | 199 / 45.1<br>(199 / 45.1) |
| `mathri_rgamma_p2_x8` | [-π/2, π/2] | 755 / 89.6<br>(756 / 89.7) | 272 / 29.6<br>(273 / 29.6) | 272 / 29.7<br>(272 / 29.6) | 273 / 29.5<br>(273 / 29.7) |
| | All (log-uniform) | 260 / 29.9<br>(260 / 30.0) | 367 / 43.9<br>(366 / 43.8) | 367 / 43.8<br>(366 / 43.8) | 366 / 43.8<br>(366 / 43.8) |
| GSL `gsl_sf_gammainv` | [-π/2, π/2] | 222 / 70.0 | 224 / 70.3 | 224 / 70.1 | 224 / 70.4 |
| | All (log-uniform) | 131 / 50.3 | 133 / 50.1 | 133 / 50.1 | 133 / 50.2 |
| Cephes `rgammaf` | [-π/2, π/2] | 125 / 37.9 | 125 / 37.2 | 125 / 37.2 | 125 / 37.2 |
| | All (log-uniform) | 69.6 / 38.1 | 86.0 / 38.1 | 69.3 / 36.4 | 86.1 / 38.3 |
| `mathri_rgammaf_p0` | [-π/2, π/2] | 230 / 95.0<br>(230 / 94.4) | 126 / 46.0<br>(126 / 45.8) | 126 / 45.7<br>(126 / 45.7) | 126 / 46.0<br>(126 / 46.1) |
| | All (log-uniform) | 91.6 / 50.8<br>(91.6 / 50.7) | 43.9 / 32.7<br>(43.9 / 32.8) | 44.1 / 32.8<br>(43.9 / 32.8) | 43.9 / 32.8<br>(43.8 / 32.8) |
| `mathri_rgammaf_p0_x4` | [-π/2, π/2] | 433 / 95.7<br>(433 / 95.4) | 158 / 25.5<br>(159 / 25.4) | 158 / 25.4<br>(158 / 25.5) | 158 / 25.4<br>(158 / 25.5) |
| | All (log-uniform) | 322 / 73.6<br>(323 / 73.4) | 131 / 24.2<br>(131 / 24.3) | 131 / 24.3<br>(133 / 24.7) | 131 / 24.2<br>(131 / 24.1) |
| `mathri_rgammaf_p0_x8` | [-π/2, π/2] | 741 / 86.7<br>(742 / 86.5) | 232 / 22.7<br>(232 / 22.6) | 232 / 22.7<br>(232 / 22.6) | 232 / 22.6<br>(232 / 22.7) |
| | All (log-uniform) | 710 / 84.7<br>(709 / 84.8) | 238 / 23.6<br>(238 / 23.6) | 238 / 23.6<br>(238 / 23.5) | 238 / 23.6<br>(238 / 23.6) |
| `mathri_rgammaf_p0_x16` | [-π/2, π/2] | 1492 / 92.7<br>(1497 / 92.8) | 402 / 23.5<br>(403 / 23.5) | 402 / 23.6<br>(401 / 23.5) | 402 / 23.4<br>(404 / 23.2) |
| | All (log-uniform) | 1828 / 113<br>(1832 / 113) | 464 / 27.3<br>(466 / 27.4) | 464 / 27.3<br>(465 / 27.3) | 465 / 27.3<br>(465 / 27.3) |

## The binary32 program

`mathri_rgammaf_p0` (`Mathri/Special/Rgamma/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Rgamma.F32.rgfFn_spec`). With `X = x` in binary64 and `y = tgamma(X)`:

    y NaN        +0, a negative integer
    x < -64      ±∞
    otherwise    round(1/y)

* `tgamma` is the body of the FMA-free `mathri_tgamma_p0` ([tgamma.md](tgamma.md)), called as a C function of its own:
  within an ulp, and NaN at the negative integers. Its Stirling series and its reflection are C functions of
  their own (`Mathri.Tgamma.F64.P0.GenFree.p0Wide`), never inlined in the SPMD versions (`Mathri.Emit.Vec.isFramed`), which
  keeps the stack frames within a page on 16 lanes.
* From `-64` on `|Γ(x)| ≥ 2^-300` (the reflection), so the quotient is within `2^-40` relatively, and the one
  rounding to binary32 gives one of the two neighbours, subnormal results and `±∞` included (`Mathri.F64.rnd_close`).
  Where `tgamma` overflows, `1/Γ(x) < 2^-200` and the result is a zero.
* Below `-64` a non-integer binary32 is `2^-17` or more from the integers and `|1/Γ(x)| ≥ 2^200`. The sign is that of
  `x - 2M`, `M` the integer nearest to `x/2` (`Mathri/Special/Rgamma/Parity.lean`, exact in binary64).

Outside round-to-nearest, `mathri_rgammaf_p0` runs `mathri_rgammaf_p0_any`: `1/(y·p)` in binary64 in the caller's mode, `y` the kernel of the FMA-free `mathri_tgammaf_p0`, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Rgamma/F32/P0/Any.lean)).

## The binary64 program

`mathri_rgamma_p2` (`Mathri/Special/Rgamma/F64/Fn.lean`) is within 4 ulp on every finite input, with no axiom
(`Mathri.Special.Rgamma.F64.rgdFn_spec`), on the same `tgamma`; `y = tgamma(x)`, or `tgamma(x + 1)` for `-256 ≤ x < -128`:

    y NaN              +0, a negative integer
    x < -256           ±∞
    -256 ≤ x < -128    16·((x/16)/y), or ±∞ where |y| < 2^-1018 or |(x/16)/y| ≥ 2^1020
    y = ±∞             x for |x| < 1/4
                       (1/tgamma(x - 8))/((x - 1)(x - 2)…(x - 8)) for x < 179
                       +0 beyond
    otherwise          1/y

* The ulp of `tgamma` is worth up to two ulps of `1/y`, and the rounding of the quotient up to one: the theorem is
  within 4 ulp, no public name `_p0` or `_p1` exists (`Fam.minP`). They need `Γ` as a pair before its last rounding.
* On the left `1/Γ(x) = x/Γ(x + 1)` keeps the divisor a normal number wherever the result is finite.
* On the right `Γ(x)` overflows before `1/Γ(x)` underflows: there the results are subnormal, and eight exact factors
  bring the argument back.

Neither program has an FMA, so that both ladders run them. There is no `_cr` and no `_in` in either format: they need a
search of the hardest cases, which has not been made.

Outside round-to-nearest, `_p2` first takes, in the caller's mode, the reciprocal of the double-double of the quick kernel of [`tgamma`](tgamma.md#the-quick-kernel) on `-1.59 < x < 2.4`, with `x` itself below 2<sup>-60</sup> and `+0` from 256 on; other `x` go behind the mode switch ([`Any.lean`](../Mathri/Special/Rgamma/F64/P2/Any.lean)).

## Tests

`tests/ext_rgamma.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude, around the thresholds and next to the negative integers (`tools/check_ext.py`).
