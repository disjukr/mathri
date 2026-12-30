# `mathri_fresnel_sf_*`, `mathri_fresnel_cf_*`: the binary32 Fresnel integrals

`S(x) = ∫₀ˣ sin(πt²/2) dt` and `C(x) = ∫₀ˣ cos(πt²/2) dt`, odd functions that oscillate around `±1/2`
with an amplitude of `1/(π|x|)`: `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

`mathri_fresnel_sf_p0` and `mathri_fresnel_cf_p0` are within an ulp on every finite input, with no axiom
(`Mathri.Special.Fresnel.fresF_spec`). There is no `_cr` and no `_in`: they need a search of the inputs hardest
to round.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `fresnlf` | [-π/2, π/2] | 45.1 / 21.0 | 44.7 / 21.0 | 45.0 / 21.1 | 45.1 / 21.0 |
| | All (log-uniform) | 53.3 / 36.8 | 53.6 / 36.1 | 53.6 / 36.1 | 53.7 / 36.0 |
| `mathri_fresnel_cf_p0` | [-π/2, π/2] | 88.3 / 27.1<br>(88.7 / 27.1) | 167 / 168<br>(168 / 168) | 167 / 168<br>(168 / 168) | 168 / 168<br>(168 / 168) |
| | All (log-uniform) | 61.2 / 21.3<br>(61.2 / 21.4) | 141 / 141<br>(141 / 141) | 141 / 141<br>(142 / 141) | 142 / 141<br>(142 / 141) |
| `mathri_fresnel_cf_p0_x4` | [-π/2, π/2] | 157 / 28.5<br>(157 / 28.4) | 246 / 62.0<br>(246 / 62.2) | 246 / 62.1<br>(246 / 62.1) | 246 / 62.2<br>(246 / 62.2) |
| | All (log-uniform) | 113 / 15.8<br>(113 / 15.8) | 195 / 49.8<br>(195 / 49.8) | 195 / 49.8<br>(194 / 49.7) | 195 / 49.8<br>(194 / 49.8) |
| `mathri_fresnel_cf_p0_x8` | [-π/2, π/2] | 252 / 25.8<br>(252 / 25.7) | 344 / 41.7<br>(344 / 41.6) | 344 / 41.6<br>(344 / 41.6) | 344 / 41.6<br>(343 / 41.7) |
| | All (log-uniform) | 189 / 18.2<br>(190 / 18.2) | 283 / 34.1<br>(282 / 34.1) | 282 / 34.2<br>(282 / 34.2) | 282 / 34.2<br>(283 / 34.2) |
| `mathri_fresnel_cf_p0_x16` | [-π/2, π/2] | 437 / 25.6<br>(438 / 25.7) | 543 / 33.4<br>(544 / 33.5) | 542 / 33.4<br>(544 / 33.5) | 543 / 33.3<br>(544 / 33.5) |
| | All (log-uniform) | 374 / 21.8<br>(377 / 21.9) | 480 / 29.6<br>(486 / 29.8) | 480 / 29.5<br>(485 / 29.9) | 481 / 29.5<br>(485 / 29.8) |
| Cephes `fresnlf` | [-π/2, π/2] | 45.0 / 21.0 | 44.5 / 21.0 | 44.7 / 21.1 | 45.0 / 21.0 |
| | All (log-uniform) | 50.7 / 36.8 | 50.8 / 36.1 | 50.9 / 36.1 | 50.7 / 36.1 |
| `mathri_fresnel_sf_p0` | [-π/2, π/2] | 88.9 / 27.1<br>(88.9 / 27.1) | 168 / 168<br>(168 / 168) | 167 / 168<br>(168 / 168) | 168 / 168<br>(168 / 168) |
| | All (log-uniform) | 61.5 / 21.3<br>(61.4 / 21.3) | 141 / 142<br>(141 / 142) | 141 / 141<br>(141 / 142) | 141 / 141<br>(141 / 142) |
| `mathri_fresnel_sf_p0_x4` | [-π/2, π/2] | 157 / 28.7<br>(158 / 28.7) | 239 / 60.7<br>(239 / 60.6) | 239 / 60.7<br>(239 / 60.8) | 255 / 64.8<br>(240 / 60.6) |
| | All (log-uniform) | 113 / 16.1<br>(113 / 16.0) | 196 / 50.1<br>(195 / 49.9) | 195 / 50.0<br>(196 / 49.9) | 197 / 50.5<br>(196 / 50.1) |
| `mathri_fresnel_sf_p0_x8` | [-π/2, π/2] | 254 / 25.8<br>(257 / 26.4) | 346 / 42.1<br>(349 / 42.3) | 347 / 42.1<br>(349 / 42.3) | 347 / 42.1<br>(349 / 42.3) |
| | All (log-uniform) | 190 / 18.3<br>(193 / 18.7) | 283 / 34.3<br>(284 / 34.4) | 283 / 34.3<br>(285 / 34.4) | 284 / 34.3<br>(285 / 34.5) |
| `mathri_fresnel_sf_p0_x16` | [-π/2, π/2] | 438 / 25.8<br>(439 / 25.8) | 544 / 33.3<br>(543 / 33.4) | 543 / 33.3<br>(544 / 33.3) | 543 / 33.3<br>(544 / 33.3) |
| | All (log-uniform) | 377 / 22.0<br>(378 / 22.0) | 481 / 29.4<br>(482 / 29.4) | 482 / 29.5<br>(482 / 29.4) | 481 / 29.4<br>(482 / 29.5) |

## The program

`Mathri/Special/Fresnel/F32/Fn.lean`, in binary64, with `a = |x|` and `z = a²`, which is exact:

    a < 3/4:            S = (a·z)·Q(z²),  C = a·Q(z²)            the series
    3/4 ≤ a < 2^24:     S = 1/2 - (F·cos θ + G·sin θ),  C = 1/2 + (F·sin θ - G·cos θ),  θ = πz/2
      a < 8:            F, G = polynomials of degree 9 in a - C[i],  i = ⌊16a⌋
      a ≥ 8:            F = 1/(πa) - 3/(π³a⁵) + 105/(π⁵a⁹),  G = 1/(π²a³) - 15/(π⁴a⁷)
    2^24 ≤ a, ±∞:       1/2

then the sign of `x` and one rounding to binary32. No FMA: the same programs serve both ladders.

**Large arguments.** `θ` is not rounded. `z - 4·rint(z/4)` is exact in binary64, and so is the reduction
of 64 times it to the nearest integer (`Mathri.Special.Fresnel.trig_spec`): `sin θ` and `cos θ` come from the
kernel of `sinpif` at an exact argument, within `2^-38`, for all `a < 2^24`. From there on `±1/2` is
within an ulp.

## The certificate

For any differentiable `F` and `G`, `S + F·cos θ + G·sin θ` and `C - F·sin θ + G·cos θ` have the
derivatives `r₁·cos θ + r₂·sin θ` and `r₂·cos θ - r₁·sin θ`, with `r₁ = F' + πx·G` and
`r₂ = G' - πx·F + 1` (`Mathri/Special/Fresnel/Real.lean`). Where the residuals are small the two sums stay
constant, and errors add up without growing:

* on `[0, 8]`, the kernel checks that the polynomials of 128 cells have residuals below `2^-36` and
  join within `2^-42`, from `F = G = 1/2` at `0`: both sums are within `2^-31` of `1/2`
  (`Mathri.Special.Fresnel.near`);
* from `8` on, the series have `r₂ = 0` and `r₁ = -945/(π⁵x¹⁰)`, whose integral to infinity is below
  `2^-28` (`Mathri.Special.Fresnel.Near.tail`).

So neither the limits `1/2` nor an asymptotic expansion need a proof of their own. From `3/4` on both
integrals are above `1/8` (by `F² + G² ≤ 0.36²`), where half an ulp is at least `2^-27`.
