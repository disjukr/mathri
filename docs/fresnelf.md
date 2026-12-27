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
| `mathri_fresnel_cf_p0` | [-π/2, π/2] | 89.1 / 27.4<br>(88.8 / 27.4) | 169 / 170<br>(169 / 172) | 169 / 170<br>(169 / 172) | 169 / 170<br>(169 / 172) |
| | All (log-uniform) | 61.0 / 21.6<br>(61.1 / 21.5) | 141 / 142<br>(141 / 142) | 141 / 142<br>(141 / 142) | 141 / 142<br>(141 / 142) |
| `mathri_fresnel_cf_p0_x4` | [-π/2, π/2] | 159 / 29.1<br>(159 / 29.1) | 244 / 62.0<br>(244 / 62.0) | 245 / 62.0<br>(245 / 62.0) | 244 / 62.0<br>(244 / 62.1) |
| | All (log-uniform) | 115 / 16.2<br>(115 / 16.1) | 198 / 50.5<br>(197 / 50.4) | 197 / 50.5<br>(197 / 50.4) | 197 / 50.4<br>(197 / 50.4) |
| `mathri_fresnel_cf_p0_x8` | [-π/2, π/2] | 258 / 27.1<br>(258 / 27.1) | 358 / 43.6<br>(358 / 43.5) | 358 / 43.5<br>(358 / 43.7) | 358 / 43.6<br>(358 / 43.5) |
| | All (log-uniform) | 195 / 19.2<br>(195 / 19.2) | 295 / 35.6<br>(295 / 35.7) | 296 / 35.6<br>(295 / 35.6) | 295 / 35.7<br>(296 / 35.7) |
| `mathri_fresnel_cf_p0_x16` | [-π/2, π/2] | 433 / 25.4<br>(433 / 25.6) | 537 / 33.0<br>(538 / 33.0) | 537 / 33.0<br>(538 / 32.9) | 537 / 33.0<br>(537 / 32.9) |
| | All (log-uniform) | 374 / 21.8<br>(374 / 22.0) | 479 / 29.4<br>(479 / 29.4) | 480 / 29.4<br>(480 / 29.4) | 480 / 29.4<br>(480 / 29.5) |
| Cephes `fresnlf` | [-π/2, π/2] | 45.0 / 21.0 | 44.5 / 21.0 | 44.7 / 21.1 | 45.0 / 21.0 |
| | All (log-uniform) | 50.7 / 36.8 | 50.8 / 36.1 | 50.9 / 36.1 | 50.7 / 36.1 |
| `mathri_fresnel_sf_p0` | [-π/2, π/2] | 88.9 / 27.4<br>(88.8 / 27.4) | 169 / 172<br>(169 / 172) | 168 / 172<br>(169 / 172) | 169 / 172<br>(169 / 172) |
| | All (log-uniform) | 60.9 / 21.5<br>(61.1 / 21.6) | 141 / 142<br>(141 / 142) | 141 / 142<br>(141 / 142) | 141 / 142<br>(141 / 142) |
| `mathri_fresnel_sf_p0_x4` | [-π/2, π/2] | 160 / 29.4<br>(159 / 29.4) | 246 / 62.6<br>(246 / 62.7) | 246 / 62.6<br>(246 / 62.6) | 246 / 62.5<br>(245 / 62.6) |
| | All (log-uniform) | 115 / 16.3<br>(115 / 16.3) | 198 / 50.6<br>(198 / 50.6) | 198 / 50.7<br>(198 / 50.5) | 198 / 50.6<br>(198 / 50.5) |
| `mathri_fresnel_sf_p0_x8` | [-π/2, π/2] | 260 / 26.9<br>(261 / 27.0) | 359 / 43.7<br>(359 / 43.7) | 359 / 43.8<br>(359 / 43.7) | 359 / 43.7<br>(359 / 43.7) |
| | All (log-uniform) | 195 / 19.2<br>(195 / 19.2) | 295 / 35.7<br>(295 / 35.7) | 295 / 35.7<br>(295 / 35.8) | 295 / 35.7<br>(295 / 35.6) |
| `mathri_fresnel_sf_p0_x16` | [-π/2, π/2] | 435 / 25.7<br>(435 / 25.7) | 543 / 33.2<br>(542 / 33.2) | 543 / 33.2<br>(543 / 33.2) | 542 / 33.2<br>(542 / 33.1) |
| | All (log-uniform) | 378 / 22.2<br>(379 / 22.2) | 484 / 29.6<br>(484 / 29.6) | 486 / 29.7<br>(486 / 29.7) | 486 / 29.6<br>(485 / 29.6) |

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
