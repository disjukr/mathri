# `mathri_cif_*` and `mathri_ci_*`: `ci`

`ci x = Ci(x) = γ + ln x + ∫₀ˣ (cos(t) - 1)/t dt` for `x > 0`, the cosine integral (`Mathri.Special.SinInt.ciR`), also
`-∫ₓ^∞ cos(t)/t dt`. It goes to `-∞` at `0`, and is about `sin(x)/x` for large `x`, with a zero near every multiple of `π`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_Ci` | (0, π/2] | 142 / 52.5 | 142 / 52.1 | 142 / 52.1 | 142 / 51.9 |
| | All (log-uniform) | 195 / 86.6 | 196 / 86.1 | 195 / 86.0 | 195 / 85.8 |
| Cephes `sicif` | (0, π/2] | 110 / 59.0 | 110 / 58.0 | 110 / 57.6 | 110 / 57.9 |
| | All (log-uniform) | 106 / 55.1 | 107 / 53.5 | 107 / 53.5 | 106 / 53.5 |
| `mathri_cif_p0` | (0, π/2] | 56.3 / 14.0<br>(70.9 / 19.0) | 135 / 138<br>(150 / 152) | 135 / 138<br>(150 / 152) | 135 / 138<br>(149 / 152) |
| | All (log-uniform) | 124 / 44.4<br>(136 / 56.8) | 202 / 206<br>(217 / 222) | 202 / 206<br>(217 / 222) | 202 / 206<br>(217 / 222) |
| `mathri_cif_p0_x4` | (0, π/2] | 120 / 21.0<br>(141 / 26.2) | 202 / 52.0<br>(224 / 58.0) | 202 / 51.8<br>(223 / 58.0) | 202 / 52.0<br>(223 / 57.9) |
| | All (log-uniform) | 372 / 81.2<br>(431 / 97.1) | 451 / 114<br>(513 / 129) | 451 / 114<br>(512 / 129) | 452 / 115<br>(514 / 129) |
| `mathri_cif_p0_x8` | (0, π/2] | 215 / 22.0<br>(268 / 29.0) | 308 / 37.5<br>(362 / 44.5) | 308 / 37.6<br>(363 / 44.5) | 309 / 37.5<br>(363 / 44.6) |
| | All (log-uniform) | 789 / 94.2<br>(961 / 115) | 881 / 109<br>(1056 / 131) | 880 / 109<br>(1057 / 131) | 881 / 109<br>(1057 / 131) |
| `mathri_cif_p0_x16` | (0, π/2] | 426 / 24.5<br>(670 / 40.5) | 534 / 32.7<br>(769 / 47.4) | 535 / 32.8<br>(770 / 47.4) | 534 / 32.6<br>(769 / 47.3) |
| | All (log-uniform) | 1770 / 108<br>(2188 / 135) | 1875 / 116<br>(2292 / 143) | 1874 / 116<br>(2291 / 143) | 1876 / 116<br>(2290 / 142) |
| GSL `gsl_sf_Ci` | (0, π/2] | 136 / 49.0 | 136 / 49.5 | 136 / 49.5 | 136 / 49.5 |
| | All (log-uniform) | 169 / 66.8 | 168 / 66.7 | 168 / 66.5 | 168 / 66.4 |
| Cephes `sici` | (0, π/2] | 99.2 / 87.7 | 99.7 / 86.0 | 99.4 / 84.8 | 99.2 / 84.3 |
| | All (log-uniform) | 88.8 / 65.6 | 88.3 / 62.5 | 88.6 / 60.9 | 88.8 / 62.6 |
| `mathri_ci_p0` | (0, π/2] | 50.0 / 13.5<br>(64.8 / 18.1) | 129 / 130<br>(144 / 146) | 129 / 130<br>(144 / 145) | 130 / 130<br>(144 / 145) |
| | All (log-uniform) | 128 / 43.1<br>(138 / 48.7) | 211 / 211<br>(224 / 225) | 210 / 210<br>(225 / 225) | 211 / 210<br>(223 / 225) |
| `mathri_ci_p0_x2` | (0, π/2] | 79.1 / 19.2<br>(89.2 / 23.7) | 162 / 83.0<br>(171 / 89.4) | 162 / 82.8<br>(171 / 89.4) | 162 / 83.0<br>(171 / 89.3) |
| | All (log-uniform) | 186 / 58.5<br>(193 / 65.9) | 272 / 138<br>(281 / 143) | 272 / 138<br>(281 / 143) | 272 / 138<br>(280 / 143) |
| `mathri_ci_p0_x4` | (0, π/2] | 134 / 21.9<br>(154 / 26.7) | 224 / 54.0<br>(247 / 59.6) | 224 / 54.0<br>(247 / 59.5) | 224 / 53.9<br>(247 / 59.6) |
| | All (log-uniform) | 344 / 72.2<br>(370 / 80.0) | 436 / 107<br>(462 / 113) | 437 / 108<br>(461 / 113) | 436 / 107<br>(461 / 113) |
| `mathri_ci_p0_x8` | (0, π/2] | 207 / 21.8<br>(263 / 28.7) | 311 / 37.4<br>(366 / 44.5) | 310 / 37.4<br>(367 / 44.5) | 310 / 37.4<br>(366 / 44.6) |
| | All (log-uniform) | 694 / 84.2<br>(776 / 93.3) | 803 / 99.5<br>(887 / 110) | 803 / 99.5<br>(890 / 110) | 802 / 99.6<br>(888 / 110) |

## What they promise

For every finite `x > 0` (`Mathri.Special.Ci.F64.P0.Gen.p0`, `Mathri.Special.Ci.F32.P0.Gen.p0`):

| `x` | `mathri_ci_p0` | `mathri_cif_p0` |
| --- | --- | --- |
| `x < 8`, with the first three zeros, `0.61650…`, `3.38418…` and `6.42704…` | an ulp of `Ci(x)` | an ulp |
| `8 ≤ x < 2^120` | the larger of an ulp of `Ci(x)` and `2^-55/x` | the larger of an ulp and `2^-52/x` |
| `2^120 ≤ x` | an ulp | an ulp |

`|Ci(x)|` is at most about `1/x`, whose ulp is at least `2^-53/x` in binary64 and `2^-24/x` in binary32. The absolute bound is
the larger one only where `|Ci(x)|` is below about `2^-2/x` (binary64) or `2^-28/x` (binary32), that is close to a zero.
There the result has a small absolute error, but not always a small relative one. A bound in ulps for all `x` would need to
know how close a floating-point number comes to one of the zeros of `Ci`, a search like those of the hardest cases, which
has not been made. From `2^120` on, `Ci(x)` is `sin(x)/x` to more than the precision of either format, and `sin` has a proved
bound of that kind.

`±0` give `-∞`, `+∞` gives `+0`, NaN gives NaN. `x < 0` gives NaN: `Ci` has a branch cut there, `Ci(-x) = Ci(x) ± iπ`. Libraries
differ: Cephes, and SciPy with it, give the real part `Ci(|x|)`; GSL reports a domain error.

`mathri_ci_pN` promises `2^N` times these bounds, and runs `_p0`. The proofs are for round-to-nearest, and use no axiom but
Lean's three. There is no `_cr` or `_in` version.

## The binary64 program

`Mathri/Special/Ci/F64/Fn.lean`:

    2^-1022 ≤ x < 1/4    γ + log x + x²·(-1/4 + x²/96 - …)      the logarithm as a pair of doubles
    1/4 ≤ x < 8          the row of x: Ci(c + z), z = x - c exact, 16 centers c to a binade
    8 ≤ x < 2^59         (F·sin x - G·cos x)/x                   F = x·f(x), G = x·g(x)
    2^59 ≤ x             sin(x)/x, the kernel of mathri_sinc_p0
    otherwise            out of line: subnormal x, 0, x < 0, infinities, NaN

* The rows of the three zeros below 8 have the double next to the zero as their center, as for `expint`
  ([expint.md](expint.md)).
* `F` and `G` come from the same rows as in `mathri_si_p0` ([si.md](si.md)); the table of `ci` has a copy of them. Near a zero the two products cancel, so that all is
  done in pairs of doubles: the reduction of `x` modulo `π/128` (Cody–Waite below `2^30` with FMA, else Payne–Hanek), sine and
  cosine, `F`, `G`, and the two products. The residual of `u = RN(1/x)` is corrected to first order. The value that the last
  addition rounds is within `2^-57/x` of `Ci(x)` (`Mathri.Special.Ci.F64.cfar_spec`).

The tables are written by [`tools/gen_sici64.py`](../tools/gen_sici64.py).

## The binary32 program

`mathri_cif_p0` calls the binary64 program and rounds its result once (`Mathri/Special/Ci/F32/P0/Spec.lean`).

## The proof

As for `si` ([si.md](si.md)), with `ln x` added to the series below 8. `Mathri.Special.Ci.F64.far_real` adds up the errors of the
pairs. From `2^59` on, `|Ci(x) - sin(x)/x| ≤ 2/x²` (`Mathri.Special.SinInt.ci_huge`), and `sin x` cannot be tiny for a binary64 `x`
(`Mathri.Special.Ci.F64.huge_spec`). The result is `Mathri.Special.Ci.F64.ciF_spec`.

## Tests

`tests/ext_ci.c` compares both functions and their SPMD versions with MPFR (`tests/ref_sici.h`, as for `si`) on random inputs,
around the first 24 zeros and three later ones, and at the ends of the program's ranges (`tools/check_ext.py`).
