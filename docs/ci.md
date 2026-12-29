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
| `mathri_cif_p0` | (0, π/2] | 56.2 / 13.9<br>(71.0 / 18.8) | 135 / 138<br>(150 / 154) | 135 / 138<br>(150 / 154) | 134 / 138<br>(150 / 154) |
| | All (log-uniform) | 125 / 44.6<br>(136 / 56.5) | 201 / 205<br>(218 / 222) | 201 / 205<br>(218 / 222) | 201 / 205<br>(218 / 222) |
| `mathri_cif_p0_x4` | (0, π/2] | 120 / 21.3<br>(143 / 26.2) | 205 / 52.5<br>(223 / 57.6) | 205 / 52.5<br>(223 / 57.6) | 205 / 52.5<br>(223 / 57.6) |
| | All (log-uniform) | 377 / 82.3<br>(436 / 98.2) | 458 / 116<br>(516 / 130) | 457 / 116<br>(516 / 130) | 458 / 116<br>(516 / 130) |
| `mathri_cif_p0_x8` | (0, π/2] | 216 / 21.9<br>(269 / 29.0) | 312 / 37.7<br>(363 / 44.4) | 311 / 37.6<br>(363 / 44.2) | 311 / 37.6<br>(363 / 44.3) |
| | All (log-uniform) | 811 / 96.9<br>(980 / 117) | 906 / 112<br>(1076 / 134) | 907 / 112<br>(1074 / 134) | 906 / 112<br>(1073 / 133) |
| `mathri_cif_p0_x16` | (0, π/2] | 427 / 24.4<br>(675 / 40.4) | 531 / 32.5<br>(782 / 48.2) | 532 / 32.5<br>(782 / 48.1) | 532 / 32.5<br>(783 / 48.2) |
| | All (log-uniform) | 1796 / 110<br>(2282 / 140) | 1903 / 118<br>(2388 / 148) | 1905 / 118<br>(2384 / 148) | 1902 / 118<br>(2387 / 148) |
| GSL `gsl_sf_Ci` | (0, π/2] | 136 / 49.0 | 136 / 49.5 | 136 / 49.5 | 136 / 49.5 |
| | All (log-uniform) | 169 / 66.8 | 168 / 66.7 | 168 / 66.5 | 168 / 66.4 |
| Cephes `sici` | (0, π/2] | 99.2 / 87.7 | 99.7 / 86.0 | 99.4 / 84.8 | 99.2 / 84.3 |
| | All (log-uniform) | 88.8 / 65.6 | 88.3 / 62.5 | 88.6 / 60.9 | 88.8 / 62.6 |
| `mathri_ci_p0` | (0, π/2] | 50.0 / 13.5<br>(65.1 / 18.1) | 129 / 130<br>(144 / 145) | 129 / 130<br>(144 / 145) | 129 / 130<br>(144 / 145) |
| | All (log-uniform) | 128 / 42.6<br>(137 / 49.2) | 210 / 210<br>(222 / 222) | 211 / 210<br>(222 / 222) | 211 / 210<br>(221 / 222) |
| `mathri_ci_p0_x2` | (0, π/2] | 78.6 / 19.1<br>(89.9 / 23.3) | 164 / 83.4<br>(172 / 89.0) | 162 / 83.9<br>(171 / 88.7) | 162 / 83.5<br>(171 / 88.8) |
| | All (log-uniform) | 187 / 59.4<br>(195 / 66.7) | 274 / 139<br>(282 / 143) | 274 / 139<br>(282 / 143) | 274 / 139<br>(281 / 143) |
| `mathri_ci_p0_x4` | (0, π/2] | 135 / 22.0<br>(155 / 26.6) | 228 / 54.4<br>(247 / 59.7) | 228 / 54.3<br>(248 / 59.6) | 228 / 54.4<br>(247 / 59.6) |
| | All (log-uniform) | 349 / 72.9<br>(375 / 80.6) | 439 / 108<br>(468 / 115) | 439 / 108<br>(468 / 115) | 440 / 108<br>(468 / 115) |
| `mathri_ci_p0_x8` | (0, π/2] | 211 / 21.8<br>(264 / 28.9) | 312 / 37.9<br>(365 / 44.3) | 312 / 38.0<br>(365 / 44.3) | 314 / 37.9<br>(364 / 44.2) |
| | All (log-uniform) | 711 / 86.8<br>(809 / 98.1) | 825 / 102<br>(919 / 114) | 824 / 102<br>(920 / 114) | 825 / 102<br>(919 / 114) |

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
