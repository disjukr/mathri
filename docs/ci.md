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
| `mathri_cif_p0a` | (0, π/2] | 55.9 / 13.8<br>(71.0 / 18.9) | 135 / 138<br>(150 / 153) | 135 / 138<br>(150 / 153) | 135 / 138<br>(150 / 153) |
| | All (log-uniform) | 119 / 40.9<br>(130 / 52.6) | 196 / 199<br>(211 / 214) | 196 / 199<br>(211 / 214) | 196 / 199<br>(211 / 214) |
| `mathri_cif_p0a_x4` | (0, π/2] | 118 / 20.8<br>(145 / 26.4) | 203 / 52.1<br>(225 / 57.5) | 203 / 52.2<br>(225 / 57.6) | 203 / 52.1<br>(225 / 57.7) |
| | All (log-uniform) | 366 / 78.8<br>(435 / 96.6) | 448 / 113<br>(514 / 130) | 447 / 113<br>(513 / 129) | 448 / 113<br>(514 / 129) |
| `mathri_cif_p0a_x8` | (0, π/2] | 214 / 21.8<br>(265 / 28.4) | 309 / 37.8<br>(359 / 44.5) | 309 / 37.7<br>(359 / 44.5) | 308 / 37.8<br>(359 / 44.4) |
| | All (log-uniform) | 785 / 92.8<br>(938 / 111) | 878 / 109<br>(1029 / 128) | 878 / 108<br>(1030 / 128) | 877 / 108<br>(1031 / 128) |
| `mathri_cif_p0a_x16` | (0, π/2] | 425 / 23.5<br>(657 / 39.1) | 533 / 32.6<br>(766 / 47.1) | 532 / 32.6<br>(766 / 47.3) | 532 / 32.6<br>(766 / 47.2) |
| | All (log-uniform) | 1719 / 105<br>(2129 / 131) | 1826 / 113<br>(2233 / 139) | 1821 / 113<br>(2234 / 139) | 1825 / 113<br>(2236 / 139) |
| GSL `gsl_sf_Ci` | (0, π/2] | 136 / 49.0 | 136 / 49.5 | 136 / 49.5 | 136 / 49.5 |
| | All (log-uniform) | 169 / 66.8 | 168 / 66.7 | 168 / 66.5 | 168 / 66.4 |
| Cephes `sici` | (0, π/2] | 99.2 / 87.7 | 99.7 / 86.0 | 99.4 / 84.8 | 99.2 / 84.3 |
| | All (log-uniform) | 88.8 / 65.6 | 88.3 / 62.5 | 88.6 / 60.9 | 88.8 / 62.6 |
| `mathri_ci_p0a` | (0, π/2] | 49.9 / 13.4<br>(64.7 / 18.1) | 130 / 131<br>(144 / 146) | 129 / 131<br>(144 / 146) | 129 / 131<br>(144 / 146) |
| | All (log-uniform) | 124 / 37.6<br>(134 / 43.9) | 206 / 205<br>(218 / 219) | 206 / 205<br>(216 / 219) | 206 / 205<br>(217 / 219) |
| `mathri_ci_p0a_x2` | (0, π/2] | 79.6 / 19.0<br>(89.2 / 23.8) | 162 / 82.5<br>(171 / 89.6) | 162 / 82.5<br>(171 / 89.7) | 162 / 82.5<br>(171 / 89.7) |
| | All (log-uniform) | 186 / 58.9<br>(193 / 65.9) | 274 / 138<br>(280 / 142) | 274 / 138<br>(280 / 143) | 274 / 138<br>(280 / 142) |
| `mathri_ci_p0a_x4` | (0, π/2] | 133 / 21.9<br>(157 / 27.2) | 226 / 54.7<br>(259 / 62.3) | 226 / 54.7<br>(259 / 62.4) | 227 / 54.6<br>(258 / 62.2) |
| | All (log-uniform) | 340 / 70.7<br>(372 / 79.3) | 431 / 106<br>(470 / 115) | 432 / 107<br>(470 / 115) | 432 / 106<br>(470 / 115) |
| `mathri_ci_p0a_x8` | (0, π/2] | 206 / 21.5<br>(260 / 28.4) | 310 / 37.5<br>(359 / 43.7) | 310 / 37.5<br>(359 / 43.7) | 310 / 37.6<br>(359 / 43.7) |
| | All (log-uniform) | 689 / 83.1<br>(765 / 92.0) | 801 / 99.2<br>(876 / 108) | 801 / 99.4<br>(877 / 109) | 801 / 99.4<br>(875 / 108) |

## What they promise

For every finite `x > 0` (`Mathri.Special.Ci.F64.P0A.Gen.p0`, `Mathri.Special.Ci.F32.P0A.Gen.p0`):

| `x` | `mathri_ci_p0a` | `mathri_cif_p0a` |
| --- | --- | --- |
| `x < 8`, with the first three zeros, `0.61650…`, `3.38418…` and `6.42704…` | an ulp of `Ci(x)` | an ulp |
| `8 ≤ x < 2^120` | the larger of an ulp of `Ci(x)` and `2^-53/x` | the larger of an ulp and `2^-24/x` |
| `2^120 ≤ x` | an ulp | an ulp |

This is the accuracy `_pNa` ([special.md](special.md#the-accuracy-_pna)): `1/x` is about the amplitude of `Ci`, what `|Ci|` reaches between
two zeros. The programs do better: `2^-55/x` in binary64 and `2^-52/x` in binary32 (`Mathri.Special.Ci.F64.P0A.Gen.sound`,
`Mathri.Special.Ci.F32.cifFn_spec`), larger than an ulp only where `|Ci(x)|` is below about `2^-2/x` or `2^-28/x`, that is close to a
zero. There the result has a small absolute error, but not always a small relative one. A bound in ulps for all `x` would need to
know how close a floating-point number comes to one of the zeros of `Ci`, a search like those of the hardest cases, which
has not been made. From `2^120` on, `Ci(x)` is `sin(x)/x` to more than the precision of either format, and `sin` has a proved
bound of that kind.

`±0` give `-∞`, `+∞` gives `+0`, NaN gives NaN. `x < 0` gives NaN: `Ci` has a branch cut there, `Ci(-x) = Ci(x) ± iπ`. Libraries
differ: Cephes, and SciPy with it, give the real part `Ci(|x|)`; GSL reports a domain error.

`mathri_ci_pNa` promises `2^N` times these bounds, and runs `_p0a`. The proofs are for round-to-nearest, and use no axiom but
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

`mathri_cif_p0a` calls the binary64 program and rounds its result once (`Mathri/Special/Ci/F32/P0A/Spec.lean`).

## The proof

As for `si` ([si.md](si.md)), with `ln x` added to the series below 8. `Mathri.Special.Ci.F64.far_real` adds up the errors of the
pairs. From `2^59` on, `|Ci(x) - sin(x)/x| ≤ 2/x²` (`Mathri.Special.SinInt.ci_huge`), and `sin x` cannot be tiny for a binary64 `x`
(`Mathri.Special.Ci.F64.huge_spec`). The result is `Mathri.Special.Ci.F64.ciF_spec`.

## Tests

`tests/ext_ci.c` compares both functions and their SPMD versions with MPFR (`tests/ref_sici.h`, as for `si`) on random inputs,
around the first 24 zeros and three later ones, and at the ends of the program's ranges (`tools/check_ext.py`).
